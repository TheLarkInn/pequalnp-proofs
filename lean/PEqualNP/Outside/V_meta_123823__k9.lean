import PEqualNP.Defs
import Mathlib.Data.List.Sublists

namespace PEqualNP.Outside.V_meta_123823__k9

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev B := BitVec 154
abbrev Sig := B × B
def top : B := BitVec.allOnes 154
def zero : Sig := (0, 0)
def one : Sig := (top, top)
def target : Sig := (top, 0)
def neg (a : Sig) : Sig := (~~~a.1, ~~~a.2)
def bin (d : Bool) (a b : Sig) : Sig :=
  if d then (a.1 ||| b.1, a.2 ||| b.2) else (a.1 &&& b.1, a.2 &&& b.2)

def bit (s : Bool) (i : Fin 154) (a : Sig) : Bool :=
  (if s then a.1 else a.2).getLsbD i.val
def comb (d x y : Bool) := if d then x || y else x && y

private theorem bit_zero (s i) : bit s i zero = false := by cases s <;> simp [bit, zero]
private theorem bit_one (s i) : bit s i one = true := by
  cases s <;> change (BitVec.allOnes 154).getLsbD i.val = true <;>
    rw [BitVec.getLsbD_allOnes] <;> simp
private theorem bit_neg (s i) (a : Sig) : bit s i (neg a) = !(bit s i a) := by
  cases s <;> simp [bit, neg, i.isLt]
private theorem bit_bin (s i d) (a b : Sig) :
    bit s i (bin d a b) = comb d (bit s i a) (bit s i b) := by
  cases d <;> cases s <;> simp [bit, comb, bin]
private theorem bin_comm (d) (a b : Sig) : bin d a b = bin d b a := by
  cases d <;> simp [bin, BitVec.and_comm, BitVec.or_comm]

def gv (w : List Sig) (g : Gate) : Sig :=
  let read := fun j => w.getD j zero
  match g.op, g.inputs with
  | .and, [] | .not, [] => one
  | .not, a :: _ => neg (read a)
  | .and, [a] | .or, [a] => read a
  | .and, a :: b :: _ => bin false (read a) (read b)
  | .or, a :: b :: _ => bin true (read a) (read b)
  | _, _ => zero

def run (gs : List Gate) (w : List Sig) := gs.foldl (fun l g => l ++ [gv l g]) w
def bank (w : List Sig) : Finset Sig := insert zero (insert one w.toFinset)

private theorem read_mem (w : List Sig) (i : Nat) : w.getD i zero ∈ bank w := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : w[i]? with
  | none => exact Finset.mem_insert_self _ _
  | some a => exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (List.mem_toFinset.mpr (List.mem_of_getElem? hi)))

def Produced (S : Finset Sig) (z : Sig) : Prop :=
  z ∈ S ∨ (∃ a ∈ S, z = neg a) ∨ ∃ d a b, a ∈ S ∧ b ∈ S ∧ z = bin d a b

private theorem gv_produced (w : List Sig) (g : Gate) : Produced (bank w) (gv w g) := by
  have hz : zero ∈ bank w := by simp [bank]
  have ho : one ∈ bank w := by simp [bank]
  obtain ⟨op, xs⟩ := g
  cases xs with
  | nil => cases op <;> first | exact Or.inl ho | exact Or.inl hz
  | cons a xs =>
    have hn : Produced (bank w) (neg (w.getD a zero)) := Or.inr (Or.inl ⟨_, read_mem w a, rfl⟩)
    cases xs with
    | nil => cases op <;> first | exact Or.inl (read_mem w a) | exact hn | exact Or.inl hz
    | cons b xs =>
      have hb (d : Bool) : Produced (bank w) (bin d (w.getD a zero) (w.getD b zero)) :=
        Or.inr (Or.inr ⟨d, _, _, read_mem w a, read_mem w b, rfl⟩)
      cases op <;> first | exact hb false | exact hb true | exact hn | exact Or.inl hz

inductive Live : Nat → Nat → Finset Sig → Prop where
  | done : Live 0 0 {target}
  | unary {k t U a} : neg a ∉ U → Live k t (insert (neg a) U) →
      Live (k+1) (t+1) (insert a U)
  | binary {k t U a b} (d : Bool) : bin d a b ∉ U → Live k t (insert (bin d a b) U) →
      Live (k+1) t (insert a (insert b U))

private theorem rewind {k t S P z} (l : Live k t S) (sub : S ⊆ insert z P)
    (hz : Produced P z) : ∃ k' t' S', k' ≤ k+1 ∧ Live k' t' S' ∧ S' ⊆ P := by
  by_cases hm : z ∈ S
  · have hu : S.erase z ⊆ P := by
      intro x hx
      obtain ⟨hn, hs⟩ := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp (sub hs)).resolve_left hn
    have tail : Live k t (insert z (S.erase z)) := by rwa [Finset.insert_erase hm]
    rcases hz with hp | ⟨a, ha, rfl⟩ | ⟨d, a, b, ha, hb, rfl⟩
    · exact ⟨_, _, _, by omega, l, sub.trans (Finset.insert_subset hp (Finset.Subset.refl _))⟩
    · exact ⟨_, _, _, le_rfl, .unary (Finset.notMem_erase _ _) tail, Finset.insert_subset ha hu⟩
    · exact ⟨_, _, _, le_rfl, .binary d (Finset.notMem_erase _ _) tail,
        Finset.insert_subset ha (Finset.insert_subset hb hu)⟩
  · refine ⟨_, _, _, by omega, l, ?_⟩
    intro x hx
    exact (Finset.mem_insert.mp (sub hx)).resolve_left (fun e => hm (e ▸ hx))

private theorem extract (gs : List Gate) (w : List Sig) (h : target ∈ bank (run gs w)) :
    ∃ k t S, k ≤ gs.length ∧ Live k t S ∧ S ⊆ bank w := by
  induction gs generalizing w with
  | nil => exact ⟨0, 0, _, le_rfl, .done, Finset.singleton_subset_iff.mpr h⟩
  | cons g gs ih =>
    obtain ⟨k, t, S, hk, live, sub⟩ := ih (w ++ [gv w g]) h
    have eq : bank (w ++ [gv w g]) = insert (gv w g) (bank w) := by
      ext x
      simp [bank, or_comm, or_assoc, or_left_comm]
    obtain ⟨k', t', S', hk', live', sub'⟩ := rewind live (eq ▸ sub) (gv_produced w g)
    exact ⟨k', t', S', by simp; omega, live', sub'⟩

private theorem live_size {k t S} (l : Live k t S) : S.card + t ≤ k+1 := by
  induction l with
  | done => simp
  | @unary k t U a hf _ ih =>
    rw [Finset.card_insert_of_notMem hf] at ih
    have := Finset.card_insert_le a U
    omega
  | @binary k t U a b d hf _ ih =>
    rw [Finset.card_insert_of_notMem hf] at ih
    have := Finset.card_insert_le a (insert b U)
    have := Finset.card_insert_le b U
    omega

def sep (d : Bool) (a : Sig) : B := if d then a.1 ^^^ a.2 else a.1 &&& ~~~a.2
def cover (d : Bool) : List Sig → B
  | [] => 0
  | a :: xs => sep d a ||| cover d xs
def mark (d x y : Bool) := if d then x ^^ y else x && !y

private theorem mark_neg : ∀ d x y, mark d (!x) (!y) = true → mark true x y = true := by decide
private theorem mark_weak : ∀ d x y, mark d x y = true → mark true x y = true := by decide
private theorem mark_bin : ∀ d o x y u v,
    mark d (comb o x u) (comb o y v) = true → mark d x y = true ∨ mark d u v = true := by decide
private theorem sep_bit (d) (i : Fin 154) (a : Sig) :
    (sep d a).getLsbD i.val = mark d (bit true i a) (bit false i a) := by
  cases d <;> simp [sep, bit, mark, i.isLt]

private theorem live_marks {k t S} (l : Live k t S) (i : Fin 154) :
    ∃ a ∈ S, mark (decide (0<t)) (bit true i a) (bit false i a) = true := by
  induction l with
  | done =>
    refine ⟨target, by simp, ?_⟩
    change (top.getLsbD i.val && !(0 : B).getLsbD i.val) = true
    have hz : (0 : B).getLsbD i.val = false := bit_zero false i
    rw [top, BitVec.getLsbD_allOnes, hz]
    simp
  | @unary k t U a hf tail ih =>
    obtain ⟨x, hx, hp⟩ := ih
    simp only [Nat.zero_lt_succ, decide_true]
    rcases Finset.mem_insert.mp hx with rfl | hu
    · exact ⟨a, by simp, mark_neg _ _ _ (by simpa only [bit_neg] using hp)⟩
    · exact ⟨x, Finset.mem_insert_of_mem hu, mark_weak _ _ _ hp⟩
  | @binary k t U a b d hf tail ih =>
    obtain ⟨x, hx, hp⟩ := ih
    rcases Finset.mem_insert.mp hx with rfl | hu
    · simp only [bit_bin] at hp
      rcases mark_bin _ _ _ _ _ _ hp with ha | hb
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩
    · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp⟩

private theorem covered {d a} (v : List Sig) (ha : a ∈ v) (i : Fin 154)
    (hm : mark d (bit true i a) (bit false i a) = true) : (cover d v).getLsbD i.val = true := by
  induction v with
  | nil => simp at ha
  | cons b xs ih =>
    rw [cover, BitVec.getLsbD_or, Bool.or_eq_true]
    rcases List.mem_cons.mp ha with rfl | hx
    · exact Or.inl ((sep_bit _ _ _).trans hm)
    · exact Or.inr (ih hx)

private theorem live_cover {k t S} (l : Live k t S) {v : List Sig} (he : v.toFinset = S) :
    cover (decide (0<t)) v = top := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨a, ha, hm⟩ := live_marks l ⟨i, hi⟩
  have hv := List.mem_toFinset.mp (he.symm ▸ ha)
  simpa only [top, BitVec.getLsbD_allOnes, hi, decide_true] using covered v hv ⟨i, hi⟩ hm

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: xs => (a, xs) :: (singles xs).map (fun (b, r) => (b, a :: r))
def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: xs => (singles xs).map (fun (b, r) => (a, b, r)) ++
      (pairs xs).map (fun (b, c, r) => (b, c, a :: r))

private theorem pick_one {α : Type} {a : α} {v : List α} (ha : a ∈ v) :
    ∃ r, (a, r) ∈ singles v ∧ v.Perm (a :: r) := by
  induction v with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨r, hm, hp⟩ := ih ha
      exact ⟨x :: r, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a,r), hm, rfl⟩),
        (hp.cons x).trans (.swap _ _ _)⟩

private theorem pick_two {α : Type} {a b : α} {v : List α} (ha : a ∈ v) (hb : b ∈ v) (hab : a ≠ b) :
    ∃ r, ((a, b, r) ∈ pairs v ∨ (b, a, r) ∈ pairs v) ∧ v.Perm (a :: b :: r) := by
  induction v with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left hab.symm)
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b,r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨r, hm, hp⟩ := pick_one (v := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a,r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hp, he⟩ := ih ha hb
        refine ⟨x :: r, ?_, (he.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hp with hp | hp
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a,b,r), hp, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b,a,r), hp, rfl⟩))

def search : Nat → Nat → List Sig → Bool
  | 0, _, v => v == [target]
  | k+1, t, v =>
    cover (decide (0<t)) v == top &&
    ((decide (0<t) && (singles v).any fun (a,r) => search k (t-1) (neg a :: r)) ||
     (pairs v).any fun (a,b,r) =>
        search k t (bin false a b :: r) || search k t (bin true a b :: r))

private theorem consume {v args r : List Sig} {U : Finset Sig} {g : Sig}
    (hv : v.Nodup) (p : v.Perm (args ++ r)) (he : v.toFinset = args.toFinset ∪ U)
    (hc : U.card ≤ r.length) (hf : g ∉ U) :
    (g :: r).Nodup ∧ (g :: r).toFinset = insert g U := by
  obtain ⟨_, hr, hd⟩ := List.nodup_append.mp (p.nodup_iff.mp hv)
  have incl : r.toFinset ⊆ U := by
    intro x hx
    have hxr := List.mem_toFinset.mp hx
    have hxv := p.mem_iff.mpr (List.mem_append_right _ hxr)
    have hxu : x ∈ args.toFinset ∪ U := he ▸ List.mem_toFinset.mpr hxv
    exact (Finset.mem_union.mp hxu).resolve_left (fun h => hd x (List.mem_toFinset.mp h) x hxr rfl)
  have eq := Finset.eq_of_subset_of_card_le incl (by rwa [List.toFinset_card_of_nodup hr])
  exact ⟨List.nodup_cons.mpr ⟨fun h => hf (eq ▸ List.mem_toFinset.mpr h), hr⟩, by simp [eq]⟩

private theorem tight_found {k t S} (l : Live k t S) (v : List Sig)
    (hn : v.Nodup) (he : v.toFinset = S) (ht : v.length+t=k+1) : search k t v = true := by
  induction l generalizing v with
  | done =>
    have p : v.Perm [target] := List.perm_of_nodup_nodup_toFinset_eq hn (by simp) (by simp [he])
    simp [search, List.perm_singleton.mp p]
  | @unary k t U a hf l ih =>
    obtain ⟨r, hm, p⟩ := pick_one (List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self a U))
    have hl := p.length_eq
    simp only [List.length_cons] at hl
    have hc := live_size l
    rw [Finset.card_insert_of_notMem hf] at hc
    obtain ⟨hr, er⟩ := consume (args := [a]) hn p (by simpa using he) (by omega) hf
    have ok := ih _ hr er (by simp; omega)
    rw [search, live_cover (Live.unary hf l) he]
    simp only [beq_self_eq_true, Bool.true_and, Nat.zero_lt_succ, decide_true,
      Nat.add_sub_cancel, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨(a,r), hm, ok⟩
  | @binary k t U a b d hf l ih =>
    have hc := live_size l
    rw [Finset.card_insert_of_notMem hf] at hc
    have hab : a ≠ b := by
      rintro rfl
      rw [Finset.insert_idem] at he
      have sz := List.toFinset_card_of_nodup hn
      rw [he] at sz
      have := Finset.card_insert_le a U
      omega
    obtain ⟨r, hm, p⟩ := pick_two (List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _))
      (List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hab
    have hl := p.length_eq
    simp only [List.length_cons] at hl
    obtain ⟨hr, er⟩ := consume (args := [a,b]) hn p (by simpa using he) (by omega) hf
    have ok := ih _ hr er (by simp; omega)
    rw [search, live_cover (Live.binary d hf l) he]
    simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with hm | hm
    · refine ⟨(a,b,r), hm, ?_⟩
      cases d <;> simp [ok]
    · refine ⟨(b,a,r), hm, ?_⟩
      cases d <;> simp [bin_comm _ b a, ok]

def raw : List Sig :=
  [(0x3fff, 0xf003c00f003c00f003c00f003c00f003c00f),
   (0xfffc000, 0xf003c00f003c00f003c00f003c00f003c00f0),
   (0xfffffff0000000, 0x7001c007001c007001c007001c007001c00700),
   (0x3ffffffffff00000000000000, 0x180060018006001800600180060018006001800),
   (0x3fffffffffffffc000000000000000000000000, 0x200080020008002000800200080020008002000),
   (0xfffc0000003fff0003fff0003fff, 0x1000400100040010004001000400100040010),
   (0x3fff0000000fffc000fffc000fffc000, 0x100040010004001000400100040010004001),
   (0xfffc0000003fff000000000000000000000, 0x12204881220488122048812204881220488122),
   (0x3fff00000000000000000000000000000000000, 0xa442910a442910a442910a442910a442910a44),
   (0, 0x3488d223488d223488d223488d223488d223488)]

def cell (s : Bool) (i : Fin 154) : Nat :=
  if s then [0,6,10,11,15,16,17,20,21,22,23].getD (i.val / 14) 0
  else [1,2,3,4,5,7,8,9,12,13,14,18,19,24].getD (i.val % 14) 0
def row (s i) := Fin.ofNat 5 (cell s i / 5)
def col (s i) := Fin.ofNat 5 (cell s i)
def table (i j : Fin 5) := Nat.testBit 15961153 (5*i.val+j.val)

private theorem samples : ∀ s i, raw.map (bit s i) = oneEach (row s i) (col s i) ∧
    table (row s i) (col s i) = s := by decide +kernel

private theorem b_read (s i) (w : List Sig) (j : Nat) :
    (w.map (bit s i)).getD j false = bit s i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _ _).symm
  | some a => rfl

private theorem gv_bit (s i) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    bit s i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit s i)).getD j false) := by
  simp only [b_read]
  obtain ⟨op, xs⟩ := g
  change (op = .and ∨ op = .or ∨ op = .not) ∧ xs.length ≤ 2 at h
  obtain ⟨hs, hl⟩ := h
  have shapes : xs = [] ∨ (∃ a, xs = [a]) ∨ ∃ a b, xs = [a,b] := by
    cases xs with
    | nil => simp
    | cons a xs =>
      cases xs with
      | nil => simp
      | cons b xs => cases xs <;> simp_all
  rcases shapes with rfl | ⟨a, rfl⟩ | ⟨a,b,rfl⟩ <;> rcases hs with rfl | rfl | rfl <;>
    simp [gv, GateOp.eval, bit_zero, bit_one, bit_neg, bit_bin, comb]

private theorem run_bits (gs : List Gate) (s i) (w : List Sig)
    (h : FanInTwo ⟨gs, 0⟩) : (run gs w).map (bit s i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)])
      (w.map (bit s i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (run gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, gv_bit _ _ _ _ (h g (by simp))]

private theorem circuit_target (C : Circuit) (hf : FanInTwo C) (hrep : Represents table C) :
    target ∈ bank (run C.gates raw) := by
  let w := run C.gates raw
  have project (s : Bool) (i : Fin 154) : bit s i (w.getD C.output zero) = s := by
    rw [← b_read]
    change ((run C.gates raw).map _).getD C.output false = _
    rw [run_bits _ _ _ _ hf, (samples s i).1]
    exact (hrep _ _).trans (samples s i).2
  have eq : w.getD C.output zero = target := by
    apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
    · simpa only [bit, target, top, ite_true, BitVec.getLsbD_allOnes, hi, decide_true]
        using project true ⟨i, hi⟩
    · simpa [bit, target] using project false ⟨i, hi⟩
  exact eq ▸ read_mem w C.output

def roots := zero :: one :: raw
def rootCheck (v : List Sig) : Bool :=
  decide ((v.length < 8 → cover true v ≠ top) ∧ (v.length < 9 → cover false v ≠ top) ∧
    (v.length = 8 → search 8 1 v = false) ∧ (v.length = 9 → search 8 0 v = false))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked : roots.sublists.all rootCheck = true := by decide +kernel

theorem lower (C : Circuit) (hf : FanInTwo C) (hrep : Represents table C) : 9 ≤ C.size := by
  by_contra hh
  obtain ⟨k,t,S,hk,l,sub⟩ := extract C.gates raw (circuit_target C hf hrep)
  change ¬9 ≤ C.gates.length at hh
  let v := roots.filter (fun a => decide (a ∈ S))
  have hn : roots.Nodup := by decide +kernel
  have hv : v.Nodup := hn.filter _
  have he : v.toFinset = S := by
    ext a
    simp only [v, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (show a ∈ roots.toFinset by
      simpa only [roots, List.toFinset_cons, bank] using sub h), h⟩⟩
  have hcv := live_cover l he
  have sz := live_size l
  rw [← he, List.toFinset_card_of_nodup hv] at sz
  have hck := List.all_eq_true.mp checked v (List.mem_sublists.mpr List.filter_sublist)
  obtain ⟨l8,l9,r8,r9⟩ := of_decide_eq_true (show decide _ = true from hck)
  by_cases h : t=0
  · subst t
    have n : ¬v.length < 9 := fun h => l9 h hcv
    have e : k=8 := by omega
    subst k
    exact Bool.noConfusion ((r9 (by omega)).symm.trans (tight_found l v hv he (by omega)))
  · have hd : decide (0<t) = true := decide_eq_true (by omega)
    rw [hd] at hcv
    have n : ¬v.length < 8 := fun h => l8 h hcv
    have e : k=8 := by omega
    have e' : t=1 := by omega
    subst k t
    exact Bool.noConfusion ((r8 (by omega)).symm.trans (tight_found l v hv he (by omega)))

def solution : Circuit := ⟨[⟨.not,[0]⟩, ⟨.or,[1,9]⟩, ⟨.and,[3,7]⟩, ⟨.or,[4,5]⟩,
  ⟨.and,[6,10]⟩, ⟨.not,[11]⟩, ⟨.or,[12,13]⟩, ⟨.and,[15,16]⟩, ⟨.or,[14,17]⟩], 18⟩

end PEqualNP.Outside.V_meta_123823__k9

open PEqualNP.Outside.V_meta_123823__k9 in

theorem PEqualNP.Outside.V_meta_123823__k9 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961153 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961153 (5 * i.val + j.val)) C →
  9 ≤ C.size)) := by
  exact ⟨⟨solution, by simp [solution, PEqualNP.MetaComplexity.FanInTwo], by decide +kernel,
    by decide, by decide +kernel⟩, fun C hf _ hrep => lower C hf hrep⟩
