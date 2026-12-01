import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_122380

private def hcsMoves {m : Nat} (W : List (BitVec m)) : List (BitVec m) :=
  ((W.flatMap fun a => (~~~a) :: W.flatMap (fun b => [a &&& b, a ||| b])).eraseDups).filter
    (fun c => !W.contains c)

private def hcsCan {m : Nat} (t : BitVec m) : Nat → List (BitVec m) → Bool
  | 0, W => W.contains t
  | d + 1, W => W.contains t || (hcsMoves W).any (fun c => hcsCan t d (c :: W))

private theorem hcsCanStep {m : Nat} (t : BitVec m) (d : Nat) (W : List (BitVec m)) :
    hcsCan t d W = true → hcsCan t (d + 1) W = true := by
  induction d generalizing W with
  | zero =>
    intro h
    simp only [hcsCan, Bool.or_eq_true] at *
    exact Or.inl h
  | succ d ih =>
    intro h
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨c, hc, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, ih _ h⟩

private theorem hcsCanLe {m : Nat} (t : BitVec m) (W : List (BitVec m)) {i j : Nat}
    (hi : i ≤ j) (h : hcsCan t i W = true) : hcsCan t j W = true := by
  induction hi with
  | refl => exact h
  | step h ih => exact hcsCanStep t _ _ ih

private def hcsMade {m : Nat} (W : List (BitVec m)) (v : BitVec m) : Prop :=
  v ∈ W ∨ (∃ x ∈ W, v = ~~~x) ∨ ∃ x ∈ W, ∃ y ∈ W, v = x &&& y ∨ v = x ||| y

private theorem hcsMadeMove {m : Nat} (W : List (BitVec m)) (v : BitVec m)
    (made : hcsMade W v) (notmem : v ∉ W) : v ∈ hcsMoves W := by
  simp only [hcsMoves, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨?_, notmem⟩
  rcases made with hm | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact False.elim (notmem hm)
  · exact ⟨x, hx, Or.inl rfl⟩
  · exact ⟨x, hx, Or.inr ⟨y, hy, hv⟩⟩

private theorem hcsMoveMade {m : Nat} (W : List (BitVec m)) (v : BitVec m)
    (h : v ∈ hcsMoves W) : hcsMade W v := by
  simp only [hcsMoves, List.mem_filter, List.mem_eraseDups, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at h
  obtain ⟨x, hx, hh⟩ := h.1
  rcases hh with hh | ⟨y, hy, hv⟩
  · exact Or.inr (Or.inl ⟨x, hx, hh⟩)
  · exact Or.inr (Or.inr ⟨x, hx, y, hy, hv⟩)

private def hcsBound {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat) : Prop :=
  ∀ d, hcsCan t d W = true → k ≤ d

private theorem hcsNo {m : Nat} (t : BitVec m) (W : List (BitVec m)) (d : Nat)
    (none : hcsCan t d W = false) : hcsBound t W (d + 1) := by
  intro j hj
  by_contra! h
  rw [hcsCanLe t W (show j ≤ d by omega) hj] at none
  contradiction

private structure HcsNet (m e : Nat) where
  row : Fin e → Fin m
  run : Nat → Nat
  law : ∀ (v : Nat) (i : Fin e), (run v).testBit i = v.testBit (row i)

private def hcsIdent {m : Nat} : HcsNet m m := ⟨id, id, fun _ _ => rfl⟩

private def hcsCompose {m e n : Nat} (a : HcsNet m e) (b : HcsNet e n) : HcsNet m n :=
  ⟨fun i => a.row (b.row i), fun v => b.run (a.run v),
    fun v i => (b.law (a.run v) i).trans (a.law v (b.row i))⟩

private def hcsSlice {m e : Nat} (d : Nat) (ok : d + e ≤ m) : HcsNet m e :=
  ⟨fun i => ⟨d + i.val, by have := i.isLt; omega⟩, fun v => v >>> d, by
    intro v i
    exact Nat.testBit_shiftRight _⟩

private def hcsDelta {m : Nat} (d lo : Nat)
    (valid : ∀ i : Fin m, lo.testBit i = true →
      d + i.val < m ∧ (lo <<< d).testBit i = false) : HcsNet m m := by
  let addr (i : Fin m) : Fin m := if h : lo.testBit i then ⟨d + i.val, (valid i h).1⟩ else
    if (lo <<< d).testBit i then ⟨i.val - d, Nat.sub_lt_of_lt i.isLt⟩ else i
  let diff (v : Nat) := (v ^^^ (v >>> d)) &&& lo
  refine ⟨addr, fun v => v ^^^ diff v ^^^ (diff v <<< d), ?_⟩
  intro v i
  have f (j : Nat) : (diff v).testBit j = ((v.testBit j ^^ v.testBit (d+j)) && lo.testBit j) := by
    simp only [diff, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, f]
  by_cases a : lo.testBit i = true
  · have b := (valid i a).2
    simp only [Nat.testBit_shiftLeft] at b
    simp only [addr, a, dite_true, Bool.and_true]
    by_cases h : d ≤ i.val
    · simp [h] at b
      simp [h, b]
    · simp [h]
  · have na : lo.testBit i = false := Bool.eq_false_iff.mpr a
    simp only [addr, na, Bool.false_eq_true, dite_false, Bool.and_false, Bool.xor_false,
      Nat.testBit_shiftLeft]
    by_cases h : d ≤ i.val
    · have eq : d + (i.val - d) = i.val := by omega
      cases hb : lo.testBit (i.val - d) <;> simp [h, eq]
      cases v.testBit i <;> cases v.testBit (i.val - d) <;> rfl
    · simp [h]

private def hcsPull {m e : Nat} (p : HcsNet m e) (v : BitVec m) : BitVec e :=
  BitVec.ofNat e (p.run v.toNat)

private theorem hcsPullBit {m e : Nat} (p : HcsNet m e) (v : BitVec m) (i : Fin e) :
    (hcsPull p v).getLsbD i = v.getLsbD (p.row i) := by
  rw [hcsPull, BitVec.getLsbD_ofNat, decide_eq_true i.isLt, Bool.true_and, ← BitVec.testBit_toNat]
  exact p.law v.toNat i

private theorem hcsPullNot {m e : Nat} (p : HcsNet m e) (v : BitVec m) :
    hcsPull p (~~~v) = ~~~(hcsPull p v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hcsPullBit p _ ⟨j, hj⟩, BitVec.getLsbD_not, BitVec.getLsbD_not, hcsPullBit p _ ⟨j, hj⟩]
  simp [hj]

private theorem hcsPullAnd {m e : Nat} (p : HcsNet m e) (v w : BitVec m) :
    hcsPull p (v &&& w) = hcsPull p v &&& hcsPull p w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hcsPullBit p _ ⟨j, hj⟩, BitVec.getLsbD_and, BitVec.getLsbD_and,
    hcsPullBit p _ ⟨j, hj⟩, hcsPullBit p _ ⟨j, hj⟩]

private theorem hcsPullOr {m e : Nat} (p : HcsNet m e) (v w : BitVec m) :
    hcsPull p (v ||| w) = hcsPull p v ||| hcsPull p w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [hcsPullBit p _ ⟨j, hj⟩, BitVec.getLsbD_or, BitVec.getLsbD_or,
    hcsPullBit p _ ⟨j, hj⟩, hcsPullBit p _ ⟨j, hj⟩]

private def hcsOne {m : Nat} (t : BitVec m) (W : List (BitVec m)) : Bool :=
  W.contains t || W.contains (~~~t) || W.any fun x =>
    ((x &&& t == t) && W.any (fun y => x &&& y == t)) ||
    ((x ||| t == t) && W.any (fun y => x ||| y == t))

private theorem hcsOneMade {m : Nat} (t : BitVec m) (W : List (BitVec m)) (h : hcsMade W t) :
    hcsOne t W = true := by
  simp only [hcsOne, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  rcases h with hw | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · exact Or.inl (Or.inl hw)
  · exact Or.inl (Or.inr (by simpa only [BitVec.not_not] using hx))
  · rcases hv with rfl | rfl
    · exact Or.inr ⟨x, hx, Or.inl ⟨by simp [← BitVec.and_assoc], y, hy, rfl⟩⟩
    · exact Or.inr ⟨x, hx, Or.inr ⟨by simp [← BitVec.or_assoc], y, hy, rfl⟩⟩

private def hcsPairs {m : Nat} : List (BitVec m) → List (BitVec m)
  | [] => []
  | x :: W => ~~~x :: ((W.flatMap (fun y => [x &&& y, x ||| y])) ++ hcsPairs W)

private theorem hcsPairsNot {m : Nat} (W : List (BitVec m)) (x : BitVec m)
    (h : x ∈ W) : ~~~x ∈ hcsPairs W := by
  induction W with
  | nil => simp at h
  | cons a W ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih h))

private theorem hcsPairsBin {m : Nat} (W : List (BitVec m)) (x y : BitVec m)
    (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) :
    x &&& y ∈ hcsPairs W ∧ x ||| y ∈ hcsPairs W := by
  induction W with
  | nil => simp at hx
  | cons a W ih =>
    have head (b : BitVec m) (hb : b ∈ W) : a &&& b ∈ hcsPairs (a :: W) ∧
        a ||| b ∈ hcsPairs (a :: W) := by
      constructor <;> apply List.mem_cons_of_mem <;> apply List.mem_append_left <;>
        apply List.mem_flatMap.mpr <;> exact ⟨b, hb, by simp⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · exact False.elim (hne rfl)
      · exact head y hyt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · simpa only [BitVec.and_comm x y, BitVec.or_comm x y] using head x hxt
      · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (ih hxt hyt).1),
          List.mem_cons_of_mem _ (List.mem_append_right _ (ih hxt hyt).2)⟩

private def hcsQuick {m : Nat} (W : List (BitVec m)) : List (BitVec m) :=
  (hcsPairs W).filter fun c => !W.contains c

private theorem hcsQuickIn {m : Nat} (W : List (BitVec m)) (x : BitVec m)
    (hx : x ∈ hcsMoves W) : x ∈ hcsQuick W := by
  have no := (List.mem_filter.mp hx).2
  have notmem : x ∉ W := by simpa using no
  apply List.mem_filter.mpr
  refine ⟨?_, no⟩
  rcases hcsMoveMade W x hx with hm | ⟨v, hv, rfl⟩ | ⟨u, hu, v, hv, h⟩
  · exact False.elim (notmem hm)
  · exact hcsPairsNot _ _ hv
  · by_cases eq : u = v
    · subst v
      rcases h with rfl | rfl <;> simp [hu] at notmem
    · rcases h with rfl | rfl
      · exact (hcsPairsBin _ _ _ hu hv eq).1
      · exact (hcsPairsBin _ _ _ hu hv eq).2

private def hcsTwo {m : Nat} (t : BitVec m) (W : List (BitVec m)) : Bool :=
  let ms := hcsPairs W
  let need := W.filter (fun x => (x != 0 && x != BitVec.allOnes m) && (x &&& t == t || x ||| t == t))
  hcsOne t W || hcsOne (~~~t) W || need.any (fun x =>
    ms.any (fun c => c &&& x == t || c ||| x == t))

private theorem hcsTwoGood {m : Nat} (t : BitVec m) (W : List (BitVec m))
    (h : hcsCan t 2 W = true) : hcsTwo t W = true := by
  have done (a : hcsMade W t) : hcsTwo t W = true := by
    simp only [hcsTwo, Bool.or_eq_true]
    exact Or.inl (Or.inl (hcsOneMade _ _ a))
  rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with hh | ⟨c, hc, h⟩
  · exact done (Or.inl (List.contains_iff_mem.mp hh))
  have hq := hcsQuickIn W c hc
  have made : hcsMade (c :: W) t := by
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with hh | ⟨x, hx, hh⟩
    · exact Or.inl (List.contains_iff_mem.mp hh)
    · have ht : t ∈ x :: c :: W := List.contains_iff_mem.mp hh
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hcsMoveMade _ _ hx
      · exact Or.inl ht
  have new (x : BitVec m) (hx : x ∈ W) (he : c &&& x = t ∨ c ||| x = t) :
      hcsTwo t W = true := by
    by_cases hz : x = 0
    · subst x
      apply done
      rcases he with rfl | rfl
      · exact Or.inl (by simpa using hx)
      · simpa using hcsMoveMade W c hc
    by_cases ho : x = BitVec.allOnes m
    · subst x
      apply done
      rcases he with rfl | rfl
      · simpa using hcsMoveMade W c hc
      · exact Or.inl (by simpa using hx)
    simp only [hcsTwo, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_filter,
      bne_iff_ne, beq_iff_eq]
    apply Or.inr
    refine ⟨x, ⟨hx, ⟨hz, ho⟩, ?_⟩, c, (List.mem_filter.mp hq).1, he⟩
    rcases he with rfl | rfl
    · exact Or.inl (by rw [BitVec.and_comm c x, ← BitVec.and_assoc, BitVec.and_self])
    · exact Or.inr (by rw [BitVec.or_comm c x, ← BitVec.or_assoc, BitVec.or_self])
  rcases made with hm | ⟨x, hx, rfl⟩ | ⟨x, hx, y, hy, hv⟩
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact done (hcsMoveMade _ _ hc)
    · exact done (Or.inl hm)
  · rcases List.mem_cons.mp hx with rfl | hx
    · simp only [hcsTwo, Bool.or_eq_true, BitVec.not_not]
      exact Or.inl (Or.inr (hcsOneMade _ _ (hcsMoveMade W _ hc)))
    · exact done (Or.inr (Or.inl ⟨x, hx, rfl⟩))
  · rcases List.mem_cons.mp hx with hx | hxx
    · subst x
      rcases List.mem_cons.mp hy with hy | hyy
      · subst y
        have eq : t = c := by simpa only [BitVec.and_self, BitVec.or_self, or_self] using hv
        subst t
        exact done (hcsMoveMade _ _ hc)
      · exact new y hyy (hv.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    · rcases List.mem_cons.mp hy with hy | hyy
      · subst y
        apply new x hxx
        rcases hv with rfl | rfl
        · exact Or.inl (BitVec.and_comm ..)
        · exact Or.inr (BitVec.or_comm ..)
      · exact done (Or.inr (Or.inr ⟨x, hxx, y, hyy, hv⟩))


private def act {m : Nat} (a b c : BitVec m) : Prop :=
  c = a &&& b ∨ c = a ||| b ∨ a = b ∧ c = ~~~a

private inductive Cone {m : Nat} (t : BitVec m) : Finset (BitVec m) → Nat → Finset (BitVec m) → Prop where
  | stop {W} (mem : t ∈ W) : Cone t W 0 {t}
  | push {W d S a b c} (left : a ∈ W) (right : b ∈ W) (fresh : c ∉ W)
      (gate : act a b c) (tail : Cone t (insert c W) d S) (used : c ∈ S) :
      Cone t W (d+1) (insert a (insert b (S.erase c)))

private theorem coneSub {m : Nat} {t : BitVec m} {W d S} (p : Cone t W d S) : S ⊆ W := by
  induction p with
  | stop h => simpa
  | @push W d S a b c ha hb hf _ _ hc ih =>
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    exact (Finset.mem_insert.mp (ih (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1

private theorem coneShrink {m : Nat} {t : BitVec m} {W d S}
    (p : Cone t W d S) {T} (sub : T ⊆ W) (sup : S ⊆ T) : Cone t T d S := by
  induction p generalizing T with
  | stop h => exact .stop (sup (Finset.mem_singleton_self _))
  | @push W d S a b c ha hb hf g rest used ih =>
    have tailSup : S ⊆ insert c T := by
      intro x hx
      by_cases he : x = c
      · simp [he]
      · exact Finset.mem_insert_of_mem (sup (by simp [he,hx]))
    apply Cone.push (sup (by simp)) (sup (by simp)) (fun h => hf (sub h)) g _ used
    exact ih (Finset.insert_subset_insert c sub) tailSup

private theorem canCone {m : Nat} (t : BitVec m) (W : List (BitVec m)) (k : Nat)
    (h : hcsCan t k W = true) : ∃ d ≤ k, ∃ S, Cone t W.toFinset d S := by
  induction k generalizing W with
  | zero =>
    exact ⟨0, Nat.le_refl _, _, .stop (List.mem_toFinset.mpr (List.contains_iff_mem.mp h))⟩
  | succ k ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with hit | ⟨c, hc, h⟩
    · exact ⟨0,Nat.zero_le _,_,.stop (List.mem_toFinset.mpr (List.contains_iff_mem.mp hit))⟩
    obtain ⟨d,hd,S,rest⟩ := ih (c::W) h
    rw [List.toFinset_cons] at rest
    by_cases used : c ∈ S
    · have fresh : c ∉ W.toFinset := by
        have hf := (List.mem_filter.mp hc).2
        simpa [List.contains_eq_mem] using hf
      have step (a b : BitVec m) (ha : a ∈ W) (hb : b ∈ W) (act' : act a b c) :
          ∃ j ≤ k+1, ∃ Q, Cone t W.toFinset j Q :=
        ⟨d+1, by omega, _, .push (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) fresh act' rest used⟩
      rcases hcsMoveMade W c hc with hw | ⟨a,ha,eq⟩ | ⟨a,ha,b,hb,hv⟩
      · exact False.elim (fresh (List.mem_toFinset.mpr hw))
      · exact step a a ha ha (Or.inr (Or.inr ⟨rfl,eq⟩))
      · exact step a b ha hb (hv.elim Or.inl (fun eq => Or.inr (Or.inl eq)))
    · refine ⟨d, by omega, S, coneShrink rest (Finset.subset_insert ..) ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp (coneSub rest hx) with rfl | hh
      · exact False.elim (used hx)
      · exact hh

private theorem coneCard {m : Nat} {t : BitVec m} {W d S} (p : Cone t W d S) : S.card ≤ d+1 := by
  induction p with
  | stop _ => simp
  | @push W d S a b c _ _ _ _ _ hc ih =>
    have h1 := Finset.card_insert_le a (insert b (S.erase c))
    have h2 := Finset.card_insert_le b (S.erase c)
    have h3 := Finset.card_erase_add_one hc
    omega

private theorem actAgree {m : Nat} {a b c : BitVec m} (g : act a b c) (i j : Fin m)
    (ha : a.getLsbD i = a.getLsbD j) (hb : b.getLsbD i = b.getLsbD j) : c.getLsbD i = c.getLsbD j := by
  rcases g with rfl | rfl | ⟨rfl,rfl⟩
  · simp only [BitVec.getLsbD_and,ha,hb]
  · simp only [BitVec.getLsbD_or,ha,hb]
  · simp only [BitVec.getLsbD_not,decide_eq_true i.isLt,decide_eq_true j.isLt,Bool.true_and,ha]

private theorem coneAgree {m : Nat} {t : BitVec m} {W d S} (p : Cone t W d S) (i j : Fin m)
    (agree : ∀ x ∈ S, (x : BitVec m).getLsbD i = x.getLsbD j) : t.getLsbD i = t.getLsbD j := by
  induction p with
  | stop _ => exact agree _ (by simp)
  | @push W d S a b c _ _ _ g _ used ih =>
    apply ih
    intro x hx
    by_cases eq : x = c
    · subst x
      exact actAgree g i j (agree _ (by simp)) (agree _ (by simp))
    · exact agree x (by simp [eq,hx])

private def flatB {m : Nat} (x : BitVec m) := x == 0 || x == BitVec.allOnes m

private def hits {α : Type} [DecidableEq α] (f : α → Bool) (S : Finset α) :=
  (S.filter (fun x => f x = true)).card

private theorem hitsIns {α : Type} [DecidableEq α] (f : α → Bool) (x : α) (S : Finset α) :
    hits f (insert x S) ≤ hits f S + (f x).toNat := by
  cases h : f x with
  | false => simp [hits,Finset.filter_insert,h]
  | true =>
    simpa [hits,Finset.filter_insert,h] using Finset.card_insert_le x (S.filter (fun a => f a = true))

private theorem hitsErase {α : Type} [DecidableEq α] (f : α → Bool) (x : α) (S : Finset α) (hx : x ∈ S) :
    hits f (S.erase x) + (f x).toNat = hits f S := by
  have eq : (S.erase x).filter (fun a => f a = true) = (S.filter (fun a => f a = true)).erase x := by
    ext a
    simp [and_assoc]
  cases h : f x with
  | false => simp [hits,eq,h]
  | true =>
    simpa [hits,eq,h] using Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hx,h⟩)

private theorem actPull {m e : Nat} (p : HcsNet m e) {a b c : BitVec m} (h : act a b c) :
    act (hcsPull p a) (hcsPull p b) (hcsPull p c) := by
  rcases h with rfl | rfl | ⟨rfl,rfl⟩
  · exact Or.inl (hcsPullAnd ..)
  · exact Or.inr (Or.inl (hcsPullOr ..))
  · exact Or.inr (Or.inr ⟨rfl,hcsPullNot ..⟩)

private theorem actFlat {m : Nat} {a b c : BitVec m} (g : act a b c)
    (ha : flatB a = true) (hb : flatB b = true) : flatB c = true := by
  simp only [flatB,Bool.or_eq_true,beq_iff_eq] at *
  rcases g with rfl | rfl | ⟨rfl,rfl⟩ <;> rcases ha with rfl | rfl <;> simp_all

private theorem actCheap {m : Nat} {a b c : BitVec m} (g : act a b c)
    (W : List (BitVec m)) (z : 0 ∈ W) (o : BitVec.allOnes m ∈ W) (ha : a ∈ W) (hb : b ∈ W)
    (low : flatB a = true ∨ flatB b = true) : c ∈ W := by
  simp only [flatB,Bool.or_eq_true,beq_iff_eq] at low
  rcases g with rfl | rfl | ⟨rfl,rfl⟩ <;> rcases low with (h|h) | (h|h) <;>
    subst_vars <;> simp_all

private theorem multiCharge {m e : Nat} (p : HcsNet m e) {t : BitVec m}
    (nonflat : flatB (hcsPull p t) = false) {W d S} (cone : Cone t W d S)
    (T : List (BitVec e)) (z : 0 ∈ T) (o : BitVec.allOnes e ∈ T) (sub : ∀ x ∈ W, hcsPull p x ∈ T) :
    ∃ j, hcsCan (hcsPull p t) j T = true ∧ j + hits (fun v => flatB (hcsPull p v)) S ≤ d := by
  induction cone generalizing T with
  | stop ht =>
    exact ⟨0,List.contains_iff_mem.mpr (sub _ ht), by simp [hits,nonflat]⟩
  | @push W d S a b c ha hb fresh gate rest used ih =>
    let F (v : BitVec m) := flatB (hcsPull p v)
    have i1 := hitsIns F a (insert b (S.erase c))
    have i2 := hitsIns F b (S.erase c)
    have e1 := hitsErase F c S used
    have gp := actPull p gate
    change ∃ j, _ ∧ j + hits F _ ≤ d+1
    by_cases old : hcsPull p c ∈ T
    · obtain ⟨j,hj,hcost⟩ := ih T z o (by simpa using And.intro old sub)
      change j + hits F S ≤ d at hcost
      refine ⟨j,hj,?_⟩
      have hh (ha' : F a = true) (hb' : F b = true) : F c = true := actFlat gp ha' hb'
      cases ea : F a <;> cases eb : F b <;> simp_all only [Bool.toNat_false,Bool.toNat_true,
        forall_const, Bool.false_eq_true, false_implies] <;> omega
    · have no : ¬ (F a = true ∨ F b = true) := fun h =>
        old (actCheap gp T z o (sub _ ha) (sub _ hb) h)
      have ea : F a = false := Bool.eq_false_iff.mpr (fun h => no (Or.inl h))
      have eb : F b = false := Bool.eq_false_iff.mpr (fun h => no (Or.inr h))
      obtain ⟨j,hj,hcost⟩ := ih (hcsPull p c :: T) (List.mem_cons_of_mem _ z) (List.mem_cons_of_mem _ o)
        (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (sub _ hx))
      change j + hits F S ≤ d at hcost
      have made : hcsMade T (hcsPull p c) := by
        rcases gp with hh | hh | ⟨_,hh⟩
        · exact Or.inr (Or.inr ⟨_,sub _ ha,_,sub _ hb,Or.inl hh⟩)
        · exact Or.inr (Or.inr ⟨_,sub _ ha,_,sub _ hb,Or.inr hh⟩)
        · exact Or.inr (Or.inl ⟨_,sub _ ha,hh⟩)
      refine ⟨j+1,?_,?_⟩
      · rw [hcsCan, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨_,hcsMadeMove T _ made old,hj⟩
      · simp only [ea,eb,Bool.toNat_false] at i1 i2
        omega

private theorem coneCan {m : Nat} {t : BitVec m} {W d S} (p : Cone t W d S)
    (T : List (BitVec m)) (eq : W = T.toFinset) : hcsCan t d T = true := by
  induction p generalizing T with
  | stop h => exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (eq ▸ h))
  | @push W d S a b c ha hb hf g rest used ih =>
    subst W
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true]
    have made : hcsMade T c := by
      rcases g with h | h | ⟨_,h⟩
      · exact Or.inr (Or.inr ⟨_,List.mem_toFinset.mp ha,_,List.mem_toFinset.mp hb,Or.inl h⟩)
      · exact Or.inr (Or.inr ⟨_,List.mem_toFinset.mp ha,_,List.mem_toFinset.mp hb,Or.inr h⟩)
      · exact Or.inr (Or.inl ⟨_,List.mem_toFinset.mp ha,h⟩)
    exact Or.inr ⟨_,hcsMadeMove T c made (by simpa using hf),ih _ (by simp)⟩

private def Need {m : Nat} (t : BitVec m) (W Q : List (BitVec m)) (k : Nat) : Prop :=
  ∀ d S, Cone t W.toFinset d S → (∀ x ∈ Q, x ∈ S) → k ≤ d

private theorem rootBound {m : Nat} {t : BitVec m} {W k} (h : Need t W [] k) : hcsBound t W k := by
  intro d can
  obtain ⟨j,hj,S,r⟩ := canCone t W d can
  exact Nat.le_trans (h j S r (by simp)) hj

private structure Rule {m : Nat} (t : BitVec m) (k : Nat) where
  test : List (BitVec m) → List (BitVec m) → Bool
  law : ∀ W Q, test W Q = true → Q.Nodup → Need t W Q k

private def sizeR {m : Nat} (t : BitVec m) (k : Nat) : Rule t k where
  test _ Q := decide (k+1 ≤ Q.length)
  law W Q ok nd d S h need := by
    simp only [decide_eq_true_eq] at ok
    have hs : Q.toFinset ⊆ S := fun x hx => need x (List.mem_toFinset.mp hx)
    have h1 := Finset.card_le_card hs
    have h2 := coneCard h
    rw [List.toFinset_card_of_nodup nd] at h1
    omega

private def twoR {m : Nat} (t : BitVec m) (k : Nat) : Rule t k where
  test W _ := decide (k ≤ 3) && !(hcsTwo t W)
  law W Q ok _ d S h _ := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    by_contra! hh
    have yes := hcsTwoGood t W (hcsCanLe t W (show d ≤ 2 by omega) (coneCan h W rfl))
    simp [yes] at ok

private def oneR {m : Nat} (t : BitVec m) (k : Nat) : Rule t k where
  test W _ := decide (k ≤ 2) && !(hcsOne t W)
  law W Q ok _ d S h _ := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    by_contra! hh
    have yes := hcsCanLe t W (show d ≤ 1 by omega) (coneCan h W rfl)
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at yes
    have made : hcsMade W t := by
      rcases yes with hit | ⟨c,hc,hit⟩
      · exact Or.inl (List.contains_iff_mem.mp hit)
      · rcases List.mem_cons.mp (List.contains_iff_mem.mp hit) with rfl | hw
        · exact hcsMoveMade W _ hc
        · exact Or.inl hw
    simp [hcsOneMade t W made] at ok

private def zeroR {m : Nat} (t : BitVec m) (k : Nat) : Rule t k where
  test W _ := decide (k ≤ 1) && ! W.contains t
  law W Q ok _ d S h _ := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
    by_contra! hh
    have eq : d = 0 := by omega
    subst d
    exact Bool.noConfusion (ok.2.symm.trans (coneCan h W rfl))

private structure WTest (m : Nat) where
  val : BitVec m
  lo : Fin m
  hi : Fin m

private def WTest.ok {m : Nat} (t : BitVec m) (W : List (BitVec m)) (w : WTest m) : Bool :=
  t.getLsbD w.lo != t.getLsbD w.hi &&
  W.all (fun x => x == w.val || x.getLsbD w.lo == x.getLsbD w.hi)

private theorem wNeeded {m : Nat} {t : BitVec m} {W : List (BitVec m)} {v d S}
    (h : Cone t (v::W).toFinset d S) (w : WTest m) (ok : w.ok t W = true)
    (pair : v.getLsbD w.lo = v.getLsbD w.hi) : w.val ∈ S := by
  simp only [WTest.ok,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  by_contra nh
  apply ok.1 (coneAgree h w.lo w.hi ?_)
  intro x hx
  rcases List.mem_cons.mp (List.mem_toFinset.mp (coneSub h hx)) with rfl | hw
  · exact pair
  · exact (ok.2 x hw).resolve_left (fun eq => nh (eq ▸ hx))

private theorem forceTests {m : Nat} (t : BitVec m) (W Q : List (BitVec m)) (ts : List (WTest m)) (k : Nat)
    (ok : ts.all (WTest.ok t W) = true) (next : Need t W (Q ++ ts.map WTest.val) k) : Need t W Q k := by
  intro d S h need
  apply next d S h
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact need x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  have val := List.all_eq_true.mp ok w hw
  simp only [WTest.ok,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at val
  by_contra nh
  apply val.1 (coneAgree h w.lo w.hi ?_)
  intro y hy
  exact (val.2 y (List.mem_toFinset.mp (coneSub h hy))).resolve_left (fun eq => nh (eq ▸ hy))

private structure FTest (m : Nat) where
  val : BitVec m
  mask : BitVec m
  gap : Nat

private def FTest.ok {m : Nat} (t : BitVec m) (W : List (BitVec m)) (w : FTest m) : Bool :=
  let diff (v : BitVec m) := (v ^^^ v >>> w.gap) &&& w.mask
  (w.mask >>> (m-w.gap) == 0) && (diff t == w.mask) &&
    W.all (fun v => v == w.val || diff v == 0)

private def FTest.survives {m : Nat} (w : FTest m) (c : BitVec m) :=
  (c ^^^ c >>> w.gap) &&& w.mask != w.mask

private theorem flatWitness {m : Nat} {t c : BitVec m} {W : List (BitVec m)} {d S} (h : Cone t (c::W).toFinset d S)
    (w : FTest m) (ok : w.ok t W = true) (saved : w.survives c = true) : w.val ∈ S := by
  simp only [FTest.survives,bne_iff_ne] at saved
  simp only [FTest.ok,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true] at ok
  have ex : ∃ i : Fin m, (((c ^^^ c >>> w.gap) &&& w.mask).getLsbD i ≠ w.mask.getLsbD i) := by
    by_contra! no
    exact saved (BitVec.eq_of_getLsbD_eq fun i hi => no ⟨i,hi⟩)
  obtain ⟨i,bad⟩ := ex
  have bit : w.mask.getLsbD i = true := by
    cases he : w.mask.getLsbD i <;> simp_all only [BitVec.getLsbD_and, Bool.and_false]
  have lt : i.val + w.gap < m := by
    by_contra! ge
    have le : m-w.gap ≤ i.val := by omega
    have eq := congrArg (fun v : BitVec m => v.getLsbD (i.val-(m-w.gap))) ok.1.1
    simp only [BitVec.getLsbD_ushiftRight] at eq
    simp_all
  let j : Fin m := ⟨i.val+w.gap,lt⟩
  have val (v : BitVec m) : (((v ^^^ v >>> w.gap) &&& w.mask).getLsbD i) = (v.getLsbD i ^^ v.getLsbD j) := by
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_xor,BitVec.getLsbD_ushiftRight,bit,Bool.and_true,j]
    rw [Nat.add_comm w.gap]
  have tg := congrArg (fun v : BitVec m => v.getLsbD i) ok.1.2
  change (((t ^^^ t >>> w.gap) &&& w.mask).getLsbD i) = _ at tg
  rw [val,bit] at tg
  rw [val,bit] at bad
  have ca : c.getLsbD i = c.getLsbD j := by cases a : c.getLsbD i <;> cases b : c.getLsbD j <;> simp_all
  by_contra nh
  have equal := coneAgree h i j (by
    intro x hx
    rcases List.mem_cons.mp (List.mem_toFinset.mp (coneSub h hx)) with rfl | hw
    · exact ca
    · have eq := (ok.2 x hw).resolve_left (fun ex => nh (ex ▸ hx))
      have bx := congrArg (fun v : BitVec m => v.getLsbD i) eq
      change (((x ^^^ x >>> w.gap) &&& w.mask).getLsbD i) = _ at bx
      rw [val] at bx
      cases a : x.getLsbD i <;> cases b : x.getLsbD j <;> simp_all)
  rw [equal] at tg
  simp at tg

private def nextQ {m : Nat} (Q : List (BitVec m)) (ts : List (FTest m)) (a b c : BitVec m) :=
  c :: Q.filter (fun x => (x != a && x != b) || ts.any (fun w => w.val == x && w.survives c))

private theorem nextNeeded {m : Nat} {t a b c : BitVec m} {W Q : List (BitVec m)} {d S}
    (r : Cone t (c::W).toFinset d S) (used : c ∈ S)
    (need : ∀ x ∈ Q, x ∈ insert a (insert b (S.erase c))) (ts : List (FTest m))
    (ok : ts.all (FTest.ok t W) = true) : ∀ x ∈ nextQ Q ts a b c, x ∈ S := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact used
  obtain ⟨hq,hp⟩ := List.mem_filter.mp hx
  simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,List.any_eq_true,beq_iff_eq] at hp
  rcases hp with hh | ⟨w,hw,rfl,eq⟩
  · have use := need x hq
    simp [hh.1,hh.2] at use
    exact use.2
  · exact flatWitness r w (List.all_eq_true.mp ok w hw) eq

private abbrev Move (m : Nat) := BitVec m × BitVec m × BitVec m

private def options {m : Nat} (W : List (BitVec m)) : List (Move m) :=
  (W.flatMap fun a => (a,a,~~~a) :: W.flatMap (fun b =>
    if a.toNat < b.toNat then [(a,b,a &&& b), (a,b,a ||| b)] else [])).filter fun s => !W.contains s.2.2

private theorem optionsHit {m : Nat} {W : List (BitVec m)} {a b c : BitVec m}
    (ha : a ∈ W) (hb : b ∈ W) (hf : c ∉ W) (g : act a b c) :
    (a,b,c) ∈ options W ∨ (b,a,c) ∈ options W := by
  have bin {x y : BitVec m} (hx : x ∈ W) (hy : y ∈ W) (lt : x.toNat < y.toNat)
      (val : c = x &&& y ∨ c = x ||| y) : (x,y,c) ∈ options W := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨x,hx,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y,hy,?_⟩)⟩,by simpa⟩
    rcases val with rfl | rfl <;> simp [lt]
  rcases g with h | h | ⟨rfl,rfl⟩
  · rcases lt_trichotomy a.toNat b.toNat with lt | eq | gt
    · exact Or.inl (bin ha hb lt (Or.inl h))
    · have : a = b := BitVec.eq_of_toNat_eq eq
      subst b
      simp [h,ha] at hf
    · exact Or.inr (bin hb ha gt (Or.inl (h.trans (BitVec.and_comm ..))))
  · rcases lt_trichotomy a.toNat b.toNat with lt | eq | gt
    · exact Or.inl (bin ha hb lt (Or.inr h))
    · have : a = b := BitVec.eq_of_toNat_eq eq
      subst b
      simp [h,ha] at hf
    · exact Or.inr (bin hb ha gt (Or.inr (h.trans (BitVec.or_comm ..))))
  · exact Or.inl (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,ha,List.mem_cons_self⟩,by simpa⟩)

private def dispatched {m : Nat} {t : BitVec m} {k} (W Q : List (BitVec m)) (ts : List (FTest m))
    (rs : List (Rule t k)) : List (Move m) → List Nat → Bool
  | [], [] => true
  | (a,b,c)::ss, i::is =>
    (rs.getD i (sizeR t k)).test (c::W) (nextQ Q ts a b c) && dispatched W Q ts rs ss is
  | _, _ => false

private theorem dispatchLaw {m : Nat} {t : BitVec m} {k} (W Q : List (BitVec m)) (ts : List (FTest m))
    (rs : List (Rule t k)) (ss : List (Move m)) (is : List Nat) (ok : dispatched W Q ts rs ss is = true)
    (a b c : BitVec m) (mem : (a,b,c) ∈ ss) (nd : (nextQ Q ts a b c).Nodup) : Need t (c::W) (nextQ Q ts a b c) k := by
  induction ss generalizing is with
  | nil => simp at mem
  | cons s ss ih =>
    cases is with
    | nil => contradiction
    | cons i is =>
      obtain ⟨u,v,w⟩ := s
      simp only [dispatched,Bool.and_eq_true] at ok
      obtain ⟨hh,ht⟩ := ok
      rcases List.mem_cons.mp mem with eq | hm
      · cases eq
        exact (rs.getD i (sizeR t k)).law _ _ hh nd
      · exact ih is ht hm

private theorem splitNeed {m : Nat} {t : BitVec m} {k} (W Q : List (BitVec m)) (ts : List (FTest m))
    (rs : List (Rule t k)) (is : List Nat) (ok : (decide Q.Nodup && !W.contains t && ts.all (FTest.ok t W) &&
      dispatched W Q ts rs (options W) is) = true) : Need t W Q (k+1) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,decide_eq_true_eq] at ok
  intro n SS cone need
  generalize he : W.toFinset = A at cone
  cases cone with
  | stop ht => exact False.elim (ok.1.1.2 (List.mem_toFinset.mp (he ▸ ht)))
  | @push _ d S a b c ha hb hf g tail used =>
    subst A
    rw [← List.toFinset_cons] at tail
    obtain ⟨⟨nd,nt⟩,ht⟩ := ok.1
    have nq : c ∉ Q := by
      intro hm
      rcases Finset.mem_insert.mp (need c hm) with rfl | hh
      · exact hf ha
      rcases Finset.mem_insert.mp hh with rfl | hh
      · exact hf hb
      · exact (Finset.mem_erase.mp hh).1 rfl
    have nd' (x y : BitVec m) : (nextQ Q ts x y c).Nodup := by
      apply List.nodup_cons.mpr
      exact ⟨fun hm => nq (List.mem_filter.mp hm).1,nd.filter _⟩
    have hit := optionsHit (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) (by simpa using hf) g
    rcases hit with h | h
    · exact Nat.succ_le_succ (dispatchLaw W Q ts rs _ is ok.2 a b c h (nd' a b) d S tail (nextNeeded tail used need ts ht))
    · have hn : ∀ x ∈ Q, x ∈ insert b (insert a (S.erase c)) := by simpa [Finset.insert_comm b a] using need
      exact Nat.succ_le_succ (dispatchLaw W Q ts rs _ is ok.2 b a c h (nd' b a) d S tail (nextNeeded tail used hn ts ht))

private theorem netInj {m : Nat} (p r : HcsNet m m) (inv : ∀ i, p.row (r.row i) = i) :
    Function.Injective (hcsPull p) := by
  intro x y he
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let j := r.row ⟨i,hi⟩
  have eq := congrArg (fun v : BitVec m => v.getLsbD j) he
  simpa only [hcsPullBit,j,inv] using eq

private theorem deltaInj {m : Nat} (d lo : Nat) (ok : ∀ i : Fin m, lo.testBit i = true →
      d + i.val < m ∧ (lo <<< d).testBit i = false) :
    Function.Injective (hcsPull (hcsDelta d lo ok)) :=
  netInj (hcsDelta d lo ok) (hcsDelta d lo ok) (by
    intro i
    apply Fin.ext
    simp only [hcsDelta]
    split
    · rename_i h
      have no2 : lo.testBit (d+i.val) = false := by
        by_contra! hh
        have hh' := (ok ⟨d+i.val,(ok i h).1⟩ (by simpa using hh)).2
        simp [Nat.testBit_shiftLeft,h] at hh'
      simp [no2,Nat.testBit_shiftLeft,h]
    · rename_i h
      split
      · rename_i hh
        have has := hh
        simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at has
        simp [has.2]
        omega
      · rfl)

private theorem composeInj {m : Nat} (a b : HcsNet m m)
    (ha : Function.Injective (hcsPull a)) (hb : Function.Injective (hcsPull b)) :
    Function.Injective (hcsPull (hcsCompose a b)) := by
  have eq (x : BitVec m) : hcsPull (hcsCompose a b) x = hcsPull b (hcsPull a x) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hcsPullBit _ _ ⟨i,hi⟩,hcsPullBit _ _ ⟨i,hi⟩,hcsPullBit]
    rfl
  intro x y he
  exact ha (hb ((eq x).symm.trans (he.trans (eq y))))

private theorem identInj {m : Nat} : Function.Injective (hcsPull (hcsIdent : HcsNet m m)) :=
  netInj _ hcsIdent (fun _ => rfl)

private theorem coneMap {m e : Nat} (p : HcsNet m e) (inj : Function.Injective (hcsPull p))
    {t W d S} (h : Cone t W d S) : Cone (hcsPull p t) (W.image (hcsPull p)) d (S.image (hcsPull p)) := by
  induction h with
  | stop ht =>
    simpa only [Finset.image_singleton] using Cone.stop (Finset.mem_image_of_mem (hcsPull p) ht)
  | @push W d S a b c ha hb hf g rest used ih =>
    rw [Finset.image_insert] at ih
    rw [Finset.image_insert,Finset.image_insert,Finset.image_erase inj]
    exact Cone.push (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
      (by simpa [inj.eq_iff] using hf) (actPull p g) ih (Finset.mem_image_of_mem _ used)

private def refR {m : Nat} {t : BitVec m} {k} (p : HcsNet m m) (inj : Function.Injective (hcsPull p))
    (same : hcsPull p t = t) (V R : List (BitVec m)) (done : Need t V R k) : Rule t k where
  test W Q :=
    let M := W.map (hcsPull p)
    M.all V.contains && V.all M.contains && R.all (Q.map (hcsPull p)).contains
  law W Q ok _ d S h need := by
    simp only [Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at ok
    have eq : W.toFinset.image (hcsPull p) = V.toFinset := by
      ext x
      simp only [Finset.mem_image,List.mem_toFinset]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ok.1.1 _ (List.mem_map_of_mem hy)
      · intro hx
        exact List.mem_map.mp (ok.1.2 x hx)
    have mapped := coneMap p inj h
    rw [same,eq] at mapped
    apply done d _ mapped
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (ok.2 x hx)
    exact Finset.mem_image_of_mem _ (need y hy)

private theorem stepLow {m : Nat} {t : BitVec m} (W : List (BitVec m)) (a b c : BitVec m) (k : Nat)
    (ok : (W.contains a && W.contains b && !W.contains c &&
      ((c == a &&& b) || (c == a ||| b) || (a == b && c == ~~~a))) = true)
    (h : hcsBound t W (k+1)) : hcsBound t (c::W) k := by
  simp only [Bool.and_eq_true,Bool.or_eq_true,List.contains_eq_mem,Bool.not_eq_true',decide_eq_true_eq,
    decide_eq_false_iff_not,beq_iff_eq] at ok
  obtain ⟨⟨⟨ha,hb⟩,hf⟩,g⟩ := ok
  have made : hcsMade W c := by
    rcases g with hh | ⟨_,hh⟩
    · exact Or.inr (Or.inr ⟨_, ha, _, hb, hh⟩)
    · exact Or.inr (Or.inl ⟨_,ha,hh⟩)
  intro d good
  have yes : hcsCan t (d+1) W = true := by
    rw [hcsCan,Bool.or_eq_true,List.any_eq_true]
    exact Or.inr ⟨_,hcsMadeMove W c made hf,good⟩
  exact Nat.le_of_succ_le_succ (h _ yes)

private def cutR {m e : Nat} {t : BitVec m} {k L : Nat} (p : HcsNet m e)
    (T : List (BitVec e)) (bases : 0 ∈ T ∧ BitVec.allOnes e ∈ T)
    (proper : flatB (hcsPull p t) = false) (low : hcsBound (hcsPull p t) T L) : Rule t k where
  test W Q :=
    let Z := Q.filter (fun x => flatB (hcsPull p x))
    decide (k ≤ L + Z.length) && W.all (fun x => T.contains (hcsPull p x))
  law W Q ok nd d S h need := by
    let F x := flatB (hcsPull p x)
    let Z := Q.filter F
    change (decide (k ≤ L + Z.length) && _) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at ok
    obtain ⟨j,hj,hcost⟩ := multiCharge p proper h T bases.1 bases.2
      (fun x hx => ok.2 x (List.mem_toFinset.mp hx))
    have hs : Z.toFinset ⊆ S.filter (fun v => F v = true) := by
      intro x hx
      obtain ⟨hq,hf⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      exact Finset.mem_filter.mpr ⟨need x hq,hf⟩
    have hc := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup (nd.filter F)] at hc
    change Z.length ≤ _ at hc
    change j + (S.filter (fun v => F v = true)).card ≤ d at hcost
    have := low j hj
    omega

private def chooseR {m : Nat} (t : BitVec m) (k : Nat) (i j : Fin m)
    (rs : List (BitVec m × Rule t k)) : Rule t k where
  test W Q := t.getLsbD i != t.getLsbD j &&
    Q.all (fun v => v.getLsbD i == v.getLsbD j) &&
    W.all (fun v => v.getLsbD i == v.getLsbD j || rs.any (fun s => s.1 == v)) &&
    rs.all (fun s => s.2.test W (s.1::Q))
  law W Q ok nd d S h req := by
    simp only [Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
      List.any_eq_true] at ok
    have ex : ∃ v ∈ S, (v : BitVec m).getLsbD i ≠ v.getLsbD j := by
      by_contra! no
      exact ok.1.1.1 (coneAgree h i j no)
    obtain ⟨v,hv,ne⟩ := ex
    obtain ⟨⟨x,r⟩,hr,eq⟩ := (ok.1.2 v (List.mem_toFinset.mp (coneSub h hv))).resolve_left ne
    change x = v at eq
    subst x
    have nodup : (v::Q).Nodup := List.nodup_cons.mpr ⟨fun hv => ne (ok.1.1.2 v hv),nd⟩
    exact r.law _ _ (ok.2 _ hr) nodup d S h (by simpa using And.intro hv req)

private def down {m : Nat} (v : BitVec m) (i j : Nat) := v.getLsbD i && !(v.getLsbD j)

private def Contact {m : Nat} (v : BitVec m) (S : Finset (BitVec m)) (i j : Nat) : Prop :=
  ∃ P N : BitVec m → Prop,
    (∀ x, P x → x ∈ S) ∧ (∀ x, N x → x ∈ S) ∧
    (∀ u, down v i u = true → ∃ x, P x ∧ down x i u = true) ∧
    (∀ u, down v u j = true → ∃ x, N x ∧ down x u j = true) ∧
    (∀ x y, P x → N x → P y → N y → x = y)

private theorem pairContact {m : Nat} {a b c : BitVec m} (g : c = a &&& b ∨ c = a ||| b)
    (i j : Nat) : Contact c {a,b} i j := by
  rcases g with rfl | rfl
  · let z := if a.getLsbD j then b else a
    refine ⟨fun x => x = a ∨ x = b, fun x => x = z, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; simpa using hx
    · rintro x rfl; cases ea : a.getLsbD j <;> simp [z,ea]
    · intro u h
      simp only [down,BitVec.getLsbD_and] at h
      cases ea : a.getLsbD u
      · exact ⟨a,Or.inl rfl,by simp_all [down]⟩
      · exact ⟨b,Or.inr rfl,by simp_all [down]⟩
    · intro u h
      refine ⟨z,rfl,?_⟩
      simp only [down,BitVec.getLsbD_and] at h
      cases ea : a.getLsbD j <;> simp_all [down,z]
    · intro x y _ ex _ ey; exact ex.trans ey.symm
  · let z := if a.getLsbD i then a else b
    refine ⟨fun x => x = z, fun x => x = a ∨ x = b, ?_, ?_, ?_, ?_, ?_⟩
    · rintro x rfl; cases ea : a.getLsbD i <;> simp [z,ea]
    · intro x hx; simpa using hx
    · intro u h
      refine ⟨z,rfl,?_⟩
      simp only [down,BitVec.getLsbD_or] at h
      cases ea : a.getLsbD i <;> simp_all [down,z]
    · intro u h
      simp only [down,BitVec.getLsbD_or] at h
      cases ea : a.getLsbD u
      · exact ⟨b,Or.inr rfl,by simp_all [down]⟩
      · exact ⟨a,Or.inl rfl,by simp_all [down]⟩
    · intro x y ex _ ey _; exact ex.trans ey.symm

private theorem spliceContact {m : Nat} {t c : BitVec m} {S A : Finset (BitVec m)} {i j}
    (h : Contact t S i j) (g : Contact c A i j) (sep : ∀ x ∈ A, x ∉ S.erase c) :
    Contact t (A ∪ S.erase c) i j := by
  obtain ⟨P,N,pS,nS,px,nx,uniq⟩ := h
  obtain ⟨B,C,bS,cS,bx,cx,uq⟩ := g
  let mix (p b : BitVec m → Prop) (x : BitVec m) := (p x ∧ x ≠ c) ∨ (p c ∧ b x)
  have sub (p b : BitVec m → Prop) (s : ∀ x, p x → x ∈ S) (a : ∀ x, b x → x ∈ A)
      (x : BitVec m) (h : mix p b x) : x ∈ A ∪ S.erase c := by
    rcases h with ⟨hp,ne⟩ | ⟨_,hb⟩
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,s x hp⟩)
    · exact Finset.mem_union_left _ (a x hb)
  have cross (x : BitVec m) (hp : mix P B x) (hn : mix N C x) :
      (P x ∧ N x ∧ x ≠ c) ∨ (P c ∧ N c ∧ B x ∧ C x) := by
    rcases hp with ⟨hp,ne⟩ | ⟨pc,hb⟩ <;> rcases hn with ⟨hn,en⟩ | ⟨nc,hc⟩
    · exact Or.inl ⟨hp,hn,ne⟩
    · exact False.elim (sep x (cS x hc) (Finset.mem_erase.mpr ⟨ne,pS x hp⟩))
    · exact False.elim (sep x (bS x hb) (Finset.mem_erase.mpr ⟨en,nS x hn⟩))
    · exact Or.inr ⟨pc,nc,hb,hc⟩
  refine ⟨mix P B,mix N C,sub P B pS bS,sub N C nS cS,?_,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx,ax⟩ := px u hu
    by_cases eq : x = c
    · subst x
      obtain ⟨y,hy,ay⟩ := bx u ax
      exact ⟨y,Or.inr ⟨hx,hy⟩,ay⟩
    · exact ⟨x,Or.inl ⟨hx,eq⟩,ax⟩
  · intro u hu
    obtain ⟨x,hx,ax⟩ := nx u hu
    by_cases eq : x = c
    · subst x
      obtain ⟨y,hy,ay⟩ := cx u ax
      exact ⟨y,Or.inr ⟨hx,hy⟩,ay⟩
    · exact ⟨x,Or.inl ⟨hx,eq⟩,ax⟩
  · intro x y px nx py ny
    rcases cross x px nx with ⟨px,nx,ex⟩ | ⟨pc,nc,bx,cx⟩ <;>
      rcases cross y py ny with ⟨py,ny,ey⟩ | ⟨pd,nd,back,cy⟩
    · exact uniq _ _ px nx py ny
    · exact False.elim (ex (uniq x c px nx pd nd))
    · exact False.elim (ey (uniq y c py ny pc nc))
    · exact uq _ _ bx cx back cy

private theorem tightContact {m : Nat} {t : BitVec m} {W d S} (h : Cone t W d S)
    (tight : d+1 ≤ S.card) (i j : Nat) : Contact t S i j := by
  induction h with
  | stop ht =>
    exact ⟨(· = t),(· = t),fun x hx => by simp [hx],fun x hx => by simp [hx],
      fun _ h => ⟨_,rfl,h⟩,fun _ h => ⟨_,rfl,h⟩,fun _ _ ex _ ey _ => ex.trans ey.symm⟩
  | @push W d S a b c ha hb hf g rest used ih =>
    have h1 := Finset.card_insert_le a (insert b (S.erase c))
    have h2 := Finset.card_insert_le b (S.erase c)
    have h3 := Finset.card_erase_add_one used
    have h4 := coneCard rest
    have newA : a ∉ insert b (S.erase c) := by
      intro old
      rw [Finset.insert_eq_of_mem old] at tight
      omega
    have newB : b ∉ S.erase c := by
      intro old
      rw [Finset.insert_eq_of_mem old] at tight h1
      omega
    have hgate : c = a &&& b ∨ c = a ||| b := by
      rcases g with eq | eq | ⟨rfl,_⟩
      · exact Or.inl eq
      · exact Or.inr eq
      · exact False.elim (newA (Finset.mem_insert_self ..))
    have sep : ∀ x ∈ ({a,b} : Finset _), x ∉ S.erase c := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact fun hh => newA (Finset.mem_insert_of_mem hh)
      · rcases Finset.mem_singleton.mp hx with rfl
        exact newB
    simpa using spliceContact (ih (by omega)) (pairContact hgate i j) sep

private theorem exactContacts {m : Nat} {t : BitVec m} {W Q : List (BitVec m)} {k d S}
    (h : Cone t W.toFinset d S) (req : ∀ x ∈ Q, x ∈ S) (short : d < k)
    (enough : k ≤ Q.length) (unique : Q.Nodup) (i j : Nat) : Contact t Q.toFinset i j := by
  have sub : Q.toFinset ⊆ S := fun x hx => req x (List.mem_toFinset.mp hx)
  have eq := List.toFinset_card_of_nodup unique
  have cap := coneCard h
  have enough' := Finset.card_le_card sub
  have same := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [same]
  exact tightContact h (by omega) i j

private def monoR {m : Nat} (t : BitVec m) (k i j : Nat) : Rule t k where
  test _ Q := decide (k ≤ Q.length) && down t i j && Q.all (fun v => !down v i j)
  law W Q ok nd d S h req := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at ok
    by_contra! short
    obtain ⟨P,N,sub,_,pos,_,_⟩ := exactContacts h req short ok.1.1 nd i j
    obtain ⟨x,hx,dx⟩ := pos j ok.1.2
    exact Bool.noConfusion ((ok.2 x (List.mem_toFinset.mp (sub x hx))).symm.trans dx)

private def onlyAt {m : Nat} (Q : List (BitVec m)) (t x : BitVec m) (r s : Nat) :=
  down t r s && Q.all (fun v => v == x || !down v r s)

private def forkR {m : Nat} (t : BitVec m) (k : Nat) (x y : BitVec m) (i a b j c e : Nat) : Rule t k where
  test _ Q := decide (k ≤ Q.length) && x != y &&
    onlyAt Q t x i a && onlyAt Q t y i b && onlyAt Q t x c j && onlyAt Q t y e j
  law W Q ok nodup d S h req := by
    simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨lim,neq⟩,xa⟩,yb⟩,xc⟩,ye⟩ := ok
    by_contra! short
    obtain ⟨P,N,pq,nq,pos,neg,one⟩ := exactContacts h req short lim nodup i j
    have forced {T : BitVec m → Prop} (sub : ∀ z, T z → z ∈ Q.toFinset) {z : BitVec m} {r s : Nat}
        (only : onlyAt Q t z r s = true) (cover : down t r s = true → ∃ v, T v ∧ down v r s = true) : T z := by
      simp only [onlyAt,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at only
      obtain ⟨v,hv,dv⟩ := cover only.1
      have eq := (only.2 v (List.mem_toFinset.mp (sub v hv))).resolve_right (by simp [dv])
      exact eq ▸ hv
    exact neq (one x y (forced pq xa (pos a)) (forced nq xc (neg c)) (forced pq yb (pos b)) (forced nq ye (neg e)))

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def hcsStep (l : List Bool) (g : Gate) : List Bool :=
  l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]

private def eightBits (u : Nat) (i : Fin 8) : Bool := u.testBit i

private theorem hcsKeep (a : List Bool) (v : Bool) (j : Nat) (hne : j ≠ a.length) :
    (a ++ [v]).getD j false = a.getD j false := by
  by_cases h : j < a.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]
  · have h₁ : a.length + 1 ≤ j := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa using h₁), List.getElem?_eq_none (by omega)]
private def hcsModels {m : Nat} (W : List (BitVec m)) (a : Fin m → List Bool) : Prop :=
  ∀ j : Nat, ∃ v ∈ W, ∀ r : Fin m, v.getLsbD r = (a r).getD j false

private theorem hcsGateColumn {m : Nat} (g : Gate) (W : List (BitVec m)) (z : 0 ∈ W)
    (a : Fin m → List Bool) (model : hcsModels W a)
    (allowed : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∃ c, hcsMade W c ∧ ∀ r : Fin m, c.getLsbD r =
      g.op.eval (g.inputs.map fun i => (a r).getD i false) := by
  have ho : g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := allowed.1
  have l := allowed.2
  rcases g with ⟨o, I⟩
  change o = GateOp.and ∨ o = GateOp.or ∨ o = GateOp.not at ho
  cases I with
  | nil =>
    rcases ho with h | h | h
    · exact ⟨~~~(0 : BitVec m), Or.inr (Or.inl ⟨0, z, rfl⟩), fun r => by simp [h, r.isLt, GateOp.eval]⟩
    · exact ⟨0, Or.inl z, fun r => by simp [h, GateOp.eval]⟩
    · exact ⟨~~~(0 : BitVec m), Or.inr (Or.inl ⟨0, z, rfl⟩), fun r => by simp [h, r.isLt, GateOp.eval]⟩
  | cons i I =>
    obtain ⟨x, hx, ex⟩ := model i
    cases I with
    | nil =>
      rcases ho with h | h | h
      · exact ⟨x, Or.inl hx, fun r => by simpa [h, GateOp.eval] using ex r⟩
      · exact ⟨x, Or.inl hx, fun r => by simpa [h, GateOp.eval] using ex r⟩
      · exact ⟨~~~x, Or.inr (Or.inl ⟨x, hx, rfl⟩), fun r => by
          simp only [BitVec.getLsbD_not, decide_eq_true r.isLt, Bool.true_and, ex]
          simp [h, GateOp.eval]⟩
    | cons j J =>
      have he : J = [] := by simpa using l
      subst J
      obtain ⟨y, hy, ey⟩ := model j
      rcases ho with h | h | h
      · exact ⟨x &&& y, Or.inr (Or.inr ⟨x, hx, y, hy, Or.inl rfl⟩), fun r => by
          simp only [BitVec.getLsbD_and, ex, ey]
          simp [h, GateOp.eval]⟩
      · exact ⟨x ||| y, Or.inr (Or.inr ⟨x, hx, y, hy, Or.inr rfl⟩), fun r => by
          simp only [BitVec.getLsbD_or, ex, ey]
          simp [h, GateOp.eval]⟩
      · exact ⟨~~~x, Or.inr (Or.inl ⟨x, hx, rfl⟩), fun r => by
          simp only [BitVec.getLsbD_not, decide_eq_true r.isLt, Bool.true_and, ex]
          simp [h, GateOp.eval]⟩

private theorem hcsModelStep {m : Nat} (g : Gate) (n : Nat) (a : Fin m → List Bool)
    (hn : ∀ r, (a r).length = n) (W : List (BitVec m)) (model : hcsModels W a)
    (c : BitVec m) (ec : ∀ r : Fin m, c.getLsbD r = g.op.eval (g.inputs.map fun i => (a r).getD i false))
    (T : List (BitVec m)) (inc : ∀ x ∈ W, x ∈ T) (hc : c ∈ T) :
    hcsModels T (fun r => hcsStep (a r) g) := by
  intro j
  by_cases h : j = n
  · subst j
    exact ⟨c, hc, fun r => by simpa [hcsStep, ← hn r] using ec r⟩
  · obtain ⟨v, hv, he⟩ := model j
    exact ⟨v, inc v hv, fun r => by simpa only [hcsStep, hcsKeep _ _ _ (hn r ▸ h)] using he r⟩

private theorem hcsComplete {m : Nat} (t : BitVec m) (gs : List Gate) (o n : Nat)
    (a : Fin m → List Bool) (hn : ∀ r, (a r).length = n) (W : List (BitVec m))
    (hz : 0 ∈ W) (hm : hcsModels W a)
    (ha : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (ht : ∀ r : Fin m, t.getLsbD r = (gs.foldl hcsStep (a r)).getD o false) :
    hcsCan t gs.length W = true := by
  induction gs generalizing W a n with
  | nil =>
    obtain ⟨v, hv, he⟩ := hm o
    have eq : t = v := BitVec.eq_of_getLsbD_eq fun i hi => (ht ⟨i, hi⟩).trans (he ⟨i, hi⟩).symm
    simpa [eq, hcsCan] using hv
  | cons g gs ih =>
    obtain ⟨c, made, ec⟩ := hcsGateColumn g W hz a hm (ha g List.mem_cons_self)
    have hl : ∀ r, (hcsStep (a r) g).length = n + 1 := fun r => by simp [hcsStep, hn]
    have ha' := fun g' (hg : g' ∈ gs) => ha g' (List.mem_cons_of_mem _ hg)
    by_cases hc : c ∈ W
    · have h := ih (n + 1) _ hl W hz (hcsModelStep g n a hn W hm c ec W (fun _ => id) hc) ha' ht
      exact hcsCanStep t gs.length W h
    · have inW := fun x (hx : x ∈ W) => List.mem_cons_of_mem c hx
      have h := ih (n + 1) _ hl (c :: W) (inW _ hz)
        (hcsModelStep g n a hn W hm c ec _ inW List.mem_cons_self) ha' ht
      rw [List.length_cons, hcsCan, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨c, hcsMadeMove W c made hc, h⟩

private theorem eightBridge {m : Nat} (t : BitVec m) (f : (Fin 8 → Bool) → Bool)
    (rows : Fin m → Nat) (cols : Fin 8 → BitVec m) (W : List (BitVec m))
    (hz : 0 ∈ W) (hc : ∀ j : Fin 8, cols j ∈ W)
    (ec : ∀ (j : Fin 8) (r : Fin m), (cols j).getLsbD r = eightBits (rows r) j)
    (et : ∀ r : Fin m, t.getLsbD r = f (eightBits (rows r)))
    (k : Nat) (bound : hcsBound t W k) :
    ∀ s, HasCircuitSize 8 f s → k ≤ s := by
  intro s ⟨C, fan, size, correct⟩
  let a := fun r : Fin m => List.ofFn (eightBits (rows r))
  have hm : hcsModels W a := by
    intro j
    by_cases hj : j < 8
    · exact ⟨cols ⟨j, hj⟩, hc _, fun r => by
        simpa only [a, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hj,
          Option.getD_some] using ec ⟨j, hj⟩ r⟩
    · exact ⟨0, hz, fun r => by
        simp only [a, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_right hj,
          Option.getD_none]
        simp⟩
  have yes := hcsComplete t C.gates C.output 8 a (fun r => by simp [a]) W hz hm fan
    (fun r => (et r).trans (correct (eightBits (rows r))).symm)
  exact (bound _ yes).trans size
private def v0 : List (BitVec 16) := [0,65535,43690,52428,61680,65280]

private def v1 : List (BitVec 8) := [0,255,170,204,240]

private def v2 : List (BitVec 8) := [170,204,240]

private def v3 : List (FTest 8) := [⟨170,20,1⟩,⟨204,18,2⟩,⟨240,6,4⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n3g4s0 : Need (232 : BitVec 8) v1 v2 4 := splitNeed v1 v2 v3 [monoR _ _ 3 2,sizeR _ _,monoR _ _ 3 1,monoR _ _ 5 1] [0,1,1,1,1,2,1,1,3] (by decide +kernel)

private def v4 : List (WTest 8) := [⟨170,2,3⟩,⟨204,1,3⟩,⟨240,1,5⟩]

private theorem threshold3Floor4 : hcsBound (232 : BitVec 8) v1 4 := rootBound (forceTests _ _ [] v4 _ (by decide) n3g4s0)

private def v5 : List (BitVec 8) := [15,0,255,170,204,240]

private theorem l1a3t2 : hcsBound (232 : BitVec 8) v5 3 := stepLow v1 240 240 15 _ (by decide) threshold3Floor4

private def v6 : HcsNet 16 16 := hcsIdent

private def v7 : HcsNet 16 16 := hcsDelta 4 240 (by decide)

private def v8 : HcsNet 16 8 := hcsCompose v7 (hcsSlice 8 (by decide))

private def v9 : Rule (59520 : BitVec 16) 4 := cutR v8 v5 (by decide) (by decide) l1a3t2

private def v10 : Rule (59520 : BitVec 16) 4 := chooseR _ _ 7 3 [(61680,monoR _ _ 11 3),(3855,monoR _ _ 7 3)]

private def v11 : List (BitVec 16) := [0,65535,43690,52428,61680,65280,255,3855]

private def v12 : List (BitVec 16) := [255,3855,43690,52428]

private def v13 : List (FTest 16) := [⟨43690,5184,1⟩,⟨52428,4640,2⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n4g7s0 : Need (59520 : BitVec 16) v11 v12 5 := splitNeed v11 v12 v13 [monoR _ _ 7 2,sizeR _ _,monoR _ _ 7 1,monoR _ _ 7 3,monoR _ _ 11 3,v9,v10] [0,1,1,1,1,1,1,2,1,1,1,1,1,1,3,3,3,3,4,3,5,6,3,3,3,3,3,3] (by decide +kernel)

private def v14 : HcsNet 16 16 := hcsDelta 3 2570 (by decide)

private def v15 : HcsNet 16 16 := hcsDelta 1 8738 (by decide)

private def v16 : HcsNet 16 16 := hcsCompose v14 v15

private theorem injv14 : Function.Injective (hcsPull v14) := deltaInj 3 2570 (by decide)

private theorem injv15 : Function.Injective (hcsPull v15) := deltaInj 1 8738 (by decide)

private theorem injv16 : Function.Injective (hcsPull v16) := composeInj v14 v15 injv14 injv15

private def v17 : Rule (59520 : BitVec 16) 5 := refR v16 injv16 (by decide) v11 v12 n4g7s0

private def v18 : HcsNet 16 16 := hcsDelta 2 3084 (by decide)

private theorem injv18 : Function.Injective (hcsPull v18) := deltaInj 2 3084 (by decide)

private def v19 : Rule (59520 : BitVec 16) 5 := refR v18 injv18 (by decide) v11 v12 n4g7s0

private theorem injv6 : Function.Injective (hcsPull v6) := identInj

private def v20 : Rule (59520 : BitVec 16) 5 := refR v6 injv6 (by decide) v11 v12 n4g7s0

private def v21 : HcsNet 16 8 := hcsCompose v6 (hcsSlice 8 (by decide))

private def v22 : Rule (59520 : BitVec 16) 5 := cutR v21 v1 (by decide) (by decide) threshold3Floor4

private def v23 : HcsNet 16 16 := hcsDelta 7 170 (by decide)

private def v24 : HcsNet 16 16 := hcsCompose v23 v15

private def v25 : HcsNet 16 16 := hcsCompose v24 v18

private def v26 : HcsNet 16 8 := hcsCompose v25 (hcsSlice 8 (by decide))

private def v27 : Rule (59520 : BitVec 16) 5 := cutR v26 v5 (by decide) (by decide) l1a3t2

private def v28 : HcsNet 16 16 := hcsDelta 6 204 (by decide)

private def v29 : HcsNet 16 16 := hcsCompose v28 v18

private def v30 : HcsNet 16 8 := hcsCompose v29 (hcsSlice 8 (by decide))

private def v31 : Rule (59520 : BitVec 16) 5 := cutR v30 v5 (by decide) (by decide) l1a3t2

private def v32 : Rule (59520 : BitVec 16) 5 := cutR v8 v5 (by decide) (by decide) l1a3t2

private def v33 : List (BitVec 16) := [0,65535,43690,52428,61680,65280,255]

private def v34 : List (BitVec 16) := [255,43690,52428,61680]

private def v35 : List (FTest 16) := [⟨43690,5184,1⟩,⟨52428,4640,2⟩,⟨61680,1544,4⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n4g7s1 : Need (59520 : BitVec 16) v33 v34 6 := splitNeed v33 v34 v35 [v17,monoR _ _ 11 3,monoR _ _ 14 6,v19,monoR _ _ 13 5,v20,v22,v27,v31,v32] [0,1,1,1,1,2,1,3,1,1,4,1,5,1,4,6,7,6,8,6,9] (by decide +kernel)

private theorem injv23 : Function.Injective (hcsPull v23) := deltaInj 7 170 (by decide)

private theorem injv24 : Function.Injective (hcsPull v24) := composeInj v23 v15 injv23 injv15

private theorem injv25 : Function.Injective (hcsPull v25) := composeInj v24 v18 injv24 injv18

private def v36 : Rule (59520 : BitVec 16) 6 := refR v25 injv25 (by decide) v33 v34 n4g7s1

private def v37 : Rule (59520 : BitVec 16) 5 := cutR v26 v1 (by decide) (by decide) threshold3Floor4

private def v38 : List (BitVec 16) := [0,65535,43690,52428,61680,65280,34952,41120,49344]

private def v39 : List (BitVec 16) := [34952,41120,49344,65280]

private def v40 : List (FTest 16) := [⟨65280,104,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n4g7s2 : Need (59520 : BitVec 16) v38 v39 4 := splitNeed v38 v39 v40 [sizeR _ _,monoR _ _ 11 8,forkR _ _ 43176 49344 7 6 5 8 13 14,forkR _ _ 41120 51400 7 6 5 8 13 14,monoR _ _ 13 8,forkR _ _ 34952 57568 7 6 3 8 11 14] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,3,0,0,0,0,0,4,5,0,0,0] (by decide +kernel)

private def v41 : Rule (59520 : BitVec 16) 4 := refR v6 injv6 (by decide) v38 v39 n4g7s2

private def v42 : List (BitVec 16) := [0,65535,43690,52428,61680,65280,34952,41120]

private def v43 : List (BitVec 16) := [34952,41120,52428,61680,65280]

private def v44 : List (FTest 16) := [⟨52428,4096,2⟩,⟨61680,1024,4⟩,⟨65280,104,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n4g7s3 : Need (59520 : BitVec 16) v42 v43 5 := splitNeed v42 v43 v44 [sizeR _ _,v41,forkR _ _ 41120 52428 7 6 5 12 13 14,monoR _ _ 11 10,forkR _ _ 43176 61680 7 6 3 10 11 14,forkR _ _ 34952 61680 7 6 3 10 11 14] [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,2,0,0,3,4,0,0,5,0,0] (by decide +kernel)

private def v45 : Rule (59520 : BitVec 16) 5 := refR v6 injv6 (by decide) v42 v43 n4g7s3

private theorem injv7 : Function.Injective (hcsPull v7) := deltaInj 4 240 (by decide)

private def v46 : Rule (59520 : BitVec 16) 5 := refR v7 injv7 (by decide) v42 v43 n4g7s3

private def v47 : Rule (59520 : BitVec 16) 5 := refR v15 injv15 (by decide) v42 v43 n4g7s3

private def v48 : HcsNet 16 16 := hcsCompose v15 v7

private theorem injv48 : Function.Injective (hcsPull v48) := composeInj v15 v7 injv15 injv7

private def v49 : Rule (59520 : BitVec 16) 5 := refR v48 injv48 (by decide) v42 v43 n4g7s3

private def v50 : List (BitVec 16) := [0,65535,43690,52428,61680,65280,34952]

private def v51 : List (BitVec 16) := [34952,43690,52428,61680,65280]

private def v52 : List (FTest 16) := [⟨43690,4096,1⟩,⟨52428,4096,2⟩,⟨61680,1544,4⟩,⟨65280,104,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n4g7s4 : Need (59520 : BitVec 16) v50 v51 6 := splitNeed v50 v51 v52 [monoR _ _ 13 12,v37,v45,sizeR _ _,v46,monoR _ _ 14 12,v47,v49,monoR _ _ 7 3,monoR _ _ 11 3,forkR _ _ 52428 61680 7 5 3 9 11 13,forkR _ _ 43690 52428 11 10 9 12 13 14,forkR _ _ 43690 52428 7 6 5 12 13 14] [0,1,2,3,4,3,5,6,3,7,3,8,3,3,9,10,11,12,12,11] (by decide +kernel)

private def v53 : Rule (59520 : BitVec 16) 6 := refR v6 injv6 (by decide) v50 v51 n4g7s4

private def v54 : Rule (59520 : BitVec 16) 6 := cutR v26 v1 (by decide) (by decide) threshold3Floor4

private def v55 : Rule (59520 : BitVec 16) 6 := refR v18 injv18 (by decide) v50 v51 n4g7s4

private def v56 : HcsNet 16 16 := hcsCompose v18 v28

private theorem injv28 : Function.Injective (hcsPull v28) := deltaInj 6 204 (by decide)

private theorem injv56 : Function.Injective (hcsPull v56) := composeInj v18 v28 injv18 injv28

private def v57 : Rule (59520 : BitVec 16) 6 := refR v56 injv56 (by decide) v50 v51 n4g7s4

private theorem injv29 : Function.Injective (hcsPull v29) := composeInj v28 v18 injv28 injv18

private def v58 : Rule (59520 : BitVec 16) 6 := refR v29 injv29 (by decide) v33 v34 n4g7s1

private def v59 : Rule (59520 : BitVec 16) 6 := refR v16 injv16 (by decide) v50 v51 n4g7s4

private def v60 : Rule (59520 : BitVec 16) 6 := cutR v30 v1 (by decide) (by decide) threshold3Floor4

private def v61 : HcsNet 16 16 := hcsCompose v16 v28

private theorem injv61 : Function.Injective (hcsPull v61) := composeInj v16 v28 injv16 injv28

private def v62 : Rule (59520 : BitVec 16) 6 := refR v61 injv61 (by decide) v50 v51 n4g7s4

private def v63 : Rule (59520 : BitVec 16) 6 := refR v7 injv7 (by decide) v33 v34 n4g7s1

private def v64 : HcsNet 16 16 := hcsCompose v14 v28

private theorem injv64 : Function.Injective (hcsPull v64) := composeInj v14 v28 injv14 injv28

private def v65 : Rule (59520 : BitVec 16) 6 := refR v64 injv64 (by decide) v50 v51 n4g7s4

private def v66 : Rule (59520 : BitVec 16) 6 := cutR v8 v1 (by decide) (by decide) threshold3Floor4

private def v67 : Rule (59520 : BitVec 16) 6 := refR v6 injv6 (by decide) v33 v34 n4g7s1

private def v68 : List (BitVec 16) := [43690,52428,61680,65280]

private def v69 : List (FTest 16) := [⟨43690,5184,1⟩,⟨52428,4640,2⟩,⟨61680,1544,4⟩,⟨65280,104,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n4g7s5 : Need (59520 : BitVec 16) v0 v68 7 := splitNeed v0 v68 v69 [v36,v53,v54,v55,v57,v58,v59,v60,v62,v63,v65,v66,v67] [0,1,2,3,2,4,2,5,6,7,8,7,9,10,11,12] (by decide +kernel)

private def v70 : List (WTest 16) := [⟨43690,6,7⟩,⟨52428,5,7⟩,⟨61680,3,7⟩,⟨65280,3,11⟩]

private theorem threshold4Floor7 : hcsBound (59520 : BitVec 16) v0 7 := rootBound (forceTests _ _ [] v70 _ (by decide) n4g7s5)

private def v71 : List (BitVec 16) := [255,0,65535,43690,52428,61680,65280]

private theorem l3a4t3 : hcsBound (59520 : BitVec 16) v71 6 := stepLow v0 65280 65280 255 _ (by decide) threshold4Floor7

private def v72 : List (BitVec 16) := [3855,255,0,65535,43690,52428,61680,65280]

private theorem l4a4t3 : hcsBound (59520 : BitVec 16) v72 5 := stepLow v71 61680 61680 3855 _ (by decide) l3a4t3

private def v73 : List (BitVec 16) := [13107,3855,255,0,65535,43690,52428,61680,65280]

private theorem l5a4t3 : hcsBound (59520 : BitVec 16) v73 4 := stepLow v72 52428 52428 13107 _ (by decide) l4a4t3

private def v74 : HcsNet 32 32 := hcsIdent

private def v75 : HcsNet 32 32 := hcsDelta 8 65280 (by decide)

private def v76 : HcsNet 32 16 := hcsCompose v75 (hcsSlice 16 (by decide))

private def v77 : Rule (3900735488 : BitVec 32) 5 := cutR v76 v73 (by decide) (by decide) l5a4t3

private def v78 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 15 7 [(4278255360,monoR _ _ 15 9),(16711935,monoR _ _ 15 1)]

private def v79 : HcsNet 32 32 := hcsDelta 12 61680 (by decide)

private def v80 : HcsNet 32 32 := hcsDelta 4 15728880 (by decide)

private def v81 : HcsNet 32 32 := hcsCompose v79 v80

private def v82 : HcsNet 32 16 := hcsCompose v81 (hcsSlice 16 (by decide))

private def v83 : Rule (3900735488 : BitVec 32) 5 := cutR v82 v73 (by decide) (by decide) l5a4t3

private def v84 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 15 11 [(4042322160,monoR _ _ 15 5),(252645135,monoR _ _ 15 1)]

private def v85 : HcsNet 32 32 := hcsDelta 14 52428 (by decide)

private def v86 : HcsNet 32 32 := hcsDelta 2 202116108 (by decide)

private def v87 : HcsNet 32 32 := hcsCompose v85 v86

private def v88 : HcsNet 32 32 := hcsCompose v87 v80

private def v89 : HcsNet 32 16 := hcsCompose v88 (hcsSlice 16 (by decide))

private def v90 : Rule (3900735488 : BitVec 32) 5 := cutR v89 v73 (by decide) (by decide) l5a4t3

private def v91 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 15 13 [(3435973836,monoR _ _ 15 3),(858993459,monoR _ _ 15 1)]

private def v92 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 23 19 [(4042322160,monoR _ _ 15 5),(252645135,monoR _ _ 15 1)]

private def v93 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 23 21 [(3435973836,monoR _ _ 15 3),(858993459,monoR _ _ 15 1)]

private def v94 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 27 25 [(3435973836,monoR _ _ 15 3),(858993459,monoR _ _ 15 1)]

private def v95 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,16711935,252645135,858993459]

private def v96 : List (BitVec 32) := [65535,16711935,252645135,858993459,2863311530]

private def v97 : List (FTest 32) := [⟨2863311530,339755008,1⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s0 : Need (3900735488 : BitVec 32) v95 v96 6 := splitNeed v95 v96 v97 [monoR _ _ 15 0,sizeR _ _,monoR _ _ 15 1,monoR _ _ 15 3,monoR _ _ 15 5,monoR _ _ 15 9,v77,v78,v83,v84,v90,v91,v92,v93,v94] [0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,3,2,4,2,5,2,6,7,8,9,10,11,2,2,2,2,2,2,2,2,8,12,10,13,2,2,2,2,2,2,2,2,10,14,2,2,2,2,2,2,2,2] (by decide +kernel)

private def v98 : HcsNet 32 32 := hcsDelta 1 572662306 (by decide)

private theorem injv98 : Function.Injective (hcsPull v98) := deltaInj 1 572662306 (by decide)

private def v99 : Rule (3900735488 : BitVec 32) 6 := refR v98 injv98 (by decide) v95 v96 n5g10s0

private theorem injv74 : Function.Injective (hcsPull v74) := identInj

private def v100 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v95 v96 n5g10s0

private def v101 : HcsNet 32 16 := hcsCompose v74 (hcsSlice 16 (by decide))

private def v102 : Rule (3900735488 : BitVec 32) 6 := cutR v101 v72 (by decide) (by decide) l4a4t3

private def v103 : HcsNet 32 32 := hcsDelta 15 43690 (by decide)

private def v104 : HcsNet 32 32 := hcsCompose v103 v98

private def v105 : HcsNet 32 32 := hcsCompose v104 v86

private def v106 : HcsNet 32 32 := hcsCompose v105 v80

private def v107 : HcsNet 32 16 := hcsCompose v106 (hcsSlice 16 (by decide))

private def v108 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v73 (by decide) (by decide) l5a4t3

private def v109 : Rule (3900735488 : BitVec 32) 6 := cutR v89 v73 (by decide) (by decide) l5a4t3

private def v110 : Rule (3900735488 : BitVec 32) 6 := cutR v82 v72 (by decide) (by decide) l4a4t3

private def v111 : HcsNet 32 32 := hcsCompose v80 v79

private def v112 : HcsNet 32 8 := hcsCompose v111 (hcsSlice 24 (by decide))

private def v113 : Rule (3900735488 : BitVec 32) 6 := cutR v112 v5 (by decide) (by decide) l1a3t2

private def v114 : Rule (3900735488 : BitVec 32) 6 := cutR v76 v72 (by decide) (by decide) l4a4t3

private def v115 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 15 7 [(4278255360,v114),(16711935,v114)]

private def v116 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 15 11 [(4042322160,v110),(252645135,v110)]

private def v117 : HcsNet 32 8 := hcsCompose v80 (hcsSlice 24 (by decide))

private def v118 : Rule (3900735488 : BitVec 32) 6 := cutR v117 v5 (by decide) (by decide) l1a3t2

private def v119 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 23 19 [(4042322160,v110),(252645135,v110)]

private def v120 : HcsNet 32 8 := hcsCompose v74 (hcsSlice 24 (by decide))

private def v121 : Rule (3900735488 : BitVec 32) 6 := cutR v120 v5 (by decide) (by decide) l1a3t2

private def v122 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,16711935,252645135]

private def v123 : List (BitVec 32) := [65535,16711935,252645135,2863311530,3435973836]

private def v124 : List (FTest 32) := [⟨2863311530,339755008,1⟩,⟨3435973836,304095232,2⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s1 : Need (3900735488 : BitVec 32) v122 v123 7 := splitNeed v122 v123 v124 [v99,monoR _ _ 15 3,monoR _ _ 15 7,monoR _ _ 15 11,v100,monoR _ _ 23 3,v102,v108,v109,v110,v113,v114,v115,v116,v118,v119,v121] [0,1,1,2,1,3,1,1,1,4,2,1,3,1,1,1,5,2,1,2,1,3,6,7,6,8,9,10,11,10,11,12,9,13,11,7,11,8,9,14,11,14,9,15,9,7,9,8,9,16,9,16] (by decide +kernel)

private def v125 : HcsNet 32 32 := hcsDelta 3 168430090 (by decide)

private def v126 : HcsNet 32 32 := hcsCompose v125 v98

private theorem injv125 : Function.Injective (hcsPull v125) := deltaInj 3 168430090 (by decide)

private theorem injv126 : Function.Injective (hcsPull v126) := composeInj v125 v98 injv125 injv98

private def v127 : Rule (3900735488 : BitVec 32) 7 := refR v126 injv126 (by decide) v122 v123 n5g10s1

private def v128 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v72 (by decide) (by decide) l4a4t3

private def v129 : Rule (3900735488 : BitVec 32) 6 := cutR v89 v72 (by decide) (by decide) l4a4t3

private def v130 : List (BitVec 16) := [34952,255,0,65535,43690,52428,61680,65280]

private theorem l6a4t3 : hcsBound (59520 : BitVec 16) v130 5 := stepLow v71 43690 52428 34952 _ (by decide) l3a4t3

private def v131 : Rule (3900735488 : BitVec 32) 6 := cutR v76 v130 (by decide) (by decide) l6a4t3

private def v132 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 15 7 [(4278255360,monoR _ _ 23 7),(16711935,monoR _ _ 15 7)]

private def v133 : Rule (3900735488 : BitVec 32) 6 := cutR v101 v130 (by decide) (by decide) l6a4t3

private def v134 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 23 7 [(4294901760,monoR _ _ 15 7),(65535,monoR _ _ 15 7)]

private def v135 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,16711935,2290649224]

private def v136 : List (BitVec 32) := [65535,16711935,2290649224,2863311530,3435973836,4042322160]

private def v137 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,101189632,4⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s2 : Need (3900735488 : BitVec 32) v135 v136 7 := splitNeed v135 v136 v137 [monoR _ _ 15 7,v128,sizeR _ _,monoR _ _ 23 7,monoR _ _ 15 3,v129,v131,v132,v133,v134] [0,1,0,2,3,2,0,2,0,0,2,3,2,0,2,4,2,2,2,2,2,2,0,1,0,5,0,0,3,0,6,7,8,9,0,1,0,5,0,0,0,0,6,7,0,0,0,3,0,0,0] (by decide +kernel)

private def v138 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v135 v136 n5g10s2

private def v139 : Rule (3900735488 : BitVec 32) 7 := cutR v107 v72 (by decide) (by decide) l4a4t3

private theorem injv86 : Function.Injective (hcsPull v86) := deltaInj 2 202116108 (by decide)

private def v140 : Rule (3900735488 : BitVec 32) 7 := refR v86 injv86 (by decide) v135 v136 n5g10s2

private def v141 : Rule (3900735488 : BitVec 32) 7 := cutR v76 v71 (by decide) (by decide) l3a4t3

private def v142 : Rule (3900735488 : BitVec 32) 7 := cutR v120 v1 (by decide) (by decide) threshold3Floor4

private def v143 : Rule (3900735488 : BitVec 32) 7 := cutR v101 v71 (by decide) (by decide) l3a4t3

private def v144 : Rule (3900735488 : BitVec 32) 7 := refR v86 injv86 (by decide) v122 v123 n5g10s1

private def v145 : Rule (3900735488 : BitVec 32) 7 := refR v126 injv126 (by decide) v135 v136 n5g10s2

private def v146 : Rule (3900735488 : BitVec 32) 7 := cutR v89 v72 (by decide) (by decide) l4a4t3

private def v147 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v122 v123 n5g10s1

private def v148 : Rule (3900735488 : BitVec 32) 7 := cutR v82 v72 (by decide) (by decide) l4a4t3

private def v149 : Rule (3900735488 : BitVec 32) 7 := chooseR _ _ 15 7 [(4278255360,v141),(16711935,v141)]

private def v150 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,16711935]

private def v151 : List (BitVec 32) := [65535,16711935,2863311530,3435973836,4042322160]

private def v152 : List (FTest 32) := [⟨2863311530,339755008,1⟩,⟨3435973836,304095232,2⟩,⟨4042322160,101189632,4⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s3 : Need (3900735488 : BitVec 32) v150 v151 8 := splitNeed v150 v151 v152 [v127,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149] [0,1,2,3,2,4,5,6,5,7,8,9,4,5,6,5,10,4,5,6,5,5,5,6,2,6,9,6,11,4,4,4,12,4,2,4,9,4,11,4,6] (by decide +kernel)

private def v153 : HcsNet 32 32 := hcsDelta 7 11141290 (by decide)

private def v154 : HcsNet 32 32 := hcsCompose v153 v98

private def v155 : HcsNet 32 32 := hcsCompose v154 v86

private theorem injv153 : Function.Injective (hcsPull v153) := deltaInj 7 11141290 (by decide)

private theorem injv154 : Function.Injective (hcsPull v154) := composeInj v153 v98 injv153 injv98

private theorem injv155 : Function.Injective (hcsPull v155) := composeInj v154 v86 injv154 injv86

private def v156 : Rule (3900735488 : BitVec 32) 8 := refR v155 injv155 (by decide) v150 v151 n5g10s3

private def v157 : Rule (3900735488 : BitVec 32) 7 := cutR v107 v71 (by decide) (by decide) l3a4t3

private def v158 : List (BitVec 16) := [34952,0,65535,43690,52428,61680,65280]

private theorem l7a4t3 : hcsBound (59520 : BitVec 16) v158 6 := stepLow v0 43690 52428 34952 _ (by decide) threshold4Floor7

private def v159 : List (BitVec 16) := [41120,34952,0,65535,43690,52428,61680,65280]

private theorem l8a4t3 : hcsBound (59520 : BitVec 16) v159 5 := stepLow v158 43690 61680 41120 _ (by decide) l7a4t3

private def v160 : List (BitVec 16) := [49344,41120,34952,0,65535,43690,52428,61680,65280]

private theorem l9a4t3 : hcsBound (59520 : BitVec 16) v160 4 := stepLow v159 52428 61680 49344 _ (by decide) l8a4t3

private def v161 : Rule (3900735488 : BitVec 32) 5 := cutR v101 v160 (by decide) (by decide) l9a4t3

private def v162 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 23 7 [(4294901760,forkR _ _ 2694881440 3233857728 15 14 13 24 29 30),(65535,monoR _ _ 23 7)]

private def v163 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 23 7 [(4294901760,forkR _ _ 2290649224 3233857728 15 14 11 24 27 30),(65535,monoR _ _ 23 7)]

private def v164 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 23 7 [(4294901760,forkR _ _ 2290649224 2694881440 15 13 11 24 27 29),(65535,monoR _ _ 23 7)]

private def v165 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v130 (by decide) (by decide) l6a4t3

private def v166 : Rule (3900735488 : BitVec 32) 5 := cutR v89 v130 (by decide) (by decide) l6a4t3

private def v167 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,2290649224,2694881440,3233857728]

private def v168 : List (BitVec 32) := [65535,2290649224,2694881440,3233857728,4278255360]

private def v169 : List (FTest 32) := [⟨4278255360,6815872,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s4 : Need (3900735488 : BitVec 32) v167 v168 6 := splitNeed v167 v168 v169 [sizeR _ _,monoR _ _ 23 7,monoR _ _ 15 7,v161,v162,v163,v164,monoR _ _ 29 13,v165,v166,monoR _ _ 27 11] [0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,2,0,0,1,1,1,1,1,1,1,1,3,4,3,5,3,6,1,1,1,1,1,7,1,8,9,8,8,1,1,1,1,1,10,1,8,8,1,1,1,10,1] (by decide +kernel)

private def v170 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v167 v168 n5g10s4

private def v171 : Rule (3900735488 : BitVec 32) 6 := cutR v89 v130 (by decide) (by decide) l6a4t3

private def v172 : Rule (3900735488 : BitVec 32) 6 := cutR v82 v130 (by decide) (by decide) l6a4t3

private def v173 : Rule (3900735488 : BitVec 32) 6 := cutR v101 v159 (by decide) (by decide) l8a4t3

private def v174 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 23 7 [(4294901760,forkR _ _ 2694881440 3435973836 15 14 13 28 29 30),(65535,monoR _ _ 23 7)]

private def v175 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 23 7 [(4294901760,forkR _ _ 2290649224 4042322160 15 14 11 26 27 30),(65535,monoR _ _ 23 7)]

private def v176 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,2290649224,2694881440]

private def v177 : List (BitVec 32) := [65535,2290649224,2694881440,3435973836,4042322160,4278255360]

private def v178 : List (FTest 32) := [⟨3435973836,268435456,2⟩,⟨4042322160,67108864,4⟩,⟨4278255360,6815872,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s5 : Need (3900735488 : BitVec 32) v176 v177 7 := splitNeed v176 v177 v178 [sizeR _ _,monoR _ _ 23 7,v170,monoR _ _ 29 13,monoR _ _ 27 11,monoR _ _ 15 7,v171,v172,v173,v174,v175] [0,1,1,0,0,0,0,1,2,0,1,0,3,0,1,1,0,4,0,5,0,0,1,1,1,6,1,7,1,1,8,9,8,10,1,1,7,1,1,3,1,6,6,1,1,6,1,1,4,1] (by decide +kernel)

private def v179 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v176 v177 n5g10s5

private theorem injv80 : Function.Injective (hcsPull v80) := deltaInj 4 15728880 (by decide)

private def v180 : Rule (3900735488 : BitVec 32) 7 := refR v80 injv80 (by decide) v176 v177 n5g10s5

private def v181 : Rule (3900735488 : BitVec 32) 7 := cutR v101 v158 (by decide) (by decide) l7a4t3

private def v182 : Rule (3900735488 : BitVec 32) 7 := cutR v89 v71 (by decide) (by decide) l3a4t3

private def v183 : Rule (3900735488 : BitVec 32) 7 := refR v98 injv98 (by decide) v176 v177 n5g10s5

private def v184 : HcsNet 32 32 := hcsCompose v98 v80

private theorem injv184 : Function.Injective (hcsPull v184) := composeInj v98 v80 injv98 injv80

private def v185 : Rule (3900735488 : BitVec 32) 7 := refR v184 injv184 (by decide) v176 v177 n5g10s5

private def v186 : Rule (3900735488 : BitVec 32) 7 := refR v80 injv80 (by decide) v135 v136 n5g10s2

private def v187 : Rule (3900735488 : BitVec 32) 7 := cutR v82 v130 (by decide) (by decide) l6a4t3

private def v188 : Rule (3900735488 : BitVec 32) 7 := cutR v76 v130 (by decide) (by decide) l6a4t3

private def v189 : Rule (3900735488 : BitVec 32) 7 := chooseR _ _ 23 7 [(4294901760,v181),(65535,v181)]

private def v190 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 23 7 [(4294901760,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27),(65535,monoR _ _ 23 7)]

private def v191 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,268374015,4026593280]

private def v192 : List (BitVec 32) := [65535,268374015,2863311530,3435973836,4042322160,4278255360]

private def v193 : List (FTest 32) := [⟨2863311530,339755008,1⟩,⟨3435973836,304095232,2⟩,⟨4042322160,524288,4⟩,⟨4278255360,524288,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s6 : Need (3900735488 : BitVec 32) v191 v192 7 := splitNeed v191 v192 v193 [monoR _ _ 15 14,sizeR _ _,monoR _ _ 23 7,monoR _ _ 15 13,monoR _ _ 15 11,v110,monoR _ _ 15 7,v113,v190,v121,v118,monoR _ _ 29 13] [0,1,1,2,1,2,1,1,1,1,1,3,2,1,2,1,1,1,1,1,4,5,4,1,6,6,1,2,2,2,2,2,7,2,7,7,8,2,2,2,2,2,2,9,10,11,2,1,1] (by decide +kernel)

private def v194 : HcsNet 32 32 := hcsDelta 6 13369548 (by decide)

private def v195 : HcsNet 32 32 := hcsCompose v125 v194

private theorem injv194 : Function.Injective (hcsPull v194) := deltaInj 6 13369548 (by decide)

private theorem injv195 : Function.Injective (hcsPull v195) := composeInj v125 v194 injv125 injv194

private def v196 : Rule (3900735488 : BitVec 32) 7 := refR v195 injv195 (by decide) v191 v192 n5g10s6

private def v197 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v130 (by decide) (by decide) l6a4t3

private def v198 : List (BitVec 16) := [32896,34952,0,65535,43690,52428,61680,65280]

private theorem l10a4t3 : hcsBound (59520 : BitVec 16) v198 5 := stepLow v158 34952 61680 32896 _ (by decide) l7a4t3

private def v199 : Rule (3900735488 : BitVec 32) 6 := cutR v101 v198 (by decide) (by decide) l10a4t3

private def v200 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 23 7 [(4294901760,forkR _ _ 3435973836 4042322160 15 13 11 25 27 29),(65535,monoR _ _ 23 7)]

private def v201 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,2155905152,2290649224]

private def v202 : List (BitVec 32) := [65535,2155905152,2863311530,3435973836,4042322160,4278255360]

private def v203 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,100663296,4⟩,⟨4278255360,6815872,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s7 : Need (3900735488 : BitVec 32) v201 v202 7 := splitNeed v201 v202 v203 [monoR _ _ 23 7,v197,sizeR _ _,monoR _ _ 30 14,monoR _ _ 29 13,monoR _ _ 27 11,monoR _ _ 15 7,v171,v172,v199,v200] [0,1,0,2,0,2,3,2,0,0,2,0,2,4,2,0,0,2,5,2,6,2,2,0,1,0,7,0,8,0,0,9,10,0,0,0,0,0,5,0,2,0,2,2,2,2] (by decide +kernel)

private def v204 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v201 v202 n5g10s7

private def v205 : Rule (3900735488 : BitVec 32) 7 := refR v80 injv80 (by decide) v201 v202 n5g10s7

private def v206 : HcsNet 32 8 := hcsCompose v155 (hcsSlice 24 (by decide))

private def v207 : Rule (3900735488 : BitVec 32) 7 := cutR v206 v1 (by decide) (by decide) threshold3Floor4

private def v208 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535,2290649224]

private def v209 : List (BitVec 32) := [65535,2290649224,2863311530,3435973836,4042322160,4278255360]

private def v210 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,101189632,4⟩,⟨4278255360,6815872,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s8 : Need (3900735488 : BitVec 32) v208 v209 8 := splitNeed v208 v209 v210 [v157,v179,monoR _ _ 23 7,v180,v181,v182,v183,v185,v186,monoR _ _ 27 11,v138,v187,v188,v189,v196,v204,v205,v207] [0,0,1,2,3,2,4,2,5,6,2,7,2,4,2,8,2,2,9,2,10,2,9,0,0,5,5,4,11,4,12,4,13,14,15,11,16,12,4,17] (by decide +kernel)

private def v211 : Rule (3900735488 : BitVec 32) 8 := refR v74 injv74 (by decide) v208 v209 n5g10s8

private def v212 : Rule (3900735488 : BitVec 32) 8 := cutR v107 v71 (by decide) (by decide) l3a4t3

private def v213 : Rule (3900735488 : BitVec 32) 8 := refR v86 injv86 (by decide) v208 v209 n5g10s8

private def v214 : HcsNet 32 32 := hcsCompose v86 v194

private theorem injv214 : Function.Injective (hcsPull v214) := composeInj v86 v194 injv86 injv194

private def v215 : Rule (3900735488 : BitVec 32) 8 := refR v214 injv214 (by decide) v208 v209 n5g10s8

private def v216 : Rule (3900735488 : BitVec 32) 8 := cutR v101 v0 (by decide) (by decide) threshold4Floor7

private def v217 : HcsNet 32 32 := hcsCompose v194 v86

private theorem injv217 : Function.Injective (hcsPull v217) := composeInj v194 v86 injv194 injv86

private def v218 : Rule (3900735488 : BitVec 32) 8 := refR v217 injv217 (by decide) v150 v151 n5g10s3

private def v219 : Rule (3900735488 : BitVec 32) 8 := refR v126 injv126 (by decide) v208 v209 n5g10s8

private def v220 : Rule (3900735488 : BitVec 32) 8 := cutR v89 v71 (by decide) (by decide) l3a4t3

private def v221 : HcsNet 32 32 := hcsCompose v126 v194

private theorem injv221 : Function.Injective (hcsPull v221) := composeInj v126 v194 injv126 injv194

private def v222 : Rule (3900735488 : BitVec 32) 8 := refR v221 injv221 (by decide) v208 v209 n5g10s8

private def v223 : Rule (3900735488 : BitVec 32) 8 := refR v80 injv80 (by decide) v150 v151 n5g10s3

private def v224 : Rule (3900735488 : BitVec 32) 8 := refR v195 injv195 (by decide) v208 v209 n5g10s8

private def v225 : Rule (3900735488 : BitVec 32) 8 := cutR v82 v71 (by decide) (by decide) l3a4t3

private def v226 : Rule (3900735488 : BitVec 32) 8 := refR v74 injv74 (by decide) v150 v151 n5g10s3

private def v227 : Rule (3900735488 : BitVec 32) 8 := cutR v76 v71 (by decide) (by decide) l3a4t3

private def v228 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,65535]

private def v229 : List (BitVec 32) := [65535,2863311530,3435973836,4042322160,4278255360]

private def v230 : List (FTest 32) := [⟨2863311530,339755008,1⟩,⟨3435973836,304095232,2⟩,⟨4042322160,101189632,4⟩,⟨4278255360,6815872,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s9 : Need (3900735488 : BitVec 32) v228 v229 9 := splitNeed v228 v229 v230 [v156,v211,v212,v213,v215,v216,v218,v219,v220,v222,v223,v224,v225,v226,v227] [0,1,2,3,2,4,2,5,5,6,7,8,9,8,5,5,10,11,12,5,5,13,5,5,5,2,5,8,5,12,5,14] (by decide +kernel)

private theorem injv103 : Function.Injective (hcsPull v103) := deltaInj 15 43690 (by decide)

private theorem injv104 : Function.Injective (hcsPull v104) := composeInj v103 v98 injv103 injv98

private theorem injv105 : Function.Injective (hcsPull v105) := composeInj v104 v86 injv104 injv86

private theorem injv106 : Function.Injective (hcsPull v106) := composeInj v105 v80 injv105 injv80

private def v231 : Rule (3900735488 : BitVec 32) 9 := refR v106 injv106 (by decide) v228 v229 n5g10s9

private def v232 : Rule (3900735488 : BitVec 32) 8 := cutR v107 v0 (by decide) (by decide) threshold4Floor7

private def v233 : Rule (3900735488 : BitVec 32) 7 := cutR v107 v0 (by decide) (by decide) threshold4Floor7

private def v234 : Rule (3900735488 : BitVec 32) 7 := cutR v89 v158 (by decide) (by decide) l7a4t3

private def v235 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v158 (by decide) (by decide) l7a4t3

private def v236 : HcsNet 32 32 := hcsCompose v153 v85

private def v237 : HcsNet 32 32 := hcsCompose v236 v125

private def v238 : HcsNet 32 32 := hcsCompose v237 v86

private def v239 : HcsNet 32 8 := hcsCompose v238 (hcsSlice 24 (by decide))

private def v240 : Rule (3900735488 : BitVec 32) 6 := cutR v239 v1 (by decide) (by decide) threshold3Floor4

private def v241 : Rule (3900735488 : BitVec 32) 6 := cutR v89 v158 (by decide) (by decide) l7a4t3

private def v242 : Rule (3900735488 : BitVec 32) 6 := cutR v82 v158 (by decide) (by decide) l7a4t3

private theorem injv75 : Function.Injective (hcsPull v75) := deltaInj 8 65280 (by decide)

private def v243 : Rule (3900735488 : BitVec 32) 6 := refR v75 injv75 (by decide) v167 v168 n5g10s4

private def v244 : Rule (3900735488 : BitVec 32) 5 := cutR v76 v160 (by decide) (by decide) l9a4t3

private def v245 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3233857728,4278190080]

private def v246 : List (BitVec 32) := [2290649224,2694881440,3233857728,4278190080,4278255360,4294901760]

private def v247 : List (FTest 32) := [⟨4278255360,128,8⟩,⟨4294901760,128,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s10 : Need (3900735488 : BitVec 32) v245 v246 6 := splitNeed v245 v246 v247 [sizeR _ _,v244,forkR _ _ 2694881440 3233857728 23 22 21 24 29 30,forkR _ _ 2694881440 3233857728 15 14 13 24 29 30,monoR _ _ 27 24,forkR _ _ 2829625512 3233857728 15 14 13 24 29 30,forkR _ _ 2694881440 3368601800 15 14 13 24 29 30,forkR _ _ 3233857728 4278255360 15 13 7 21 23 29,forkR _ _ 2290649224 3233857728 23 22 19 24 27 30,forkR _ _ 2290649224 3233857728 15 14 11 24 27 30,monoR _ _ 29 24,forkR _ _ 2290649224 3772834016 15 14 11 24 27 30,forkR _ _ 3233857728 4278255360 15 11 7 19 23 27,forkR _ _ 2290649224 2694881440 23 21 19 24 27 29,forkR _ _ 2290649224 2694881440 15 13 11 24 27 29,forkR _ _ 2694881440 4278255360 15 11 7 19 23 27,monoR _ _ 30 24] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,0,3,0,4,5,4,6,7,4,0,0,0,8,0,9,0,10,11,12,10,0,13,0,14,0,15,16,0] (by decide +kernel)

private def v248 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v245 v246 n5g10s10

private def v249 : Rule (3900735488 : BitVec 32) 6 := cutR v76 v160 (by decide) (by decide) l9a4t3

private def v250 : Rule (3900735488 : BitVec 32) 5 := cutR v120 v1 (by decide) (by decide) threshold3Floor4

private def v251 : Rule (3900735488 : BitVec 32) 5 := cutR v206 v5 (by decide) (by decide) l1a3t2

private def v252 : HcsNet 32 32 := hcsCompose v155 v79

private def v253 : HcsNet 32 8 := hcsCompose v252 (hcsSlice 24 (by decide))

private def v254 : Rule (3900735488 : BitVec 32) 5 := cutR v253 v5 (by decide) (by decide) l1a3t2

private def v255 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,16777215,2852170240,2863267840,4278190080]

private def v256 : List (BitVec 32) := [16777215,2852170240,2863267840,3435973836,4042322160]

private def v257 : List (FTest 32) := [⟨3435973836,304095232,2⟩,⟨4042322160,101189632,4⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s11 : Need (3900735488 : BitVec 32) v255 v256 6 := splitNeed v255 v256 v257 [sizeR _ _,monoR _ _ 15 13,monoR _ _ 15 11,monoR _ _ 30 6,v250,v251,v254,monoR _ _ 15 6,monoR _ _ 29 21,monoR _ _ 27 19,monoR _ _ 15 22,forkR _ _ 4042322160 4278233600 15 11 22 19 23 27,monoR _ _ 23 6,monoR _ _ 29 13,monoR _ _ 27 11,monoR _ _ 23 14,forkR _ _ 2852170240 4042322160 15 22 11 19 27 30] [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,3,3,3,3,3,3,3,4,5,4,6,7,8,7,9,7,7,10,4,4,7,11,12,13,12,14,12,12,15,12,16] (by decide +kernel)

private theorem injv85 : Function.Injective (hcsPull v85) := deltaInj 14 52428 (by decide)

private theorem injv236 : Function.Injective (hcsPull v236) := composeInj v153 v85 injv153 injv85

private theorem injv237 : Function.Injective (hcsPull v237) := composeInj v236 v125 injv236 injv125

private theorem injv238 : Function.Injective (hcsPull v238) := composeInj v237 v86 injv237 injv86

private def v258 : Rule (3900735488 : BitVec 32) 6 := refR v238 injv238 (by decide) v255 v256 n5g10s11

private def v259 : HcsNet 32 32 := hcsCompose v154 v79

private def v260 : HcsNet 32 8 := hcsCompose v259 (hcsSlice 24 (by decide))

private def v261 : Rule (3900735488 : BitVec 32) 6 := cutR v260 v1 (by decide) (by decide) threshold3Floor4

private def v262 : Rule (3900735488 : BitVec 32) 5 := cutR v76 v198 (by decide) (by decide) l10a4t3

private def v263 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v159 (by decide) (by decide) l8a4t3

private def v264 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2155905152,2290649224,2852170240,3422604288]

private def v265 : List (BitVec 32) := [2155905152,2852170240,3422604288,4042322160,4294901760]

private def v266 : List (FTest 32) := [⟨4042322160,100663296,4⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s12 : Need (3900735488 : BitVec 32) v264 v265 6 := splitNeed v264 v265 v266 [sizeR _ _,monoR _ _ 30 20,monoR _ _ 27 25,monoR _ _ 29 25,forkR _ _ 2852170240 3422604288 27 26 25 28 29 30,forkR _ _ 2852170240 3422604288 27 26 25 20 29 30,monoR _ _ 23 7,monoR _ _ 23 20,monoR _ _ 23 28,forkR _ _ 2852170240 3422604288 15 14 13 20 29 30,v262,forkR _ _ 2155905152 4294901760 23 28 7 11 15 30,monoR _ _ 29 20,forkR _ _ 3422604288 4294901760 27 25 11 7 15 29,forkR _ _ 2852170240 4294901760 27 26 11 7 15 30,monoR _ _ 27 26,forkR _ _ 2155905152 3422604288 15 14 7 20 23 30,v263,forkR _ _ 2155905152 2852170240 15 13 7 20 23 29] [0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,3,4,0,5,0,0,0,0,6,7,7,8,9,7,10,10,10,10,0,11,0,0,0,0,12,13,1,14,15,12,15,15,12,16,15,17,17,2,2,1,18,2] (by decide +kernel)

private def v267 : Rule (3900735488 : BitVec 32) 6 := refR v80 injv80 (by decide) v264 v265 n5g10s12

private theorem injv79 : Function.Injective (hcsPull v79) := deltaInj 12 61680 (by decide)

private theorem injv111 : Function.Injective (hcsPull v111) := composeInj v80 v79 injv80 injv79

private def v268 : Rule (3900735488 : BitVec 32) 6 := refR v111 injv111 (by decide) v264 v265 n5g10s12

private def v269 : Rule (3900735488 : BitVec 32) 6 := cutR v101 v160 (by decide) (by decide) l9a4t3

private theorem injv259 : Function.Injective (hcsPull v259) := composeInj v154 v79 injv154 injv79

private def v270 : Rule (3900735488 : BitVec 32) 6 := refR v259 injv259 (by decide) v255 v256 n5g10s11

private def v271 : Rule (3900735488 : BitVec 32) 6 := refR v217 injv217 (by decide) v264 v265 n5g10s12

private def v272 : HcsNet 32 32 := hcsCompose v217 v79

private theorem injv272 : Function.Injective (hcsPull v272) := composeInj v217 v79 injv217 injv79

private def v273 : Rule (3900735488 : BitVec 32) 6 := refR v272 injv272 (by decide) v264 v265 n5g10s12

private def v274 : HcsNet 32 32 := hcsCompose v194 v79

private theorem injv274 : Function.Injective (hcsPull v274) := composeInj v194 v79 injv194 injv79

private def v275 : Rule (3900735488 : BitVec 32) 6 := refR v274 injv274 (by decide) v255 v256 n5g10s11

private def v276 : Rule (3900735488 : BitVec 32) 6 := refR v155 injv155 (by decide) v264 v265 n5g10s12

private theorem injv252 : Function.Injective (hcsPull v252) := composeInj v155 v79 injv155 injv79

private def v277 : Rule (3900735488 : BitVec 32) 6 := refR v252 injv252 (by decide) v264 v265 n5g10s12

private def v278 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3233857728]

private def v279 : List (BitVec 32) := [2290649224,2694881440,3233857728,4278255360,4294901760]

private def v280 : List (FTest 32) := [⟨4278255360,6815872,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s13 : Need (3900735488 : BitVec 32) v278 v279 7 := splitNeed v278 v279 v280 [forkR _ _ 4278255360 4294901760 27 19 11 7 15 23,v235,v240,v241,v242,forkR _ _ 4278255360 4294901760 29 21 13 7 15 23,v243,v248,v249,v170,v258,v261,v267,v268,v269,v270,v271,v273,v275,v276,v277] [0,0,0,1,0,1,0,1,2,0,0,3,0,3,0,0,4,5,4,5,6,7,8,9,10,1,11,12,8,13,14,1,3,1,1,15,1,2,16,8,17,14,1,1,18,19,8,20,14] (by decide +kernel)

private def v281 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v278 v279 n5g10s13

private def v282 : List (BitVec 16) := [41120,0,65535,43690,52428,61680,65280]

private theorem l11a4t3 : hcsBound (59520 : BitVec 16) v282 6 := stepLow v0 43690 61680 41120 _ (by decide) threshold4Floor7

private def v283 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v282 (by decide) (by decide) l11a4t3

private def v284 : List (BitVec 16) := [49344,34952,0,65535,43690,52428,61680,65280]

private theorem l12a4t3 : hcsBound (59520 : BitVec 16) v284 5 := stepLow v158 52428 61680 49344 _ (by decide) l7a4t3

private def v285 : Rule (3900735488 : BitVec 32) 5 := cutR v89 v284 (by decide) (by decide) l12a4t3

private def v286 : List (BitVec 16) := [49344,41120,0,65535,43690,52428,61680,65280]

private theorem l13a4t3 : hcsBound (59520 : BitVec 16) v286 5 := stepLow v282 52428 61680 49344 _ (by decide) l11a4t3

private def v287 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v286 (by decide) (by decide) l13a4t3

private def v288 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 27 26 [(2863311530,monoR _ _ 23 21),(2290649224,monoR _ _ 29 21)]

private def v289 : List (BitVec 16) := [60138,49344,34952,0,65535,43690,52428,61680,65280]

private theorem l14a4t3 : hcsBound (59520 : BitVec 16) v289 4 := stepLow v284 43690 49344 60138 _ (by decide) l12a4t3

private def v290 : Rule (3900735488 : BitVec 32) 4 := cutR v82 v289 (by decide) (by decide) l14a4t3

private def v291 : List (BitVec 8) := [136,0,255,170,204,240]

private theorem l15a3t2 : hcsBound (232 : BitVec 8) v291 3 := stepLow v1 170 204 136 _ (by decide) threshold3Floor4

private def v292 : Rule (3900735488 : BitVec 32) 4 := cutR v260 v291 (by decide) (by decide) l15a3t2

private def v293 : Rule (3900735488 : BitVec 32) 4 := chooseR _ _ 15 14 [(2863311530,monoR _ _ 15 7),(2290649224,monoR _ _ 15 7),(2694881440,monoR _ _ 15 7)]

private def v294 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3422604288,3969908736,3969969312,4026593280]

private def v295 : List (BitVec 32) := [2290649224,3969908736,4026593280]

private def v296 : List (FTest 32) := []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s14 : Need (3900735488 : BitVec 32) v294 v295 4 := splitNeed v294 v295 v296 [sizeR _ _,monoR _ _ 30 12,monoR _ _ 23 3,monoR _ _ 30 21,monoR _ _ 15 3,monoR _ _ 29 12,monoR _ _ 29 21,monoR _ _ 15 12,monoR _ _ 27 21,monoR _ _ 23 21,monoR _ _ 15 28,monoR _ _ 15 13,monoR _ _ 15 14,twoR _ _,forkR _ _ 2290124928 4026593280 15 28 11 21 27 30,monoR _ _ 27 3,monoR _ _ 23 7,monoR _ _ 15 7,monoR _ _ 23 11,monoR _ _ 15 11,forkR _ _ 2290649224 3758153728 15 14 19 21 27 30,monoR _ _ 15 19] [0,0,0,0,0,0,0,0,0,1,2,0,0,3,4,0,0,0,0,0,0,5,2,0,0,6,4,0,0,0,0,0,0,0,0,7,8,7,9,7,7,10,8,11,9,12,13,13,14,11,13,13,0,0,0,0,0,0,0,0,15,16,3,17,0,0,0,0,0,2,18,6,19,2,15,16,2,18,13,13,0,0,0,0,0,0,20,17,4,4,21] (by decide +kernel)

private def v297 : Rule (3900735488 : BitVec 32) 4 := refR v74 injv74 (by decide) v294 v295 n5g10s14

private def v298 : List (BitVec 16) := [60652,49344,41120,0,65535,43690,52428,61680,65280]

private theorem l16a4t3 : hcsBound (59520 : BitVec 16) v298 4 := stepLow v286 41120 52428 60652 _ (by decide) l13a4t3

private def v299 : Rule (3900735488 : BitVec 32) 4 := cutR v107 v298 (by decide) (by decide) l16a4t3

private def v300 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3422604288,3969969312,4026593280]

private def v301 : List (BitVec 32) := [2290649224,3969969312,4026593280,4294901760]

private def v302 : List (FTest 32) := [⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s15 : Need (3900735488 : BitVec 32) v300 v301 5 := splitNeed v300 v301 v302 [sizeR _ _,monoR _ _ 30 28,monoR _ _ 23 19,monoR _ _ 30 21,monoR _ _ 15 7,monoR _ _ 29 28,monoR _ _ 29 21,monoR _ _ 23 7,monoR _ _ 15 13,monoR _ _ 27 21,monoR _ _ 23 21,monoR _ _ 15 14,v290,v292,v293,monoR _ _ 15 11,monoR _ _ 27 19,v297,v299] [0,0,0,0,0,0,0,0,0,1,2,3,4,0,0,0,0,0,0,5,2,6,4,0,0,0,0,0,0,0,7,8,9,8,10,8,8,10,9,8,10,11,12,13,13,14,0,0,0,0,0,0,0,0,3,4,0,0,0,0,0,6,15,2,16,5,2,5,17,2,18,13,4,4,6] (by decide +kernel)

private def v303 : Rule (3900735488 : BitVec 32) 5 := refR v86 injv86 (by decide) v300 v301 n5g10s15

private def v304 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 29 28 [(2863311530,monoR _ _ 23 19),(2694881440,monoR _ _ 27 19)]

private def v305 : Rule (3900735488 : BitVec 32) 5 := refR v74 injv74 (by decide) v300 v301 n5g10s15

private def v306 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3422604288,4026593280]

private def v307 : List (BitVec 32) := [2290649224,2694881440,3422604288,4026593280,4294901760]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s16 : Need (3900735488 : BitVec 32) v306 v307 6 := splitNeed v306 v307 v302 [sizeR _ _,monoR _ _ 30 28,monoR _ _ 27 19,monoR _ _ 30 26,monoR _ _ 29 21,monoR _ _ 23 7,monoR _ _ 23 21,monoR _ _ 27 26,forkR _ _ 2694881440 3422604288 15 14 13 19 23 27,v285,v287,v288,v303,monoR _ _ 23 19,monoR _ _ 29 28,forkR _ _ 2290649224 4026593280 15 14 11 21 23 29,v304,v305,forkR _ _ 2290649224 4026593280 15 13 7 21 23 29,forkR _ _ 2694881440 3422604288 15 11 7 19 23 27] [0,0,0,0,0,0,0,1,2,3,4,0,0,0,0,0,0,4,3,0,0,0,0,0,0,0,5,6,7,6,6,7,8,6,9,9,10,10,11,12,13,14,13,13,14,15,13,16,17,10,10,2,2,1,18,2,9,9,4,19,4] (by decide +kernel)

private def v308 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v306 v307 n5g10s16

private def v309 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3422604288,4042260480]

private def v310 : List (BitVec 32) := [2290649224,2694881440,3422604288,4042260480,4278255360,4294901760]

private def v311 : List (FTest 32) := [⟨4278255360,2097152,8⟩,⟨4294901760,2048,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s17 : Need (3900735488 : BitVec 32) v309 v310 6 := splitNeed v309 v310 v311 [sizeR _ _,forkR _ _ 2694881440 3422604288 15 11 7 28 29 30,monoR _ _ 27 26,forkR _ _ 2694881440 3422604288 15 26 13 28 29 30,monoR _ _ 15 11,monoR _ _ 23 21,forkR _ _ 2290649224 4042260480 23 28 19 26 27 30,monoR _ _ 29 28,forkR _ _ 2290649224 4278255360 15 13 7 21 23 29,forkR _ _ 2694881440 4278255360 15 11 7 19 23 27,monoR _ _ 30 26,forkR _ _ 2694881440 3422604288 15 11 7 19 23 27] [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,2,3,0,2,4,5,2,2,5,0,0,0,6,0,0,7,7,4,4,7,0,0,0,8,0,9,10,0,11,0] (by decide +kernel)

private def v312 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v309 v310 n5g10s17

private def v313 : Rule (3900735488 : BitVec 32) 6 := refR v184 injv184 (by decide) v309 v310 n5g10s17

private def v314 : Rule (3900735488 : BitVec 32) 6 := cutR v82 v284 (by decide) (by decide) l12a4t3

private def v315 : Rule (3900735488 : BitVec 32) 6 := cutR v76 v159 (by decide) (by decide) l8a4t3

private def v316 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 27 25 [(3435973836,monoR _ _ 29 25),(2290649224,monoR _ _ 29 25)]

private def v317 : Rule (3900735488 : BitVec 32) 5 := cutR v89 v160 (by decide) (by decide) l9a4t3

private def v318 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v284 (by decide) (by decide) l12a4t3

private def v319 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2155905152,2290649224,2852170240,4026593280]

private def v320 : List (BitVec 32) := [2155905152,2852170240,3435973836,4026593280,4294901760]

private def v321 : List (FTest 32) := [⟨3435973836,268435456,2⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s18 : Need (3900735488 : BitVec 32) v319 v320 6 := splitNeed v319 v320 v321 [sizeR _ _,monoR _ _ 27 25,monoR _ _ 30 18,monoR _ _ 29 25,forkR _ _ 2852170240 3422604288 27 26 25 28 29 30,forkR _ _ 2852170240 3435921408 27 26 25 28 29 30,v316,monoR _ _ 23 7,monoR _ _ 23 18,monoR _ _ 23 26,forkR _ _ 2852170240 4026593280 15 14 11 18 27 30,v262,monoR _ _ 29 28,monoR _ _ 27 19,monoR _ _ 30 19,monoR _ _ 27 18,v317,monoR _ _ 27 22,forkR _ _ 2155905152 4026593280 15 14 7 18 23 30,v318,forkR _ _ 2155905152 2852170240 15 11 7 18 23 27] [0,1,0,0,0,0,0,2,3,1,1,0,4,0,5,0,6,2,0,0,0,0,0,0,0,7,8,8,9,10,8,11,11,11,11,0,0,0,0,0,0,12,13,3,14,15,12,16,15,17,18,15,19,19,3,20,3] (by decide +kernel)

private def v322 : Rule (3900735488 : BitVec 32) 6 := refR v217 injv217 (by decide) v319 v320 n5g10s18

private def v323 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 29 28 [(2863311530,monoR _ _ 30 28),(2694881440,monoR _ _ 30 28)]

private def v324 : Rule (3900735488 : BitVec 32) 5 := cutR v260 v291 (by decide) (by decide) l15a3t2

private def v325 : HcsNet 32 8 := hcsCompose v272 (hcsSlice 24 (by decide))

private def v326 : Rule (3900735488 : BitVec 32) 5 := cutR v325 v291 (by decide) (by decide) l15a3t2

private def v327 : Rule (3900735488 : BitVec 32) 5 := cutR v82 v289 (by decide) (by decide) l14a4t3

private def v328 : List (BitVec 16) := [60652,41120,0,65535,43690,52428,61680,65280]

private theorem l17a4t3 : hcsBound (59520 : BitVec 16) v328 5 := stepLow v282 41120 52428 60652 _ (by decide) l11a4t3

private def v329 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v328 (by decide) (by decide) l17a4t3

private def v330 : List (BitVec 16) := [63736,34952,0,65535,43690,52428,61680,65280]

private theorem l18a4t3 : hcsBound (59520 : BitVec 16) v330 5 := stepLow v158 34952 61680 63736 _ (by decide) l7a4t3

private def v331 : Rule (3900735488 : BitVec 32) 5 := cutR v89 v330 (by decide) (by decide) l18a4t3

private def v332 : Rule (3900735488 : BitVec 32) 4 := cutR v325 v291 (by decide) (by decide) l15a3t2

private def v333 : Rule (3900735488 : BitVec 32) 4 := chooseR _ _ 29 13 [(4294901760,monoR _ _ 15 12),(3969908736,monoR _ _ 15 12)]

private def v334 : Rule (3900735488 : BitVec 32) 4 := chooseR _ _ 27 26 [(2863311530,monoR _ _ 23 7),(2290649224,monoR _ _ 23 7)]

private def v335 : Rule (3900735488 : BitVec 32) 4 := chooseR _ _ 15 11 [(4042322160,monoR _ _ 27 11),(2694881440,monoR _ _ 27 11)]

private def v336 : Rule (3900735488 : BitVec 32) 4 := chooseR _ _ 15 7 [(4278255360,monoR _ _ 23 7),(3422604288,monoR _ _ 23 7)]

private def v337 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3422604288,3969908736,3969969312]

private def v338 : List (BitVec 32) := [2290649224,3969908736,4042322160,4278255360]

private def v339 : List (FTest 32) := [⟨4042322160,67108864,4⟩,⟨4278255360,2097152,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s19 : Need (3900735488 : BitVec 32) v337 v338 5 := splitNeed v337 v338 v339 [sizeR _ _,monoR _ _ 15 11,monoR _ _ 30 21,monoR _ _ 30 12,monoR _ _ 23 7,monoR _ _ 29 26,monoR _ _ 15 7,monoR _ _ 29 12,v297,monoR _ _ 15 12,monoR _ _ 27 26,v292,monoR _ _ 23 21,v332,monoR _ _ 15 28,monoR _ _ 15 13,monoR _ _ 15 14,v333,v334,forkR _ _ 2290124928 4278255360 15 28 7 21 23 30,monoR _ _ 27 11,v335,v336,forkR _ _ 2290649224 4278255360 15 14 7 21 23 30,forkR _ _ 2290649224 3959483392 15 14 7 21 23 30] [0,0,1,2,0,0,0,0,0,3,4,0,0,0,5,0,6,0,0,7,4,0,0,1,8,0,1,0,6,6,0,0,9,10,11,12,13,9,14,10,15,12,16,17,18,19,15,0,0,0,2,0,0,0,0,20,4,0,5,0,0,0,4,20,4,21,4,22,20,0,23,0,24,0,0] (by decide +kernel)

private def v340 : Rule (3900735488 : BitVec 32) 5 := refR v74 injv74 (by decide) v337 v338 n5g10s19

private def v341 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3422604288,3969969312]

private def v342 : List (BitVec 32) := [2290649224,3969969312,4042322160,4278255360,4294901760]

private def v343 : List (FTest 32) := [⟨4042322160,67108864,4⟩,⟨4278255360,2097152,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s20 : Need (3900735488 : BitVec 32) v341 v342 6 := splitNeed v341 v342 v343 [sizeR _ _,monoR _ _ 15 11,monoR _ _ 30 21,monoR _ _ 30 28,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,monoR _ _ 29 26,monoR _ _ 15 7,monoR _ _ 29 28,v305,monoR _ _ 23 7,monoR _ _ 15 13,monoR _ _ 27 26,v324,monoR _ _ 23 21,v326,monoR _ _ 15 14,v327,v329,v331,v340] [0,0,1,2,0,0,0,0,0,3,4,0,5,0,6,0,0,7,4,1,8,0,1,0,6,6,0,9,10,11,12,13,14,10,13,11,10,13,15,16,12,0,0,0,2,0,0,0,0,0,5,0,0,0,7,17,7,18,7,19,7] (by decide +kernel)

private def v344 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v341 v342 n5g10s20

private def v345 : Rule (3900735488 : BitVec 32) 6 := refR v154 injv154 (by decide) v319 v320 n5g10s18

private def v346 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,3422604288]

private def v347 : List (BitVec 32) := [2290649224,2694881440,3422604288,4042322160,4278255360,4294901760]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s21 : Need (3900735488 : BitVec 32) v346 v347 7 := splitNeed v346 v347 v343 [sizeR _ _,forkR _ _ 2694881440 4294901760 23 19 7 11 15 30,v283,monoR _ _ 30 28,forkR _ _ 2290649224 4278255360 15 13 7 21 23 30,v241,forkR _ _ 3422604288 4294901760 27 19 11 7 15 29,monoR _ _ 30 26,v308,v312,monoR _ _ 29 21,v313,monoR _ _ 23 7,monoR _ _ 23 21,monoR _ _ 27 26,v314,v315,forkR _ _ 2694881440 3422604288 15 14 13 28 29 30,monoR _ _ 29 28,forkR _ _ 2290649224 4042322160 15 14 11 26 27 30,v322,v323,v344,v345,forkR _ _ 2290649224 4278255360 15 13 7 21 23 29] [0,0,1,2,0,0,0,3,4,0,5,0,6,0,0,7,8,0,9,0,10,11,0,12,13,14,15,13,16,17,13,5,5,2,2,18,18,19,20,18,19,18,21,22,3,23,3,24,3] (by decide +kernel)

private def v348 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v346 v347 n5g10s21

private def v349 : Rule (3900735488 : BitVec 32) 7 := refR v75 injv75 (by decide) v346 v347 n5g10s21

private def v350 : Rule (3900735488 : BitVec 32) 7 := cutR v82 v158 (by decide) (by decide) l7a4t3

private def v351 : Rule (3900735488 : BitVec 32) 7 := refR v86 injv86 (by decide) v346 v347 n5g10s21

private def v352 : HcsNet 32 32 := hcsCompose v86 v75

private theorem injv352 : Function.Injective (hcsPull v352) := composeInj v86 v75 injv86 injv75

private def v353 : Rule (3900735488 : BitVec 32) 7 := refR v352 injv352 (by decide) v346 v347 n5g10s21

private def v354 : Rule (3900735488 : BitVec 32) 7 := refR v75 injv75 (by decide) v176 v177 n5g10s5

private def v355 : HcsNet 32 32 := hcsCompose v184 v79

private theorem injv355 : Function.Injective (hcsPull v355) := composeInj v184 v79 injv184 injv79

private def v356 : Rule (3900735488 : BitVec 32) 6 := refR v355 injv355 (by decide) v309 v310 n5g10s17

private def v357 : HcsNet 32 32 := hcsCompose v98 v153

private def v358 : HcsNet 32 32 := hcsCompose v357 v125

private theorem injv357 : Function.Injective (hcsPull v357) := composeInj v98 v153 injv98 injv153

private theorem injv358 : Function.Injective (hcsPull v358) := composeInj v357 v125 injv357 injv125

private def v359 : Rule (3900735488 : BitVec 32) 6 := refR v358 injv358 (by decide) v309 v310 n5g10s17

private def v360 : HcsNet 32 32 := hcsCompose v358 v79

private theorem injv360 : Function.Injective (hcsPull v360) := composeInj v358 v79 injv358 injv79

private def v361 : Rule (3900735488 : BitVec 32) 6 := refR v360 injv360 (by decide) v309 v310 n5g10s17

private def v362 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440,4278190080]

private def v363 : List (BitVec 32) := [2290649224,2694881440,3435973836,4042322160,4278190080,4278255360,4294901760]

private def v364 : List (FTest 32) := [⟨3435973836,268435456,2⟩,⟨4042322160,67108864,4⟩,⟨4278255360,128,8⟩,⟨4294901760,128,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s22 : Need (3900735488 : BitVec 32) v362 v363 7 := splitNeed v362 v363 v364 [sizeR _ _,v248,v313,v356,forkR _ _ 2290649224 4278255360 15 13 7 21 23 29,v359,v361,forkR _ _ 2694881440 4278255360 15 11 7 19 23 27,v315,forkR _ _ 2694881440 3435973836 15 14 13 28 29 30,forkR _ _ 2694881440 3435973836 23 22 21 28 29 30,monoR _ _ 27 26,forkR _ _ 2829625512 4042322160 15 14 11 26 27 30,forkR _ _ 3435973836 4278255360 15 13 7 21 23 29,forkR _ _ 2290649224 4042322160 15 14 11 26 27 30,forkR _ _ 2290649224 4042322160 23 22 19 26 27 30,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,monoR _ _ 29 28] [0,0,0,0,0,0,0,0,0,0,1,0,2,0,3,0,4,0,0,5,0,6,0,7,0,0,8,0,0,0,9,10,0,9,0,11,12,13,11,0,0,14,15,0,14,0,16,17,0] (by decide +kernel)

private def v365 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v362 v363 n5g10s22

private def v366 : Rule (3900735488 : BitVec 32) 7 := cutR v76 v159 (by decide) (by decide) l8a4t3

private def v367 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v255 v256 n5g10s11

private def v368 : Rule (3900735488 : BitVec 32) 6 := cutR v120 v1 (by decide) (by decide) threshold3Floor4

private def v369 : Rule (3900735488 : BitVec 32) 6 := cutR v76 v71 (by decide) (by decide) l3a4t3

private def v370 : Rule (3900735488 : BitVec 32) 6 := cutR v206 v5 (by decide) (by decide) l1a3t2

private def v371 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,16777215,2852170240,4278190080]

private def v372 : List (BitVec 32) := [16777215,2852170240,2863311530,3435973836,4042322160,4294901760]

private def v373 : List (FTest 32) := [⟨2863311530,4194304,1⟩,⟨3435973836,304095232,2⟩,⟨4042322160,101189632,4⟩,⟨4294901760,128,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s23 : Need (3900735488 : BitVec 32) v371 v372 7 := splitNeed v371 v372 v373 [monoR _ _ 23 22,monoR _ _ 30 22,sizeR _ _,forkR _ _ 2852170240 4042322160 15 14 11 19 27 30,v367,forkR _ _ 2852170240 4042322160 15 7 11 19 27 30,monoR _ _ 15 13,monoR _ _ 29 13,monoR _ _ 15 11,monoR _ _ 27 11,monoR _ _ 23 7,v368,v369,v370,monoR _ _ 15 7,monoR _ _ 29 21,monoR _ _ 27 19,forkR _ _ 4042322160 4278233600 15 11 7 19 23 27] [0,1,2,1,2,3,4,2,2,5,6,2,2,2,2,7,2,2,2,8,2,2,9,2,2,2,2,9,10,11,1,1,1,1,1,1,12,11,13,14,15,14,16,14,14,11,14,17] (by decide +kernel)

private def v374 : Rule (3900735488 : BitVec 32) 7 := refR v238 injv238 (by decide) v371 v372 n5g10s23

private def v375 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v264 v265 n5g10s12

private def v376 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v319 v320 n5g10s18

private def v377 : Rule (3900735488 : BitVec 32) 6 := cutR v76 v198 (by decide) (by decide) l10a4t3

private def v378 : Rule (3900735488 : BitVec 32) 6 := cutR v89 v159 (by decide) (by decide) l8a4t3

private def v379 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2155905152,2290649224,2852170240]

private def v380 : List (BitVec 32) := [2155905152,2852170240,3435973836,4042322160,4278255360,4294901760]

private def v381 : List (FTest 32) := [⟨3435973836,268435456,2⟩,⟨4042322160,100663296,4⟩,⟨4278255360,4194304,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s24 : Need (3900735488 : BitVec 32) v379 v380 7 := splitNeed v379 v380 v381 [sizeR _ _,monoR _ _ 27 25,forkR _ _ 2852170240 4294901760 27 26 11 7 15 30,v375,forkR _ _ 2852170240 3435921408 27 26 25 28 29 30,monoR _ _ 29 25,v376,forkR _ _ 2852170240 3435973836 27 26 25 28 29 30,monoR _ _ 30 22,monoR _ _ 23 7,monoR _ _ 23 22,v377,forkR _ _ 3435973836 4042322160 15 13 11 25 27 29,forkR _ _ 2155905152 4294901760 23 22 7 11 15 30,monoR _ _ 29 28,forkR _ _ 4278255360 4294901760 27 19 11 7 15 23,monoR _ _ 27 26,v378,forkR _ _ 2155905152 4278255360 15 14 7 22 23 30] [0,1,0,0,2,0,0,1,1,0,3,0,4,0,5,6,0,7,0,8,7,0,9,10,10,11,12,10,11,11,0,13,0,2,0,0,14,15,16,14,17,16,14,18,16] (by decide +kernel)

private def v382 : Rule (3900735488 : BitVec 32) 7 := refR v80 injv80 (by decide) v379 v380 n5g10s24

private def v383 : Rule (3900735488 : BitVec 32) 7 := refR v111 injv111 (by decide) v379 v380 n5g10s24

private def v384 : Rule (3900735488 : BitVec 32) 7 := cutR v101 v159 (by decide) (by decide) l8a4t3

private def v385 : Rule (3900735488 : BitVec 32) 7 := refR v259 injv259 (by decide) v371 v372 n5g10s23

private def v386 : Rule (3900735488 : BitVec 32) 7 := refR v217 injv217 (by decide) v379 v380 n5g10s24

private def v387 : Rule (3900735488 : BitVec 32) 7 := refR v272 injv272 (by decide) v379 v380 n5g10s24

private def v388 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,2694881440]

private def v389 : List (BitVec 32) := [2290649224,2694881440,3435973836,4042322160,4278255360,4294901760]

private def v390 : List (FTest 32) := [⟨3435973836,268435456,2⟩,⟨4042322160,67108864,4⟩,⟨4278255360,6815872,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s25 : Need (3900735488 : BitVec 32) v388 v389 8 := splitNeed v388 v389 v390 [forkR _ _ 4278255360 4294901760 27 19 11 7 15 23,v233,v234,v281,v348,v349,v350,v351,forkR _ _ 4278255360 4294901760 29 21 13 7 15 23,v353,v354,v365,v366,v179,v374,v382,v383,v384,v385,v386,v387] [0,1,1,1,0,1,0,2,3,0,4,0,5,0,6,7,8,9,8,10,11,12,13,14,2,6,15,12,16,17,2,2,18,2,2,19,12,20,17] (by decide +kernel)

private def v391 : Rule (3900735488 : BitVec 32) 8 := refR v74 injv74 (by decide) v388 v389 n5g10s25

private def v392 : Rule (3900735488 : BitVec 32) 8 := refR v80 injv80 (by decide) v388 v389 n5g10s25

private def v393 : Rule (3900735488 : BitVec 32) 8 := refR v111 injv111 (by decide) v388 v389 n5g10s25

private def v394 : Rule (3900735488 : BitVec 32) 8 := cutR v89 v0 (by decide) (by decide) threshold4Floor7

private def v395 : Rule (3900735488 : BitVec 32) 8 := refR v98 injv98 (by decide) v388 v389 n5g10s25

private def v396 : Rule (3900735488 : BitVec 32) 8 := refR v184 injv184 (by decide) v388 v389 n5g10s25

private def v397 : Rule (3900735488 : BitVec 32) 8 := refR v355 injv355 (by decide) v388 v389 n5g10s25

private theorem injv81 : Function.Injective (hcsPull v81) := composeInj v79 v80 injv79 injv80

private def v398 : Rule (3900735488 : BitVec 32) 8 := refR v81 injv81 (by decide) v208 v209 n5g10s8

private def v399 : List (BitVec 16) := [49344,0,65535,43690,52428,61680,65280]

private theorem l19a4t3 : hcsBound (59520 : BitVec 16) v399 6 := stepLow v0 52428 61680 49344 _ (by decide) threshold4Floor7

private def v400 : Rule (3900735488 : BitVec 32) 7 := cutR v107 v399 (by decide) (by decide) l19a4t3

private def v401 : Rule (3900735488 : BitVec 32) 7 := refR v214 injv214 (by decide) v346 v347 n5g10s21

private def v402 : Rule (3900735488 : BitVec 32) 7 := refR v111 injv111 (by decide) v362 v363 n5g10s22

private def v403 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v284 (by decide) (by decide) l12a4t3

private def v404 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 27 26 [(2863311530,monoR _ _ 30 26),(2290649224,monoR _ _ 30 26)]

private def v405 : Rule (3900735488 : BitVec 32) 6 := refR v98 injv98 (by decide) v319 v320 n5g10s18

private def v406 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 27 25 [(3435973836,monoR _ _ 29 25),(2290649224,monoR _ _ 29 25)]

private def v407 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v160 (by decide) (by decide) l9a4t3

private def v408 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2155905152,2281736192,2290649224,4026593280]

private def v409 : List (BitVec 32) := [2155905152,2281736192,2863311530,3435973836,4026593280,4294901760]

private def v410 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s26 : Need (3900735488 : BitVec 32) v408 v409 6 := splitNeed v408 v409 v410 [sizeR _ _,v407,monoR _ _ 30 18,monoR _ _ 29 17,monoR _ _ 23 19,forkR _ _ 4026593280 4294901760 29 25 13 7 15 27,forkR _ _ 2281736192 4034982016 15 7 11 19 27 30,monoR _ _ 27 19,forkR _ _ 2155905152 4160813056 15 11 7 19 23 30] [0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,4,6,0,0,0,0,0,7,8,0,0,0,0,0,0,0,0,0,0] (by decide +kernel)

private def v411 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v408 v409 n5g10s26

private def v412 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2155905152,2290649224,4026593280]

private def v413 : List (BitVec 32) := [2155905152,2863311530,3435973836,4026593280,4278255360,4294901760]

private def v414 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4278255360,524288,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s27 : Need (3900735488 : BitVec 32) v412 v413 7 := splitNeed v412 v413 v414 [monoR _ _ 27 26,v403,sizeR _ _,v376,forkR _ _ 2863267840 3435973836 27 26 25 28 29 30,v404,monoR _ _ 29 25,monoR _ _ 27 25,v405,forkR _ _ 2863311530 3435921408 27 26 25 28 29 30,v406,monoR _ _ 30 26,forkR _ _ 2863311530 3435973836 27 26 25 28 29 30,monoR _ _ 27 19,monoR _ _ 23 7,monoR _ _ 23 19,v377,forkR _ _ 3435973836 4026593280 15 13 11 25 27 29,v411,forkR _ _ 2155905152 4278255360 15 11 7 19 23 30,forkR _ _ 2155905152 4278255360 15 11 7 19 23 27] [0,1,0,2,3,2,4,2,5,6,7,7,2,8,2,9,2,10,11,2,12,2,2,13,12,2,14,15,15,16,17,15,16,16,2,2,18,2,2,2,6,19,6,20,6] (by decide +kernel)

private def v415 : Rule (3900735488 : BitVec 32) 7 := refR v195 injv195 (by decide) v412 v413 n5g10s27

private def v416 : Rule (3900735488 : BitVec 32) 7 := refR v126 injv126 (by decide) v346 v347 n5g10s21

private def v417 : Rule (3900735488 : BitVec 32) 7 := refR v221 injv221 (by decide) v346 v347 n5g10s21

private def v418 : Rule (3900735488 : BitVec 32) 7 := refR v355 injv355 (by decide) v362 v363 n5g10s22

private def v419 : HcsNet 32 32 := hcsCompose v153 v86

private def v420 : HcsNet 32 32 := hcsCompose v419 v98

private theorem injv419 : Function.Injective (hcsPull v419) := composeInj v153 v86 injv153 injv86

private theorem injv420 : Function.Injective (hcsPull v420) := composeInj v419 v98 injv419 injv98

private def v421 : Rule (3900735488 : BitVec 32) 7 := refR v420 injv420 (by decide) v412 v413 n5g10s27

private def v422 : Rule (3900735488 : BitVec 32) 7 := refR v238 injv238 (by decide) v362 v363 n5g10s22

private def v423 : HcsNet 32 32 := hcsCompose v236 v86

private theorem injv423 : Function.Injective (hcsPull v423) := composeInj v236 v86 injv236 injv86

private def v424 : Rule (3900735488 : BitVec 32) 7 := refR v423 injv423 (by decide) v362 v363 n5g10s22

private def v425 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v412 v413 n5g10s27

private def v426 : Rule (3900735488 : BitVec 32) 7 := refR v80 injv80 (by decide) v412 v413 n5g10s27

private def v427 : List (BitVec 16) := [32896,49344,0,65535,43690,52428,61680,65280]

private theorem l20a4t3 : hcsBound (59520 : BitVec 16) v427 5 := stepLow v399 43690 49344 32896 _ (by decide) l19a4t3

private def v428 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v427 (by decide) (by decide) l20a4t3

private def v429 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 23 22 [(2863311530,monoR _ _ 30 22),(2290649224,monoR _ _ 30 22)]

private def v430 : Rule (3900735488 : BitVec 32) 6 := chooseR _ _ 23 21 [(3435973836,monoR _ _ 29 21),(2290649224,monoR _ _ 29 21)]

private def v431 : Rule (3900735488 : BitVec 32) 6 := cutR v82 v198 (by decide) (by decide) l10a4t3

private def v432 : List (BitVec 16) := [65408,32896,49344,0,65535,43690,52428,61680,65280]

private theorem l21a4t3 : hcsBound (59520 : BitVec 16) v432 4 := stepLow v427 32896 65280 65408 _ (by decide) l20a4t3

private def v433 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v432 (by decide) (by decide) l21a4t3

private def v434 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 27 26 [(2863311530,monoR _ _ 30 26),(2290649224,monoR _ _ 30 26)]

private def v435 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 23 22 [(2863311530,monoR _ _ 30 22),(2290649224,monoR _ _ 30 22)]

private def v436 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 30 14 [(4294901760,forkR _ _ 3435973836 4042322160 23 21 19 25 27 29),(4294934528,forkR _ _ 3435973836 4042322160 23 21 19 25 27 29)]

private def v437 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 23 21 [(3435973836,monoR _ _ 29 21),(2290649224,monoR _ _ 29 21)]

private def v438 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 29 13 [(4294901760,forkR _ _ 3435954176 4042322160 23 21 19 25 27 29),(4294934528,forkR _ _ 3435954176 4042322160 23 21 19 25 27 29)]

private def v439 : List (BitVec 16) := [65408,32896,34952,0,65535,43690,52428,61680,65280]

private theorem l22a4t3 : hcsBound (59520 : BitVec 16) v439 4 := stepLow v198 32896 65280 65408 _ (by decide) l10a4t3

private def v440 : Rule (3900735488 : BitVec 32) 5 := cutR v82 v439 (by decide) (by decide) l22a4t3

private def v441 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 27 11 [(4294901760,forkR _ _ 3435973836 4042293248 23 21 19 25 27 29),(4294934528,forkR _ _ 3435973836 4042293248 23 21 19 25 27 29)]

private def v442 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 23 7 [(4294901760,forkR _ _ 3435973836 4042322160 23 21 19 25 27 29),(4294934528,forkR _ _ 3435973836 4042322160 23 21 19 25 27 29)]

private def v443 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2147516416,2290649224,4026593280,4294934528]

private def v444 : List (BitVec 32) := [2863311530,3435973836,4042322160,4278255360,4294934528]

private def v445 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,524288,4⟩,⟨4278255360,524288,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s28 : Need (3900735488 : BitVec 32) v443 v444 6 := splitNeed v443 v444 v445 [monoR _ _ 23 22,v433,v434,sizeR _ _,v435,forkR _ _ 4042322160 4278255360 15 26 22 19 23 27,v436,monoR _ _ 23 7,monoR _ _ 23 21,v316,v437,forkR _ _ 4042322160 4278255360 15 25 21 19 23 27,v438,monoR _ _ 23 19,v440,forkR _ _ 3435973836 4278255360 15 25 19 21 23 29,v441,monoR _ _ 27 19,forkR _ _ 3435973836 4042322160 15 21 19 25 27 29,v442,monoR _ _ 27 11,monoR _ _ 29 25,monoR _ _ 29 21,monoR _ _ 29 13] [0,1,2,3,4,3,5,3,0,3,6,7,8,9,3,10,3,11,3,8,3,12,7,13,14,15,3,16,7,17,18,3,19,20,3,3,3,3,21,3,22,3,3,3,3,23,7,3,3,3,7,23,7] (by decide +kernel)

private def v446 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v443 v444 n5g10s28

private def v447 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2147516416,2290649224,4026593280]

private def v448 : List (BitVec 32) := [2147516416,2863311530,3435973836,4042322160,4278255360,4294901760]

private def v449 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,524288,4⟩,⟨4278255360,524288,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s29 : Need (3900735488 : BitVec 32) v447 v448 7 := splitNeed v447 v448 v449 [monoR _ _ 23 22,v428,v404,sizeR _ _,v429,forkR _ _ 3435973836 4042322160 23 21 19 25 27 29,monoR _ _ 23 21,v406,v430,forkR _ _ 3435921408 4042322160 23 21 19 25 27 29,monoR _ _ 23 19,v431,forkR _ _ 3435973836 4042260480 23 21 19 25 27 29,monoR _ _ 27 19,monoR _ _ 23 7,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,v446,monoR _ _ 29 25,monoR _ _ 29 21] [0,1,2,3,4,3,5,3,0,3,6,7,3,8,3,9,3,6,3,10,11,12,3,13,5,3,14,15,15,16,3,17,3,18,3,3,3,3,3,3,3] (by decide +kernel)

private def v450 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v447 v448 n5g10s29

private def v451 : List (BitVec 16) := [60138,49344,0,65535,43690,52428,61680,65280]

private theorem l23a4t3 : hcsBound (59520 : BitVec 16) v451 5 := stepLow v399 43690 49344 60138 _ (by decide) l19a4t3

private def v452 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v451 (by decide) (by decide) l23a4t3

private def v453 : Rule (3900735488 : BitVec 32) 6 := refR v86 injv86 (by decide) v341 v342 n5g10s20

private def v454 : Rule (3900735488 : BitVec 32) 6 := refR v214 injv214 (by decide) v341 v342 n5g10s20

private def v455 : Rule (3900735488 : BitVec 32) 6 := cutR v89 v451 (by decide) (by decide) l23a4t3

private def v456 : Rule (3900735488 : BitVec 32) 6 := refR v126 injv126 (by decide) v341 v342 n5g10s20

private def v457 : Rule (3900735488 : BitVec 32) 6 := refR v221 injv221 (by decide) v341 v342 n5g10s20

private def v458 : Rule (3900735488 : BitVec 32) 6 := cutR v82 v330 (by decide) (by decide) l18a4t3

private def v459 : Rule (3900735488 : BitVec 32) 6 := cutR v76 v330 (by decide) (by decide) l18a4t3

private def v460 : List (BitVec 16) := [59904,60138,49344,0,65535,43690,52428,61680,65280]

private theorem l24a4t3 : hcsBound (59520 : BitVec 16) v460 4 := stepLow v451 60138 65280 59904 _ (by decide) l23a4t3

private def v461 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v460 (by decide) (by decide) l24a4t3

private def v462 : Rule (3900735488 : BitVec 32) 5 := refR v86 injv86 (by decide) v337 v338 n5g10s19

private def v463 : Rule (3900735488 : BitVec 32) 5 := refR v214 injv214 (by decide) v337 v338 n5g10s19

private def v464 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 15 14 [(2863311530,monoR _ _ 30 14),(2290649224,monoR _ _ 30 14)]

private def v465 : Rule (3900735488 : BitVec 32) 5 := refR v126 injv126 (by decide) v337 v338 n5g10s19

private def v466 : Rule (3900735488 : BitVec 32) 5 := refR v221 injv221 (by decide) v337 v338 n5g10s19

private def v467 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 15 13 [(3435973836,monoR _ _ 29 13),(2290649224,monoR _ _ 29 13)]

private def v468 : List (BitVec 16) := [63488,63736,34952,0,65535,43690,52428,61680,65280]

private theorem l25a4t3 : hcsBound (59520 : BitVec 16) v468 4 := stepLow v330 63736 65280 63488 _ (by decide) l18a4t3

private def v469 : Rule (3900735488 : BitVec 32) 5 := cutR v82 v468 (by decide) (by decide) l25a4t3

private def v470 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 15 11 [(4042322160,monoR _ _ 27 11),(4026593280,monoR _ _ 27 11)]

private def v471 : Rule (3900735488 : BitVec 32) 5 := chooseR _ _ 15 7 [(4278255360,monoR _ _ 23 7),(4026593280,monoR _ _ 23 7)]

private def v472 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,4026593280,4169662464,4169726088]

private def v473 : List (BitVec 32) := [2863311530,3435973836,4042322160,4169662464,4278255360]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s30 : Need (3900735488 : BitVec 32) v472 v473 6 := splitNeed v472 v473 v445 [monoR _ _ 15 14,v461,v462,sizeR _ _,v463,forkR _ _ 2684395520 3435973836 15 14 13 28 29 30,v464,monoR _ _ 23 7,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,monoR _ _ 15 13,v465,v466,forkR _ _ 2863311530 3221274624 15 14 13 28 29 30,v467,monoR _ _ 15 11,v469,v470,forkR _ _ 4034982016 4278255360 15 11 7 19 23 27,monoR _ _ 15 7,forkR _ _ 2155905152 4278255360 15 11 7 19 23 30,forkR _ _ 2281736192 4042322160 15 7 11 19 27 30,monoR _ _ 29 13,v471,monoR _ _ 27 11,forkR _ _ 4042322160 4160813056 15 11 7 19 23 27] [0,1,2,3,4,3,0,3,5,3,6,7,8,3,9,10,3,11,3,9,3,12,3,13,7,8,3,14,15,14,3,16,7,17,3,18,18,3,3,3,19,3,20,3,3,3,3,21,7,3,3,3,7,21,7,22,23,3,24,3,3] (by decide +kernel)

private def v474 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v472 v473 n5g10s30

private def v475 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,4026593280,4169726088]

private def v476 : List (BitVec 32) := [2863311530,3435973836,4042322160,4169726088,4278255360,4294901760]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s31 : Need (3900735488 : BitVec 32) v475 v476 7 := splitNeed v475 v476 v449 [monoR _ _ 15 14,v452,v453,sizeR _ _,v454,forkR _ _ 2684395520 3435973836 15 14 13 28 29 30,v455,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,monoR _ _ 15 13,v456,v457,forkR _ _ 2863311530 3221274624 15 14 13 28 29 30,monoR _ _ 15 11,v458,v459,monoR _ _ 15 7,monoR _ _ 23 7,forkR _ _ 2155905152 4278255360 15 11 7 19 23 30,forkR _ _ 2281736192 4042322160 15 7 11 19 27 30,v474] [0,1,2,3,4,3,0,3,5,3,6,7,8,9,3,10,3,8,3,11,3,1,7,12,13,12,3,14,7,15,15,3,16,3,17,3,18,3,3,3,3,3,3,3,7,13,7,19,7] (by decide +kernel)

private def v477 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v475 v476 n5g10s31

private def v478 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224,4026593280]

private def v479 : List (BitVec 32) := [2290649224,2863311530,3435973836,4026593280,4042322160,4278255360,4294901760]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s32 : Need (3900735488 : BitVec 32) v478 v479 8 := splitNeed v478 v479 v449 [monoR _ _ 29 28,v400,v351,sizeR _ _,v401,v402,v415,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,monoR _ _ 30 28,v416,v417,v418,v421,monoR _ _ 23 19,v350,v422,monoR _ _ 27 19,v424,monoR _ _ 23 7,forkR _ _ 2863311530 3435973836 15 14 13 28 29 30,v425,v426,forkR _ _ 2863311530 3435973836 23 22 21 28 29 30,v450,v477,forkR _ _ 4042322160 4278255360 29 25 21 19 23 27] [0,1,2,3,4,3,5,3,6,7,8,9,3,10,3,11,3,12,7,13,14,15,3,16,17,3,18,19,20,19,21,19,19,22,23,24,7,7,25] (by decide +kernel)

private def v480 : Rule (3900735488 : BitVec 32) 8 := refR v74 injv74 (by decide) v478 v479 n5g10s32

private def v481 : Rule (3900735488 : BitVec 32) 8 := cutR v82 v158 (by decide) (by decide) l7a4t3

private def v482 : Rule (3900735488 : BitVec 32) 8 := refR v75 injv75 (by decide) v478 v479 n5g10s32

private def v483 : Rule (3900735488 : BitVec 32) 8 := refR v75 injv75 (by decide) v208 v209 n5g10s8

private def v484 : Rule (3900735488 : BitVec 32) 8 := refR v81 injv81 (by decide) v478 v479 n5g10s32

private def v485 : Rule (3900735488 : BitVec 32) 8 := cutR v76 v158 (by decide) (by decide) l7a4t3

private def v486 : Rule (3900735488 : BitVec 32) 7 := refR v106 injv106 (by decide) v191 v192 n5g10s6

private def v487 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v371 v372 n5g10s23

private def v488 : Rule (3900735488 : BitVec 32) 7 := refR v75 injv75 (by decide) v371 v372 n5g10s23

private theorem injv87 : Function.Injective (hcsPull v87) := composeInj v85 v86 injv85 injv86

private theorem injv88 : Function.Injective (hcsPull v88) := composeInj v87 v80 injv87 injv80

private def v489 : Rule (3900735488 : BitVec 32) 7 := refR v88 injv88 (by decide) v191 v192 n5g10s6

private def v490 : Rule (3900735488 : BitVec 32) 7 := refR v98 injv98 (by decide) v371 v372 n5g10s23

private def v491 : HcsNet 32 32 := hcsCompose v98 v75

private theorem injv491 : Function.Injective (hcsPull v491) := composeInj v98 v75 injv98 injv75

private def v492 : Rule (3900735488 : BitVec 32) 7 := refR v491 injv491 (by decide) v371 v372 n5g10s23

private def v493 : Rule (3900735488 : BitVec 32) 7 := refR v81 injv81 (by decide) v191 v192 n5g10s6

private def v494 : HcsNet 32 32 := hcsCompose v98 v125

private theorem injv494 : Function.Injective (hcsPull v494) := composeInj v98 v125 injv98 injv125

private def v495 : Rule (3900735488 : BitVec 32) 7 := refR v494 injv494 (by decide) v371 v372 n5g10s23

private def v496 : HcsNet 32 32 := hcsCompose v494 v75

private theorem injv496 : Function.Injective (hcsPull v496) := composeInj v494 v75 injv494 injv75

private def v497 : Rule (3900735488 : BitVec 32) 7 := refR v496 injv496 (by decide) v371 v372 n5g10s23

private def v498 : List (BitVec 16) := [61440,0,65535,43690,52428,61680,65280]

private theorem l26a4t3 : hcsBound (59520 : BitVec 16) v498 6 := stepLow v0 61680 65280 61440 _ (by decide) threshold4Floor7

private def v499 : List (BitVec 16) := [4095,61440,0,65535,43690,52428,61680,65280]

private theorem l27a4t3 : hcsBound (59520 : BitVec 16) v499 5 := stepLow v498 61440 61440 4095 _ (by decide) l26a4t3

private def v500 : Rule (3900735488 : BitVec 32) 7 := cutR v107 v499 (by decide) (by decide) l27a4t3

private def v501 : Rule (3900735488 : BitVec 32) 7 := cutR v89 v499 (by decide) (by decide) l27a4t3

private def v502 : Rule (3900735488 : BitVec 32) 7 := cutR v82 v499 (by decide) (by decide) l27a4t3

private def v503 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,16777215,4278190080]

private def v504 : List (BitVec 32) := [16777215,2863311530,3435973836,4042322160,4278255360,4294901760]

private def v505 : List (FTest 32) := [⟨2863311530,339755008,1⟩,⟨3435973836,304095232,2⟩,⟨4042322160,101189632,4⟩,⟨4278255360,128,8⟩,⟨4294901760,128,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s33 : Need (3900735488 : BitVec 32) v503 v504 8 := splitNeed v503 v504 v505 [v486,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,forkR _ _ 3435973836 4278255360 15 13 7 21 23 29,v487,v488,forkR _ _ 2863311530 4278255360 15 14 7 22 23 30,v489,v490,v492,v493,v495,v497,v142,v141,v500,v501,v502,v143] [0,1,1,2,1,3,1,4,1,5,1,6,5,1,7,1,8,1,2,1,9,10,2,11,2,1,2,12,13,12,12,14,12,15,12,16,17,13] (by decide +kernel)

private def v506 : Rule (3900735488 : BitVec 32) 8 := refR v238 injv238 (by decide) v503 v504 n5g10s33

private def v507 : Rule (3900735488 : BitVec 32) 7 := cutR v107 v158 (by decide) (by decide) l7a4t3

private def v508 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v379 v380 n5g10s24

private def v509 : Rule (3900735488 : BitVec 32) 7 := refR v75 injv75 (by decide) v379 v380 n5g10s24

private def v510 : Rule (3900735488 : BitVec 32) 7 := refR v98 injv98 (by decide) v379 v380 n5g10s24

private def v511 : Rule (3900735488 : BitVec 32) 7 := refR v491 injv491 (by decide) v379 v380 n5g10s24

private def v512 : Rule (3900735488 : BitVec 32) 7 := refR v75 injv75 (by decide) v412 v413 n5g10s27

private def v513 : Rule (3900735488 : BitVec 32) 7 := refR v75 injv75 (by decide) v201 v202 n5g10s7

private def v514 : Rule (3900735488 : BitVec 32) 6 := cutR v82 v499 (by decide) (by decide) l27a4t3

private def v515 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,268435455,4026531840,4026593280]

private def v516 : List (BitVec 32) := [268435455,2863311530,3435973836,4042322160,4278255360,4294901760]

private def v517 : List (FTest 32) := [⟨2863311530,339755008,1⟩,⟨3435973836,304095232,2⟩,⟨4042322160,524288,4⟩,⟨4278255360,524288,8⟩,⟨4294901760,2176,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s34 : Need (3900735488 : BitVec 32) v515 v516 7 := splitNeed v515 v516 v517 [monoR _ _ 15 14,sizeR _ _,monoR _ _ 30 26,monoR _ _ 30 22,monoR _ _ 30 14,monoR _ _ 15 13,monoR _ _ 29 25,monoR _ _ 29 21,monoR _ _ 29 13,monoR _ _ 15 11,v514,monoR _ _ 15 7,monoR _ _ 23 7,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,v121,v118,v113,forkR _ _ 2863311530 3435973836 15 14 13 28 29 30] [0,1,1,2,1,3,1,4,1,1,1,1,1,5,6,1,7,1,8,1,1,1,1,1,9,10,9,1,11,11,1,12,13,13,13,13,14,15,16,17,1,8] (by decide +kernel)

private def v518 : HcsNet 32 32 := hcsCompose v195 v103

private def v519 : HcsNet 32 32 := hcsCompose v518 v98

private theorem injv518 : Function.Injective (hcsPull v518) := composeInj v195 v103 injv195 injv103

private theorem injv519 : Function.Injective (hcsPull v519) := composeInj v518 v98 injv518 injv98

private def v520 : Rule (3900735488 : BitVec 32) 7 := refR v519 injv519 (by decide) v515 v516 n5g10s34

private def v521 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v198 (by decide) (by decide) l10a4t3

private def v522 : Rule (3900735488 : BitVec 32) 5 := cutR v107 v439 (by decide) (by decide) l22a4t3

private def v523 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2147516416,2155905152,2290649224,4294934528]

private def v524 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,100663296,4⟩,⟨4278255360,6815744,8⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s35 : Need (3900735488 : BitVec 32) v523 v444 6 := splitNeed v523 v444 v524 [monoR _ _ 23 22,v522,monoR _ _ 27 26,sizeR _ _,forkR _ _ 4042322160 4278255360 15 26 22 19 23 27,v436,monoR _ _ 23 7,monoR _ _ 23 21,monoR _ _ 27 25,forkR _ _ 4042322160 4278255360 15 25 21 19 23 27,v438,monoR _ _ 23 19,forkR _ _ 3435973836 4278255360 15 25 19 21 23 29,v441,monoR _ _ 27 19,forkR _ _ 3435973836 4042322160 15 21 19 25 27 29,v442,monoR _ _ 27 11,forkR _ _ 2863311530 3435973836 27 26 25 28 29 30,monoR _ _ 29 13] [0,1,2,3,0,3,4,3,5,6,7,8,3,7,3,9,3,10,6,11,11,3,12,3,13,6,14,15,3,16,17,3,3,3,3,18,3,3,17,6,3,11,3,3,3,3,19,6,6] (by decide +kernel)

private def v525 : Rule (3900735488 : BitVec 32) 6 := refR v74 injv74 (by decide) v523 v444 n5g10s35

private def v526 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2147516416,2155905152,2290649224]

private def v527 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,100663296,4⟩,⟨4278255360,6815744,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s36 : Need (3900735488 : BitVec 32) v526 v448 7 := splitNeed v526 v448 v527 [monoR _ _ 23 22,v521,monoR _ _ 27 26,sizeR _ _,forkR _ _ 3435973836 4042322160 23 21 19 25 27 29,monoR _ _ 23 21,monoR _ _ 27 25,forkR _ _ 3435921408 4042322160 23 21 19 25 27 29,monoR _ _ 23 19,forkR _ _ 3435973836 4042260480 23 21 19 25 27 29,monoR _ _ 27 19,monoR _ _ 23 7,forkR _ _ 4042322160 4278255360 15 11 7 19 23 27,v525,forkR _ _ 2863311530 3435973836 27 26 25 28 29 30] [0,1,2,3,0,3,4,3,5,6,3,5,3,7,3,8,8,3,9,3,10,4,3,11,12,12,13,3,14,3,3,3,8,3,3,3,3] (by decide +kernel)

private def v528 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v526 v448 n5g10s36

private def v529 : Rule (3900735488 : BitVec 32) 7 := cutR v76 v198 (by decide) (by decide) l10a4t3

private def v530 : Rule (3900735488 : BitVec 32) 7 := refR v75 injv75 (by decide) v526 v448 n5g10s36

private def v531 : Rule (3900735488 : BitVec 32) 7 := cutR v101 v198 (by decide) (by decide) l10a4t3

private def v532 : Rule (3900735488 : BitVec 32) 7 := cutR v239 v1 (by decide) (by decide) threshold3Floor4

private def v533 : Rule (3900735488 : BitVec 32) 6 := cutR v107 v159 (by decide) (by decide) l8a4t3

private def v534 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2155905152,2281736192,2290649224]

private def v535 : List (BitVec 32) := [2155905152,2281736192,2863311530,3435973836,4042322160,4278255360,4294901760]

private def v536 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,100663296,4⟩,⟨4278255360,6291456,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s37 : Need (3900735488 : BitVec 32) v534 v535 7 := splitNeed v534 v535 v536 [sizeR _ _,v533,v411,forkR _ _ 4042322160 4294901760 29 25 13 11 15 27,forkR _ _ 3435973836 4042322160 23 21 19 25 27 29,forkR _ _ 4278255360 4294901760 29 21 13 7 15 23] [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,3,0,0,4,5,0,0,5,0,0,0,0,0,0,0] (by decide +kernel)

private def v537 : Rule (3900735488 : BitVec 32) 7 := refR v74 injv74 (by decide) v534 v535 n5g10s37

private def v538 : Rule (3900735488 : BitVec 32) 7 := refR v75 injv75 (by decide) v534 v535 n5g10s37

private def v539 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2155905152,2290649224]

private def v540 : List (BitVec 32) := [2155905152,2863311530,3435973836,4042322160,4278255360,4294901760]

private def v541 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,100663296,4⟩,⟨4278255360,6815872,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s38 : Need (3900735488 : BitVec 32) v539 v540 8 := splitNeed v539 v540 v541 [v507,v234,forkR _ _ 4278255360 4294901760 27 19 11 7 15 23,v508,v509,v510,v511,v350,v425,forkR _ _ 2863311530 3435973836 27 26 25 28 29 30,v512,v513,v204,v520,v528,v529,v530,v531,v532,v537,v538] [0,0,1,2,3,2,4,2,1,0,2,5,2,6,2,7,8,9,10,9,11,9,9,12,13,14,15,16,17,2,18,19,2,20,2] (by decide +kernel)

private def v542 : Rule (3900735488 : BitVec 32) 8 := refR v74 injv74 (by decide) v539 v540 n5g10s38

private def v543 : Rule (3900735488 : BitVec 32) 8 := refR v80 injv80 (by decide) v539 v540 n5g10s38

private def v544 : Rule (3900735488 : BitVec 32) 8 := refR v111 injv111 (by decide) v539 v540 n5g10s38

private def v545 : Rule (3900735488 : BitVec 32) 8 := cutR v101 v158 (by decide) (by decide) l7a4t3

private def v546 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760,2290649224]

private def v547 : List (BitVec 32) := [2290649224,2863311530,3435973836,4042322160,4278255360,4294901760]

private def v548 : List (FTest 32) := [⟨2863311530,268435456,1⟩,⟨3435973836,268435456,2⟩,⟨4042322160,101189632,4⟩,⟨4278255360,6815872,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s39 : Need (3900735488 : BitVec 32) v546 v547 9 := splitNeed v546 v547 v548 [v232,v391,v392,v393,v394,v395,v396,v397,v398,v480,v481,v482,v483,v484,v485,v211,v506,v542,v543,v544,v545] [0,0,1,0,2,0,3,0,4,5,4,6,4,7,4,8,9,10,11,10,12,13,14,15,16,17,10,18,14,19,20] (by decide +kernel)

private def v549 : Rule (3900735488 : BitVec 32) 9 := refR v74 injv74 (by decide) v546 v547 n5g10s39

private def v550 : Rule (3900735488 : BitVec 32) 9 := cutR v107 v0 (by decide) (by decide) threshold4Floor7

private def v551 : Rule (3900735488 : BitVec 32) 9 := refR v86 injv86 (by decide) v546 v547 n5g10s39

private def v552 : Rule (3900735488 : BitVec 32) 9 := refR v214 injv214 (by decide) v546 v547 n5g10s39

private def v553 : HcsNet 32 32 := hcsCompose v214 v85

private theorem injv553 : Function.Injective (hcsPull v553) := composeInj v214 v85 injv214 injv85

private def v554 : Rule (3900735488 : BitVec 32) 9 := refR v553 injv553 (by decide) v546 v547 n5g10s39

private def v555 : Rule (3900735488 : BitVec 32) 9 := refR v88 injv88 (by decide) v228 v229 n5g10s9

private def v556 : Rule (3900735488 : BitVec 32) 9 := refR v126 injv126 (by decide) v546 v547 n5g10s39

private def v557 : Rule (3900735488 : BitVec 32) 9 := cutR v89 v0 (by decide) (by decide) threshold4Floor7

private def v558 : Rule (3900735488 : BitVec 32) 9 := refR v221 injv221 (by decide) v546 v547 n5g10s39

private def v559 : HcsNet 32 32 := hcsCompose v221 v85

private theorem injv559 : Function.Injective (hcsPull v559) := composeInj v221 v85 injv221 injv85

private def v560 : Rule (3900735488 : BitVec 32) 9 := refR v559 injv559 (by decide) v546 v547 n5g10s39

private def v561 : Rule (3900735488 : BitVec 32) 9 := refR v81 injv81 (by decide) v228 v229 n5g10s9

private def v562 : Rule (3900735488 : BitVec 32) 9 := refR v195 injv195 (by decide) v546 v547 n5g10s39

private def v563 : Rule (3900735488 : BitVec 32) 9 := cutR v82 v0 (by decide) (by decide) threshold4Floor7

private def v564 : HcsNet 32 32 := hcsCompose v195 v85

private theorem injv564 : Function.Injective (hcsPull v564) := composeInj v195 v85 injv195 injv85

private def v565 : Rule (3900735488 : BitVec 32) 9 := refR v564 injv564 (by decide) v546 v547 n5g10s39

private def v566 : Rule (3900735488 : BitVec 32) 9 := refR v75 injv75 (by decide) v228 v229 n5g10s9

private def v567 : Rule (3900735488 : BitVec 32) 9 := refR v519 injv519 (by decide) v546 v547 n5g10s39

private def v568 : Rule (3900735488 : BitVec 32) 9 := cutR v76 v0 (by decide) (by decide) threshold4Floor7

private def v569 : Rule (3900735488 : BitVec 32) 9 := refR v74 injv74 (by decide) v228 v229 n5g10s9

private def v570 : List (BitVec 32) := [0,4294967295,2863311530,3435973836,4042322160,4278255360,4294901760]

private def v571 : List (BitVec 32) := [2863311530,3435973836,4042322160,4278255360,4294901760]

private def v572 : List (FTest 32) := [⟨2863311530,339755008,1⟩,⟨3435973836,304095232,2⟩,⟨4042322160,101189632,4⟩,⟨4278255360,6815872,8⟩,⟨4294901760,26752,16⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem n5g10s40 : Need (3900735488 : BitVec 32) v570 v571 10 := splitNeed v570 v571 v572 [v231,v549,v550,v551,v552,v554,v555,v556,v557,v558,v560,v561,v562,v563,v565,v566,v567,v568,v569] [0,1,2,3,2,4,2,5,2,6,7,8,9,8,10,8,11,12,13,14,13,15,16,17,18] (by decide +kernel)

private def v573 : List (WTest 32) := [⟨2863311530,14,15⟩,⟨3435973836,13,15⟩,⟨4042322160,11,15⟩,⟨4278255360,7,15⟩,⟨4294901760,7,23⟩]

private theorem threshold5Floor10 : hcsBound (3900735488 : BitVec 32) v570 10 := rootBound (forceTests _ _ [] v573 _ (by decide) n5g10s40)


private theorem complementRun {m : Nat} (t : BitVec m) (d : Nat) (W V : List (BitVec m))
    (inc : ∀ x ∈ W, ~~~x ∈ V) (run : hcsCan t d W = true) :
    hcsCan (~~~t) d V = true := by
  induction d generalizing W V with
  | zero => exact List.contains_iff_mem.mpr (inc _ (List.contains_iff_mem.mp run))
  | succ d ih =>
    rw [hcsCan, Bool.or_eq_true, List.any_eq_true] at run
    rcases run with ht | ⟨c,hc,rest⟩
    · rw [hcsCan, Bool.or_eq_true]
      exact Or.inl (List.contains_iff_mem.mpr (inc _ (List.contains_iff_mem.mp ht)))
    · by_cases old : ~~~c ∈ V
      · exact hcsCanStep _ _ _ (ih _ _ (by simpa using And.intro old inc) rest)
      · have made : hcsMade V (~~~c) := by
          rcases hcsMoveMade W c hc with h | ⟨x,hx,rfl⟩ | ⟨x,hx,y,hy,h | h⟩
          · exact Or.inl (inc _ h)
          · exact Or.inr (Or.inl ⟨_,inc _ hx,rfl⟩)
          · exact Or.inr (Or.inr ⟨_,inc _ hx,_,inc _ hy,Or.inr (by rw [h, BitVec.not_and])⟩)
          · exact Or.inr (Or.inr ⟨_,inc _ hx,_,inc _ hy,Or.inl (by rw [h, BitVec.not_or])⟩)
        rw [hcsCan, Bool.or_eq_true, List.any_eq_true]
        refine Or.inr ⟨_,hcsMadeMove V _ made old,ih _ _ ?_ rest⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (inc _ hx)

private def graph (x : Fin 8 → Bool) := (x 0 && x 4) || (x 1 && x 4) || (x 0 && x 5) || (x 2 && x 5) || (x 3 && x 5) || (x 4 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)
private def goalBits : BitVec 38 := 180782858239
private def pool : List (BitVec 38) := [0, 274877906943, 1431655765, 8589934592, 34359738368, 137438953472, 13743895347, 257950682895, 16711935, 65535]
private def small : List (BitVec 32) := [0, 4294967295, 1431655765, 858993459, 252645135, 16711935, 65535]
private def prj : HcsNet 38 32 := hcsSlice 0 (by decide)

private theorem floorFive : hcsBound (hcsPull prj goalBits) small 10 := by
  intro d h
  apply threshold5Floor10 d
  apply complementRun (hcsPull prj goalBits) d small v570 _ h
  intro x hx
  simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def tests : List (WTest 38) := [⟨8589934592, 32, 33⟩, ⟨34359738368, 34, 35⟩, ⟨137438953472, 36, 37⟩]
private noncomputable def minorRule : Rule goalBits 13 :=
  cutR prj small (by decide +kernel) (by decide +kernel) floorFive
private theorem floorEight : hcsBound goalBits pool 13 :=
  rootBound (forceTests goalBits pool [] tests 13 (by decide +kernel)
    (minorRule.law _ _ (by decide +kernel) (by decide +kernel)))

private theorem lower : ∀ s, HasCircuitSize 8 graph s → 13 ≤ s :=
  eightBridge goalBits graph (fun i => ([241, 240, 225, 224, 209, 208, 193, 192, 177, 176, 161, 160, 145, 144, 129, 128, 113, 112, 97, 96, 81, 80, 65, 64, 49, 48, 33, 32, 17, 16, 1, 0, 16, 18, 32, 36, 32, 40] : List Nat).getD i 0)
    (fun j => ([1431655765, 8589934592, 34359738368, 137438953472, 13743895347, 257950682895, 16711935, 65535] : List (BitVec 38)).getD j 0) pool
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 13 floorEight

private def wit : List Gate := [⟨.or,[6,7]⟩, ⟨.or,[4,8]⟩, ⟨.or,[5,8]⟩,
  ⟨.or,[2,3]⟩, ⟨.or,[0,11]⟩, ⟨.or,[12,4]⟩, ⟨.or,[0,5]⟩, ⟨.or,[1,14]⟩,
  ⟨.and,[13,10]⟩, ⟨.and,[15,9]⟩, ⟨.or,[16,17]⟩, ⟨.and,[6,7]⟩, ⟨.or,[18,19]⟩]

private theorem basis : ∀ g ∈ wit, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem upper : ∀ x : Fin 8 → Bool, Circuit.eval ⟨wit,20⟩ (List.ofFn x) = graph x := by
  decide +kernel

end PEqualNP.Outside.L_meta_122380
open PEqualNP.Outside.L_meta_122380
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_122380 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hfit _ hev
  have hg : ∀ x : Fin 8 → Bool, graph x = decide (∃ i < ([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 2, 5, 3, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
    decide +kernel
  have h := lower gates.length ⟨⟨gates,o⟩, hfit, le_rfl, fun x => (hev x).trans (hg x).symm⟩
  exact ⟨wit,20,basis,h,fun x => (upper x).trans (hg x)⟩
