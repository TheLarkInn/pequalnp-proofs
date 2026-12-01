import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123671__k11
def bigNat_0 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)
def bigNat_1 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000000 60) 0x0) 60) 0x0)
def bigNat_2 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)
def bigNat_3 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffff 60) 0xfffffffffffffff) 60) 0xfffffffff000000) 60) 0x0) 60) 0x0)
def bigNat_4 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf000f000f 60) 0xf000f000f000) 60) 0xf000f000f000000) 60) 0x0) 60) 0xffff)
def bigNat_5 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7000700070 60) 0x7000700070007) 60) 0x700070000000) 60) 0x0) 60) 0xffffffff0000)
def bigNat_6 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x38003800380 60) 0x38003800380038) 60) 0x3800380000000) 60) 0xfffff) 60) 0xfff000000000000)
def bigNat_7 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c001c001c00 60) 0x1c001c001c001c0) 60) 0x1c001c00000000) 60) 0xffffffff00000) 60) 0x0)
def bigNat_8 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe000e000e000 60) 0xe000e000e000e00) 60) 0xe000e000ffffff) 60) 0xff0000000000000) 60) 0x0)
def bigNat_9 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x208020802080 60) 0x208020802080208) 60) 0x20802080000000) 60) 0xffff00000) 60) 0xffffffff)
def bigNat_10 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41104110411 60) 0x41104110411041) 60) 0x1041104110000ff) 60) 0xff000000000000f) 60) 0xfff000000000000)
def bigNat_11 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x480248024802 60) 0x480248024802480) 60) 0x248024802000000) 60) 0xffff0) 60) 0xffff00000000)
def bigNat_12 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12401240124 60) 0x12401240124012) 60) 0x401240124ffff00) 60) 0xffff000000000) 60) 0x0)
def bigNat_13 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x924892489248 60) 0x924892489248924) 60) 0x892489248000000) 60) 0x0) 60) 0x0)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 144
def M60 : ℕ := bigNat_0
def P60 : ℕ := bigNat_1
def M2 : ℕ := bigNat_2
def NGOAL : ℕ := bigNat_3
def NT : Bool := true

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl

def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def uOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (revK pre post (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c)))
            (Nat.ble (Nat.succ sz) maxNext))))
      (isFresh w2 ws))

def uAux (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) next ws ws [] 0

def bOne (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (revK mid post (fun m => revK pre m (fun r =>
        orB
          (Bool.rec false
            (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) next c))
              (Nat.beq (Nat.lor (nsep d w2) base) M60))
            (Nat.ble (Nat.sub sz 1) maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
            (Nat.ble sz maxNext))
        (orB
          (Bool.rec false
            (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) next c)))
              (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
            (Nat.ble sz maxNext))
          (Bool.rec false
            (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next c))))
            (Nat.ble (Nat.succ sz) maxNext)))))))
      (isFresh w2 ws))

def bPair (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) next ws) ws [] 0

def stepF (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let tight := Bool.rec true (Nat.beq sz cap) NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) next ws)
           (uScan true (Nat.succ k1) next ws))
      (Bool.rec false (bScan false (Nat.succ k1) next ws)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => List ℕ → Bool)
    reach1
    (fun k ih ws => stepF (Nat.succ k) ih ws)

def nopt : ℕ → List ℕ → Bool
  | 0, ws => isGoal ws
  | k + 1, ws => nopt1 k ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

def kidsBOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (List ℕ) :=
  if isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (List ℕ) :=
  let w := nneg a
  if isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChk (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChk (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 : ℕ) (ws : List ℕ) : List (List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  if !NT || Nat.beq sz cap then
    if Nat.beq (ncuts false ws) M60 then outerKids false (Nat.succ k1) sz ws ws [] 0 else []
  else
    outerKids true (Nat.succ k1) sz ws ws [] 0 ++ uKids true (Nat.succ k1) sz ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (List ℕ) := L.flatMap (kidsL k1)

theorem bOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz ws a b sa sb base (rOf pre mid post) w).any next := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh w ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
     cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
     cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz ws a sa pre preCut rest mid midCut).any next := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any next <;>
    cases (kidsBOne d maxNext sz ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any next <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz next ws) rem pre preCut =
        (outerKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz ws a (nsep d a) pre preCut rest [] 0).any next <;> simp

theorem uOne_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz next ws a base pre post =
      (kidsUOne d maxNext sz ws a base (pre.reverse ++ post)).any next := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq]
  cases isFresh (nneg a) ws
  · simp
  · simp only [↓reduceIte, List.any_append]
    cases d <;>
    (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
     cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz next ws rem pre preCut =
        (uKids d maxNext sz ws rem pre preCut).any next := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any next <;> simp

theorem stepF_eq (k1 : ℕ) (next : List ℕ → Bool) (ws : List ℕ) :
    stepF k1 next ws = ((ws == [M60]) || (kidsL k1 ws).any next) := by
  unfold stepF kidsL bScan uScan
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun c => !nopt (k + 1) c) = true) :
    L.all (fun ws => !nopt (k + 2) ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) ws).any (nopt (k + 1))
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz

lemma mem_innerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : List ℕ),
      (c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : List ℕ),
      c ∈ kidsUOne d maxNext sz ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]

theorem step_kidsL {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (h : live bopP uopP M60 (k + 2) ws.toFinset)
    (hng : ws ≠ [M60]) :
    ∃ c ∈ kidsL (k + 1) ws, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hcard := live_card h; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ c ∈ outerKids d (k + 2) ws.length ws ws [] 0, c.Nodup ∧ live bopP uopP M60 (k + 1) c.toFinset := by
      intro d a b l0 l1 post hws hset hz' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          c ∈ keepChk chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : c ∈ kidsBOne d (k + 2) ws.length ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hfr, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : c ∈ outerKids d (k + 2) ws.length ws ws [] 0 := by
        have htmp : c ∈ outerKids d (k + 2) ws.length ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post c
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨c, hmem, hnc, hlive_c⟩
    unfold kidsL; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn h htight; simp [h0] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws hs hz (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
      · obtain ⟨c, hc, hnc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) (fun _ _ hfc => ncuts1_of_live (hfc ▸ tail))
        exact ⟨c, List.mem_append_left _ hc, hnc, hlc⟩
  · have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card tail
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ tail
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        c ∈ keepChk chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : c ∈ kidsUOne true (k + 2) ws.length ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hfr, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : c ∈ uKids true (k + 2) ws.length ws ws [] 0 := by
      have htmp : c ∈ uKids true (k + 2) ws.length ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post c; rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    unfold kidsL; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, List.mem_append_right _ hmem_un, hnc, hlive_c⟩

theorem nopt_complete : ∀ k (ws : List ℕ), ws.Nodup → live bopP uopP M60 k ws.toFinset →
    nopt k ws = true := by
  intro k; induction k with
  | zero => intro ws hn h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun ws hn h => reach1_complete hn h
    | succ k =>
      intro ws hn h
      change stepF (k + 1) (nopt (k + 1)) ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hnc, hlc⟩ := step_kidsL hn h hg
        exact ⟨c, hc, ih c hnc hlc⟩

end FastP

section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def rows2P : List (Fin 5 × Fin 5) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (3, 3), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 1), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (4, 3), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 3), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 4), (4, 0), (4, 2), (4, 4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X2P : List (List Bool) := rows2P.map oneRow

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

def INP2P : List ℕ := [bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (rows2P.map (fun p => (10786977 : ℕ).testBit (5 * p.1.val + p.2.val))) = M60 := by decide +kernel


abbrev Dead (x : ℕ) := x = 0 ∨ x = M2

def charge (x : ℕ) : ℕ := if Dead x then 1 else 0

def lost (f : ℕ → ℕ) (s : Finset ℕ) : ℕ := (s.filter (fun a => Dead (f a))).card

def pool (f : ℕ → ℕ) (s : Finset ℕ) : Finset ℕ := (s.image f).filter (fun a => ¬ Dead a)

theorem lost_le (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) :
    lost f (insert a s) ≤ lost f s + charge (f a) := by
  by_cases h : Dead (f a)
  · simpa [lost, charge, Finset.filter_insert, h] using
      Finset.card_insert_le a (s.filter (fun i => Dead (f i)))
  · simp [lost, charge, Finset.filter_insert, h]

theorem lost_eq (f : ℕ → ℕ) (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    lost f (insert a s) = lost f s + charge (f a) := by
  have hn : a ∉ s.filter (fun i => Dead (f i)) := fun h => ha (Finset.mem_filter.mp h).1
  by_cases h : Dead (f a) <;> simp [lost, charge, Finset.filter_insert, h, hn]

theorem pool_mem {f : ℕ → ℕ} {a : ℕ} {s : Finset ℕ} (ha : a ∈ s) (hd : ¬ Dead (f a)) :
    f a ∈ pool f s := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f ha, hd⟩

theorem pool_sub {f : ℕ → ℕ} {r : Finset ℕ} {v : ℕ} {av : Finset ℕ}
    (hr : pool f r ⊆ av) (hv : Dead (f v) ∨ f v ∈ av) : pool f (insert v r) ⊆ av := by
  intro x hx
  obtain ⟨hi, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hv.resolve_left hd
  · exact hr (pool_mem ha hd)

theorem pool_mono {f : ℕ → ℕ} {r s : Finset ℕ} (h : r ⊆ s) : pool f r ⊆ pool f s :=
  Finset.filter_subset_filter _ (Finset.image_subset_image h)

theorem build_sub {k : ℕ} {r s : Finset ℕ} (h : r ⊆ s)
    (hb : build bopP uopP M60 k r) : build bopP uopP M60 k s := by
  induction k generalizing r s with
  | zero => exact h hb
  | succ k ih =>
    rcases hb with skip | ⟨a, ha, b, hb, hne, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih h skip)
    · exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hne, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)
    · exact Or.inr (Or.inr ⟨a, h ha, z, hz, ih (Finset.insert_subset_insert _ h) tail⟩)

structure Restriction (f : ℕ → ℕ) : Prop where
  goal : f M60 = M60
  maskAnd : ∀ a, f a &&& M2 = f a
  maskOr : ∀ a, f a ||| M2 = M2
  mapAnd : ∀ a b, f (a &&& b) = f a &&& f b
  mapOr : ∀ a b, f (a ||| b) = f a ||| f b
  mapNot : ∀ a, f (M2 ^^^ a) = M2 ^^^ f a

theorem bin_restrict {f : ℕ → ℕ} (hf : Restriction f) {a b z : ℕ} (hz : z ∈ bopP a b) :
    ((Dead (f z) ∨ f z = f a ∨ f z = f b) ∧ charge (f a) + charge (f b) ≤ charge (f z) + 1) ∨
    (¬ Dead (f a) ∧ ¬ Dead (f b) ∧ f a ≠ f b ∧ f z ∈ bopP (f a) (f b)) := by
  have hop : f z = f a &&& f b ∨ f z = f a ||| f b := by
    have h := (Finset.mem_filter.mp hz).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact Or.inl (hf.mapAnd a b)
    · exact Or.inr (hf.mapOr a b)
  have sa (ha : Dead (f a)) : Dead (f z) ∨ f z = f b := by
    rcases ha with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, Nat.and_comm M2, Nat.or_comm M2, hf.maskAnd, hf.maskOr]
  have sb (hb : Dead (f b)) : Dead (f z) ∨ f z = f a := by
    rcases hb with e | e <;> rcases hop with h | h <;> rw [h, e] <;>
      simp [Dead, hf.maskAnd, hf.maskOr]
  by_cases ha : Dead (f a)
  · rcases sa ha with hd | he
    · exact Or.inl ⟨Or.inl hd, by by_cases hb : Dead (f b) <;> simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inr he), by simp [he, charge, ha, Nat.add_comm]⟩
  by_cases hb : Dead (f b)
  · rcases sb hb with hd | he
    · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb, hd]⟩
    · exact Or.inl ⟨Or.inr (Or.inl he), by simp [he, charge, ha, hb]⟩
  by_cases hd : Dead (f z)
  · exact Or.inl ⟨Or.inl hd, by simp [charge, ha, hb]⟩
  by_cases he : f a = f b
  · have hz' : f z = f b := by simpa [he] using hop
    exact Or.inl ⟨Or.inr (Or.inr hz'), by simp [charge, ha, hb]⟩
  · exact Or.inr ⟨ha, hb, he, Finset.mem_filter.mpr ⟨by simpa using hop, not_or.mp hd⟩⟩

theorem restrict_live {f : ℕ → ℕ} (hf : Restriction f) {k : ℕ} {s : Finset ℕ}
    (h : live bopP uopP M60 k s) :
    ∃ j, j + lost f s ≤ k ∧ build bopP uopP M60 j (pool f s) := by
  induction k generalizing s with
  | zero =>
    change s = {M60} at h
    subst s
    have hd : ¬ Dead M60 := not_or.mpr hM60_proper
    refine ⟨0, by simp [lost, hf.goal, hM60_proper.1, hM60_proper.2], ?_⟩
    change M60 ∈ pool f {M60}
    have hd' : ¬ Dead (f M60) := by rw [hf.goal]; exact hd
    simpa only [hf.goal] using pool_mem (Finset.mem_singleton_self M60) hd'
  | succ k ih =>
    rcases h with h | ⟨a, _, b, _, _, z, hz, fresh, r, rfl, tail⟩ |
      ⟨a, _, z, hz, fresh, r, rfl, tail⟩
    · obtain ⟨j, hj, hb⟩ := ih h
      exact ⟨j, by omega, hb⟩
    · obtain ⟨j, hj, ht⟩ := ih tail
      let s := insert a (insert b r)
      have ha : a ∈ s := by simp [s]
      have hb : b ∈ s := by simp [s]
      have hr : r ⊆ s := fun w hw => by simp [s, hw]
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a (insert b r)
      have hcb := lost_le f b r
      rcases bin_restrict hf hz with ⟨simple, hc⟩ | ⟨da, db, ne, hz'⟩
      · have hv : Dead (f z) ∨ f z ∈ pool f s := by
          by_cases d : Dead (f z)
          · exact Or.inl d
          · rcases simple.resolve_left d with e | e
            · exact Or.inr (e ▸ pool_mem ha (e ▸ d))
            · exact Or.inr (e ▸ pool_mem hb (e ▸ d))
        exact ⟨j, by omega, build_sub (pool_sub hr' hv) ht⟩
      · have hv : pool f (insert z r) ⊆ insert (f z) (pool f s) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inl ⟨f a, pool_mem ha da, f b, pool_mem hb db, ne,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, db, ite_false, Nat.add_zero] at hca hcb
        omega
    · obtain ⟨j, hj, ht⟩ := ih tail
      have hr : r ⊆ insert a r := Finset.subset_insert _ _
      have hr' := pool_mono (f := f) hr
      have hzout : z ∉ r := fun h => fresh (hr h)
      rw [lost_eq f z r hzout] at hj
      have hca := lost_le f a r
      have hn : f z = M2 ^^^ f a := by
        have hmem : z ∈ ({M2 ^^^ a} : Finset ℕ).filter (fun x => x ≠ 0 ∧ x ≠ M2) := hz
        have he : z = M2 ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hmem).1
        rw [he, hf.mapNot]
      by_cases dz : Dead (f z)
      · exact ⟨j, by by_cases da : Dead (f a) <;> simp [charge, da] at hca <;> omega,
          build_sub (pool_sub hr' (Or.inl dz)) ht⟩
      · have da : ¬ Dead (f a) := by
          rintro (e | e) <;> apply dz <;> simp [Dead, hn, e]
        have hz' : f z ∈ uopP (f a) := by
          simp only [uopP, NT, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨hn, not_or.mp dz⟩
        have hv : pool f (insert z r) ⊆ insert (f z) (pool f (insert a r)) :=
          pool_sub (fun w hw => Finset.mem_insert_of_mem (hr' hw)) (Or.inr (Finset.mem_insert_self _ _))
        refine ⟨j+1, ?_, Or.inr (Or.inr ⟨f a, pool_mem (Finset.mem_insert_self _ _) da,
          f z, hz', build_sub hv ht⟩)⟩
        simp only [charge, da, ite_false, Nat.add_zero] at hca
        omega

def project (keep p q x : ℕ) : ℕ :=
  ((x &&& keep) &&& M2) ||| ((M2 ^^^ keep) &&&
    ((if x.testBit p then M60 else 0) ||| (if x.testBit q then NGOAL else 0)))

def pick (keep p q i : ℕ) := if keep.testBit i then i else if i < P then p else q

theorem project_bit (keep p q x i : ℕ) : (project keep p q x).testBit i =
    (decide (i < 2 * P) && x.testBit (pick keep p q i)) := by
  unfold project pick
  rw [← hNGOAL_def]
  by_cases hi : i < P <;> by_cases hj : i < 2 * P <;>
    cases h₀ : keep.testBit i <;> cases h₁ : x.testBit p <;> cases h₂ : x.testBit q <;>
    simp [hi, hj, h₀, h₁, h₂, testBit_M2, testBit_M60] <;> omega

theorem project_hom {keep p q : ℕ} (hp : p < P) (hq : P ≤ q) (hq' : q < 2 * P) :
    Restriction (project keep p q) := by
  have hi {x i : ℕ} (h : 2 * P ≤ i) : (project keep p q x).testBit i = false := by
    simp [project_bit, Nat.not_lt_of_ge h]
  refine ⟨?_, fun _ => land_M2 (fun _ => hi), fun _ => lor_M2 (fun _ => hi), ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro i
    rw [project_bit, testBit_M60, testBit_M60]
    by_cases h : i < P <;> cases e : keep.testBit i <;> simp [pick, h, e, hp, Nat.not_lt_of_ge hq] <;> omega
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_land]
    cases decide (i < 2 * P) <;> simp
  · intro a b; apply Nat.eq_of_testBit_eq; intro i
    simp only [project_bit, Nat.testBit_lor]
    cases decide (i < 2 * P) <;> simp
  · intro a; apply Nat.eq_of_testBit_eq; intro i
    by_cases h : i < 2 * P
    · have h' : pick keep p q i < 2 * P := by unfold pick; split_ifs <;> omega
      simp [project_bit, testBit_M2, h, h']
    · simp [project_bit, testBit_M2, h]

def viable (k : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (k + 1) &&
    (if Nat.beq ws.length (k + 1) then Nat.beq (ncuts false ws) M60 else
     if Nat.beq ws.length k then disjPair ws else Nat.beq (ncuts true ws) M60)

theorem live_viable {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) : viable k ws = true := by
  have hc := live_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  refine Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hc, ?_⟩
  split_ifs with h1 h2
  · exact Nat.beq_eq.mpr (ncuts0_of_live hn h (Or.inr (Nat.beq_eq.mp h1)))
  · exact disjPair_of_live hn h (Nat.beq_eq.mp h2)
  · exact Nat.beq_eq.mpr (ncuts1_of_live h)

def excludes (k : ℕ) (av : List ℕ) : Bool :=
  av.sublists.all (fun l => !viable k l || !nopt k l)

theorem excludes_sound {k : ℕ} {av : List ℕ} (hn : av.Nodup) (he : excludes k av = true)
    (hb : build bopP uopP M60 k av.toFinset) : False := by
  obtain ⟨S, hS, h⟩ := compress hb
  let l := av.filter (fun x => decide (x ∈ S))
  have hl : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have h' : live bopP uopP M60 k l.toFinset := hl ▸ h
  have nd : l.Nodup := hn.filter _
  have chk := List.all_eq_true.mp he l (List.mem_sublists.mpr List.filter_sublist)
  simp [live_viable nd h', nopt_complete k l nd h'] at chk

def survivors (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  (l.map f).filter (fun x => decide (¬ Dead x))

theorem survivors_pool (f : ℕ → ℕ) (l : List ℕ) :
    (survivors f l).toFinset = pool f l.toFinset := by
  ext x; simp [survivors, pool]

def checkPlan (k : ℕ) (l : List ℕ) (keep p q : ℕ) : Bool :=
  let f := project keep p q
  let xs := survivors f l
  decide (p < P ∧ P ≤ q ∧ q < 2 * P) && decide xs.Nodup &&
    excludes (k - lost f l.toFinset) xs

theorem checkPlan_sound {k : ℕ} {l : List ℕ} {keep p q : ℕ} (h : checkPlan k l keep p q = true)
    (bad : live bopP uopP M60 k l.toFinset) : False := by
  simp only [checkPlan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, hb⟩ := restrict_live (project_hom (keep := keep) h.1.1.1 h.1.1.2.1 h.1.1.2.2) bad
  apply excludes_sound h.1.2 h.2
  rw [survivors_pool]
  exact build_mono hb (by omega)

inductive Hint where
  | direct
  | branch
  | cut (keep p q : ℕ)

def key (l : List ℕ) : ℕ :=
  l.foldr (fun x h => h + ((x % 65521 + 17) ^ 3 % 1000000007)) 0

def h0 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9300930093 60) 0x9300930093009) 60) 0x300930093000000) 60) 0xfffff) 60) 0xfffffffffffffff) 0 144
def h1 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2ca02ca02ca 60) 0x2ca02ca02ca02c) 60) 0xa02ca02ca000000) 60) 0xffff0) 60) 0xffffffff0000) 16 145
def h2 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2ca02ca02ca 60) 0x2ca02ca02ca02c) 60) 0xa02ca02ca000000) 60) 0xffff0) 60) 0xffffffffffff) 0 145
def h3 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25b025b025b 60) 0x25b025b025b025) 60) 0xb025b025b000000) 60) 0xfffff) 60) 0xfffffff00000000) 32 144
def h4 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2db02db02db 60) 0x2db02db02db02d) 60) 0xb02db02db000000) 60) 0xfffff) 60) 0xfffffffffffffff) 0 144
def h5 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ee03ee03ee 60) 0x3ee03ee03ee03e) 60) 0xe03ee03ee000000) 60) 0xffff0) 60) 0xffffffffffff) 0 145
def h6 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff03ff03ff 60) 0x3ff03ff03ff03f) 60) 0xf03ff03ff000000) 60) 0xfffff) 60) 0xfffffffffffffff) 0 144
def h7 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x58505850585 60) 0x58505850585058) 60) 0x505850585000000) 60) 0xffffffff0000f) 60) 0xfff00000000ffff) 0 144
def h8 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x98609860986 60) 0x98609860986098) 60) 0x609860986000000) 60) 0xffffffffffff0) 60) 0xffff) 0 145
def h9 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9a009a009a0 60) 0x9a009a009a009a) 60) 0x9a009a0000000) 60) 0xffffffffffff0) 60) 0xffffffff0000) 16 149
def h10 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd300d300d30 60) 0xd300d300d300d3) 60) 0xd300d30000000) 60) 0xffff0000fffff) 60) 0xfffffff00000000) 32 148
def h11 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdb00db00db0 60) 0xdb00db00db00db) 60) 0xdb00db0000000) 60) 0xfffffffffffff) 60) 0xfffffffffff0000) 16 148
def h12 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ac01ac01ac0 60) 0x1ac01ac01ac01ac) 60) 0x1ac01ac0000000) 60) 0xffffffff0) 60) 0xffffffff0000) 16 150
def h13 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1aca1aca1aca 60) 0x1aca1aca1aca1ac) 60) 0xa1aca1aca000000) 60) 0xffffffff0) 60) 0xffffffff0000) 16 145
def h14 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e501e501e50 60) 0x1e501e501e501e5) 60) 0x1e501e50000000) 60) 0xfffff) 60) 0xfffffff00000000) 32 148
def h15 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e5b1e5b1e5b 60) 0x1e5b1e5b1e5b1e5) 60) 0xb1e5b1e5b000000) 60) 0xfffff) 60) 0xfffffff00000000) 32 144
def h16 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ed01ed01ed0 60) 0x1ed01ed01ed01ed) 60) 0x1ed01ed0000000) 60) 0xfffffffff) 60) 0xfffffffffff0000) 16 148
def h17 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x138c138c138c 60) 0x138c138c138c138) 60) 0xc138c138c000000) 60) 0xffffffff00000) 60) 0xffff) 0 146
def h18 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x13e013e013e0 60) 0x13e013e013e013e) 60) 0x13e013e0000000) 60) 0xffffffff00000) 60) 0xffff0000) 16 149
def h19 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x13ec13ec13ec 60) 0x13ec13ec13ec13e) 60) 0xc13ec13ec000000) 60) 0xffffffff00000) 60) 0xffffffff) 0 146
def h20 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x178d178d178d 60) 0x178d178d178d178) 60) 0xd178d178d000000) 60) 0xffffffff0000f) 60) 0xfff00000000ffff) 0 144
def h21 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x17f017f017f0 60) 0x17f017f017f017f) 60) 0x17f017f0000000) 60) 0xffffffff0000f) 60) 0xfff0000ffff0000) 16 148
def h22 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1b8e1b8e1b8e 60) 0x1b8e1b8e1b8e1b8) 60) 0xe1b8e1b8e000000) 60) 0xffffffffffff0) 60) 0xffff) 0 145
def h23 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1be01be01be0 60) 0x1be01be01be01be) 60) 0x1be01be0000000) 60) 0xffffffffffff0) 60) 0xffffffff0000) 16 149
def h24 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1bee1bee1bee 60) 0x1bee1bee1bee1be) 60) 0xe1bee1bee000000) 60) 0xffffffffffff0) 60) 0xffffffffffff) 0 145
def h25 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f701f701f70 60) 0x1f701f701f701f7) 60) 0x1f701f70000000) 60) 0xffff0000fffff) 60) 0xfffffff00000000) 32 148
def h26 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f7f1f7f1f7f 60) 0x1f7f1f7f1f7f1f7) 60) 0xf1f7f1f7f000000) 60) 0xffff0000fffff) 60) 0xfffffff00000000) 32 144
def h27 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff1fff1fff 60) 0x1fff1fff1fff1ff) 60) 0xf1fff1fff000000) 60) 0xfffffffffffff) 60) 0xfffffffffffffff) 0 144
def h28 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x601360136013 60) 0x601360136013601) 60) 0x3601360130000ff) 60) 0xff0000000000000) 60) 0xffffffffffff) 0 144
def h29 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x608360836083 60) 0x608360836083608) 60) 0x3608360830000ff) 60) 0xff00000000fffff) 60) 0xfff00000000ffff) 0 144
def h30 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x609060906090 60) 0x609060906090609) 60) 0x609060900000ff) 60) 0xff00000000fffff) 60) 0xfffffffffff0000) 16 148
def h31 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6c806c806c80 60) 0x6c806c806c806c8) 60) 0x6c806c800000ff) 60) 0xff0000fffffffff) 60) 0xfff000000000000) 48 151
def h32 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21b021b021b0 60) 0x21b021b021b021b) 60) 0x21b021b0ffffff) 60) 0xff000000000000f) 60) 0xfff0000ffff0000) 16 148
def h33 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x258025802580 60) 0x258025802580258) 60) 0x25802580ffffff) 60) 0xffffffffff0000f) 60) 0xfff000000000000) 48 151
def h34 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x602660266026 60) 0x602660266026602) 60) 0x660266026ffff00) 60) 0x0) 60) 0xffffffffffff) 0 145
def h35 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x618661866186 60) 0x618661866186618) 60) 0x661866186ffff00) 60) 0xffff0) 60) 0xffff) 0 145
def h36 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x682068206820 60) 0x682068206820682) 60) 0x68206820ffff00) 60) 0xffffffff00000) 60) 0xffffffff0000) 16 149
def h37 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c304c304c30 60) 0x4c304c304c304c3) 60) 0x4c304c30ffffff) 60) 0xffffff000000000) 60) 0xffff00000000) 32 148
def h38 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe04ae04ae04a 60) 0xe04ae04ae04ae04) 60) 0xae04ae04a000000) 60) 0x0) 60) 0xffffffffffff) 0 145
def h39 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe2c0e2c0e2c0 60) 0xe2c0e2c0e2c0e2c) 60) 0xe2c0e2c0000000) 60) 0xffff0) 60) 0xffffffff0000) 16 150
def h40 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe2cae2cae2ca 60) 0xe2cae2cae2cae2c) 60) 0xae2cae2ca000000) 60) 0xffff0) 60) 0xffffffffffff) 0 145
def h41 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf840f840f840 60) 0xf840f840f840f84) 60) 0xf840f840000000) 60) 0xffff00000) 60) 0xffffffff0000) 16 150
def h42 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf84af84af84a 60) 0xf84af84af84af84) 60) 0xaf84af84a000000) 60) 0xffff00000) 60) 0xffffffffffff) 0 145
def h43 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfac0fac0fac0 60) 0xfac0fac0fac0fac) 60) 0xfac0fac0000000) 60) 0xffffffff0) 60) 0xffffffff0000) 16 150
def h44 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc20bc20bc20b 60) 0xc20bc20bc20bc20) 60) 0xbc20bc20b0000ff) 60) 0xff00000000fffff) 60) 0xfff000000000000) 48 144
def h45 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc250c250c250 60) 0xc250c250c250c25) 60) 0xc250c2500000ff) 60) 0xff00000000fffff) 60) 0xfffffff00000000) 32 148
def h46 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc25bc25bc25b 60) 0xc25bc25bc25bc25) 60) 0xbc25bc25b0000ff) 60) 0xff00000000fffff) 60) 0xfffffff00000000) 32 144
def h47 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xde00de00de00 60) 0xde00de00de00de0) 60) 0xde00de000000ff) 60) 0xff00000000fffff) 60) 0xfff000000000000) 48 153
def h48 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xde50de50de50 60) 0xde50de50de50de5) 60) 0xde50de500000ff) 60) 0xff00000000fffff) 60) 0xfffffff00000000) 32 148
def h49 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe05be05be05b 60) 0xe05be05be05be05) 60) 0xbe05be05b0000ff) 60) 0xff0000000000000) 60) 0xffffffffffff) 0 144
def h50 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe28be28be28b 60) 0xe28be28be28be28) 60) 0xbe28be28b0000ff) 60) 0xff00000000fffff) 60) 0xfff00000000ffff) 0 144
def h51 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe2d0e2d0e2d0 60) 0xe2d0e2d0e2d0e2d) 60) 0xe2d0e2d00000ff) 60) 0xff00000000fffff) 60) 0xfffffffffff0000) 16 148
def h52 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe2dbe2dbe2db 60) 0xe2dbe2dbe2dbe2d) 60) 0xbe2dbe2db0000ff) 60) 0xff00000000fffff) 60) 0xfffffffffffffff) 0 144
def h53 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfc50fc50fc50 60) 0xfc50fc50fc50fc5) 60) 0xfc50fc500000ff) 60) 0xff0000ffff00000) 60) 0xffffffff0000) 16 148
def h54 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfe80fe80fe80 60) 0xfe80fe80fe80fe8) 60) 0xfe80fe800000ff) 60) 0xff0000fffffffff) 60) 0xfff000000000000) 48 151
def h55 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfed0fed0fed0 60) 0xfed0fed0fed0fed) 60) 0xfed0fed00000ff) 60) 0xff0000fffffffff) 60) 0xfffffffffff0000) 16 148
def h56 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb00cb00cb00c 60) 0xb00cb00cb00cb00) 60) 0xcb00cb00cffff00) 60) 0xffffffff00000) 60) 0x0) 80 146
def h57 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb00cb00cb00c 60) 0xb00cb00cb00cb00) 60) 0xcb00cb00cffff00) 60) 0xffffffff00000) 60) 0xffff) 0 146
def h58 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb060b060b060 60) 0xb060b060b060b06) 60) 0xb060b060ffff00) 60) 0xffffffff00000) 60) 0xffff0000) 16 149
def h59 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb06cb06cb06c 60) 0xb06cb06cb06cb06) 60) 0xcb06cb06cffff00) 60) 0xffffffff00000) 60) 0xffff0000) 16 146
def h60 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb380b380b380 60) 0xb380b380b380b38) 60) 0xb380b380ffff00) 60) 0xffffffff00000) 60) 0x0) 80 151
def h61 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb38cb38cb38c 60) 0xb38cb38cb38cb38) 60) 0xcb38cb38cffff00) 60) 0xffffffff00000) 60) 0xffff) 0 146
def h62 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb3e0b3e0b3e0 60) 0xb3e0b3e0b3e0b3e) 60) 0xb3e0b3e0ffff00) 60) 0xffffffff00000) 60) 0xffff0000) 16 149
def h63 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x830d830d830d 60) 0x830d830d830d830) 60) 0xd830d830dffffff) 60) 0xff000000000000f) 60) 0xfff000000000000) 48 144
def h64 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x837083708370 60) 0x837083708370837) 60) 0x83708370ffffff) 60) 0xff000000000000f) 60) 0xfff000000000000) 48 148
def h65 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940d940d940d 60) 0x940d940d940d940) 60) 0xd940d940dffffff) 60) 0xffffff000000000) 60) 0x0) 96 144
def h66 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x947094709470 60) 0x947094709470947) 60) 0x94709470ffffff) 60) 0xffffff000000000) 60) 0x0) 96 148
def h67 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x947d947d947d 60) 0x947d947d947d947) 60) 0xd947d947dffffff) 60) 0xffffff000000000) 60) 0x0) 96 144
def h68 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x970097009700 60) 0x970097009700970) 60) 0x97009700ffffff) 60) 0xffffff00000000f) 60) 0xfff000000000000) 48 152
def h69 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x970d970d970d 60) 0x970d970d970d970) 60) 0xd970d970dffffff) 60) 0xffffff00000000f) 60) 0xfff000000000000) 48 144
def h70 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x977097709770 60) 0x977097709770977) 60) 0x97709770ffffff) 60) 0xffffff00000000f) 60) 0xfff000000000000) 48 148
def h71 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa38da38da38d 60) 0xa38da38da38da38) 60) 0xda38da38dffffff) 60) 0xff000000000000f) 60) 0xfff00000000ffff) 0 144
def h72 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa3f0a3f0a3f0 60) 0xa3f0a3f0a3f0a3f) 60) 0xa3f0a3f0ffffff) 60) 0xff000000000000f) 60) 0xfff0000ffff0000) 16 148
def h73 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb40db40db40d 60) 0xb40db40db40db40) 60) 0xdb40db40dffffff) 60) 0xffffffffff00000) 60) 0xffff) 0 144
def h74 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb470b470b470 60) 0xb470b470b470b47) 60) 0xb470b470ffffff) 60) 0xffffffffff00000) 60) 0xffff0000) 16 148
def h75 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb780b780b780 60) 0xb780b780b780b78) 60) 0xb780b780ffffff) 60) 0xffffffffff0000f) 60) 0xfff000000000000) 48 151
def h76 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb7f0b7f0b7f0 60) 0xb7f0b7f0b7f0b7f) 60) 0xb7f0b7f0ffffff) 60) 0xffffffffff0000f) 60) 0xfff0000ffff0000) 16 148
def h77 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe06ee06ee06e 60) 0xe06ee06ee06ee06) 60) 0xee06ee06effff00) 60) 0x0) 60) 0xffffffffffff) 0 145
def h78 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe38ee38ee38e 60) 0xe38ee38ee38ee38) 60) 0xee38ee38effff00) 60) 0xffff0) 60) 0xffff) 0 145
def h79 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe3e0e3e0e3e0 60) 0xe3e0e3e0e3e0e3e) 60) 0xe3e0e3e0ffff00) 60) 0xffff0) 60) 0xffffffff0000) 16 149
def h80 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf80ef80ef80e 60) 0xf80ef80ef80ef80) 60) 0xef80ef80effff00) 60) 0xffffffff00000) 60) 0xffff) 0 145
def h81 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf860f860f860 60) 0xf860f860f860f86) 60) 0xf860f860ffff00) 60) 0xffffffff00000) 60) 0xffffffff0000) 16 149
def h82 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf86ef86ef86e 60) 0xf86ef86ef86ef86) 60) 0xef86ef86effff00) 60) 0xffffffff00000) 60) 0xffffffffffff) 0 145
def h83 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfb80fb80fb80 60) 0xfb80fb80fb80fb8) 60) 0xfb80fb80ffff00) 60) 0xffffffffffff0) 60) 0x0) 64 151
def h84 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbe0fbe0fbe0 60) 0xfbe0fbe0fbe0fbe) 60) 0xfbe0fbe0ffff00) 60) 0xffffffffffff0) 60) 0xffffffff0000) 16 149
def h85 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc30fc30fc30f 60) 0xc30fc30fc30fc30) 60) 0xfc30fc30fffffff) 60) 0xff00000000fffff) 60) 0xfff000000000000) 48 144
def h86 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc370c370c370 60) 0xc370c370c370c37) 60) 0xc370c370ffffff) 60) 0xff00000000fffff) 60) 0xfffffff00000000) 32 148
def h87 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc37fc37fc37f 60) 0xc37fc37fc37fc37) 60) 0xfc37fc37fffffff) 60) 0xff00000000fffff) 60) 0xfffffff00000000) 32 144
def h88 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdc70dc70dc70 60) 0xdc70dc70dc70dc7) 60) 0xdc70dc70ffffff) 60) 0xffffff000000000) 60) 0xffff00000000) 32 148
def h89 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdc7fdc7fdc7f 60) 0xdc7fdc7fdc7fdc7) 60) 0xfdc7fdc7fffffff) 60) 0xffffff000000000) 60) 0xffff00000000) 32 144
def h90 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdf00df00df00 60) 0xdf00df00df00df0) 60) 0xdf00df00ffffff) 60) 0xffffff0000fffff) 60) 0xfff000000000000) 48 152
def h91 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdf0fdf0fdf0f 60) 0xdf0fdf0fdf0fdf0) 60) 0xfdf0fdf0fffffff) 60) 0xffffff0000fffff) 60) 0xfff000000000000) 48 144
def h92 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe38fe38fe38f 60) 0xe38fe38fe38fe38) 60) 0xfe38fe38fffffff) 60) 0xff00000000fffff) 60) 0xfff00000000ffff) 0 144
def h93 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe3f0e3f0e3f0 60) 0xe3f0e3f0e3f0e3f) 60) 0xe3f0e3f0ffffff) 60) 0xff00000000fffff) 60) 0xfffffffffff0000) 16 148
def h94 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe3ffe3ffe3ff 60) 0xe3ffe3ffe3ffe3f) 60) 0xfe3ffe3ffffffff) 60) 0xff00000000fffff) 60) 0xfffffffffffffff) 0 144
def h95 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfc0ffc0ffc0f 60) 0xfc0ffc0ffc0ffc0) 60) 0xffc0ffc0fffffff) 60) 0xffffffffff00000) 60) 0xffff) 0 144
def h96 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfc7ffc7ffc7f 60) 0xfc7ffc7ffc7ffc7) 60) 0xffc7ffc7fffffff) 60) 0xffffffffff00000) 60) 0xffffffffffff) 0 144
def h97 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff80ff80ff80 60) 0xff80ff80ff80ff8) 60) 0xff80ff80ffffff) 60) 0xfffffffffffffff) 60) 0xfff000000000000) 48 151
def h98 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff8fff8fff8f 60) 0xff8fff8fff8fff8) 60) 0xfff8fff8fffffff) 60) 0xfffffffffffffff) 60) 0xfff00000000ffff) 0 144
def h99 : Hint := .cut (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff0fff0fff0 60) 0xfff0fff0fff0fff) 60) 0xfff0fff0ffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffff0000) 16 148
def h10g0 (x : ℕ) : Hint := (if x ≤ 2555545090 then (if x ≤ 2412414185 then (if x ≤ 2183314612 then (if x ≤ 2140873387 then (if x ≤ 1998646776 then h35 else h35) else (if x ≤ 2144706710 then h31 else h29)) else (if x ≤ 2367694559 then (if x ≤ 2270187574 then h8 else h32) else (if x ≤ 2370877254 then h4 else h35))) else (if x ≤ 2459138710 then (if x ≤ 2454855410 then (if x ≤ 2416247508 then h9 else h35) else (if x ≤ 2457362579 then h7 else h0)) else (if x ≤ 2516937188 then (if x ≤ 2513103865 then h73 else h23) else (if x ≤ 2530156533 then h35 else h92)))) else (if x ≤ 2714824369 then (if x ≤ 2642030415 then (if x ≤ 2603422513 then (if x ≤ 2599589190 then h28 else h33) else (if x ≤ 2639235357 then h37 else h7)) else (if x ≤ 2672383144 then (if x ≤ 2656816286 then h0 else h34) else (if x ≤ 2676216467 then h10 else h35))) else (if x ≤ 2802876220 then (if x ≤ 2739925037 then (if x ≤ 2730679508 then h8 else h51) else (if x ≤ 2799042897 then h28 else h9)) else (if x ≤ 2831369188 then (if x ≤ 2826410362 then h30 else Hint.branch) else (if x ≤ 2841484122 then h29 else h36)))))
def h10g1 (x : ℕ) : Hint := (if x ≤ 2990648467 then (if x ≤ 2917854513 then h7 else h10) else (if x ≤ 3025864069 then h30 else h11))
def hints10 (x : ℕ) : Hint := (if x ≤ 2899204316 then h10g0 x else h10g1 x)
def h9g0 (x : ℕ) : Hint := (if x ≤ 2687954715 then (if x ≤ 2557756832 then (if x ≤ 2487018735 then (if x ≤ 2245072716 then (if x ≤ 2171128120 then Hint.branch else Hint.branch) else (if x ≤ 2485560120 then h4 else Hint.branch)) else (if x ≤ 2534143806 then (if x ≤ 2528864678 then h23 else h4) else (if x ≤ 2555574881 then h87 else h73))) else (if x ≤ 2586537534 then (if x ≤ 2563338039 then (if x ≤ 2562434217 then Hint.branch else h4) else (if x ≤ 2573612602 then Hint.branch else Hint.branch)) else (if x ≤ 2657304472 then (if x ≤ 2631701428 then h73 else Hint.branch) else (if x ≤ 2672717463 then Hint.branch else h25)))) else (if x ≤ 2838247843 then (if x ≤ 2737879917 then (if x ≤ 2713197287 then (if x ≤ 2709423914 then h51 else h4) else (if x ≤ 2718668635 then h50 else h22)) else (if x ≤ 2799377216 then (if x ≤ 2773066309 then h23 else h4) else (if x ≤ 2831398979 then h12 else h88))) else (if x ≤ 2872188832 then (if x ≤ 2843066271 then (if x ≤ 2838258315 then h16 else h45) else (if x ≤ 2862361632 then h16 else h71)) else (if x ≤ 2887199410 then (if x ≤ 2875887312 then h12 else h45) else (if x ≤ 2888044602 then h4 else h2)))))
def h9g1 (x : ℕ) : Hint := (if x ≤ 3002386715 then (if x ≤ 2949966751 then (if x ≤ 2929691994 then (if x ≤ 2922380781 then (if x ≤ 2915493390 then h57 else h4) else (if x ≤ 2929396345 then h81 else h57)) else (if x ≤ 2947510669 then (if x ≤ 2941187658 then Hint.branch else h73) else (if x ≤ 2949062929 then h73 else h20))) else (if x ≤ 2981443178 then (if x ≤ 2975569795 then (if x ≤ 2966475760 then h2 else h4) else (if x ≤ 2976458194 then h23 else h2)) else (if x ≤ 2989021385 then (if x ≤ 2987314420 then h72 else h12) else (if x ≤ 2994492733 then h45 else h2)))) else (if x ≤ 3078758571 then (if x ≤ 3063235735 then (if x ≤ 3056056098 then (if x ≤ 3032631809 then h73 else h2) else (if x ≤ 3059539384 then h2 else h52)) else (if x ≤ 3074504783 then (if x ≤ 3064298843 then h24 else h50) else (if x ≤ 3077172602 then h49 else h68))) else (if x ≤ 3116585896 then (if x ≤ 3087498309 then (if x ≤ 3084906327 then h68 else h2) else (if x ≤ 3102906745 then h4 else Hint.branch)) else (if x ≤ 3140641365 then (if x ≤ 3133209397 then h73 else h23) else (if x ≤ 3145188245 then h86 else h4)))))
def h9g2 (x : ℕ) : Hint := (if x ≤ 3279994711 then (if x ≤ 3232085516 then (if x ≤ 3198371851 then (if x ≤ 3171693541 then (if x ≤ 3169915848 then h57 else h57) else (if x ≤ 3192313316 then h45 else h57)) else (if x ≤ 3214470521 then (if x ≤ 3211059959 then h2 else h57) else (if x ≤ 3224887027 then h58 else h57))) else (if x ≤ 3256467288 then (if x ≤ 3236240212 then (if x ≤ 3233603715 then h20 else h77) else (if x ≤ 3242004808 then h57 else h75)) else (if x ≤ 3270384557 then (if x ≤ 3259869150 then h49 else h51) else (if x ≤ 3271607622 then h12 else h54)))) else (if x ≤ 3378730843 then (if x ≤ 3320305275 then (if x ≤ 3315473982 then (if x ≤ 3310413137 then h2 else h86) else (if x ≤ 3316039603 then h23 else h73)) else (if x ≤ 3329415049 then (if x ≤ 3322340778 then h49 else h2) else (if x ≤ 3339059833 then h12 else h45))) else (if x ≤ 3458429508 then (if x ≤ 3404078549 then (if x ≤ 3392409994 then h16 else h58) else (if x ≤ 3432982181 then h84 else h2)) else (if x ≤ 3480585576 then (if x ≤ 3469838264 then h2 else h73) else (if x ≤ 3480937516 then h2 else h2)))))
def h9g3 (x : ℕ) : Hint := (if x ≤ 3642866095 then (if x ≤ 3605680179 then (if x ≤ 3591863701 then (if x ≤ 3566078384 then h2 else (if x ≤ 3574732611 then h2 else h12)) else (if x ≤ 3594426711 then h45 else (if x ≤ 3596027434 then h57 else h88))) else (if x ≤ 3633739305 then (if x ≤ 3611853103 then Hint.branch else (if x ≤ 3629703852 then h2 else h25)) else (if x ≤ 3634737275 then h2 else (if x ≤ 3640606101 then h2 else h20)))) else (if x ≤ 3713350241 then (if x ≤ 3681736748 then (if x ≤ 3651220943 then h45 else (if x ≤ 3664965523 then h82 else h2)) else (if x ≤ 3694095649 then h57 else (if x ≤ 3703297254 then h73 else h2))) else (if x ≤ 3756409674 then (if x ≤ 3731094227 then h2 else (if x ≤ 3738512856 then h4 else h68)) else (if x ≤ 3812139478 then (if x ≤ 3776666379 then h2 else h2) else (if x ≤ 3829957007 then h50 else h57)))))
def hints9 (x : ℕ) : Hint := (if x ≤ 3150560657 then (if x ≤ 2913764406 then h9g0 x else h9g1 x) else (if x ≤ 3554505535 then h9g2 x else h9g3 x))
def h8g0 (x : ℕ) : Hint := (if x ≤ 2182825203 then (if x ≤ 2049182846 then (if x ≤ 1947847334 then (if x ≤ 1873902738 then (if x ≤ 1826777667 then h99 else h12) else (if x ≤ 1895333813 then h13 else h39)) else (if x ≤ 1969278409 then (if x ≤ 1965990593 then h17 else h44) else (if x ≤ 2012476395 then h99 else h14))) else (if x ≤ 2126900815 then (if x ≤ 2086420991 then (if x ≤ 2052956219 then h12 else h99) else (if x ≤ 2123127442 then h39 else h45)) else (if x ≤ 2141209667 then (if x ≤ 2139136148 then h12 else h2) else (if x ≤ 2171157911 then h14 else h14)))) else (if x ≤ 2215646244 then (if x ≤ 2202120564 then (if x ≤ 2186769837 then (if x ≤ 2184514225 then h2 else h81) else (if x ≤ 2195158740 then h90 else h22)) else (if x ≤ 2213080744 then (if x ≤ 2211224428 then h1 else h45) else (if x ≤ 2213406379 then h75 else h14))) else (if x ≤ 2229262149 then (if x ≤ 2218987586 then (if x ≤ 2218083764 then h24 else h50) else (if x ≤ 2226958342 then h14 else h99)) else (if x ≤ 2245102507 then (if x ≤ 2240728466 then h91 else h39) else (if x ≤ 2253523338 then h14 else h44)))))
def h8g1 (x : ℕ) : Hint := (if x ≤ 2305581453 then (if x ≤ 2287269601 then (if x ≤ 2271108092 then (if x ≤ 2265208835 then (if x ≤ 2262139713 then h16 else h2) else (if x ≤ 2269155277 then h25 else h47)) else (if x ≤ 2276387220 then (if x ≤ 2276065160 then h78 else h16) else (if x ≤ 2284033024 then h85 else h53))) else (if x ≤ 2297818295 then (if x ≤ 2289312152 then (if x ≤ 2287350975 then h75 else h57) else (if x ≤ 2289590840 then h39 else h65)) else (if x ≤ 2301748130 then (if x ≤ 2300902938 then h44 else h88) else (if x ≤ 2304677631 then h91 else h16)))) else (if x ≤ 2327467934 then (if x ≤ 2315328727 then (if x ≤ 2311495404 then (if x ≤ 2306234692 then h14 else h51) else (if x ≤ 2312925178 then h22 else h83)) else (if x ≤ 2321202110 then (if x ≤ 2318506385 then h20 else h14) else (if x ≤ 2326908395 then h71 else h38))) else (if x ≤ 2343099873 then (if x ≤ 2334251665 then (if x ≤ 2328780317 then h14 else h14) else (if x ≤ 2336084309 then h51 else h79)) else (if x ≤ 2354891186 then (if x ≤ 2354799962 then h38 else h99) else (if x ≤ 2361214197 then h81 else h17)))))
def h8g2 (x : ℕ) : Hint := (if x ≤ 2402724913 then (if x ≤ 2381510165 then (if x ≤ 2373944842 then (if x ≤ 2372390741 then (if x ≤ 2370212953 then h23 else h90) else (if x ≤ 2373678898 then Hint.direct else h47)) else (if x ≤ 2380179288 then (if x ≤ 2375492081 then h60 else h38) else (if x ≤ 2381228848 then Hint.direct else h56))) else (if x ≤ 2396923156 then (if x ≤ 2386869774 then (if x ≤ 2383692116 then h41 else h78) else (if x ≤ 2395815030 then h14 else h63)) else (if x ≤ 2399298316 then (if x ≤ 2399105107 then h68 else h12) else (if x ≤ 2399547886 then h99 else h39)))) else (if x ≤ 2428715856 then (if x ≤ 2412472818 then (if x ≤ 2404686314 then (if x ≤ 2402994667 then h12 else h23) else (if x ≤ 2408196261 then h45 else h82)) else (if x ≤ 2416090243 then (if x ≤ 2414960877 then h99 else h38) else (if x ≤ 2418517503 then h47 else h2))) else (if x ≤ 2455440701 then (if x ≤ 2446335337 then (if x ≤ 2440488943 then h3 else h50) else (if x ≤ 2451667328 then h47 else h16)) else (if x ≤ 2462819494 then (if x ≤ 2456344828 then h98 else h73) else (if x ≤ 2464592260 then h69 else h38)))))
def h8g3 (x : ℕ) : Hint := (if x ≤ 2501201837 then (if x ≤ 2484947177 then (if x ≤ 2473960158 then (if x ≤ 2473049703 then (if x ≤ 2472968329 then h53 else h68) else (if x ≤ 2473242912 then h38 else h38)) else (if x ≤ 2478002371 then (if x ≤ 2476939263 then h40 else h45) else (if x ≤ 2480400297 then h14 else h90))) else (if x ≤ 2490876130 then (if x ≤ 2488208311 then (if x ≤ 2487048526 then h18 else h44) else (if x ≤ 2490319589 then h14 else h38)) else (if x ≤ 2493907862 then (if x ≤ 2492462099 then h44 else h12) else (if x ≤ 2498715818 then h17 else h38)))) else (if x ≤ 2528234655 then (if x ≤ 2511452473 then (if x ≤ 2505777366 then (if x ≤ 2504131338 then h2 else h12) else (if x ≤ 2509674780 then h41 else h41)) else (if x ≤ 2518011179 then (if x ≤ 2516610273 then h45 else h12) else (if x ≤ 2527838379 then h71 else h65))) else (if x ≤ 2535359198 then (if x ≤ 2531536859 then (if x ≤ 2530442245 then h78 else h17) else (if x ≤ 2532072248 then h14 else h40)) else (if x ≤ 2541620630 then (if x ≤ 2539132571 then h51 else h16) else (if x ≤ 2543694149 then h2 else h81)))))
def h8g4 (x : ℕ) : Hint := (if x ≤ 2583619376 then (if x ≤ 2569413953 then (if x ≤ 2558891773 then (if x ≤ 2554229453 then (if x ≤ 2550818891 then h14 else h80) else (if x ≤ 2554344893 then h81 else h39)) else (if x ≤ 2564264185 then (if x ≤ 2562464008 then h3 else h39) else (if x ≤ 2567715052 then h64 else h2))) else (if x ≤ 2573642393 then (if x ≤ 2571844448 then (if x ≤ 2571142937 then h17 else h80) else (if x ≤ 2573044456 then h47 else h14)) else (if x ≤ 2580501729 then (if x ≤ 2574131300 then h3 else h68) else (if x ≤ 2581763740 then h47 else h38)))) else (if x ≤ 2596226220 then (if x ≤ 2585397069 then (if x ≤ 2585309685 then (if x ≤ 2585045892 then h17 else h14) else (if x ≤ 2585341541 then h17 else h38)) else (if x ≤ 2593306568 then (if x ≤ 2586567325 then h63 else h57) else (if x ≤ 2595378590 then h53 else h48))) else (if x ≤ 2599628082 then (if x ≤ 2598234617 then (if x ≤ 2596837205 then h99 else h63) else (if x ≤ 2599001593 then h57 else h41)) else (if x ≤ 2604605046 then (if x ≤ 2601409513 then h14 else h20) else (if x ≤ 2604712476 then h75 else h17)))))
def h8g5 (x : ℕ) : Hint := (if x ≤ 2629442824 then (if x ≤ 2618264439 then (if x ≤ 2611366554 then (if x ≤ 2607576706 then (if x ≤ 2606016844 then h44 else h79) else (if x ≤ 2610143489 then h14 else h14)) else (if x ≤ 2614414584 then (if x ≤ 2613071447 then h76 else h23) else (if x ≤ 2618130726 then h14 else h3))) else (if x ≤ 2625312500 then (if x ≤ 2622125307 then (if x ≤ 2619109631 then h2 else h17) else (if x ≤ 2624763487 then h38 else h51)) else (if x ≤ 2627357178 then (if x ≤ 2625618290 then h44 else h63) else (if x ≤ 2628174049 then h95 else h14)))) else (if x ≤ 2643212948 then (if x ≤ 2637092725 then (if x ≤ 2632107741 then (if x ≤ 2631055658 then h63 else h23) else (if x ≤ 2633640747 then h12 else h17)) else (if x ≤ 2642028214 then (if x ≤ 2638683148 then h45 else h68) else (if x ≤ 2642229157 then h12 else h91))) else (if x ≤ 2645789044 then (if x ≤ 2644670932 then (if x ≤ 2643962276 then h21 else h12) else (if x ≤ 2644829435 then h3 else h80)) else (if x ≤ 2650172069 then (if x ≤ 2647199441 then h45 else h12) else (if x ≤ 2653445810 then h4 else h60)))))
def h8g6 (x : ℕ) : Hint := (if x ≤ 2670661736 then (if x ≤ 2659514614 then (if x ≤ 2656007820 then (if x ≤ 2655708336 then (if x ≤ 2655232914 then h90 else h44) else (if x ≤ 2655798535 then h12 else h14)) else (if x ≤ 2657736804 then (if x ≤ 2657334263 then h39 else h65) else (if x ≤ 2658036262 then h2 else h89))) else (if x ≤ 2667575302 then (if x ≤ 2664193599 then (if x ≤ 2660461374 then h85 else h58) else (if x ≤ 2665393351 then h3 else h74)) else (if x ≤ 2669001555 then (if x ≤ 2668932752 then h63 else h57) else (if x ≤ 2669173981 then h14 else h63)))) else (if x ≤ 2678818765 then (if x ≤ 2673156509 then (if x ≤ 2671935408 then (if x ≤ 2671639759 then h68 else h65) else (if x ≤ 2672747254 then h18 else h25)) else (if x ≤ 2677549127 then (if x ≤ 2673572678 then h38 else h73) else (if x ≤ 2678575698 then h49 else h14))) else (if x ≤ 2684860340 then (if x ≤ 2684088085 then (if x ≤ 2679606590 then h78 else h45) else (if x ≤ 2684414546 then h17 else h63)) else (if x ≤ 2688296916 then (if x ≤ 2688281356 then h75 else h58) else (if x ≤ 2688622246 then h50 else h88)))))
def h8g7 (x : ℕ) : Hint := (if x ≤ 2713537107 then (if x ≤ 2701463122 then (if x ≤ 2697540789 then (if x ≤ 2692210165 then (if x ≤ 2691306343 then h68 else h20) else (if x ≤ 2696356004 then h87 else h3)) else (if x ≤ 2700530474 then (if x ≤ 2698124116 then h71 else Hint.direct) else (if x ≤ 2700544533 then h2 else h3))) else (if x ≤ 2706634824 then (if x ≤ 2702679015 then (if x ≤ 2701822596 then h39 else h78) else (if x ≤ 2705135097 then h17 else h78)) else (if x ≤ 2711705645 then (if x ≤ 2708719174 then h14 else h2) else (if x ≤ 2712508207 then h3 else h63)))) else (if x ≤ 2719386872 then (if x ≤ 2717813209 then (if x ≤ 2715188931 then (if x ≤ 2713979886 then h51 else h17) else (if x ≤ 2717235587 then h17 else h16)) else (if x ≤ 2718885282 then (if x ≤ 2718701608 then h90 else h17) else (if x ≤ 2719047315 then h12 else h39))) else (if x ≤ 2724116665 then (if x ≤ 2721644106 then (if x ≤ 2719948390 then h19 else h17) else (if x ≤ 2723686592 then h14 else h38)) else (if x ≤ 2729743131 then (if x ≤ 2729392877 then h71 else h81) else (if x ≤ 2730154330 then h71 else h20)))))
def h8g8 (x : ℕ) : Hint := (if x ≤ 2755112681 then (if x ≤ 2740301584 then (if x ≤ 2734008803 then (if x ≤ 2732168926 then (if x ≤ 2731264799 then h14 else h12) else (if x ≤ 2733451744 then h3 else h43)) else (if x ≤ 2736736147 then (if x ≤ 2736611524 then h63 else h14) else (if x ≤ 2739699690 then h38 else h2))) else (if x ≤ 2743147856 then (if x ≤ 2741519898 then (if x ≤ 2741428674 then h57 else h74) else (if x ≤ 2743118577 then h38 else h2)) else (if x ≤ 2750958765 then (if x ≤ 2743837481 then h41 else Hint.direct) else (if x ≤ 2752763361 then h39 else h63)))) else (if x ≤ 2770776828 then (if x ≤ 2758556292 then (if x ≤ 2755627278 then (if x ≤ 2755331629 then h57 else h57) else (if x ≤ 2756841665 then h17 else h2)) else (if x ≤ 2763729056 then (if x ≤ 2763696838 then h87 else h75) else (if x ≤ 2767122942 then h99 else h4))) else (if x ≤ 2772741113 then (if x ≤ 2772091671 then (if x ≤ 2771040269 then h17 else h27) else (if x ≤ 2772235443 then h94 else h97)) else (if x ≤ 2777686515 then (if x ≤ 2774998213 then h38 else h58) else (if x ≤ 2787121127 then h3 else h57)))))
def h8g9 (x : ℕ) : Hint := (if x ≤ 2807378462 then (if x ≤ 2798188440 then (if x ≤ 2792411044 then (if x ≤ 2790604413 then (if x ≤ 2790411204 then h68 else h3) else (if x ≤ 2791315026 then h17 else h38)) else (if x ≤ 2793275434 then (if x ≤ 2792434371 then h39 else h71) else (if x ≤ 2796290912 then h2 else h12))) else (if x ≤ 2805569812 then (if x ≤ 2802393478 then (if x ≤ 2798299512 then h14 else h81) else (if x ≤ 2805479149 then h68 else h44)) else (if x ≤ 2806113522 then (if x ≤ 2805691937 then h68 else h45) else (if x ≤ 2806210204 then h18 else h57)))) else (if x ≤ 2814956669 then (if x ≤ 2809823600 then (if x ≤ 2808237631 then (if x ≤ 2807824035 then h17 else h38) else (if x ≤ 2809597196 then h12 else h44)) else (if x ≤ 2814081386 then (if x ≤ 2813188604 then h2 else h44) else (if x ≤ 2814707730 then h63 else h39))) else (if x ≤ 2819242384 then (if x ≤ 2817782077 then (if x ≤ 2816918070 then h23 else h41) else (if x ≤ 2818563338 then h2 else h64)) else (if x ≤ 2820344508 then (if x ≤ 2819360514 then h4 else h90) else (if x ≤ 2820696448 then h47 else h47)))))
def h8g10 (x : ℕ) : Hint := (if x ≤ 2848554747 then (if x ≤ 2832340948 then (if x ≤ 2827343088 then (if x ≤ 2823015757 then (if x ≤ 2822791453 then h17 else h45) else (if x ≤ 2827149741 then h65 else h17)) else (if x ≤ 2829173577 then (if x ≤ 2828321999 then h38 else h2) else (if x ≤ 2829673129 then h63 else h77))) else (if x ≤ 2837984435 then (if x ≤ 2835408346 then (if x ≤ 2833926917 then h63 else h68) else (if x ≤ 2835841008 then h64 else h45)) else (if x ≤ 2842666655 then (if x ≤ 2840074673 then h63 else h5) else (if x ≤ 2842973540 then h73 else h4)))) else (if x ≤ 2875452811 then (if x ≤ 2866709506 then (if x ≤ 2861937637 then (if x ≤ 2858567093 then h57 else h53) else (if x ≤ 2864274426 then h49 else h17)) else (if x ≤ 2872133036 then (if x ≤ 2871706394 then h3 else h38) else (if x ≤ 2873980084 then h25 else h88))) else (if x ≤ 2881625686 then (if x ≤ 2878627179 then (if x ≤ 2876253274 then h87 else h72) else (if x ≤ 2880536574 then h18 else h3)) else (if x ≤ 2883541792 then (if x ≤ 2881991382 then h38 else h38) else (if x ≤ 2885474668 then h38 else Hint.direct)))))
def h8g11 (x : ℕ) : Hint := (if x ≤ 2900887659 then (if x ≤ 2892804071 then (if x ≤ 2887936391 then (if x ≤ 2887604733 then (if x ≤ 2887431659 then h68 else h79) else (if x ≤ 2887735063 then h17 else Hint.direct)) else (if x ≤ 2889171019 then (if x ≤ 2888157886 then h98 else h38) else (if x ≤ 2890234127 then h58 else h48))) else (if x ≤ 2895809711 then (if x ≤ 2894289104 then (if x ≤ 2894264467 then h14 else h50) else (if x ≤ 2894641044 then h38 else h57)) else (if x ≤ 2900356591 then (if x ≤ 2897654355 then h17 else h91) else (if x ≤ 2900440067 then h50 else h17)))) else (if x ≤ 2912116835 then (if x ≤ 2904584010 then (if x ≤ 2902758570 then (if x ≤ 2900980877 then h38 else h38) else (if x ≤ 2903107886 then h38 else h61)) else (if x ≤ 2905729003 then (if x ≤ 2905647118 then h61 else h57) else (if x ≤ 2909195686 then h64 else h61))) else (if x ≤ 2914491543 then (if x ≤ 2913433593 then (if x ≤ 2912159262 then h65 else h38) else (if x ≤ 2913936955 then h65 else h14)) else (if x ≤ 2916918136 then (if x ≤ 2915853058 then h63 else h44) else (if x ≤ 2918171244 then h53 else h63)))))
def h8g12 (x : ℕ) : Hint := (if x ≤ 2944255020 then (if x ≤ 2928846584 then (if x ≤ 2926254602 then (if x ≤ 2925084194 then (if x ≤ 2923378345 then h3 else h65) else (if x ≤ 2926034104 then h20 else h63)) else (if x ≤ 2927257169 then (if x ≤ 2926861887 then h63 else h18) else (if x ≤ 2928842029 then h51 else h5))) else (if x ≤ 2940615265 then (if x ≤ 2934556730 then (if x ≤ 2931622633 then h12 else h14) else (if x ≤ 2935786366 then h47 else h65)) else (if x ≤ 2942124988 then (if x ≤ 2941217449 then h64 else h3) else (if x ≤ 2942521180 then h98 else h71)))) else (if x ≤ 2953303373 then (if x ≤ 2948076785 then (if x ≤ 2945535550 then (if x ≤ 2945439111 then h88 else h80) else (if x ≤ 2947481662 then h63 else h49)) else (if x ≤ 2951612035 then (if x ≤ 2949697904 then h45 else h99) else (if x ≤ 2952884741 then h64 else h14))) else (if x ≤ 2963150545 then (if x ≤ 2956713935 then (if x ≤ 2953540197 then h65 else h65) else (if x ≤ 2959144681 then h71 else h22)) else (if x ≤ 2966228305 then (if x ≤ 2966062684 then h17 else h17) else (if x ≤ 2966576649 then h57 else h66)))))
def h8g13 (x : ℕ) : Hint := (if x ≤ 2987253862 then (if x ≤ 2976495941 then (if x ≤ 2972180102 then (if x ≤ 2969638867 then (if x ≤ 2968431380 then h57 else h65) else (if x ≤ 2971689150 then h2 else h45)) else (if x ≤ 2973498237 then (if x ≤ 2973069837 then h44 else h14) else (if x ≤ 2975954822 then h17 else h38))) else (if x ≤ 2982625027 then (if x ≤ 2981989640 then (if x ≤ 2980365033 then h12 else h23) else (if x ≤ 2982007302 then h64 else h22)) else (if x ≤ 2985064596 then (if x ≤ 2984248222 then h47 else h18) else (if x ≤ 2985705782 then h64 else h17)))) else (if x ≤ 2994640622 then (if x ≤ 2990979875 then (if x ≤ 2989533098 then (if x ≤ 2987532317 then h46 else h75) else (if x ≤ 2990934179 then h38 else h14)) else (if x ≤ 2991908932 then (if x ≤ 2991041688 then Hint.direct else h62) else (if x ≤ 2992115840 then h54 else h44))) else (if x ≤ 2997173154 then (if x ≤ 2995851132 then (if x ≤ 2994709380 then h18 else h38) else (if x ≤ 2997017880 then h3 else h63)) else (if x ≤ 2998710702 then (if x ≤ 2997628825 then h38 else h47) else (if x ≤ 3001449586 then h3 else h53)))))
def h8g14 (x : ℕ) : Hint := (if x ≤ 3033661591 then (if x ≤ 3017891975 then (if x ≤ 3009730962 then (if x ≤ 3005567229 then (if x ≤ 3004724455 then h15 else h39) else (if x ≤ 3008130239 then h44 else h44)) else (if x ≤ 3013041816 then (if x ≤ 3011635634 then h65 else h17) else (if x ≤ 3013851036 then h14 else Hint.direct))) else (if x ≤ 3024307135 then (if x ≤ 3021495680 then (if x ≤ 3019383707 then h88 else h14) else (if x ≤ 3023582876 then h64 else h57)) else (if x ≤ 3025552903 then (if x ≤ 3025311860 then h64 else h65) else (if x ≤ 3025556631 then h99 else h63)))) else (if x ≤ 3043407380 then (if x ≤ 3039214815 then (if x ≤ 3034380390 then (if x ≤ 3033854581 then h41 else h39) else (if x ≤ 3036995243 then h38 else h64)) else (if x ≤ 3041478166 then (if x ≤ 3040405805 then h57 else h2) else (if x ≤ 3043056186 then h90 else h38))) else (if x ≤ 3048059541 then (if x ≤ 3046573390 then (if x ≤ 3046539011 then h87 else h57) else (if x ≤ 3047915769 then h83 else h12)) else (if x ≤ 3050822311 then (if x ≤ 3048440803 then h38 else h58) else (if x ≤ 3051370304 then h2 else h17)))))
def h8g15 (x : ℕ) : Hint := (if x ≤ 3071658463 then (if x ≤ 3059785221 then (if x ≤ 3057717396 then (if x ≤ 3053109173 then (if x ≤ 3052656551 then h65 else h14) else (if x ≤ 3057329139 then h74 else h68)) else (if x ≤ 3058020800 then (if x ≤ 3057890470 then h83 else h57) else (if x ≤ 3058881399 then h74 else h21))) else (if x ≤ 3066235302 then (if x ≤ 3064924471 then (if x ≤ 3060480078 then h3 else h38) else (if x ≤ 3065581483 then h65 else h18)) else (if x ≤ 3070642328 then (if x ≤ 3067940092 then h57 else h91) else (if x ≤ 3070853159 then h14 else h14)))) else (if x ≤ 3083156048 then (if x ≤ 3077221617 then (if x ≤ 3075473621 then (if x ≤ 3073433791 then h17 else h65) else (if x ≤ 3076294230 then h3 else Hint.direct)) else (if x ≤ 3078669051 then (if x ≤ 3078271788 then h12 else h40) else (if x ≤ 3081303247 then h14 else h68))) else (if x ≤ 3085804434 then (if x ≤ 3084593924 then (if x ≤ 3083353083 then h17 else h63) else (if x ≤ 3085388265 then h25 else h38)) else (if x ≤ 3091261648 then (if x ≤ 3086276664 then h86 else h64) else (if x ≤ 3094980961 then h58 else h38)))))
def h8g16 (x : ℕ) : Hint := (if x ≤ 3117189873 then (if x ≤ 3107799177 then (if x ≤ 3098839855 then (if x ≤ 3096319841 then (if x ≤ 3096168606 then h47 else h49) else (if x ≤ 3097815563 then h60 else h14)) else (if x ≤ 3104311203 then (if x ≤ 3100854002 then h83 else h64) else (if x ≤ 3106334875 then h55 else h38))) else (if x ≤ 3114079055 then (if x ≤ 3112205185 then (if x ≤ 3111732832 then h68 else h3) else (if x ≤ 3112955897 then h18 else h2)) else (if x ≤ 3116615687 then (if x ≤ 3116425311 then h14 else h3) else (if x ≤ 3117000782 then h50 else h71)))) else (if x ≤ 3136348421 then (if x ≤ 3128282979 then (if x ≤ 3125487811 then (if x ≤ 3123162340 then h12 else h17) else (if x ≤ 3127053769 then h38 else h3)) else (if x ≤ 3131869856 then (if x ≤ 3128625845 then h74 else h46) else (if x ≤ 3136235123 then h75 else h38))) else (if x ≤ 3141974887 then (if x ≤ 3138962999 then (if x ≤ 3136587063 then h17 else h57) else (if x ≤ 3140089109 then h58 else h57)) else (if x ≤ 3146240559 then (if x ≤ 3144797755 then h44 else h41) else (if x ≤ 3146321963 then h66 else h17)))))
def h8g17 (x : ℕ) : Hint := (if x ≤ 3169357854 then (if x ≤ 3161104020 then (if x ≤ 3156822257 then (if x ≤ 3152216384 then (if x ≤ 3151898410 then h14 else h45) else (if x ≤ 3155350333 then h38 else h60)) else (if x ≤ 3157405540 then (if x ≤ 3157387878 then h23 else h63) else (if x ≤ 3160866354 then h45 else h63))) else (if x ≤ 3164047210 then (if x ≤ 3161770242 then (if x ≤ 3161653550 then h60 else h2) else (if x ≤ 3163981984 then h72 else Hint.direct)) else (if x ≤ 3165453555 then (if x ≤ 3164995117 then h39 else h84) else (if x ≤ 3165874568 then h3 else h64)))) else (if x ≤ 3175225595 then (if x ≤ 3170763324 then (if x ≤ 3170113202 then (if x ≤ 3169715939 then h47 else h47) else (if x ≤ 3170116768 then h58 else h18)) else (if x ≤ 3173054205 then (if x ≤ 3172416118 then h3 else h45) else (if x ≤ 3174117313 then h45 else h90))) else (if x ≤ 3189494537 then (if x ≤ 3186991072 then (if x ≤ 3180408108 then h18 else h49) else (if x ≤ 3188150527 then Hint.direct else h2)) else (if x ≤ 3194724797 then (if x ≤ 3190369907 then h38 else h64) else (if x ≤ 3198981114 then h3 else h63)))))
def h8g18 (x : ℕ) : Hint := (if x ≤ 3225843006 then (if x ≤ 3218345278 then (if x ≤ 3212002545 then (if x ≤ 3204666127 then (if x ≤ 3200903293 then h2 else h39) else (if x ≤ 3210155082 then h2 else h44)) else (if x ≤ 3214613053 then (if x ≤ 3212725215 then h45 else h63) else (if x ≤ 3214908702 then h63 else h58))) else (if x ≤ 3223180930 then (if x ≤ 3221727931 then (if x ≤ 3220079118 then h64 else h2) else (if x ≤ 3222828990 then h68 else h47)) else (if x ≤ 3224543225 then (if x ≤ 3223314007 then h83 else h66) else (if x ≤ 3225006610 then h17 else h38)))) else (if x ≤ 3243027867 then (if x ≤ 3233758269 then (if x ≤ 3230382158 then (if x ≤ 3230013833 then h41 else h17) else (if x ≤ 3232727377 then h73 else h68)) else (if x ≤ 3236105862 then (if x ≤ 3235183459 then h20 else h63) else (if x ≤ 3240856081 then h26 else h74))) else (if x ≤ 3249095677 then (if x ≤ 3244088187 then (if x ≤ 3243660535 then h44 else h84) else (if x ≤ 3247513248 then h18 else h12)) else (if x ≤ 3251692468 then (if x ≤ 3251676981 then h17 else h3) else (if x ≤ 3255006715 then h45 else h4)))))
def h8g19 (x : ℕ) : Hint := (if x ≤ 3290386822 then (if x ≤ 3279734318 then (if x ≤ 3265101594 then (if x ≤ 3261931044 then (if x ≤ 3261674902 then Hint.direct else h96) else (if x ≤ 3264422119 then h88 else h55)) else (if x ≤ 3266659886 then (if x ≤ 3266044035 then h86 else h3) else (if x ≤ 3276330275 then h57 else h66))) else (if x ≤ 3284364792 then (if x ≤ 3281512011 then (if x ≤ 3281027761 then h65 else h64) else (if x ≤ 3281626021 then h68 else h38)) else (if x ≤ 3285570564 then (if x ≤ 3285353399 then h17 else h3) else (if x ≤ 3287603423 then h3 else h2)))) else (if x ≤ 3306520860 then (if x ≤ 3297143413 then (if x ≤ 3296255648 then (if x ≤ 3295773548 then h38 else h17) else (if x ≤ 3296748949 then h14 else h3)) else (if x ≤ 3302131786 then (if x ≤ 3298515642 then h17 else h64) else (if x ≤ 3305797640 then h3 else h57))) else (if x ≤ 3311186539 then (if x ≤ 3308190321 then (if x ≤ 3306872800 then h38 else h66) else (if x ≤ 3309348593 then h25 else h17)) else (if x ≤ 3313023634 then (if x ≤ 3311586977 then h12 else h58) else (if x ≤ 3314627721 then h58 else h14)))))
def h8g20 (x : ℕ) : Hint := (if x ≤ 3338270848 then (if x ≤ 3326105931 then (if x ≤ 3321246730 then (if x ≤ 3320615070 then (if x ≤ 3320233923 then h4 else h12) else (if x ≤ 3320878429 then h3 else h5)) else (if x ≤ 3322285791 then (if x ≤ 3321933851 then h68 else h17) else (if x ≤ 3325491740 then h3 else Hint.direct))) else (if x ≤ 3336058796 then (if x ≤ 3329900957 then (if x ≤ 3327092463 then h44 else h17) else (if x ≤ 3334705497 then h64 else h59)) else (if x ≤ 3337386295 then (if x ≤ 3336745208 then h89 else h17) else (if x ≤ 3338240747 then h58 else h47)))) else (if x ≤ 3351195780 then (if x ≤ 3347923593 then (if x ≤ 3343821954 then (if x ≤ 3341272806 then h3 else h21) else (if x ≤ 3344756092 then h3 else h65)) else (if x ≤ 3349712511 then (if x ≤ 3349595057 then h63 else Hint.direct) else (if x ≤ 3350209248 then Hint.direct else h63))) else (if x ≤ 3360848525 then (if x ≤ 3359721491 then (if x ≤ 3358946801 then h75 else h44) else (if x ≤ 3360768881 then h3 else h65)) else (if x ≤ 3363167340 then (if x ≤ 3362389310 then h49 else Hint.direct) else (if x ≤ 3363975279 then h44 else h3)))))
def h8g21 (x : ℕ) : Hint := (if x ≤ 3388907651 then (if x ≤ 3373931124 then (if x ≤ 3369687620 then (if x ≤ 3366285758 then (if x ≤ 3365802304 then h3 else h64) else (if x ≤ 3368999788 then h2 else h49)) else (if x ≤ 3371671130 then (if x ≤ 3370123035 then h63 else h2) else (if x ≤ 3371947266 then h65 else h22))) else (if x ≤ 3384872198 then (if x ≤ 3381426092 then (if x ≤ 3375982719 then h14 else h14) else (if x ≤ 3382285972 then h3 else h63)) else (if x ≤ 3386112803 then (if x ≤ 3385109509 then h20 else h12) else (if x ≤ 3386743774 then h17 else h26)))) else (if x ≤ 3406389289 then (if x ≤ 3394162403 then (if x ≤ 3391721761 then (if x ≤ 3389905621 then h63 else h45) else (if x ≤ 3393464357 then h14 else h18)) else (if x ≤ 3398034441 then (if x ≤ 3395774447 then h17 else h17) else (if x ≤ 3399457814 then h2 else h63))) else (if x ≤ 3412185343 then (if x ≤ 3407426659 then (if x ≤ 3407208937 then h68 else h6) else (if x ≤ 3412059221 then h60 else h58)) else (if x ≤ 3416080886 then (if x ≤ 3412801777 then h2 else h17) else (if x ≤ 3417798985 then h39 else h73)))))
def h8g22 (x : ℕ) : Hint := (if x ≤ 3438679958 then (if x ≤ 3432315926 then (if x ≤ 3425160678 then (if x ≤ 3421962718 then (if x ≤ 3420231607 then h66 else h57) else (if x ≤ 3423980162 then h14 else h38)) else (if x ≤ 3430123745 then (if x ≤ 3425292452 then h45 else h70) else (if x ≤ 3430404953 then h87 else h17))) else (if x ≤ 3435777365 then (if x ≤ 3434362283 then (if x ≤ 3433211976 then h18 else h87) else (if x ≤ 3435774986 then h63 else h46)) else (if x ≤ 3437375709 then (if x ≤ 3436905094 then h17 else h17) else (if x ≤ 3437788387 then h99 else h12)))) else (if x ≤ 3455593655 then (if x ≤ 3445540668 then (if x ≤ 3439233519 then (if x ≤ 3438720405 then h88 else h64) else (if x ≤ 3444415270 then h3 else h21)) else (if x ≤ 3449263995 then (if x ≤ 3448878303 then h64 else h57) else (if x ≤ 3455132556 then h65 else h14))) else (if x ≤ 3462159256 then (if x ≤ 3456910249 then (if x ≤ 3455639136 then h38 else h63) else (if x ≤ 3460672559 then h38 else h3)) else (if x ≤ 3467789025 then (if x ≤ 3463981679 then h45 else h2) else (if x ≤ 3468518587 then h63 else h77)))))
def h8g23 (x : ℕ) : Hint := (if x ≤ 3490900807 then (if x ≤ 3481954376 then (if x ≤ 3476085550 then (if x ≤ 3473337641 then (if x ≤ 3471052127 then h17 else h14) else (if x ≤ 3475087580 then h25 else h63)) else (if x ≤ 3477530024 then (if x ≤ 3477156227 then h38 else h3) else (if x ≤ 3480756270 then h16 else h17))) else (if x ≤ 3485660227 then (if x ≤ 3484214370 then (if x ≤ 3483588559 then h65 else h17) else (if x ≤ 3485606554 then h50 else h17)) else (if x ≤ 3488549313 then (if x ≤ 3486262573 then h63 else h64) else (if x ≤ 3489907829 then h70 else h42)))) else (if x ≤ 3507731408 then (if x ≤ 3499687229 then (if x ≤ 3496276667 then (if x ≤ 3492569218 then h63 else h3) else (if x ≤ 3498653088 then h47 else h65)) else (if x ≤ 3506313798 then (if x ≤ 3500450236 then h94 else h68) else (if x ≤ 3507672032 then h38 else h3))) else (if x ≤ 3519377943 then (if x ≤ 3513897019 then (if x ≤ 3510548073 then h51 else h66) else (if x ≤ 3518909793 then h14 else h68)) else (if x ≤ 3523030758 then (if x ≤ 3520030933 then h38 else h58) else (if x ≤ 3523085023 then h17 else h44)))))
def h8g24 (x : ℕ) : Hint := (if x ≤ 3572200421 then (if x ≤ 3545085858 then (if x ≤ 3539285525 then (if x ≤ 3531834725 then (if x ≤ 3529232538 then h57 else h63) else (if x ≤ 3537755142 then h79 else h38)) else (if x ≤ 3542800651 then (if x ≤ 3541683996 then h44 else h86) else (if x ≤ 3543204507 then h3 else h49))) else (if x ≤ 3555288081 then (if x ≤ 3554382892 then (if x ≤ 3553550224 then h66 else h14) else (if x ≤ 3554698516 then h63 else Hint.direct)) else (if x ≤ 3564448140 then (if x ≤ 3561022036 then h44 else h51) else (if x ≤ 3567307824 then h65 else h47)))) else (if x ≤ 3602601663 then (if x ≤ 3585179026 then (if x ≤ 3572721850 then (if x ≤ 3572442502 then h17 else h16) else (if x ≤ 3582344958 then h60 else h17)) else (if x ≤ 3597757949 then (if x ≤ 3595629845 then h65 else h60) else (if x ≤ 3600690690 then h87 else h38))) else (if x ≤ 3618014654 then (if x ≤ 3611882894 then (if x ≤ 3605521983 then h69 else h64) else (if x ≤ 3614631757 then h3 else h17)) else (if x ≤ 3623550186 then (if x ≤ 3618742230 then h77 else h64) else (if x ≤ 3638074762 then h38 else h64)))))
def h8g25 (x : ℕ) : Hint := (if x ≤ 3705845904 then (if x ≤ 3671358955 then (if x ≤ 3657435205 then (if x ≤ 3655945964 then (if x ≤ 3655892291 then h50 else h57) else (if x ≤ 3656371227 then h64 else h4)) else (if x ≤ 3668329543 then (if x ≤ 3664324005 then h3 else h86) else (if x ≤ 3668528517 then h86 else h17))) else (if x ≤ 3694248321 then (if x ≤ 3684551081 then (if x ≤ 3675896854 then h3 else h3) else (if x ≤ 3694240788 then h58 else h64)) else (if x ≤ 3702864696 then (if x ≤ 3695977305 then h64 else h74) else (if x ≤ 3704245181 then h64 else h64)))) else (if x ≤ 3743557775 then (if x ≤ 3729546844 then (if x ≤ 3718198889 then (if x ≤ 3715498649 then h66 else Hint.direct) else (if x ≤ 3727994584 then h79 else h58)) else (if x ≤ 3739522322 then (if x ≤ 3730450666 then h18 else h64) else (if x ≤ 3741081156 then h25 else h3))) else (if x ≤ 3761039413 then (if x ≤ 3746959675 then (if x ≤ 3744555745 then h64 else h18) else (if x ≤ 3756053710 then h21 else h64)) else (if x ≤ 3766154224 then (if x ≤ 3761927093 then h64 else h44) else (if x ≤ 3766296436 then h69 else h64)))))
def h8g26 (x : ℕ) : Hint := (if x ≤ 3879643419 then (if x ≤ 3840912697 then (if x ≤ 3817762819 then (if x ≤ 3791555218 then (if x ≤ 3776274334 then h54 else h64) else (if x ≤ 3806295461 then h25 else h21)) else (if x ≤ 3839722243 then (if x ≤ 3823168711 then h64 else h3) else (if x ≤ 3840023299 then h64 else h64))) else (if x ≤ 3857656517 then (if x ≤ 3844782758 then (if x ≤ 3843719650 then h58 else h67) else (if x ≤ 3851295092 then h3 else h77)) else (if x ≤ 3865390242 then (if x ≤ 3859949319 then h3 else h64) else (if x ≤ 3867982224 then h5 else h3)))) else (if x ≤ 3919953983 then (if x ≤ 3890896887 then (if x ≤ 3883390660 then (if x ≤ 3881244142 then h44 else h86) else (if x ≤ 3886484849 then h3 else h65)) else (if x ≤ 3914920560 then (if x ≤ 3897069811 then h94 else h3) else (if x ≤ 3918956013 then h3 else h3))) else (if x ≤ 3936437651 then (if x ≤ 3925672160 then (if x ≤ 3921957948 then h66 else h86) else (if x ≤ 3928082803 then h20 else h3)) else (if x ≤ 3950399763 then (if x ≤ 3937858302 then h57 else h66) else (if x ≤ 3952177456 then h64 else h58)))))
def h8g27 (x : ℕ) : Hint := (if x ≤ 4095957897 then (if x ≤ 4023729564 then (if x ≤ 3991543874 then (if x ≤ 3978855766 then (if x ≤ 3972797231 then h64 else h66) else (if x ≤ 3988513962 then h73 else h18)) else (if x ≤ 4005370942 then (if x ≤ 3998566949 then h3 else h64) else (if x ≤ 4016310935 then h3 else h4))) else (if x ≤ 4061883087 then (if x ≤ 4050868472 then (if x ≤ 4036951203 then h66 else h66) else (if x ≤ 4052091537 then h18 else h3)) else (if x ≤ 4089947303 then (if x ≤ 4080728436 then h79 else h12) else (if x ≤ 4090897052 then h66 else h86)))) else (if x ≤ 4172893909 then (if x ≤ 4109898964 then (if x ≤ 4097356186 then (if x ≤ 4096523518 then h58 else h3) else (if x ≤ 4100789190 then h66 else h64)) else (if x ≤ 4119543748 then (if x ≤ 4115173715 then h44 else h64) else (if x ≤ 4159214758 then h64 else h58))) else (if x ≤ 4250322179 then (if x ≤ 4213466096 then (if x ≤ 4184562464 then h66 else h93) else (if x ≤ 4223131044 then h58 else h18)) else (if x ≤ 4346562299 then (if x ≤ 4261421431 then h18 else h5) else (if x ≤ 4355216526 then h18 else h50)))))
def h8g28 (x : ℕ) : Hint := (if x ≤ 4414223220 then (if x ≤ 4376511349 then (if x ≤ 4374910626 then (if x ≤ 4372347616 then h18 else h64) else (if x ≤ 4375908460 then h76 else h64)) else (if x ≤ 4410187767 then (if x ≤ 4386164094 then h66 else h64) else (if x ≤ 4411746601 then h21 else h25))) else (if x ≤ 4462220663 then (if x ≤ 4421090016 then (if x ≤ 4415221190 then h64 else h18) else (if x ≤ 4431704858 then h64 else h64)) else (if x ≤ 4493834156 then (if x ≤ 4474579564 then h58 else h64) else (if x ≤ 4511578142 then h64 else (if x ≤ 4592623393 then h66 else h18)))))
def hints8 (x : ℕ) : Hint := (if x ≤ 3002112564 then (if x ≤ 2689754083 then (if x ≤ 2469759626 then (if x ≤ 2256769799 then h8g0 x else (if x ≤ 2368846834 then h8g1 x else h8g2 x)) else (if x ≤ 2605616298 then (if x ≤ 2546912925 then h8g3 x else h8g4 x) else (if x ≤ 2654656086 then h8g5 x else h8g6 x))) else (if x ≤ 2821001985 then (if x ≤ 2730738141 then h8g7 x else (if x ≤ 2787800155 then h8g8 x else h8g9 x)) else (if x ≤ 2920106846 then (if x ≤ 2887388828 then h8g10 x else h8g11 x) else (if x ≤ 2967130441 then h8g12 x else h8g13 x)))) else (if x ≤ 3364804334 then (if x ≤ 3151761412 then (if x ≤ 3052408234 then h8g14 x else (if x ≤ 3095440276 then h8g15 x else h8g16 x)) else (if x ≤ 3260786503 then (if x ≤ 3200710098 then h8g17 x else h8g18 x) else (if x ≤ 3316976025 then h8g19 x else h8g20 x))) else (if x ≤ 3652672747 then (if x ≤ 3469577885 then (if x ≤ 3418426105 then h8g21 x else h8g22 x) else (if x ≤ 3527221516 then h8g23 x else h8g24 x)) else (if x ≤ 3962080217 then (if x ≤ 3774976648 then h8g25 x else h8g26 x) else (if x ≤ 4356267184 then h8g27 x else h8g28 x)))))
def hint : ℕ → ℕ → Hint
  | 10, x => hints10 x
  | 9, x => hints9 x
  | 8, x => hints8 x
  | _, _ => .direct

def verify : ℕ → List ℕ → Bool
  | 0, l => !nopt 0 l
  | 1, l => !nopt 1 l
  | k + 2, l =>
    match hint (k + 2) (key l) with
    | .direct => !nopt (k + 2) l
    | .cut keep p q => checkPlan (k + 2) l keep p q
    | .branch => !(l == [M60]) &&
        (kidsL (k + 1) l).all (fun c => !viable (k + 1) c || verify (k + 1) c)

theorem verify_sound : ∀ k (l : List ℕ), l.Nodup → verify k l = true →
    ¬ live bopP uopP M60 k l.toFinset
  | 0, l, hn, hc, hl => by simpa [verify, nopt_complete 0 l hn hl] using hc
  | 1, l, hn, hc, hl => by simpa [verify, nopt_complete 1 l hn hl] using hc
  | k + 2, l, hn, hc, hl => by
    rw [verify] at hc
    split at hc
    · simpa [nopt_complete _ l hn hl] using hc
    · exact checkPlan_sound hc hl
    · obtain ⟨hng, hcs⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨c, hm, hnd, hcl⟩ := step_kidsL hn hl (by simpa using hng)
      have h := List.all_eq_true.mp hcs c hm
      have hv := live_viable hnd hcl
      exact verify_sound (k+1) c hnd (by simpa [hv] using h) hcl

def checkRoot := verify 10
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem group0 : ((ROOTS.drop 0).take 6).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem group1 : ((ROOTS.drop 6).take 6).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem group2 : ((ROOTS.drop 12).take 6).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem group3 : ((ROOTS.drop 18).take 6).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem group4 : ((ROOTS.drop 24).take 6).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem group5 : ((ROOTS.drop 30).take 5).all checkRoot = true := by decide +kernel

set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
theorem group6 : (ROOTS.drop 35).all checkRoot = true := by decide +kernel

theorem roots_checked : ROOTS.all checkRoot = true := by
  apply all_first ROOTS checkRoot 6 (by simpa using group0)
  apply all_next ROOTS checkRoot 6 6 group1
  apply all_next ROOTS checkRoot 12 6 group2
  apply all_next ROOTS checkRoot 18 6 group3
  apply all_next ROOTS checkRoot 24 6 group4
  apply all_next ROOTS checkRoot 30 5 group5
  exact group6

theorem roots_no_live (l : List ℕ) (hl : l ∈ ROOTS) (hn : l.Nodup) :
    ¬ live bopP uopP M60 10 l.toFinset :=
  verify_sound 10 l hn (List.all_eq_true.mp roots_checked l hl)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents (fun u v : Fin 5 => (10786977 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF 10 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hlive⟩ := compress hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hlive' : live bopP uopP M60 10 l.toFinset := hl_fs ▸ hlive
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨hcard, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (10 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hlive'

end CircP
def wit : Circuit :=
  ⟨[⟨.or, [2, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [4, 3]⟩,
    ⟨.and, [10, 7]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 8]⟩,
    ⟨.or, [15, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [17, 6]⟩,
    ⟨.and, [18, 14]⟩, ⟨.or, [19, 16]⟩], 20⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem wit_size : wit.size ≤ 11 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) wit := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

theorem no_smaller : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hC, _, hs, hrep⟩
  exact PEqualNP.Outside.V_meta_123671__k11.refute_core C (fun g hg => ⟨(hC g hg).1, (hC g hg).2, by simp [PEqualNP.Outside.V_meta_123671__k11.NT]⟩) hs hrep

end PEqualNP.Outside.V_meta_123671__k11

theorem PEqualNP.Outside.V_meta_123671__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786977 (5 * i.val + j.val)) C →
  11 ≤ C.size)) :=
  ⟨⟨PEqualNP.Outside.V_meta_123671__k11.wit, PEqualNP.Outside.V_meta_123671__k11.wit_basis, PEqualNP.Outside.V_meta_123671__k11.wit_back, PEqualNP.Outside.V_meta_123671__k11.wit_size, PEqualNP.Outside.V_meta_123671__k11.wit_rep⟩,
    fun C h1 h2 h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => PEqualNP.Outside.V_meta_123671__k11.no_smaller ⟨C, h1, h2, h, h3⟩)⟩
