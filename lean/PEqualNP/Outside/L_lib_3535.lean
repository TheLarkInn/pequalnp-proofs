import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3535 : (
let rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
  @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 2 rel = rel) := by
  classical
  intro rel bit InHull hull
  have mem_rel (x : Fin 3 → Bool) : x ∈ rel := by simp [rel]
  ext x
  constructor
  · intro _
    exact mem_rel x
  · intro hx
    apply (@Finset.mem_filter _ (InHull 2 rel)
      (fun y => Classical.propDecidable (InHull 2 rel y)) Finset.univ x).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
    · simp [hx]
    · intro i
      simp [ite_mul, hx]
