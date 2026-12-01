import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

theorem PEqualNP.Outside.L_lib_3657 : (
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel) := by
  intro rel bit InHull hull
  have hr : rel = Finset.univ := by simp [rel]
  rw [hr]
  apply Finset.eq_univ_of_forall
  intro x
  apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable (InHull 3 Finset.univ y)) _ _).mpr
  refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp
  · intro i
    simp [ite_mul]
