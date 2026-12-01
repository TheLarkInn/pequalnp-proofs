import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

theorem PEqualNP.Outside.L_lib_3566 : (¬ (
  let rel : Finset (Fin 4 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 6, 9, 13, 14, 15} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 4 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
    @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 2 rel = rel)) := by
  intro h
  let x : Fin 4 → Bool := fun i => decide (i.val < 2)
  have e := Finset.ext_iff.mp h x
  apply absurd (e.mp ?_) ?_
  · apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if (∑ i : Fin 4, if p i then 2 ^ i.val else 0 : Nat) < 3 then 1 else 0, ?_⟩
    decide +kernel
  · decide +kernel
