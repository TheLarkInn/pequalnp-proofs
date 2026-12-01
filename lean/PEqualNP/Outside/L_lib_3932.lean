import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_3932

private theorem memHull (P : (Fin 6 → Bool) → Prop) (x : Fin 6 → Bool) (hx : P x) :
    x ∈ @Finset.filter _ P (fun y => Classical.propDecidable (P y)) Finset.univ := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩

end PEqualNP.Outside.L_lib_3932

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_3932 : (¬ (
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6, 9, 14, 49, 54, 57, 62} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 6 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
    @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 2 rel = rel)) := by
  dsimp only
  intro heq
  let x : Fin 6 → Bool := fun i => decide (i = 0)
  let c : (Fin 6 → Bool) → ZMod 2 := fun p =>
    if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈
        ({0, 2, 3} : Finset Nat) then 1 else 0
  have hx := Finset.ext_iff.mp heq x
  apply (show x ∉ _ from ?_) (hx.mp ?_)
  · dsimp only [x]
    decide +kernel
  · apply PEqualNP.Outside.L_lib_3932.memHull
    refine ⟨c, ?_, ?_⟩ <;> dsimp only [c, x] <;> decide +kernel
