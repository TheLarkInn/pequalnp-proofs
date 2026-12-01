import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_3918

private def point (n : Nat) (i : Fin 6) : Bool := n.testBit i

private def coeff (p : Fin 6 → Bool) : ZMod 4 :=
  if p = point 0 then 3 else if p = point 1 ∨ p = point 2 then 1 else 0

end PEqualNP.Outside.L_lib_3918

open PEqualNP.Outside.L_lib_3918

theorem PEqualNP.Outside.L_lib_3918 : (¬ (
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 6 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
    @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 4 rel = rel)) := by
  intro heq
  extract_lets rel bit InHull hull at heq
  have hout : point 3 ∉ rel := by
    change ¬ _ ∈ Finset.filter _ _
    rw [Finset.mem_filter]
    decide +kernel
  apply hout
  rw [← heq]
  simp only [hull, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, coeff, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
