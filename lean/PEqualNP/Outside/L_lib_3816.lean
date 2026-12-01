import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

namespace PEqualNP.Outside.L_lib_3816

def point (n : Nat) (i : Fin 6) : Bool := n.testBit i.val

def coeff (p : Fin 6 → Bool) : ZMod 4 :=
  if p = point 1 then 1 else if p = point 18 then 1 else if p = point 2 then 3 else 0

end PEqualNP.Outside.L_lib_3816

open PEqualNP.Outside.L_lib_3816
open scoped BigOperators

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_3816 : (¬ (
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 7, 11, 18, 24, 27, 30, 33, 36, 39, 45, 52, 56, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 6 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
    @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 4 rel = rel)) := by
  intro heq
  have h := Finset.ext_iff.mp heq (point 17)
  refine (show ¬ _ from ?_) (h.mp ?_)
  · rw [Finset.mem_filter]
    decide +kernel
  · exact (@Finset.mem_filter _ _ (fun x => Classical.propDecidable _) _ _).mpr
      ⟨Finset.mem_univ _, coeff, by decide +kernel, by decide +kernel⟩
