import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_4606

def point (n : Nat) (i : Fin 5) : Bool := n.testBit i

def coeff (p : Fin 5 → Bool) : ZMod 4 :=
  if p = point 0 ∨ p = point 13 then 1 else if p = point 12 then 3 else 0

end PEqualNP.Outside.L_lib_4606

open PEqualNP.Outside.L_lib_4606

theorem PEqualNP.Outside.L_lib_4606 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 20, 22, 24, 26, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  extract_lets bit InHull hull rel at h
  have outside : point 1 ∉ rel := by decide +kernel
  apply outside
  rw [h]
  unfold hull
  apply (@Finset.mem_filter _ (InHull 4 rel) (fun x => Classical.propDecidable (InHull 4 rel x)) Finset.univ (point 1)).mpr
  refine ⟨Finset.mem_univ _, coeff, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
