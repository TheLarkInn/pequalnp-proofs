import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_4861

private def point (n : Nat) (i : Fin 7) := n.testBit i.val

private def coeff (p : Fin 7 → Bool) : ZMod 3 :=
  if p = point 1 then 1 else if p = point 2 then 1 else if p = point 3 then 2 else 0

set_option maxRecDepth 8192 in
private theorem outside (R : Finset (Fin 7 → Bool)) (x : Fin 7 → Bool)
    (hx : x ∉ R) (c : (Fin 7 → Bool) → ZMod 3) (hs : ∑ p ∈ R, c p = 1)
    (hv : ∀ i, ∑ p ∈ R, c p * (if p i then 1 else 0) = (if x i then 1 else 0)) :
    R ≠ @Finset.filter _ (fun y => ∃ a : (Fin 7 → Bool) → ZMod 3,
      (∑ p ∈ R, a p) = 1 ∧ ∀ i, (∑ p ∈ R, a p * (if p i then 1 else 0)) =
        (if y i then 1 else 0)) (fun _ => Classical.propDecidable _) Finset.univ := by
  classical
  intro h
  apply hx
  rw [h]
  apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
  exact ⟨Finset.mem_univ _, c, hs, hv⟩

end PEqualNP.Outside.L_lib_4861

open PEqualNP.Outside.L_lib_4861

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_4861 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 5, 6, 9, 10, 13, 14, 17, 18, 19, 33, 34, 35, 49, 50, 77, 78, 92, 93, 94, 108, 109, 110, 113, 114, 117, 118, 121, 122, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel) := by
  apply outside _ (point 0) _ coeff
  all_goals decide +kernel
