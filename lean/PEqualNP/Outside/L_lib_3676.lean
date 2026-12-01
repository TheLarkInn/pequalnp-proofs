import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

open scoped BigOperators

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_3676 : (¬ (
    let rel : Finset (Fin 5 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 6, 10, 14, 17, 21, 25, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 5 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
      @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 3 rel = rel)) := by
  intro h
  let x : Fin 5 → Bool := fun i => decide (i.val < 2)
  have hx := Finset.ext_iff.mp h x
  apply absurd (hx.mp ?_) (by decide +kernel)
  apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  let mask := fun p : Fin 5 → Bool =>
    ∑ i : Fin 5, if p i then 2 ^ i.val else (0 : Nat)
  refine ⟨fun p => if mask p = 0 then 2 else if mask p ≤ 2 then 1 else 0, ?_⟩
  decide +kernel
