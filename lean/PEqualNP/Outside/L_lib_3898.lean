import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.ZMod.Basic

theorem PEqualNP.Outside.L_lib_3898 : (¬ (
  let rel : Finset (Fin 6 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 12, 13, 14, 15, 17, 19, 28, 30, 33, 35, 44, 46, 48, 49, 50, 51, 60, 62} : Finset Nat) ↔ (0 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 6 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
    @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 3 rel = rel)) := by
  intro heq
  extract_lets rel bit InHull hull at heq
  let a : Fin 6 → Bool := fun _ => false
  let b : Fin 6 → Bool := fun i => decide (i = 0 ∨ i = 2)
  let c : Fin 6 → Bool := fun i => decide (i = 2)
  let x : Fin 6 → Bool := fun i => decide (i = 0)
  have ha : a ∈ rel := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have hb : b ∈ rel := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have hc : c ∈ rel := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have hx : x ∉ rel := by
    intro h
    exact (Finset.mem_filter.mp h).2.mp (by decide +kernel) |> Nat.noConfusion
  apply hx
  rw [← heq]
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
  let d := fun (q p : Fin 6 → Bool) => if p = q then (1 : ZMod 3) else 0
  refine ⟨fun p => d a p + d b p - d c p, ?_, ?_⟩
  · simp [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, ha, hb, hc]
  · intro i
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      d, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', ite_eq_left ha, ite_eq_left hb, ite_eq_left hc]
    revert i
    decide +kernel
