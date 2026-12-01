import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

namespace PEqualNP.Outside.L_lib_3998

private def point (n : Nat) (i : Fin 7) : Bool := n.testBit i

private lemma missing (R : Finset (Fin 7 → Bool))
    (h0 : point 0 ∈ R) (h1 : point 1 ∈ R) (h2 : point 2 ∈ R)
    (h3 : point 3 ∉ R) :
    ¬ (@Finset.filter _ (fun x => ∃ c : (Fin 7 → Bool) → ZMod 2,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * (if p i then 1 else 0)) =
        (if x i then 1 else 0)) (fun _ => Classical.propDecidable _) Finset.univ = R) := by
  intro heq
  apply h3
  rw [← heq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  classical
  let d (q p : Fin 7 → Bool) : ZMod 2 := if p = q then 1 else 0
  refine ⟨fun p => d (point 0) p + d (point 1) p + d (point 2) p, ?_, ?_⟩
  · simp [d, Finset.sum_add_distrib, h0, h1, h2]
    decide +kernel
  · intro i
    simp only [add_mul, Finset.sum_add_distrib, d, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', h0, h1, h2, ite_true]
    revert i
    decide +kernel

end PEqualNP.Outside.L_lib_3998

theorem PEqualNP.Outside.L_lib_3998 : (¬ (
  let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 16, 17, 18, 20, 22, 24, 25, 40, 41, 56, 57, 70, 71, 86, 87, 102, 103, 105, 107, 109, 110, 111, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 2 rel = rel)) := by
  apply PEqualNP.Outside.L_lib_3998.missing
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  · intro h
    have hm := (Finset.mem_filter.mp h).2
    revert hm
    decide +kernel
