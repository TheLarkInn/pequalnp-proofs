import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64548

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
      ⟨.or, [6, 7]⟩,
      ⟨.or, [3, 5]⟩,
      ⟨.or, [10, 12]⟩,
      ⟨.or, [0, 8]⟩,
      ⟨.and, [13, 14]⟩,
      ⟨.or, [4, 11]⟩,
      ⟨.or, [9, 12]⟩,
      ⟨.or, [0, 17]⟩,
      ⟨.and, [16, 18]⟩,
      ⟨.or, [15, 19]⟩], 20⟩

theorem opposite : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292999 (5 * i.val + j.val)) C) := by
  refine ⟨witness, ?_, ?_, by decide, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.Monotone2, witness]
  · intro j hj
    have hb : ∀ k : Fin 11, ∀ i ∈ (gateAt witness k.val).inputs, i < 10 + k.val := by decide +kernel
    exact hb ⟨j, hj⟩

end PEqualNP.Outside.L_meta_64548

theorem PEqualNP.Outside.L_meta_64548 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18292999 (5 * i.val + j.val)) C) :=
  PEqualNP.Outside.L_meta_64548.opposite
