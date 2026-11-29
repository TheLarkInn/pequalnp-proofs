import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_74753 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983754 (5 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [2, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [19, 17]⟩, ⟨.not, [20]⟩], 21⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide
  · decide
