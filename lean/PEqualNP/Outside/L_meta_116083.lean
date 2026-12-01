import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116083

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [4, 8]⟩,
  ⟨.or, [3, 9]⟩,
  ⟨.or, [2, 11]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.or, [1, 5]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.not, [15]⟩,
  ⟨.and, [14, 16]⟩,
  ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116083

theorem PEqualNP.Outside.L_meta_116083 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17047777 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_116083.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
