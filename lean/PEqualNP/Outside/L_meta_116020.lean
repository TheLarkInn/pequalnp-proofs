import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116020

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.or, [7, 8]⟩,
  ⟨.and, [10, 11]⟩,
  ⟨.or, [9, 12]⟩,
  ⟨.not, [13]⟩], 14⟩

end PEqualNP.Outside.L_meta_116020

theorem PEqualNP.Outside.L_meta_116020 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235619 (5 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_116020.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
