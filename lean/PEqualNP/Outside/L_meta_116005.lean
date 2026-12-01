import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116005

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.and, [0, 11]⟩,
  ⟨.or, [8, 12]⟩,
  ⟨.and, [10, 13]⟩,
  ⟨.and, [2, 7]⟩,
  ⟨.or, [14, 15]⟩,
  ⟨.or, [16, 9]⟩,
  ⟨.not, [17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116005

theorem PEqualNP.Outside.L_meta_116005 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231652 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_116005.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
