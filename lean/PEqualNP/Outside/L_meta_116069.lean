import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116069

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [2, 5]⟩,
  ⟨.or, [3, 9]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.and, [11, 12]⟩,
  ⟨.or, [11, 12]⟩,
  ⟨.not, [14]⟩,
  ⟨.or, [0, 15]⟩,
  ⟨.and, [10, 16]⟩,
  ⟨.or, [13, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_116069

theorem PEqualNP.Outside.L_meta_116069 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046561 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_116069.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
