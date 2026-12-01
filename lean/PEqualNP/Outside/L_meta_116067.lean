import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116067

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [2, 5]⟩,
  ⟨.or, [1, 6]⟩,
  ⟨.or, [0, 7]⟩,
  ⟨.or, [3, 9]⟩,
  ⟨.or, [4, 8]⟩,
  ⟨.and, [10, 11]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.and, [13, 14]⟩,
  ⟨.or, [12, 15]⟩,
  ⟨.and, [16, 18]⟩,
  ⟨.or, [17, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_116067

theorem PEqualNP.Outside.L_meta_116067 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17045667 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_116067.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
