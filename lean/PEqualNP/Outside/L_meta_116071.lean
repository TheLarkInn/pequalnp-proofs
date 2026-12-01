import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116071

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.and, [0, 5]⟩,
  ⟨.or, [1, 2]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.and, [11, 12]⟩,
  ⟨.or, [10, 13]⟩,
  ⟨.and, [2, 7]⟩,
  ⟨.and, [3, 8]⟩,
  ⟨.and, [4, 9]⟩,
  ⟨.or, [16, 17]⟩,
  ⟨.or, [15, 18]⟩,
  ⟨.or, [14, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_116071

theorem PEqualNP.Outside.L_meta_116071 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17046625 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_116071.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
