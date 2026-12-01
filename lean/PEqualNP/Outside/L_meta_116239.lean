import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116239

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.and, [1, 6]⟩,
  ⟨.or, [5, 11]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.or, [5, 7]⟩,
  ⟨.and, [2, 14]⟩,
  ⟨.or, [13, 15]⟩,
  ⟨.not, [9]⟩,
  ⟨.and, [3, 17]⟩,
  ⟨.or, [16, 18]⟩,
  ⟨.and, [4, 9]⟩,
  ⟨.or, [19, 20]⟩], 21⟩

end PEqualNP.Outside.L_meta_116239

theorem PEqualNP.Outside.L_meta_116239 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17273953 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_116239.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
