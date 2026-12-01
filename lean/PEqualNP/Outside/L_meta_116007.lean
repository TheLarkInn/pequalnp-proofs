import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116007

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [0, 1]⟩,
  ⟨.and, [0, 6]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.and, [2, 7]⟩,
  ⟨.or, [13, 14]⟩,
  ⟨.or, [15, 9]⟩,
  ⟨.not, [16]⟩], 17⟩

end PEqualNP.Outside.L_meta_116007

theorem PEqualNP.Outside.L_meta_116007 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16231653 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_116007.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
