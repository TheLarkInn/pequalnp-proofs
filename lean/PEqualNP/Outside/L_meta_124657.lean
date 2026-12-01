import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124657

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [3, 4]⟩,
  ⟨.and, [7, 10]⟩,
  ⟨.or, [8, 11]⟩,
  ⟨.not, [12]⟩,
  ⟨.or, [2, 13]⟩,
  ⟨.not, [9]⟩,
  ⟨.or, [10, 15]⟩,
  ⟨.and, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_124657

theorem PEqualNP.Outside.L_meta_124657 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561127 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_124657.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
