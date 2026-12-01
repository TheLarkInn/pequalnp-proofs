import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120109

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.not, [9]⟩,
  ⟨.and, [2, 10]⟩,
  ⟨.or, [5, 11]⟩,
  ⟨.and, [1, 6]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.and, [9, 14]⟩,
  ⟨.or, [13, 15]⟩,
  ⟨.or, [12, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120109

theorem PEqualNP.Outside.L_meta_120109 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18398305 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_120109.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
