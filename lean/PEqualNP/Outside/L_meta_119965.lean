import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119965

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [3, 9]⟩,
  ⟨.or, [5, 8]⟩,
  ⟨.or, [4, 11]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.not, [14]⟩,
  ⟨.or, [5, 15]⟩,
  ⟨.or, [13, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_119965

theorem PEqualNP.Outside.L_meta_119965 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18128103 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_119965.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
