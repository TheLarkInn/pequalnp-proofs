import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_119987

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [4, 8]⟩,
  ⟨.or, [3, 9]⟩,
  ⟨.or, [2, 11]⟩,
  ⟨.and, [10, 12]⟩,
  ⟨.or, [5, 13]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.not, [15]⟩,
  ⟨.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_119987

theorem PEqualNP.Outside.L_meta_119987 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18130151 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_119987.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
