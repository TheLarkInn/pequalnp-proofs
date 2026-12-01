import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124669

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [3, 7]⟩,
  ⟨.or, [1, 10]⟩,
  ⟨.or, [4, 6]⟩,
  ⟨.or, [2, 12]⟩,
  ⟨.and, [11, 13]⟩,
  ⟨.or, [0, 9]⟩,
  ⟨.or, [10, 12]⟩,
  ⟨.and, [15, 16]⟩,
  ⟨.not, [5]⟩,
  ⟨.and, [10, 18]⟩,
  ⟨.or, [12, 19]⟩,
  ⟨.or, [15, 20]⟩,
  ⟨.not, [21]⟩,
  ⟨.or, [17, 22]⟩,
  ⟨.or, [14, 23]⟩], 24⟩

end PEqualNP.Outside.L_meta_124669

theorem PEqualNP.Outside.L_meta_124669 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607782 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_124669.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
