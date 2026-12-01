import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_124655

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [3, 4]⟩,
  ⟨.or, [6, 9]⟩,
  ⟨.and, [10, 11]⟩,
  ⟨.or, [5, 12]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.not, [14]⟩,
  ⟨.or, [13, 15]⟩], 16⟩

end PEqualNP.Outside.L_meta_124655

theorem PEqualNP.Outside.L_meta_124655 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559277 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_124655.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
