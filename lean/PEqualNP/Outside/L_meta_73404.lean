import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73404

def circuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [3, 4]⟩,
  ⟨.not, [10]⟩,
  ⟨.and, [8, 11]⟩,
  ⟨.or, [2, 4]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.and, [13, 14]⟩,
  ⟨.or, [12, 15]⟩,
  ⟨.and, [9, 10]⟩,
  ⟨.or, [16, 17]⟩,
  ⟨.or, [18, 5]⟩], 19⟩

end PEqualNP.Outside.L_meta_73404

theorem PEqualNP.Outside.L_meta_73404 : ¬ (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24689961 (5 * i.val + j.val)) C)) := by
  intro h
  apply h
  refine ⟨PEqualNP.Outside.L_meta_73404.circuit, ?_, ?_, ?_, ?_⟩
  · letI := PEqualNP.MetaComplexity.NestedCover.gateOpDecEq
    unfold PEqualNP.MetaComplexity.FanInTwo
    decide
  · decide
  · decide
  · decide +kernel
