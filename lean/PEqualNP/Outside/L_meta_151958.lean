import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151958

def circuit : CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 1]⟩,
    ⟨.or, [2, 3]⟩, ⟨.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151958

theorem PEqualNP.Outside.L_meta_151958 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521884633661428 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨L_meta_151958.circuit, ?_, by decide, ?_⟩
  · simp [MetaComplexity.FanInTwo, L_meta_151958.circuit]
  · decide +kernel
