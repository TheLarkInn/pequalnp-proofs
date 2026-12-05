import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_151950

def circuit : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [1, 7]⟩,
    ⟨.or, [0, 4]⟩, ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_151950

open PEqualNP.Outside.L_meta_151950

theorem PEqualNP.Outside.L_meta_151950 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987084373368014984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨circuit, ?_, by decide, ?_⟩
  · simp [FanInTwo, circuit]
  · decide +kernel
