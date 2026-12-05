import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154861

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [1]⟩,
    ⟨.or, [5, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [8, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_154861

theorem PEqualNP.Outside.L_meta_154861 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462602539302912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨L_meta_154861.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp [L_meta_154861.witness] at hg
    rcases hg with h | h | h | h | h | h | h | h <;> subst g <;> simp
  · decide +kernel
