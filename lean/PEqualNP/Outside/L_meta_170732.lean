import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170732_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170732_aux

theorem PEqualNP.Outside.L_meta_170732 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889369479047069888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170732_aux.C0, PEqualNP.Outside.L_meta_170732_aux.fan, by decide, by decide +kernel⟩
