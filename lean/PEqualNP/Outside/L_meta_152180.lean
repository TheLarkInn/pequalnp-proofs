import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152180_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152180_aux

theorem PEqualNP.Outside.L_meta_152180 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71788209410870015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152180_aux.C0, PEqualNP.Outside.L_meta_152180_aux.fan, by decide, by decide +kernel⟩
