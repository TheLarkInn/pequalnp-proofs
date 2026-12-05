import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151584_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151584_aux

theorem PEqualNP.Outside.L_meta_151584 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1226405186986381573 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_151584_aux.C0, PEqualNP.Outside.L_meta_151584_aux.fan, by decide, by decide +kernel⟩
