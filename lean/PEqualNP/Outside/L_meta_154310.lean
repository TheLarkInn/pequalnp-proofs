import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154310_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [4, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154310_aux

theorem PEqualNP.Outside.L_meta_154310 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446603890271955626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154310_aux.C0, PEqualNP.Outside.L_meta_154310_aux.fan, by decide, by decide +kernel⟩
