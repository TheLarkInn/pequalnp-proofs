import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170832_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170832_aux

theorem PEqualNP.Outside.L_meta_170832 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297866911897223168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_170832_aux.C0, PEqualNP.Outside.L_meta_170832_aux.fan, by decide, by decide +kernel⟩
