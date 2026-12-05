import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154875_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [5]⟩, ⟨.and, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154875_aux

theorem PEqualNP.Outside.L_meta_154875 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294966527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_154875_aux.C0, PEqualNP.Outside.L_meta_154875_aux.fan, by decide, by decide +kernel⟩
