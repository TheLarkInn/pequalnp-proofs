import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170453_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [7, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170453_aux

theorem PEqualNP.Outside.L_meta_170453 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141094582300487680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170453_aux.C0, PEqualNP.Outside.L_meta_170453_aux.fan, by decide, by decide +kernel⟩
