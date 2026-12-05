import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170819_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [1, 12]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170819_aux

theorem PEqualNP.Outside.L_meta_170819 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072299480944795084 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_170819_aux.C0, PEqualNP.Outside.L_meta_170819_aux.fan, by decide, by decide +kernel⟩
