import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152191_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152191_aux

theorem PEqualNP.Outside.L_meta_152191 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14766965262149143722 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152191_aux.C0, PEqualNP.Outside.L_meta_152191_aux.fan, by decide, by decide +kernel⟩
