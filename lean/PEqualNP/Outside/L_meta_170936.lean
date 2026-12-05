import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170936_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [8, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170936_aux

theorem PEqualNP.Outside.L_meta_170936 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196934319697555182 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170936_aux.C0, PEqualNP.Outside.L_meta_170936_aux.fan, by decide, by decide +kernel⟩
