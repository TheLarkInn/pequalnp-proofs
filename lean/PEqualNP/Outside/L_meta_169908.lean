import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169908_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 8]⟩], 9⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169908_aux

theorem PEqualNP.Outside.L_meta_169908 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082228416801669120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169908_aux.C0, PEqualNP.Outside.L_meta_169908_aux.fan, by decide, by decide +kernel⟩
