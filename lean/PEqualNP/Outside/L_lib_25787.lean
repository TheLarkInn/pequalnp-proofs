import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25787_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_25787_aux

theorem PEqualNP.Outside.L_lib_25787 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743181958556208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  exact ⟨PEqualNP.Outside.L_lib_25787_aux.C0, PEqualNP.Outside.L_lib_25787_aux.fan, by decide, by decide +kernel⟩
