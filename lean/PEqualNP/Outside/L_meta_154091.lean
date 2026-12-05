import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154091_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154091_aux

theorem PEqualNP.Outside.L_meta_154091 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687778147109068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_154091_aux.C0, PEqualNP.Outside.L_meta_154091_aux.fan, by decide, by decide +kernel⟩
