import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153607_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [9, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153607_aux

theorem PEqualNP.Outside.L_meta_153607 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281474708336640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153607_aux.C0, PEqualNP.Outside.L_meta_153607_aux.fan, by decide, by decide +kernel⟩
