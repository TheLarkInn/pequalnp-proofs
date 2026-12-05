import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152570_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152570_aux

theorem PEqualNP.Outside.L_meta_152570 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18071532204475480778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152570_aux.C0, PEqualNP.Outside.L_meta_152570_aux.fan, by decide, by decide +kernel⟩
