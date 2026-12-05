import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153438_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [0]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [6, 11]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_153438_aux

theorem PEqualNP.Outside.L_meta_153438 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408406306558299136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_153438_aux.C0, PEqualNP.Outside.L_meta_153438_aux.fan, by decide, by decide +kernel⟩
