import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152929_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152929_aux

theorem PEqualNP.Outside.L_meta_152929 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432670118712311759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_152929_aux.C0, PEqualNP.Outside.L_meta_152929_aux.fan, by decide, by decide +kernel⟩
