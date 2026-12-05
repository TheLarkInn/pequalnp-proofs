import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151986_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151986_aux

theorem PEqualNP.Outside.L_meta_151986 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629771064853921791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_151986_aux.C0, PEqualNP.Outside.L_meta_151986_aux.fan, by decide, by decide +kernel⟩
