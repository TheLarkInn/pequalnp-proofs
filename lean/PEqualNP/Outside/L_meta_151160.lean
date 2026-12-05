import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151160_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [7, 9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151160_aux

theorem PEqualNP.Outside.L_meta_151160 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249790986615521280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_151160_aux.C0, PEqualNP.Outside.L_meta_151160_aux.fan, by decide, by decide +kernel⟩
