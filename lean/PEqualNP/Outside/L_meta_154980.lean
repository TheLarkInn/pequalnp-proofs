import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154980_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154980_aux

theorem PEqualNP.Outside.L_meta_154980 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72001295606611968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_154980_aux.C0, PEqualNP.Outside.L_meta_154980_aux.fan, by decide, by decide +kernel⟩
