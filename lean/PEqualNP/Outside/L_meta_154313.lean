import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154313_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_154313_aux

theorem PEqualNP.Outside.L_meta_154313 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263506550434464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_154313_aux.C0, PEqualNP.Outside.L_meta_154313_aux.fan, by decide, by decide +kernel⟩
