import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154882 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (270295176902101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩,
    ⟨.and, [0, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩], 11⟩, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
