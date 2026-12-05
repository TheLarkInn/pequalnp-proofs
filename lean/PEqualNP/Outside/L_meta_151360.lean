import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151360 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (215929785799353087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 7]⟩,
    ⟨.or, [8, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
