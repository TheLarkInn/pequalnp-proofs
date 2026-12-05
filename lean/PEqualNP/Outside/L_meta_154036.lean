import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154036 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867192619855316229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.not, [1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [0, 2]⟩,
                      ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 4]⟩,
                      ⟨.or, [9, 11]⟩, ⟨.or, [12, 10]⟩], output := 13 },
          ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
