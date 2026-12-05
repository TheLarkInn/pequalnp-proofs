import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151335 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (900719066480640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.or, [2, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 1]⟩,
                        ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩], output := 10 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
