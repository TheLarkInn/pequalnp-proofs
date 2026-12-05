import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154952 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481374200048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨{ gates := [⟨.or, [0, 1]⟩, ⟨.not, [5]⟩, ⟨.and, [4, 7]⟩,
      ⟨.and, [6, 8]⟩, ⟨.or, [2, 9]⟩], output := 10 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
