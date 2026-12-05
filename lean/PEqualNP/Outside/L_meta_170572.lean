import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170572 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2814795009657002 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [
    ⟨.not, [3]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 0]⟩,
    ⟨.and, [7, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], output := 12 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
