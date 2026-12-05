import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151935 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820867844345615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨({ gates := [
    ⟨.or, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩,
    ⟨.or, [6, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 9]⟩], output := 12 } :
    PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel
