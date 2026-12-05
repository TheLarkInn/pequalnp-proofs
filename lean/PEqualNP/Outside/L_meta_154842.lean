import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154842 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102549621477125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 4]⟩,
    ⟨.not, [2]⟩, ⟨.and, [8, 9]⟩], 10⟩, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
