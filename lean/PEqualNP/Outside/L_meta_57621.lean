import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57621

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [6, 7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.and, [9, 10]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [5, 14]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.not, [16]⟩], 17⟩

end PEqualNP.Outside.L_meta_57621

theorem PEqualNP.Outside.L_meta_57621 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584233 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_57621.witness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_57621.witness]
  · decide +kernel
