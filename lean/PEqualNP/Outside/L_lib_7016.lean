import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7016
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((3294701741 : Nat) + (1926733788 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 16 → Nat := ![13, 21, 26, 31, 16, 49, 61, 22, 55, 7, 2, 11, 47, 50, 36, 40]
private def off : Fin 16 → Fin 16 → Nat := ![![13, 29, 8, 15, 1, 1, 29, 4, 15, 15, 1, 9, 15, 1, 4, 8], ![29, 21, 17, 23, 17, 17, 29, 20, 23, 23, 1, 1, 15, 17, 4, 1], ![8, 17, 26, 27, 18, 17, 24, 18, 18, 6, 10, 10, 10, 18, 4, 8], ![15, 23, 27, 31, 17, 17, 29, 23, 23, 15, 6, 15, 15, 18, 4, 8], ![1, 17, 18, 17, 16, 17, 17, 18, 17, 1, 18, 1, 1, 18, 4, 8], ![1, 17, 17, 17, 17, 49, 53, 17, 51, 1, 1, 1, 33, 51, 32, 32], ![29, 29, 24, 29, 17, 53, 61, 20, 53, 15, 1, 9, 45, 51, 37, 45], ![4, 20, 18, 23, 18, 17, 20, 22, 23, 6, 6, 6, 6, 18, 4, 4], ![15, 23, 18, 23, 17, 51, 53, 23, 55, 23, 6, 15, 63, 51, 37, 32], ![15, 23, 6, 15, 1, 1, 15, 6, 23, 7, 6, 15, 15, 6, 4, 1], ![1, 1, 10, 6, 18, 1, 1, 6, 6, 6, 2, 10, 6, 18, 4, 8], ![9, 1, 10, 15, 1, 1, 9, 6, 15, 15, 10, 11, 15, 10, 1, 8], ![15, 15, 10, 15, 1, 33, 45, 6, 63, 15, 6, 15, 47, 46, 37, 45], ![1, 17, 18, 18, 18, 51, 51, 18, 51, 6, 18, 10, 46, 50, 32, 32], ![4, 4, 4, 4, 4, 32, 37, 4, 37, 4, 4, 1, 37, 32, 36, 32], ![8, 1, 8, 8, 8, 32, 45, 4, 32, 1, 8, 8, 45, 32, 32, 40]]
private theorem ones : ∀ i : Fin 16, lit (bits (one i)) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gaps : ∀ a b : Fin 16, a ≠ b →
    ¬ lit (bits (off a b)) ∧ ∀ i : Fin 6,
      bits (off a b) i = bits (one a) i ∨ bits (off a b) i = bits (one b) i := by
  decide +kernel
private theorem bound (C : Finset (Fin 6 → Fin 3))
    (hC : ∀ x : Fin 6 → Bool, lit x ↔ ∃ c ∈ C, fits c x) : 16 ≤ C.card := by
  classical
  have pick (i : Fin 16) : ∃ c : ↥C, fits c.val (bits (one i)) := by
    obtain ⟨c, hc, h⟩ := (hC _).1 (ones i)
    exact ⟨⟨c, hc⟩, h⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    obtain ⟨bad, mix⟩ := gaps a b ne
    apply bad
    apply (hC _).2
    refine ⟨(f a).val, (f a).property, ?_⟩
    intro i
    rcases mix i with h | h
    · rw [h]; exact hf a i
    · rw [h, eq]; exact hf b i
  simpa using Fintype.card_le_of_injective f inj
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3294701741 : Nat) + (1926733788 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_7016

theorem PEqualNP.Outside.L_lib_7016 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3294701741 : Nat) + (1926733788 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_7016.certificate
