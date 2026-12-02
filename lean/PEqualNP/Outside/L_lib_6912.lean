import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6912
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((565760207 : Nat) + (1763702394 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![24, 42, 62, 59, 12, 20, 29, 36, 41, 47, 48, 0, 6, 23, 35]
private def off : Fin 15 → Fin 15 → Nat := ![![24, 8, 26, 25, 8, 16, 25, 4, 8, 8, 16, 8, 4, 16, 8], ![8, 42, 58, 43, 8, 4, 8, 32, 40, 43, 32, 8, 10, 10, 34], ![26, 58, 62, 58, 28, 22, 28, 54, 40, 63, 54, 4, 22, 22, 34], ![25, 43, 58, 59, 8, 16, 25, 32, 43, 43, 57, 8, 10, 27, 43], ![8, 8, 28, 8, 12, 4, 13, 4, 8, 13, 4, 4, 4, 4, 4], ![16, 4, 22, 16, 4, 20, 28, 4, 4, 4, 16, 4, 4, 22, 4], ![25, 8, 28, 25, 13, 28, 29, 4, 9, 13, 16, 4, 4, 31, 5], ![4, 32, 54, 32, 4, 4, 4, 36, 32, 39, 32, 4, 4, 4, 32], ![8, 40, 40, 43, 8, 4, 9, 32, 41, 43, 32, 8, 4, 5, 43], ![8, 43, 63, 43, 13, 4, 13, 39, 43, 47, 32, 4, 39, 31, 39], ![16, 32, 54, 57, 4, 16, 16, 32, 32, 32, 48, 16, 4, 16, 32], ![8, 8, 4, 8, 4, 4, 4, 4, 8, 4, 16, 0, 4, 4, 32], ![4, 10, 22, 10, 4, 4, 4, 4, 4, 39, 4, 4, 6, 22, 34], ![16, 10, 22, 27, 4, 22, 31, 4, 5, 31, 16, 4, 22, 23, 39], ![8, 34, 34, 43, 4, 4, 5, 32, 43, 39, 32, 32, 34, 39, 35]]
private theorem ones : ∀ i : Fin 15, lit (bits (one i)) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gaps : ∀ a b : Fin 15, a ≠ b →
    ¬ lit (bits (off a b)) ∧ ∀ i : Fin 6,
      bits (off a b) i = bits (one a) i ∨ bits (off a b) i = bits (one b) i := by
  decide +kernel
private theorem bound (C : Finset (Fin 6 → Fin 3))
    (hC : ∀ x : Fin 6 → Bool, lit x ↔ ∃ c ∈ C, fits c x) : 15 ≤ C.card := by
  classical
  have pick (i : Fin 15) : ∃ c : ↥C, fits c.val (bits (one i)) := by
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((565760207 : Nat) + (1763702394 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6912

theorem PEqualNP.Outside.L_lib_6912 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((565760207 : Nat) + (1763702394 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6912.certificate
