import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6656
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((2076668363 : Nat) + (1393372128 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![27, 43, 51, 3, 23, 38, 37, 18, 17, 57, 8, 13, 14, 60]
private def off : Fin 14 → Fin 14 → Nat := ![![27, 11, 19, 11, 19, 2, 5, 19, 19, 59, 9, 9, 10, 26], ![11, 43, 35, 11, 11, 34, 33, 2, 9, 59, 9, 9, 10, 42], ![19, 35, 51, 19, 19, 34, 33, 19, 19, 49, 2, 5, 2, 49], ![11, 11, 19, 3, 19, 2, 5, 2, 19, 9, 2, 5, 2, 2], ![19, 11, 19, 19, 23, 54, 5, 19, 19, 19, 2, 5, 15, 20], ![2, 34, 34, 2, 54, 38, 36, 2, 2, 32, 2, 4, 46, 36], ![5, 33, 33, 5, 5, 36, 37, 2, 5, 33, 4, 5, 4, 36], ![19, 2, 19, 2, 19, 2, 2, 18, 19, 19, 2, 2, 2, 20], ![19, 9, 19, 19, 19, 2, 5, 19, 17, 49, 9, 5, 2, 20], ![59, 59, 49, 9, 19, 32, 33, 19, 49, 57, 9, 9, 9, 61], ![9, 9, 2, 2, 2, 2, 4, 2, 9, 9, 8, 9, 10, 44], ![9, 9, 5, 5, 5, 4, 5, 2, 5, 9, 9, 13, 15, 44], ![10, 10, 2, 2, 15, 46, 4, 2, 2, 9, 10, 15, 14, 44], ![26, 42, 49, 2, 20, 36, 36, 20, 20, 61, 44, 44, 44, 60]]
private theorem ones : ∀ i : Fin 14, lit (bits (one i)) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gaps : ∀ a b : Fin 14, a ≠ b →
    ¬ lit (bits (off a b)) ∧ ∀ i : Fin 6,
      bits (off a b) i = bits (one a) i ∨ bits (off a b) i = bits (one b) i := by
  decide +kernel
private theorem bound (C : Finset (Fin 6 → Fin 3))
    (hC : ∀ x : Fin 6 → Bool, lit x ↔ ∃ c ∈ C, fits c x) : 14 ≤ C.card := by
  classical
  have pick (i : Fin 14) : ∃ c : ↥C, fits c.val (bits (one i)) := by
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2076668363 : Nat) + (1393372128 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6656

theorem PEqualNP.Outside.L_lib_6656 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2076668363 : Nat) + (1393372128 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6656.certificate
