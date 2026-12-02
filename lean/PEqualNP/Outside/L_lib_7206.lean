import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7206
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((3278511347 : Nat) + (3647109345 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![10, 19, 25, 32, 43, 56, 12, 45, 1, 49, 7, 46, 22, 31]
private def off : Fin 14 → Fin 14 → Nat := ![![10, 2, 8, 2, 42, 8, 8, 8, 2, 2, 2, 14, 2, 14], ![2, 19, 27, 2, 3, 16, 2, 3, 3, 51, 3, 2, 18, 23], ![8, 27, 25, 8, 9, 57, 8, 9, 9, 57, 3, 8, 16, 27], ![2, 2, 8, 32, 33, 40, 8, 33, 33, 33, 2, 34, 2, 2], ![42, 3, 9, 33, 43, 40, 8, 41, 3, 33, 3, 42, 2, 15], ![8, 16, 57, 40, 40, 56, 8, 40, 8, 48, 2, 40, 16, 26], ![8, 2, 8, 8, 8, 8, 12, 13, 8, 8, 13, 14, 14, 13], ![8, 3, 9, 33, 41, 40, 13, 45, 9, 33, 13, 47, 13, 13], ![2, 3, 9, 33, 3, 8, 8, 9, 1, 33, 3, 2, 2, 3], ![2, 51, 57, 33, 33, 48, 8, 33, 33, 49, 3, 33, 16, 23], ![2, 3, 3, 2, 3, 2, 13, 13, 3, 3, 7, 14, 23, 15], ![14, 2, 8, 34, 42, 40, 14, 47, 2, 33, 14, 46, 14, 14], ![2, 18, 16, 2, 2, 16, 14, 13, 2, 16, 23, 14, 22, 23], ![14, 23, 27, 2, 15, 26, 13, 13, 3, 23, 15, 14, 23, 31]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3278511347 : Nat) + (3647109345 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_7206

theorem PEqualNP.Outside.L_lib_7206 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3278511347 : Nat) + (3647109345 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_7206.certificate
