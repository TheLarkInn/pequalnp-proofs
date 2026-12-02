import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6764
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((1589917940 : Nat) + (2236511712 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![63, 11, 25, 49, 28, 2, 23, 4, 26, 54, 39, 45, 46, 56]
private def off : Fin 14 → Fin 14 → Nat := ![![63, 15, 29, 53, 29, 3, 31, 14, 31, 55, 47, 47, 47, 57], ![15, 11, 9, 1, 8, 3, 3, 0, 10, 3, 3, 9, 10, 8], ![29, 9, 25, 17, 24, 0, 17, 0, 24, 16, 1, 9, 8, 24], ![53, 1, 17, 49, 16, 0, 17, 0, 16, 48, 33, 33, 32, 48], ![29, 8, 24, 16, 28, 0, 20, 20, 24, 20, 14, 29, 14, 24], ![3, 3, 0, 0, 0, 2, 3, 0, 10, 34, 3, 0, 10, 0], ![31, 3, 17, 17, 20, 3, 23, 20, 19, 55, 55, 15, 14, 16], ![14, 0, 0, 0, 20, 0, 20, 4, 0, 20, 36, 36, 14, 0], ![31, 10, 24, 16, 24, 10, 19, 0, 26, 62, 3, 8, 10, 24], ![55, 3, 16, 48, 20, 34, 55, 20, 62, 54, 55, 36, 62, 48], ![47, 3, 1, 33, 14, 3, 55, 36, 3, 55, 39, 47, 47, 32], ![47, 9, 9, 33, 29, 0, 15, 36, 8, 36, 47, 45, 47, 41], ![47, 10, 8, 32, 14, 10, 14, 14, 10, 62, 47, 47, 46, 60], ![57, 8, 24, 48, 24, 0, 16, 0, 24, 48, 32, 41, 60, 56]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1589917940 : Nat) + (2236511712 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6764

theorem PEqualNP.Outside.L_lib_6764 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1589917940 : Nat) + (2236511712 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6764.certificate
