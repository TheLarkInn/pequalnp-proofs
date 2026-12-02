import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7204
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((4168182722 : Nat) + (3815766328 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![1, 7, 8, 27, 16, 43, 51, 56, 13, 53, 36, 28, 54, 14, 63]
private def off : Fin 15 → Fin 15 → Nat := ![![1, 3, 0, 3, 0, 3, 3, 0, 5, 5, 0, 0, 0, 0, 3], ![3, 7, 0, 3, 0, 3, 3, 0, 5, 5, 4, 4, 23, 15, 15], ![0, 0, 8, 10, 0, 10, 0, 24, 12, 0, 0, 12, 0, 10, 10], ![3, 3, 10, 27, 17, 59, 19, 24, 15, 17, 0, 24, 18, 10, 59], ![0, 0, 0, 17, 16, 0, 17, 24, 0, 17, 0, 24, 18, 0, 17], ![3, 3, 10, 59, 0, 43, 59, 41, 15, 33, 32, 10, 34, 10, 59], ![3, 3, 0, 19, 17, 59, 51, 58, 3, 55, 32, 17, 55, 2, 55], ![0, 0, 24, 24, 24, 41, 58, 56, 12, 52, 32, 24, 52, 10, 58], ![5, 5, 12, 15, 0, 15, 3, 12, 13, 5, 4, 12, 4, 12, 15], ![5, 5, 0, 17, 17, 33, 55, 52, 5, 53, 52, 52, 52, 4, 55], ![0, 4, 0, 0, 0, 32, 32, 32, 4, 52, 36, 4, 38, 4, 38], ![0, 4, 12, 24, 24, 10, 17, 24, 12, 52, 4, 28, 52, 12, 60], ![0, 23, 0, 18, 18, 34, 55, 52, 4, 52, 38, 52, 54, 38, 55], ![0, 15, 10, 10, 0, 10, 2, 10, 12, 4, 4, 12, 38, 14, 15], ![3, 15, 10, 59, 17, 59, 55, 58, 15, 55, 38, 60, 55, 15, 63]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4168182722 : Nat) + (3815766328 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_7204

theorem PEqualNP.Outside.L_lib_7204 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4168182722 : Nat) + (3815766328 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_7204.certificate
