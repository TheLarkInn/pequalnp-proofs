import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6768
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((1953625628 : Nat) + (1462482662 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![3, 51, 16, 4, 22, 29, 9, 44, 14, 38, 42, 47, 53, 57, 62]
private def off : Fin 15 → Fin 15 → Nat := ![![3, 19, 0, 0, 6, 1, 1, 0, 6, 6, 11, 7, 1, 1, 6], ![19, 51, 17, 0, 18, 17, 1, 32, 6, 35, 35, 35, 55, 59, 50], ![0, 17, 16, 0, 18, 17, 0, 0, 0, 0, 0, 0, 17, 17, 18], ![0, 0, 0, 4, 6, 5, 0, 36, 6, 6, 0, 5, 5, 0, 6], ![6, 18, 18, 6, 22, 23, 0, 6, 6, 6, 6, 6, 23, 17, 54], ![1, 17, 17, 5, 23, 29, 25, 61, 31, 5, 8, 31, 61, 25, 31], ![1, 1, 0, 0, 0, 25, 9, 8, 8, 0, 8, 11, 1, 25, 8], ![0, 32, 0, 36, 6, 61, 8, 44, 46, 36, 40, 46, 36, 40, 46], ![6, 6, 0, 6, 6, 31, 8, 46, 14, 6, 46, 46, 5, 8, 46], ![6, 35, 0, 6, 6, 5, 0, 36, 6, 38, 46, 46, 36, 32, 46], ![11, 35, 0, 0, 6, 8, 8, 40, 46, 46, 42, 43, 32, 40, 46], ![7, 35, 0, 5, 6, 31, 11, 46, 46, 46, 43, 47, 55, 43, 46], ![1, 55, 17, 5, 23, 61, 1, 36, 5, 36, 32, 55, 53, 61, 52], ![1, 59, 17, 0, 17, 25, 25, 40, 8, 32, 40, 43, 61, 57, 59], ![6, 50, 18, 6, 54, 31, 8, 46, 46, 46, 46, 46, 52, 59, 62]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1953625628 : Nat) + (1462482662 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6768

theorem PEqualNP.Outside.L_lib_6768 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1953625628 : Nat) + (1462482662 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6768.certificate
