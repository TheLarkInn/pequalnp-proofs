import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6952
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((4108048434 : Nat) + (3501197646 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![40, 26, 38, 5, 33, 43, 15, 29, 12, 16, 19, 22, 52, 55, 62]
private def off : Fin 15 → Fin 15 → Nat := ![![40, 8, 32, 0, 32, 41, 8, 8, 8, 0, 0, 0, 32, 32, 42], ![8, 26, 2, 0, 0, 10, 10, 24, 8, 18, 18, 18, 18, 18, 58], ![32, 2, 38, 6, 32, 39, 6, 6, 6, 0, 2, 6, 36, 39, 46], ![0, 0, 6, 5, 37, 3, 7, 13, 13, 0, 3, 6, 21, 7, 6], ![32, 0, 32, 37, 33, 41, 3, 9, 0, 0, 3, 0, 32, 37, 32], ![41, 10, 39, 3, 41, 43, 47, 9, 8, 0, 3, 2, 32, 39, 42], ![8, 10, 6, 7, 3, 47, 15, 13, 13, 0, 3, 6, 6, 7, 46], ![8, 24, 6, 13, 9, 9, 13, 29, 13, 21, 21, 21, 21, 21, 61], ![8, 8, 6, 13, 0, 8, 13, 13, 12, 0, 0, 6, 36, 6, 44], ![0, 18, 0, 0, 0, 0, 0, 21, 0, 16, 18, 18, 48, 18, 18], ![0, 18, 2, 3, 3, 3, 3, 21, 0, 18, 19, 18, 18, 51, 18], ![0, 18, 6, 6, 0, 2, 6, 21, 6, 18, 18, 22, 54, 54, 54], ![32, 18, 36, 21, 32, 32, 6, 21, 36, 48, 18, 54, 52, 54, 54], ![32, 18, 39, 7, 37, 39, 7, 21, 6, 18, 51, 54, 54, 55, 54], ![42, 58, 46, 6, 32, 42, 46, 61, 44, 18, 18, 54, 54, 54, 62]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4108048434 : Nat) + (3501197646 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6952

theorem PEqualNP.Outside.L_lib_6952 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4108048434 : Nat) + (3501197646 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6952.certificate
