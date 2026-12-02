import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6766
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((1904625569 : Nat) + (3174511983 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 16 → Nat := ![9, 17, 18, 23, 5, 38, 0, 35, 10, 30, 24, 29, 44, 63, 58, 52]
private def off : Fin 16 → Fin 16 → Nat := ![![9, 1, 1, 1, 1, 1, 1, 1, 11, 11, 25, 13, 12, 11, 11, 1], ![1, 17, 16, 19, 1, 1, 1, 1, 1, 16, 16, 21, 1, 19, 16, 16], ![1, 16, 18, 19, 1, 2, 2, 2, 2, 22, 16, 16, 2, 19, 26, 16], ![1, 19, 19, 23, 21, 6, 1, 3, 2, 22, 16, 21, 4, 31, 19, 20], ![1, 1, 1, 21, 5, 4, 1, 1, 1, 4, 1, 13, 4, 13, 1, 4], ![1, 1, 2, 6, 4, 38, 2, 39, 2, 6, 2, 4, 36, 39, 46, 36], ![1, 1, 2, 1, 1, 2, 0, 1, 2, 2, 16, 1, 4, 1, 2, 4], ![1, 1, 2, 3, 1, 39, 1, 35, 2, 2, 1, 1, 36, 39, 43, 36], ![11, 1, 2, 2, 1, 2, 2, 2, 10, 26, 26, 11, 12, 11, 26, 2], ![11, 16, 22, 22, 4, 6, 2, 2, 26, 30, 26, 31, 12, 31, 26, 20], ![25, 16, 16, 16, 1, 2, 16, 1, 26, 26, 24, 25, 12, 25, 26, 16], ![13, 21, 16, 21, 13, 4, 1, 1, 11, 31, 25, 29, 12, 31, 25, 20], ![12, 1, 2, 4, 4, 36, 4, 36, 12, 12, 12, 12, 44, 46, 46, 36], ![11, 19, 19, 31, 13, 39, 1, 39, 11, 31, 25, 31, 46, 63, 62, 54], ![11, 16, 26, 19, 1, 46, 2, 43, 26, 26, 26, 25, 46, 62, 58, 54], ![1, 16, 16, 20, 4, 36, 4, 36, 2, 20, 16, 20, 36, 54, 54, 52]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1904625569 : Nat) + (3174511983 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6766

theorem PEqualNP.Outside.L_lib_6766 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1904625569 : Nat) + (3174511983 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6766.certificate
