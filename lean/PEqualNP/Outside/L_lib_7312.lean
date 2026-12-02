import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7312
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((2144543564 : Nat) + (1703612203 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![37, 61, 3, 6, 23, 51, 13, 27, 17, 20, 62, 8, 32, 42]
private def off : Fin 14 → Fin 14 → Nat := ![![37, 45, 1, 4, 5, 39, 5, 1, 1, 4, 36, 0, 36, 34], ![45, 61, 1, 4, 21, 53, 45, 31, 21, 21, 60, 12, 36, 44], ![1, 1, 3, 7, 7, 19, 1, 11, 1, 0, 7, 0, 0, 10], ![4, 4, 7, 6, 7, 7, 4, 7, 0, 4, 14, 0, 0, 10], ![5, 21, 7, 7, 23, 19, 5, 19, 19, 21, 31, 0, 0, 7], ![39, 53, 19, 7, 19, 51, 1, 19, 19, 18, 50, 0, 34, 34], ![5, 45, 1, 4, 5, 1, 13, 11, 1, 4, 12, 12, 0, 10], ![1, 31, 11, 7, 19, 19, 11, 27, 19, 18, 31, 10, 0, 10], ![1, 21, 1, 0, 19, 19, 1, 19, 17, 21, 18, 0, 0, 0], ![4, 21, 0, 4, 21, 18, 4, 18, 21, 20, 52, 0, 0, 0], ![36, 60, 7, 14, 31, 50, 12, 31, 18, 52, 62, 10, 34, 46], ![0, 12, 0, 0, 0, 0, 12, 10, 0, 0, 10, 8, 0, 10], ![36, 36, 0, 0, 0, 34, 0, 0, 0, 0, 34, 0, 32, 34], ![34, 44, 10, 10, 7, 34, 10, 10, 0, 0, 46, 10, 34, 42]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2144543564 : Nat) + (1703612203 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_7312

theorem PEqualNP.Outside.L_lib_7312 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2144543564 : Nat) + (1703612203 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_7312.certificate
