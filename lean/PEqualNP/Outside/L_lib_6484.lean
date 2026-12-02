import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6484
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((2044290488 : Nat) + (2682602456 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![53, 63, 27, 10, 46, 36, 5, 29, 30, 35, 23, 60, 16, 50, 40]
private def off : Fin 15 → Fin 15 → Nat := ![![53, 61, 17, 0, 37, 37, 21, 21, 21, 33, 21, 52, 17, 49, 32], ![61, 63, 31, 11, 47, 37, 15, 31, 31, 43, 31, 61, 17, 51, 42], ![17, 31, 27, 11, 11, 0, 1, 25, 26, 11, 31, 25, 17, 18, 9], ![0, 11, 11, 10, 42, 0, 0, 9, 26, 2, 2, 12, 0, 2, 42], ![37, 47, 11, 42, 46, 44, 6, 12, 62, 34, 6, 44, 0, 34, 42], ![37, 37, 0, 0, 44, 36, 37, 12, 6, 32, 6, 44, 0, 32, 32], ![21, 15, 1, 0, 6, 37, 5, 21, 6, 1, 21, 12, 0, 0, 0], ![21, 31, 25, 9, 12, 12, 21, 29, 31, 1, 21, 61, 17, 17, 9], ![21, 31, 26, 26, 62, 6, 6, 31, 30, 2, 31, 62, 18, 18, 12], ![33, 43, 11, 2, 34, 32, 1, 1, 2, 35, 51, 32, 0, 34, 32], ![21, 31, 31, 2, 6, 6, 21, 21, 31, 51, 23, 21, 17, 18, 0], ![52, 61, 25, 12, 44, 44, 12, 61, 62, 32, 21, 60, 52, 52, 44], ![17, 17, 17, 0, 0, 0, 0, 17, 18, 0, 17, 52, 16, 18, 0], ![49, 51, 18, 2, 34, 32, 0, 17, 18, 34, 18, 52, 18, 50, 32], ![32, 42, 9, 42, 42, 32, 0, 9, 12, 32, 0, 44, 0, 32, 40]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2044290488 : Nat) + (2682602456 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6484

theorem PEqualNP.Outside.L_lib_6484 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2044290488 : Nat) + (2682602456 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6484.certificate
