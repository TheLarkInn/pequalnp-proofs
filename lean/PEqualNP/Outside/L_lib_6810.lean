import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6810
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((2398069717 : Nat) + (844680454 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![33, 51, 13, 8, 4, 34, 16, 21, 26, 25, 31, 22, 52, 61, 43]
private def off : Fin 15 → Fin 15 → Nat := ![![33, 35, 1, 1, 1, 32, 1, 1, 1, 1, 1, 1, 32, 37, 35], ![35, 51, 1, 1, 1, 35, 48, 49, 50, 49, 55, 50, 48, 49, 35], ![1, 1, 13, 12, 5, 1, 1, 5, 10, 29, 29, 5, 5, 29, 11], ![1, 1, 12, 8, 12, 10, 24, 1, 10, 24, 10, 10, 12, 12, 10], ![1, 1, 5, 12, 4, 32, 20, 5, 10, 1, 5, 20, 20, 5, 1], ![32, 35, 1, 10, 32, 34, 32, 1, 10, 1, 3, 38, 32, 32, 35], ![1, 48, 1, 24, 20, 32, 16, 20, 24, 24, 20, 20, 20, 20, 1], ![1, 49, 5, 1, 5, 1, 20, 21, 20, 29, 29, 20, 20, 29, 1], ![1, 50, 10, 10, 10, 10, 24, 20, 26, 24, 30, 30, 20, 24, 10], ![1, 49, 29, 24, 1, 1, 24, 29, 24, 25, 29, 20, 20, 29, 11], ![1, 55, 29, 10, 5, 3, 20, 29, 30, 29, 31, 30, 20, 29, 11], ![1, 50, 5, 10, 20, 38, 20, 20, 30, 20, 30, 22, 20, 20, 3], ![32, 48, 5, 12, 20, 32, 20, 20, 20, 20, 20, 20, 52, 53, 32], ![37, 49, 29, 12, 5, 32, 20, 29, 24, 29, 29, 20, 53, 61, 41], ![35, 35, 11, 10, 1, 35, 1, 1, 10, 11, 11, 3, 32, 41, 43]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2398069717 : Nat) + (844680454 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6810

theorem PEqualNP.Outside.L_lib_6810 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2398069717 : Nat) + (844680454 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6810.certificate
