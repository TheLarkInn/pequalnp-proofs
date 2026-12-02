import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6490
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((580902529 : Nat) + (2009484311 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![12, 20, 0, 36, 33, 9, 15, 43, 23, 17, 29, 34, 46, 54, 56]
private def off : Fin 15 → Fin 15 → Nat := ![![12, 4, 4, 4, 1, 8, 13, 8, 4, 1, 13, 2, 44, 4, 8], ![4, 20, 4, 4, 1, 1, 4, 1, 21, 21, 21, 2, 4, 22, 24], ![4, 4, 0, 4, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 8], ![4, 4, 4, 36, 37, 1, 4, 35, 4, 1, 4, 38, 38, 38, 40], ![1, 1, 1, 37, 33, 1, 1, 35, 1, 1, 1, 35, 35, 35, 40], ![8, 1, 1, 1, 1, 9, 13, 41, 1, 1, 13, 1, 8, 1, 8], ![13, 4, 1, 4, 1, 13, 15, 47, 31, 1, 13, 2, 47, 6, 8], ![8, 1, 1, 35, 35, 41, 47, 43, 3, 1, 13, 35, 47, 35, 40], ![4, 21, 1, 4, 1, 1, 31, 3, 23, 21, 21, 2, 6, 22, 21], ![1, 21, 1, 1, 1, 1, 1, 1, 21, 17, 21, 1, 1, 21, 24], ![13, 21, 1, 4, 1, 13, 13, 13, 21, 21, 29, 1, 13, 21, 24], ![2, 2, 2, 38, 35, 1, 2, 35, 2, 1, 1, 34, 38, 38, 40], ![44, 4, 2, 38, 35, 8, 47, 47, 6, 1, 13, 38, 46, 38, 40], ![4, 22, 2, 38, 35, 1, 6, 35, 22, 21, 21, 38, 38, 54, 48], ![8, 24, 8, 40, 40, 8, 8, 40, 21, 24, 24, 40, 40, 48, 56]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((580902529 : Nat) + (2009484311 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6490

theorem PEqualNP.Outside.L_lib_6490 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((580902529 : Nat) + (2009484311 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6490.certificate
