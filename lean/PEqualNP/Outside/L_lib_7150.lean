import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7150
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((1528631661 : Nat) + (2773915918 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![5, 6, 30, 49, 61, 47, 25, 19, 35, 0, 20, 54, 58, 12]
private def off : Fin 14 → Fin 14 → Nat := ![![5, 4, 4, 1, 13, 7, 1, 1, 1, 1, 4, 4, 1, 4], ![4, 6, 14, 1, 4, 7, 1, 7, 7, 4, 4, 22, 10, 4], ![4, 14, 30, 17, 29, 14, 26, 22, 7, 4, 22, 22, 26, 14], ![1, 1, 17, 49, 53, 37, 17, 17, 51, 1, 17, 48, 48, 1], ![13, 4, 29, 53, 61, 45, 29, 17, 37, 1, 21, 53, 57, 13], ![7, 7, 14, 37, 45, 47, 9, 7, 39, 1, 4, 38, 42, 13], ![1, 1, 26, 17, 29, 9, 25, 17, 1, 1, 17, 17, 26, 9], ![1, 7, 22, 17, 17, 7, 17, 19, 51, 1, 17, 22, 26, 1], ![1, 7, 7, 51, 37, 39, 1, 51, 35, 1, 1, 38, 42, 1], ![1, 4, 4, 1, 1, 1, 1, 1, 1, 0, 4, 4, 10, 4], ![4, 4, 22, 17, 21, 4, 17, 17, 1, 4, 20, 22, 22, 4], ![4, 22, 22, 48, 53, 38, 17, 22, 38, 4, 22, 54, 62, 4], ![1, 10, 26, 48, 57, 42, 26, 26, 42, 10, 22, 62, 58, 10], ![4, 4, 14, 1, 13, 13, 9, 1, 1, 4, 4, 4, 10, 12]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1528631661 : Nat) + (2773915918 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_7150

theorem PEqualNP.Outside.L_lib_7150 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1528631661 : Nat) + (2773915918 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_7150.certificate
