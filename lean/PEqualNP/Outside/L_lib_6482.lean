import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6482
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((1719169721 : Nat) + (3478023285 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![7, 19, 45, 9, 12, 21, 0, 49, 56, 43, 63, 26, 22, 34]
private def off : Fin 14 → Fin 14 → Nat := ![![7, 23, 15, 1, 6, 23, 1, 1, 1, 11, 15, 2, 6, 2], ![23, 19, 1, 1, 1, 17, 1, 17, 16, 11, 23, 18, 18, 2], ![15, 1, 45, 41, 44, 53, 1, 33, 40, 41, 47, 8, 6, 33], ![1, 1, 41, 9, 8, 1, 1, 1, 8, 11, 11, 8, 1, 1], ![6, 1, 44, 8, 12, 28, 8, 1, 8, 8, 15, 8, 6, 2], ![23, 17, 53, 1, 28, 21, 1, 17, 16, 1, 23, 16, 23, 1], ![1, 1, 1, 1, 8, 1, 0, 1, 8, 1, 1, 2, 2, 2], ![1, 17, 33, 1, 1, 17, 1, 49, 48, 33, 53, 16, 16, 33], ![1, 16, 40, 8, 8, 16, 8, 48, 56, 40, 60, 24, 16, 40], ![11, 11, 41, 11, 8, 1, 1, 33, 40, 43, 47, 10, 2, 35], ![15, 23, 47, 11, 15, 23, 1, 53, 60, 47, 63, 27, 23, 35], ![2, 18, 8, 8, 8, 16, 2, 16, 24, 10, 27, 26, 18, 2], ![6, 18, 6, 1, 6, 23, 2, 16, 16, 2, 23, 18, 22, 2], ![2, 2, 33, 1, 2, 1, 2, 33, 40, 35, 35, 2, 2, 34]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1719169721 : Nat) + (3478023285 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6482

theorem PEqualNP.Outside.L_lib_6482 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1719169721 : Nat) + (3478023285 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6482.certificate
