import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6486
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((716807120 : Nat) + (3601438195 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![57, 29, 20, 48, 33, 42, 12, 60, 9, 6, 15, 63, 53, 19]
private def off : Fin 14 → Fin 14 → Nat := ![![57, 61, 17, 49, 41, 41, 13, 56, 41, 0, 13, 59, 49, 17], ![61, 29, 28, 17, 1, 10, 13, 28, 13, 5, 13, 31, 61, 17], ![17, 28, 20, 52, 0, 0, 28, 28, 0, 22, 5, 22, 52, 17], ![49, 17, 52, 48, 49, 34, 0, 52, 0, 0, 0, 49, 49, 17], ![41, 1, 0, 49, 33, 34, 0, 41, 1, 0, 1, 35, 49, 1], ![41, 10, 0, 34, 34, 42, 10, 46, 10, 2, 10, 43, 34, 2], ![13, 13, 28, 0, 0, 10, 12, 28, 13, 14, 13, 13, 5, 0], ![56, 28, 28, 52, 41, 46, 28, 60, 13, 14, 13, 61, 52, 17], ![41, 13, 0, 0, 1, 10, 13, 13, 9, 0, 13, 13, 1, 1], ![0, 5, 22, 0, 0, 2, 14, 14, 0, 6, 14, 14, 5, 2], ![13, 13, 5, 0, 1, 10, 13, 13, 13, 14, 15, 31, 5, 3], ![59, 31, 22, 49, 35, 43, 13, 61, 13, 14, 31, 63, 61, 31], ![49, 61, 52, 49, 49, 34, 5, 52, 1, 5, 5, 61, 53, 17], ![17, 17, 17, 17, 1, 2, 0, 17, 1, 2, 3, 31, 17, 19]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((716807120 : Nat) + (3601438195 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6486

theorem PEqualNP.Outside.L_lib_6486 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((716807120 : Nat) + (3601438195 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6486.certificate
