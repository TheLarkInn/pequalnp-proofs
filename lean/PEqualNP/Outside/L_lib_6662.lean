import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6662
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((202616669 : Nat) + (2007865407 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![17, 20, 6, 44, 53, 57, 62, 8, 13, 26, 47, 3, 33, 48, 51]
private def off : Fin 15 → Fin 15 → Nat := ![![17, 21, 1, 1, 21, 25, 18, 1, 1, 18, 1, 1, 1, 49, 19], ![21, 20, 22, 12, 21, 21, 22, 12, 5, 18, 5, 1, 1, 52, 18], ![1, 22, 6, 12, 5, 1, 14, 12, 5, 14, 7, 7, 1, 18, 7], ![1, 12, 12, 44, 45, 40, 46, 12, 12, 12, 45, 1, 40, 40, 38], ![21, 21, 5, 45, 53, 49, 52, 1, 5, 18, 39, 1, 49, 49, 49], ![25, 21, 1, 40, 49, 57, 59, 24, 25, 24, 41, 1, 41, 49, 49], ![18, 22, 14, 46, 52, 59, 62, 12, 12, 30, 46, 7, 38, 52, 54], ![1, 12, 12, 12, 1, 24, 12, 8, 12, 24, 12, 1, 1, 24, 1], ![1, 5, 5, 12, 5, 25, 12, 12, 13, 12, 45, 1, 1, 1, 1], ![18, 18, 14, 12, 18, 24, 30, 24, 12, 26, 14, 18, 1, 18, 18], ![1, 5, 7, 45, 39, 41, 46, 12, 45, 14, 47, 7, 39, 38, 39], ![1, 1, 7, 1, 1, 1, 7, 1, 1, 18, 7, 3, 1, 1, 19], ![1, 1, 1, 40, 49, 41, 38, 1, 1, 1, 39, 1, 33, 49, 49], ![49, 52, 18, 40, 49, 49, 52, 24, 1, 18, 38, 1, 49, 48, 49], ![19, 18, 7, 38, 49, 49, 54, 1, 1, 18, 39, 19, 49, 49, 51]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((202616669 : Nat) + (2007865407 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6662

theorem PEqualNP.Outside.L_lib_6662 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((202616669 : Nat) + (2007865407 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6662.certificate
