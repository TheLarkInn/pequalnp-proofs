import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6968
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((3483073417 : Nat) + (323360311 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![20, 42, 50, 14, 13, 0, 37, 44, 56, 41, 17, 11, 7, 26]
private def off : Fin 14 → Fin 14 → Nat := ![![20, 2, 18, 4, 4, 4, 4, 4, 28, 1, 21, 1, 4, 18], ![2, 42, 58, 10, 10, 2, 35, 40, 40, 40, 1, 10, 2, 10], ![18, 58, 50, 2, 1, 2, 35, 38, 48, 35, 18, 2, 2, 18], ![4, 10, 2, 14, 15, 2, 4, 46, 10, 10, 1, 10, 6, 10], ![4, 10, 1, 15, 13, 1, 5, 45, 28, 45, 1, 15, 5, 10], ![4, 2, 2, 2, 1, 0, 1, 4, 40, 1, 1, 1, 1, 2], ![4, 35, 35, 4, 5, 1, 37, 45, 40, 45, 1, 1, 5, 1], ![4, 40, 38, 46, 45, 4, 45, 44, 40, 40, 1, 10, 4, 10], ![28, 40, 48, 10, 28, 40, 40, 40, 56, 40, 48, 10, 1, 58], ![1, 40, 35, 10, 45, 1, 45, 40, 40, 41, 1, 43, 1, 10], ![21, 1, 18, 1, 1, 1, 1, 1, 48, 1, 17, 1, 1, 18], ![1, 10, 2, 10, 15, 1, 1, 10, 10, 43, 1, 11, 15, 10], ![4, 2, 2, 6, 5, 1, 5, 4, 1, 1, 1, 15, 7, 2], ![18, 10, 18, 10, 10, 2, 1, 10, 58, 10, 18, 10, 2, 26]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3483073417 : Nat) + (323360311 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6968

theorem PEqualNP.Outside.L_lib_6968 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3483073417 : Nat) + (323360311 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6968.certificate
