import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7148
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((296702746 : Nat) + (1050386420 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 15 → Nat := ![14, 4, 34, 37, 47, 58, 52, 61, 28, 40, 1, 18, 21, 49, 55]
private def off : Fin 15 → Fin 15 → Nat := ![![14, 6, 2, 5, 15, 10, 6, 13, 30, 10, 0, 2, 5, 0, 6], ![6, 4, 0, 5, 5, 0, 20, 5, 20, 0, 0, 0, 5, 0, 5], ![2, 0, 34, 32, 35, 50, 32, 32, 0, 32, 0, 2, 0, 32, 35], ![5, 5, 32, 37, 45, 32, 53, 45, 5, 32, 5, 0, 5, 33, 53], ![15, 5, 35, 45, 47, 46, 45, 45, 13, 45, 5, 2, 5, 33, 63], ![10, 0, 50, 32, 46, 58, 50, 56, 26, 56, 0, 26, 20, 50, 50], ![6, 20, 32, 53, 45, 50, 52, 53, 20, 32, 0, 20, 20, 53, 53], ![13, 5, 32, 45, 45, 56, 53, 61, 29, 45, 5, 20, 29, 53, 53], ![30, 20, 0, 5, 13, 26, 20, 29, 28, 56, 0, 20, 20, 20, 20], ![10, 0, 32, 32, 45, 56, 32, 45, 56, 40, 0, 0, 0, 32, 32], ![0, 0, 0, 5, 5, 0, 0, 5, 0, 0, 1, 0, 5, 33, 5], ![2, 0, 2, 0, 2, 26, 20, 20, 20, 0, 0, 18, 20, 50, 22], ![5, 5, 0, 5, 5, 20, 20, 29, 20, 0, 5, 20, 21, 53, 53], ![0, 0, 32, 33, 33, 50, 53, 53, 20, 32, 33, 50, 53, 49, 53], ![6, 5, 35, 53, 63, 50, 53, 53, 20, 32, 5, 22, 53, 53, 55]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((296702746 : Nat) + (1050386420 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_7148

theorem PEqualNP.Outside.L_lib_7148 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((296702746 : Nat) + (1050386420 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_7148.certificate
