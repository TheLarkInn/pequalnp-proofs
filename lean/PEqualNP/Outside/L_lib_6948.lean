import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6948
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((3667555483 : Nat) + (2854164014 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![13, 44, 37, 0, 42, 14, 20, 41, 48, 61, 7, 31, 25, 35]
private def off : Fin 14 → Fin 14 → Nat := ![![13, 45, 5, 5, 8, 15, 5, 9, 5, 29, 5, 15, 9, 5], ![45, 44, 36, 8, 40, 46, 36, 40, 32, 45, 5, 15, 8, 32], ![5, 36, 37, 5, 32, 5, 5, 45, 32, 45, 5, 5, 5, 39], ![5, 8, 5, 0, 2, 2, 16, 8, 16, 5, 2, 2, 8, 2], ![8, 40, 32, 2, 42, 46, 2, 40, 32, 40, 2, 11, 8, 43], ![15, 46, 5, 2, 46, 14, 6, 8, 2, 15, 6, 15, 8, 2], ![5, 36, 5, 16, 2, 6, 20, 5, 16, 21, 5, 21, 16, 2], ![9, 40, 45, 8, 40, 8, 5, 41, 32, 45, 5, 9, 9, 43], ![5, 32, 32, 16, 32, 2, 16, 32, 48, 53, 2, 16, 16, 32], ![29, 45, 45, 5, 40, 15, 21, 45, 53, 61, 5, 29, 29, 39], ![5, 5, 5, 2, 2, 6, 5, 5, 2, 5, 7, 15, 5, 39], ![15, 15, 5, 2, 11, 15, 21, 9, 16, 29, 15, 31, 29, 11], ![9, 8, 5, 8, 8, 8, 16, 9, 16, 29, 5, 29, 25, 9], ![5, 32, 39, 2, 43, 2, 2, 43, 32, 39, 39, 11, 9, 35]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3667555483 : Nat) + (2854164014 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6948

theorem PEqualNP.Outside.L_lib_6948 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3667555483 : Nat) + (2854164014 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6948.certificate
