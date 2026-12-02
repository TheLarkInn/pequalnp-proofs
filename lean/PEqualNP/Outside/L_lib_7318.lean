import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7318
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 17 → Nat := ![17, 18, 10, 57, 58, 9, 27, 24, 30, 7, 55, 20, 37, 44, 47, 35, 32]
private def off : Fin 17 → Fin 17 → Nat := ![![17, 16, 0, 25, 16, 1, 19, 16, 16, 1, 19, 16, 1, 0, 1, 1, 0], ![16, 18, 26, 16, 26, 0, 19, 16, 22, 3, 19, 16, 0, 0, 3, 3, 0], ![0, 26, 10, 8, 26, 8, 26, 8, 14, 3, 3, 0, 0, 8, 14, 3, 0], ![25, 16, 8, 57, 59, 25, 25, 25, 25, 1, 49, 16, 33, 40, 41, 33, 33], ![16, 26, 26, 59, 58, 8, 26, 26, 26, 3, 50, 16, 33, 40, 42, 42, 40], ![1, 0, 8, 25, 8, 9, 25, 8, 8, 1, 1, 0, 1, 8, 41, 1, 0], ![19, 19, 26, 25, 26, 25, 27, 25, 26, 3, 19, 16, 1, 8, 59, 3, 0], ![16, 16, 8, 25, 26, 8, 25, 24, 26, 0, 16, 16, 0, 8, 8, 0, 0], ![16, 22, 14, 25, 26, 8, 26, 26, 30, 6, 22, 22, 4, 12, 14, 3, 0], ![1, 3, 3, 1, 3, 1, 3, 0, 6, 7, 39, 4, 39, 4, 39, 3, 0], ![19, 19, 3, 49, 50, 1, 19, 16, 22, 39, 55, 22, 39, 38, 39, 39, 33], ![16, 16, 0, 16, 16, 0, 16, 16, 22, 4, 22, 20, 4, 4, 4, 0, 0], ![1, 0, 0, 33, 33, 1, 1, 0, 4, 39, 39, 4, 37, 45, 39, 33, 33], ![0, 0, 8, 40, 40, 8, 8, 8, 12, 4, 38, 4, 45, 44, 45, 33, 40], ![1, 3, 14, 41, 42, 41, 59, 8, 14, 39, 39, 4, 39, 45, 47, 39, 33], ![1, 3, 3, 33, 42, 1, 3, 0, 3, 3, 39, 0, 33, 33, 39, 35, 33], ![0, 0, 0, 33, 40, 0, 0, 0, 0, 0, 33, 0, 33, 40, 33, 33, 32]]
private theorem ones : ∀ i : Fin 17, lit (bits (one i)) := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem gaps : ∀ a b : Fin 17, a ≠ b →
    ¬ lit (bits (off a b)) ∧ ∀ i : Fin 6,
      bits (off a b) i = bits (one a) i ∨ bits (off a b) i = bits (one b) i := by
  decide +kernel
private theorem bound (C : Finset (Fin 6 → Fin 3))
    (hC : ∀ x : Fin 6 → Bool, lit x ↔ ∃ c ∈ C, fits c x) : 17 ≤ C.card := by
  classical
  have pick (i : Fin 17) : ∃ c : ↥C, fits c.val (bits (one i)) := by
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_7318

theorem PEqualNP.Outside.L_lib_7318 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 16 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4189499044 : Nat) + (397531197 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_7318.certificate
