import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6946
private abbrev code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private abbrev lit (x : Fin 6 → Bool) := Nat.testBit ((3528558633 : Nat) + (3980341880 : Nat) * 4294967296) (code x) = true
private abbrev fits (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)
private def bits (a : Nat) (i : Fin 6) := a.testBit i.val
private def one : Fin 14 → Nat := ![25, 0, 5, 38, 41, 44, 3, 15, 61, 22, 52, 56, 51, 62]
private def off : Fin 14 → Fin 14 → Nat := ![![25, 1, 1, 1, 9, 8, 1, 9, 29, 17, 17, 24, 17, 24], ![1, 0, 1, 2, 1, 4, 1, 1, 1, 2, 4, 8, 1, 2], ![1, 1, 5, 4, 1, 4, 1, 7, 13, 4, 4, 1, 1, 4], ![1, 2, 4, 38, 32, 46, 2, 6, 39, 6, 54, 32, 34, 46], ![9, 1, 1, 32, 41, 40, 1, 9, 57, 1, 32, 40, 33, 40], ![8, 4, 4, 46, 40, 44, 1, 12, 60, 4, 60, 40, 32, 46], ![1, 1, 1, 2, 1, 1, 3, 7, 1, 2, 1, 1, 19, 2], ![9, 1, 7, 6, 9, 12, 7, 15, 13, 6, 4, 8, 7, 14], ![29, 1, 13, 39, 57, 60, 1, 13, 61, 21, 60, 57, 55, 60], ![17, 2, 4, 6, 1, 4, 2, 6, 21, 22, 54, 18, 18, 54], ![17, 4, 4, 54, 32, 60, 1, 4, 60, 54, 52, 60, 54, 54], ![24, 8, 1, 32, 40, 40, 1, 8, 57, 18, 60, 56, 57, 60], ![17, 1, 1, 34, 33, 32, 19, 7, 55, 18, 54, 57, 51, 54], ![24, 2, 4, 46, 40, 46, 2, 14, 60, 54, 54, 60, 54, 62]]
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
theorem certificate : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3528558633 : Nat) + (3980341880 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  rintro ⟨C, hsize, hC⟩
  have h := bound C hC
  omega
end PEqualNP.Outside.L_lib_6946

theorem PEqualNP.Outside.L_lib_6946 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3528558633 : Nat) + (3980341880 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  exact PEqualNP.Outside.L_lib_6946.certificate
