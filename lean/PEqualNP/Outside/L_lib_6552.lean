import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6552

def point (i : Fin 16) : Nat :=
  [3, 4, 9, 10, 15, 16, 21, 22, 27, 28, 33, 39, 40, 43, 50, 62][i.val]!

def bits (n : Nat) (k : Fin 6) : Bool := n.testBit k.val

def code (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def table : Nat := 3110852123 + 2016255395 * 4294967296

theorem onPoints : ∀ i : Fin 16, table.testBit (code (bits (point i))) = true := by
  decide +kernel

theorem decode : ∀ z : Fin 64, code (bits z.val) = z.val := by
  decide +kernel

theorem separated : ∀ i j : Fin 16, i ≠ j → ∃ z : Fin 64,
    table.testBit z.val = false ∧ ∀ k : Fin 6,
      bits z.val k = bits (point i) k ∨ bits z.val k = bits (point j) k := by
  decide +kernel

end PEqualNP.Outside.L_lib_6552

open PEqualNP.Outside.L_lib_6552 in
theorem PEqualNP.Outside.L_lib_6552 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3110852123 : Nat) + (2016255395 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  rintro ⟨cover, hcard, exactCover⟩
  choose c hc hmatch using fun i => (exactCover (bits (point i))).mp (onPoints i)
  have inj : Function.Injective c := by
    intro i j eq
    by_contra ne
    obtain ⟨z, off, mix⟩ := separated i j ne
    have on := (exactCover (bits z.val)).mpr ⟨c i, hc i, by
      intro k
      rcases mix k with h | h
      · rw [h]
        exact hmatch i k
      · rw [h, eq]
        exact hmatch j k⟩
    change table.testBit (code (bits z.val)) = true at on
    rw [decode z, off] at on
    contradiction
  have bound := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 16)))
    c (fun i _ => hc i) (fun _ _ _ _ h => inj h)
  simp at bound
  omega
