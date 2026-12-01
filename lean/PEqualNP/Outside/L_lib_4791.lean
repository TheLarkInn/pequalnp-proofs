import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4791

def coeff (p : Fin 6 → Bool) : ZMod 4 :=
  let n := ∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0
  if n = 4 ∨ n = 8 then 1 else if n = 12 then -1 else 0

end PEqualNP.Outside.L_lib_4791

set_option maxRecDepth 8192 in
theorem PEqualNP.Outside.L_lib_4791 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 6, 9, 10, 11, 14, 49, 52, 53, 54, 57, 60, 61, 62, 63} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  extract_lets bit InHull hull rel
  intro h
  let x : Fin 6 → Bool := fun _ => false
  have hx : x ∉ rel := by
    intro hm
    have bad := (Finset.mem_filter.mp hm).2
    revert bad
    decide +kernel
  apply hx
  rw [h]
  apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr
  refine ⟨Finset.mem_univ _, L_lib_4791.coeff, ?_, ?_⟩ <;> decide +kernel
