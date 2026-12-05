import PEqualNP.Defs

open PEqualNP.UniformTemplate

namespace PEqualNP.Outside.L_lib_24886

def rules : List Rule :=
  [.eq 1 1, .prev 1, .not 2, .E 1 2, .prev 9, .not 5, .and 3 4, .and 2 6, .or 7 8]

private theorem maskBit (N t : Nat) (p : Nat → Bool) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    split <;> rename_i hp
    · rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      rcases Nat.lt_trichotomy t N with h | h | h
      · simp [h, Nat.ne_of_gt h, Nat.lt_succ_of_lt h]
      · subst t; simp [hp]
      · simp [Nat.not_lt_of_gt h, Nat.ne_of_lt h, Nat.not_lt_of_ge h]
    · rw [ih]
      by_cases h : t = N
      · subst t; simp_all
      · have e : t < N + 1 ↔ t < N := by omega
        simp [e]

private theorem firstBit (n m t : Nat) (s : List Nat) (ht : t < n ^ 2) :
    (getRel (round n 2 m rules s) 1).testBit t = true := by
  change (maskOf (n ^ 2) (fun u => dig n u 1 == dig n u 1)).testBit t = true
  simp [maskBit, ht]

private theorem lastBit (n m t : Nat) (s : List Nat) (ht : t < n ^ 2) :
    (getRel (round n 2 m rules s) 9).testBit t =
      (if (getRel s 1).testBit t then !(getRel s 9).testBit t
       else adj m (dig n t 1) (dig n t 2)) := by
  let allBits := 2 ^ (n ^ 2) - 1
  let edges := maskOf (n ^ 2) (fun u => adj m (dig n u 1) (dig n u 2))
  change ((((allBits ^^^ getRel s 1) &&& edges) |||
    (getRel s 1 &&& (allBits ^^^ getRel s 9))).testBit t) = _
  cases h : (getRel s 1).testBit t <;>
    simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, allBits, edges,
      Nat.testBit_two_pow_sub_one, maskBit, ht, h]

private theorem step (n m k : Nat) (s : List Nat) :
    iter n 2 m rules (k+1) s = round n 2 m rules (iter n 2 m rules k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (round n 2 m rules s)

end PEqualNP.Outside.L_lib_24886

open PEqualNP.Outside.L_lib_24886

theorem PEqualNP.Outside.L_lib_24886 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.not 2, PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.prev 9, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 3 4, PEqualNP.UniformTemplate.Rule.and 2 6, PEqualNP.UniformTemplate.Rule.or 7 8]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 2 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 9) t = true ↔ (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n t 1) (PEqualNP.UniformTemplate.dig n t 2) = true ↔ k % 2 = 1))) := by
  intro n m k _ hk
  cases k with
  | zero => omega
  | succ k =>
    dsimp only
    intro t ht
    let init := rules.map fun _ => 0
    change (getRel (iter n 2 m rules (k+1) init) 9).testBit t = true ↔ _
    induction k with
    | zero =>
      rw [step, lastBit _ _ _ _ ht]
      change (if (0 : Nat).testBit t then !((0 : Nat).testBit t) else _) = true ↔ _
      simp
    | succ k ih =>
      have prev := ih (by omega)
      rw [step, lastBit _ _ _ _ ht]
      have flag : (getRel (iter n 2 m rules (k+1) init) 1).testBit t = true := by
        rw [step, firstBit _ _ _ _ ht]
      rw [flag]
      cases h : (getRel (iter n 2 m rules (k+1) init) 9).testBit t <;>
        cases e : adj m (dig n t 1) (dig n t 2) <;> simp [e, h] at prev ⊢ <;> omega
