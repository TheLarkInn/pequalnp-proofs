import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25104

open PEqualNP.UniformTemplate

theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2
          simp at hp
          simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

theorem maskOf_congr (N : Nat) (p q : Nat → Bool) (h : ∀ t, t < N → p t = q t) :
    maskOf N p = maskOf N q := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_maskOf, testBit_maskOf]
  by_cases ht : t < N
  · rw [h t ht]
  · simp [ht]

theorem maskOf_and (N : Nat) (p q : Nat → Bool) :
    maskOf N p &&& maskOf N q = maskOf N (fun t => p t && q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  generalize q t = c
  cases a <;> cases b <;> cases c <;> rfl

theorem maskOf_or (N : Nat) (p q : Nat → Bool) :
    maskOf N p ||| maskOf N q = maskOf N (fun t => p t || q t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_or, testBit_maskOf, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  generalize q t = c
  cases a <;> cases b <;> cases c <;> rfl

theorem maskOf_not (N : Nat) (p : Nat → Bool) :
    (2 ^ N - 1) ^^^ maskOf N p = maskOf N (fun t => !p t) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_maskOf, testBit_maskOf]
  generalize decide (t < N) = a
  generalize p t = b
  cases a <;> cases b <;> rfl

theorem maskOf_full (N : Nat) (p : Nat → Bool) :
    (maskOf N p == 2 ^ N - 1) = true ↔ ∀ t, t < N → p t = true := by
  rw [beq_iff_eq]
  constructor
  · intro h t ht
    have h1 : (maskOf N p).testBit t = (2 ^ N - 1).testBit t := by rw [h]
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one] at h1
    simpa [ht] using h1
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_maskOf, Nat.testBit_two_pow_sub_one]
    by_cases ht : t < N
    · simp [ht, h t ht]
    · simp [ht]


theorem any_range_congr (n : Nat) (f g : Nat → Bool) (h : ∀ v, v < n → f v = g v) :
    (List.range n).any f = (List.range n).any g := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [← h v (List.mem_range.mp hv)]; exact hf⟩
  · rintro ⟨v, hv, hf⟩
    exact ⟨v, hv, by rw [h v (List.mem_range.mp hv)]; exact hf⟩

def M (n : Nat) (Q : Nat → Nat → Nat → Bool) : Nat :=
  maskOf (n ^ 3) (fun t => Q (dig n t 1) (dig n t 2) (dig n t 3))

def enc (n a b c : Nat) : Nat := a + n * (b + n * c)

theorem dig_1 (n t : Nat) : dig n t 1 = t % n := by simp [dig]

theorem dig_2 (n t : Nat) : dig n t 2 = t / n % n := by simp [dig]

theorem dig_3 (n t : Nat) : dig n t 3 = t / n / n % n := by
  simp [dig, Nat.div_div_eq_div_mul, pow_two]

theorem dig_lt (n t a : Nat) (hn : 0 < n) : dig n t a < n := Nat.mod_lt _ hn

theorem enc_div (n a X : Nat) (ha : a < n) : (a + n * X) / n = X := by
  have hn : 0 < n := by omega
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem enc_d1 (n a b c : Nat) (ha : a < n) : dig n (enc n a b c) 1 = a := by
  rw [dig_1]
  unfold enc
  rw [Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ha

theorem enc_d2 (n a b c : Nat) (ha : a < n) (hb : b < n) : dig n (enc n a b c) 2 = b := by
  rw [dig_2]
  unfold enc
  rw [enc_div n a _ ha, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hb

theorem enc_d3 (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n) : dig n (enc n a b c) 3 = c := by
  rw [dig_3]
  unfold enc
  rw [enc_div n a _ ha, enc_div n b _ hb]
  exact Nat.mod_eq_of_lt hc

theorem enc_lt (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n) : enc n a b c < n ^ 3 := by
  unfold enc
  have h1 : b + n * c + 1 ≤ n * n := by nlinarith
  have h2 := Nat.mul_le_mul_left n h1
  have h3 : n ^ 3 = n * (n * n) := by ring
  rw [h3]
  nlinarith

theorem enc_surj (n t : Nat) (ht : t < n ^ 3) :
    t = enc n (dig n t 1) (dig n t 2) (dig n t 3) := by
  rw [dig_1, dig_2, dig_3]
  unfold enc
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at ht
    · exact h
  have h3 : t / n / n < n := by
    rw [Nat.div_div_eq_div_mul]
    apply Nat.div_lt_of_lt_mul
    calc t < n ^ 3 := ht
      _ = n * n * n := by ring
  rw [Nat.mod_eq_of_lt h3]
  have e1 := Nat.mod_add_div t n
  have e2 := Nat.mod_add_div (t / n) n
  rw [e2]
  exact e1.symm

theorem setDig_1 (n a b c v : Nat) (ha : a < n) : setDig n (enc n a b c) 1 v = enc n v b c := by
  unfold setDig
  rw [enc_d1 n a b c ha]
  unfold enc
  simp only [Nat.sub_self, pow_zero, Nat.mul_one]
  omega

theorem setDig_2 (n a b c v : Nat) (ha : a < n) (hb : b < n) : setDig n (enc n a b c) 2 v = enc n a v c := by
  unfold setDig
  rw [enc_d2 n a b c ha hb]
  unfold enc
  simp only [show 2 - 1 = 1 from rfl, pow_one]
  have e : a + n * (b + n * c) = (a + n * (n * c)) + b * n := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem setDig_3 (n a b c v : Nat) (ha : a < n) (hb : b < n) (hc : c < n) :
    setDig n (enc n a b c) 3 v = enc n a b v := by
  unfold setDig
  rw [enc_d3 n a b c ha hb hc]
  unfold enc
  simp only [show 3 - 1 = 2 from rfl]
  have e : a + n * (b + n * c) = (a + n * b) + c * n ^ 2 := by ring
  rw [e, Nat.add_sub_cancel]
  ring

theorem pos_of_lt (n t : Nat) (ht : t < n ^ 3) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp at ht
  · exact h

theorem M_and (n : Nat) (Q1 Q2 : Nat → Nat → Nat → Bool) :
    M n Q1 &&& M n Q2 = M n (fun x y z => Q1 x y z && Q2 x y z) := maskOf_and _ _ _

theorem M_or (n : Nat) (Q1 Q2 : Nat → Nat → Nat → Bool) :
    M n Q1 ||| M n Q2 = M n (fun x y z => Q1 x y z || Q2 x y z) := maskOf_or _ _ _

theorem M_not (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    (2 ^ (n ^ 3) - 1) ^^^ M n Q = M n (fun x y z => !Q x y z) := maskOf_not _ _

theorem M_ex1 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (M n Q) (setDig n t 1 v)) =
    M n (fun _ y z => (List.range n).any fun v => Q v y z) := by
  unfold M
  apply maskOf_congr
  intro t ht
  have hn := pos_of_lt n t ht
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ : ∃ a b c, a < n ∧ b < n ∧ c < n ∧ t = enc n a b c :=
    ⟨_, _, _, dig_lt _ _ _ hn, dig_lt _ _ _ hn, dig_lt _ _ _ hn, enc_surj n t ht⟩
  dsimp only
  rw [enc_d2 n a b c ha hb, enc_d3 n a b c ha hb hc]
  apply any_range_congr
  intro v hv
  rw [setDig_1 n a b c v ha, testBit_maskOf, enc_d1 n v b c hv, enc_d2 n v b c hv hb,
    enc_d3 n v b c hv hb hc]
  simp [enc_lt n v b c hv hb hc]

theorem M_ex2 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (M n Q) (setDig n t 2 v)) =
    M n (fun x _ z => (List.range n).any fun v => Q x v z) := by
  unfold M
  apply maskOf_congr
  intro t ht
  have hn := pos_of_lt n t ht
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ : ∃ a b c, a < n ∧ b < n ∧ c < n ∧ t = enc n a b c :=
    ⟨_, _, _, dig_lt _ _ _ hn, dig_lt _ _ _ hn, dig_lt _ _ _ hn, enc_surj n t ht⟩
  dsimp only
  rw [enc_d1 n a b c ha, enc_d3 n a b c ha hb hc]
  apply any_range_congr
  intro v hv
  rw [setDig_2 n a b c v ha hb, testBit_maskOf, enc_d1 n a v c ha, enc_d2 n a v c ha hv,
    enc_d3 n a v c ha hv hc]
  simp [enc_lt n a v c ha hv hc]

theorem M_ex3 (n : Nat) (Q : Nat → Nat → Nat → Bool) :
    maskOf (n ^ 3) (fun t => (List.range n).any fun v => Nat.testBit (M n Q) (setDig n t 3 v)) =
    M n (fun x y _ => (List.range n).any fun v => Q x y v) := by
  unfold M
  apply maskOf_congr
  intro t ht
  have hn := pos_of_lt n t ht
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ : ∃ a b c, a < n ∧ b < n ∧ c < n ∧ t = enc n a b c :=
    ⟨_, _, _, dig_lt _ _ _ hn, dig_lt _ _ _ hn, dig_lt _ _ _ hn, enc_surj n t ht⟩
  dsimp only
  rw [enc_d1 n a b c ha, enc_d2 n a b c ha hb]
  apply any_range_congr
  intro v hv
  rw [setDig_3 n a b c v ha hb hc, testBit_maskOf, enc_d1 n a b v ha, enc_d2 n a b v ha hb,
    enc_d3 n a b v ha hb hv]
  simp [enc_lt n a b v ha hb hv]

def rules : List Rule :=
  [.E 1 2, .eq 3 1, .eq 3 2, .E 3 1, .E 3 2, .or 2 3, .or 4 6, .or 5 7,
   .not 8, .ex 3 9, .not 10, .and 1 11, .ex 2 12, .ex 1 13]

def seen (m a b v : Nat) : Bool :=
  adj m v b || (adj m v a || ((v == a) || (v == b)))

def result (n m : Nat) : Bool :=
  (List.range n).any fun a => (List.range n).any fun b =>
    adj m a b && !(List.range n).any (fun v => !seen m a b v)

def project (n a w : Nat) := maskOf (n ^ 3) fun t =>
  (List.range n).any fun v => w.testBit (setDig n t a v)

theorem lastRow (n m : Nat) (s : List Nat) :
    getRel (UniformTemplate.round n 3 m rules s) 14 = M n (fun _ _ _ => result n m) := by
  let e := M n (fun a b _ => adj m a b)
  let eq1 := M n (fun a _ v => v == a)
  let eq2 := M n (fun _ b v => v == b)
  let e1 := M n (fun a _ v => adj m v a)
  let e2 := M n (fun _ b v => adj m v b)
  let full := 2 ^ (n ^ 3) - 1
  change project n 1 (project n 2 (e &&& (full ^^^ project n 3
    (full ^^^ (e2 ||| (e1 ||| (eq1 ||| eq2))))))) = _
  dsimp only [project, e, eq1, eq2, e1, e2, full]
  rw [M_or, M_or, M_or, M_not, M_ex3, M_not, M_and, M_ex2, M_ex1]
  rfl

theorem settled (n m k : Nat) (s : List Nat) :
    iter n 3 m rules (k+1) s = UniformTemplate.round n 3 m rules [] := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih _

theorem adj_swap (m u v : Nat) : adj m u v = adj m v u := by
  simp [adj, pairIdx, min_comm, max_comm, bne_comm]

end PEqualNP.Outside.L_lib_25104

open PEqualNP.Outside.L_lib_25104 PEqualNP.UniformTemplate

theorem PEqualNP.Outside.L_lib_25104 : (∀ n m : ℕ, 1 ≤ n →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.E 1 2, PEqualNP.UniformTemplate.Rule.eq 3 1, PEqualNP.UniformTemplate.Rule.eq 3 2, PEqualNP.UniformTemplate.Rule.E 3 1, PEqualNP.UniformTemplate.Rule.E 3 2, PEqualNP.UniformTemplate.Rule.or 2 3, PEqualNP.UniformTemplate.Rule.or 4 6, PEqualNP.UniformTemplate.Rule.or 5 7, PEqualNP.UniformTemplate.Rule.not 8, PEqualNP.UniformTemplate.Rule.ex 3 9, PEqualNP.UniformTemplate.Rule.not 10, PEqualNP.UniformTemplate.Rule.and 1 11, PEqualNP.UniformTemplate.Rule.ex 2 12, PEqualNP.UniformTemplate.Rule.ex 1 13]
  PEqualNP.UniformTemplate.WellFormed 3 false T = true ∧
  (PEqualNP.UniformTemplate.answer n 3 m T = true ↔
    (∃ a b : ℕ, a < n ∧ b < n ∧ PEqualNP.UniformTemplate.adj m a b = true ∧
      ∀ v : ℕ, v < n → v ≠ a → v ≠ b → (PEqualNP.UniformTemplate.adj m a v = true ∨ PEqualNP.UniformTemplate.adj m b v = true)))) := by
  intro n m hn
  constructor
  · decide +kernel
  change answer n 3 m rules = true ↔ _
  unfold answer
  have hc : rules.length * n ^ 3 = (rules.length * n ^ 3 - 1) + 1 := by
    have hl : rules.length = 14 := rfl
    rw [hl]
    have : 0 < n ^ 3 := by positivity
    omega
  rw [hc, settled]
  change (getRel _ 14 == _) = true ↔ _
  rw [lastRow, M, maskOf_full]
  have hsem : ∀ a b, (!(List.range n).any (fun v => !seen m a b v)) = true ↔
      ∀ v, v < n → v ≠ a → v ≠ b → adj m a v = true ∨ adj m b v = true := by
    intro a b
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, seen,
      adj_swap m _ b, adj_swap m _ a]
    grind
  simp only [result, List.any_eq_true, List.mem_range, Bool.and_eq_true, hsem]
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, he, hv⟩ := h 0 (by positivity)
    exact ⟨a, b, ha, hb, he, hv⟩
  · rintro ⟨a, b, ha, hb, he, hv⟩ _ _
    exact ⟨a, ha, b, hb, he, hv⟩
