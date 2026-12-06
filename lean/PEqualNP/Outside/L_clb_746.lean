import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_746

private abbrev Bits (k : ℕ) := Fin k → Bool
private abbrev Row (n : ℕ) := Finset (Fin n)

private theorem coding (A : Type) [Fintype A] (k : ℕ) (h : Fintype.card A ≤ 2^k) :
    ∃ e : A → Bits k, Function.Injective e := by
  classical
  have h' : Fintype.card A ≤ Fintype.card (Bits k) := by simpa [Bits] using h
  let e := ((Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb h')).trans
    (Fintype.equivFin (Bits k)).symm.toEmbedding
  exact ⟨e, e.injective⟩

private def fits {n : ℕ} (T : Finset (Fin n × Bool)) (x : Row n) :=
  ∀ p ∈ T, (p.1 ∈ x ↔ p.2 = true)

private def checksum {n : ℕ} (x : Row n) : Fin (n+1) := x.sum Fin.castSucc

private noncomputable def reply {n : ℕ} (fallback : Fin n) (T : Finset (Fin n × Bool))
    (c : Fin (n+1)) (y : Row n) : Fin n := by
  classical
  let z := y.filter (fun j => (j,false) ∉ T)
  exact if h : ∃ j : Fin n, (j,true) ∈ T ∧ j ∉ y then h.choose
    else if h : ∃ j : Fin n, j.castSucc + checksum z = c then h.choose else fallback

private theorem correct {n l : ℕ} (fallback : Fin n) (T : Finset (Fin n × Bool))
    (x y : Row n) (ht : fits T x) (hx : x.card = l)
    (hy : ∀ s : Row n, s ⊆ y → s.card = l → ¬ fits T s)
    (hd : (x \ y).card = 1) :
    reply fallback T (checksum x) y ∈ x ∧ reply fallback T (checksum x) y ∉ y := by
  classical
  unfold reply
  dsimp only
  split
  next h => exact ⟨(ht _ h.choose_spec.1).2 rfl, h.choose_spec.2⟩
  next h =>
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hd
    have him : i ∈ x \ y := hi ▸ Finset.mem_singleton_self i
    obtain ⟨hix, hiy⟩ := Finset.mem_sdiff.mp him
    let z := x.erase i
    have sub : z ⊆ y := by
      intro a ha
      obtain ⟨hn, ham⟩ := Finset.mem_erase.mp ha
      by_contra hn'
      have hh := Finset.mem_sdiff.mpr ⟨ham, hn'⟩
      rw [hi, Finset.mem_singleton] at hh
      exact hn hh
    have hz : y.filter (fun j => (j,false) ∉ T) = z := by
      ext a
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hay, han⟩
        by_contra haz
        apply hy (insert a z) (Finset.insert_subset hay sub) (by
          rw [Finset.card_insert_of_notMem haz]
          dsimp [z]
          rw [Finset.card_erase_of_mem hix, ← hx]
          have := Finset.card_pos.mpr ⟨i,hix⟩
          omega)
        intro ⟨b,v⟩ hb
        cases v with
        | true =>
          have hbx := (ht _ hb).2 rfl
          have hby : b ∈ y := by
            by_contra hh
            exact h ⟨b,hb,hh⟩
          have hbi : b ≠ i := fun eq => hiy (eq ▸ hby)
          exact iff_of_true (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbi,hbx⟩)) rfl
        | false =>
          have hbx : b ∉ x := fun hb' => Bool.noConfusion ((ht _ hb).1 hb')
          have hba : b ≠ a := fun eq => han (eq ▸ hb)
          simp [z, hba, hbx]
      · intro haz
        exact ⟨sub haz, fun hb => Bool.noConfusion ((ht _ hb).1 (Finset.mem_erase.mp haz).2)⟩
    have sumEq : i.castSucc + checksum z = checksum x := by
      unfold checksum
      exact Finset.add_sum_erase _ _ hix
    split
    next he =>
      let j := he.choose
      have hh : j.castSucc + checksum (y.filter (fun a => (a,false) ∉ T)) = checksum x :=
        he.choose_spec
      rw [hz, ← sumEq] at hh
      have hc : j.castSucc = i.castSucc := add_right_cancel hh
      have eq : j = i := Fin.ext (congrArg (fun v : Fin (n+1) => v.val) hc)
      change j ∈ x ∧ j ∉ y
      exact eq ▸ And.intro hix hiy
    next he => exact False.elim (he ⟨i, hz ▸ sumEq⟩)

end PEqualNP.Outside.L_clb_746

open PEqualNP.Outside.L_clb_746 in
theorem PEqualNP.Outside.L_clb_746 : (∀ (n l g M : ℕ) (X Y : Finset (Finset (Fin n))) (tm : Fin M → Finset (Fin n × Bool)), 1 ≤ n → 1 ≤ g →
  (∀ x ∈ X, x.card = l) → (∀ y ∈ Y, y.card = l + g) → (∀ x ∈ X, ∀ y ∈ Y, ¬ x ⊆ y) →
  (∀ x ∈ X, ∃ a : Fin M, ∀ p ∈ tm a, (p.1 ∈ x ↔ p.2 = true)) →
  (∀ y ∈ Y, ∀ s : Finset (Fin n), s ⊆ y → s.card = l → ¬ ∃ a : Fin M, ∀ p ∈ tm a, (p.1 ∈ s ↔ p.2 = true)) →
  ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ Nat.clog 2 M + 1 + 2 * Nat.clog 2 (n + 1) ∧
    (∀ t : Fin d, ∀ w : Fin d → Bool,
      (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
        τ x y t = τ x y' t) ∨
      (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
        τ x y t = τ x' y t)) ∧
    ∀ x ∈ X, ∀ y ∈ Y, (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y) := by
  classical
  intro n l g M X Y tm hn _ hx _ _ hpos hneg
  let fallback : Fin n := ⟨0, hn⟩
  by_cases hX : X.Nonempty
  · obtain ⟨x₀,h₀⟩ := hX
    obtain ⟨a₀,_⟩ := hpos x₀ h₀
    let term (x : Row n) := if h : x ∈ X then (hpos x h).choose else a₀
    let k := Nat.clog 2 M + Nat.clog 2 (n+1)
    let b := Nat.clog 2 (n+1)
    have hM := Nat.le_pow_clog (b := 2) (by decide) M
    have hn' := Nat.le_pow_clog (b := 2) (by decide) (n+1)
    obtain ⟨enc, inj⟩ := coding (Fin M × Fin (n+1)) k (by
      simpa [k, pow_add] using Nat.mul_le_mul hM hn')
    obtain ⟨out, inj'⟩ := coding (Fin n) b (by simpa [b] using (Nat.le_succ n).trans hn')
    let _ : Nonempty (Fin n) := ⟨fallback⟩
    let msg (x : Row n) := (term x, checksum x)
    let ans (x y : Row n) := reply fallback (tm (term x)) (checksum x) y
    let tr (x y : Row n) := Fin.append (enc (msg x)) (out (ans x y))
    refine ⟨k+b,tr,fun w => Function.invFun out (fun i => w (i.natAdd k)), by dsimp [b,k]; omega, ?_, ?_⟩
    · intro t
      induction t using Fin.addCases with
      | left t =>
        intro w
        left
        intros
        simp [tr]
      | right t =>
        intro w
        right
        intro x x' y h₁ h₂
        have same : msg x = msg x' := by
          apply inj
          funext u
          have lt : u.castAdd b < t.natAdd k := by
            change u.val < k + t.val
            omega
          simpa [tr] using (h₁ _ lt).trans (h₂ _ lt).symm
        have ha := congrArg Prod.fst same
        have hc := congrArg Prod.snd same
        change term x = term x' at ha
        change checksum x = checksum x' at hc
        simp [tr, ans, ha, hc]
    · intro x hxx y hyy hd
      simp only [tr, Fin.append_right, Function.leftInverse_invFun inj' (ans x y)]
      apply correct fallback (tm (term x)) x y _ (hx x hxx) _ hd
      · simpa [term,hxx,fits] using (hpos x hxx).choose_spec
      · intro s hs hc ht
        exact hneg y hyy s hs hc ⟨term x,ht⟩
  · exact ⟨0, fun _ _ => Fin.elim0, fun _ => fallback, Nat.zero_le _, fun t => Fin.elim0 t,
      fun x hx' => False.elim (hX ⟨x,hx'⟩)⟩
