import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25916

private abbrev Row := Fin 12
private abbrev Col := Fin 4
private abbrev Slot := Row × Col

private def base : List (List ℕ) :=
  [[0, 2, 4, 6], [1, 3, 4, 6], [1, 2, 5, 6], [1, 2, 4, 7],
   [1, 2, 8, 10], [0, 3, 8, 10], [0, 2, 9, 10], [0, 2, 8, 11],
   [5, 6, 8, 10], [4, 7, 8, 10], [4, 6, 9, 10], [4, 6, 8, 11]]

private def code (s : Slot) : ℕ := (base.getD s.1 []).getD s.2 0
private def variableAt (s : Slot) : ℕ := code s / 2
private def sign (l : ℕ) : Bool := l % 2 == 1
private abbrev Good (i : Row) (bits : Col → Bool) : Prop :=
  ∃ p q : Col, (bits p != sign (code (i,p))) ≠ (bits q != sign (code (i,q)))

private abbrev BaseGood (a : ℕ → Bool) (i : Row) : Prop :=
  Good i (fun p => a (variableAt (i,p)))

private def repair (i : Row) : ℕ :=
  ([0, 3, 21, 22, 1, 2, 20, 23, 4, 8, 17, 29] : List ℕ).getD i 0

private theorem repaired : ∀ i j : Row, j ≠ i → BaseGood (repair i).testBit j := by
  decide +kernel

private theorem distinctVars : ∀ (i : Row) (p q : Col),
    variableAt (i,p) = variableAt (i,q) → p = q := by decide +kernel

private def toggle (a x y : ℕ) : Bool :=
  if y = x then !(a.testBit y) else a.testBit y

private abbrev Link (s t : Slot) (a : ℕ) : Prop :=
  s = t ∨ variableAt s = variableAt t ∧
    (∀ i : Row, i ≠ s.1 → BaseGood a.testBit i) ∧
    (∀ i : Row, i ≠ t.1 → BaseGood (toggle a (variableAt s)) i)

private theorem forceLink (S : Slot → Row) (label : Row → ℕ)
    (hl : ∀ u, label (S u) = variableAt u)
    (uns : ¬ ∃ B : Row → Bool, ∀ i, Good i (fun p => B (S (i,p))))
    (s t : Slot) (a : ℕ) (link : Link s t a) : S s = S t := by
  rcases link with rfl | ⟨hv, ha, hb⟩
  · rfl
  rcases s with ⟨r,p₀⟩
  rcases t with ⟨t,q₀⟩
  by_contra hn
  apply uns
  let B (w : Row) := if w = S (r,p₀) then toggle a (variableAt (r,p₀)) (label w)
    else a.testBit (label w)
  refine ⟨B, fun i => ?_⟩
  by_cases h : ∃ k : Col, S (i,k) = S (r,p₀)
  · obtain ⟨k, hk⟩ := h
    have hvk : variableAt (i,k) = variableAt (r,p₀) :=
      (hl _).symm.trans ((congrArg label hk).trans (hl _))
    have hit : i ≠ t := by
      intro e
      subst t
      have hq := distinctVars i k q₀ (hvk.trans hv)
      exact hn (hk.symm.trans (congrArg (fun p => S (i,p)) hq))
    have he : (fun p => B (S (i,p))) =
        (fun p => toggle a (variableAt (r,p₀)) (variableAt (i,p))) := by
      funext p
      dsimp only [B]
      rw [hl]
      by_cases e : S (i,p) = S (r,p₀)
      · rw [ite_eq_left e]
      · rw [ite_eq_right e]
        have ne : variableAt (i,p) ≠ variableAt (r,p₀) := by
          intro ep
          exact e ((congrArg (fun q => S (i,q)) (distinctVars i p k (ep.trans hvk.symm))).trans hk)
        simp only [toggle, ne, ↓reduceIte]
    rw [he]
    exact hb i hit
  · have hir : i ≠ r := by
      intro e
      subst r
      exact h ⟨p₀, rfl⟩
    have he : (fun p => B (S (i,p))) = (fun p => a.testBit (variableAt (i,p))) := by
      funext p
      simp only [B, show S (i,p) ≠ S (r,p₀) from fun e => h ⟨p,e⟩, ↓reduceIte, hl]
    rw [he]
    exact ha i hir

private def forest (s : Slot) : Row × ℕ × ℕ :=
  ([(0,0,0), (2,1,0), (4,2,0), (6,3,0),
    (0,16,12), (2,21,12), (4,32,3), (6,37,3),
    (1,8,0), (3,9,0), (5,10,0), (7,11,0),
    (1,24,25), (3,29,25), (5,40,22), (7,41,25),
    (0,0,1), (2,1,13), (8,18,0), (10,19,0),
    (0,0,14), (2,1,2), (8,42,2), (10,47,2),
    (1,8,20), (3,9,24), (9,26,0), (11,27,0),
    (1,8,27), (3,9,23), (9,34,23), (11,35,36),
    (4,2,4), (6,3,7), (9,26,4), (11,27,7),
    (4,2,11), (6,3,8), (9,26,8), (11,27,11),
    (5,10,17), (7,11,18), (8,18,17), (10,19,45),
    (5,10,30), (7,11,29), (8,18,29), (10,19,33)] : List (Row × ℕ × ℕ)).getD
      (4 * s.1.val + s.2.val) (0,0,0)

private def loc (n : ℕ) : Slot :=
  (⟨(n / 4) % 12, Nat.mod_lt _ (by decide)⟩, ⟨n % 4, Nat.mod_lt _ (by decide)⟩)

private def parent (s : Slot) : Slot := loc (forest s).2.1
private def group (s : Slot) : Row := (forest s).1
private def root (k : Row) : Slot :=
  loc (([0, 8, 1, 9, 2, 10, 3, 11, 18, 26, 19, 27] : List ℕ).getD k 0)

private theorem links : ∀ s : Slot, Link s (parent s) (forest s).2.2 := by decide +kernel
private theorem roots : ∀ s : Slot, parent (parent s) = root (group s) := by decide +kernel
private theorem coloring : ∀ i : Row, Good i (fun p => (289 : ℕ).testBit (group (i,p)).val) := by
  decide +kernel

private theorem noTable (S : Slot → Row) (label : Row → ℕ)
    (hl : ∀ u, label (S u) = variableAt u) (used : Function.Surjective S)
    (uns : ¬ ∃ B : Row → Bool, ∀ i, Good i (fun p => B (S (i,p)))) : False := by
  have step (u : Slot) := forceLink S label hl uns u (parent u) _ (links u)
  have same (u : Slot) : S u = S (root (group u)) :=
    (step u).trans ((step (parent u)).trans (congrArg S (roots u)))
  let name (k : Row) := S (root k)
  have onto : Function.Surjective name := by
    intro w
    obtain ⟨u, hu⟩ := used w
    exact ⟨group u, (same u).symm.trans hu⟩
  let e := Equiv.ofBijective name ((Fintype.bijective_iff_surjective_and_card name).2 ⟨onto,rfl⟩)
  apply uns
  refine ⟨fun w => (289 : ℕ).testBit (e.symm w).val, fun i => ?_⟩
  have key (p : Col) : e.symm (S (i,p)) = group (i,p) := by
    rw [show S (i,p) = e (group (i,p)) from same _, e.symm_apply_apply]
  simpa only [key] using (coloring i)

private theorem noCover {n : ℕ} (hn : n ≤ 12) (g : Fin n → Row)
    (V : Fin n → Col → Fin n) (label : Fin n → ℕ)
    (hl : ∀ j p, label (V j p) = variableAt (g j,p))
    (used : ∀ w : Fin n, ∃ j p, V j p = w)
    (uns : ¬ ∃ B : Fin n → Bool, ∀ j, Good (g j) (fun p => B (V j p))) : False := by
  classical
  have onto : Function.Surjective g := by
    intro r
    by_contra missing
    apply uns
    refine ⟨fun w => (repair r).testBit (label w), fun j => ?_⟩
    simpa only [hl] using (repaired r (g j) (fun e => missing ⟨j,e⟩))
  have size : n = 12 := Nat.le_antisymm hn (by simpa using Fintype.card_le_of_surjective g onto)
  let e : Fin n ≃ Row := Equiv.ofBijective g
    ((Fintype.bijective_iff_surjective_and_card g).2 ⟨onto, by simp [size]⟩)
  let S (u : Slot) := e (V (e.symm u.1) u.2)
  apply noTable S (fun w => label (e.symm w))
  · rintro ⟨i,p⟩
    change label (e.symm (e (V (e.symm i) p))) = _
    rw [e.symm_apply_apply, hl, show g (e.symm i) = i from e.apply_symm_apply i]
  · intro w
    obtain ⟨j,p,hj⟩ := used (e.symm w)
    refine ⟨(e j,p), ?_⟩
    change e (V (e.symm (e j)) p) = w
    rw [e.symm_apply_apply, hj, e.apply_symm_apply]
  · rintro ⟨B, hB⟩
    apply uns
    refine ⟨fun w => B (e w), fun j => ?_⟩
    have h := hB (e j)
    change Good (e j) (fun p => B (e (V (e.symm (e j)) p))) at h
    change Good (e j) (fun p => B (e (V j p)))
    simpa only [e.symm_apply_apply] using h

private def image (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem imageVar (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

private theorem imageSign (f : ℕ → ℕ) (l : ℕ) (b : Bool) :
    ((b != sign (f (l / 2))) != sign l) = (b != sign (image f l)) := by
  have h : image f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold image; omega
  have h₁ : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h₂ : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> cases b <;>
    simp only [sign, h, h₁, h₂] <;> decide

private theorem getMapped {xs ys : List ℕ} {f : ℕ → ℕ} (h : xs.map f = ys)
    {p : ℕ} (hp : p < xs.length) : f (xs.getD p 0) = ys.getD p 0 := by
  subst ys
  rw [List.getD_eq_getElem _ _ hp,
    List.getD_eq_getElem _ _ (show p < (xs.map f).length by simpa using hp), List.getElem_map]

private def value (A : ℕ → Bool) (l : ℕ) : Bool := A (l / 2) != sign l
private abbrev Nae (xs : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p : ℕ, p < xs.length ∧ ∃ q : ℕ, q < xs.length ∧ value A (xs.getD p 0) ≠ value A (xs.getD q 0)

private theorem width : ∀ i : Row, (base.getD i []).length = 4 := by decide +kernel

private theorem noFold (F : List (List ℕ)) (f : ℕ → ℕ)
    (bounded : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length →
      (F.getD c []).getD p 0 / 2 < F.length)
    (occurs : ∀ w : ℕ, w < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ,
      p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = w)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → Nae (F.getD c []) A)
    (project : ∀ c : ℕ, c < F.length → ∃ d : ℕ, d < base.length ∧
      (F.getD c []).map (image f) = base.getD d []) (hn : F.length ≤ 12) : False := by
  classical
  let C (j : Fin F.length) := F.getD j []
  have mapped (j : Fin F.length) : ∃ i : Row, (C j).map (image f) = base.getD i [] := by
    obtain ⟨i,hi,he⟩ := project j j.isLt
    exact ⟨⟨i,hi⟩,he⟩
  choose g hg using mapped
  have size (j : Fin F.length) : (C j).length = 4 := by
    simpa only [List.length_map, width] using congrArg List.length (hg j)
  have inRow (j : Fin F.length) (p : Col) : p.val < (C j).length := by
    rw [size j]
    exact p.isLt
  let lit (j : Fin F.length) (p : Col) := (C j).getD p 0
  have mp (j : Fin F.length) (p : Col) : image f (lit j p) = code (g j,p) :=
    getMapped (hg j) (inRow j p)
  let V (j : Fin F.length) (p : Col) : Fin F.length :=
    ⟨lit j p / 2, bounded j j.isLt p (inRow j p)⟩
  apply noCover hn g V (fun w => f w.val / 2)
  · intro j p
    exact (imageVar f (lit j p)).symm.trans (congrArg (· / 2) (mp j p))
  · intro w
    obtain ⟨c,hc,p,hp,he⟩ := occurs w w.isLt
    let j : Fin F.length := ⟨c,hc⟩
    change p < (C j).length at hp
    rw [size j] at hp
    exact ⟨j,⟨p,hp⟩,Fin.ext he⟩
  · rintro ⟨B, hB⟩
    apply bad
    let A (x : ℕ) := (if hx : x < F.length then B ⟨x,hx⟩ else false) != sign (f x)
    refine ⟨A, fun c hc => ?_⟩
    let j : Fin F.length := ⟨c,hc⟩
    obtain ⟨p,q,hpq⟩ := hB j
    have ev (k : Col) : value A (lit j k) = (B (V j k) != sign (code (g j,k))) := by
      dsimp only [value, A]
      rw [dite_eq_left (V j k).isLt, ← mp j k]
      exact imageSign f (lit j k) (B (V j k))
    exact ⟨p, inRow j p, q, inRow j q, fun h => hpq ((ev p).symm.trans (h.trans (ev q)))⟩

end PEqualNP.Outside.L_lib_25916

theorem PEqualNP.Outside.L_lib_25916 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4, 6], [1, 3, 4, 6], [1, 2, 5, 6], [1, 2, 4, 7], [1, 2, 8, 10], [0, 3, 8, 10], [0, 2, 9, 10], [0, 2, 8, 11], [5, 6, 8, 10], [4, 7, 8, 10], [4, 6, 9, 10], [4, 6, 8, 11]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 12) := by
  intro h
  obtain ⟨F, f, ⟨⟨bounded, occurs⟩, bad, _, project⟩, hn⟩ :=
    h PEqualNP.Outside.L_lib_25916.base rfl
  exact PEqualNP.Outside.L_lib_25916.noFold F f bounded occurs bad project hn
