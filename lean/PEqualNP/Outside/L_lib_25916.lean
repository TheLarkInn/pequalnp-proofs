import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25916

private abbrev Row := Fin 12
private abbrev Pos := Fin 4
private abbrev Occ := Row × Pos

private def target : List (List ℕ) :=
  [[0, 2, 4, 6], [1, 3, 4, 6], [1, 2, 5, 6], [1, 2, 4, 7],
   [1, 2, 8, 10], [0, 3, 8, 10], [0, 2, 9, 10], [0, 2, 8, 11],
   [5, 6, 8, 10], [4, 7, 8, 10], [4, 6, 9, 10], [4, 6, 8, 11]]

private theorem targetWidth : ∀ i : Row, (target.getD i []).length = 4 := by decide +kernel

private def code (o : Occ) := (target.getD o.1 []).getD o.2 0
private def parent (o : Occ) := code o / 2
private def sign (o : Occ) := code o % 2 == 1
private abbrev Good (i : Row) (b : Pos → Bool) :=
  ∃ p q : Pos, (b p != sign (i, p)) ≠ (b q != sign (i, q))

private def omission (i : Row) : ℕ :=
  [0, 3, 21, 22, 1, 2, 20, 23, 4, 8, 17, 29].getD i 0

private theorem omitGood : ∀ i j : Row, j ≠ i →
    Good j (fun p => (omission i).testBit (parent (j, p))) := by decide +kernel

private def slot (o : Occ) : Row :=
  let blocks : List (List Row) :=
    [[0, 1, 2, 3], [6, 7, 8, 9], [0, 1, 4, 5],
     [6, 7, 10, 11], [2, 3, 10, 11], [8, 9, 4, 5]]
  (blocks.getD (o.1.val / 2) []).getD o.2 0

private def firstOcc (k : Row) : Occ :=
  ([(0, 0), (0, 1), (0, 2), (0, 3), (4, 2), (4, 3),
    (2, 0), (2, 1), (2, 2), (2, 3), (6, 2), (6, 3)] : List Occ).getD k (0, 0)

private def secondOcc (k : Row) : Occ :=
  ([(4, 0), (4, 1), (8, 0), (8, 1), (10, 2), (10, 3),
    (6, 0), (6, 1), (10, 0), (10, 1), (8, 2), (8, 3)] : List Occ).getD k (0, 0)

private def partner (o : Occ) : Occ :=
  let a := firstOcc (slot o)
  if o.1.val / 4 = a.1.val / 4 then secondOcc (slot o) else a

private theorem paths : ∀ (i : Row) (p : Pos),
    let o : Occ := (i, p)
    partner o = firstOcc (slot o) ∨ partner (partner o) = firstOcc (slot o) := by decide +kernel

private def flipMask (o : Occ) : ℕ :=
  let masks : List (List ℕ) :=
    [[0, 15, 0, 15], [12, 3, 3, 12], [21, 26, 21, 26], [25, 22, 22, 25],
     [1, 13, 1, 13], [14, 2, 2, 14], [20, 24, 20, 24], [27, 23, 23, 27],
     [4, 7, 4, 7], [11, 8, 8, 11], [17, 18, 17, 18], [30, 29, 29, 30]]
  (masks.getD o.1 []).getD o.2 0

private def prescribed (x y : Occ) (m : ℕ) (o : Occ) : Option Bool :=
  let b := m.testBit (parent o)
  if o = x then some (!b)
  else if o = y ∨ parent o ≠ parent x then some b else none

private abbrev Covers (t : Occ → Option Bool) :=
  ∀ i : Row, (∃ p : Pos, t (i, p) = some (sign (i, p))) ∧
    (∃ q : Pos, t (i, q) = some (!(sign (i, q))))

private theorem flipGood : ∀ (i : Row) (p : Pos),
    let o : Occ := (i, p)
    Covers (prescribed o (partner o) (flipMask o)) := by decide +kernel

private theorem squareModel : ∀ i : Row,
    Good i (fun p => (273 : ℕ).testBit (slot (i, p)).val) := by decide +kernel

private theorem forced (name : Occ → Row) (orig : Row → ℕ)
    (proj : ∀ o, orig (name o) = parent o)
    (bad : ∀ A : Row → Bool, ¬ ∀ i, Good i (fun p => A (name (i, p))))
    (x y : Occ) (m : ℕ) (hc : Covers (prescribed x y m)) : name x = name y := by
  by_contra ne
  let A (u : Row) := if u = name x then !(m.testBit (orig u)) else m.testBit (orig u)
  have agrees (o : Occ) (b : Bool) (h : prescribed x y m o = some b) : A (name o) = b := by
    by_cases hx : o = x
    · subst o
      simpa [prescribed, A, proj] using h
    · by_cases hy : o = y ∨ parent o ≠ parent x
      · have hn : name o ≠ name x := by
          rcases hy with rfl | hd
          · exact Ne.symm ne
          · exact fun e => hd ((proj o).symm.trans ((congrArg orig e).trans (proj x)))
        simpa [prescribed, A, hx, hy, hn, proj] using h
      · simp [prescribed, hx, hy] at h
  apply bad A
  intro i
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hc i
  refine ⟨p, q, ?_⟩
  change (A (name (i, p)) != sign (i, p)) ≠ (A (name (i, q)) != sign (i, q))
  rw [agrees _ _ hp, agrees _ _ hq]
  cases sign (i, p) <;> cases sign (i, q) <;> decide

private theorem noSquare (name : Occ → Row) (orig : Row → ℕ)
    (proj : ∀ o, orig (name o) = parent o) (used : Function.Surjective name)
    (bad : ∀ A : Row → Bool, ¬ ∀ i, Good i (fun p => A (name (i, p)))) : False := by
  have edge (o : Occ) : name o = name (partner o) :=
    forced name orig proj bad o (partner o) (flipMask o) (flipGood o.1 o.2)
  let g (k : Row) := name (firstOcc k)
  have same (o : Occ) : name o = g (slot o) := by
    rcases paths o.1 o.2 with h | h
    · exact (edge o).trans (congrArg name h)
    · exact ((edge o).trans (edge (partner o))).trans (congrArg name h)
  have sur : Function.Surjective g := by
    intro v
    obtain ⟨o, rfl⟩ := used v
    exact ⟨slot o, (same o).symm⟩
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2 ⟨sur, rfl⟩)
  have inv (k : Row) : e.symm (g k) = k := e.symm_apply_apply k
  apply bad (fun u => (273 : ℕ).testBit (e.symm u).val)
  intro i
  simpa only [same, inv] using squareModel i

private theorem noTable {n : ℕ} (row : Fin n → Row) (name : Fin n → Pos → Fin n)
    (orig : Fin n → ℕ) (cap : n ≤ 12)
    (proj : ∀ d p, orig (name d p) = parent (row d, p))
    (used : ∀ v, ∃ d p, name d p = v)
    (bad : ∀ A : Fin n → Bool, ¬ ∀ d, Good (row d) (fun p => A (name d p))) : False := by
  have sur : Function.Surjective row := by
    intro i
    by_contra h
    apply bad (fun u => (omission i).testBit (orig u))
    intro d
    simpa only [proj] using omitGood i (row d) (fun e => h ⟨d, e⟩)
  have lower : 12 ≤ n := by simpa using Fintype.card_le_of_surjective row sur
  have eqn : n = 12 := Nat.le_antisymm cap lower
  subst n
  have inj := ((Fintype.bijective_iff_surjective_and_card row).2 ⟨sur, rfl⟩).1
  choose pick hpick using sur
  have back (d) : pick (row d) = d := inj (hpick (row d))
  apply noSquare (fun o => name (pick o.1) o.2) orig
  · intro o
    simpa only [hpick] using proj (pick o.1) o.2
  · intro u
    obtain ⟨d, p, h⟩ := used u
    exact ⟨(row d, p), by simpa only [back] using h⟩
  · intro A h
    apply bad A
    intro d
    simpa only [back] using h (row d)

private def image (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem imageParent (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

private theorem imageValue (b : Bool) (f : ℕ → ℕ) (l : ℕ) :
    ((b != (f (l / 2) % 2 == 1)) != (l % 2 == 1)) = (b != (image f l % 2 == 1)) := by
  have hs : image f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold image; omega
  have hf : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hf with hf | hf <;> rcases hl with hl | hl <;> rw [hs, hf, hl] <;> cases b <;> rfl

private abbrev Mixed (xs : List ℕ) (A : ℕ → Bool) :=
  ∃ p : ℕ, p < xs.length ∧ ∃ q : ℕ, q < xs.length ∧
    (A (xs.getD p 0 / 2) != (xs.getD p 0 % 2 == 1)) ≠
    (A (xs.getD q 0 / 2) != (xs.getD q 0 % 2 == 1))

private theorem noFold (F : List (List ℕ)) (f : ℕ → ℕ)
    (bound : ∀ c, c < F.length → ∀ p, p < (F.getD c []).length →
      (F.getD c []).getD p 0 / 2 < F.length)
    (used : ∀ v, v < F.length → ∃ c, c < F.length ∧ ∃ p, p < (F.getD c []).length ∧
      (F.getD c []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c, c < F.length → Mixed (F.getD c []) A)
    (mapped : ∀ c, c < F.length → ∃ j, j < target.length ∧
      (F.getD c []).map (image f) = target.getD j [])
    (cap : F.length ≤ 12) : False := by
  have rows (d : Fin F.length) : ∃ i : Row,
      (F.getD d []).map (image f) = target.getD i [] := by
    obtain ⟨i, hi, e⟩ := mapped d d.isLt
    exact ⟨⟨i, hi⟩, e⟩
  choose row hrow using rows
  have width (d : Fin F.length) : (F.getD d []).length = 4 := by
    simpa only [List.length_map, targetWidth] using congrArg List.length (hrow d)
  let lit (d : Fin F.length) (p : Pos) := (F.getD d []).getD p 0
  have hp (d : Fin F.length) (p : Pos) : p.val < (F.getD d []).length := by
    rw [width]
    exact p.isLt
  have atPos (d : Fin F.length) (p : Pos) : image f (lit d p) = code (row d, p) := by
    change image f ((F.getD d []).getD p 0) = (target.getD (row d) []).getD p 0
    have hm : p.val < ((F.getD d []).map (image f)).length := by simpa using hp d p
    rw [← hrow d, List.getD_eq_getElem _ 0 (hp d p), List.getD_eq_getElem _ 0 hm,
      List.getElem_map]
  let name (d : Fin F.length) (p : Pos) : Fin F.length :=
    ⟨lit d p / 2, bound d d.isLt p (hp d p)⟩
  apply noTable row name (fun v => f v / 2) cap
  · intro d p
    change f (lit d p / 2) / 2 = code (row d, p) / 2
    rw [← atPos, imageParent]
  · intro v
    obtain ⟨c, hc, p, h, e⟩ := used v v.isLt
    let d : Fin F.length := ⟨c, hc⟩
    change p < (F.getD d []).length at h
    rw [width] at h
    exact ⟨d, ⟨p, h⟩, Fin.ext e⟩
  · intro B allGood
    let val (u : ℕ) := if h : u < F.length then B ⟨u, h⟩ else false
    apply bad
    refine ⟨fun u => val u != (f u % 2 == 1), ?_⟩
    intro c hc
    let d : Fin F.length := ⟨c, hc⟩
    obtain ⟨p, q, hne⟩ := allGood d
    refine ⟨p.val, hp d p, q.val, hp d q, ?_⟩
    have evalAt (k : Pos) :
        ((val (lit d k / 2) != (f (lit d k / 2) % 2 == 1)) != (lit d k % 2 == 1)) =
          (B (name d k) != sign (row d, k)) := by
      rw [imageValue, atPos]
      have h : lit d k / 2 < F.length := (name d k).isLt
      simp only [val, dite_eq_left h, name, sign]
    exact fun e => hne ((evalAt p).symm.trans (e.trans (evalAt q)))

end PEqualNP.Outside.L_lib_25916

open PEqualNP.Outside.L_lib_25916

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
  intro claim
  obtain ⟨F, f, ⟨⟨bound, used⟩, bad, _, mapped⟩, cap⟩ := claim target rfl
  exact noFold F f bound used bad mapped cap
