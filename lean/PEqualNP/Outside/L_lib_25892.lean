import PEqualNP.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25892

private def target : List (List ℕ) :=
  [[0, 2, 4], [2, 6, 8], [4, 8, 10], [8, 12, 14], [12, 16, 18], [2, 18, 20],
   [22, 6, 20], [22, 2, 12], [6, 4, 14], [4, 12, 20], [2, 16, 14], [6, 10, 18],
   [22, 4, 18], [0, 8, 20]]

private abbrev Occ := Fin 14 × Fin 3

private def variableAt (o : Occ) : ℕ :=
  (target.getD o.1.val []).getD o.2.val 0 / 2

private abbrev Mixed (b : Fin 3 → Bool) := ∃ p q, b p ≠ b q

private def deletion (i : Fin 14) : ℕ :=
  ([79, 94, 587, 729, 845, 333, 534, 796, 717, 1102, 589, 619, 107, 78] : List ℕ).getD i.val 0

private theorem deletion_good : ∀ j i : Fin 14, i ≠ j →
    Mixed (fun p => (deletion j).testBit (variableAt (i, p))) := by decide +kernel

private def position (s : ℕ) : Occ :=
  (Fin.ofNat 14 (s / 3), Fin.ofNat 3 s)

private def link (o : Occ) : ℕ × ℕ :=
  ([(0, 0), (15, 333), (2, 0), (3, 0), (4, 0), (5, 0),
    (2, 3504), (5, 3492), (8, 0), (5, 2785), (28, 2705), (32, 601),
    (28, 2841), (13, 0), (16, 333), (3, 1761), (16, 0), (17, 0),
    (18, 0), (4, 3297), (17, 2281), (18, 739), (3, 2785), (28, 2723),
    (24, 0), (6, 713), (32, 589), (37, 1130), (28, 0), (17, 333),
    (3, 3489), (13, 1190), (32, 0), (4, 1761), (8, 587), (16, 2281),
    (18, 534), (2, 3728), (16, 2332), (0, 3504), (5, 3489), (29, 2705)] :
    List (ℕ × ℕ)).getD (3 * o.1.val + o.2.val) (0, 0)

private def parent (o : Occ) := position (link o).1

private def root (k : Fin 13) := position
  (([0, 3, 2, 4, 5, 8, 28, 32, 13, 16, 17, 18, 24] : List ℕ).getD k.val 0)

private theorem covered : ∀ o : Occ, ∃ k : Fin 13, parent (parent o) = root k := by
  decide +kernel

private abbrev Fixed (o t : Occ) (b : Bool) :=
  (t = o ∧ false = b) ∨ (t = parent o ∧ true = b) ∨
    (variableAt t ≠ variableAt o ∧ (link o).2.testBit (variableAt t) = b)

private theorem links_good : ∀ o : Occ, o ≠ parent o →
    variableAt (parent o) = variableAt o ∧
    ∀ i : Fin 14, (∃ p : Fin 3, Fixed o (i, p) false) ∧
      ∃ q : Fin 3, Fixed o (i, q) true := by
  decide +kernel

private theorem forced {n : ℕ} (copy : Occ → Fin n) (proj : Fin n → ℕ)
    (projects : ∀ t, proj (copy t) = variableAt t)
    (bad : ∀ A : Fin n → Bool, ¬ ∀ i : Fin 14, Mixed (fun p => A (copy (i, p))))
    (o : Occ) : copy o = copy (parent o) := by
  by_contra h
  obtain ⟨hv, cert⟩ := links_good o (fun e => h (congrArg copy e))
  let A (v : Fin n) : Bool :=
    if v = copy o then false else if v = copy (parent o) then true else (link o).2.testBit (proj v)
  have agree (t : Occ) (b : Bool) (ht : Fixed o t b) : A (copy t) = b := by
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, hb⟩
    · simp [A]
    · simp [A, Ne.symm h]
    · have different (u : Occ) (hu : variableAt u = variableAt o) : copy t ≠ copy u := by
        intro eq
        exact hne ((projects t).symm.trans ((congrArg proj eq).trans ((projects u).trans hu)))
      simpa [A, different o rfl, different (parent o) hv, projects] using hb
  apply bad A
  intro i
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := cert i
  exact ⟨p, q, fun eq => Bool.false_ne_true ((agree _ _ hp).symm.trans (eq.trans (agree _ _ hq)))⟩

private theorem counting {n : ℕ} (hn : n ≤ 14) (d : Fin n → Fin 14)
    (x : Fin n → Fin 3 → Fin n) (proj : Fin n → ℕ)
    (hx : ∀ i p, proj (x i p) = variableAt (d i, p))
    (used : ∀ v, ∃ i p, x i p = v)
    (bad : ∀ A : Fin n → Bool, ¬ ∀ i, Mixed (fun p => A (x i p))) : False := by
  classical
  have onto : Function.Surjective d := by
    intro j
    by_contra missing
    apply bad (fun v => (deletion j).testBit (proj v))
    intro i
    simpa only [hx] using deletion_good j (d i) (fun e => missing ⟨i, e⟩)
  have lower : 14 ≤ n := by simpa using Fintype.card_le_of_surjective d onto
  have size : n = 14 := Nat.le_antisymm hn lower
  let e : Fin n ≃ Fin 14 := Equiv.ofBijective d ⟨onto.injective_of_finite (finCongr size), onto⟩
  let copy (t : Occ) := x (e.symm t.1) t.2
  have projects (t : Occ) : proj (copy t) = variableAt t := by
    rcases t with ⟨i, p⟩
    change proj (x (e.symm i) p) = variableAt (i, p)
    calc
      _ = variableAt (e (e.symm i), p) := hx _ _
      _ = _ := by rw [e.apply_symm_apply]
  have badCopy (A : Fin n → Bool) : ¬ ∀ i : Fin 14, Mixed (fun p => A (copy (i, p))) := by
    intro ok
    exact bad A (fun i => by simpa only [copy, e.symm_apply_apply] using ok (e i))
  have same := forced copy proj projects badCopy
  have few : Function.Surjective (fun k : Fin 13 => copy (root k)) := by
    intro v
    obtain ⟨i, p, hip⟩ := used v
    let t : Occ := (e i, p)
    obtain ⟨k, hk⟩ := covered t
    refine ⟨k, ?_⟩
    calc
      copy (root k) = copy (parent (parent t)) := congrArg copy hk.symm
      _ = copy t := ((same t).trans (same (parent t))).symm
      _ = v := by simpa only [copy, t, e.symm_apply_apply] using hip
  have upper : n ≤ 13 := by simpa using Fintype.card_le_of_surjective _ few
  omega

private def imageLit (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private def value (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)

private def nae (A : ℕ → Bool) (row : List ℕ) :=
  ∃ p : ℕ, p < row.length ∧ ∃ q : ℕ, q < row.length ∧ value A (row.getD p 0) ≠ value A (row.getD q 0)

private theorem widths : ∀ i : Fin 14, (target.getD i.val []).length = 3 := by decide +kernel

private theorem positive : ∀ o : Occ, (target.getD o.1.val []).getD o.2.val 0 = 2 * variableAt o := by
  decide +kernel

private theorem decode {f : ℕ → ℕ} {l v : ℕ} (h : imageLit f l = 2 * v) :
    f (l / 2) / 2 = v ∧ f (l / 2) % 2 = l % 2 := by
  unfold imageLit at h
  omega

private theorem map_at (f : ℕ → ℕ) (row : List ℕ) (p : ℕ) (hp : p < row.length) :
    (row.map f).getD p 0 = f (row.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, List.getD_eq_getElem _ _ hp]

private theorem cancel (a s : Bool) : ((a != s) != s) = a := by cases a <;> cases s <;> rfl

private theorem noFold (rows : List (List ℕ)) (f : ℕ → ℕ) (hn : rows.length ≤ 14)
    (bound : ∀ i : ℕ, i < rows.length → ∀ p : ℕ, p < (rows.getD i []).length →
      (rows.getD i []).getD p 0 / 2 < rows.length)
    (used : ∀ v : ℕ, v < rows.length → ∃ i : ℕ, i < rows.length ∧ ∃ p : ℕ,
      p < (rows.getD i []).length ∧ (rows.getD i []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ i : ℕ, i < rows.length → nae A (rows.getD i []))
    (mapped : ∀ i : ℕ, i < rows.length → ∃ j : ℕ, j < target.length ∧
      (rows.getD i []).map (imageLit f) = target.getD j []) : False := by
  classical
  let row (i : Fin rows.length) := rows.getD i.val []
  have maps (i : Fin rows.length) : ∃ j : Fin 14, (row i).map (imageLit f) = target.getD j.val [] := by
    obtain ⟨j, hj, h⟩ := mapped i.val i.isLt
    exact ⟨⟨j, hj⟩, h⟩
  choose d hd using maps
  have width (i : Fin rows.length) : (row i).length = 3 := by
    simpa only [List.length_map, widths] using congrArg List.length (hd i)
  have valid (i : Fin rows.length) (p : Fin 3) : p.val < (row i).length := (width i).symm ▸ p.isLt
  let lit (i : Fin rows.length) (p : Fin 3) := (row i).getD p.val 0
  let x (i : Fin rows.length) (p : Fin 3) : Fin rows.length :=
    ⟨lit i p / 2, bound i.val i.isLt p.val (valid i p)⟩
  have decoded (i : Fin rows.length) (p : Fin 3) :
      f (lit i p / 2) / 2 = variableAt (d i, p) ∧ f (lit i p / 2) % 2 = lit i p % 2 := by
    apply decode
    calc
      _ = ((row i).map (imageLit f)).getD p.val 0 := (map_at _ _ _ (valid i p)).symm
      _ = (target.getD (d i).val []).getD p.val 0 := congrArg (fun r : List ℕ => r.getD p.val 0) (hd i)
      _ = _ := positive (d i, p)
  apply counting hn d x (fun v => f v.val / 2) (fun i p => (decoded i p).1)
  · intro v
    obtain ⟨i, hi, p, hp, h⟩ := used v.val v.isLt
    let j : Fin rows.length := ⟨i, hi⟩
    have hp' : p < 3 := by rw [← width j]; exact hp
    exact ⟨j, ⟨p, hp'⟩, Fin.ext h⟩
  · intro A ok
    let raw (v : ℕ) := (if h : v < rows.length then A ⟨v, h⟩ else false) != (f v % 2 == 1)
    have eval_at (i : Fin rows.length) (p : Fin 3) : value raw (lit i p) = A (x i p) := by
      have within : lit i p / 2 < rows.length := (x i p).isLt
      simp only [value, raw, dite_eq_left within, (decoded i p).2, cancel, x]
    apply bad
    refine ⟨raw, fun k hk => ?_⟩
    let i : Fin rows.length := ⟨k, hk⟩
    obtain ⟨p, q, h⟩ := ok i
    exact ⟨p.val, valid i p, q.val, valid i q, fun eq => h ((eval_at i p).symm.trans (eq.trans (eval_at i q)))⟩

end PEqualNP.Outside.L_lib_25892

open PEqualNP.Outside.L_lib_25892 in
theorem PEqualNP.Outside.L_lib_25892 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [2, 6, 8], [4, 8, 10], [8, 12, 14], [12, 16, 18], [2, 18, 20], [22, 6, 20], [22, 2, 12], [6, 4, 14], [4, 12, 20], [2, 16, 14], [6, 10, 18], [22, 4, 18], [0, 8, 20]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 14) := by
  intro h
  obtain ⟨rows, f, ⟨⟨bound, used⟩, bad, _, mapped⟩, hn⟩ := h target rfl
  exact noFold rows f hn bound used bad mapped
