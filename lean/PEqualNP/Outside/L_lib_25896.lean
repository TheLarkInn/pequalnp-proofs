import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25896

private abbrev Row := Fin 26
private abbrev Pos := Fin 3
private abbrev Occ := Row × Pos
private abbrev Mixed (color : Pos → Bool) := ∃ p q : Pos, color p ≠ color q

private def base : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28],
   [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30],
   [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34],
   [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2],
   [34, 14, 4], [36, 28, 4], [38, 12, 8]]

private def vertex (o : Occ) : ℕ := (base.getD o.1.val []).getD o.2.val 0 / 2

private theorem rows : ∀ r : Row, (base.getD r.val []).length = 3 ∧
    ∀ p : Pos, (base.getD r.val []).getD p.val 0 = 2 * vertex (r, p) := by
  decide +kernel

private def repair (r : Row) : ℕ :=
  ([254800, 273850, 683046, 552612, 333918, 193108, 310426, 683302, 666918,
    610892, 309452, 277708, 221780, 189236, 156772, 345306, 189044, 666926,
    189012, 552100, 213588, 156276, 156774, 683172, 287972, 737876] : List ℕ).getD r.val 0

private theorem repairs : ∀ i r : Row, r ≠ i →
    Mixed (fun p => (repair i).testBit (vertex (r, p))) := by
  decide +kernel

private def slot (o : Occ) := 3 * o.1.val + o.2.val

private def atSlot (n : ℕ) : Occ :=
  (⟨n / 3 % 26, Nat.mod_lt _ (by decide)⟩, ⟨n % 3, Nat.mod_lt _ (by decide)⟩)

private def parent (a : Occ) : Occ :=
  atSlot (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 74, 11, 12, 29, 10, 15, 16, 17,
    47, 11, 77, 12, 73, 8, 0, 3, 22, 0, 60, 77, 2, 31, 51, 68, 73, 31, 2,
    37, 60, 0, 67, 21, 1, 70, 9, 74, 8, 15, 5, 49, 40, 25, 11, 53, 5, 37,
    15, 53, 58, 9, 16, 61, 58, 49, 37, 11, 60, 6, 1, 53, 7, 74, 58, 17, 2,
    61, 67, 4] : List ℕ).getD (slot a) 0)

private def root (i : Fin 21) : Occ :=
  atSlot (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 15, 16, 17, 31, 37, 49, 53, 58,
    61] : List ℕ).getD i.val 0)

private theorem roots : ∀ a : Occ, ∃ i : Fin 21, parent (parent (parent a)) = root i := by
  decide +kernel

private def mask (a : Occ) : ℕ :=
  ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 348378, 0, 0, 333918, 334046, 0, 0, 0,
    349402, 310426, 310426, 331870, 331870, 365273, 348889, 306610, 381657,
    254801, 254801, 304565, 309964, 0, 476498, 273644, 273644, 277708, 222044,
    0, 90716, 309961, 156982, 367321, 309914, 156772, 156772, 345306, 345306,
    332126, 339354, 0, 189300, 381649, 476506, 0, 306586, 189012, 189012,
    512721, 0, 25828, 184916, 0, 213850, 156276, 156276, 156276, 156790,
    365465, 222042, 345434, 345434, 344922, 178970, 344414, 348892, 273582,
    273582, 273834] : List ℕ).getD (slot a) 0

private def pin (a o : Occ) : Option Bool :=
  let b := (mask a).testBit (vertex o)
  if o = a then some (!b)
  else if o = parent a ∨ vertex o ≠ vertex a then some b else none

set_option maxHeartbeats 2000000 in
private theorem pins : ∀ a : Occ, a ≠ parent a → ∀ r : Row,
    (∃ p : Pos, pin a (r, p) = some true) ∧ (∃ q : Pos, pin a (r, q) = some false) := by
  decide +kernel

private theorem vertexBound {n : ℕ} (u : Occ → Fin n) (lab : Fin n → ℕ)
    (label : ∀ o, lab (u o) = vertex o) (used : Function.Surjective u)
    (bad : ∀ A : Fin n → Bool, (∀ r : Row, Mixed (fun p => A (u (r, p)))) → False) :
    n ≤ 21 := by
  have step (a : Occ) : u a = u (parent a) := by
    by_contra hne
    let paint (x : Fin n) := if x = u a then !((mask a).testBit (lab x))
      else (mask a).testBit (lab x)
    have agree (o : Occ) (b : Bool) (hb : pin a o = some b) : paint (u o) = b := by
      by_cases ho : o = a
      · subst o
        simpa [pin, paint, label] using hb
      by_cases hf : o = parent a ∨ vertex o ≠ vertex a
      · have hd : u o ≠ u a := by
          intro e
          rcases hf with he | hv
          · exact hne (e.symm.trans (congrArg u he))
          · exact hv ((label o).symm.trans ((congrArg lab e).trans (label a)))
        simpa [pin, paint, ho, hf, hd, label] using hb
      · simp [pin, ho, hf] at hb
    apply bad paint
    intro r
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := pins a (fun e => hne (congrArg u e)) r
    refine ⟨p, q, ?_⟩
    change paint (u (r, p)) ≠ paint (u (r, q))
    rw [agree _ _ hp, agree _ _ hq]
    decide
  have hsur : Function.Surjective (fun i : Fin 21 => u (root i)) := by
    intro x
    obtain ⟨o, rfl⟩ := used x
    obtain ⟨i, hi⟩ := roots o
    refine ⟨i, ?_⟩
    change u (root i) = u o
    rw [← hi, ← step (parent (parent o)), ← step (parent o), ← step o]
  simpa using Fintype.card_le_of_surjective _ hsur

private theorem obstruction {n : ℕ} (g : Fin n → Row) (u : Fin n → Pos → Fin n)
    (lab : Fin n → ℕ) (label : ∀ i p, lab (u i p) = vertex (g i, p))
    (used : ∀ x, ∃ i p, u i p = x)
    (bad : ∀ A : Fin n → Bool, (∀ i, Mixed (fun p => A (u i p))) → False)
    (size : n ≤ 26) : False := by
  classical
  have onto : Function.Surjective g := by
    intro r
    by_contra h
    apply bad (fun x => (repair r).testBit (lab x))
    intro i
    simpa only [label] using repairs r (g i) (fun e => h ⟨i, e⟩)
  have lower : 26 ≤ n := by simpa using Fintype.card_le_of_surjective g onto
  have card : Fintype.card (Fin n) = Fintype.card Row := by simpa using size.antisymm lower
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2 ⟨onto, card⟩)
  have left (i : Fin n) : e.symm (g i) = i := e.symm_apply_apply i
  have right (r : Row) : g (e.symm r) = r := e.apply_symm_apply r
  let v (o : Occ) := u (e.symm o.1) o.2
  have small : n ≤ 21 := by
    apply vertexBound v lab
    · intro o
      simp only [v, label, right]
    · intro x
      obtain ⟨i, p, hp⟩ := used x
      exact ⟨(g i, p), by simpa only [v, left] using hp⟩
    · intro A hA
      apply bad A
      intro i
      simpa only [v, left] using hA (g i)
  omega

private def img (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private def nae (xs : List ℕ) (A : ℕ → Bool) :=
  ∃ p : ℕ, p < xs.length ∧ ∃ q : ℕ, q < xs.length ∧
    (A (xs.getD p 0 / 2) != (xs.getD p 0 % 2 == 1)) ≠
    (A (xs.getD q 0 / 2) != (xs.getD q 0 % 2 == 1))

private theorem projectLit {f : ℕ → ℕ} {l v : ℕ} (h : img f l = 2 * v) :
    f (l / 2) / 2 = v ∧ f (l / 2) % 2 = l % 2 := by
  unfold img at h
  omega

private theorem noFold (C : List (List ℕ)) (f : ℕ → ℕ)
    (bounds : ∀ i, i < C.length → ∀ p, p < (C.getD i []).length →
      (C.getD i []).getD p 0 / 2 < C.length)
    (used : ∀ v, v < C.length → ∃ i, i < C.length ∧ ∃ p, p < (C.getD i []).length ∧
      (C.getD i []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A, ∀ i, i < C.length → nae (C.getD i []) A)
    (mapped : ∀ i, i < C.length → ∃ j, j < base.length ∧
      (C.getD i []).map (img f) = base.getD j [])
    (size : C.length ≤ 26) : False := by
  classical
  let I := Fin C.length
  have pre (i : I) : ∃ r : Row, (C.getD i.val []).map (img f) = base.getD r.val [] := by
    obtain ⟨j, hj, he⟩ := mapped i.val i.isLt
    exact ⟨⟨j, hj⟩, he⟩
  choose g hg using pre
  have len (i : I) : (C.getD i.val []).length = 3 := by
    simpa only [List.length_map, (rows (g i)).1] using congrArg List.length (hg i)
  have fits (i : I) (p : Pos) : p.val < (C.getD i.val []).length := (len i).symm ▸ p.isLt
  let code (i : I) (p : Pos) := (C.getD i.val []).getD p.val 0
  have imageLit (i : I) (p : Pos) : img f (code i p) = 2 * vertex (g i, p) := by
    have hp : p.val < (base.getD (g i).val []).length := (rows (g i)).1.symm ▸ p.isLt
    calc
      img f (code i p) = ((C.getD i.val []).map (img f)).getD p.val (img f 0) :=
        (List.getD_map _ _ _).symm
      _ = (base.getD (g i).val []).getD p.val (img f 0) := by rw [hg]
      _ = (base.getD (g i).val []).getD p.val 0 := by
        rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hp]
      _ = 2 * vertex (g i, p) := (rows (g i)).2 p
  let u (i : I) (p : Pos) : I := ⟨code i p / 2, bounds i.val i.isLt p.val (fits i p)⟩
  apply obstruction g u (fun x => f x.val / 2) _ _ _ size
  · intro i p
    exact (projectLit (imageLit i p)).1
  · intro x
    obtain ⟨j, hj, p, hp, h⟩ := used x.val x.isLt
    let i : I := ⟨j, hj⟩
    exact ⟨i, ⟨p, (len i) ▸ hp⟩, Fin.ext h⟩
  · intro A hA
    let B (x : ℕ) := if h : x < C.length then A ⟨x, h⟩ != (f x % 2 == 1) else false
    have evalLit (i : I) (p : Pos) :
        (B (code i p / 2) != (code i p % 2 == 1)) = A (u i p) := by
      simp [B, (u i p).isLt, (projectLit (imageLit i p)).2, u]
    apply bad
    refine ⟨B, ?_⟩
    intro j hj
    let i : I := ⟨j, hj⟩
    obtain ⟨p, q, h⟩ := hA i
    refine ⟨p.val, fits i p, q.val, fits i q, ?_⟩
    change (B (code i p / 2) != (code i p % 2 == 1)) ≠ (B (code i q / 2) != (code i q % 2 == 1))
    rwa [evalLit, evalLit]

end PEqualNP.Outside.L_lib_25896

open PEqualNP.Outside.L_lib_25896 in
theorem PEqualNP.Outside.L_lib_25896 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 4, 20], [22, 8, 4], [24, 26, 28], [24, 20, 8], [22, 28, 16], [0, 6, 28], [0, 26, 8], [4, 30, 6], [2, 28, 30], [4, 32, 26], [0, 12, 22], [2, 14, 18], [4, 16, 24], [10, 30, 12], [6, 20, 34], [10, 32, 24], [34, 36, 18], [26, 38, 36], [30, 32, 20], [26, 12, 2], [34, 14, 4], [36, 28, 4], [38, 12, 8]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 26) := by
  intro claim
  obtain ⟨C, f, ⟨⟨bounds, used⟩, bad, _, mapped⟩, size⟩ := claim base rfl
  exact noFold C f bounds used bad mapped size
