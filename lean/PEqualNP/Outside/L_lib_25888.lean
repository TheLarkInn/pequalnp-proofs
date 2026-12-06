import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25888

private abbrev Row := Fin 24
private abbrev Col := Fin 3
private abbrev Pos := Row × Col
private abbrev Mixed (v : Col → Bool) := ∃ p q : Col, v p ≠ v q

private def target : List (List ℕ) :=
  [[1,3,5], [6,8,11], [12,11,15], [16,2,18], [4,12,21], [3,1,22],
   [1,17,8], [1,9,19], [24,12,23], [23,21,13], [3,27,29], [21,14,7],
   [6,29,5], [1,30,33], [26,25,34], [25,3,14], [1,36,9], [34,13,32],
   [28,18,33], [27,31,38], [3,26,18], [39,37,25], [4,31,1], [37,32,2]]

private def base (i : Pos) := (target.getD i.1.val []).getD i.2.val 0
private def varAt (i : Pos) := base i / 2
private def signAt (i : Pos) := base i % 2 == 1
private def bitVal (m : ℕ) (i : Pos) := m.testBit (varAt i) != signAt i
private def position (n : ℕ) : Pos :=
  (⟨n / 3 % 24, Nat.mod_lt _ (by decide)⟩, ⟨n % 3, Nat.mod_lt _ (by decide)⟩)

private theorem width : ∀ d : Row, (target.getD d.val []).length = 3 := by decide +kernel

private theorem distinct : ∀ d : Row, ∀ p q : Col,
    varAt (d,p) = varAt (d,q) → p = q := by decide +kernel

private def repair (c : Row) : ℕ :=
  [14479,395875,395843,13317,13714,394947,13573,395891,136898,138946,30859,14467,
   14475,169606,120460,14339,13589,251532,153229,391485,13829,132802,13588,219850].getD c.val 0

private theorem repairs : ∀ c d : Row, d ≠ c → Mixed (fun p => bitVal (repair c) (d,p)) := by
  decide +kernel

private def forest : List (ℕ × ℕ × ℕ) :=
  [(0,0,0), (1,0,0), (2,0,0), (3,0,0),
   (4,0,0), (5,0,0), (6,0,0), (5,395843,395875),
   (8,0,0), (9,0,0), (1,14477,14479), (11,0,0),
   (66,13714,13718), (25,136834,136898), (14,0,0), (15,0,0),
   (48,394947,394946), (17,0,0), (18,0,0), (9,13573,13317),
   (20,0,0), (18,395891,395890), (4,395891,395875), (62,395891,395379),
   (24,0,0), (6,395779,395843), (27,136898,138946), (17,396995,394947),
   (33,138946,137922), (13,138946,138882), (10,30859,30857), (31,0,0),
   (32,0,0), (14,14467,15491), (8,395971,395843), (36,14467,14475),
   (3,395883,395875), (32,14475,30859), (2,14475,14479), (0,170638,170639),
   (40,0,0), (41,0,0), (61,401778,393586), (45,382605,378509),
   (44,0,0), (24,276483,272387), (10,14339,14337), (34,14339,14467),
   (68,13589,13588), (49,0,0), (20,13589,13573), (44,251532,120460),
   (25,251532,251596), (56,251533,185997), (32,153229,136845), (11,153229,152717),
   (41,154217,219753), (42,391485,383293), (40,391485,358717), (59,0,0),
   (46,14849,14851), (31,144901,136709), (11,13829,13317), (59,132802,657090),
   (49,132802,394946), (24,132802,136898), (38,14990,14986), (40,136838,169606),
   (0,14990,14991), (49,275733,13589), (56,219850,154314), (46,276753,276755)]

private def edge (i : Pos) := forest.getD (3 * i.1.val + i.2.val) (0,0,0)
private def parent (i : Pos) := position (edge i).1
private def before (i : Pos) := (edge i).2.1
private def afterBit (i : Pos) := (edge i).2.2

private theorem edgeFacts : ∀ i : Pos, i = parent i ∨
    varAt (parent i) = varAt i ∧
    (∀ d : Row, d ≠ i.1 → Mixed fun p => bitVal (before i) (d,p)) ∧
    (∀ d : Row, d ≠ (parent i).1 → Mixed fun p => bitVal (afterBit i) (d,p)) ∧
    (∀ z : Pos, varAt z ≠ varAt i →
      (before i).testBit (varAt z) = (afterBit i).testBit (varAt z)) := by
  decide +kernel

private def root (r : Fin 23) : Pos :=
  position (([0,1,2,3,4,5,6,8,9,11,14,15,17,18,20,24,31,32,40,41,44,49,59] : List ℕ).getD r.val 0)

private theorem reaches : ∀ i : Pos, ∃ r : Fin 23, parent (parent (parent i)) = root r := by
  decide +kernel

private theorem forced (g : Pos → ℕ) (orig : ℕ → ℕ)
    (aligned : ∀ z, orig (g z) = varAt z)
    (bad : ∀ B : ℕ → Bool, (∀ d : Row, Mixed fun p => B (g (d,p)) != signAt (d,p)) → False)
    (i : Pos) : g i = g (parent i) := by
  rcases edgeFacts i with hi | ⟨hv, hlo, hhi, elsewhere⟩
  · exact congrArg g hi
  by_contra ne
  let put (u : ℕ) := if u = g i then (afterBit i).testBit (orig u) else (before i).testBit (orig u)
  apply bad put
  intro d
  by_cases hits : ∃ p : Col, g (d,p) = g i
  · obtain ⟨p,hp⟩ := hits
    have ev : varAt (d,p) = varAt i := (aligned _).symm.trans ((congrArg orig hp).trans (aligned i))
    have uniq (q : Col) (eq : varAt (d,q) = varAt i) : q = p := distinct d q p (eq.trans ev.symm)
    have hd : d ≠ (parent i).1 := by
      intro h
      have same : (d,(parent i).2) = parent i := Prod.ext h rfl
      have hq := uniq (parent i).2 (by rw [same]; exact hv)
      exact ne (hp.symm.trans (congrArg g (show (d,p) = parent i by rw [← hq, same])))
    have agree (q : Col) : put (g (d,q)) = (afterBit i).testBit (varAt (d,q)) := by
      by_cases hit : g (d,q) = g i
      · simp only [put, ite_eq_left hit, aligned]
      · have diff : varAt (d,q) ≠ varAt i := fun e => hit (by rw [uniq q e]; exact hp)
        simpa only [put, ite_eq_right hit, aligned] using elsewhere (d,q) diff
    simpa only [bitVal, agree] using hhi d hd
  · have hd : d ≠ i.1 := fun h => hits ⟨i.2,congrArg g (Prod.ext h rfl)⟩
    have agree (q : Col) : put (g (d,q)) = (before i).testBit (varAt (d,q)) := by
      simp only [put, ite_eq_right (fun e => hits ⟨q,e⟩), aligned]
    simpa only [bitVal, agree] using hlo d hd

private theorem countCopies (g : Pos → ℕ) (along : ∀ i, g i = g (parent i))
    (used : ∀ v : Fin 24, ∃ z, g z = v.val) : False := by
  let f (r : Fin 23) : Fin 24 := ⟨g (root r) % 24, Nat.mod_lt _ (by decide)⟩
  have onto : Function.Surjective f := by
    intro v
    obtain ⟨z,hz⟩ := used v
    obtain ⟨r,hr⟩ := reaches z
    refine ⟨r, Fin.ext ?_⟩
    change g (root r) % 24 = v.val
    rw [← hr, ← along (parent (parent z)), ← along (parent z), ← along z, hz, Nat.mod_eq_of_lt v.isLt]
  have h : 24 ≤ 23 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f onto
  omega

private theorem noTable {n : ℕ} (dest : Fin n → Row) (copy : Fin n → Col → ℕ) (orig : ℕ → ℕ)
    (limit : n ≤ 24) (aligned : ∀ k p, orig (copy k p) = varAt (dest k,p))
    (used : ∀ v : Fin n, ∃ k p, copy k p = v.val)
    (bad : ∀ B : ℕ → Bool, (∀ k, Mixed fun p => B (copy k p) != signAt (dest k,p)) → False) :
    False := by
  classical
  have onto : Function.Surjective dest := by
    intro c
    by_contra miss
    apply bad (fun u => (repair c).testBit (orig u))
    intro k
    simpa only [aligned, bitVal] using repairs c (dest k) (fun e => miss ⟨k,e⟩)
  have hn : n = 24 := le_antisymm limit (by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective dest onto)
  subst n
  have inj := ((Fintype.bijective_iff_surjective_and_card dest).mpr ⟨onto,rfl⟩).1
  choose back right using onto
  have left (k) : back (dest k) = k := inj (right _)
  let g (z : Pos) := copy (back z.1) z.2
  have proj (z : Pos) : orig (g z) = varAt z := by
    simpa only [g, right] using aligned (back z.1) z.2
  have impossible (B : ℕ → Bool) (allRows : ∀ d : Row, Mixed fun p => B (g (d,p)) != signAt (d,p)) :
      False := by
    apply bad B
    intro k
    simpa only [g, left] using allRows (dest k)
  apply countCopies g (forced g orig proj impossible)
  intro v
  obtain ⟨k,p,h⟩ := used v
  exact ⟨(dest k,p), by simpa only [g, left] using h⟩

private def image (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
private def literal (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)
private def normalized (f : ℕ → ℕ) (B : ℕ → Bool) (u : ℕ) := B u != (f u % 2 == 1)

private theorem imageVar (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

private theorem evalNorm (f : ℕ → ℕ) (B : ℕ → Bool) (l : ℕ) :
    literal (normalized f B) l = (B (l / 2) != (image f l % 2 == 1)) := by
  have h : image f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold image; omega
  rw [h]
  unfold literal normalized
  rcases Nat.mod_two_eq_zero_or_one (f (l / 2)) with hf | hf <;>
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> rw [hf, hl] <;> cases B (l / 2) <;> rfl

private def good (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p < (F.getD c []).length, ∃ q < (F.getD c []).length,
    literal A ((F.getD c []).getD p 0) ≠ literal A ((F.getD c []).getD q 0)

private theorem noFold (F : List (List ℕ)) (f : ℕ → ℕ)
    (used : ∀ v < F.length, ∃ c < F.length, ∃ p < (F.getD c []).length, (F.getD c []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A, ∀ c < F.length, good F A c)
    (maps : ∀ c < F.length, ∃ d < target.length, (F.getD c []).map (image f) = target.getD d [])
    (limit : F.length ≤ 24) : False := by
  classical
  have matched (k : Fin F.length) : ∃ d : Row, (F.getD k.val []).map (image f) = target.getD d.val [] := by
    obtain ⟨d,hd,h⟩ := maps k.val k.isLt
    exact ⟨⟨d,hd⟩,h⟩
  choose dest proj using matched
  have len (k : Fin F.length) : (F.getD k.val []).length = 3 := by
    simpa only [List.length_map, width] using congrArg List.length (proj k)
  let src (k : Fin F.length) (p : Col) := (F.getD k.val []).getD p.val 0
  have bound (k : Fin F.length) (p : Col) : p.val < (F.getD k.val []).length := by
    rw [len]; exact p.isLt
  have imgHere (k : Fin F.length) (p : Col) : image f (src k p) = base (dest k,p) := by
    have hm : p.val < ((F.getD k.val []).map (image f)).length := by simpa only [List.length_map] using bound k p
    change image f ((F.getD k.val []).getD p.val 0) = (target.getD (dest k).val []).getD p.val 0
    rw [← proj k, List.getD_eq_getElem _ _ (bound k p), List.getD_eq_getElem _ _ hm, List.getElem_map]
  let copy (k : Fin F.length) (p : Col) := src k p / 2
  apply noTable dest copy (fun u => f u / 2) limit
  · intro k p
    exact (imageVar f (src k p)).symm.trans (congrArg (· / 2) (imgHere k p))
  · intro v
    obtain ⟨k,hk,p,hp,h⟩ := used v.val v.isLt
    exact ⟨⟨k,hk⟩,⟨p,hp.trans_le (len ⟨k,hk⟩).le⟩,h⟩
  · intro B hall
    apply bad
    refine ⟨normalized f B, fun d hd => ?_⟩
    let k : Fin F.length := ⟨d,hd⟩
    obtain ⟨p,q,ne⟩ := hall k
    have evalAt (t : Col) : literal (normalized f B) (src k t) = (B (copy k t) != signAt (dest k,t)) := by
      rw [evalNorm, imgHere]
      rfl
    exact ⟨p,bound k p,q,bound k q,fun e => ne ((evalAt p).symm.trans (e.trans (evalAt q)))⟩

end PEqualNP.Outside.L_lib_25888

open PEqualNP.Outside.L_lib_25888

theorem PEqualNP.Outside.L_lib_25888 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 3, 5], [6, 8, 11], [12, 11, 15], [16, 2, 18], [4, 12, 21], [3, 1, 22], [1, 17, 8], [1, 9, 19], [24, 12, 23], [23, 21, 13], [3, 27, 29], [21, 14, 7], [6, 29, 5], [1, 30, 33], [26, 25, 34], [25, 3, 14], [1, 36, 9], [34, 13, 32], [28, 18, 33], [27, 31, 38], [3, 26, 18], [39, 37, 25], [4, 31, 1], [37, 32, 2]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 24) := by
  intro claimed
  obtain ⟨F,f,⟨⟨_,used⟩,bad,_,maps⟩,limit⟩ := claimed target rfl
  exact noFold F f used bad maps limit
