import PEqualNP.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25902

private def rows : List (List ℕ) :=
  [[0,3,4], [6,9,11], [9,12,15], [17,19,2], [9,1,20], [14,22,24], [26,25,28],
   [1,20,31], [32,35,37], [39,16,41], [42,10,9], [28,32,44], [46,48,7], [51,53,54],
   [30,1,47], [31,51,44], [34,17,41], [56,3,58], [3,39,17], [33,42,12], [19,21,3],
   [25,18,49], [3,57,29], [21,35,61], [28,23,5], [36,24,29], [58,32,29], [37,16,19],
   [21,32,28], [47,39,7], [6,14,18], [63,5,61], [52,36,59], [26,56,50], [29,63,54],
   [24,37,52], [52,0,50], [38,32,1], [26,28,61]]

private abbrev R := Fin 39
private abbrev P := Fin 3
private abbrev Port := R × P

private def port (i : ℕ) : Port :=
  (⟨i / 3 % 39, Nat.mod_lt _ (by decide)⟩, ⟨i % 3, Nat.mod_lt _ (by decide)⟩)

private def lit (x : Port) := (rows.getD x.1.val []).getD x.2.val 0
private def key (x : Port) := lit x / 2
private def sign (l : ℕ) := l % 2 == 1

private def repair (d : R) : ℕ :=
  ([4014483970, 2932657392, 2934754448, 2513603368, 1686959236, 324141614, 315757062,
    2938915864, 2941649326, 2472151552, 1686959316, 1426598400, 1439214080, 1732780678,
    1430825472, 1430792704, 2471102976, 1128800902, 2513603112, 2934754512, 1422434432,
    1422436864, 1128802816, 2470971904, 634563118, 1862814208, 1107843584, 1863076352,
    582439686, 1439214120, 324141742, 4014482054, 1644714496, 1397238272, 1866998406,
    1422438912, 1355330048, 1689122004, 1397230080] : List ℕ).getD d 0

private theorem repaired : ∀ d r : R, r ≠ d → ∀ b : Bool, ∃ p : P,
    ((repair d).testBit (key (r,p)) != sign (lit (r,p))) = b := by decide +kernel

private structure Link where
  child : ℕ
  parent : ℕ
  mask : ℕ

private def links : List Link :=
  [⟨103, 93, 1866998406⟩, ⟨77, 72, 2941405742⟩, ⟨116, 71, 3544713728⟩,
   ⟨95, 71, 4014482054⟩, ⟨112, 57, 1689122004⟩, ⟨78, 98, 1107843584⟩,
   ⟨98, 53, 1665671814⟩, ⟨67, 100, 1128802816⟩, ⟨100, 51, 1397236358⟩,
   ⟨104, 41, 1866998406⟩, ⟨108, 96, 280483284⟩, ⟨107, 96, 1846041088⟩,
   ⟨96, 40, 1665671814⟩, ⟨110, 46, 280483284⟩, ⟨101, 46, 3746048512⟩,
   ⟨46, 39, 1699226246⟩, ⟨65, 37, 1422436864⟩, ⟨87, 36, 324141702⟩,
   ⟨44, 36, 1430825472⟩, ⟨47, 35, 1430792704⟩, ⟨86, 80, 2929148358⟩,
   ⟨68, 80, 1112029696⟩, ⟨80, 33, 2935457238⟩, ⟨58, 30, 2934754512⟩,
   ⟨50, 29, 2471102976⟩, ⟨111, 27, 1689122260⟩, ⟨88, 27, 324141702⟩,
   ⟨55, 27, 2471627304⟩, ⟨106, 26, 1687319302⟩, ⟨97, 26, 580014854⟩,
   ⟨81, 26, 2941387182⟩, ⟨75, 26, 789728046⟩, ⟨70, 48, 2470971904⟩,
   ⟨48, 25, 1691656582⟩, ⟨85, 24, 783761798⟩, ⟨79, 24, 888635782⟩,
   ⟨34, 24, 2935475480⟩, ⟨45, 23, 45602260⟩, ⟨42, 23, 2943142936⟩,
   ⟨114, 99, 1397230080⟩, ⟨99, 18, 315765254⟩, ⟨76, 105, 1862812292⟩,
   ⟨63, 19, 311624390⟩, ⟨105, 17, 634565166⟩, ⟨19, 17, 324145710⟩,
   ⟨73, 16, 634563118⟩, ⟨69, 84, 1687680382⟩, ⟨84, 22, 783761878⟩,
   ⟨22, 61, 1865174040⟩, ⟨61, 14, 1686958212⟩, ⟨92, 10, 324141742⟩,
   ⟨83, 10, 1863074438⟩, ⟨64, 10, 617783942⟩, ⟨60, 10, 1863076224⟩,
   ⟨82, 9, 1863076352⟩, ⟨56, 9, 2513603112⟩, ⟨49, 9, 2471102976⟩,
   ⟨28, 9, 2472151552⟩, ⟨15, 91, 634561070⟩, ⟨91, 8, 2934754320⟩,
   ⟨59, 7, 2934754512⟩, ⟨31, 5, 1686959316⟩, ⟨32, 12, 1686959316⟩,
   ⟨6, 12, 2934754448⟩, ⟨12, 4, 1686959332⟩, ⟨90, 38, 634561198⟩,
   ⟨38, 89, 1439214112⟩, ⟨89, 3, 1686959356⟩, ⟨94, 2, 4014482054⟩,
   ⟨74, 2, 2782046766⟩, ⟨52, 66, 884458964⟩, ⟨62, 11, 1846296708⟩,
   ⟨66, 1, 4014483968⟩, ⟨54, 1, 2513603112⟩, ⟨11, 1, 2471627560⟩,
   ⟨43, 21, 2325175673⟩, ⟨21, 109, 2938915864⟩, ⟨113, 0, 2471627307⟩,
   ⟨109, 0, 4014483971⟩, ⟨13, 0, 2501053051⟩]

private def stable (e : Link) (x : Port) : Prop :=
  x = port e.child ∨ x = port e.parent ∨ key x ≠ key (port e.child)

private def color (e : Link) (x : Port) : Bool :=
  (if x = port e.child then !(e.mask.testBit (key x)) else e.mask.testBit (key x)) != sign (lit x)

private theorem certified : ∀ e ∈ links, ∀ r : R, ∀ b : Bool,
    ∃ p : P, stable e (r,p) ∧ color e (r,p) = b := by
  unfold stable
  decide +kernel

private def collapse : List Link → Port → Port
  | [], x => x
  | e :: es, x => collapse es (if x = port e.child then port e.parent else x)

private def root (j : Fin 37) : Port := port (([0,1,2,3,4,5,7,8,9,10,14,16,17,18,20,
  23,24,25,26,27,29,30,33,35,36,37,39,40,41,51,53,57,71,72,93,102,115] : List ℕ).getD j 0)

private theorem rootsCover : ∀ x : Port, ∃ j : Fin 37, collapse links x = root j := by
  decide +kernel

private theorem collapse_eq (loc : Port → R) (es : List Link)
    (h : ∀ e ∈ es, loc (port e.child) = loc (port e.parent)) (x : Port) :
    loc (collapse es x) = loc x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    rw [collapse, ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    split
    · next he => exact (h e List.mem_cons_self).symm.trans (congrArg loc he.symm)
    · rfl

private theorem rigid (loc : Port → R) (decode : R → ℕ)
    (proj : ∀ x, decode (loc x) = key x) (uses : Function.Surjective loc)
    (bad : ∀ B : R → Bool, ¬ ∀ (r : R) (b : Bool), ∃ p : P,
      (B (loc (r,p)) != sign (lit (r,p))) = b) : False := by
  have forced (e : Link) (he : e ∈ links) : loc (port e.child) = loc (port e.parent) := by
    by_contra sep
    let paint (u : R) :=
      if u = loc (port e.child) then !(e.mask.testBit (decode u)) else e.mask.testBit (decode u)
    apply bad paint
    intro r b
    obtain ⟨p, hs, hb⟩ := certified e he r b
    let x : Port := (r,p)
    have same : loc x = loc (port e.child) ↔ x = port e.child := by
      refine ⟨fun eq => ?_, congrArg loc⟩
      rcases hs with h | h | h
      · exact h
      · exact (sep (eq.symm.trans (congrArg loc h))).elim
      · exact (h ((proj x).symm.trans ((congrArg decode eq).trans (proj _)))).elim
    refine ⟨p, ?_⟩
    change (paint (loc x) != sign (lit x)) = b
    simpa only [paint, proj, same, color] using! hb
  have onto : Function.Surjective (fun j : Fin 37 => loc (root j)) := by
    intro u
    obtain ⟨x, hx⟩ := uses u
    obtain ⟨j, hj⟩ := rootsCover x
    exact ⟨j, (congrArg loc hj.symm).trans ((collapse_eq loc links forced x).trans hx)⟩
  have h : 39 ≤ 37 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ onto
  omega

private theorem noLayout {n : ℕ} (hn : n ≤ 39) (row : Fin n → R)
    (v : Fin n → P → Fin n) (decode : Fin n → ℕ)
    (proj : ∀ i p, decode (v i p) = key (row i,p))
    (uses : ∀ u, ∃ i p, v i p = u)
    (bad : ∀ B : Fin n → Bool, ¬ ∀ (i : Fin n) (b : Bool), ∃ p : P,
      (B (v i p) != sign (lit (row i,p))) = b) : False := by
  classical
  have sur : Function.Surjective row := by
    intro d
    by_contra miss
    apply bad (fun u => (repair d).testBit (decode u))
    intro i b
    obtain ⟨p, hp⟩ := repaired d (row i) (fun h => miss ⟨i,h⟩) b
    exact ⟨p, by simpa only [proj] using hp⟩
  have hn' : 39 ≤ n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ sur
  obtain rfl : n = 39 := Nat.le_antisymm hn hn'
  let e : R ≃ R := Equiv.ofBijective row sur.bijective_of_finite
  let loc (x : Port) := v (e.symm x.1) x.2
  have inv (r : R) : row (e.symm r) = r := e.apply_symm_apply r
  apply rigid loc decode
  · rintro ⟨r,p⟩
    exact (proj _ p).trans (congrArg (fun s => key (s,p)) (inv r))
  · intro u
    obtain ⟨i,p,h⟩ := uses u
    exact ⟨(e i,p), by simpa only [loc, Equiv.symm_apply_apply] using h⟩
  · intro B h
    apply bad B
    intro i b
    obtain ⟨p,hp⟩ := h (e i) b
    refine ⟨p, ?_⟩
    change (B (v i p) != sign (lit (e i,p))) = b
    simpa only [loc, Equiv.symm_apply_apply] using hp

private def img (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem reorient (a : Bool) (f : ℕ → ℕ) (l : ℕ) :
    ((a != sign (f (l / 2))) != sign l) = (a != sign (img f l)) := by
  have h : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold img; omega
  have hv : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  unfold sign
  rw [h]
  rcases hv with hv | hv <;> rcases hl with hl | hl <;> rw [hv, hl] <;> cases a <;> rfl

private theorem rowLen : ∀ r : R, (rows.getD r.val []).length = 3 := by decide +kernel

private def good (ls : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p, p < ls.length ∧ ∃ q, q < ls.length ∧
    (A (ls.getD p 0 / 2) != sign (ls.getD p 0)) ≠ (A (ls.getD q 0 / 2) != sign (ls.getD q 0))

private theorem obstruction (F : List (List ℕ)) (f : ℕ → ℕ)
    (bound : ∀ i, i < F.length → ∀ p, p < (F.getD i []).length →
      (F.getD i []).getD p 0 / 2 < F.length)
    (uses : ∀ u, u < F.length → ∃ i, i < F.length ∧ ∃ p, p < (F.getD i []).length ∧
      (F.getD i []).getD p 0 / 2 = u)
    (bad : ¬ ∃ A, ∀ i, i < F.length → good (F.getD i []) A)
    (onto : ∀ i, i < F.length → ∃ d, d < rows.length ∧ (F.getD i []).map (img f) = rows.getD d [])
    (hn : F.length ≤ 39) : False := by
  classical
  let L (i : Fin F.length) := F.getD i.val []
  have maps (i : Fin F.length) : ∃ r : R, (L i).map (img f) = rows.getD r.val [] := by
    obtain ⟨d,hd,he⟩ := onto i i.isLt
    exact ⟨⟨d,hd⟩,he⟩
  choose row hrow using maps
  have len (i : Fin F.length) : (L i).length = 3 := by
    simpa only [List.length_map, rowLen] using congrArg List.length (hrow i)
  have inRow (i : Fin F.length) (p : P) : p.val < (L i).length := by
    rw [len]
    exact p.isLt
  let src (i : Fin F.length) (p : P) := (L i).getD p.val 0
  let v (i : Fin F.length) (p : P) : Fin F.length :=
    ⟨src i p / 2, bound i i.isLt p (inRow i p)⟩
  have image (i : Fin F.length) (p : P) : img f (src i p) = lit (row i,p) := by
    change img f ((L i).getD p.val 0) = (rows.getD (row i).val []).getD p.val 0
    rw [← hrow i, List.getD_eq_getElem (L i) 0 (inRow i p),
      List.getD_eq_getElem _ 0 (by simpa only [List.length_map] using inRow i p), List.getElem_map]
  apply noLayout hn row v (fun u => f u.val / 2)
  · intro i p
    change f (src i p / 2) / 2 = lit (row i,p) / 2
    rw [← image]
    unfold img
    omega
  · intro u
    obtain ⟨c,hc,p,hp,hu⟩ := uses u u.isLt
    let i : Fin F.length := ⟨c,hc⟩
    change p < (L i).length at hp
    rw [len] at hp
    exact ⟨i,⟨p,hp⟩,Fin.ext hu⟩
  · intro B hb
    let A (t : ℕ) := if ht : t < F.length then B ⟨t,ht⟩ != sign (f t) else false
    apply bad
    refine ⟨A, ?_⟩
    intro c hc
    let i : Fin F.length := ⟨c,hc⟩
    have eq (p : P) : (A (src i p / 2) != sign (src i p)) =
        (B (v i p) != sign (lit (row i,p))) := by
      rw [← image, show A (src i p / 2) = (B (v i p) != sign (f (src i p / 2))) from
        dite_eq_left (v i p).isLt]
      exact reorient _ _ _
    obtain ⟨p,hp⟩ := hb i false
    obtain ⟨q,hq⟩ := hb i true
    refine ⟨p, inRow i p, q, inRow i q, ?_⟩
    change (A (src i p / 2) != sign (src i p)) ≠ (A (src i q / 2) != sign (src i q))
    rw [eq, eq, hp, hq]
    decide

end PEqualNP.Outside.L_lib_25902

open PEqualNP.Outside.L_lib_25902

theorem PEqualNP.Outside.L_lib_25902 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [9, 12, 15], [17, 19, 2], [9, 1, 20], [14, 22, 24], [26, 25, 28], [1, 20, 31], [32, 35, 37], [39, 16, 41], [42, 10, 9], [28, 32, 44], [46, 48, 7], [51, 53, 54], [30, 1, 47], [31, 51, 44], [34, 17, 41], [56, 3, 58], [3, 39, 17], [33, 42, 12], [19, 21, 3], [25, 18, 49], [3, 57, 29], [21, 35, 61], [28, 23, 5], [36, 24, 29], [58, 32, 29], [37, 16, 19], [21, 32, 28], [47, 39, 7], [6, 14, 18], [63, 5, 61], [52, 36, 59], [26, 56, 50], [29, 63, 54], [24, 37, 52], [52, 0, 50], [38, 32, 1], [26, 28, 61]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 39) := by
  intro h
  obtain ⟨F, f, ⟨⟨bound, uses⟩, bad, _, onto⟩, hn⟩ := h rows rfl
  exact obstruction F f bound uses bad onto hn
