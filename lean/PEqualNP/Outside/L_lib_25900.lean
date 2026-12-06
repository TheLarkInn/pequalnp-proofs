import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25900

abbrev Row := Fin 39
abbrev Slot := Row × Fin 3

def original : List (List ℕ) := [
  [0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29],
  [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45],
  [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25],
  [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25],
  [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15],
  [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35],
  [38, 24, 52], [55, 48, 13], [37, 31, 41]]

def literal (s : Slot) : ℕ := (original.getD s.1.val []).getD s.2.val 0
def vertex (s : Slot) : ℕ := literal s / 2
def signed (s : Slot) (b : Bool) := b != (literal s % 2 == 1)

abbrev both {α : Type} (g : Fin 3 → α) (a b : α) : Prop :=
  (∃ p, g p = a) ∧ ∃ q, g q = b

def deletion (d : Row) : ℕ := [
  43177578, 72114356, 72116412, 80102420, 93079660, 9597032, 348538132, 76964068,
  226238596, 225190020, 36235320, 72116284, 15872160, 36876960, 72114340, 93479108,
  36843680, 93077612, 25972840, 348591872, 493691268, 80896148, 67921980, 142323590,
  43177582, 348603668, 439064320, 217247382, 80102932, 93077700, 7483552, 499455744,
  76701924, 150083200, 141276928, 93470916, 523081472, 97271956, 25710696].getD d.val 0

theorem deletionOK : ∀ d r : Row, r ≠ d →
    both (fun p => signed (r,p) ((deletion d).testBit (vertex (r,p)))) false true := by
  decide +kernel

def edges : Array (Slot × ℕ) := ([
  ((20,2),43177578), ((13,1),493693333), ((0,2),0),
  ((2,2),72116404), ((14,0),429070155), ((21,0),160568910),
  ((37,2),142327726), ((2,1),0), ((2,2),0),
  ((6,2),377898000), ((3,1),0), ((35,1),527278993),
  ((13,1),93079660), ((4,1),0), ((4,2),0),
  ((36,1),520982299), ((35,0),527271808), ((5,2),0),
  ((13,2),377898256), ((6,1),0), ((6,2),0),
  ((21,0),455710464), ((26,0),455710464), ((7,2),0),
  ((13,0),360990831), ((13,1),5777572), ((8,2),0),
  ((12,2),51122280), ((8,2),52236904), ((9,2),0),
  ((5,0),305002809), ((2,1),372107705), ((33,1),164763334),
  ((2,1),80570556), ((11,1),0), ((11,2),0),
  ((35,0),527222160), ((12,1),0), ((5,2),9599087),
  ((13,0),0), ((13,1),0), ((13,2),0),
  ((14,0),0), ((37,2),217247366), ((12,2),319639929),
  ((26,0),438933280), ((35,0),438933280), ((15,2),0),
  ((13,2),443791249), ((35,0),502056340), ((16,2),0),
  ((4,1),365776220), ((2,2),142327726), ((36,1),93077612),
  ((36,2),25972840), ((18,1),0), ((30,1),25972840),
  ((19,0),0), ((28,2),377952016), ((35,1),527229329),
  ((34,2),217247383), ((35,1),493691268), ((20,2),0),
  ((21,0),0), ((35,1),376234385), ((15,2),97937631),
  ((4,2),76376188), ((16,2),101541948), ((11,2),80570428),
  ((6,2),394547577), ((26,2),142323590), ((17,2),142327718),
  ((36,1),493691281), ((0,2),493693333), ((16,2),527247761),
  ((6,1),242216596), ((13,0),454891883), ((3,1),529865579),
  ((26,0),0), ((13,0),186456683), ((26,2),0),
  ((14,0),319623545), ((13,1),319623531), ((20,2),217247383),
  ((13,2),83027668), ((3,1),456768491), ((5,2),305002809),
  ((8,2),37413092), ((37,2),171096619), ((2,1),142327726),
  ((13,0),1784431), ((16,2),34814571), ((12,1),485732247),
  ((33,1),499991956), ((13,1),453843259), ((19,0),188279039),
  ((36,2),455972608), ((21,0),460169019), ((7,2),81160447),
  ((35,0),502089108), ((33,1),0), ((13,2),452171680),
  ((8,2),52236648), ((9,2),485683095), ((26,2),409714478),
  ((35,0),0), ((35,1),0), ((26,0),443268923),
  ((13,0),14313727), ((36,1),0), ((36,2),0),
  ((19,0),527296913), ((15,2),234024646), ((4,2),394545273),
  ((18,1),294474105), ((16,0),294244729), ((8,2),26824825)] : List (Slot × ℕ)).toArray

def edge (x : Slot) := edges.getD (3 * x.1.val + x.2.val) ((0,0),0)
def parent (x : Slot) := (edge x).1

def root (k : Fin 32) : Slot := [
  (20,2), (13,1), (0,2), (2,2), (14,0), (21,0), (4,2), (2,1),
  (6,2), (9,2), (3,1), (35,1), (11,1), (4,1), (36,1), (35,0),
  (5,2), (13,2), (6,1), (26,0), (7,2), (18,1), (13,0), (8,2),
  (33,1), (11,2), (12,1), (15,2), (16,2), (36,2), (19,0), (26,2)].getD k.val (0,0)

theorem rootsCover : ∀ x : Slot, ∃ k, root k = parent (parent x) := by
  decide +kernel

def fixedValue (x t : Slot) : Option Bool :=
  if vertex t = vertex x then
    if t = x then some (signed t true)
    else if t = parent x then some (signed t false)
    else none
  else some (signed t ((edge x).2.testBit (vertex t)))

theorem edgeOK : ∀ x : Slot, x ≠ parent x → ∀ r : Row,
    both (fun p => fixedValue x (r,p)) (some false) (some true) := by
  decide +kernel

theorem forced {m : ℕ} (u : Slot → Fin m) (proj : Fin m → ℕ)
    (image : ∀ t, proj (u t) = vertex t)
    (bad : ∀ B : Fin m → Bool, ¬ ∀ r : Row,
      both (fun p => signed (r,p) (B (u (r,p)))) false true) (x : Slot) :
    u x = u (parent x) := by
  by_contra neq
  have ne : x ≠ parent x := fun h => neq (congrArg u h)
  let B (j : Fin m) :=
    if proj j = vertex x then decide (j = u x) else (edge x).2.testBit (proj j)
  have sound (t : Slot) (b : Bool) (h : fixedValue x t = some b) : signed t (B (u t)) = b := by
    by_cases hv : vertex t = vertex x
    · by_cases hx : t = x
      · subst t
        simpa [fixedValue, B, image] using h
      · by_cases hp : t = parent x
        · have hn : u t ≠ u x := by rw [hp]; exact Ne.symm neq
          simp only [fixedValue, ite_eq_left hv, ite_eq_right hx, ite_eq_left hp, Option.some.injEq] at h
          simpa [B, image, hv, hn] using h
        · simp only [fixedValue, ite_eq_left hv, ite_eq_right hx, ite_eq_right hp] at h
          cases h
    · simpa [fixedValue, B, image, hv] using h
  apply bad B
  intro r
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := edgeOK x ne r
  exact ⟨⟨p,sound _ _ hp⟩,⟨q,sound _ _ hq⟩⟩

theorem noLift {m : ℕ} (cap : m ≤ 39) (row : Fin m → Row)
    (copy : Fin m → Fin 3 → Fin m) (proj : Fin m → ℕ)
    (used : ∀ j, ∃ c p, copy c p = j)
    (lands : ∀ c p, proj (copy c p) = vertex (row c,p))
    (bad : ∀ B : Fin m → Bool, ¬ ∀ c,
      both (fun p => signed (row c,p) (B (copy c p))) false true) : False := by
  classical
  have allRows : Function.Surjective row := by
    intro d
    by_contra missing
    apply bad (fun j => (deletion d).testBit (proj j))
    intro c
    have ne : row c ≠ d := fun h => missing ⟨c,h⟩
    simpa only [lands] using deletionOK d (row c) ne
  have lower : 39 ≤ m := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective row allRows
  let e := Equiv.ofBijective row ((Fintype.bijective_iff_surjective_and_card row).2
    ⟨allRows, by simpa only [Fintype.card_fin] using le_antisymm cap lower⟩)
  let u (x : Slot) := copy (e.symm x.1) x.2
  have here (c : Fin m) (p : Fin 3) : u (row c,p) = copy c p :=
    congrArg (fun i => copy i p) (e.symm_apply_apply c)
  have image (t : Slot) : proj (u t) = vertex t := by
    obtain ⟨r,p⟩ := t
    change proj (copy (e.symm r) p) = _
    rw [lands, show row (e.symm r) = r from e.apply_symm_apply r]
  have same (x : Slot) : u x = u (parent x) := by
    apply forced u proj image _ x
    intro B h
    apply bad B
    intro c
    simpa only [here] using h (row c)
  have few : Function.Surjective (fun k : Fin 32 => u (root k)) := by
    intro j
    obtain ⟨c,p,hj⟩ := used j
    let x : Slot := (row c,p)
    obtain ⟨k,hk⟩ := rootsCover x
    refine ⟨k,?_⟩
    calc
      u (root k) = u (parent (parent x)) := congrArg u hk
      _ = u x := ((same x).trans (same (parent x))).symm
      _ = copy c p := here c p
      _ = j := hj
  have upper : m ≤ 32 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ few
  omega

def img (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def nae (C : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p : ℕ, p < (C.getD c []).length ∧ ∃ q : ℕ, q < (C.getD c []).length ∧
    (A ((C.getD c []).getD p 0 / 2) != ((C.getD c []).getD p 0 % 2 == 1)) ≠
    (A ((C.getD c []).getD q 0 / 2) != ((C.getD c []).getD q 0 % 2 == 1))

theorem rowLength : ∀ r : Row, (original.getD r.val []).length = 3 := by decide +kernel

theorem imageVertex {a l t : ℕ} (h : 2 * (a / 2) + (a % 2 + l % 2) % 2 = t) :
    a / 2 = t / 2 := by omega

theorem imageSign {a l t : ℕ} (h : 2 * (a / 2) + (a % 2 + l % 2) % 2 = t) (b : Bool) :
    ((b != (a % 2 == 1)) != (l % 2 == 1)) = (b != (t % 2 == 1)) := by
  have ht : t % 2 = (a % 2 + l % 2) % 2 := by omega
  rw [ht]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> cases b <;> simp [ha,hl]

theorem noCandidate (C : List (List ℕ)) (f : ℕ → ℕ) (cap : C.length ≤ 39)
    (square : (∀ c < C.length, ∀ p < (C.getD c []).length,
        (C.getD c []).getD p 0 / 2 < C.length) ∧
      (∀ j < C.length, ∃ c < C.length, ∃ p < (C.getD c []).length,
        (C.getD c []).getD p 0 / 2 = j))
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c < C.length, nae C A c)
    (maps : ∀ c < C.length, ∃ d < original.length,
      (C.getD c []).map (img f) = original.getD d []) : False := by
  classical
  have chooseRow (c : Fin C.length) : ∃ r : Row,
      (C.getD c.val []).map (img f) = original.getD r.val [] := by
    obtain ⟨d,hd,h⟩ := maps c.val c.isLt
    exact ⟨⟨d,hd⟩,h⟩
  choose row hrow using chooseRow
  have len (c : Fin C.length) : (C.getD c.val []).length = 3 := by
    simpa only [List.length_map, rowLength] using congrArg List.length (hrow c)
  have pos (c : Fin C.length) (p : Fin 3) : p.val < (C.getD c.val []).length := by
    rw [len]
    exact p.isLt
  let lit (c : Fin C.length) (p : Fin 3) := (C.getD c.val []).getD p.val 0
  let copy (c : Fin C.length) (p : Fin 3) : Fin C.length :=
    ⟨lit c p / 2, square.1 c.val c.isLt p.val (pos c p)⟩
  let proj (j : Fin C.length) := f j.val / 2
  have word (c : Fin C.length) (p : Fin 3) : img f (lit c p) = literal (row c,p) := by
    have h := congrArg (fun xs : List ℕ => xs.getD p.val 0) (hrow c)
    change ((C.getD c.val []).map (img f)).getD p.val 0 = literal (row c,p) at h
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using pos c p),
      List.getElem_map] at h
    change img f ((C.getD c.val []).getD p.val 0) = _
    rw [List.getD_eq_getElem _ _ (pos c p)]
    exact h
  have used (j : Fin C.length) : ∃ c p, copy c p = j := by
    obtain ⟨i,hi,t,ht,h⟩ := square.2 j.val j.isLt
    let c : Fin C.length := ⟨i,hi⟩
    have hlen : (C.getD i []).length = 3 := len c
    exact ⟨c,⟨t,by omega⟩,Fin.ext h⟩
  apply noLift cap row copy proj used (fun c p => imageVertex (word c p))
  intro B colors
  apply bad
  let A (v : ℕ) := if hv : v < C.length then B ⟨v,hv⟩ != (f v % 2 == 1) else false
  have value (c : Fin C.length) (p : Fin 3) :
      (A (lit c p / 2) != (lit c p % 2 == 1)) = signed (row c,p) (B (copy c p)) := by
    have hv : lit c p / 2 < C.length := (copy c p).isLt
    simp only [A, dite_eq_left hv]
    exact imageSign (word c p) _
  refine ⟨A, fun i hi => ?_⟩
  let c : Fin C.length := ⟨i,hi⟩
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := colors c
  refine ⟨p.val,pos c p,q.val,pos c q,?_⟩
  change (A (lit c p / 2) != (lit c p % 2 == 1)) ≠ (A (lit c q / 2) != (lit c q % 2 == 1))
  simp only [value, hp, hq]
  decide

end PEqualNP.Outside.L_lib_25900

theorem PEqualNP.Outside.L_lib_25900 : (¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 39)) := by
  intro claim
  obtain ⟨C,f,⟨square,bad,_,maps⟩,cap⟩ := claim PEqualNP.Outside.L_lib_25900.original rfl
  exact PEqualNP.Outside.L_lib_25900.noCandidate C f cap square bad maps
