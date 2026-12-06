import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25899

private def rows : List (List ℕ) :=
  [[1, 2, 5], [6, 9, 2], [10, 13, 14], [16, 18, 21], [6, 12, 23], [18, 15, 24],
   [11, 19, 6], [24, 27, 12], [29, 6, 20], [31, 11, 4], [11, 3, 32], [35, 36, 0],
   [38, 40, 6], [43, 21, 19], [31, 44, 34], [36, 15, 38], [29, 35, 42], [25, 27, 39],
   [36, 20, 39], [44, 37, 16], [23, 20, 24], [45, 19, 29], [46, 36, 24], [43, 21, 11],
   [28, 39, 10], [7, 28, 46], [41, 35, 38], [8, 44, 32]]

private abbrev Slot := Fin 28 × Fin 3

private def lit (t : Slot) := (rows.getD t.1.val []).getD t.2.val 0
private def baseVar (t : Slot) := lit t / 2
private def signed (b : Bool) (l : ℕ) := b != (l % 2 == 1)
private def mixed (u : Fin 3 → Bool) := ∃ p q, u p ≠ u q

private def repairs : List ℕ :=
  [1918850, 1853328, 13641280, 13640800, 12591720, 2118168, 9511520, 12591656, 8466024,
   1918854, 1918848, 14848044, 10044712, 13639776, 1951622, 12597992, 15736928, 13633024,
   5514592, 13641056, 12593768, 9512288, 12860136, 5513920, 8482408, 10044704, 8996136, 1853312]

private def repair (d : Fin 28) := (repairs.getD d.val 0).testBit

private theorem deletion_cert : ∀ d c : Fin 28, c ≠ d →
    mixed (fun p => signed (repair d (baseVar (c,p))) (lit (c,p))) := by
  unfold mixed
  decide +kernel

private def slot (n : ℕ) : Slot := (Fin.ofNat 28 (n / 3), Fin.ofNat 3 n)

private def tree : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (1, 14923887),
   (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0),
   (38, 15114340), (7, 15631100), (14, 0), (19, 14848009), (46, 6046976), (17, 0),
   (6, 13741671), (10, 14397031), (38, 14848001), (17, 6266343), (22, 0), (7, 7264764),
   (24, 0), (20, 9416703), (55, 9110057), (27, 0), (18, 14858297), (2, 1929174),
   (18, 14858303), (1, 14858367), (32, 0), (33, 0), (34, 0), (0, 1929171),
   (36, 0), (37, 0), (3, 1863640), (39, 0), (11, 3137439), (19, 3137439),
   (27, 1961942), (43, 0), (49, 14684201), (67, 1656096), (8, 9531355), (36, 7311655),
   (24, 9433087), (33, 2060243), (39, 7715302), (17, 6274535), (22, 1671123), (36, 7322087),
   (45, 1343448), (40, 5619174), (36, 15437863), (63, 9512288), (45, 2620127), (9, 13745511),
   (14, 15641340), (26, 4183447), (17, 4183447), (43, 6090710), (19, 7264927), (72, 6030976),
   (66, 0), (34, 15120508), (21, 15119007), (50, 11263295), (55, 11263295), (18, 11263295),
   (24, 9531263), (36, 7246231), (6, 9531259), (38, 6732511), (72, 10055635), (66, 10055031),
   (37, 7781079), (49, 7781078), (47, 9002907), (4, 14923903), (63, 14923903), (32, 14923903)]

private def edge (a : Slot) := tree.getD (3 * a.1.val + a.2.val) (0, 0)
private def parent (a : Slot) := slot (edge a).1
private def mask (a : Slot) := (edge a).2

private def clue (a t : Slot) : Option Bool :=
  if t = a then some (signed false (lit t))
  else if t = parent a then some (signed true (lit t))
  else if baseVar t = baseVar a then none
  else some (signed ((mask a).testBit (baseVar t)) (lit t))

set_option maxHeartbeats 0 in
private theorem edge_cert : ∀ a : Slot, a ≠ parent a →
    baseVar (parent a) = baseVar a ∧ ∀ d : Fin 28,
      (∃ p : Fin 3, clue a (d,p) = some false) ∧ (∃ q : Fin 3, clue a (d,q) = some true) := by
  decide +kernel

private def root (v : Fin 24) : Slot := slot (([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14,
  17, 22, 24, 27, 32, 33, 34, 36, 37, 39, 43, 66] : List ℕ).getD v.val 0)

private theorem root_cert : ∀ t : Slot,
    parent (parent (parent (parent t))) = root (Fin.ofNat 24 (baseVar t)) := by
  decide +kernel

private structure Cover (n : ℕ) where
  row : Fin n → Fin 28
  pick : Fin n → Fin 3 → Fin n
  label : Fin n → ℕ
  aligned : ∀ c p, label (pick c p) = baseVar (row c, p)
  used : ∀ w, ∃ c p, pick c p = w
  blocked : ∀ B : Fin n → Bool,
    ¬ ∀ c, mixed (fun p => signed (B (pick c p)) (lit (row c, p)))

private theorem rigid (X : Slot → Fin 28) (label : Fin 28 → ℕ)
    (align : ∀ t, label (X t) = baseVar t)
    (blocked : ∀ B : Fin 28 → Bool, ¬ ∀ d, mixed (fun p => signed (B (X (d,p))) (lit (d,p)))) :
    ∀ a, X a = X (parent a) := by
  intro a
  by_contra hne
  have ha : a ≠ parent a := fun h => hne (congrArg X h)
  obtain ⟨same, colors⟩ := edge_cert a ha
  let B (w : Fin 28) := if label w = baseVar a then decide (w = X (parent a))
    else (mask a).testBit (label w)
  have realizes (t : Slot) (b : Bool) (h : clue a t = some b) : signed (B (X t)) (lit t) = b := by
    unfold clue at h
    split at h
    · rename_i ht
      subst t
      simpa [B, align, hne] using Option.some.inj h
    · split at h
      · rename_i ht
        subst t
        simpa [B, align, same] using Option.some.inj h
      · split at h
        · contradiction
        · rename_i hv
          simpa [B, align, hv] using Option.some.inj h
  apply blocked B
  intro d
  obtain ⟨⟨p,hp⟩, ⟨q,hq⟩⟩ := colors d
  refine ⟨p, q, ?_⟩
  dsimp only
  rw [realizes _ _ hp, realizes _ _ hq]
  decide

private theorem noCover {n : ℕ} (C : Cover n) (hn : n ≤ 28) : False := by
  classical
  have onto : Function.Surjective C.row := by
    intro d
    by_contra hd
    apply C.blocked (fun w => repair d (C.label w))
    intro c
    simpa only [C.aligned] using deletion_cert d (C.row c) (fun h => hd ⟨c,h⟩)
  have hn' : 28 ≤ n := by simpa using Fintype.card_le_of_surjective _ onto
  obtain rfl : n = 28 := Nat.le_antisymm hn hn'
  let e : Fin 28 ≃ Fin 28 := Equiv.ofBijective C.row onto.bijective_of_finite
  let X (t : Slot) := C.pick (e.symm t.1) t.2
  have align (t : Slot) : C.label (X t) = baseVar t := by
    change C.label (C.pick (e.symm t.1) t.2) = _
    rw [C.aligned]
    change baseVar (e (e.symm t.1), t.2) = baseVar t
    rw [e.apply_symm_apply]
  have blocked (B : Fin 28 → Bool) :
      ¬ ∀ d, mixed (fun p => signed (B (X (d,p))) (lit (d,p))) := by
    intro h
    apply C.blocked B
    intro c
    change mixed (fun p => signed (B (C.pick c p)) (lit (e c, p)))
    simpa only [X, e.symm_apply_apply] using h (e c)
  have eq := rigid X C.label align blocked
  have small : Function.Surjective (fun v : Fin 24 => X (root v)) := by
    intro w
    obtain ⟨c,p,hw⟩ := C.used w
    let t : Slot := (e c, p)
    have ht : X t = w := by simpa [X, t] using hw
    refine ⟨Fin.ofNat 24 (baseVar t), ?_⟩
    change X (root (Fin.ofNat 24 (baseVar t))) = w
    rw [← root_cert t, ← eq, ← eq, ← eq, ← eq]
    exact ht
  have impossible : 28 ≤ 24 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ small
  omega

private def img (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem img_var (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

private theorem img_sign (b : Bool) (f : ℕ → ℕ) (l : ℕ) :
    signed (signed b (f (l / 2))) l = signed b (img f l) := by
  have parity : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold img; omega
  unfold signed
  rw [parity]
  rcases Nat.mod_two_eq_zero_or_one (f (l / 2)) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one l with k | k <;> rw [h, k] <;> cases b <;> rfl

private theorem row_size : ∀ d : Fin 28, (rows.getD d.val []).length = 3 := by decide +kernel

private theorem map_at (K : List ℕ) (u : ℕ → ℕ) {p : ℕ} (h : p < K.length) :
    (K.map u).getD p 0 = u (K.getD p 0) := by
  rw [List.getD_eq_getElem _ _ (show p < (K.map u).length by simpa using h),
    List.getD_eq_getElem _ _ h, List.getElem_map]

private def good (K : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p, p < K.length ∧ ∃ q, q < K.length ∧
    signed (A (K.getD p 0 / 2)) (K.getD p 0) ≠ signed (A (K.getD q 0 / 2)) (K.getD q 0)

private theorem noFold (Cp : List (List ℕ)) (f : ℕ → ℕ)
    (bound : ∀ c, c < Cp.length → ∀ p, p < (Cp.getD c []).length →
      (Cp.getD c []).getD p 0 / 2 < Cp.length)
    (used : ∀ w, w < Cp.length → ∃ c, c < Cp.length ∧ ∃ p, p < (Cp.getD c []).length ∧
      (Cp.getD c []).getD p 0 / 2 = w)
    (bad : ¬ ∃ A, ∀ c, c < Cp.length → good (Cp.getD c []) A)
    (onto : ∀ c, c < Cp.length → ∃ d, d < rows.length ∧ (Cp.getD c []).map (img f) = rows.getD d [])
    (hn : Cp.length ≤ 28) : False := by
  classical
  let R (c : Fin Cp.length) := Cp.getD c.val []
  have maps (c : Fin Cp.length) : ∃ d : Fin 28, (R c).map (img f) = rows.getD d.val [] := by
    obtain ⟨d, hd, he⟩ := onto c c.isLt
    exact ⟨⟨d, hd⟩, he⟩
  choose g hg using maps
  have len (c : Fin Cp.length) : (R c).length = 3 := by
    simpa only [List.length_map, row_size] using congrArg List.length (hg c)
  have hp (c : Fin Cp.length) (p : Fin 3) : p.val < (R c).length := (len c).symm ▸ p.isLt
  let pick (c : Fin Cp.length) (p : Fin 3) : Fin Cp.length :=
    ⟨(R c).getD p.val 0 / 2, bound c c.isLt p (hp c p)⟩
  have readLit (c : Fin Cp.length) (p : Fin 3) : img f ((R c).getD p.val 0) = lit (g c,p) := by
    change _ = (rows.getD (g c).val []).getD p.val 0
    rw [← hg c, map_at _ _ (hp c p)]
  apply noCover (n := Cp.length) _ hn
  refine { row := g, pick := pick, label := fun w => f w.val / 2,
           aligned := ?_, used := ?_, blocked := ?_ }
  · intro c p
    exact (img_var f _).symm.trans (congrArg (· / 2) (readLit c p))
  · intro w
    obtain ⟨c, hc, p, hpos, he⟩ := used w w.isLt
    let i : Fin Cp.length := ⟨c,hc⟩
    have hl : (Cp.getD c []).length = 3 := len i
    exact ⟨i, ⟨p, hl ▸ hpos⟩, Fin.ext he⟩
  · intro B hm
    let A (v : ℕ) := signed (if h : v < Cp.length then B ⟨v,h⟩ else false) (f v)
    apply bad
    refine ⟨A, fun c hc => ?_⟩
    let i : Fin Cp.length := ⟨c,hc⟩
    obtain ⟨p,q,hpq⟩ := hm i
    have valEq (j : Fin 3) : signed (A ((R i).getD j.val 0 / 2)) ((R i).getD j.val 0) =
        signed (B (pick i j)) (lit (g i,j)) := by
      have hlt : (R i).getD j.val 0 / 2 < Cp.length := (pick i j).isLt
      simp only [A, dite_eq_left hlt, img_sign, readLit, pick]
    exact ⟨p.val, hp i p, q.val, hp i q, fun e => hpq ((valEq p).symm.trans (e.trans (valEq q)))⟩

end PEqualNP.Outside.L_lib_25899

open PEqualNP.Outside.L_lib_25899 in
theorem PEqualNP.Outside.L_lib_25899 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 2, 5], [6, 9, 2], [10, 13, 14], [16, 18, 21], [6, 12, 23], [18, 15, 24], [11, 19, 6], [24, 27, 12], [29, 6, 20], [31, 11, 4], [11, 3, 32], [35, 36, 0], [38, 40, 6], [43, 21, 19], [31, 44, 34], [36, 15, 38], [29, 35, 42], [25, 27, 39], [36, 20, 39], [44, 37, 16], [23, 20, 24], [45, 19, 29], [46, 36, 24], [43, 21, 11], [28, 39, 10], [7, 28, 46], [41, 35, 38], [8, 44, 32]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 28) := by
  intro h
  obtain ⟨Cp, f, hf, hn⟩ := h rows rfl
  exact noFold Cp f hf.1.1 hf.1.2 hf.2.1 hf.2.2.2 hn
