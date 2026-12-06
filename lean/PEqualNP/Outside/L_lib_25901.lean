import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25901

def base : List (List ℕ) :=
  [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25],
   [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24],
   [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34],
   [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32],
   [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28],
   [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]]

abbrev Row := Fin 34
abbrev Slot := Fin 3
abbrev Occ := Fin 102

def pos (c : Row) (p : Slot) : Occ := ⟨3 * c.val + p.val, by omega⟩
def rowOf (x : Occ) : Row := ⟨x.val / 3, by omega⟩
def slotOf (x : Occ) : Slot := ⟨x.val % 3, by omega⟩

theorem row_pos (c : Row) (p : Slot) : rowOf (pos c p) = c := by
  apply Fin.ext
  change (3 * c.val + p.val) / 3 = c.val
  omega

theorem slot_pos (c : Row) (p : Slot) : slotOf (pos c p) = p := by
  apply Fin.ext
  change (3 * c.val + p.val) % 3 = p.val
  omega

theorem pos_back (x : Occ) : pos (rowOf x) (slotOf x) = x := by
  apply Fin.ext
  change 3 * (x.val / 3) + x.val % 3 = x.val
  omega

def lit (x : Occ) : ℕ := (base.getD (rowOf x) []).getD (slotOf x) 0
def varOf (x : Occ) : ℕ := lit x / 2
def val (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)
def bit (m : ℕ) (x : Occ) : Bool := val m.testBit (lit x)
abbrev Mixed (s : Slot → Bool) : Prop := s 0 ≠ s 1 ∨ s 0 ≠ s 2

theorem width : ∀ c : Row, (base.getD c []).length = 3 := by decide +kernel

theorem distinctVars : ∀ (c : Row) (p q : Slot),
    varOf (pos c p) = varOf (pos c q) → p = q := by decide +kernel

def omitModel (c : Row) : ℕ :=
  [101640076, 206267310, 102163720, 102163848, 109659938, 95679582, 95681630,
   166746226, 95804510, 95679614, 90871880, 107914568, 75229022, 90880206,
   87287006, 95675614, 74704862, 111146942, 67822478, 77330366, 91481310,
   101640072, 206267174, 166811762, 206234510, 71994176, 72016782, 95673438,
   91134024, 233920590, 74704094, 77330430, 74180446, 233920626].getD c 0

theorem omitGood : ∀ k c : Row, c ≠ k → Mixed (fun p => bit (omitModel k) (pos c p)) := by
  decide +kernel

def forest : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0),
   (5, 0), (6, 0), (7, 0), (8, 0), (8, 102163720),
   (10, 0), (11, 0), (99, 109659954), (3, 23767894), (14, 0),
   (5, 23767894), (16, 0), (17, 0), (18, 0), (16, 95679582),
   (20, 0), (21, 0), (41, 198203440), (23, 0), (21, 43538354),
   (25, 0), (67, 240083744), (21, 157816946), (91, 23771506), (5, 23763024),
   (2, 90871884), (31, 0), (32, 0), (33, 0), (63, 105817928),
   (35, 0), (33, 105817416), (37, 0), (38, 0), (39, 0),
   (12, 42493728), (1, 90872012), (42, 0), (43, 0), (44, 0),
   (43, 87287006), (88, 225531982), (17, 239668000), (33, 107914568), (38, 105293128),
   (28, 78902398), (51, 0), (1, 101640076), (25, 111015870), (42, 86740830),
   (14, 88845150), (61, 76110630), (55, 67822478), (93, 76281854), (51, 157816944),
   (88, 127228046), (16, 110449806), (42, 87287006), (11, 102163848), (2, 101640076),
   (65, 0), (3, 61774928), (20, 239665952), (43, 86744798), (69, 0),
   (0, 166811763), (23, 166746226), (93, 206234574), (73, 0), (27, 206267278),
   (32, 90871880), (24, 206185312), (100, 4885312), (73, 61348976), (54, 67822478),
   (93, 72016846), (67, 95657054), (18, 239665952), (25, 95542366), (59, 124688456),
   (2, 91134028), (31, 90871880), (40, 74098510), (44, 217143374), (39, 225512142),
   (17, 21670774), (10, 102163848), (44, 248060832), (7, 102163720), (39, 72000334),
   (38, 256120968), (39, 74097486), (37, 188749872), (49, 108438856), (4, 240994222),
   (69, 166811762), (24, 139076448)]

def parent (x : Occ) : Occ := ⟨(forest.getD x (0, 0)).1 % 102, by omega⟩
def model (x : Occ) : ℕ := (forest.getD x (0, 0)).2
def shifted (m : ℕ) (y i : Occ) : Bool := bit m i != (varOf i == varOf y)

set_option maxHeartbeats 1600000 in
theorem edgeGood : ∀ x : Occ, x ≠ parent x →
    varOf x = varOf (parent x) ∧ ∀ c : Row,
    (c ≠ rowOf (parent x) → Mixed (fun p => bit (model x) (pos c p))) ∧
    (c ≠ rowOf x → Mixed (fun p => shifted (model x) (parent x) (pos c p))) := by
  decide +kernel

def root (k : Fin 33) : Occ :=
  ⟨[0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 16, 17, 18, 20, 21, 23, 25, 31,
    32, 33, 35, 37, 38, 39, 42, 43, 44, 51, 65, 69, 73].getD k 0 % 102, by omega⟩

theorem rootCover : ∀ i : Occ, ∃ k : Fin 33,
    parent (parent (parent (parent i))) = root k := by decide +kernel

def Obstructed (who : Occ → ℕ) : Prop := ∀ (m : ℕ) (t : ℕ → Bool),
  (∀ c : Row, Mixed (fun p => bit m (pos c p) != t (who (pos c p)))) → False

theorem forceParent (who : Occ → ℕ) (consistent : ∀ i j, who i = who j → varOf i = varOf j)
    (bad : Obstructed who) (x : Occ) : who x = who (parent x) := by
  by_contra h
  have ne : x ≠ parent x := fun eq => h (congrArg who eq)
  obtain ⟨same, checked⟩ := edgeGood x ne
  let t := fun v : ℕ => v == who (parent x)
  apply bad (model x) t
  intro c
  by_cases hit : ∃ p : Slot, who (pos c p) = who (parent x)
  · obtain ⟨p, hp⟩ := hit
    have unique (q : Slot) (hv : varOf (pos c q) = varOf (parent x)) : q = p :=
      distinctVars c q p (hv.trans (consistent _ _ hp).symm)
    have away : c ≠ rowOf x := by
      rintro rfl
      have eq := unique (slotOf x) (by simpa only [pos_back] using same)
      rw [← eq, pos_back] at hp
      exact h hp
    have agree (q : Slot) : t (who (pos c q)) = (varOf (pos c q) == varOf (parent x)) := by
      by_cases hv : varOf (pos c q) = varOf (parent x)
      · have hw : who (pos c q) = who (parent x) := (unique q hv) ▸ hp
        simp [t, hw, hv]
      · have hw : who (pos c q) ≠ who (parent x) := fun eq => hv (consistent _ _ eq)
        simp [t, hw, hv]
    simpa only [agree, shifted] using (checked c).2 away
  · have hn (p : Slot) : who (pos c p) ≠ who (parent x) := fun eq => hit ⟨p, eq⟩
    have away : c ≠ rowOf (parent x) := by
      rintro rfl
      exact hn (slotOf (parent x)) (congrArg who (pos_back _))
    have off (p : Slot) : t (who (pos c p)) = false := beq_false_of_ne (hn p)
    simpa only [off, Bool.bne_false] using (checked c).1 away

theorem noRepresentation {n : ℕ} (dest : Fin n → Row) (owner : Fin n → Slot → ℕ)
    (f : ℕ → ℕ) (size : n ≤ 34)
    (bound : ∀ c p, owner c p < n) (used : ∀ v : Fin n, ∃ c p, owner c p = v.val)
    (proj : ∀ c p, f (owner c p) / 2 = varOf (pos (dest c) p))
    (bad : ∀ (m : ℕ) (t : ℕ → Bool),
      (∀ c, Mixed (fun p => bit m (pos (dest c) p) != t (owner c p))) → False) : False := by
  classical
  have onto : Function.Surjective dest := by
    intro k
    by_contra missing
    apply bad (omitModel k) (fun _ => false)
    intro c
    have ne : dest c ≠ k := fun h => missing ⟨c, h⟩
    simpa using omitGood k (dest c) ne
  have ge := Fintype.card_le_of_surjective dest onto
  simp only [Fintype.card_fin] at ge
  have bij := (Fintype.bijective_iff_surjective_and_card dest).2
    ⟨onto, by simpa only [Fintype.card_fin] using Nat.le_antisymm size ge⟩
  let e := Equiv.ofBijective dest bij
  let who (i : Occ) := owner (e.symm (rowOf i)) (slotOf i)
  have atPos (c : Fin n) (p : Slot) : who (pos (dest c) p) = owner c p := by
    change owner (e.symm (rowOf (pos (e c) p))) (slotOf (pos (e c) p)) = _
    rw [row_pos, slot_pos, e.symm_apply_apply]
  have image (i : Occ) : f (who i) / 2 = varOf i := by
    have hi := proj (e.symm (rowOf i)) (slotOf i)
    change f (who i) / 2 = varOf (pos (e (e.symm (rowOf i))) (slotOf i)) at hi
    simpa only [e.apply_symm_apply, pos_back] using hi
  have consistent (i j : Occ) (h : who i = who j) : varOf i = varOf j := by
    rw [← image i, ← image j, h]
  have obstruct : Obstructed who := by
    intro m t good
    apply bad m t
    intro c
    simpa only [atPos] using good (dest c)
  have step (i : Occ) : who (parent i) = who i := (forceParent who consistent obstruct i).symm
  let rep (k : Fin 33) : Fin n := ⟨who (root k), bound _ _⟩
  have cover : Function.Surjective rep := by
    intro v
    obtain ⟨c, p, hp⟩ := used v
    obtain ⟨k, hk⟩ := rootCover (pos (dest c) p)
    refine ⟨k, Fin.ext ?_⟩
    change who (root k) = v.val
    simpa only [← hk, step, atPos] using hp
  have le := Fintype.card_le_of_surjective rep cover
  simp only [Fintype.card_fin] at le
  omega

def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

theorem imgVar (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

def pull (f : ℕ → ℕ) (m : ℕ) (t : ℕ → Bool) (v : ℕ) : Bool :=
  (m.testBit (f v / 2) != (f v % 2 == 1)) != t v

theorem pullVal (f : ℕ → ℕ) (m : ℕ) (t : ℕ → Bool) (l : ℕ) :
    val (pull f m t) l = (val m.testBit (img f l) != t (l / 2)) := by
  have sign : (img f l % 2 == 1) = ((f (l / 2) % 2 == 1) != (l % 2 == 1)) := by
    have rem : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold img; omega
    have a : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
    have b : l % 2 = 0 ∨ l % 2 = 1 := by omega
    rw [rem]
    rcases a with a | a <;> rcases b with b | b <;> rw [a, b] <;> rfl
  simp only [val, pull, imgVar, sign]
  cases m.testBit (f (l / 2) / 2) <;> cases f (l / 2) % 2 == 1 <;>
    cases l % 2 == 1 <;> cases t (l / 2) <;> rfl

abbrev At (F : List (List ℕ)) (c : ℕ) := F.getD c []
abbrev Good (F : List (List ℕ)) (a : ℕ → Bool) (c : ℕ) := ∃ p : ℕ,
  p < (At F c).length ∧ ∃ q : ℕ, q < (At F c).length ∧
  val a ((At F c).getD p 0) ≠ val a ((At F c).getD q 0)

theorem noFold (F : List (List ℕ)) (f : ℕ → ℕ)
    (bound : ∀ c < F.length, ∀ p < (At F c).length, (At F c).getD p 0 / 2 < F.length)
    (used : ∀ v < F.length, ∃ c < F.length, ∃ p < (At F c).length, (At F c).getD p 0 / 2 = v)
    (bad : ¬ ∃ a, ∀ c < F.length, Good F a c)
    (maps : ∀ c < F.length, ∃ d < base.length, (At F c).map (img f) = At base d)
    (size : F.length ≤ 34) : False := by
  classical
  have hm (c : Fin F.length) : ∃ d : Row, (At F c).map (img f) = At base d := by
    obtain ⟨d, hd, h⟩ := maps c c.isLt
    exact ⟨⟨d, hd⟩, h⟩
  choose dest hd using hm
  have len (c : Fin F.length) : (At F c).length = 3 := by
    have eq := congrArg List.length (hd c)
    rw [List.length_map, width] at eq
    exact eq
  let src (c : Fin F.length) (p : Slot) := (At F c).getD p 0
  let owner (c : Fin F.length) (p : Slot) := src c p / 2
  have hp (c : Fin F.length) (p : Slot) : p.val < (At F c).length := by
    rw [len c]
    exact p.isLt
  have image (c : Fin F.length) (p : Slot) : img f (src c p) = lit (pos (dest c) p) := by
    have eq := congrArg (fun row : List ℕ => row.getD p (img f 0)) (hd c)
    change ((At F c).map (img f)).getD p (img f 0) = (At base (dest c)).getD p (img f 0) at eq
    rw [List.getD_map] at eq
    have hq : p.val < (At base (dest c)).length := by
      rw [width]
      exact p.isLt
    simpa only [lit, row_pos, slot_pos, src, List.getD_eq_getElem _ _ hq] using eq
  apply noRepresentation dest owner f size
  · exact fun c p => bound c c.isLt p (hp c p)
  · intro v
    obtain ⟨c, hc, p, hlen, eq⟩ := used v v.isLt
    exact ⟨⟨c, hc⟩, ⟨p, by simpa only [len ⟨c, hc⟩] using hlen⟩, eq⟩
  · intro c p
    change f (src c p / 2) / 2 = lit (pos (dest c) p) / 2
    rw [← image, imgVar]
  · intro m t mixed
    apply bad
    refine ⟨pull f m t, ?_⟩
    intro c hc
    let i : Fin F.length := ⟨c, hc⟩
    have eq (p : Slot) : val (pull f m t) (src i p) =
        (bit m (pos (dest i) p) != t (owner i p)) := by
      rw [pullVal, image]
      rfl
    obtain h | h := mixed i
    · exact ⟨0, hp i 0, 1, hp i 1, fun he => h ((eq 0).symm.trans (he.trans (eq 1)))⟩
    · exact ⟨0, hp i 0, 2, hp i 2, fun he => h ((eq 0).symm.trans (he.trans (eq 2)))⟩

end PEqualNP.Outside.L_lib_25901

open PEqualNP.Outside.L_lib_25901 in
theorem PEqualNP.Outside.L_lib_25901 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 34) := by
  intro h
  obtain ⟨F, f, ⟨⟨bound, used⟩, bad, _, maps⟩, size⟩ := h base rfl
  exact noFold F f bound used bad maps size
