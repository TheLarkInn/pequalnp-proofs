import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_30823

abbrev N_adj : List (List ℕ) :=
  [[1, 5], [2, 10], [3, 11], [4, 14], [0, 16], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [4, 15], [0, 4], [0, 17], [0, 1]]

def nV : Nat := 18
def sV : Nat := 11
def tV : Nat := 12
def allMask : Nat := 262143
def isDefMask : Nat := 262143
def basePacked : Nat := 456296556054649890133375887803538759249933506433660493807497652125215844301655254666614669346
def initDom : Nat := 17087407398173439134370111112200740330634323330118719038611143132803030699150789375563777492647900

def getDom (dom v : Nat) : Nat := (dom >>> (v * nV)) &&& allMask
def baseRow (u : Nat) : Nat := (basePacked >>> (u * nV)) &&& allMask

def restrictDom (dom v keep : Nat) : Nat :=
  dom ^^^ (((getDom dom v &&& (allMask ^^^ (keep &&& allMask))) <<< (v * nV)))

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allBelow k f

def closedU (dom x u : Nat) : Bool :=
  !x.testBit u || ((baseRow u &&& x) != 0) ||
    (isDefMask.testBit u && (let du := getDom dom u; (du &&& x) == du))

def closed (dom x : Nat) : Bool := allBelow nV (closedU dom x)

def closedExcept (dom v x : Nat) : Bool :=
  allBelow nV (fun u => u == v || closedU dom x u)

inductive PTree
  | win (a b : Nat)
  | abs (v : Nat)
  | shr (v a b : Nat) (k : PTree)
  | spl (v m : Nat) (l r : PTree)

def check (dom : Nat) : PTree → Bool
  | .win a b =>
      a.testBit sV && b.testBit tV && ((a &&& b) == 0) && closed dom a && closed dom b
  | .abs v =>
      (v < nV) && isDefMask.testBit v && (getDom dom v == 0)
  | .shr v a b k =>
      (v < nV) && isDefMask.testBit v && a.testBit sV && b.testBit tV && ((a &&& b) == 0) &&
      if a.testBit v then
        closedExcept dom v a && closed dom b &&
          check (restrictDom dom v (allMask ^^^ (a &&& allMask))) k
      else
        b.testBit v && closed dom a && closedExcept dom v b &&
          check (restrictDom dom v (allMask ^^^ (b &&& allMask))) k
  | .spl v m l r =>
      (v < nV) && isDefMask.testBit v &&
      check (restrictDom dom v (m &&& allMask)) l &&
      check (restrictDom dom v (allMask ^^^ (m &&& allMask))) r

def proofTree : PTree :=
  (.shr 4 51215 12304 (.shr 10 51309 210834 (.shr 11 52197 201754 (.shr 13 2079 12288 (.shr 16 51215 77840 
  (.shr 17 51215 208912 (.spl 7 259193 (.shr 11 2054 259321 (.spl 11 196624 (.shr 10 200594 61549 
  (.shr 1 199570 61549 (.shr 7 198678 62697 (.shr 5 198678 62505 (.shr 9 198678 63465 (.shr 0 198678 62473 
  (.shr 3 198773 14218 (.shr 14 198773 30602 (.shr 15 61198 200945 (.shr 15 198773 63370 (.shr 15 199637 62506 
  (.shr 17 51215 209136 (.shr 17 200468 61675 (.shr 10 247884 14259 (.spl 17 49152 (.shr 11 248804 5147 
  (.shr 3 2063 259312 (.shr 15 2071 259080 (.shr 0 199569 61516 (.shr 3 2133 210858 (.shr 5 215985 45132 (.win 2101 260042))))))) 
  (.shr 3 207628 54483 (.shr 10 34925 227218 (.shr 14 224012 38099 (.shr 10 18541 243602 (.shr 15 247816 14323 
  (.shr 5 60205 201938 (.win 51276 209073)))))))))))))))))))))) (.spl 7 200817 (.shr 15 61198 200945 
  (.shr 11 3846 200945 (.shr 13 60389 201754 (.shr 13 12038 200945 (.shr 0 206854 54297 (.shr 1 207746 4221 
  (.shr 4 206949 55194 (.shr 4 207813 54330 (.shr 5 206854 54329 (.shr 6 206854 54393 (.shr 7 206854 54521 
  (.shr 10 208770 4221 (.shr 17 2079 258272 (.shr 17 208644 53499 (.spl 15 196608 (.shr 10 247816 14323 (.win 2173 259074)) 
  (.spl 16 16384 (.shr 13 176103 86032 (.shr 15 2079 126976 (.shr 15 125924 5147 (.abs 15)))) 
  (.spl 16 32768 (.shr 13 143335 102416 (.shr 15 2079 126976 (.win 125924 5147))) 
  (.spl 5 11012 (.shr 10 60205 201938 (.shr 4 3036 259107 (.shr 13 133144 128995 (.shr 16 68572 193571 
  (.shr 0 191429 70714 (.win 141318 119833)))))) (.shr 4 53086 209057 (.shr 13 133144 128995 (.shr 16 141413 120730 
  (.shr 0 141318 119833 (.shr 16 191429 70714 (.shr 10 68572 193571 (.shr 5 117565 144578 (.shr 5 67676 192545 
  (.shr 6 208450 4541 (.shr 7 116925 145218 (.win 67676 192673))))))))))))))))))))))))))))) 
  (.spl 10 2048 (.shr 11 200594 61549 (.shr 13 60389 201754 (.win 208770 4221))) 
  (.spl 13 52197 (.shr 11 60389 201754 (.shr 7 52449 200734 (.win 3076 61673))) (.shr 4 257251 4892 
  (.shr 7 207878 53497 (.shr 13 60641 200734 (.spl 7 8192 (.shr 17 51215 209136 (.shr 4 51215 12528 
  (.shr 11 3076 61673 (.shr 4 206854 54296 (.shr 13 133150 128225 (.shr 16 68380 193763 (.shr 16 51215 78064 
  (.shr 13 141413 120730 (.shr 17 199452 62691 (.win 10246 250904)))))))))) (.shr 11 206854 54521 (.win 52449 200734))))))))))) 
  (.spl 10 2048 (.shr 11 200594 61549 (.shr 13 60389 201754 (.win 208770 4221))) (.shr 3 11020 54515 
  (.spl 11 196624 (.shr 1 199570 61549 (.shr 5 198678 62505 (.shr 9 198678 63465 (.shr 0 198678 62473 
  (.shr 3 198773 14218 (.shr 14 198773 30602 (.shr 15 198773 63370 (.shr 15 199637 62506 (.shr 17 199668 62475 
  (.shr 17 200468 61675 (.shr 10 247884 14259 (.spl 17 49152 (.shr 11 248804 5147 (.shr 3 12271 249872 
  (.shr 3 2165 210826 (.shr 10 34925 227218 (.shr 14 2165 227210 (.shr 10 18541 243602 (.shr 5 60205 201938 
  (.shr 15 247816 14323 (.win 215985 45132))))))))) (.shr 3 207628 54483 (.shr 10 34925 227218 (.shr 14 224012 38099 
  (.shr 10 18541 243602 (.shr 5 60205 201938 (.shr 15 247816 14323 (.win 199601 61516))))))))))))))))))) 
  (.spl 13 52197 (.shr 11 60389 201754 (.shr 0 3078 258073 (.shr 3 3078 12296 (.shr 6 3078 258169 
  (.shr 8 3078 258553 (.shr 9 3078 259065 (.shr 11 53217 200734 (.shr 5 2054 259129 (.shr 9 198678 63465 
  (.shr 14 2071 29704 (.shr 0 198678 62473 (.shr 15 198678 62472 (.shr 2 52201 209942 (.shr 3 207882 54261 
  (.shr 10 52173 209970 (.shr 10 35309 226834 (.shr 13 199706 62437 (.shr 14 27404 38099 (.shr 2 35817 226326 
  (.shr 14 224266 37877 (.shr 2 19433 242710 (.shr 10 18925 243218 (.shr 15 257034 5109 (.shr 15 60172 5331 
  (.shr 2 52200 209943 (.shr 10 51692 210451 (.shr 5 60205 201938 (.shr 6 208450 4541 (.shr 0 59405 202578 
  (.shr 2 52073 210070 (.shr 2 52137 210006 (.shr 2 52169 209974 (.shr 7 60649 201494 (.win 3394 258749)))))))))))))))))))))))))))))))))) 
  (.shr 4 207878 53272 (.shr 6 207878 53369 (.shr 4 2844 259299 (.spl 11 2 (.shr 3 2054 13320 (.shr 5 2054 259129 
  (.shr 9 198678 63465 (.shr 14 2071 29704 (.shr 0 198678 62473 (.shr 15 198678 62472 (.shr 0 3078 258073 
  (.shr 8 3078 258553 (.shr 9 3078 259065 (.shr 2 52201 209942 (.shr 3 207882 54261 (.shr 10 52173 209970 
  (.shr 10 35309 226834 (.shr 14 27404 38099 (.shr 2 35817 226326 (.shr 14 224266 37877 (.shr 2 19433 242710 
  (.shr 10 18925 243218 (.shr 15 257034 5109 (.shr 15 60172 5331 (.shr 2 52200 209943 (.shr 10 51692 210451 
  (.shr 0 60173 201938 (.shr 2 52169 209974 (.shr 5 60205 201938 (.shr 6 2493 210498 (.shr 2 52073 210070 
  (.shr 2 52137 210006 (.shr 7 3394 258749 (.win 60649 201494)))))))))))))))))))))))))))))) 
  (.spl 16 16384 (.shr 13 176103 86032 (.shr 11 167911 86032 (.shr 17 207844 5147 (.shr 0 206854 54297 
  (.shr 4 206949 55194 (.shr 4 207813 54330 (.shr 5 206854 54329 (.shr 9 206854 55289 (.shr 4 75783 185368 
  (.shr 10 3036 259107 (.shr 5 60205 201938 (.win 207777 54366)))))))))))) (.spl 16 32768 (.shr 13 143335 102416 
  (.shr 11 135143 102416 (.shr 17 207844 5147 (.shr 0 206854 54297 (.shr 4 206949 55194 (.shr 4 207813 54330 
  (.shr 5 206854 54329 (.shr 9 206854 55289 (.shr 4 75783 185368 (.shr 5 207777 54366 (.shr 10 60205 201938 (.win 3036 259107)))))))))))) 
  (.spl 10 64 (.shr 5 60205 201938 (.shr 0 125709 136434 (.spl 11 1024 (.shr 9 3078 259065 (.win 53217 200734)) 
  (.spl 13 1026 (.shr 5 248637 13506 (.shr 8 11270 250361 (.shr 9 11270 250873 (.shr 13 61409 200734 
  (.shr 5 206854 54329 (.shr 6 208450 4541 (.shr 7 116925 145218 (.win 11586 250557)))))))) (.shr 17 207844 5147 
  (.shr 0 206854 54297 (.shr 4 206949 55194 (.shr 4 207813 54330 (.shr 5 206854 54329 (.shr 9 206854 55289 
  (.shr 4 207777 54366 (.shr 13 75783 185368 (.shr 16 141413 120730 (.shr 16 191429 70714 (.shr 5 117565 144578 
  (.shr 5 67676 192545 (.shr 6 208450 4541 (.shr 7 116925 145218 (.shr 9 142342 119801 (.shr 16 68380 193763 (.win 141985 69724))))))))))))))))))))) 
  (.shr 4 3036 259107 (.spl 13 1024 (.shr 9 11270 250873 (.win 61409 200734)) (.spl 11 8192 (.shr 0 206854 54297 
  (.shr 9 206854 55289 (.spl 17 3044 (.shr 13 207844 5147 (.shr 17 199452 62691 (.shr 2 52235 209908 
  (.shr 9 11270 250873 (.shr 2 60393 201750 (.shr 9 200696 61447 (.win 51215 209904))))))) (.shr 13 10246 250904 
  (.shr 4 207813 54330 (.shr 13 75783 185368 (.shr 16 68572 193571 (.shr 0 191429 70714 (.win 141318 119833))))))))) 
  (.shr 9 3078 259065 (.win 53217 200734)))))))))))))))))))))))

def checkAll : Bool :=
  decide (sV < nV) && decide (tV < nV) && decide (allMask = 2 ^ nV - 1) &&
  allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) &&
  allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) &&
  allBelow nV (fun v => !isDefMask.testBit v ||
    allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) &&
  check initDom proofTree

theorem hCheckAll : checkAll = true := by decide +kernel

theorem allBelow_true : ∀ {k : Nat} {f : Nat → Bool}, allBelow k f = true → ∀ u < k, f u = true
  | 0, _, _, u, hu => absurd hu (Nat.not_lt_zero u)
  | _ + 1, _, h, u, hu =>
    let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    match Nat.lt_succ_iff_lt_or_eq.mp hu with
    | Or.inl hlt => allBelow_true h2 u hlt
    | Or.inr heq => heq ▸ h1

theorem hCheckParts :
    sV < nV ∧ tV < nV ∧ allMask = 2 ^ nV - 1 ∧
    allBelow nV (fun u => allBelow nV (fun w => !(baseRow u).testBit w || (N_adj.getD u []).elem w)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v || decide ((N_adj.getD v []).length < 3)) = true ∧
    allBelow nV (fun v => !isDefMask.testBit v ||
      allBelow nV (fun w => (w == v) || (N_adj.getD v []).elem w || (getDom initDom v).testBit w)) = true ∧
    check initDom proofTree = true := by
  have h := hCheckAll
  unfold checkAll at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, h4, h5, h6, h7⟩

theorem testBit_allMask (w : Nat) : allMask.testBit w = decide (w < nV) := by
  rw [hCheckParts.2.2.1, Nat.testBit_two_pow_sub_one]

theorem testBit_getDom (dom v w : Nat) (hw : w < nV) :
    (getDom dom v).testBit w = dom.testBit (v * nV + w) := by
  rw [getDom, Nat.testBit_and, Nat.testBit_shiftRight, testBit_allMask, decide_eq_true hw, Bool.and_true]

theorem testBit_getDom_ge (dom v w : Nat) (hw : nV ≤ w) :
    (getDom dom v).testBit w = false := by
  rw [getDom, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_baseRow_ge (u w : Nat) (hw : nV ≤ w) :
    (baseRow u).testBit w = false := by
  rw [baseRow, Nat.testBit_and, testBit_allMask, decide_eq_false (Nat.not_lt.mpr hw), Bool.and_false]

theorem testBit_restrictDom (dom v keep u w : Nat) (hw : w < nV) :
    (restrictDom dom v keep).testBit (u * nV + w) =
      if u = v then (dom.testBit (u * nV + w) && keep.testBit w) else dom.testBit (u * nV + w) := by
  unfold restrictDom
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h)]
    subst huv
    rw [decide_eq_true (Nat.le_add_right _ _), Bool.true_and, Nat.add_sub_cancel_left,
      Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and,
      testBit_getDom dom u w hw, testBit_allMask w, decide_eq_true hw, Bool.and_true]
    cases dom.testBit (u * nV + w) <;> cases keep.testBit w <;> rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]
    have hzero : (decide (u * nV + w ≥ v * nV) &&
        (getDom dom v &&& (allMask ^^^ (keep &&& allMask))).testBit (u * nV + w - v * nV)) = false := by
      rcases Nat.lt_or_gt_of_ne huv with hlt | hgt
      · have h1 : ¬ (u * nV + w ≥ v * nV) := by
          have h2 : (u + 1) * nV ≤ v * nV := Nat.mul_le_mul_right nV hlt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hw _) h2)
        rw [decide_eq_false h1, Bool.false_and]
      · have h1 : nV ≤ u * nV + w - v * nV := by
          have h2 : (v + 1) * nV ≤ u * nV := Nat.mul_le_mul_right nV hgt
          rw [Nat.add_mul, Nat.one_mul] at h2
          exact Nat.le_sub_of_add_le (Nat.le_trans (by rw [Nat.add_comm]; exact h2) (Nat.le_add_right _ _))
        rw [Nat.testBit_and, testBit_getDom_ge dom v _ h1, Bool.false_and, Bool.and_false]
    rw [hzero, Bool.xor_false]

theorem exists_bit_base (u x : Nat) (hne : (baseRow u &&& x) ≠ 0) :
    ∃ w < nV, (baseRow u).testBit w = true ∧ x.testBit w = true := by
  by_contra h
  apply hne
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_cases hw : w < nV
  · cases hb : (baseRow u).testBit w
    · rfl
    · cases hx : x.testBit w
      · rfl
      · exact False.elim (h ⟨w, hw, hb, hx⟩)
  · rw [testBit_baseRow_ge u w (Nat.not_lt.mp hw)]; rfl

theorem walk_of_step {M : List (List ℕ)} {x : Nat}
    (hStep : ∀ u < nV, x.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true)
    (u0 : Nat) (hu0 : u0 < nV) (hx0 : x.testBit u0 = true) :
    ∃ p : Nat → Nat, p 0 = u0 ∧ ∀ i, p i < nV ∧ x.testBit (p i) = true ∧ p (i + 1) ∈ M.getD (p i) [] := by
  let f : {u : Nat // u < nV ∧ x.testBit u = true} → {u : Nat // u < nV ∧ x.testBit u = true} :=
    fun ⟨u, hu, hxu⟩ =>
      let h := hStep u hu hxu
      ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.2⟩
  let g : Nat → {u : Nat // u < nV ∧ x.testBit u = true} :=
    Nat.rec ⟨u0, hu0, hx0⟩ (fun _ cur => f cur)
  refine ⟨fun i => (g i).1, rfl, fun i => ⟨(g i).2.1, (g i).2.2, ?_⟩⟩
  exact (Classical.choose_spec (hStep (g i).1 (g i).2.1 (g i).2.2)).2.1

theorem win_of_steps {M : List (List ℕ)} {a b : Nat}
    (has : a.testBit sV = true) (hbt : b.testBit tV = true) (hdisj : (a &&& b) = 0)
    (hA : ∀ u < nV, a.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ a.testBit w = true)
    (hB : ∀ u < nV, b.testBit u = true → ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ b.testBit w = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  obtain ⟨p, hp0, hp⟩ := walk_of_step hA sV hCheckParts.1 has
  obtain ⟨q, hq0, hq⟩ := walk_of_step hB tV hCheckParts.2.1 hbt
  refine ⟨p, q, hp0, hq0, fun i => ⟨(hp i).2.2, (hq i).2.2⟩, fun i j heq => ?_⟩
  have h1 : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (hp i).2.1, heq, (hq j).2.1]; rfl
  rw [hdisj, Nat.zero_testBit] at h1
  exact Bool.false_ne_true h1

theorem step_of_closedU {M : List (List ℕ)} {extra : Nat → Nat} {dom x u : Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hu : u < nV) (hxu : x.testBit u = true) (hc : closedU dom x u = true) :
    ∃ w, w < nV ∧ w ∈ M.getD u [] ∧ x.testBit w = true := by
  unfold closedU at hc
  rw [hxu] at hc
  rcases Bool.or_eq_true_iff.mp hc with h1 | h2
  · rw [Bool.not_true, Bool.false_or] at h1
    obtain ⟨w, hw, hbw, hxw⟩ := exists_bit_base u x (bne_iff_ne.mp h1)
    exact ⟨w, hw, hBase u hu w hw hbw, hxw⟩
  · rcases Bool.and_eq_true_iff.mp h2 with ⟨hdef, hsub⟩
    obtain ⟨hexlt, hexM⟩ := hExM u hu hdef
    have hbit : (getDom dom u).testBit (extra u) = true := by
      rw [testBit_getDom dom u (extra u) hexlt]
      exact hDom u hu hdef
    have hbit2 : (getDom dom u &&& x).testBit (extra u) = true := by
      rw [beq_iff_eq.mp hsub]; exact hbit
    rw [Nat.testBit_and, hbit, Bool.true_and] at hbit2
    exact ⟨extra u, hexlt, hexM, hbit2⟩

theorem dom_restrict_sub {extra : Nat → Nat} {dom v mask : Nat}
    (hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV)
    (hDom : ∀ u < nV, isDefMask.testBit u = true → dom.testBit (u * nV + extra u) = true)
    (hkv : mask.testBit (extra v) = true) :
    ∀ u < nV, isDefMask.testBit u = true → (restrictDom dom v mask).testBit (u * nV + extra u) = true := by
  intro u hu hdu
  rw [testBit_restrictDom dom v mask u (extra u) (hExLt u hu hdu)]
  by_cases huv : u = v
  · rw [ite_eq_left_iff.mpr (fun h => absurd huv h), hDom u hu hdu, huv, hkv]; rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]; exact hDom u hu hdu

theorem sound {M : List (List ℕ)} {extra : Nat → Nat}
    (hBase : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [])
    (hExM : ∀ v < nV, isDefMask.testBit v = true → extra v < nV ∧ extra v ∈ M.getD v [])
    (dom : Nat) (tr : PTree)
    (hDom : ∀ v < nV, isDefMask.testBit v = true → dom.testBit (v * nV + extra v) = true)
    (hc : check dom tr = true) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hExLt : ∀ u < nV, isDefMask.testBit u = true → extra u < nV :=
    fun u hu hd => (hExM u hu hd).1
  induction tr generalizing dom with
  | win a b =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcb⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hca⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨has, hbt⟩
    exact win_of_steps has hbt (beq_iff_eq.mp hdisj)
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu))
      (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
  | abs v =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hzero⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have h1 : (getDom dom v).testBit (extra v) = true := by
      rw [testBit_getDom dom v (extra v) (hExLt v hv' hdef)]; exact hDom v hv' hdef
    rw [beq_iff_eq.mp hzero, Nat.zero_testBit] at h1
    exact absurd h1 Bool.false_ne_true
  | shr v a b k ih =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbranch⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hdisj⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hbt⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, has⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hdisj' := beq_iff_eq.mp hdisj
    obtain ⟨hexlt, hexM⟩ := hExM v hv' hdef
    cases hav : a.testBit v
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hceb⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨_, hca⟩
      cases hbx : b.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (b &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hbx]; rfl)
      · refine win_of_steps has hbt hdisj'
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hca u hu)) ?_
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hbx⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hceb u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
    · rw [hav] at hbranch
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hbranch, hck⟩
      rcases Bool.and_eq_true_iff.mp hbranch with ⟨hcea, hcb⟩
      cases hax : a.testBit (extra v)
      · apply ih (restrictDom dom v (allMask ^^^ (a &&& allMask))) _ hck
        exact dom_restrict_sub hExLt hDom (by
          rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hax]; rfl)
      · refine win_of_steps has hbt hdisj' ?_
          (fun u hu hxu => step_of_closedU hBase hExM hDom hu hxu (allBelow_true hcb u hu))
        intro u hu hxu
        by_cases huv : u = v
        · rw [huv]; exact ⟨extra v, hexlt, hexM, hax⟩
        · rcases Bool.or_eq_true_iff.mp (allBelow_true hcea u hu) with heq | hcu
          · exact absurd (beq_iff_eq.mp heq) huv
          · exact step_of_closedU hBase hExM hDom hu hxu hcu
  | spl v m l r ihl ihr =>
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcr⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hc, hcl⟩
    rcases Bool.and_eq_true_iff.mp hc with ⟨hv, hdef⟩
    have hv' := of_decide_eq_true hv
    have hexlt := hExLt v hv' hdef
    cases hmx : m.testBit (extra v)
    · apply ihr (restrictDom dom v (allMask ^^^ (m &&& allMask))) _ hcr
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_xor, Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)
    · apply ihl (restrictDom dom v (m &&& allMask)) _ hcl
      exact dom_restrict_sub hExLt hDom (by
        rw [Nat.testBit_and, testBit_allMask, decide_eq_true hexlt, hmx]; rfl)

theorem main (M : List (List ℕ)) (_hLen : M.length = nV)
    (hM : ∀ v : ℕ, v < nV →
      (∀ w ∈ N_adj.getD v [], w ∈ M.getD v []) ∧
      (∀ w ∈ M.getD v [], w < nV ∧ w ≠ v) ∧
      3 ≤ (M.getD v []).toFinset.card) :
    ∃ p q : ℕ → ℕ, p 0 = sV ∧ q 0 = tV ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  have hBaseM : ∀ u < nV, ∀ w < nV, (baseRow u).testBit w = true → w ∈ M.getD u [] := by
    intro u hu w hw hbw
    have h1 := allBelow_true (allBelow_true hCheckParts.2.2.2.1 u hu) w hw
    rw [hbw, Bool.not_true, Bool.false_or] at h1
    exact (hM u hu).1 w (List.mem_of_elem_eq_true h1)
  have hEx : ∀ v < nV, isDefMask.testBit v = true →
      ∃ w, w < nV ∧ w ∈ M.getD v [] ∧ initDom.testBit (v * nV + w) = true := by
    intro v hv hdef
    have hlen : (N_adj.getD v []).length < 3 := by
      have h1 := allBelow_true hCheckParts.2.2.2.2.1 v hv
      rw [hdef, Bool.not_true, Bool.false_or] at h1
      exact of_decide_eq_true h1
    have hcard : (N_adj.getD v []).toFinset.card < 3 :=
      Nat.lt_of_le_of_lt (List.toFinset_card_le _) hlen
    have hnot : ¬ ((M.getD v []).toFinset ⊆ (N_adj.getD v []).toFinset) := by
      intro hsub
      exact Nat.not_lt.mpr (Nat.le_trans (hM v hv).2.2 (Finset.card_le_card hsub)) hcard
    have hexw : ∃ w, w ∈ (M.getD v []).toFinset ∧ w ∉ (N_adj.getD v []).toFinset := by
      by_contra hall
      apply hnot
      intro w hw
      by_contra hnw
      exact hall ⟨w, hw, hnw⟩
    obtain ⟨w, hwM, hwN⟩ := hexw
    rw [List.mem_toFinset] at hwM hwN
    obtain ⟨hwlt, hwne⟩ := (hM v hv).2.1 w hwM
    have hi := allBelow_true hCheckParts.2.2.2.2.2.1 v hv
    rw [hdef, Bool.not_true, Bool.false_or] at hi
    have hi2 := allBelow_true hi w hwlt
    have hne_b : (w == v) = false := beq_false_of_ne hwne
    have hel_b : (N_adj.getD v []).elem w = false := by
      cases hel : (N_adj.getD v []).elem w
      · rfl
      · exact absurd (List.mem_of_elem_eq_true hel) hwN
    rw [hne_b, hel_b, Bool.false_or, Bool.false_or, testBit_getDom initDom v w hwlt] at hi2
    exact ⟨w, hwlt, hwM, hi2⟩
  let extra : Nat → Nat := fun v =>
    if h : v < nV ∧ isDefMask.testBit v = true then Classical.choose (hEx v h.1 h.2) else 0
  have hExSpec : ∀ v < nV, isDefMask.testBit v = true →
      extra v < nV ∧ extra v ∈ M.getD v [] ∧ initDom.testBit (v * nV + extra v) = true := by
    intro v hv hdef
    have hsp := Classical.choose_spec (hEx v hv hdef)
    have heq : extra v = Classical.choose (hEx v hv hdef) := by
      dsimp only [extra]; split
      · rfl
      · exact absurd (And.intro hv hdef) ‹_›
    rw [heq]; exact hsp
  exact sound hBaseM (fun v hv hd => ⟨(hExSpec v hv hd).1, (hExSpec v hv hd).2.1⟩)
    initDom proofTree (fun v hv hd => (hExSpec v hv hd).2.2) hCheckParts.2.2.2.2.2.2

end PEqualNP.Outside.L_lib_30823

theorem PEqualNP.Outside.L_lib_30823 :
    let N : List (List ℕ) := [[1, 5], [2, 10], [3, 11], [4, 14], [0, 16], [1, 6], [2, 7], [1, 8], [2, 9], [1, 2], [2, 3], [3, 12], [4, 13], [3, 4], [4, 15], [0, 4], [0, 17], [0, 1]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 12 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro _ M hLen hM
  exact PEqualNP.Outside.L_lib_30823.main M hLen hM
