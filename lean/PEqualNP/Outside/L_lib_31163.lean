import Mathlib.Data.Finset.Card

namespace PEqualNP.Outside.L_lib_31163

abbrev N_adj : List (List ℕ) :=
  [[1, 5], [2, 8], [3, 14], [4, 19], [0, 25], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 11], [3, 12], [2, 13], [2, 3], [3, 15], [4, 16], [3, 17], [4, 18], [3, 4], [4, 20], [0, 21], [4, 22], [0, 23], [4, 24], [0, 4], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [0, 1]]

def nV : Nat := 31
def sV : Nat := 2
def tV : Nat := 5
def allMask : Nat := 2147483647
def isDefMask : Nat := 2147483647
def basePacked : Nat := 31766108279649648927557917129229332487917865265032097408358413640842019963246145556558843134939585826327303283580062279306188014159607896897709919899099985369716566839935269498160636933015207569148987421918191502322196365629400047511222456232014159228022997086441659037541151539234
def initDom : Nat := 9745313977364883066292102956771520110246666557028285559052695649880933213169803170638209077987189962698971719986052279560740525422837909097779460706839740178170544470568188317178942384629336200407837792440835488699846207398805186240903695080575509898739766574643115586766717264129710620636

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
  (.shr 4 31980756 1573675 (.shr 7 100712470 2046771177 (.shr 18 523460 100664122 (.shr 20 1881095950 234930417 
  (.shr 22 1887387406 234930417 (.shr 24 1912553230 234930417 (.shr 30 1572879 2145894640 (.shr 30 2145909972 1573675 
  (.shr 1 2117600028 29360355 (.spl 30 8 (.shr 1 2113929244 33030371 (.shr 13 2113929244 33046499 
  (.shr 8 2113929244 33030627 (.shr 0 33030349 2114453298 (.shr 24 33030348 2114453298 
  (.spl 7 100696080 (.shr 24 33046540 2114420977 (.shr 14 33062663 2113962232 (.spl 7 100663312 (.shr 24 33128460 2114322673 
  (.shr 7 49175 2147434472 (.shr 18 33554183 2113929464 (.shr 18 2114453254 241 (.shr 24 2147483406 241 
  (.shr 0 2114452693 33030954 (.shr 1 797 2147467490 (.shr 1 50965 2147432682 (.shr 13 2113929244 33554403 
  (.shr 0 33538509 2113945138 (.shr 8 1573389 2145910258 (.win 50709 2147432938)))))))))))) (.shr 14 16407 2147467240 
  (.shr 25 1572879 65519856 (.shr 4 1572879 31965424 (.shr 18 100663326 2046804193 (.shr 18 2084045598 63422689 
  (.shr 24 2147450638 33009 (.shr 14 2114420486 33009 (.shr 13 2113929244 33062883 (.shr 0 33046733 2114436914 
  (.spl 0 2114436112 (.shr 24 2114452693 33030954 (.shr 13 33128460 2114355187 (.shr 18 2113929244 33554403 
  (.shr 25 2079867100 67616546 (.shr 25 1945665310 201818337 (.abs 25)))))) (.shr 1 1573645 2145910002 
  (.shr 18 523716 100663866 (.spl 18 514 (.shr 13 2113929244 33554403 (.shr 24 33128460 2114355187 
  (.shr 1 50965 2147432682 (.shr 0 33538509 2113945138 (.shr 8 1573389 2145910258 (.win 50709 2147432938)))))) 
  (.shr 25 1945665310 201818337 (.shr 13 2079867100 67616546 (.shr 24 33128460 2114355187 (.shr 1 50965 2147432682 
  (.shr 0 33538509 2113945138 (.shr 8 1573389 2145910258 (.win 50709 2147432938))))))))))))))))))))))) 
  (.shr 25 1572879 65519856 (.shr 4 1572879 31965424 (.shr 18 100663326 2046804193 (.shr 18 2084045598 63422689 
  (.shr 24 2147434254 49393 (.spl 0 2114452496 (.shr 24 2114452693 33030954 (.shr 13 33144844 2114338803 
  (.shr 18 2113929244 33554403 (.shr 25 2079850716 67632930 (.shr 25 1945648926 201834721 (.abs 25)))))) 
  (.shr 1 1573645 2145910002 (.shr 18 523716 100663866 (.spl 18 514 (.shr 13 2113929244 33554403 
  (.shr 24 33144844 2114338803 (.shr 1 50965 2147432682 (.shr 0 33538509 2113945138 (.shr 8 1573389 2145910258 (.win 50709 2147432938)))))) 
  (.shr 25 1945648926 201834721 (.shr 13 2079850716 67632930 (.shr 24 33144844 2114338803 (.shr 1 50965 2147432682 
  (.shr 0 33538509 2113945138 (.shr 8 1573389 2145910258 (.win 50709 2147432938)))))))))))))))))))))) 
  (.spl 7 100663296 (.shr 24 33046540 2114420977 (.shr 24 33128460 2114322673 (.win 49175 2147434472))) 
  (.shr 3 2114404110 49393 (.shr 19 2114928398 49393 (.shr 21 2118074126 49393 (.shr 23 2130657038 49393 
  (.shr 24 2147434254 49393 (.spl 7 49152 (.shr 18 100663326 2046804193 (.spl 13 2114445106 (.shr 0 33030349 2114453298 
  (.shr 24 33030348 2114453298 (.spl 24 32 (.shr 0 2114452693 33030954 (.shr 1 50965 2147432682 (.shr 1 1573645 2145894642 
  (.shr 30 2114449876 33033770 (.shr 0 2114449877 33033770 (.shr 8 50709 2147432938 (.shr 8 2117599772 29360611 
  (.shr 13 1573389 2145910258 (.shr 30 2147467740 15906 (.win 1572879 2145910768)))))))))) (.shr 13 33144844 2114338803 
  (.shr 18 31 2147483616 (.shr 30 1572879 2145910768 (.win 2117599260 524066))))))) (.shr 3 507916 33046499 
  (.shr 4 507932 33046499 (.shr 4 1047572 32506859 (.shr 18 100663326 2046820321 (.shr 30 2114976788 32506859 
  (.spl 1 2114322448 (.shr 24 33144844 2114322675 (.shr 0 2114452501 33031146 (.win 33031117 2114437170))) 
  (.spl 8 2114322675 (.shr 24 33144844 2114322931 (.shr 0 2114452501 33031146 (.shr 1 33031117 2114437170 
  (.shr 30 2139603412 7880235 (.shr 8 2117599772 29360611 (.shr 24 33128652 2114322739 (.shr 0 2114437589 33046058 (.win 33030669 2114437618)))))))) 
  (.spl 19 224 (.shr 0 2114452501 525290 (.shr 1 33031117 2114437170 (.shr 30 2139603412 7880235 
  (.shr 0 32555029 2114928618 (.shr 30 2117124116 30359531 (.shr 1 2113979924 33503467 (.shr 8 2113979924 33503723 
  (.shr 18 2113929756 33553891 (.shr 13 31 2147483616 (.shr 24 33128652 2114338611 (.shr 8 2117075484 29375971 
  (.shr 24 33144844 2114338803 (.shr 0 2114449877 33033770 (.win 1573389 2145894898)))))))))))))) 
  (.spl 3 224 (.shr 0 2114452501 1002 (.shr 1 33031117 2114437170 (.shr 30 2139603412 7880235 (.shr 0 32555029 2114404330 
  (.shr 30 2117124116 29835243 (.shr 1 2113979924 33503467 (.shr 8 2113979924 33503723 (.shr 18 2113929756 33553891 
  (.shr 13 31 2147483616 (.shr 24 33128652 2114338611 (.shr 8 2117075484 29375971 (.shr 24 33144844 2114338803 
  (.shr 0 2114449877 33033770 (.win 1573389 2145894898)))))))))))))) (.spl 0 2114452500 (.shr 20 2114452501 1573866 
  (.shr 24 2114452501 33031146 (.shr 13 33144844 2114338803 (.shr 18 31 2147483616 (.shr 1 2117075740 29868259 
  (.shr 30 2139603412 7880235 (.shr 3 459023 2147024624 (.shr 13 32620556 2114863091 (.shr 19 983311 2146500336 
  (.shr 13 32096268 2115387379 (.shr 30 1572879 2145910768 (.shr 13 2117074972 29884387 (.shr 20 2141176028 6307619 (.win 2044707020 102776626)))))))))))))) 
  (.shr 1 33031117 2114437170 (.shr 30 2139603412 7880235 (.spl 30 512 (.shr 1 2113979924 33503467 
  (.shr 8 2113979924 33503723 (.shr 18 2113929756 33553891 (.shr 13 31 2147483616 (.shr 24 33128652 2114338611 
  (.shr 8 2117075484 29375971 (.shr 0 32505869 2114961906 (.shr 24 33144844 2114338803 (.shr 0 2114449877 33033770 (.win 1573389 2145894898)))))))))) 
  (.shr 3 15 2147467504 (.shr 19 2117124116 30359531 (.shr 13 2117074972 29376483 
  (.spl 0 512 (.shr 8 541 2147483106 (.shr 24 50709 2147432938 (.shr 13 32620556 2114863091 (.shr 13 32096268 2115387379 
  (.shr 19 1032396 2112896818 (.shr 20 2044707020 102776626 (.win 6815759 2140651760))))))) 
  (.spl 13 2097152 (.shr 19 1032396 2112896818 (.shr 0 2044707021 102776626 (.shr 20 6815759 2140651760 
  (.shr 24 2044707020 102776626 (.shr 0 2114437589 33046058 (.win 2146325 2145337322)))))) 
  (.spl 13 524288 (.shr 0 32505869 2114977778 (.shr 24 32506060 2114977587 (.shr 24 32620556 2114863091 
  (.shr 0 2114437589 33046058 (.win 2114976981 32506666))))) (.shr 19 1032396 2112896818 (.shr 20 6815759 2140667888 
  (.shr 24 32096268 2115387379 (.shr 0 2117058589 30425058 (.shr 0 2114437397 33046250 (.shr 0 2115501077 31982570 
  (.shr 21 29360349 2118123298 (.shr 21 3129548 2094022450 (.shr 22 27787279 2119696368 (.shr 21 19873551 2127610096 
  (.shr 23 2135998484 11485163 (.win 15319052 2132164595))))))))))))))))))))))))))))))))) (.shr 24 33046540 2114420977 
  (.shr 23 16269324 2131198193 (.shr 21 3686412 2143781105 (.shr 19 540684 2146926833 (.shr 3 16396 2147451121 
  (.shr 24 33128460 2114322673 (.shr 23 16351244 2131099889 (.shr 21 3768332 2143682801 (.shr 19 622604 2146828529 
  (.shr 3 98316 2147352817 (.shr 18 2114453254 241 (.shr 30 2114976788 32506859 (.shr 0 2114452501 33031146 
  (.shr 1 33031117 2114437170 (.shr 30 2139603412 7880235 (.shr 0 2114437397 33046250 (.shr 8 33030861 2114437426 
  (.spl 30 512 (.shr 13 1572879 2145910768 (.shr 8 2113929756 33553891 (.win 2113979924 33503723))) 
  (.shr 19 2117124116 30359531 (.shr 20 6815759 2140651760 (.shr 21 19873551 2127610096 (.shr 22 2135998484 11485163 
  (.shr 21 28311311 2119172336 (.win 2127609876 19873771)))))))))))))))))))))))))))))))))))))))))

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

end PEqualNP.Outside.L_lib_31163

theorem PEqualNP.Outside.L_lib_31163 :
    let N : List (List ℕ) := [[1, 5], [2, 8], [3, 14], [4, 19], [0, 25], [1, 6], [2, 7], [1, 2], [2, 9], [3, 10], [2, 11], [3, 12], [2, 13], [2, 3], [3, 15], [4, 16], [3, 17], [4, 18], [3, 4], [4, 20], [0, 21], [4, 22], [0, 23], [4, 24], [0, 4], [0, 26], [1, 27], [0, 28], [1, 29], [0, 30], [0, 1]]
    ∀ M : List (List ℕ), M.length = 31 →
      (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j) := by
  intro _ M hLen hM
  exact PEqualNP.Outside.L_lib_31163.main M hLen hM
