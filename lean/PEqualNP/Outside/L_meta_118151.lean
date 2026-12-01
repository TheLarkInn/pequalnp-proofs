import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_118151

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def target (x : Fin 8 → Bool) : Bool :=
  (x 4 && x 5) || ((x 4 || x 5 || x 6) && (x 0 || x 7)) ||
    ((x 1 || x 2 || x 3) && (x 6 || x 7))

private def witness : List Gate :=
  [⟨.or, [4,5]⟩, ⟨.or, [1,2]⟩, ⟨.or, [9,3]⟩,
   ⟨.or, [0,7]⟩, ⟨.or, [8,6]⟩, ⟨.and, [11,12]⟩, ⟨.and, [4,5]⟩,
   ⟨.or, [6,7]⟩, ⟨.and, [10,15]⟩, ⟨.or, [13,14]⟩, ⟨.or, [17,16]⟩]

set_option maxRecDepth 100000 in
private theorem truth : ∀ x : Fin 8 → Bool, decide (∃ i < ([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) = target x := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upper : ∀ x : Fin 8 → Bool,
    Circuit.eval ⟨witness,18⟩ (List.ofFn x) = target x := by decide +kernel


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev Wd (m : Nat) := BitVec m

private def HasW {m} (S : List (Wd m)) (x : Wd m) : Prop :=
  x = 0 ∨ x = ~~~0 ∨ ∃ a ∈ S, x = a ∨ x = ~~~a

private theorem oldW {S : List (Wd m)} {x} (h : x ∈ S) : HasW S x :=
  .inr (.inr ⟨x, h, .inl rfl⟩)

private theorem negW {S : List (Wd m)} {x} (h : HasW S x) : HasW S (~~~x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · exact .inr (.inr ⟨_, ha, .inr rfl⟩)
  · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

private theorem moveW {S T : List (Wd m)} (h : ∀ a ∈ S, HasW T a)
    {x} (hx : HasW S x) : HasW T x := by
  rcases hx with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact h _ ha
  · exact negW (h a ha)

private inductive Walk {m} (t : Wd m) : Nat → List (Wd m) → Prop where
  | stop {k S} (h : HasW S t) : Walk t k S
  | step {k S a b} (ha : HasW S a) (hb : HasW S b)
      (rest : Walk t k ((a &&& b) :: S)) : Walk t (k+1) S

private theorem padW {t : Wd m} {k S} (h : Walk t k S) : Walk t (k+1) S := by
  induction h with
  | stop h => exact .stop h
  | step a b rest ih => exact .step a b ih

private def truncW {m} (n : Nat) (x : Wd m) : Wd n := x.extractLsb' 0 n

private theorem cutNeg {m n} (hn : n ≤ m) (x : Wd m) :
    truncW n (~~~x) = ~~~(truncW n x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : i < m := by omega
  simp [truncW, hi, hm]

private theorem cutZero (m n : Nat) : truncW n (0 : Wd m) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [truncW]

private theorem cutHas {m n} (hn : n ≤ m) {S : List (Wd m)} {T : List (Wd n)}
    (sub : ∀ x ∈ S, HasW T (truncW n x)) {x} (h : HasW S x) : HasW T (truncW n x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · exact .inl (cutZero ..)
  · exact .inr (.inl (by rw [cutNeg hn, cutZero]))
  · exact sub _ ha
  · rw [cutNeg hn]; exact negW (sub a ha)

private theorem cutWalk {m n} (hn : n ≤ m) {t : Wd m} {k S} (w : Walk t k S)
    (T : List (Wd n)) (sub : ∀ x ∈ S, HasW T (truncW n x)) : Walk (truncW n t) k T := by
  induction w generalizing T with
  | stop h => exact .stop (cutHas hn sub h)
  | @step k S a b ha hb rest ih =>
    apply Walk.step (cutHas hn sub ha) (cutHas hn sub hb)
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact oldW (by rw [show truncW n (a &&& b) = _ from BitVec.extractLsb'_and]; exact List.mem_cons_self)
    · exact moveW (fun _ hw => oldW (List.mem_cons_of_mem _ hw)) (sub x h)

private def FlatW {m} (x : Wd m) := x = 0 ∨ x = ~~~0

private theorem cutDrop {m n} (hn : n ≤ m) (i j : Fin m) {t : Wd m}
    (sep : t.getLsbD i ≠ t.getLsbD j) (nf : ¬ FlatW (truncW n t))
    {k S} (w : Walk t k S) (T : List (Wd n)) (sub : ∀ x ∈ S, HasW T (truncW n x))
    (flat : ∀ x ∈ S, x.getLsbD i ≠ x.getLsbD j → FlatW (truncW n x)) :
    ∃ d < k, Walk (truncW n t) d T := by
  induction w generalizing T with
  | stop h =>
    rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
    · exact False.elim (nf (.inl (cutZero ..)))
    · exact False.elim (nf (.inr (by rw [cutNeg hn, cutZero])))
    · exact False.elim (nf (flat _ ha sep))
    · have h : a.getLsbD i ≠ a.getLsbD j := by
        intro e; exact sep (by simp only [BitVec.getLsbD_not, decide_eq_true i.isLt, decide_eq_true j.isLt, e])
      rcases flat a ha h with fl | fl
      · exact False.elim (nf (.inr (by rw [cutNeg hn, fl])))
      · exact False.elim (nf (.inl (by rw [cutNeg hn, fl, BitVec.not_not])))
  | @step k S a b ha hb rest ih =>
    have lift {v} (h : HasW S v) (e : v.getLsbD i ≠ v.getLsbD j) : FlatW (truncW n v) := by
      rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
      · exact .inl (cutZero ..)
      · exact .inr (by rw [cutNeg hn, cutZero])
      · exact flat _ ha e
      · have d : a.getLsbD i ≠ a.getLsbD j := fun eq => e (by simp only [BitVec.getLsbD_not, decide_eq_true i.isLt, decide_eq_true j.isLt, eq])
        rcases flat a ha d with fl | fl
        · exact .inr (by rw [cutNeg hn, fl])
        · exact .inl (by rw [cutNeg hn, fl, BitVec.not_not])
    have eq : truncW n (a &&& b) = truncW n a &&& truncW n b := BitVec.extractLsb'_and
    by_cases hz : HasW T (truncW n (a &&& b))
    · exact ⟨k, by omega, cutWalk hn rest T (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hz) (sub x))⟩
    · have same : (a &&& b).getLsbD i = (a &&& b).getLsbD j := by
        by_contra diff
        have e : a.getLsbD i ≠ a.getLsbD j ∨ b.getLsbD i ≠ b.getLsbD j := by
          by_contra! h
          exact diff (by simp only [BitVec.getLsbD_and, h.1, h.2])
        rcases e with d | d
        · rcases lift ha d with f | f
          · exact hz (.inl (by rw [eq, f]; simp))
          · apply hz; rw [eq, f]; simpa using cutHas hn sub hb
        · rcases lift hb d with f | f
          · exact hz (.inl (by rw [eq, f]; simp))
          · apply hz; rw [eq, f]; simpa using cutHas hn sub ha
      obtain ⟨d, hd, walk⟩ := ih ((truncW n a &&& truncW n b) :: T) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · rw [eq]; exact oldW List.mem_cons_self
        · exact moveW (fun _ hw => oldW (List.mem_cons_of_mem _ hw)) (sub x h)) (by
        intro x hx e
        rcases List.mem_cons.mp hx with rfl | h
        · exact False.elim (e same)
        · exact flat _ h e)
      exact ⟨d+1, by omega, .step (cutHas hn sub ha) (cutHas hn sub hb) walk⟩

private def hasB {m} (s : List (Wd m)) (x : Wd m) :=
  x == 0 || x == ~~~0 || s.any (fun a => x == a || x == ~~~a)

private theorem hasBok {s : List (Wd m)} {x} (h : hasB s x = true) : HasW s x := by
  simp only [hasB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  exact h.elim (fun h => h.elim Or.inl (fun h => .inr (.inl h))) (fun h => .inr (.inr h))

private theorem checkedDrop {m n} (hn : n ≤ m) (i j : Fin m) {t : Wd m}
    (sep : t.getLsbD i ≠ t.getLsbD j) (nf : ¬ FlatW (truncW n t))
    {k S} (w : Walk t k S) (T : List (Wd n))
    (ok : S.all (fun x => hasB T (truncW n x) &&
      (x.getLsbD i == x.getLsbD j || truncW n x == 0 || truncW n x == ~~~0)) = true) :
    ∃ d < k, Walk (truncW n t) d T := by
  have f := List.all_eq_true.mp ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at f
  apply cutDrop hn i j sep nf w T (fun x hx => hasBok (f x hx).1)
  intro x hx ne
  rcases (f x hx).2 with (he | h) | h
  · exact False.elim (ne he)
  · exact .inl h
  · exact .inr h


private def normW {m} (a : Wd m) := BitVec.ofNat m (min a.toNat (~~~a).toNat)

private theorem normNeg (a : Wd m) : normW (~~~a) = normW a := by
  simp only [normW, BitVec.not_not, min_comm]

private theorem normPhase (a : Wd m) : a = normW a ∨ a = ~~~(normW a) := by
  unfold normW; rw [Nat.min_def]
  split
  · exact .inl (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  · exact .inr (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.not_not])

private def mixes {m} (a b : Wd m) : List (Wd m) :=
  [normW (a &&& b), normW ((~~~a) &&& b), normW (a &&& (~~~b)), normW ((~~~a) &&& (~~~b))]

private theorem mixedOf (a b x y : Wd m) (ha : a = x ∨ a = ~~~x) (hb : b = y ∨ b = ~~~y) :
    normW (a &&& b) ∈ mixes x y := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [mixes]

private def pool {m} (S : List (Wd m)) : Finset (Wd m) := (S.map normW).toFinset.erase 0

private theorem poolWord {S : List (Wd m)} {x} (h : HasW S x) (nz : normW x ≠ 0) :
    normW x ∈ pool S := by
  rcases h with rfl | rfl | ⟨v, hv, rfl | rfl⟩
  · simp [normW] at nz
  · rw [normNeg] at nz; simp [normW] at nz
  · exact Finset.mem_erase.mpr ⟨nz, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hv, rfl⟩)⟩
  · rw [normNeg] at nz ⊢
    exact Finset.mem_erase.mpr ⟨nz, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hv, rfl⟩)⟩

private inductive LiveW {m} (t : Wd m) : Nat → Finset (Wd m) → Prop where
  | stop : LiveW t 0 {t}
  | step {k a b z R} (ne : a ≠ b) (fresh : z ∉ insert a (insert b R))
      (nonzero : z ≠ 0) (op : z ∈ mixes a b) (tail : LiveW t k (insert z R)) :
      LiveW t (k+1) (insert a (insert b R))

private theorem liveSize {t : Wd m} {k S} (l : LiveW t k S) : S.card ≤ k+1 := by
  induction l with
  | stop => simp
  | @step k a b z R ne fresh nz op tail ih =>
    have h : z ∉ R := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem h] at ih
    have h1 := Finset.card_insert_le a (insert b R)
    have h2 := Finset.card_insert_le b R
    omega

private theorem liveW {t : Wd m} (nz : normW t ≠ 0) {k W} (w : Walk t k W) :
    ∃ d ≤ k, ∃ S ⊆ pool W, LiveW (normW t) d S := by
  induction w with
  | stop h =>
    exact ⟨0, Nat.zero_le _, _, Finset.singleton_subset_iff.mpr (poolWord h nz), .stop⟩
  | @step k W a b ha hb rest ih =>
    obtain ⟨d, hd, S, hs, hl⟩ := ih
    by_cases sub : S ⊆ pool W
    · exact ⟨d, by omega, S, sub, hl⟩
    · let z := normW (a &&& b)
      have casesW {v} (h : v ∈ S) : v ≠ 0 ∧ (v = z ∨ v ∈ pool W) := by
        have pv := hs h
        simp only [pool, List.map_cons, List.toFinset_cons, Finset.mem_erase, Finset.mem_insert] at pv ⊢
        exact ⟨pv.1, pv.2.imp_right fun h => ⟨pv.1,h⟩⟩
      obtain ⟨v, hv, hw⟩ := Finset.not_subset.mp sub
      have vz : v = z := (casesW hv).2.resolve_right hw
      subst v
      have zn := (casesW hv).1
      have other {v} (h : v ∈ S.erase z) : v ∈ pool W :=
        (casesW (Finset.mem_of_mem_erase h)).2.resolve_left (Finset.ne_of_mem_erase h)
      have noArg {u} (hu : HasW W u) : z ≠ normW u := by
        intro he; exact hw (he ▸ poolWord hu (he ▸ zn))
      have an : normW a ≠ 0 := by
        intro eq
        rcases normPhase a with h | h <;> rw [eq] at h
        · exact zn (by simp [z, h, normW])
        · exact noArg hb (by simp [z, h])
      have bn : normW b ≠ 0 := by
        intro eq
        rcases normPhase b with h | h <;> rw [eq] at h
        · exact zn (by simp [z, h, normW])
        · exact noArg ha (by simp [z, h])
      have ab : normW a ≠ normW b := by
        intro eq
        rcases normPhase a with aa | aa <;> rcases normPhase b with bb | bb <;> rw [eq] at aa
        · exact noArg hb (by simp only [z, show a = b from aa.trans bb.symm, BitVec.and_self])
        · have e := congrArg₂ (fun x y : Wd m => x &&& y) aa bb
          exact zn (by simp [z, e, normW])
        · have e := congrArg₂ (fun x y : Wd m => x &&& y) aa bb
          exact zn (by simp [z, e, normW])
        · exact noArg hb (by simp only [z, show a = b from aa.trans bb.symm, BitVec.and_self])
      have op : z ∈ mixes (normW a) (normW b) := mixedOf a b _ _ (normPhase a) (normPhase b)
      have src : insert (normW a) (insert (normW b) (S.erase z)) ⊆ pool W := by
        exact Finset.insert_subset (poolWord ha an) (Finset.insert_subset (poolWord hb bn) (fun _ => other))
      have fresh : z ∉ insert (normW a) (insert (normW b) (S.erase z)) := fun h => hw (src h)
      exact ⟨d+1, by omega, _, src, .step ab fresh zn op (by rwa [Finset.insert_erase hv])⟩


private def partW {p} (v : Wd (p+p)) : Wd p :=
  v.extractLsb' 0 p ^^^ v.extractLsb' p p

private def coverW {p} (w : List (Wd (p+p))) : Wd p :=
  w.foldr (fun x c => partW x ||| c) 0

private def dropPair {m} (w : List (Wd m)) (a b : Wd m) :=
  w.filter (fun x => x != a && x != b)

private def choicesW {m} (a b z : Wd m) (r : List (Wd m)) :=
  [z :: r, z :: a :: r, z :: b :: r, z :: a :: b :: r]

private def testW {p} (target : Wd (p+p)) : Nat → List (Wd (p+p)) → Bool
  | 0, w => w.contains target
  | k+1, w => w.contains target || (w.length ≤ k+2 && coverW w == ~~~0 &&
      w.any (fun a => w.any (fun b => a.toNat < b.toNat &&
        let r := dropPair w a b
        (mixes a b).any (fun z => z != 0 && !w.contains z &&
          (choicesW a b z r).any (fun next => next.length ≤ k+1 && testW target k next)))))

private def SameW {m} (i j : Fin m) (x : Wd m) := x.getLsbD i = x.getLsbD j

private theorem sameNeg {i j : Fin m} {x : Wd m} (h : SameW i j x) : SameW i j (~~~x) := by
  unfold SameW at *
  simp only [BitVec.getLsbD_not, decide_eq_true i.isLt, decide_eq_true j.isLt, h]

private theorem sameNorm {i j : Fin m} {x : Wd m} (h : SameW i j x) : SameW i j (normW x) := by
  rcases normPhase x with e | e
  · rwa [← e]
  · have eq : normW x = ~~~x := (BitVec.not_not (b := normW x)).symm.trans (congrArg (fun v => ~~~v) e.symm)
    rw [eq]; exact sameNeg h

private theorem sameMix {i j : Fin m} {a b z : Wd m} (op : z ∈ mixes a b)
    (ha : SameW i j a) (hb : SameW i j b) : SameW i j z := by
  have both {x y : Wd m} (hx : SameW i j x) (hy : SameW i j y) : SameW i j (x &&& y) := by
    unfold SameW at *
    simp only [BitVec.getLsbD_and, hx, hy]
  simp only [mixes, List.mem_cons, List.not_mem_nil, or_false] at op
  rcases op with rfl | rfl | rfl | rfl
  · exact sameNorm (both ha hb)
  · exact sameNorm (both (sameNeg ha) hb)
  · exact sameNorm (both ha (sameNeg hb))
  · exact sameNorm (both (sameNeg ha) (sameNeg hb))

private theorem distinguishes {t : Wd m} {k S} (l : LiveW t k S) (i j : Fin m)
    (same : ∀ x ∈ S, SameW i j x) : SameW i j t := by
  induction l with
  | stop => exact same _ (by simp)
  | @step k a b z R ne fresh nz op tail ih =>
    apply ih
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact sameMix op (same _ (by simp)) (same _ (by simp))
    · exact same _ (by simp [h])

private theorem coverBit {i : Fin p} (w : List (Wd (p+p))) :
    (coverW w).getLsbD i = true ↔ ∃ x ∈ w, (partW x).getLsbD i = true := by
  induction w with
  | nil => simp [coverW]
  | cons a w ih =>
    change (partW a ||| coverW w).getLsbD i = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    simp

private theorem covered {p} {t : Wd (p+p)} (hp : partW t = ~~~0) {k} {w : List (Wd (p+p))}
    (l : LiveW t k w.toFinset) : coverW w = ~~~0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : p+i < p+p := by omega
  have one : (~~~(0 : Wd p)).getLsbD i = true := by simp [hi]
  rw [one]
  apply (coverBit (i := ⟨i,hi⟩) w).mpr
  by_contra! h
  have bits (x : Wd (p+p)) : (partW x).getLsbD i =
      (x.getLsbD i ^^ x.getLsbD (p+i)) := by
    simp only [partW, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', decide_eq_true hi,
      Bool.true_and, Nat.zero_add]
  have same := distinguishes l (⟨i, by omega⟩ : Fin (p+p)) ⟨p+i,hj⟩ (by
    intro x hx
    have v : (partW x).getLsbD i = false := Bool.eq_false_iff.mpr (h x (List.mem_toFinset.mp hx))
    rw [bits] at v
    change x.getLsbD i = x.getLsbD (p+i)
    have sameBit (a b : Bool) : (a ^^ b) = false → a = b := by cases a <;> cases b <;> decide
    exact sameBit _ _ v)
  change t.getLsbD i = t.getLsbD (p+i) at same
  have no := bits t
  rw [hp, one, same] at no
  simpa using no

private theorem swapMix (a b z : Wd m) (h : z ∈ mixes a b) : z ∈ mixes b a := by
  simp only [mixes, List.mem_cons, List.not_mem_nil, or_false] at *
  rcases h with rfl | rfl | rfl | rfl
  all_goals first
    | exact .inl (congrArg normW (BitVec.and_comm ..))
    | exact .inr (.inl (congrArg normW (BitVec.and_comm ..)))
    | exact .inr (.inr (.inl (congrArg normW (BitVec.and_comm ..))))
    | exact .inr (.inr (.inr (congrArg normW (BitVec.and_comm ..))))

private theorem pickChild {m} (w : List (Wd m)) (nd : w.Nodup) {a b z R}
    (base : w.toFinset = insert a (insert b R)) (ne : a ≠ b) (fresh : z ∉ w.toFinset) :
    ∃ next ∈ choicesW a b z (dropPair w a b), next.Nodup ∧ next.toFinset = insert z R := by
  let r := dropPair w a b
  have hr : r.Nodup := List.Nodup.filter _ nd
  have mem (x : Wd m) : x ∈ r ↔ x ∈ R ∧ x ≠ a ∧ x ≠ b := by
    unfold r dropPair; rw [List.mem_filter]
    simp only [Bool.and_eq_true, bne_iff_ne]
    rw [← List.mem_toFinset, base, Finset.mem_insert, Finset.mem_insert]
    tauto
  have ar : a ∉ r := fun h => (mem a |>.mp h).2.1 rfl
  have br : b ∉ r := fun h => (mem b |>.mp h).2.2 rfl
  have zr : z ∉ r := fun h => fresh (base ▸ (by simp [(mem z |>.mp h).1]))
  have za : z ≠ a := fun e => fresh (by rw [base,e]; simp)
  have zb : z ≠ b := fun e => fresh (by rw [base,e]; simp)
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · refine ⟨z :: a :: b :: r, by simp [choicesW, r], by simp [hr, ar, br, zr, ne, za, zb], ?_⟩
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, mem]
    grind
  · refine ⟨z :: a :: r, by simp [choicesW, r], by simp [hr, ar, zr, za], ?_⟩
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, mem]
    grind
  · refine ⟨z :: b :: r, by simp [choicesW, r], by simp [hr, br, zr, zb], ?_⟩
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, mem]
    grind
  · refine ⟨z :: r, by simp [choicesW, r], by simp [hr, zr], ?_⟩
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, mem]
    grind

private theorem testComplete {p} {t : Wd (p+p)} (hp : partW t = ~~~0) (k : Nat)
    {d S} (l : LiveW t d S) (lim : d ≤ k) (w : List (Wd (p+p))) (nd : w.Nodup)
    (hw : w.toFinset = S) : testW t k w = true := by
  induction k generalizing d S w with
  | zero =>
    have e : d = 0 := by omega
    subst d
    cases l
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (hw ▸ (by simp)))
  | succ k ih =>
    have card := liveSize l
    rw [← hw, List.toFinset_card_of_nodup nd] at card
    have cov := covered hp (hw ▸ l)
    rw [testW, Bool.or_eq_true]
    cases l with
    | stop => exact .inl (List.contains_iff_mem.mpr (List.mem_toFinset.mp (hw ▸ (by simp))))
    | @step d a b z R ne fresh nz op tail =>
      right
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true]
      refine ⟨⟨by omega, cov⟩, ?_⟩
      have step (a b : Wd (p+p)) (order : a.toNat < b.toNat) (base : w.toFinset = insert a (insert b R))
          (op : z ∈ mixes a b) : ∃ a ∈ w, ∃ b ∈ w, a.toNat < b.toNat ∧
          ∃ v ∈ mixes a b, (v != 0 && !w.contains v) = true ∧
          ∃ n ∈ choicesW a b v (dropPair w a b), n.length ≤ k+1 ∧ testW t k n = true := by
        have df : a ≠ b := by intro e; subst b; omega
        obtain ⟨n, hn, nn, en⟩ := pickChild w nd base df (hw ▸ fresh)
        have ch := liveSize tail
        rw [← en, List.toFinset_card_of_nodup nn] at ch
        refine ⟨a, List.mem_toFinset.mp (base ▸ (by simp)), b, List.mem_toFinset.mp (base ▸ (by simp)),
          order, z, op, ?_, n, hn, by omega, ih tail (by omega) n nn en⟩
        rw [Bool.and_eq_true, bne_iff_ne]
        exact ⟨nz, by simp [← List.mem_toFinset, hw, fresh]⟩
      by_cases order : a.toNat < b.toNat
      · simpa only [Bool.and_eq_true] using step a b order hw op
      · have rev : b.toNat < a.toNat := by
          have h : a.toNat ≠ b.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq)
          omega
        simpa only [Bool.and_eq_true] using step b a rev (hw.trans (Finset.insert_comm ..)) (swapMix a b z op)

private theorem rejectedCore {p} (t : Wd (p+p)) (stock base : List (Wd (p+p))) (k : Nat)
    (nz : normW t ≠ 0) (hp : partW (normW t) = ~~~0) (nd : base.Nodup)
    (inc : pool stock ⊆ base.toFinset)
    (no : base.sublists.any (fun w => testW (normW t) k w) = false) :
    ∀ d, Walk t d stock → k < d := by
  intro d walk
  by_contra! h
  obtain ⟨c, hc, S, hs, path⟩ := liveW nz walk
  let w := base.filter (fun x => x ∈ S)
  have eq : w.toFinset = S := by
    ext x; simp only [w, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (inc (hs hx)), hx⟩⟩
  have hpw := testComplete hp k path (by omega) w (List.Nodup.filter _ nd) eq
  have yes : base.sublists.any (fun w => testW (normW t) k w) = true :=
    List.any_eq_true.mpr ⟨w, List.mem_sublists.mpr (List.filter_sublist ..), hpw⟩
  rw [no] at yes
  contradiction


private def rawArg {m} (w : List (Wd m)) (g : Gate) (i : Nat) (fallback : Wd m) :=
  (g.inputs[i]?.map (fun j => w.getD j 0)).getD fallback

private def wideGate {m} (w : List (Wd m)) (g : Gate) : Wd m :=
  match g.op with
  | .and => rawArg w g 0 (~~~0) &&& rawArg w g 1 (~~~0)
  | .or => ~~~((~~~(rawArg w g 0 0)) &&& ~~~(rawArg w g 1 0))
  | .not => ~~~(rawArg w g 0 0)
  | _ => 0

private def wideAdd {m} (w : List (Wd m)) (g : Gate) := w ++ [wideGate w g]
private def laneW {m} (i : Fin m) (x : Wd m) := x.getLsbD i
private def boolAdd (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def costW (gs : List Gate) := (gs.filter fun g => !(g.op matches .not)).length

private theorem simW {m} (i : Fin m) (gs : List Gate) (w : List (Wd m))
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gs.foldl wideAdd w).map (laneW i) = gs.foldl boolAdd (w.map (laneW i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rcases fan g List.mem_cons_self with ⟨hop, len⟩
    change (g.op = GateOp.and ∨ g.op = .or ∨ g.op = .not) at hop
    simp only [List.foldl_cons]
    rw [ih _ (fun g hg => fan g (List.mem_cons_of_mem _ hg))]
    congr 1
    have rd (j : Nat) : (w.map (laneW i)).getD j false = laneW i (w.getD j 0) := by
      simpa [laneW] using List.getD_map w (0 : Wd m) (n := j) (laneW i)
    rcases g with ⟨o,ins⟩
    change ins.length ≤ 2 at len
    change o = .and ∨ o = .or ∨ o = .not at hop
    rcases ins with _ | ⟨a, _ | ⟨b, tail⟩⟩
    all_goals try (have et : tail = [] := List.length_eq_zero_iff.mp (by simpa [List.length_cons] using len); subst tail)
    all_goals rcases hop with rfl | rfl | rfl
    all_goals simp only [wideAdd, boolAdd, List.map_append, List.map_cons, List.map_nil,
      wideGate, rawArg, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, rd, laneW,
      BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true i.isLt, Bool.true_and,
      GateOp.eval, List.all_nil, List.all_cons, List.any_nil, List.any_cons, List.headD_cons,
      List.headD_nil, id_eq, Bool.and_true, Bool.or_false, Bool.not_and, Bool.not_not] <;> simp

private theorem bankArg {m} (w : List (Wd m)) (g : Gate) (i) (v : Wd m) (hv : HasW w v) :
    HasW w (rawArg w g i v) := by
  unfold rawArg
  cases g.inputs[i]? with
  | none => exact hv
  | some j =>
    by_cases h : j < w.length
    · exact oldW (by simp [List.getD_eq_getElem?_getD, h])
    · exact .inl (by simp [List.getD_eq_getElem?_getD, h])

private theorem walkMap {m} {t : Wd m} {k S} (walk : Walk t k S) (T)
    (sub : ∀ x ∈ S, HasW T x) : Walk t k T := by
  induction walk generalizing T with
  | stop h => exact .stop (moveW sub h)
  | @step d S a b ha hb rest ih =>
    apply Walk.step (moveW sub ha) (moveW sub hb)
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact oldW List.mem_cons_self
    · exact moveW (fun _ hw => oldW (List.mem_cons_of_mem _ hw)) (sub x h)

private theorem costWalk {m} (gs : List Gate) (o : Nat) (w : List (Wd m)) :
    Walk ((gs.foldl wideAdd w).getD o 0) (costW gs) w := by
  induction gs generalizing w with
  | nil =>
    apply Walk.stop
    by_cases h : o < w.length
    · exact oldW (by simpa [List.getD_eq_getElem?_getD, h] using List.getElem_mem (l := w) h)
    · exact .inl (by simp [List.getD_eq_getElem?_getD, h])
  | cons g gs ih =>
    have sub (T) (h : ∀ x ∈ w, HasW T x) (new : HasW T (wideGate w g)) :
        Walk (((g :: gs).foldl wideAdd w).getD o 0) (costW gs) T := by
      apply walkMap (ih (wideAdd w g))
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · simpa only [List.mem_singleton.mp hx] using new
    have inc (z) : ∀ x ∈ w, HasW (z::w) x := fun x hx => oldW (List.mem_cons_of_mem _ hx)
    have zero : HasW w 0 := .inl rfl
    have one : HasW w (~~~0) := .inr (.inl rfl)
    cases op : g.op with
    | and =>
      simp only [costW, List.filter_cons, op]
      exact .step (bankArg w g 0 _ one) (bankArg w g 1 _ one)
        (sub _ (inc _) (by unfold wideGate; rw [op]; exact oldW List.mem_cons_self))
    | or =>
      simp only [costW, List.filter_cons, op]
      exact .step (negW (bankArg w g 0 0 zero)) (negW (bankArg w g 1 0 zero))
        (sub _ (inc _) (by unfold wideGate; rw [op]; exact negW (oldW List.mem_cons_self)))
    | not =>
      simpa [costW, List.filter_cons, op] using
        sub w (fun _ => oldW) (by unfold wideGate; rw [op]; exact negW (bankArg w g 0 0 zero))
    | mod q =>
      simpa [costW, List.filter_cons, op] using
        padW (sub w (fun _ => oldW) (by unfold wideGate; rw [op]; exact zero))
    | maj =>
      simpa [costW, List.filter_cons, op] using
        padW (sub w (fun _ => oldW) (by unfold wideGate; rw [op]; exact zero))

private theorem countNot (C : Circuit) (notGate : ∃ g ∈ C.gates, g.op = .not) :
    costW C.gates < C.size := by
  obtain ⟨g, hg, op⟩ := notGate
  exact List.length_filter_lt_length_iff_exists.mpr ⟨g, hg, by simp [op]⟩

private theorem modelW {m} (t : Wd m) (cols : List (Wd m)) (rows : Fin m → Fin 8 → Bool)
    (f : (Fin 8 → Bool) → Bool) (hc : ∀ r, cols.map (laneW r) = List.ofFn (rows r))
    (ht : ∀ r, laneW r t = f (rows r)) (C : Circuit) (fan : FanInTwo C)
    (correct : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = f x) : Walk t (costW C.gates) cols := by
  have eq : (C.gates.foldl wideAdd cols).getD C.output 0 = t := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let r : Fin m := ⟨i,hi⟩
    have h := congrArg (fun w : List Bool => w.getD C.output false) (simW r C.gates cols fan)
    have get := List.getD_map (C.gates.foldl wideAdd cols) (0 : Wd m) (n := C.output) (laneW r)
    change laneW r ((C.gates.foldl wideAdd cols).getD C.output 0) = laneW r t
    rw [hc r] at h
    have hz : laneW r 0 = false := Nat.zero_testBit _
    rw [hz] at get
    exact get.symm.trans (h.trans ((correct (rows r)).trans (ht r).symm))
  rw [← eq]
  exact costWalk C.gates C.output cols


private def sameBank {m} (a b : List (Wd m)) :=
  a.all b.contains && b.all a.contains

private theorem bankEq {a b : List (Wd m)} (h : sameBank a b = true) : a.toFinset = b.toFinset := by
  simp only [sameBank, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext x
  simp only [List.mem_toFinset]
  exact ⟨h.1 x, h.2 x⟩

private def oneW {p} (t : Wd (p+p)) (k : Nat) (w : List (Wd (p+p)))
    (next : List (Wd (p+p)) → Bool) : Bool :=
  w.contains t || w.any (fun a => w.any (fun b => a.toNat < b.toNat &&
    let r := dropPair w a b
    (mixes a b).any (fun z => z != 0 && !w.contains z &&
      (choicesW a b z r).any (fun v => v.length ≤ k+1 && next v))))

private def Deny {p} (t : Wd (p+p)) (k : Nat) (w : List (Wd (p+p))) :=
  ∀ d ≤ k, ¬ LiveW t d w.toFinset

private theorem barrierW {p} (t : Wd (p+p)) (hp : partW t = ~~~0) (k)
    (w : List (Wd (p+p))) (nd : w.Nodup) (kids : List (List (Wd (p+p))))
    (ok : oneW t k w (fun v => coverW v == ~~~0 && !(kids.any (sameBank v))) = false)
    (prev : ∀ b ∈ kids, Deny t k b) : Deny t (k+1) w := by
  intro d hd live
  have hit {q S} (l : LiveW t q S) (eq : w.toFinset = S) (lim : q ≤ k+1) :
      oneW t k w (fun v => coverW v == ~~~0 && !(kids.any (sameBank v))) = true := by
    rw [oneW, Bool.or_eq_true]
    cases l with
    | stop => exact .inl (List.contains_iff_mem.mpr (List.mem_toFinset.mp (eq ▸ (by simp))))
    | @step d a b z R ne fresh nz op tail =>
      right
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      have step (a b : Wd (p+p)) (ord : a.toNat < b.toNat) (he : w.toFinset = insert a (insert b R))
          (hop : z ∈ mixes a b) : ∃ a ∈ w, ∃ b ∈ w, a.toNat < b.toNat ∧
          ∃ v ∈ mixes a b, (v ≠ 0 ∧ v ∉ w) ∧ ∃ c ∈ choicesW a b v (dropPair w a b),
          c.length ≤ k+1 ∧ coverW c = ~~~0 ∧ kids.any (sameBank c) = false := by
        have df : a ≠ b := by intro e; subst b; omega
        obtain ⟨c, hc, nn, en⟩ := pickChild w nd he df (eq ▸ fresh)
        have ch := liveSize tail
        rw [← en, List.toFinset_card_of_nodup nn] at ch
        refine ⟨a, List.mem_toFinset.mp (he ▸ (by simp)), b, List.mem_toFinset.mp (he ▸ (by simp)),
          ord, z, hop, ⟨nz, fun h => fresh (eq ▸ List.mem_toFinset.mpr h)⟩,
          c, hc, by omega, covered hp (en ▸ tail), ?_⟩
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨b, hb, same⟩ := List.any_eq_true.mp yes
        exact prev b hb d (by omega) ((bankEq same) ▸ (en ▸ tail))
      by_cases order : a.toNat < b.toNat
      · exact step a b order eq op
      · have rev : b.toNat < a.toNat := by
          have h : a.toNat ≠ b.toNat := fun e => ne (BitVec.eq_of_toNat_eq e)
          omega
        exact step b a rev (eq.trans (Finset.insert_comm ..)) (swapMix a b z op)
  have yes := hit live rfl hd
  rw [ok] at yes
  contradiction



private def Forced {m} (t : Wd m) (S : Finset (Wd m)) (p : Fin m) (a : Wd m) :=
  ∃ j : Fin m, ¬SameW p j t ∧ ∀ v ∈ S, v ≠ a → SameW p j v

private theorem sameIffNot {p j : Fin m} {a : Wd m} : SameW p j (~~~a) ↔ SameW p j a := by
  constructor
  · intro h; simpa only [BitVec.not_not] using sameNeg h
  · exact sameNeg

private def flipLit (s : Bool) (x : Wd m) := if s then ~~~x else x

private theorem flipSame {p j : Fin m} (s : Bool) (a : Wd m) :
    SameW p j (flipLit s a) ↔ SameW p j a := by
  cases s <;> simp [flipLit, sameIffNot]

private theorem gateRoute (a b z : Wd m) (op : z ∈ mixes a b) (p n : Fin m) (diff : ¬SameW p n z) :
    (¬SameW p n a ∧ ∃ q ∈ [p,n], ∀ j, SameW q j a → SameW q j z) ∨
    (¬SameW p n b ∧ ∃ q ∈ [p,n], ∀ j, SameW q j b → SameW q j z) := by
  obtain ⟨i,j,eq⟩ : ∃ i j : Bool, z = normW (flipLit i a &&& flipLit j b) := by
    simp only [mixes, List.mem_cons, List.not_mem_nil, or_false] at op
    rcases op with h | h | h | h
    · exact ⟨false,false,h⟩
    · exact ⟨true,false,h⟩
    · exact ⟨false,true,h⟩
    · exact ⟨true,true,h⟩
  let u := flipLit i a
  let v := flipLit j b
  have ds : ¬SameW p n (u &&& v) := fun h => diff (eq ▸ sameNorm h)
  have left (q : Fin m) (h : u.getLsbD q = false) :
      ∀ r, SameW q r a → SameW q r z := by
    intro r hr
    have hv : u.getLsbD q = u.getLsbD r := (flipSame i a).mpr hr
    rw [eq]; apply sameNorm
    change SameW q r (u &&& v)
    simp only [SameW, BitVec.getLsbD_and, ← hv, h, Bool.false_and]
  have right (q : Fin m) (h : v.getLsbD q = false) :
      ∀ r, SameW q r b → SameW q r z := by
    intro r hr
    have hv : v.getLsbD q = v.getLsbD r := (flipSame j b).mpr hr
    rw [eq]; apply sameNorm
    change SameW q r (u &&& v)
    simp only [SameW, BitVec.getLsbD_and, ← hv, h, Bool.and_false]
  have zeroSide (x : Wd m) (e : ¬SameW p n x) : ∃ q ∈ [p,n], x.getLsbD q = false := by
    cases hp : x.getLsbD p with
    | false => exact ⟨p, by simp, hp⟩
    | true =>
      refine ⟨n, by simp, ?_⟩
      cases hn : x.getLsbD n with
      | false => rfl
      | true => exact False.elim (e (hp.trans hn.symm))
  by_cases ea : SameW p n u
  · have eb : ¬SameW p n v := fun h => ds (by
      unfold SameW at *; simp only [BitVec.getLsbD_and, ea,h])
    obtain ⟨q,hq,bq⟩ := zeroSide v eb
    exact .inr ⟨fun h => eb ((flipSame j b).mpr h), q, hq, right q bq⟩
  · obtain ⟨q,hq,aq⟩ := zeroSide u ea
    exact .inl ⟨fun h => ea ((flipSame i a).mpr h), q, hq, left q aq⟩

private theorem treeRoute {t : Wd m} {d S} (l : LiveW t d S) (tight : S.card = d+1)
    (p n : Fin m) (diff : ¬SameW p n t) :
    ∃ x ∈ S, ¬SameW p n x ∧
      ∀ y ∈ S, Forced t S p y → Forced t S n y → y = x := by
  induction l with
  | stop => exact ⟨_, by simp, diff, fun y hy _ _ => by simpa using hy⟩
  | @step d a b z R ne fresh nz op tail ih =>
    let S := insert a (insert b R)
    let T := insert z R
    have zr : z ∉ R := fun h => fresh (by simp [h])
    have ct := liveSize tail
    rw [Finset.card_insert_of_notMem zr] at ct
    have ac := Finset.card_insert_le a (insert b R)
    have bc := Finset.card_insert_le b R
    have ar : a ∉ insert b R := by
      intro ha
      rw [Finset.insert_eq_of_mem ha] at tight
      omega
    have br : b ∉ R := by
      intro hb
      rw [Finset.insert_eq_of_mem hb] at tight
      rw [Finset.insert_eq_of_mem hb] at ac
      omega
    have tt : T.card = d+1 := by
      rw [Finset.card_insert_of_notMem ar, Finset.card_insert_of_notMem br] at tight
      dsimp [T]; rw [Finset.card_insert_of_notMem zr]; omega
    obtain ⟨v,hv,vd,key⟩ := ih tt
    have rem (x : Wd m) (hx : x ∈ R) (q : Fin m) (h : Forced t S q x) : Forced t T q x := by
      obtain ⟨j,hj,f⟩ := h
      refine ⟨j,hj,fun y hy yn => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · apply sameMix op
        · exact f a (by simp [S]) (fun e => ar (by simp [e,hx]))
        · exact f b (by simp [S]) (fun e => br (e ▸ hx))
      · exact f y (by simp [S,hy]) yn
    have arg (x : Wd m) (hx : x = a ∨ x = b) (q : Fin m) (h : Forced t S q x) : Forced t T q z := by
      obtain ⟨j,hj,f⟩ := h
      refine ⟨j,hj,fun y hy yn => ?_⟩
      have yr := (Finset.mem_insert.mp hy).resolve_left yn
      apply f y (by simp [S,yr])
      rcases hx with rfl | rfl
      · exact fun eq => ar (by simp [← eq,yr])
      · exact fun eq => br (eq ▸ yr)
    have lone (x y : Wd m) (e : x ≠ y) (hx : x ∈ S) (hy : y ∉ R)
        (f : ∃ q ∈ [p,n], ∀ j, SameW q j x → SameW q j z)
        (yp : Forced t S p y) (yn : Forced t S n y) : False := by
      obtain ⟨q,hq,ch⟩ := f
      have yy : Forced t S q y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact yp
        · exact yn
      obtain ⟨j,hj,fs⟩ := yy
      apply hj (distinguishes tail q j ?_)
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ch j (fs x hx e)
      · exact fs u (by simp [S,hu]) (fun h => hy (h ▸ hu))
    rcases Finset.mem_insert.mp hv with ve | vr
    · subst v
      rcases gateRoute a b z op p n vd with ⟨ad,f⟩ | ⟨bd,f⟩
      · refine ⟨a, by simp [S], ad, fun y hy hp hn => ?_⟩
        rcases Finset.mem_insert.mp hy with e | hy
        · exact e
        rcases Finset.mem_insert.mp hy with e | yr
        · subst y; exact False.elim (lone a b ne (by simp [S]) br f hp hn)
        · exact False.elim (zr ((key y (by simp [yr]) (rem y yr p hp) (rem y yr n hn)) ▸ yr))
      · refine ⟨b, by simp [S], bd, fun y hy hp hn => ?_⟩
        rcases Finset.mem_insert.mp hy with e | hy
        · subst y
          have an : a ∉ R := fun h => ar (by simp [h])
          exact False.elim (lone b a ne.symm (by simp [S]) an f hp hn)
        rcases Finset.mem_insert.mp hy with e | yr
        · exact e
        · exact False.elim (zr ((key y (by simp [yr]) (rem y yr p hp) (rem y yr n hn)) ▸ yr))
    · refine ⟨v, by simp [S,vr], vd, fun y hy hp hn => ?_⟩
      by_cases yr : y ∈ R
      · exact key y (by simp [yr]) (rem y yr p hp) (rem y yr n hn)
      · have casesY : y = a ∨ y = b :=
          (Finset.mem_insert.mp hy).imp_right fun h => (Finset.mem_insert.mp h).resolve_right yr
        have eq := key z (by simp) (arg y casesY p hp) (arg y casesY n hn)
        exact False.elim (zr (eq ▸ vr))


private def forceB {m} (t : Wd m) (w : List (Wd m)) (p j : Fin m) (v : Wd m) :=
  t.getLsbD p != t.getLsbD j && w.all (fun a =>
    a == v || a.getLsbD p == a.getLsbD j)

private theorem forceB_ok {t : Wd m} {w : List (Wd m)} {p j : Fin m} {v}
    (h : forceB t w p j v = true) : Forced t w.toFinset p v := by
  simp only [forceB, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨j,h.1,fun v hv vn => (h.2 v (List.mem_toFinset.mp hv)).resolve_left vn⟩

private def treeTest {m} (hm : 0 < m) (t : Wd m) (w : List (Wd m)) (d c : Nat) :=
  let a := w.getD (c % 8) 0
  let b := w.getD (c / 8 % 8) 0
  let r (i : Nat) : Fin m := ⟨(c / 64 / m^i) % m, Nat.mod_lt _ hm⟩
  let p := r 0
  let n := r 1
  decide w.Nodup && (w.length == d+1) && (t.getLsbD p != t.getLsbD n) &&
    w.contains a && w.contains b && forceB t w p (r 2) a && forceB t w n (r 3) a &&
    ((a == b && a.getLsbD p == a.getLsbD n) ||
      (a != b && forceB t w p (r 4) b && forceB t w n (r 5) b))

private theorem treeTest_ok {p} (hm : 0 < p+p) {t : Wd (p+p)} {w : List (Wd (p+p))} {d c}
    (h : treeTest hm t w d c = true) : Deny t d w := by
  simp only [treeTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nd,len⟩,sep⟩,ha⟩,hb⟩,ap⟩,an⟩,h⟩ := h
  intro j hj l
  have size := liveSize l
  rw [List.toFinset_card_of_nodup nd, len] at size
  let r (i : Nat) : Fin (p+p) := ⟨(c / 64 / (p+p)^i) % (p+p), Nat.mod_lt _ hm⟩
  obtain ⟨x, _, diff, key⟩ := treeRoute l (by rw [List.toFinset_card_of_nodup nd,len]; omega) (r 0) (r 1) sep
  have ax := key _ (List.mem_toFinset.mpr ha) (forceB_ok ap) (forceB_ok an)
  rcases h with ⟨_, same⟩ | ⟨⟨ne,bp⟩,bn⟩
  · exact diff (ax ▸ same)
  · exact ne (ax.trans (key _ (List.mem_toFinset.mpr hb) (forceB_ok bp) (forceB_ok bn)).symm)



private def takeNext {p} (k : Nat) (z : Wd (p+p)) (r : List (Wd (p+p))) (cov : Wd p) :=
  if r.length ≤ k && (partW z ||| cov) == ~~~0 then [z :: r] else []

private def fastChoices {p} (k : Nat) (z a b : Wd (p+p)) (r : List (Wd (p+p))) (cov : Wd p) :=
  takeNext k z r cov ++ takeNext k z (a::r) (partW a ||| cov) ++
  takeNext k z (b::r) (partW b ||| cov) ++ takeNext k z (a::b::r) (partW a ||| (partW b ||| cov))

private def fastAvail {p} (k : Nat) (w : List (Wd (p+p))) :=
  w.flatMap fun a => w.flatMap fun b =>
    if a.toNat < b.toNat then
      let r := dropPair w a b
      let cov := coverW r
      (mixes a b).flatMap fun z =>
        if z != 0 && !w.contains z then fastChoices k z a b r cov else []
    else []

private theorem take_mem {p} {k} (z : Wd (p+p)) (r : List (Wd (p+p)))
    (len : (z::r).length ≤ k+1) (cov : coverW (z::r) = ~~~0) :
    z::r ∈ takeNext k z r (coverW r) := by
  have hr : r.length ≤ k := by simpa using len
  change partW z ||| coverW r = ~~~0 at cov
  simp [takeNext,hr,cov]

private theorem fastAvail_mem {p} {k} {w : List (Wd (p+p))} {a b z v}
    (ha : a ∈ w) (hb : b ∈ w) (ord : a.toNat < b.toNat) (hz : z ∈ mixes a b)
    (fresh : (z != 0 && !w.contains z) = true) (next : v ∈ choicesW a b z (dropPair w a b))
    (len : v.length ≤ k+1) (cov : coverW v = ~~~0) : v ∈ fastAvail k w := by
  unfold fastAvail
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [ord,↓reduceIte]
  refine List.mem_flatMap.mpr ⟨z,hz,?_⟩
  simp only [fresh,↓reduceIte,fastChoices,List.mem_append]
  simp only [choicesW,List.mem_cons,List.not_mem_nil,or_false] at next
  rcases next with rfl | rfl | rfl | rfl
  · exact .inl (.inl (.inl (take_mem _ _ len cov)))
  · exact .inl (.inl (.inr (take_mem _ _ len cov)))
  · exact .inl (.inr (take_mem _ _ len cov))
  · exact .inr (take_mem _ _ len cov)

private def immedEdges {p} (hm : 0 < p+p) (t : Wd (p+p)) (d : Nat)
    (old : Nat → List (Wd (p+p))) (n : Nat) : List Nat → List (List (Wd (p+p))) → Bool
  | [], [] => true
  | tag::ts, w::ws =>
    (if Nat.mod tag 2 = 1 then treeTest hm t w d (tag/2)
     else tag/2 < n && sameBank w (old (tag/2))) && immedEdges hm t d old n ts ws
  | _,_ => false

private theorem immedEdges_ok {p} {hm : 0 < p+p} {t : Wd (p+p)} {k old n}
    (prev : ∀ i < n, Deny t k (old i)) (es : List Nat) (cs : List (List (Wd (p+p))))
    (ok : immedEdges hm t k old n es cs = true) : ∀ c ∈ cs, Deny t k c := by
  induction es generalizing cs with
  | nil => cases cs <;> simp [immedEdges] at ok ⊢
  | cons i is ih =>
    cases cs with
    | nil => simp
    | cons w ws =>
      simp only [immedEdges,Bool.and_eq_true] at ok
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rcases ok with ⟨h,_⟩
        split at h
        · exact treeTest_ok hm h
        · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
          intro d hd l; exact prev (i/2) h.1 d hd ((bankEq h.2) ▸ l)
      · exact ih ws ok.2 c hc

private def fastOkay {p} (hm : 0 < p+p) (t : Wd (p+p)) (d : Nat)
    (old : Nat → List (Wd (p+p))) (n : Nat) (w : List (Wd (p+p))) (ts : List Nat) :=
  decide w.Nodup && !w.contains t && immedEdges hm t d old n ts (fastAvail d w)

private theorem fastOkay_ok {p} (hm : 0 < p+p) (t : Wd (p+p)) (cut : partW t = ~~~0) (d)
    (old : Nat → List (Wd (p+p))) (size : Nat) (prev : ∀ i < size, Deny t d (old i))
    (w : List (Wd (p+p))) (links : List Nat) (ok : fastOkay hm t d old size w links = true) :
    Deny t (d+1) w := by
  simp only [fastOkay,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  apply barrierW t cut d w ok.1.1 (fastAvail d w) _ (immedEdges_ok prev links _ ok.2)
  apply Bool.eq_false_iff.mpr; intro hit
  simp only [oneW,ok.1.2,Bool.false_or,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Bool.not_eq_true'] at hit
  obtain ⟨a,ha,b,hb,ab,g,hg,⟨nz,fresh⟩,v,hv,len,cov,missing⟩ := hit
  have cond : (g != 0 && !w.contains g) = true := by simpa only [Bool.and_eq_true,Bool.not_eq_true'] using And.intro nz fresh
  have mem := fastAvail_mem ha hb ab hg cond hv len cov
  have yes := List.any_eq_true.mpr ⟨v,mem,show sameBank v v = true by simp [sameBank,List.all_eq_true]⟩
  simp_all


private theorem packedRoot {p} (t : Wd (p+p)) (hp : partW (normW t) = ~~~0) (k)
    (stock base : List (Wd (p+p))) (inc : pool stock ⊆ base.toFinset)
    (nz : normW t ≠ 0) (no : Deny (normW t) k base)
    (check : base.sublists.all (fun w => coverW w != ~~~0 || sameBank w base) = true) :
    ∀ d, Walk t d stock → k < d := by
  intro d walk
  by_contra! h
  obtain ⟨j,hj,S,hs,path⟩ := liveW nz walk
  let w := base.filter (fun x => x ∈ S)
  have eq : w.toFinset = S := by
    ext x; simp only [w,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (inc (hs hx)),hx⟩⟩
  have ck := List.all_eq_true.mp check w (List.mem_sublists.mpr (List.filter_sublist ..))
  rw [Bool.or_eq_true,bne_iff_ne] at ck
  have se := bankEq (ck.resolve_left (not_not_intro (covered hp (eq ▸ path))))
  exact no j (by omega) (se ▸ (eq ▸ path))


private def goodBanks {m} (t : Wd m) (d : Nat) (ws : List (List (Wd m))) :=
  ∀ w ∈ ws, ∀ j ≤ d, ¬ LiveW t j w.toFinset

private theorem goodNil {p} {t : Wd (p+p)} {d} : goodBanks t d [] := by
  intro w h
  simp at h

private theorem goodCons {p} {t : Wd (p+p)} {d w ws}
    (h : Deny t d w) (hs : goodBanks t d ws) : goodBanks t d (w::ws) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h
  · exact hs _ hu

private theorem compactStep {p} (hm : 0 < p+p) (t : Wd (p+p)) (cut : partW t = ~~~0)
    (d : Nat) (w : List (Wd (p+p))) (ws : List (List (Wd (p+p)))) (es : List Nat)
    (prev : goodBanks t d ws)
    (ok : fastOkay hm t d (fun i => ws.getD i []) ws.length w es = true) : Deny t (d+1) w := by
  apply fastOkay_ok hm t cut d _ ws.length _ w es ok
  intro i hi
  simpa only [Deny, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using
    prev _ (List.getElem_mem hi)

private theorem clashDeny {p} (t : Wd (p+p)) (d : Nat) (w : List (Wd (p+p)))
    (a b : Fin (p+p)) (op : t.getLsbD a ≠ t.getLsbD b)
    (agree : w.all (fun v => v.getLsbD a == v.getLsbD b) = true) : Deny t d w := by
  intro j _ walk
  apply op
  exact distinguishes walk a b (fun v hv => beq_iff_eq.mp (List.all_eq_true.mp agree v (List.mem_toFinset.mp hv)))

private theorem emptyDepth {p} (t : Wd (p+p)) (w : List (Wd (p+p))) (h : t ∉ w) : Deny t 0 w := by
  intro j lim l
  obtain rfl : j = 0 := by omega
  have hit {S : Finset (Wd (p+p))} (walk : LiveW t 0 S) : t ∈ S := by
    cases walk
    simp
  exact h (List.mem_toFinset.mp (hit l))


private abbrev CoreWord := Wd (32+32)

private def tCore : CoreWord := BitVec.ofNat 64 4294967295

private def rawCore : List CoreWord := [BitVec.ofNat 64 2571400091612156,BitVec.ofNat 64 18446278262377679,BitVec.ofNat 64 39414218680569615,BitVec.ofNat 64 63065036224991216,BitVec.ofNat 64 5154514789199872]

private def cGoal := normW tCore

private theorem cutRows : partW cGoal = ~~~0 := by decide +kernel

private theorem widthPos : 0 < 32+32 := by decide

private def bank0 : List CoreWord := [BitVec.ofNat 64 2571400091612156,BitVec.ofNat 64 5154514789199872,BitVec.ofNat 64 18446278262377679,BitVec.ofNat 64 39414218680569615,BitVec.ofNat 64 63065036224991216]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem deny0 : Deny cGoal 6 bank0 := compactStep widthPos cGoal cutRows 5 bank0 [] [2407816069191,2407816069191,2407816069191,2407816069191,2407816069189,2828657853011,2407816069189,94976092359,1993452912709,2828657853011,1993452912709,95077271367,2407816069209,2407816069209,2407816069209,2407816069209,2828657853015,2828657853015,2828657853015,2828657853015,2828657853015,2828657853015,2828657853015,2828657853015,2407816069209,2407816069209,2407816069209,2407816069209,2828657853015,2828657853015,2828657853015,2828657853015,2407816069203,2407816069203,1727267701301,2828393547335,1993452912723,1993452912723,1727267701301,2828393547335] goodNil (by decide +kernel)

private theorem coreBound : ∀ d, Walk tCore d rawCore → 6 < d :=
  packedRoot _ cutRows 6 _ bank0 (by decide +kernel) (by decide +kernel) deny0 (by decide +kernel)



private def stock2 : List (Wd 66) := [BitVec.ofNat 66 (((2 : Nat) <<< 64) + 0), BitVec.ofNat 66 2571400091612156, BitVec.ofNat 66 18446278262377679, BitVec.ofNat 66 39414218680569615, BitVec.ofNat 66 (((3 : Nat) <<< 64) + 63065036224991216), BitVec.ofNat 66 5154514789199872]
private def goal2 : Wd 66 := BitVec.ofNat 66 (((2 : Nat) <<< 64) + 4294967295)

set_option maxRecDepth 8192 in
private theorem lift2 : ∀ d, Walk goal2 d stock2 → 7 < d := by
  intro d h
  have tc : truncW 64 goal2 = tCore := by decide +kernel
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 64) (by decide : 64 ≤ 66)
    (⟨64, by decide⟩ : Fin 66) ⟨65, by decide⟩
    (t := goal2) (by decide +kernel) (by unfold FlatW; decide +kernel)
    h rawCore (by decide +kernel)
  rw [tc] at hjw
  have := coreBound j hjw
  omega



private def stock1 : List (Wd 68) := [BitVec.ofNat 68 (((8 : Nat) <<< 64) + 0), BitVec.ofNat 68 (((2 : Nat) <<< 64) + 0), BitVec.ofNat 68 2571400091612156, BitVec.ofNat 68 18446278262377679, BitVec.ofNat 68 39414218680569615, BitVec.ofNat 68 (((15 : Nat) <<< 64) + 63065036224991216), BitVec.ofNat 68 5154514789199872]
private def goal1 : Wd 68 := BitVec.ofNat 68 (((10 : Nat) <<< 64) + 4294967295)

set_option maxRecDepth 8192 in
private theorem lift1 : ∀ d, Walk goal1 d stock1 → 8 < d := by
  intro d h
  have tc : truncW 66 goal1 = goal2 := by decide +kernel
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 66) (by decide : 66 ≤ 68)
    (⟨66, by decide⟩ : Fin 68) ⟨67, by decide⟩
    (t := goal1) (by decide +kernel) (by unfold FlatW; decide +kernel)
    h stock2 (by decide +kernel)
  rw [tc] at hjw
  have := lift2 j hjw
  omega



private def stock0 : List (Wd 70) := [BitVec.ofNat 70 (((32 : Nat) <<< 64) + 0), BitVec.ofNat 70 (((8 : Nat) <<< 64) + 0), BitVec.ofNat 70 (((2 : Nat) <<< 64) + 0), BitVec.ofNat 70 2571400091612156, BitVec.ofNat 70 (((48 : Nat) <<< 64) + 18446278262377679), BitVec.ofNat 70 39414218680569615, BitVec.ofNat 70 (((15 : Nat) <<< 64) + 63065036224991216), BitVec.ofNat 70 5154514789199872]
private def goal0 : Wd 70 := BitVec.ofNat 70 (((42 : Nat) <<< 64) + 4294967295)

set_option maxRecDepth 8192 in
private theorem lift0 : ∀ d, Walk goal0 d stock0 → 9 < d := by
  intro d h
  have tc : truncW 68 goal0 = goal1 := by decide +kernel
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 68) (by decide : 68 ≤ 70)
    (⟨68, by decide⟩ : Fin 70) ⟨69, by decide⟩
    (t := goal0) (by decide +kernel) (by unfold FlatW; decide +kernel)
    h stock1 (by decide +kernel)
  rw [tc] at hjw
  have := lift1 j hjw
  omega



private def selected (r : Fin 70) (i : Fin 8) : Bool := (stock0.getD i.val 0).getLsbD r

private theorem selectStart (r : Fin 70) : stock0.map (laneW r) = List.ofFn (selected r) := by
  apply List.ext_getElem
  · simp [List.length_map]; rfl
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, selected, laneW, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h1)]
    rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem chosenTruth : ∀ r, laneW r goal0 = target (selected r) := by decide +kernel



end PEqualNP.Outside.L_meta_118151

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_118151

theorem PEqualNP.Outside.L_meta_118151 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 4, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o fan _ ev
  by_cases hn : ∃ g ∈ gs, g.op = GateOp.not
  · let C : Circuit := ⟨gs,o⟩
    have hc : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x :=
      fun x => (ev x).trans (truth x)
    have bound := lift0 _ (modelW _ _ selected target selectStart chosenTruth C fan hc)
    have sz := countNot C hn
    change costW gs < gs.length at sz
    change 9 < costW gs at bound
    refine ⟨witness, 18, ?_, ?_, fun x => (upper x).trans (truth x).symm⟩
    · simp [witness]
    · change 11 ≤ gs.length
      omega
  · refine ⟨gs, o, ?_, le_rfl, ev⟩
    intro g hg
    obtain ⟨hop, len⟩ := fan g hg
    refine ⟨?_, len⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hn ⟨g, hg, h⟩).elim
