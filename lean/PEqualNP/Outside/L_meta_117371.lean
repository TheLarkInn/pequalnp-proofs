import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117371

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





private def excluded {p} (t : Wd (p+p)) : Nat → List (Wd (p+p)) → Bool
  | 0, w => !w.contains t
  | k+1, w => !w.contains t && (fastAvail k w).all (excluded t k)

private theorem excludedSound {p} (t : Wd (p+p)) (cut : partW t = ~~~0) (k)
    (w : List (Wd (p+p))) (nd : w.Nodup) (ok : excluded t k w = true) : Deny t k w := by
  induction k generalizing w with
  | zero =>
    intro d hd live
    obtain rfl : d = 0 := by omega
    have mem {S : Finset (Wd (p+p))} (h : LiveW t 0 S) : t ∈ S := by
      cases h with | stop => simp
    exact (by simpa [excluded] using ok : t ∉ w) (List.mem_toFinset.mp (mem live))
  | succ k ih =>
    obtain ⟨miss, all⟩ := Bool.and_eq_true_iff.mp ok
    let kids := (fastAvail k w).filter fun c => decide c.Nodup
    apply barrierW t cut k w nd kids
    · apply Bool.eq_false_iff.mpr
      intro yes
      simp only [oneW, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at yes
      rcases yes with h | ⟨a, ha, b, hb, ord, z, hz, fresh, v, hv, len, cov, nop⟩
      · exact (by simpa using miss : t ∉ w) (List.contains_iff_mem.mp h)
      · have mem := fastAvail_mem ha hb ord hz (Bool.and_eq_true_iff.mpr ⟨fresh.1, by rw [fresh.2]; rfl⟩) hv len cov
        have zab : z ∉ w := by simpa using fresh.2
        have ab : a ≠ b := fun e => by simp [e] at ord
        have base : (dropPair w a b).Nodup := nd.filter _
        have za : z ≠ a := fun e => zab (e ▸ ha)
        have zb : z ≠ b := fun e => zab (e ▸ hb)
        have zr : z ∉ dropPair w a b := fun h => zab (List.mem_filter.mp h).1
        have ar : a ∉ dropPair w a b := by simp [dropPair]
        have br : b ∉ dropPair w a b := by simp [dropPair]
        have n : v.Nodup := by
          simp only [choicesW, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> simp [base, za, zb, zr, ar, br, ab]
        have vk : v ∈ kids := List.mem_filter.mpr ⟨mem, decide_eq_true n⟩
        have hit : kids.any (sameBank v) = true := List.any_eq_true.mpr ⟨v,vk,by simp [sameBank]⟩
        simp_all
    · intro b hb
      obtain ⟨mem,n⟩ := List.mem_filter.mp hb
      exact ih b (of_decide_eq_true n) (List.all_eq_true.mp all _ mem)


private def rawCore : List (Wd 414) := [BitVec.ofNat 414 0x140a05028140a05028140a05028140a05028140a05028140a057fc01ff007fc01ff007fc01ff007fc01ffff803ffff007ffffff, BitVec.ofNat 414 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c167fffe00007fffe00007fffe00007fffe00ffffc01ffff803fe00, BitVec.ofNat 414 0x160b0582c160b0582c160b0582c160b0582c160b0582c160b0587ffffffff8000000007ffffffff8000000ffffffe0000003ffff, BitVec.ofNat 414 0x180c06030180c06030180c06030180c06030180c06030180c0607fffffffffffffffff8000000000000000fffffffffffffc0000, BitVec.ofNat 414 0x20100804020100804020100804020100804020100804020100807fffffffffffffffffffffffffffffffff000000000000000000]
private def tCore : Wd 414 := BitVec.ofNat 414 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff

private abbrev normalized : List (Wd (207+207)) := rawCore.map normW
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem coreBound : ∀ d, Walk tCore d rawCore → 6 < d := by
  apply packedRoot (p := 207) tCore (by decide +kernel) 6 rawCore normalized (by decide +kernel) (by decide +kernel) _ (by decide +kernel)
  exact excludedSound _ (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)


private def stock2 : List (Wd 416) := [BitVec.ofNat 416 0x140a05028140a05028140a05028140a05028140a05028140a057fc01ff007fc01ff007fc01ff007fc01ffff803ffff007ffffff, BitVec.ofNat 416 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c167fffe00007fffe00007fffe00007fffe00ffffc01ffff803fe00, BitVec.ofNat 416 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, BitVec.ofNat 416 0x160b0582c160b0582c160b0582c160b0582c160b0582c160b0587ffffffff8000000007ffffffff8000000ffffffe0000003ffff, BitVec.ofNat 416 0x180c06030180c06030180c06030180c06030180c06030180c0607fffffffffffffffff8000000000000000fffffffffffffc0000, BitVec.ofNat 416 0xe0100804020100804020100804020100804020100804020100807fffffffffffffffffffffffffffffffff000000000000000000]
private def goal2 : Wd 416 := BitVec.ofNat 416 0x80000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem lift2 : ∀ d, Walk goal2 d stock2 → 7 < d := by
  intro d h
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 414) (by decide : 414 ≤ 416)
    (⟨414, by decide⟩ : Fin 416) ⟨415, by decide⟩ (t := goal2)
    (by decide +kernel) (by unfold FlatW; decide +kernel) h rawCore (by decide +kernel)
  have align : truncW 414 goal2 = tCore := by decide +kernel
  rw [align] at hjw
  have := coreBound j hjw
  omega

private def stock1 : List (Wd 418) := [BitVec.ofNat 418 0x140a05028140a05028140a05028140a05028140a05028140a057fc01ff007fc01ff007fc01ff007fc01ffff803ffff007ffffff, BitVec.ofNat 418 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c167fffe00007fffe00007fffe00007fffe00ffffc01ffff803fe00, BitVec.ofNat 418 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, BitVec.ofNat 418 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, BitVec.ofNat 418 0x160b0582c160b0582c160b0582c160b0582c160b0582c160b0587ffffffff8000000007ffffffff8000000ffffffe0000003ffff, BitVec.ofNat 418 0x180c06030180c06030180c06030180c06030180c06030180c0607fffffffffffffffff8000000000000000fffffffffffffc0000, BitVec.ofNat 418 0x3e0100804020100804020100804020100804020100804020100807fffffffffffffffffffffffffffffffff000000000000000000]
private def goal1 : Wd 418 := BitVec.ofNat 418 0x280000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem lift1 : ∀ d, Walk goal1 d stock1 → 8 < d := by
  intro d h
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 416) (by decide : 416 ≤ 418)
    (⟨416, by decide⟩ : Fin 418) ⟨417, by decide⟩ (t := goal1)
    (by decide +kernel) (by unfold FlatW; decide +kernel) h stock2 (by decide +kernel)
  have align : truncW 416 goal1 = goal2 := by decide +kernel
  rw [align] at hjw
  have := lift2 j hjw
  omega

private def stock0 : List (Wd 420) := [BitVec.ofNat 420 0x140a05028140a05028140a05028140a05028140a05028140a057fc01ff007fc01ff007fc01ff007fc01ffff803ffff007ffffff, BitVec.ofNat 420 0x582c160b0582c160b0582c160b0582c160b0582c160b0582c167fffe00007fffe00007fffe00007fffe00ffffc01ffff803fe00, BitVec.ofNat 420 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, BitVec.ofNat 420 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, BitVec.ofNat 420 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, BitVec.ofNat 420 0x160b0582c160b0582c160b0582c160b0582c160b0582c160b0587ffffffff8000000007ffffffff8000000ffffffe0000003ffff, BitVec.ofNat 420 0x180c06030180c06030180c06030180c06030180c06030180c0607fffffffffffffffff8000000000000000fffffffffffffc0000, BitVec.ofNat 420 0xfe0100804020100804020100804020100804020100804020100807fffffffffffffffffffffffffffffffff000000000000000000]
private def goal0 : Wd 420 := BitVec.ofNat 420 0xa80000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem lift0 : ∀ d, Walk goal0 d stock0 → 9 < d := by
  intro d h
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 418) (by decide : 418 ≤ 420)
    (⟨418, by decide⟩ : Fin 420) ⟨419, by decide⟩ (t := goal0)
    (by decide +kernel) (by unfold FlatW; decide +kernel) h stock1 (by decide +kernel)
  have align : truncW 418 goal0 = goal1 := by decide +kernel
  rw [align] at hjw
  have := lift1 j hjw
  omega

private def hcsTarget (x : Fin 8 → Bool) := decide (∃ i < ([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)


private def selected (r : Fin 420) (i : Fin 8) : Bool := (stock0.getD i.val 0).getLsbD r

private theorem selectStart (r : Fin 420) : stock0.map (laneW r) = List.ofFn (selected r) := by
  apply List.ext_getElem
  · simp [List.length_map]; rfl
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, selected, laneW, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h1)]
    rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem chosenTruth : ∀ r, laneW r goal0 = hcsTarget (selected r) := by decide +kernel



private def witness : Circuit := ⟨[⟨.or,[0,1]⟩, ⟨.or,[6,7]⟩, ⟨.and,[8,9]⟩,
  ⟨.or,[0,7]⟩, ⟨.or,[5,6]⟩, ⟨.and,[11,12]⟩, ⟨.or,[10,13]⟩, ⟨.or,[2,3]⟩,
  ⟨.or,[15,4]⟩, ⟨.and,[16,7]⟩, ⟨.or,[14,17]⟩],18⟩

private theorem witnessBasis : ∀ g ∈ witness.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g h
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem witnessEval : ∀ x, witness.eval (List.ofFn x) = hcsTarget x := by decide +kernel


end PEqualNP.Outside.L_meta_117371

open PEqualNP.Outside.L_meta_117371 in

theorem PEqualNP.Outside.L_meta_117371 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 5, 0, 6, 1, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by

  intro gates o fit _ computes
  by_cases hn : ∃ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨gates,o⟩
    have walk := modelW _ _ selected hcsTarget selectStart chosenTruth C fit computes
    have lo := lift0 _ walk
    have lt := countNot C hn
    change costW gates < gates.length at lt
    change 9 < costW gates at lo
    exact ⟨witness.gates, witness.output, witnessBasis, by change 11 ≤ gates.length; omega, witnessEval⟩
  · refine ⟨gates,o,?_,le_rfl,computes⟩
    intro g hg
    obtain ⟨op,len⟩ := fit g hg
    exact ⟨op.elim Or.inl (fun h => Or.inr (h.resolve_right (fun n => hn ⟨g,hg,n⟩))),len⟩
