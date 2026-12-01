import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123100

private abbrev hcs6Target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => Nat.testBit (3941132928 * 2 ^ 32 + 3936938496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0))

section hcuCert
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def hcuWords : List Nat := [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

private def hcuBit (r w : Nat) : Bool := w.testBit r

private def hcuTarget : (Fin 6 → Bool) → Bool := hcs6Target

private def hcuInputOk (x : Fin 6 → Bool) : Prop :=
  hcuBit (tableIndex x) 18446744073709551615 = true ∧
    hcuWords.map (hcuBit (tableIndex x)) = List.ofFn x ∧
    hcuBit (tableIndex x) 16927037038885661184 = hcuTarget x

private theorem hcuRows : ∀ a b c d e f : Bool, hcuInputOk ![a, b, c, d, e, f] := by
  unfold hcuInputOk
  decide +kernel

private theorem hcuAll (P : (Fin 6 → Bool) → Prop)
    (h : ∀ a b c d e f : Bool, P ![a, b, c, d, e, f]) (x : Fin 6 → Bool) : P x := by
  have he : ![x 0, x 1, x 2, x 3, x 4, x 5] = x := by
    funext i
    fin_cases i <;> rfl
  exact he ▸ h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

private def hcuAllowed : GateOp → Bool
  | .and | .or => true
  | .not => false
  | _ => false

private def hcuLegal (g : Gate) : Bool :=
  hcuAllowed g.op && decide (g.inputs.length ≤ 2)

private theorem hcuBasis (C : Circuit) (ok : C.gates.all hcuLegal = true) : Monotone2 C := by
  intro g hg
  have ha := List.all_eq_true.mp ok g hg
  obtain ⟨op, js⟩ := g
  cases op <;> simp_all [hcuLegal, hcuAllowed]

private def hcuWordOp : GateOp → List Nat → Nat
  | .and, vs => vs.foldr (· &&& ·) 18446744073709551615
  | .or, vs => vs.foldr (· ||| ·) 0
  | .not, vs => vs.headD 0 ^^^ 18446744073709551615
  | _, _ => 0

private theorem hcuWordAt (r : Nat) (hr : hcuBit r 18446744073709551615 = true)
    (op : GateOp) (vs : List Nat) (h : hcuAllowed op = true) :
    hcuBit r (hcuWordOp op vs) = op.eval (vs.map (hcuBit r)) := by
  cases op with
  | and =>
    induction vs with
    | nil => exact hr
    | cons a t ih => exact (Nat.testBit_and _ _ _).trans (congrArg (fun b => hcuBit r a && b) ih)
  | or =>
    induction vs with
    | nil => exact Nat.zero_testBit r
    | cons a t ih => exact (Nat.testBit_or _ _ _).trans (congrArg (fun b => hcuBit r a || b) ih)
  | not =>
    change Nat.testBit 18446744073709551615 r = true at hr
    cases vs <;> simp [hcuWordOp, hcuBit, GateOp.eval, hr]
  | mod _ => cases h
  | maj => cases h

private theorem hcuGet (w : List Nat) (r i : Nat) :
    (w.map (hcuBit r)).getD i false = hcuBit r (w.getD i 0) := by
  simpa only [hcuBit, Nat.zero_testBit] using (List.getD_map w 0 (n := i) (hcuBit r))

private def hcuStep (w : List Nat) (g : Gate) : List Nat :=
  w ++ [hcuWordOp g.op (g.inputs.map fun i => w.getD i 0)]

private def hcuBoolStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem hcuStepAt (r : Nat) (hr : hcuBit r 18446744073709551615 = true) (w : List Nat)
    (g : Gate) (hg : hcuAllowed g.op = true) :
    (hcuStep w g).map (hcuBit r) = hcuBoolStep (w.map (hcuBit r)) g := by
  simp only [hcuStep, hcuBoolStep, List.map_append, List.map_cons, List.map_nil,
    hcuWordAt r hr g.op _ hg, List.map_map, Function.comp_def, hcuGet]

private theorem hcuRun (r : Nat) (hr : hcuBit r 18446744073709551615 = true) (gs : List Gate)
    (w : List Nat) (ok : gs.all hcuLegal = true) :
    (gs.foldl hcuStep w).map (hcuBit r) = gs.foldl hcuBoolStep (w.map (hcuBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have ⟨hg, hs⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.foldl_cons, List.foldl_cons, ih _ hs, hcuStepAt r hr _ _ (Bool.and_eq_true_iff.mp hg).1]

private def hcuCircuit : Circuit := ⟨[⟨.or, [0, 4]⟩,
   ⟨.and, [5, 6]⟩,
   ⟨.or, [3, 7]⟩,
   ⟨.and, [2, 8]⟩,
   ⟨.and, [1, 9]⟩,
   ⟨.or, [1, 2]⟩,
   ⟨.and, [4, 11]⟩,
   ⟨.or, [3, 12]⟩,
   ⟨.and, [0, 13]⟩,
   ⟨.or, [10, 14]⟩], 15⟩

private theorem hcuMask : (hcuCircuit.gates.foldl hcuStep hcuWords).getD hcuCircuit.output 0
    = 16927037038885661184 := by decide +kernel

lemma hcs6Upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 10 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (hcs6Target) x := by
  have ok : hcuCircuit.gates.all hcuLegal = true := by decide +kernel
  refine ⟨hcuCircuit, hcuBasis _ ok, by decide +kernel, ?_⟩
  intro x
  obtain ⟨hr, hin, ht⟩ := hcuAll hcuInputOk hcuRows x
  have h := hcuRun (tableIndex x) hr hcuCircuit.gates hcuWords ok
  change (hcuCircuit.gates.foldl hcuBoolStep (List.ofFn x)).getD hcuCircuit.output false = hcuTarget x
  calc
    _ = hcuBit (tableIndex x) 16927037038885661184 := by rw [← hin, ← h, hcuGet, hcuMask]
    _ = hcuTarget x := ht

end hcuCert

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

private theorem modelW {m} (t : Wd m) (cols : List (Wd m)) (rows : Fin m → Fin 6 → Bool)
    (f : (Fin 6 → Bool) → Bool) (hc : ∀ r, cols.map (laneW r) = List.ofFn (rows r))
    (ht : ∀ r, laneW r t = f (rows r)) (C : Circuit) (fan : FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = f x) : Walk t (costW C.gates) cols := by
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



private def rangeOK (f : Nat → Nat → List Nat → Bool) : Nat → List (Nat × List Nat) → Bool
  | _, [] => true
  | i, (t,edges) :: cs => f i t edges && rangeOK f (i+1) cs

private def certRange (P : Nat → Prop) (s n : Nat) := ∀ j < n, P (s+j)

private theorem rangeSound {P : Nat → Prop} {f : Nat → Nat → List Nat → Bool}
    (sound : ∀ i t es, f i t es = true → P i) (s : Nat) (cs : List (Nat × List Nat))
    (ok : rangeOK f s cs = true) : certRange P s cs.length := by
  induction cs generalizing s with
  | nil => intro j hj; simp at hj
  | cons c cs ih =>
    obtain ⟨t,es⟩ := c
    simp only [rangeOK, Bool.and_eq_true] at ok
    obtain ⟨ht,hs⟩ := ok
    intro j hj
    cases j with
    | zero => simpa using sound s t es ht
    | succ j =>
      have h := ih (s+1) hs j (by simpa using hj)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 j] using h

private theorem combineRange {P : Nat → Prop} {s n k : Nat}
    (a : certRange P s n) (b : certRange P (s+n) k) : certRange P s (n+k) := by
  intro i hi
  by_cases h : i < n
  · exact a i h
  · have u := b (i-n) (by omega)
    rwa [show s+n+(i-n)=s+i by omega] at u



private abbrev SMap (n m : Nat) := Fin n → Fin m
private def traceEq (r : SMap n m) (a : Wd m) (b : Wd n) :=
  ∀ i, a.getLsbD (r i) = b.getLsbD i

private theorem trNeg {r : SMap n m} {a b} (h : traceEq r a b) : traceEq r (~~~a) (~~~b) := by
  intro i
  simp only [BitVec.getLsbD_not,decide_eq_true (r i).isLt,decide_eq_true i.isLt,h i]

private theorem trAnd {r : SMap n m} {a b x y} (h : traceEq r a x) (g : traceEq r b y) :
    traceEq r (a &&& b) (x &&& y) := by
  intro i; simp only [BitVec.getLsbD_and,h i,g i]

private theorem trZero (r : SMap n m) : traceEq r 0 0 := by intro i; simp

private theorem trRead {r : SMap n m} {S : List (Wd m)} {T : List (Wd n)}
    (sub : ∀ a ∈ S, ∃ b, HasW T b ∧ traceEq r a b) {a} (h : HasW S a) :
    ∃ b, HasW T b ∧ traceEq r a b := by
  rcases h with rfl | rfl | ⟨a,ha,rfl | rfl⟩
  · exact ⟨_, .inl rfl, trZero r⟩
  · exact ⟨_, .inr (.inl rfl), trNeg (trZero r)⟩
  · exact sub a ha
  · obtain ⟨b,hb,h⟩ := sub a ha
    exact ⟨_,negW hb,trNeg h⟩

private theorem trWalk {r : SMap n m} {t u d S} (w : Walk t d S) (ht : traceEq r t u)
    (T : List (Wd n)) (sub : ∀ a ∈ S, ∃ b, HasW T b ∧ traceEq r a b) : Walk u d T := by
  induction w generalizing T with
  | stop h =>
    obtain ⟨v,hv,he⟩ := trRead sub h
    have eq : v = u := BitVec.eq_of_getLsbD_eq fun i hi => (he ⟨i,hi⟩).symm.trans (ht ⟨i,hi⟩)
    exact .stop (eq ▸ hv)
  | @step d S a b ha hb rest ih =>
    obtain ⟨x,hx,ax⟩ := trRead sub ha
    obtain ⟨y,hy,by'⟩ := trRead sub hb
    apply Walk.step hx hy
    apply ih
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_,oldW List.mem_cons_self,trAnd ax by'⟩
    · obtain ⟨c,hc,zc⟩ := sub z hz
      exact ⟨c,moveW (fun _ hw => oldW (List.mem_cons_of_mem _ hw)) hc,zc⟩

private abbrev Literal (n : Nat) := Option (Fin n) × Bool
private def readLit {n m} (x : Fin n → Wd m) (l : Literal n) :=
  flipLit l.2 (l.1.elim 0 x)

private theorem litOfRead {x : Fin n → Wd m} {a} (h : HasW (List.ofFn x) a) :
    ∃ l : Literal n, a = readLit x l := by
  rcases h with rfl | rfl | ⟨a,ha,rfl | rfl⟩
  · exact ⟨(none,false),rfl⟩
  · exact ⟨(none,true),rfl⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨(some i,false),rfl⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact ⟨(some i,true),rfl⟩

private theorem litTr {r : SMap n m} {x : Fin k → Wd m} {y : Fin k → Wd n}
    (h : ∀ i, traceEq r (x i) (y i)) (l : Literal k) : traceEq r (readLit x l) (readLit y l) := by
  obtain ⟨i,b⟩ := l
  cases i with
  | none => cases b <;> first | exact trZero r | exact trNeg (trZero r)
  | some i => cases b <;> first | exact h i | exact trNeg (h i)

private theorem stepOrbit {n m q k g h} (x : Fin k → Wd m) (t : Wd m) (v : Wd n)
    (row : Fin g → SMap n m) (y : Fin g → Fin k → Wd n) (stock : Fin h → List (Wd n))
    (plan : Literal k → Literal k → Fin g × Fin h) (absent : ¬ HasW (List.ofFn x) t)
    (truth : ∀ p, traceEq (row p) t v) (coords : ∀ p i, traceEq (row p) (x i) (y p i))
    (init : ∀ p b i, hasB (stock b) (y p i) = true)
    (gate : ∀ l s, let (p,b) := plan l s
      hasB (stock b) (readLit (y p) l &&& readLit (y p) s) = true)
    (bound : ∀ b d, Walk v d (stock b) → q < d) :
    ∀ d, Walk t d (List.ofFn x) → q+1 < d := by
  intro d walk
  cases walk with
  | stop e => exact False.elim (absent e)
  | @step d _ a b ha hb tail =>
    obtain ⟨l,rfl⟩ := litOfRead ha
    obtain ⟨s,rfl⟩ := litOfRead hb
    let p := (plan l s).1
    let j := (plan l s).2
    have w := trWalk tail (truth p) (stock j) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_,hasBok (gate l s),trAnd (litTr (coords p) l) (litTr (coords p) s)⟩
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
        exact ⟨_,hasBok (init p j i),coords p i⟩)
    have := bound j d w
    omega

private theorem rootEither {p} (t : Wd (p+p)) (cut : partW (normW t) = ~~~0) (k)
    (stock alt : List (Wd (p+p))) (inc : pool stock ⊆ stock.toFinset)
    (nz : normW t ≠ 0) (a : Deny (normW t) k stock) (b : Deny (normW t) k alt)
    (ck : stock.sublists.all (fun w => coverW w != ~~~0 || sameBank w stock || sameBank w alt) = true) :
    ∀ d, Walk t d stock → k < d := by
  intro d w
  by_contra! h
  obtain ⟨c,hc,S,hs,path⟩ := liveW nz w
  let l := stock.filter (fun x => x ∈ S)
  have eq : l.toFinset = S := by
    ext x; simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (inc (hs hx)),hx⟩⟩
  have pp := List.all_eq_true.mp ck l (List.mem_sublists.mpr (List.filter_sublist ..))
  simp only [Bool.or_eq_true,bne_iff_ne] at pp
  rcases pp with (un | st) | al
  · exact un (covered cut (eq ▸ path))
  · exact a c (by omega) ((bankEq st) ▸ (eq ▸ path))
  · exact b c (by omega) ((bankEq al) ▸ (eq ▸ path))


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


private abbrev CoreWord := Wd (21+21)

private def tInner : CoreWord := BitVec.ofNat 42 2097151

private def cGoal := normW tInner

private theorem cutRows : partW cGoal = ~~~0 := by decide +kernel

private theorem widthPos : 0 < 21+21 := by decide

private def nullBank (_ : Nat) : List CoreWord := []

private def unpackDirect : Nat → Nat → List CoreWord
  | 0,_ => []
  | s+1,c => BitVec.ofNat 42 c :: unpackDirect s (c >>> 42)

private def cKey3P0 : Nat := 0x1680e1fe0ff24c007ffc000081101fff60000000000366203ffe0024060ff07f80102203ffed680e1fe0ff20800787c00110011ff0000204407ffe366203ffe0020040f007f8100823c1fe0040880fffc

private def cKey3 (i : Nat) : Nat := cKey3P0 >>> ((i % 6) * 171)

private def bank3 (i : Nat) : List CoreWord := let c := cKey3 i; unpackDirect (c % 8) (c / 8)

private def pred3 (i : Nat) := Deny cGoal 3 (bank3 i)

private def cf3 (i t : Nat) (es : List Nat) := fastOkay widthPos cGoal 2 nullBank 0 (bank3 i) es

private theorem s3 (i c : Nat) (es : List Nat) (h : cf3 i c es = true) : pred3 i :=
  fastOkay_ok widthPos cGoal cutRows 2 nullBank 0 (fun i hi => False.elim (Nat.not_lt_zero i hi)) (bank3 i) es h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem ch3_0 : certRange pred3 0 4 := rangeSound s3 0 [(0,[294869422865,228391516433,144748676369]),(0,[297260561169,230782654737,13310638353]),(0,[]),(0,[])] (by decide +kernel)

private theorem full3 : certRange pred3 0 4 := ch3_0

private theorem all3 (i : Nat) (h : i < 4) : pred3 i := by simpa using full3 i h

private def cKey4P0 : Nat := 0x6cc407ffc00c2c99e1fff120307f83fc1da551ffff80000000000366203ffe00b4070ff07f9bfdbbffffe0040880fffc6cc407ffc01680e1fe0ff20800787c001da551ffff00204407ffeb66203ffe00b4070ff07f880103c01fe0ed2a8ffff80102203fff5b3101fff005a0387f83fcc2c99e1fff0440047fc000081101fffad9880fff802d01c3fc1fe6164cf0fff8100823c1fe0040880fffd

private def cKey4P1 : Nat := 0xd9880fff80185933c3ffe4bf0e00f8003b4aa3ffff000000000005a0387f83fcc2c99e1fff24c007ffc001da551ffff800000000002d01c3fc1fe6164cf0fff899db8001fe0ed2a8ffffc

private def cKey4 (i : Nat) : Nat := (if i < 6 then cKey4P0 else cKey4P1) >>> ((i % 6) * 213)

private def bank4 (i : Nat) : List CoreWord := let c := cKey4 i; unpackDirect (c % 8) (c / 8)

private def pred4 (i : Nat) := Deny cGoal 4 (bank4 i)

private def cf4 (i t : Nat) (es : List Nat) := fastOkay widthPos cGoal 3 bank3 4 (bank4 i) es

private theorem s4 (i c : Nat) (es : List Nat) (h : cf4 i c es = true) : pred4 i :=
  fastOkay_ok widthPos cGoal cutRows 3 bank3 4 all3 (bank4 i) es h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem ch4_0 : certRange pred4 0 4 := rangeSound s4 0 [(0,[294025390881,294869422883,294025390883,0]),(0,[294025390881,297260561187,294025390883,2]),(0,[227111248929,294869422883,294025385507,0]),(0,[227111248929,297260561187,294025165091,2])] (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem ch4_4 : certRange pred4 4 4 := rangeSound s4 4 [(0,[144589425333,294025390881,4,144748654881,293950848309,144748654883,144748654881,6,13310584609,294025390901,13310584611,13310584609]),(0,[4,227111248929,294025390881,227111275811,294025412387]),(0,[]),(0,[6,227036706337,293950848289,227036765475,293950902051])] (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem ch4_8 : certRange pred4 8 1 := rangeSound s4 8 [(0,[])] (by decide +kernel)

private theorem full4 : certRange pred4 0 9 := (combineRange ch4_0 (combineRange ch4_4 ch4_8))

private theorem all4 (i : Nat) (h : i < 9) : pred4 i := by simpa using full4 i h

private def cKey5P0 : Nat := 0x1b3101fff005a0387f83fcc2c99e1fff0769547fffe366203ffe00b4070ff07f9bfdbbffffe6164cf0fff83b4aa3ffff5b3101fff005a0387f83fcc2c99e1fff0769547fffc0ca54000ffad9880fff802d01c3fc1fe6164cf0fff83b4aa3fffe0040880fffd

private def cKey5 (i : Nat) : Nat := cKey5P0 >>> ((i % 6) * 213)

private def bank5 (i : Nat) : List CoreWord := let c := cKey5 i; unpackDirect (c % 8) (c / 8)

private def pred5 (i : Nat) := Deny cGoal 5 (bank5 i)

private def cf5 (i t : Nat) (es : List Nat) := fastOkay widthPos cGoal 4 bank4 9 (bank5 i) es

private theorem s5 (i c : Nat) (es : List Nat) (h : cf5 i c es = true) : pred5 i :=
  fastOkay_ok widthPos cGoal cutRows 4 bank4 9 all4 (bank5 i) es h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem ch5_0 : certRange pred5 0 4 := rangeSound s5 0 [(0,[294025390899,294025390899,227111248947,227111248947,148733433763,297260561205,294869422901,294869422901,14904225187,294869422901,297260561205,297260561205,227111248949,294025390901,8,227111248949,294025390901,0,144190901955,2,12827374275,4,144589425347,6,13225897667]),(0,[227111248949,227111248949,230782654755,297214027189,294025390901,294025390901,148733433763,297260561205,294869422901,294869422901,297260561205,297260561205,297260561201,12874349109,297260561201,297260561203,297214027207,230782654771,297260561223,148733433779]),(0,[8,227111248945,294025390897,227111248947,294025390899,227111248949,227111248949,294025390901,294025390901,10,144312419377,227036706375,144312419379,16,144312419377,294869422901,294869422901,14,12874349105,227111248967,12874349107,12,12874349105,297260561205,297260561205]),(0,[144190901959,227111248949,294025390899,227111248949,227036706375,144312419381,294869422899,144312419381,227111248967,12874349109,297260561203,12874349109,293950848327,144748654901,228391516467,144748654901,294025390919,13310584629,230782654771,13310584629,294869422919,14904225205,148733433779,14904225205])] (by decide +kernel)

private theorem full5 : certRange pred5 0 4 := ch5_0

private theorem all5 (i : Nat) (h : i < 4) : pred5 i := by simpa using full5 i h

private def rxWordP0 : Nat := 0xff00f0f0ccccaaaa

private def rxWord (i : Nat) : Nat := rxWordP0 >>> ((i % 8) * 16)

private def iyWordP0 : Nat := 0x6cc407ffc01680e1fe0ff30b26787ffc1da551ffff

private def iyWord (i : Nat) : Nat := iyWordP0 >>> ((i % 8) * 42)

private def permTagP0 : Nat := 0x4c16812984582d06504c8688

private def permTagP1 : Nat := 0xca60a2c26420994190d1611

private def permTagP2 : Nat := 0x5321308b40b28344305a21a

private def permTag (i : Nat) : Nat := (if i < 8 then permTagP0 else (if i < 16 then permTagP1 else permTagP2)) >>> ((i % 8) * 12)

private def rowTagP0 : Nat := 0xc59c6a25631249a83120fdddeeee77777bbbbbbbb0c95ca629a31285643120fdddeeeebbbbb7777777706ac6351a39812c549810feee7777bbbbbdddddddd0a6ca391635412c985410feeebbbb77777dddddddd06ca6531c59814a329810feee7777dddddbbbbbbbb0ac6a931c954186325410feeebbbbddddd777777770c6ac591653214a983210feeedddd77777bbbbbbbb0ca6c951a932186543210feeeddddbbbbb77777777

private def rowTagP1 : Nat := 0x5635c986ca284391a280f777ddddeeeeebbbbbbbb09a39c54ac62483516240fbbbddddeeeee7777777705c95632c6a824931a820fddd7777eeeeebbbbbbbb09c59a32ca64285316420fdddbbbbeeeee7777777706356ac83a91825c49180f777eeeebbbbbdddddddd0a39a6c43651429c85140fbbbeeee77777dddddddd06536ca85c91843a29180f777eeeedddddbbbbbbbb0a93ac649c51483625140fbbbeeeeddddd77777777

private def rowTagP2 : Nat := 0x35639a859c4816a2c480f777bbbbdddddeeeeeeee039a356495c841a62c840fbbb7777dddddeeeeeeee053659c839a2816c4a280f777ddddbbbbbeeeeeeee093a95c4356241ac86240fbbbdddd77777eeeeeeee059c536293a821c64a820fddd7777bbbbbeeeeeeee095c93a2536421ca86420fdddbbbb77777eeeeeeee03653a986ac482591c480f777bbbbeeeeedddddddd03a93654a6c842951c840fbbb7777eeeeedddddddd

private def rowTag (i : Nat) : Nat := (if i < 8 then rowTagP0 else (if i < 16 then rowTagP1 else rowTagP2)) >>> ((i % 8) * 168)

private def plTagP0 : Nat := 0xc183060c183060

private def plTagP1 : Nat := 0xcd9b060c183060

private def plTagP2 : Nat := 0xc183060d3a7468

private def plTagP3 : Nat := 0xc1810034209200

private def plTagP4 : Nat := 0x86d613480cb060

private def plTagP5 : Nat := 0x4e330666403360

private def plTagP6 : Nat := 0xcd82024cd8130d

private def plTagP7 : Nat := 0x680b4609aae62a

private def plTagP8 : Nat := 0xd181410c1a150c

private def plTagP9 : Nat := 0xa0a7460989e121

private def plTagP10 : Nat := 0x524158d6a0f4e0

private def plTagP11 : Nat := 0x9a9a1a0d383069

private def plTagP12 : Nat := 0xd382828

private def plTag (i : Nat) : Nat := (if i < 48 then (if i < 24 then (if i < 8 then plTagP0 else (if i < 16 then plTagP1 else plTagP2)) else (if i < 32 then plTagP3 else (if i < 40 then plTagP4 else plTagP5))) else (if i < 72 then (if i < 56 then plTagP6 else (if i < 64 then plTagP7 else plTagP8)) else (if i < 88 then (if i < 80 then plTagP9 else plTagP10) else (if i < 96 then plTagP11 else plTagP12)))) >>> ((i % 8) * 7)

private def inX (i : Fin 4) : Wd 16 := BitVec.ofNat 16 (rxWord i)

private def rawCore := List.ofFn inX

private def tCore : Wd 16 := BitVec.ofNat 16 59520

private def inY (i : Fin 4) : CoreWord := BitVec.ofNat 42 (iyWord i)

private def permIx (p : Fin 24) (i : Fin 4) : Fin 4 := Fin.ofNat 4 ((permTag p >>> (3*i.val)) % 8)

private def inPerm (p : Fin 24) (i : Fin 4) := inY (permIx p i)

private def rowPerm (p : Fin 24) (r : Fin 42) : Fin 16 := Fin.ofNat 16 (rowTag p >>> (4*r.val))

private def rootStock (b : Fin 4) := bank5 b

private def litIx (l : Literal 4) := 2*(l.1.elim 0 (fun i => i.val+1)) + l.2.toNat

private def rootPlan (a b : Literal 4) : Fin 24 × Fin 4 := let v := plTag (10*litIx a + litIx b); (Fin.ofNat 24 (v % 32), Fin.ofNat 4 ((v >>> 5) % 4))

private theorem rootInc : ∀ b : Fin 4, pool (rootStock b) ⊆ (rootStock b).toFinset := by decide +kernel

private theorem rootList : ∀ b : Fin 4, (rootStock b).sublists.all (fun w => coverW w != ~~~0 || sameBank w (rootStock b) || sameBank w (bank5 3)) = true := by decide +kernel

private theorem orbitFloor (b : Fin 4) : ∀ j, Walk tInner j (rootStock b) → 5 < j := rootEither tInner cutRows 5 (rootStock b) (bank5 3) (rootInc b) (by decide +kernel) (all5 b b.isLt) (all5 3 (by decide)) (rootList b)

private theorem axisHere : ∀ (b : Fin 4) (i : Fin 4), hasB (rootStock b) (inY i) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem coreBound : ∀ d, Walk tCore d rawCore → 6 < d := by
  apply stepOrbit inX tCore tInner rowPerm inPerm rootStock rootPlan _ _ _ _ _ orbitFloor
  · intro h; obtain ⟨l,e⟩ := litOfRead h; exact (show ∀ l : Literal 4, tCore ≠ readLit inX l by decide +kernel) l e
  · unfold traceEq; decide +kernel
  · unfold traceEq; decide +kernel
  · exact fun p b i => axisHere b (permIx p i)
  · decide +kernel


private def stock1 : List (Wd 18) := [240298, 249036, 258288, 65280, 196607]
private def goal1 : Wd 18 := 190592

set_option maxRecDepth 8192 in
private theorem lift1 : ∀ d, Walk goal1 d stock1 → 7 < d := by
  intro d h
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 16) (by decide : 16 ≤ 18)
    (⟨16, by decide⟩ : Fin 18) ⟨17, by decide⟩ (t := goal1)
    (by decide +kernel) (by unfold FlatW; decide +kernel) h rawCore (by decide +kernel)
  have align : truncW 16 goal1 = tCore := by decide +kernel
  rw [align] at hjw
  have := coreBound j hjw
  omega

private def stock0 : List (Wd 20) := [1026730, 249036, 258288, 524288, 65280, 196607]
private def goal0 : Wd 20 := 714880

set_option maxRecDepth 8192 in
private theorem lift0 : ∀ d, Walk goal0 d stock0 → 8 < d := by
  intro d h
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 18) (by decide : 18 ≤ 20)
    (⟨18, by decide⟩ : Fin 20) ⟨19, by decide⟩ (t := goal0)
    (by decide +kernel) (by unfold FlatW; decide +kernel) h stock1 (by decide +kernel)
  have align : truncW 18 goal0 = goal1 := by decide +kernel
  rw [align] at hjw
  have := lift1 j hjw
  omega

private def selected (r : Fin 20) (i : Fin 6) : Bool :=
  (stock0.getD i.val 0).getLsbD r

private theorem selectStart (r : Fin 20) : stock0.map (laneW r) = List.ofFn (selected r) := by
  apply List.ext_getElem
  · simp [List.length_map]; rfl
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, selected, laneW, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h1)]
    rfl

set_option maxRecDepth 8192 in
private theorem chosenTruth : ∀ r, laneW r goal0 = hcs6Target (selected r) := by decide +kernel

private theorem hcs6Lower : ∀ s, HasCircuitSize 6 hcs6Target s → 9 ≤ s := by
  intro s ⟨C, fan, size, ev⟩
  have joins := lift0 _ (modelW _ _ selected hcs6Target selectStart chosenTruth C fan ev)
  have cost : costW C.gates ≤ C.size := List.length_filter_le ..
  omega

private theorem hcs6NotReplacement (s : ℕ) (h : HasCircuitSize 6 hcs6Target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = hcs6Target x := by
  obtain ⟨C, fan, size, ev⟩ := h
  by_cases inv : ∃ g ∈ C.gates, g.op = .not
  · have joins := lift0 _ (modelW _ _ selected hcs6Target selectStart chosenTruth C fan ev)
    have strict := countNot C inv
    obtain ⟨D, mono, sz, eval⟩ := hcs6Upper
    exact ⟨D, mono, by omega, eval⟩
  · refine ⟨C, ?_, size, ev⟩
    intro g hg
    obtain ⟨op, arity⟩ := fan g hg
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun v => v.elim Or.inr (fun e => False.elim (inv ⟨g, hg, e⟩))), arity⟩
end PEqualNP.Outside.L_meta_123100

theorem PEqualNP.Outside.L_meta_123100 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132928 * 2 ^ 32 + 3936938496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132928 * 2 ^ 32 + 3936938496) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  exact PEqualNP.Outside.L_meta_123100.hcs6NotReplacement
