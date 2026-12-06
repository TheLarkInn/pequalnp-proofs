import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3392

abbrev V (m : Nat) := Fin m
abbrev W (m : Nat) := Fin (2*m) ≃ Fin m × Bool
abbrev A (m : Nat) := V m → Fin 3

variable {m : Nat}

def N (i j : Fin (2*m)) := i.val+1 = j.val
def M (w : W m) (i : Fin (2*m)) := w.symm ((w i).1, !(w i).2)
def P (w : W m) (c : Fin (2*m) → Fin 3) :=
  ∀ i j, N i j → c i ≠ c j ∧ c (M w i) ≠ c (M w j)
def S (b : Bool) (a : Fin 3) := if b then -a else a
def sl (w : W m) (a : A m) (i : Fin (2*m)) := S (w i).2 (a (w i).1)
def enc (w : W m) (p : A m × A m) (i : Fin (2*m)) := p.1 (w i).1 + sl w p.2 i
def dec (w : W m) (c : Fin (2*m) → Fin 3) : A m × A m :=
  (fun u => -(c (w.symm (u,false)) + c (w.symm (u,true))),
   fun u => c (w.symm (u,true)) - c (w.symm (u,false)))

lemma ar1 : ∀ k a : Fin 3, -(k+a+(k + -a)) = k ∧ (k + -a)-(k+a) = a := by decide +kernel
lemma ar2 : ∀ x y : Fin 3, -(x+y)+(y-x)=x ∧ -(x+y) + -(y-x)=y := by decide +kernel
def coord (w : W m) : (A m × A m) ≃ (Fin (2*m) → Fin 3) where
  toFun := enc w
  invFun := dec w
  left_inv := by
    rintro ⟨k,a⟩
    apply Prod.ext <;> funext u
    · simpa [dec,enc,sl,S] using (ar1 (k u) (a u)).1
    · simpa [dec,enc,sl,S] using (ar1 (k u) (a u)).2
  right_inv := by
    intro c
    funext i
    obtain ⟨⟨u,b⟩,rfl⟩ := w.symm.surjective i
    cases b
    · simpa [dec,enc,sl,S] using (ar2 (c (w.symm (u,false))) (c (w.symm (u,true)))).1
    · simpa [dec,enc,sl,S] using (ar2 (c (w.symm (u,false))) (c (w.symm (u,true)))).2

def Good (w : W m) (k a : A m) :=
  ∀ i j, N i j → (k (w i).1 = k (w j).1 ↔ sl w a i ≠ sl w a j)

lemma mateSl (w : W m) (a : A m) (i) : sl w a (M w i) = -sl w a i := by
  cases h : (w i).2 <;> simp [sl,S,M,h]
lemma mateName (w : W m) (i) : (w (M w i)).1 = (w i).1 := by simp [M]
lemma ar3 : ∀ u v x y : Fin 3, (u+x ≠ v+y ∧ u + -x ≠ v + -y) ↔
    (u = v ↔ x ≠ y) := by decide +kernel
lemma properEnc (w : W m) (k a : A m) : P w (enc w (k,a)) ↔ Good w k a := by
  simp only [P,enc,Good,mateSl,mateName,ar3]
lemma negEnc (w : W m) (k a : A m) :
    (∀ i, enc w (k,a) (M w i) = -enc w (k,a) i) ↔ k = 0 := by
  have rule : ∀ k x : Fin 3, (k + -x = -(k+x)) ↔ k = 0 := by decide +kernel
  simp only [enc,mateSl,mateName,rule]
  constructor
  · intro h
    funext u
    simpa using h (w.symm (u,false))
  · rintro rfl
    simp

def Plain (w : W m) (k : A m) := ∀ i j, N i j → k (w i).1 ≠ k (w j).1
def Diff (w : W m) (a : A m) := ∀ i j, N i j → sl w a i ≠ sl w a j
lemma slZero (w : W m) (i) : sl w 0 i = 0 := by cases h : (w i).2 <;> simp [sl,S,h]
lemma zeroRight (w : W m) (k : A m) : Good w k 0 ↔ Plain w k := by
  simp [Good,Plain,slZero]
lemma constLeft (w : W m) (x : Fin 3) (a : A m) : Good w (fun _ => x) a ↔ Diff w a := by
  simp [Good,Diff]
lemma cardT (w : W m) :
    Nat.card {c // P w c ∧ ∀ i, c (M w i) = -c i} = Nat.card {a // Diff w a} := by
  let e := Equiv.subtypeEquivOfSubtype (p := fun c => P w c ∧ ∀ i, c (M w i) = -c i) (coord w)
  rw [← Nat.card_congr e]
  refine Nat.card_congr (Equiv.ofBijective (fun p => (⟨p.val.2, ?_⟩ : {a // Diff w a})) ⟨?_,?_⟩)
  · have hk := (negEnc w _ _).1 p.property.2
    have hg := (properEnc w _ _).1 p.property.1
    rw [hk] at hg
    exact (constLeft w 0 _).1 hg
  · intro p q h
    exact Subtype.ext (Prod.ext (((negEnc w _ _).1 p.property.2).trans
      ((negEnc w _ _).1 q.property.2).symm) (congrArg Subtype.val h))
  · intro a
    exact ⟨⟨(0,a.val),(properEnc w _ _).2 ((constLeft w 0 _).2 a.property),
      (negEnc w _ _).2 rfl⟩,rfl⟩

lemma splitCard {X : Type*} [Finite X] (q : X → Prop) : Nat.card X =
    Nat.card {x // q x} + Nat.card {x // ¬ q x} := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl q).symm

def negA (a : A m) : A m := fun i => -a i
lemma negA_inv (a : A m) : negA (negA a) = a := by funext i; simp [negA]
lemma negA_ne {a : A m} (h : a ≠ 0) : negA a ≠ a := by
  intro e
  apply h
  funext i
  have r : ∀ x : Fin 3, -x = x → x = 0 := by decide +kernel
  exact r _ (congrFun e i)

lemma halve {X : Type*} [Finite X] (f : X → X) (inv : Function.Involutive f)
    (q : X → Prop) (flip : ∀ x, q (f x) ↔ ¬ q x) :
    Nat.card X = 2 * Nat.card {x // q x} := by
  classical
  have e : {x // q x} ≃ {x // ¬ q x} :=
    { toFun := fun x => ⟨f x.val, fun h => (flip _).1 h x.property⟩
      invFun := fun x => ⟨f x.val,(flip _).2 x.property⟩
      left_inv := fun x => Subtype.ext (inv _)
      right_inv := fun x => Subtype.ext (inv _) }
  rw [splitCard q, ← Nat.card_congr e]; omega

noncomputable def pos (a : A m) := Fintype.equivFin (A m) a < Fintype.equivFin (A m) (negA a)
lemma posFlip {a : A m} (h : a ≠ 0) : pos (negA a) ↔ ¬ pos a := by
  simp only [pos,negA_inv,not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left (fun e => negA_ne h ((Fintype.equivFin _).injective e)))

lemma negA_nz {a : A m} (h : a ≠ 0) : negA a ≠ 0 := by
  intro e
  apply h
  rw [← negA_inv a,e]
  funext i
  simp [negA]

lemma slNeg (w : W m) (a : A m) (i) : sl w (negA a) i = -sl w a i := by
  cases h : (w i).2 <;> simp [sl,S,negA,h]
lemma goodNegR (w : W m) (k a : A m) : Good w k (negA a) ↔ Good w k a := by
  simp [Good,slNeg]
lemma goodNegL (w : W m) (k a : A m) : Good w (negA k) a ↔ Good w k a := by
  simp [Good,negA]
lemma goodAdd (w : W m) (k a : A m) (x : Fin 3) :
    Good w (fun u => k u + x) a ↔ Good w k a := by simp [Good]

abbrev Gen (w : W m) (u : V m) := {p : A m × A m //
  Good w p.1 p.2 ∧ p.2 ≠ 0 ∧ p.1 u = 0 ∧ p.1 ≠ 0}
lemma fourGen (w : W m) (u : V m) : ∃ n, Nat.card (Gen w u) = 4*n := by
  let f (p : Gen w u) : Gen w u :=
    ⟨(p.val.1,negA p.val.2),(goodNegR _ _ _).2 p.property.1,
      negA_nz p.property.2.1,p.property.2.2⟩
  let q (p : Gen w u) := pos p.val.2
  have h := halve f (fun p => Subtype.ext (Prod.ext rfl (negA_inv _))) q
    (fun p => posFlip p.property.2.1)
  let g (p : {p // q p}) : {p // q p} :=
    ⟨⟨(negA p.val.val.1,p.val.val.2),(goodNegL _ _ _).2 p.val.property.1,
      p.val.property.2.1,by simp [negA,p.val.property.2.2.1],negA_nz p.val.property.2.2.2⟩,p.property⟩
  have h' := halve g (fun p => Subtype.ext (Subtype.ext (Prod.ext (negA_inv _) rfl)))
    (fun p => pos p.val.val.1) (fun p => posFlip p.val.property.2.2.2)
  exact ⟨_, h.trans (by rw [h',← Nat.mul_assoc])⟩

abbrev Cent (w : W m) (u : V m) := {p : A m × A m // Good w p.1 p.2 ∧ p.2 ≠ 0 ∧ p.1 u = 0}
abbrev NonzeroPairs (w : W m) := {p : A m × A m // Good w p.1 p.2 ∧ p.2 ≠ 0}
def centerEq (w : W m) (u : V m) : NonzeroPairs w ≃ Fin 3 × Cent w u where
  toFun p := (p.val.1 u, ⟨(fun v => p.val.1 v + -p.val.1 u,p.val.2),
    (goodAdd _ _ _ _).2 p.property.1,p.property.2,by simp⟩)
  invFun p := ⟨(fun v => p.2.val.1 v + p.1,p.2.val.2),
    (goodAdd _ _ _ _).2 p.2.property.1,p.2.property.2.1⟩
  left_inv p := by apply Subtype.ext; refine Prod.ext ?_ rfl; funext v; simp
  right_inv p := by
    apply Prod.ext
    · simp [p.2.property.2.2]
    · apply Subtype.ext
      refine Prod.ext ?_ rfl
      funext v
      simp [p.2.property.2.2]

lemma diffNZ (hm : 0 < m) (w : W m) {a : A m} (h : Diff w a) : a ≠ 0 := by
  rintro rfl
  exact (h ⟨0,by omega⟩ ⟨1,by omega⟩ rfl) ((slZero _ _).trans (slZero _ _).symm)

lemma partOne (hm : 0 < m) (w : W m) :
    ∃ f, Nat.card {c // P w c} = Nat.card {k // Plain w k} +
      3 * Nat.card {a // Diff w a} + 12*f := by
  let X := {p : A m × A m // Good w p.1 p.2}
  let u : V m := ⟨0,hm⟩
  have cx : Nat.card {c // P w c} = Nat.card X :=
    Nat.card_congr ((Equiv.subtypeEquiv (coord w) (fun p => (properEnc w p.1 p.2).symm)).symm)
  let q (x : X) := x.val.2 = 0
  let z : {x // q x} ≃ {k // Plain w k} :=
    { toFun := fun x => ⟨x.val.val.1,(zeroRight _ _).1 (x.property ▸ x.val.property)⟩
      invFun := fun k => ⟨⟨(k.val,0),(zeroRight _ _).2 k.property⟩,rfl⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext rfl x.property.symm))
      right_inv := fun _ => rfl }
  let nz : {x // ¬ q x} ≃ NonzeroPairs w :=
    { toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let r (x : Cent w u) := x.val.1 = 0
  let d : {x // r x} ≃ {a // Diff w a} :=
    { toFun := fun x => ⟨x.val.val.2,(constLeft w 0 _).1 (by
        have hg := x.val.property.1
        rw [show x.val.val.1 = 0 from x.property] at hg
        exact hg)⟩
      invFun := fun a => ⟨⟨(0,a.val),(constLeft _ 0 _).2 a.property,diffNZ hm w a.property,rfl⟩,rfl⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (Prod.ext x.property.symm rfl))
      right_inv := fun _ => rfl }
  let g : {x // ¬ r x} ≃ Gen w u :=
    { toFun := fun x => ⟨x.val.val,x.val.property.1,x.val.property.2.1,x.val.property.2.2,x.property⟩
      invFun := fun x => ⟨⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩,x.property.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨n,hn⟩ := fourGen w u
  refine ⟨n,?_⟩
  rw [cx,splitCard q,Nat.card_congr z,Nat.card_congr nz,Nat.card_congr (centerEq w u),
    Nat.card_prod,Nat.card_fin,splitCard r,Nat.card_congr d,Nat.card_congr g,hn]
  omega

def edge (w : W m) (u v : V m) := ∃ i j, N i j ∧ (w i).1 = u ∧ (w j).1 = v
def live (Z : Finset (V m)) := Finset.univ \ Z
def R (w : W m) (Z : Finset (V m)) (u v : V m) := u ∉ Z ∧ v ∉ Z ∧ edge w u v
noncomputable def cls (w : W m) (Z : Finset (V m)) (u : V m) := by
  classical
  exact (live Z).filter (fun v => Relation.EqvGen (R w Z) u v)
noncomputable def comps (w : W m) (Z : Finset (V m)) := (live Z).image (cls w Z)
def Indep (w : W m) (Z : Finset (V m)) := ∀ u ∈ Z, ∀ v ∈ Z, ¬ edge w u v
def Valid (w : W m) (Z : Finset (V m)) (b : V m → Bool) :=
  ∀ i j, N i j → (w i).1 ∉ Z → (w j).1 ∉ Z →
    xor (b (w i).1) (w i).2 ≠ xor (b (w j).1) (w j).2
def OK (w : W m) (Z : Finset (V m)) := Indep w Z ∧ ∃ b, Valid w Z b
lemma memLive {Z : Finset (V m)} {u} : u ∈ live Z ↔ u ∉ Z := by simp [live]
lemma clsEq {w : W m} {Z : Finset (V m)} {u v} (h : Relation.EqvGen (R w Z) u v) :
    cls w Z u = cls w Z v := by
  classical
  ext t
  simp only [cls,Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun ht => .trans _ _ _ (.symm _ _ h) ht,
    fun ht => .trans _ _ _ h ht⟩
lemma eqCls {w : W m} {Z : Finset (V m)} {u v} (hv : v ∉ Z)
    (h : cls w Z u = cls w Z v) : Relation.EqvGen (R w Z) u v := by
  classical
  have a : v ∈ cls w Z v := Finset.mem_filter.mpr ⟨memLive.mpr hv,.refl _⟩
  rw [← h] at a
  exact (Finset.mem_filter.mp a).2
noncomputable def grp (w : W m) (Z : Finset (V m)) (u : V m) (h : u ∉ Z) : comps w Z :=
  ⟨cls w Z u,Finset.mem_image_of_mem _ (memLive.mpr h)⟩
lemma grp_surj (w : W m) (Z : Finset (V m)) (g : comps w Z) :
    ∃ u, ∃ h : u ∉ Z, grp w Z u h = g := by
  obtain ⟨u,hu,e⟩ := Finset.mem_image.mp g.property
  exact ⟨u,memLive.mp hu,Subtype.ext e⟩

def color (b : Bool) : Fin 3 := if b then 2 else 1
lemma color_ne : ∀ b, color b ≠ 0 := by decide +kernel
lemma color_inj : ∀ a b, color a = color b ↔ a = b := by decide +kernel
lemma signCol : ∀ x b, S x (color b) = color (xor b x) := by decide +kernel
def bit (x : Fin 3) := decide (x = 2)
lemma colBit : ∀ x : Fin 3, x ≠ 0 → color (bit x) = x := by decide +kernel
def pack (Z : Finset (V m)) (b : V m → Bool) : A m := fun u => if u ∈ Z then 0 else color (b u)
lemma pack_zero (Z : Finset (V m)) (b : V m → Bool) (u) : pack Z b u = 0 ↔ u ∈ Z := by
  by_cases h : u ∈ Z <;> simp [pack,h,color_ne]
lemma slPack (w : W m) (Z : Finset (V m)) (b : V m → Bool) (i) :
    sl w (pack Z b) i = if (w i).1 ∈ Z then 0 else color (xor (b (w i).1) (w i).2) := by
  by_cases h : (w i).1 ∈ Z
  · cases e : (w i).2 <;> simp [sl,pack,S,h,e]
  · simp [sl,pack,h,signCol]
lemma diffPack (w : W m) (Z : Finset (V m)) (b : V m → Bool) :
    Diff w (pack Z b) ↔ Indep w Z ∧ Valid w Z b := by
  constructor
  · intro h
    constructor
    · rintro _ hu _ hv ⟨i,j,hn,rfl,rfl⟩
      simpa [slPack,hu,hv] using h i j hn
    · intro i j hn hu hv
      simpa [slPack,hu,hv,color_inj] using h i j hn
  · rintro ⟨hs,hb⟩ i j hn
    by_cases hu : (w i).1 ∈ Z <;> by_cases hv : (w j).1 ∈ Z
    · exact (hs _ hu _ hv ⟨i,j,hn,rfl,rfl⟩).elim
    · simpa [slPack,hu,hv] using (color_ne (xor (b (w j).1) (w j).2)).symm
    · simpa [slPack,hu,hv] using color_ne (xor (b (w i).1) (w i).2)
    · simpa [slPack,hu,hv,color_inj] using hb i j hn hu hv

abbrev Fib (w : W m) (Z : Finset (V m)) :=
  {a : A m // Diff w a ∧ ∀ u, a u = 0 ↔ u ∈ Z}
lemma repack (w : W m) (Z : Finset (V m)) (a : Fib w Z) :
    pack Z (fun u => bit (a.val u)) = a.val := by
  funext u
  by_cases h : u ∈ Z
  · simp [pack,h,(a.property.2 u).2 h]
  · simp [pack,h,colBit _ (fun e => h ((a.property.2 u).1 e))]
lemma fiberOK (w : W m) (Z : Finset (V m)) (a : Fib w Z) :
    Indep w Z ∧ Valid w Z (fun u => bit (a.val u)) := by
  apply (diffPack ..).1
  rw [repack]
  exact a.property.1

lemma boolRule : ∀ a b c d x y : Bool,
    xor a x ≠ xor b y → xor c x ≠ xor d y → xor a c = xor b d := by decide +kernel
lemma boolTwist : ∀ a b x y t : Bool, xor a x ≠ xor b y →
    xor (xor a t) x ≠ xor (xor b t) y := by decide +kernel
lemma diffConst {w : W m} {Z} {b d} (hb : Valid w Z b) (hd : Valid w Z d) {u v}
    (h : Relation.EqvGen (R w Z) u v) : xor (b u) (d u) = xor (b v) (d v) := by
  induction h with
  | rel u v h =>
    obtain ⟨hu,hv,i,j,hn,ei,ej⟩ := h
    subst u
    subst v
    exact boolRule _ _ _ _ _ _ (hb i j hn hu hv) (hd i j hn hu hv)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

noncomputable def twist (w : W m) (Z : Finset (V m)) (b : V m → Bool)
    (t : comps w Z → Bool) (u : V m) : Bool :=
  if h : u ∈ Z then false else xor (b u) (t (grp w Z u h))
lemma twistValid {w : W m} {Z b} (hb : Valid w Z b) (t) : Valid w Z (twist w Z b t) := by
  intro i j hn hi hj
  have eg : grp w Z (w i).1 hi = grp w Z (w j).1 hj :=
    Subtype.ext (clsEq (.rel _ _ ⟨hi,hj,i,j,hn,rfl,rfl⟩))
  simp only [twist,dite_eq_right hi,dite_eq_right hj,eg]
  exact boolTwist _ _ _ _ _ (hb i j hn hi hj)

lemma fiberCard {w : W m} {Z} (ok : OK w Z) :
    Nat.card (Fib w Z) = 2^(comps w Z).card := by
  classical
  obtain ⟨ind,b,hb⟩ := ok
  let F (t : comps w Z → Bool) : Fib w Z :=
    ⟨pack Z (twist w Z b t),(diffPack ..).2 ⟨ind,twistValid hb t⟩,pack_zero Z _⟩
  have hi : Function.Injective F := by
    intro t s h
    funext g
    obtain ⟨u,hu,rfl⟩ := grp_surj w Z g
    have e := congrFun (congrArg Subtype.val h) u
    change pack Z (twist w Z b t) u = pack Z (twist w Z b s) u at e
    simpa [pack,twist,hu,color_inj] using e
  have hs : Function.Surjective F := by
    intro a
    let d := fun u => bit (a.val u)
    have hd : Valid w Z d := (fiberOK w Z a).2
    choose rep hr he using grp_surj w Z
    let t := fun g => xor (b (rep g)) (d (rep g))
    refine ⟨t,Subtype.ext ?_⟩
    change pack Z (twist w Z b t) = a.val
    rw [← repack w Z a]
    funext u
    by_cases hu : u ∈ Z
    · simp [pack,hu]
    · let g := grp w Z u hu
      have eq := congrArg Subtype.val (he g)
      have h := diffConst hb hd (eqCls hu eq)
      change xor (b (rep g)) (d (rep g)) = xor (b u) (d u) at h
      have tt : t (grp w Z u hu) = xor (b u) (d u) := h
      simp [pack,twist,hu,tt,d]
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hi,hs⟩),Nat.card_fun]
  simp

def zeros (a : A m) := Finset.univ.filter (fun u => a u = 0)
lemma zeros_spec (a : A m) (Z : Finset (V m)) :
    zeros a = Z ↔ ∀ u, a u = 0 ↔ u ∈ Z := by
  constructor
  · rintro rfl u
    simp [zeros]
  · intro h
    ext u
    simp [zeros,h]
lemma diffSum (w : W m) :
    Nat.card {a // Diff w a} = ∑ Z : Finset (V m), Nat.card (Fib w Z) := by
  let f (a : {a // Diff w a}) := zeros a.val
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro Z _
  exact Nat.card_congr
    { toFun := fun a => ⟨a.val.val,a.val.property,(zeros_spec _ _).1 a.property⟩
      invFun := fun a => ⟨⟨a.val,a.property.1⟩,(zeros_spec _ _).2 a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma positiveComp {w : W m} (hm : 0 < m) {Z} (h : Indep w Z) : 0 < (comps w Z).card := by
  let i : Fin (2*m) := ⟨0,by omega⟩
  let j : Fin (2*m) := ⟨1,by omega⟩
  have e : edge w (w i).1 (w j).1 := ⟨i,j,rfl,rfl,rfl⟩
  apply Finset.card_pos.mpr
  by_cases hi : (w i).1 ∈ Z
  · have hj : (w j).1 ∉ Z := fun hj => h _ hi _ hj e
    exact ⟨_,(grp w Z _ hj).property⟩
  · exact ⟨_,(grp w Z _ hi).property⟩

def Hit (w : W m) (Z : Finset (V m)) := OK w Z ∧ (comps w Z).card = 1
lemma partTwo (hm : 0 < m) (w : W m) :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    ∃ n, Nat.card {a // Diff w a} = 2*(Finset.univ.filter (Hit w)).card + 4*n := by
  classical
  rw [diffSum]
  suffices ∀ s : Finset (Finset (V m)), ∃ n,
      (∑ Z ∈ s, Nat.card (Fib w Z)) = 2*(s.filter (Hit w)).card + 4*n by exact this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert Z s hz ih =>
    obtain ⟨n,hn⟩ := ih
    rw [Finset.sum_insert hz,hn,Finset.filter_insert]
    by_cases hit : Hit w Z
    · refine ⟨n,?_⟩
      rw [ite_eq_left hit,Finset.card_insert_of_notMem (fun h => hz (Finset.mem_filter.mp h).1),
        fiberCard hit.1,hit.2]
      omega
    · rw [ite_eq_right hit]
      by_cases ok : OK w Z
      · have hp := positiveComp hm ok.1
        have hne : (comps w Z).card ≠ 1 := fun e => hit ⟨ok,e⟩
        have eq : (comps w Z).card = ((comps w Z).card - 2) + 2 := by omega
        refine ⟨2^((comps w Z).card-2) + n,?_⟩
        rw [fiberCard ok,eq,pow_add]
        simp only [Nat.add_sub_cancel]
        ring
      · have : IsEmpty (Fib w Z) := ⟨fun a => ok ⟨(fiberOK w Z a).1,_,(fiberOK w Z a).2⟩⟩
        exact ⟨n,by simp⟩

end PEqualNP.Outside.L_lib_3392

theorem PEqualNP.Outside.L_lib_3392 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m : ℕ), 0 < m → ∀ w : Fin (2*m) ≃ Fin m × Bool,
  let mate := fun i => w.symm ((w i).1, !(w i).2)
  let next := fun (i j : Fin (2*m)) => i.val+1 = j.val
  let proper := fun c : Fin (2*m) → Fin 3 =>
    ∀ i j, next i j → c i ≠ c j ∧ c (mate i) ≠ c (mate j)
  let C := Nat.card {c : Fin (2*m) → Fin 3 // proper c}
  let I := Nat.card {k : Fin m → Fin 3 //
    ∀ i j, next i j → k (w i).1 ≠ k (w j).1}
  let T := Nat.card {c : Fin (2*m) → Fin 3 // proper c ∧ ∀ i, c (mate i) = -(c i)}
  let edge := fun (u v : Fin m) =>
    ∃ i j, next i j ∧ (w i).1 = u ∧ (w j).1 = v
  let live := fun (Z : Finset (Fin m)) => Finset.univ \ Z
  let comp := fun (Z : Finset (Fin m)) =>
    ((live Z).image (fun u => (live Z).filter (fun v =>
      Relation.EqvGen (fun a b => a ∉ Z ∧ b ∉ Z ∧ edge a b) u v))).card
  let allowed := fun Z : Finset (Fin m) =>
    (∀ u ∈ Z, ∀ v ∈ Z, ¬ edge u v) ∧
    ∃ b : Fin m → Bool, ∀ i j, next i j → (w i).1 ∉ Z → (w j).1 ∉ Z →
      xor (b (w i).1) (w i).2 ≠ xor (b (w j).1) (w j).2
  (∃ f : ℕ, C = I + 3*T + 12*f) ∧
  (C / 6) % 2 = (I / 6 + (Finset.univ.filter
    (fun Z : Finset (Fin m) => allowed Z ∧ comp Z = 1)).card) % 2) := by
  classical
  intro m hm w
  obtain ⟨f,hf⟩ := L_lib_3392.partOne hm w
  obtain ⟨n,hn⟩ := L_lib_3392.partTwo hm w
  constructor
  · exact ⟨f,(L_lib_3392.cardT w) ▸ hf⟩
  · have h : (Nat.card {c // L_lib_3392.P w c} / 6) % 2 =
        (Nat.card {k // L_lib_3392.Plain w k} / 6 + (Finset.univ.filter (L_lib_3392.Hit w)).card) % 2 := by omega
    convert h using 1 <;> congr!
    unfold L_lib_3392.Hit L_lib_3392.OK L_lib_3392.Indep L_lib_3392.Valid
      L_lib_3392.comps L_lib_3392.cls L_lib_3392.live L_lib_3392.R L_lib_3392.edge L_lib_3392.N
    congr!
