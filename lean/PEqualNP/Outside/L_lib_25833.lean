import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25833

private def base : List (List ℕ) :=
  [[0,3], [2,5], [4,7], [8,11], [10,13], [12,15], [16,19], [18,21], [20,23],
   [0,8,16], [6,15,17], [1,14,23], [7,9,22]]

private abbrev Row := Fin 13
private abbrev Wire := Fin 3
private abbrev EndRow := Fin 4
private def link (k j : Wire) : Row := ⟨3*k.val+j.val, by omega⟩
private def tip (t : EndRow) : Row := ⟨9+t.val, by omega⟩
private def width (i : Row) := (base.getD i.val []).length
private def lit (i : Row) (p : ℕ) := (base.getD i.val []).getD p 0
private def var (i : Row) (p : ℕ) := lit i p / 2
private def sign (i : Row) (p : ℕ) := lit i p % 2 == 1
private def good (i : Row) (a : ℕ → Bool) :=
  ∃ p < width i, ∃ q < width i, (a p != sign i p) ≠ (a q != sign i q)

private theorem shape : ∀ i : Row, (width i = 2 ∨ width i = 3) ∧
    ∀ p < width i, var i p < 12 ∧ ∀ q < p, var i q ≠ var i p := by decide +kernel

private theorem used : ∀ v < 12, ∃ i < base.length, ∃ p < (base.getD i []).length,
    (base.getD i []).getD p 0 / 2 = v := by unfold base; decide +kernel

private def repair (i : Row) : ℕ :=
  [1,3,7,16,48,112,256,768,1792,0,15,240,255].getD i.val 0

private theorem repairs : ∀ i j : Row, j ≠ i → good j (fun p => (repair i).testBit (var j p)) := by
  unfold good
  decide +kernel

private def pol (t : EndRow) (k : Wire) := sign (tip t) k.val
private def side (t : EndRow) (k : Wire) := decide (var (tip t) k.val % 4 = 3)

private theorem linkWidth : ∀ k j, width (link k j) = 2 := by decide
private theorem tipWidth : ∀ t, width (tip t) = 3 := by decide
private theorem linkVars : ∀ k j, var (link k j) 0 = 4*k.val+j.val ∧
    var (link k j) 1 = 4*k.val+j.val+1 := by decide
private theorem tipVar : ∀ t k, var (tip t) k.val = 4*k.val + (if side t k then 3 else 0) := by decide
private theorem rowCases : ∀ i : Row, (∃ k j, i = link k j) ∨ ∃ t, i = tip t := by decide
private theorem linkEq : ∀ k j k' j', link k j = link k' j' → k = k' ∧ j = j' := by decide
private theorem apart : ∀ k j t, link k j ≠ tip t := by decide
private theorem tipEq : Function.Injective tip := by
  intro t s h; exact Fin.ext (by simpa [tip] using congrArg Fin.val h)

private theorem linkGood (k j : Wire) (a : ℕ → Bool) : good (link k j) a ↔ a 0 = a 1 := by
  have signs : ∀ k j, sign (link k j) 0 = false ∧ sign (link k j) 1 = true := by decide
  obtain ⟨h0,h1⟩ := signs k j
  have len := linkWidth k j
  constructor
  · rintro ⟨p,hp,q,hq,ne⟩
    rw [len] at hp hq
    interval_cases p <;> interval_cases q <;> simp_all
  · intro e
    exact ⟨0, by omega, 1, by omega, by simp [h0,h1,e]⟩

private theorem tipGood (t : EndRow) (a : ℕ → Bool) : good (tip t) a ↔
    ∃ p q : Wire, (a p.val != pol t p) ≠ (a q.val != pol t q) := by
  constructor
  · rintro ⟨p,hp,q,hq,ne⟩
    exact ⟨⟨p, by rwa [tipWidth] at hp⟩, ⟨q, by rwa [tipWidth] at hq⟩, ne⟩
  · rintro ⟨p,q,ne⟩
    exact ⟨p.val, by rw [tipWidth]; exact p.isLt, q.val, by rw [tipWidth]; exact q.isLt, ne⟩

private theorem mono : ∀ a : Wire → Bool, ∃ t : EndRow, ∀ p q : Wire,
    (a p != pol t p) = (a q != pol t q) := by decide

private theorem otherTips : ∀ r s : EndRow, s ≠ r → ∀ a : Wire → Bool,
    (∀ k, side s k ≠ side r k → a k = pol r k) →
    ∃ p q : Wire, (a p != pol s p) ≠ (a q != pol s q) := by decide

private theorem baseBad (a : ℕ → Bool) (h : ∀ i, good i (fun p => a (var i p))) : False := by
  have step (k j : Wire) : a (4*k.val+j.val) = a (4*k.val+j.val+1) := by
    simpa only [(linkVars k j).1, (linkVars k j).2] using (linkGood k j _).mp (h _)
  have ends (k : Wire) : a (4*k.val) = a (4*k.val+3) :=
    (step k 0).trans ((step k 1).trans (step k 2))
  obtain ⟨t,ht⟩ := mono (fun k => a (4*k.val))
  obtain ⟨p,q,ne⟩ := (tipGood t _).mp (h _)
  have e (k : Wire) : a (var (tip t) k.val) = a (4*k.val) := by
    rw [tipVar]; split
    · exact (ends k).symm
    · rfl
  exact ne (by rw [e,e]; exact ht p q)

private structure Lift (m : ℕ) where
  row : Fin m → Row
  node : Fin m → ℕ → Fin m
  label : Fin m → Fin 12
  aligned : ∀ i p, p < width (row i) → (label (node i p)).val = var (row i) p
  occurs : ∀ x, ∃ i p, p < width (row i) ∧ node i p = x
  bad : ∀ a : Fin m → Bool, ¬ ∀ i, good (row i) (a ∘ node i)
  minimal : ∀ i, ∃ a : Fin m → Bool, ∀ j, j ≠ i → good (row j) (a ∘ node j)

private theorem congrGood {i : Row} {a b : ℕ → Bool}
    (eq : ∀ p < width i, a p = b p) (h : good i a) : good i b := by
  obtain ⟨p,hp,q,hq,ne⟩ := h
  exact ⟨p,hp,q,hq,by rwa [← eq p hp, ← eq q hq]⟩

private def fibre {m} (L : Lift m) (t : EndRow) := Finset.univ.filter (fun i => L.row i = tip t)

private theorem sparse {m} (L : Lift m) (bound : m ≤ 15) :
    ∃ (cut : Wire → Wire) (bridge : Wire → Fin m),
      (∀ k, L.row (bridge k) = link k (cut k)) ∧
      (∀ k i, L.row i = link k (cut k) → i = bridge k) ∧ ∀ t, (fibre L t).card ≤ 3 := by
  classical
  have sur : Function.Surjective L.row := by
    intro r
    by_contra! h
    apply L.bad (fun x => (repair r).testBit (L.label x).val)
    intro i
    exact congrGood (fun p hp => by simp [L.aligned i p hp]) (repairs r (L.row i) (h i))
  choose rep hr using sur
  have inj : Function.Injective rep := fun x y e => (hr x).symm.trans ((congrArg L.row e).trans (hr y))
  let extra := (Finset.univ.image rep)ᶜ
  have small : extra.card ≤ 2 := by
    simp only [extra,Finset.card_compl,Finset.card_image_of_injective _ inj,Finset.card_univ,
      Fintype.card_fin]
    omega
  have outside {i : Fin m} (h : i ≠ rep (L.row i)) : i ∈ extra := by
    apply Finset.mem_compl.mpr
    rintro hi
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hi
    exact h (by rw [hr])
  have thin (k : Wire) : ∃ j, ∀ i, L.row i = link k j → i = rep (link k j) := by
    by_contra! many
    choose a ha hn using many
    have ai : Function.Injective a := fun x y e =>
      (linkEq _ _ _ _ ((ha x).symm.trans ((congrArg L.row e).trans (ha y)))).2
    have sub : Finset.univ.image a ⊆ extra := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact outside (by simpa only [ha] using hn j)
    have count := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ ai] at count
    change 3 ≤ extra.card at count
    omega
  choose cut unique using thin
  refine ⟨cut,fun k => rep (link k (cut k)),fun _ => hr _,unique,?_⟩
  intro t
  have sub : fibre L t ⊆ insert (rep (tip t)) extra := by
    intro i hi
    have e : L.row i = tip t := (Finset.mem_filter.mp hi).2
    by_cases h : i = rep (tip t)
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert_of_mem (outside (by rwa [e]))
  have := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  omega

private theorem contract {m : ℕ} (F : Finset (Fin m)) (l r : Fin m → Fin m)
    (tag : Fin m → Wire × Bool) (same : ∀ i ∈ F, tag (l i) = tag (r i)) :
    ∃ z : Fin m → Fin m, (∀ x, tag (z x) = tag x) ∧
      (∀ i ∈ F, z (l i) = z (r i)) ∧
      (∀ a : Fin m → Bool, (∀ i ∈ F, a (l i) = a (r i)) → ∀ x, a (z x) = a x) ∧
      m ≤ (Finset.univ.image z).card + F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨id,fun _ => rfl,by simp,fun _ _ _ => rfl,by simp⟩
  | @insert i F hi ih =>
    obtain ⟨z,ht,he,hA,hc⟩ := ih (fun j hj => same j (Finset.mem_insert_of_mem hj))
    let fix (x : Fin m) := if x = z (r i) then z (l i) else x
    refine ⟨fix ∘ z,?_,?_,?_,?_⟩
    · intro x
      have pair := same i (Finset.mem_insert_self ..)
      simp only [Function.comp_apply,fix]
      split <;> grind
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simp [fix]
      · exact congrArg fix (he j h)
    · intro a h x
      have hh := hA a (fun j hj => h j (Finset.mem_insert_of_mem hj))
      have pair := h i (Finset.mem_insert_self ..)
      simp only [Function.comp_apply,fix]
      split <;> grind
    · have sub : Finset.univ.image z ⊆ insert (z (r i)) (Finset.univ.image (fix ∘ z)) := by
        intro x hx
        obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
        by_cases e : z y = z (r i)
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,by simp [fix,e]⟩)
      have := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
      rw [Finset.card_insert_of_notMem hi]
      omega

private structure Frame {m} (L : Lift m) where
  cut : Wire → Wire
  bridge : Wire → Fin m
  F : Finset (Fin m)
  ordinary : ∀ i ∈ F, ∃ k j, L.row i = link k j ∧ j ≠ cut k
  crossing : ∀ k, L.row (bridge k) = link k (cut k)
  covers : ∀ i, i ∈ F ∨ (∃ k, i = bridge k) ∨ ∃ t, L.row i = tip t
  z : Fin m → Fin m
  tag : Fin m → Wire × Bool
  joined : ∀ i ∈ F, z (L.node i 0) = z (L.node i 1)
  factors : ∀ a : Fin m → Bool, (∀ i ∈ F, a (L.node i 0) = a (L.node i 1)) → ∀ x, a (z x) = a x
  count : m ≤ (Finset.univ.image z).card + F.card
  ends : ∀ k (b : Bool), tag (z (L.node (bridge k) (if b then 1 else 0))) = (k,b)
  tips : ∀ i t, L.row i = tip t → ∀ k : Wire, tag (z (L.node i k.val)) = (k,side t k)

private def anchor {m} {L : Lift m} (G : Frame L) (k : Wire) (b : Bool) :=
  G.z (L.node (G.bridge k) (if b then 1 else 0))

private theorem makeFrame {m} (L : Lift m) (cut : Wire → Wire) (bridge : Wire → Fin m)
    (br : ∀ k, L.row (bridge k) = link k (cut k))
    (unique : ∀ k i, L.row i = link k (cut k) → i = bridge k) : Nonempty (Frame L) := by
  classical
  let F := Finset.univ.filter (fun i => ∃ k j, L.row i = link k j ∧ j ≠ cut k)
  let grp (x : Fin m) : Wire := ⟨(L.label x).val / 4, by have := (L.label x).isLt; omega⟩
  let tag (x : Fin m) := (grp x, decide ((cut (grp x)).val < (L.label x).val % 4))
  have tags (i k j) (e : L.row i = link k j) :
      tag (L.node i 0) = (k,decide ((cut k).val < j.val)) ∧
      tag (L.node i 1) = (k,decide ((cut k).val < j.val+1)) := by
    have h0 := L.aligned i 0 (by rw [e,linkWidth]; decide)
    have h1 := L.aligned i 1 (by rw [e,linkWidth]; decide)
    rw [e,(linkVars k j).1] at h0
    rw [e,(linkVars k j).2] at h1
    have g0 : grp (L.node i 0) = k := Fin.ext (by change (L.label _).val / 4 = _; rw [h0]; omega)
    have g1 : grp (L.node i 1) = k := Fin.ext (by change (L.label _).val / 4 = _; rw [h1]; omega)
    have rem0 : (4*k.val+j.val) % 4 = j.val := by omega
    have rem1 : (4*k.val+j.val+1) % 4 = j.val+1 := by omega
    simp [tag,g0,g1,h0,h1,rem0,rem1]
  have agree (i) (hi : i ∈ F) : tag (L.node i 0) = tag (L.node i 1) := by
    obtain ⟨k,j,e,ne⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨h0,h1⟩ := tags i k j e
    have n : j.val ≠ (cut k).val := fun h => ne (Fin.ext h)
    have iff' : (cut k).val < j.val ↔ (cut k).val < j.val+1 := by omega
    simp only [h0,h1,iff']
  obtain ⟨z,zt,zj,za,zc⟩ := contract F _ _ tag agree
  refine ⟨⟨cut,bridge,F,fun _ hi => (Finset.mem_filter.mp hi).2,br,?_,z,tag,zj,za,zc,?_,?_⟩⟩
  · intro i
    rcases rowCases (L.row i) with ⟨k,j,e⟩ | ht
    · by_cases eq : j = cut k
      · exact Or.inr (Or.inl ⟨k,unique k i (eq ▸ e)⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,j,e,eq⟩)
    · exact Or.inr (Or.inr ht)
  · intro k b
    obtain ⟨h0,h1⟩ := tags (bridge k) k (cut k) (br k)
    cases b <;> simp [zt,h0,h1]
  · intro i t e k
    have lab := L.aligned i k.val (by rw [e,tipWidth]; exact k.isLt)
    rw [e,tipVar] at lab
    have group : grp (L.node i k.val) = k := Fin.ext (by
      change (L.label _).val / 4 = _
      rw [lab]; split <;> omega)
    rw [zt]
    change (grp _, decide ((cut (grp _)).val < (L.label _).val % 4)) = _
    rw [group,lab]
    cases side t k <;> simp [Nat.add_mod,(cut k).isLt]

private theorem pinned {m : ℕ} (S : Finset (Fin m)) (slot : Fin m → Wire)
    (a : Wire → Fin m) (u : Fin m → Wire → Fin m) (ha : ∀ k, slot (a k) = k)
    (hu : ∀ i ∈ S, ∀ k, slot (u i k) = k) (small : S.card ≤ 3)
    (blocked : ∀ D : Fin m → Bool, (∀ k, D (a k) = false) →
      ∃ i ∈ S, ∀ p q, D (u i p) = D (u i q)) : ∃ i ∈ S, ∀ k, u i k = a k := by
  classical
  by_contra none
  have np (i) (hi : i ∈ S) := fun (h : ∀ k, u i k = a k) => none ⟨i,hi,h⟩
  let free (x : Fin m) := decide (x ≠ a (slot x))
  have fa (k) : free (a k) = false := by simp [free,ha]
  have fu (i) (hi : i ∈ S) (k) : free (u i k) = decide (u i k ≠ a k) := by simp [free,hu i hi]
  obtain ⟨b,hb,monoB⟩ := blocked free fa
  have fb (k) : u b k ≠ a k := by
    intro e
    exact np b hb (fun j => by simpa [fu b hb,e,fa] using monoB j k)
  have single (k : Wire) : ∃ i ∈ S, u i k ≠ a k ∧ ∀ l, l ≠ k → u i l = a l := by
    let D (x : Fin m) := free x && decide (slot x ≠ k)
    obtain ⟨i,hi,h⟩ := blocked D (by simp [D,fa])
    have rests (l) (hl : l ≠ k) : u i l = a l := by
      simpa [D,fu i hi,hu i hi,hl] using h l k
    exact ⟨i,hi,fun eq => np i hi (fun l => by
      by_cases e : l = k
      · simpa [e] using eq
      · exact rests l e),rests⟩
  choose j hj miss fixed using single
  have inj : Function.Injective j := by
    intro k l e; by_contra ne; exact miss k (e ▸ fixed l k ne)
  have nb : b ∉ Finset.univ.image j := by
    intro h
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp h
    have other : ∀ k : Wire, ∃ l, l ≠ k := by decide
    obtain ⟨l,ne⟩ := other k
    exact fb l (e ▸ fixed k l ne)
  have sub : insert b (Finset.univ.image j) ⊆ S :=
    Finset.insert_subset hb (Finset.image_subset_iff.mpr (fun k _ => hj k))
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem nb,Finset.card_image_of_injective _ inj] at count
  change 3 + 1 ≤ S.card at count
  omega

private theorem pinTips {m} {L : Lift m} (G : Frame L) (few : ∀ t, (fibre L t).card ≤ 3)
    (r : EndRow) : ∃ i, L.row i = tip r ∧ ∀ k : Wire, G.z (L.node i k.val) = anchor G k (side r k) := by
  classical
  let U (i : Fin m) (k : Wire) := G.z (L.node i k.val)
  have tagA (k b) : G.tag (anchor G k b) = (k,b) := G.ends k b
  have tagU (i t) (e : L.row i = tip t) (k) : G.tag (U i k) = (k,side t k) := G.tips i t e k
  suffices pin : ∃ i ∈ fibre L r, ∀ k, U i k = anchor G k (side r k) by
    obtain ⟨i,hi,h⟩ := pin; exact ⟨i,(Finset.mem_filter.mp hi).2,h⟩
  apply pinned (fibre L r) (fun x => (G.tag x).1) _ U
    (fun k => congrArg Prod.fst (tagA k _))
    (fun i hi k => congrArg Prod.fst (tagU i r (Finset.mem_filter.mp hi).2 k)) (few r)
  intro D hd
  by_contra! no
  let val (x : Fin m) := pol r (G.tag x).1 ^^
    (if (G.tag x).2 = side r (G.tag x).1 then D x else false)
  let A (x : Fin m) := val (G.z x)
  apply L.bad A
  intro i
  rcases G.covers i with hi | ⟨k,rfl⟩ | ⟨s,e⟩
  · obtain ⟨k,j,e,_⟩ := G.ordinary i hi
    rw [e,linkGood]
    exact congrArg val (G.joined i hi)
  · rw [G.crossing,linkGood]
    change val (anchor G k false) = val (anchor G k true)
    have fixed := hd k
    cases h : side r k <;> rw [h] at fixed <;> simp [val,tagA,h,fixed]
  · rw [e,tipGood]
    have av (k : Wire) : (A ∘ L.node i) k.val =
        (pol r k ^^ (if side s k = side r k then D (U i k) else false)) := by
      change val (U i k) = _
      simp [val,tagU i s e]
    by_cases he : s = r
    · subst s
      obtain ⟨p,q,ne⟩ := no i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
      have cancel (b c : Bool) : ((b ^^ c) != b) = c := by cases b <;> cases c <;> rfl
      exact ⟨p,q,by simpa only [av,ite_true,cancel] using ne⟩
    · apply otherTips r s he (fun k => (A ∘ L.node i) k.val)
      intro k hk
      rw [av k,ite_eq_right hk,Bool.xor_false]

private theorem twoPositions (p : ℕ) (hp : p < 2) : p = 0 ∨ p = 1 := by omega

set_option maxHeartbeats 600000 in
private theorem obstruction {m} (L : Lift m) (bound : m ≤ 15) : False := by
  classical
  obtain ⟨cut,bridge,br,unique,few⟩ := sparse L bound
  obtain ⟨G⟩ := makeFrame L cut bridge br unique
  choose pick rowPick pin using pinTips G few
  let special : Wire ⊕ EndRow → Fin m := Sum.elim G.bridge pick
  have inj : Function.Injective special := by
    rintro (k|t) (l|s) h
    · have e := (G.crossing k).symm.trans ((congrArg L.row h).trans (G.crossing l))
      exact congrArg Sum.inl (linkEq _ _ _ _ e).1
    · exact False.elim (apart _ _ _ ((G.crossing k).symm.trans ((congrArg L.row h).trans (rowPick s))))
    · exact False.elim (apart _ _ _ ((G.crossing l).symm.trans ((congrArg L.row h.symm).trans (rowPick t))))
    · exact congrArg Sum.inr (tipEq ((rowPick t).symm.trans ((congrArg L.row h).trans (rowPick s))))
  have sub : Finset.univ.image special ⊆ G.Fᶜ := by
    intro i hi
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_compl.mpr
    intro hf
    obtain ⟨k,j,e,ne⟩ := G.ordinary _ hf
    cases s with
    | inl l =>
      obtain ⟨rfl,h⟩ := linkEq _ _ _ _ (e.symm.trans (G.crossing l))
      exact ne h
    | inr t => exact apart _ _ _ (e.symm.trans (rowPick t))
  have seven := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_sum] at seven
  change 3 + 4 ≤ G.Fᶜ.card at seven
  let pins := Finset.univ.image (fun v : Wire × Bool => anchor G v.1 v.2)
  have mem (k b) : anchor G k b ∈ pins := Finset.mem_image.mpr ⟨(k,b),Finset.mem_univ _,rfl⟩
  have six : pins.card ≤ 6 := Finset.card_image_le.trans (by decide)
  have missed : ¬ Finset.univ.image G.z ⊆ pins := by
    intro h
    have h1 := Finset.card_le_card h
    have h2 := Finset.card_compl_add_card G.F
    rw [Fintype.card_fin] at h2
    have h3 := G.count
    omega
  obtain ⟨y,hy,off⟩ := Finset.not_subset.mp missed
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i,p,hp,hx⟩ := L.occurs x
  obtain ⟨A,hA⟩ := L.minimal i
  let B (v : Fin m) := if G.z v ∈ pins then A v else false
  have keep (j) (h : ∀ q < width (L.row j), G.z (L.node j q) ∈ pins) :
      good (L.row j) (B ∘ L.node j) := by
    have ne : j ≠ i := by
      rintro rfl
      exact off (hx ▸ h p hp)
    exact congrGood (fun q hq => by simp [B,h q hq]) (hA j ne)
  have same (j) (hj : j ∈ G.F) : B (L.node j 0) = B (L.node j 1) := by
    obtain ⟨k,l,e,_⟩ := G.ordinary j hj
    have z := G.joined j hj
    by_cases h : G.z (L.node j 0) ∈ pins
    · have h1 : G.z (L.node j 1) ∈ pins := z ▸ h
      have goodJ := keep j (fun q hq => by
        rw [e,linkWidth] at hq
        rcases twoPositions q hq with rfl|rfl <;> assumption)
      rw [e,linkGood] at goodJ
      exact goodJ
    · have h1 : G.z (L.node j 1) ∉ pins := z ▸ h
      simp only [B,ite_eq_right h,ite_eq_right h1]
  have factor := G.factors B same
  have ends (k) : B (anchor G k false) = B (anchor G k true) := by
    change B (G.z (L.node _ 0)) = B (G.z (L.node _ 1))
    rw [factor,factor]
    have h := keep (G.bridge k) (fun q hq => by
      rw [G.crossing,linkWidth] at hq
      rcases twoPositions q hq with rfl|rfl
      · exact mem k false
      · exact mem k true)
    rw [G.crossing,linkGood] at h
    exact h
  obtain ⟨t,ht⟩ := mono (fun k => B (anchor G k false))
  have h := keep (pick t) (fun q hq => by
    rw [rowPick,tipWidth] at hq
    rw [pin t ⟨q,hq⟩]
    exact mem ..)
  rw [rowPick,tipGood] at h
  obtain ⟨a,b,ne⟩ := h
  have val (k : Wire) : (B ∘ L.node (pick t)) k.val = B (anchor G k false) := by
    change B (L.node (pick t) k.val) = _
    rw [← factor (L.node (pick t) k.val),pin]
    cases side t k
    · rfl
    · exact (ends k).symm
  exact ne (by rw [val,val]; exact ht a b)

private def raw (C : List (List ℕ)) (A : ℕ → Bool) (i : ℕ) :=
  ∃ p < (C.getD i []).length, ∃ q < (C.getD i []).length,
    (A ((C.getD i []).getD p 0 / 2) != ((C.getD i []).getD p 0 % 2 == 1)) ≠
    (A ((C.getD i []).getD q 0 / 2) != ((C.getD i []).getD q 0 % 2 == 1))

private def img (f : ℕ → ℕ) (l : ℕ) := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem signImg (f l) : (img f l % 2 == 1) = ((f (l / 2) % 2 == 1) != (l % 2 == 1)) := by
  unfold img
  rcases Nat.mod_two_eq_zero_or_one (f (l/2)) with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one l with e|e <;> simp [Nat.add_mod,h,e]

private theorem noFold (C : List (List ℕ)) (f : ℕ → ℕ)
    (bounds : ∀ i < C.length, ∀ p < (C.getD i []).length, (C.getD i []).getD p 0 / 2 < C.length)
    (occ : ∀ x < C.length, ∃ i < C.length, ∃ p < (C.getD i []).length, (C.getD i []).getD p 0 / 2 = x)
    (bad : ¬ ∃ A, ∀ i < C.length, raw C A i)
    (mini : ∀ i < C.length, ∃ A, ∀ j < C.length, j ≠ i → raw C A j)
    (maps : ∀ i < C.length, ∃ j < base.length, (C.getD i []).map (img f) = base.getD j [])
    (bound : C.length ≤ 15) : False := by
  classical
  let I := Fin C.length
  have sel (i : I) : ∃ r : Row, (C.getD i.val []).map (img f) = base.getD r.val [] := by
    obtain ⟨j,hj,e⟩ := maps _ i.isLt
    exact ⟨⟨j,hj⟩,e⟩
  choose g hg using sel
  let l (i : I) (p : ℕ) := (C.getD i.val []).getD p 0
  have len (i : I) : (C.getD i.val []).length = width (g i) := by
    simpa only [List.length_map,width] using congrArg List.length (hg i)
  have code (i : I) (p : ℕ) (hp : p < width (g i)) : img f (l i p) = lit (g i) p := by
    have hs : p < (C.getD i.val []).length := (len i).symm ▸ hp
    have ht : p < (base.getD (g i).val []).length := hp
    have e := congrArg (fun row : List ℕ => row[p]?) (hg i)
    change ((C.getD i.val []).map (img f))[p]? = (base.getD (g i).val [])[p]? at e
    rw [List.getElem?_map,List.getElem?_eq_getElem hs,List.getElem?_eq_getElem ht] at e
    simpa only [l,lit,List.getD_eq_getElem _ _ hs,List.getD_eq_getElem _ _ ht] using Option.some.inj e
  let u (i : I) (p : ℕ) : I := if h : l i p / 2 < C.length then ⟨_,h⟩ else i
  have uv (i : I) (p) (hp : p < width (g i)) : (u i p).val = l i p / 2 := by
    have h := bounds i.val i.isLt p ((len i).symm ▸ hp)
    exact congrArg Fin.val (dite_eq_left h)
  have hits (x : I) : ∃ i p, p < width (g i) ∧ u i p = x := by
    obtain ⟨j,hj,p,hp,e⟩ := occ _ x.isLt
    let i : I := ⟨j,hj⟩
    have ht : p < width (g i) := len i ▸ hp
    exact ⟨i,p,ht,Fin.ext ((uv i p ht).trans e)⟩
  have lab (i : I) (p) (hp : p < width (g i)) : f (u i p).val / 2 = var (g i) p := by
    have h (d : ℕ) : img f d / 2 = f (d/2)/2 := by unfold img; omega
    rw [uv i p hp,← h,var,code i p hp]
  let label (x : I) : Fin 12 := ⟨f x.val / 2,by
    obtain ⟨i,p,hp,e⟩ := hits x
    rw [← e,lab i p hp]
    exact ((shape _).2 p hp).1⟩
  have equiv (i : I) (a : I → Bool) (b : ℕ → Bool)
      (eq : ∀ x : I, a x = (b x.val != (f x.val % 2 == 1))) :
      raw C b i.val ↔ good (g i) (a ∘ u i) := by
    have v (p) (hp : p < width (g i)) :
        ((a ∘ u i) p != sign (g i) p) = (b (l i p / 2) != (l i p % 2 == 1)) := by
      simp only [Function.comp_apply,eq,uv i p hp,sign,← code i p hp,signImg]
      generalize b (l i p / 2) = x
      generalize (f (l i p / 2) % 2 == 1) = y
      generalize (l i p % 2 == 1) = z
      cases x <;> cases y <;> cases z <;> rfl
    unfold raw good
    rw [len i]
    constructor <;> rintro ⟨p,hp,q,hq,ne⟩
    · exact ⟨p,hp,q,hq,by rwa [v p hp,v q hq]⟩
    · exact ⟨p,hp,q,hq,by rwa [v p hp,v q hq] at ne⟩
  apply obstruction (m := C.length) _ bound
  refine ⟨g,u,label,lab,hits,?_,?_⟩
  · intro a h
    let b (j : ℕ) := if hj : j < C.length then a ⟨j,hj⟩ != (f j % 2 == 1) else false
    have eq (x : I) : a x = (b x.val != (f x.val % 2 == 1)) := by simp [b,x.isLt]
    exact bad ⟨b,fun j hj => (equiv ⟨j,hj⟩ a b eq).2 (h ⟨j,hj⟩)⟩
  · intro i
    obtain ⟨b,h⟩ := mini _ i.isLt
    exact ⟨_,fun j ne => (equiv j (fun x => b x.val != (f x.val % 2 == 1)) b (fun _ => rfl)).1
      (h _ j.isLt (fun e => ne (Fin.ext e)))⟩

end PEqualNP.Outside.L_lib_25833

open PEqualNP.Outside.L_lib_25833 in
theorem PEqualNP.Outside.L_lib_25833 : ¬ (∀ (Cl : List (List ℕ)) (n : ℕ),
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
  (∀ c : ℕ, c < Cl.length → (((Cl.getD c []).length = 2 ∨ (Cl.getD c []).length = 3) ∧
     (∀ p : ℕ, p < (Cl.getD c []).length → ((Cl.getD c []).getD p 0 / 2 < n ∧
        (∀ q : ℕ, q < p → (Cl.getD c []).getD q 0 / 2 ≠ (Cl.getD c []).getD p 0 / 2))))) →
  (∀ v : ℕ, v < n → ∃ c : ℕ, c < Cl.length ∧ ∃ p : ℕ, p < (Cl.getD c []).length ∧ (Cl.getD c []).getD p 0 / 2 = v) →
  bad Cl → minl Cl → Cl.length = n + 1 →
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ Cl.length + 2) := by
  intro all
  obtain ⟨C,f,⟨⟨bounds,occ⟩,bad,mini,maps⟩,size⟩ := all base 12
    (fun i hi => shape ⟨i,hi⟩) used
    (fun ⟨a,h⟩ => baseBad a (fun i => h i.val i.isLt))
    (fun i hi => ⟨(repair ⟨i,hi⟩).testBit,fun j hj ne =>
      repairs ⟨i,hi⟩ ⟨j,hj⟩ (fun e => ne (congrArg Fin.val e))⟩) rfl
  exact noFold C f bounds occ bad mini maps size
