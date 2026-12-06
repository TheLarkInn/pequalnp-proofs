import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite

namespace PEqualNP.Outside.L_clb_715

open Finset Relation

variable {V : Type}

def Match (D : V → V → Prop) := ∃ π : Equiv.Perm V, ∀ u, D u (π u)

def Cut (D : V → V → Prop) (t : V) (S : V → Prop) :=
  S t ∧ ∀ u v, S u → D u v → S v ∧ v ≠ t

theorem obstruction [Fintype V] {D : V → V → Prop} {t : V} (diag : ∀ u, u ≠ t → D u u) :
    ¬ Match D ↔ ∃ S, Cut D t S := by
  classical
  constructor
  · intro h
    let n u := univ.filter (D u)
    have fail : ¬ ∀ s : Finset V, s.card ≤ (s.biUnion n).card := by
      intro hall
      obtain ⟨f, hf, hd⟩ := (all_card_le_biUnion_card_iff_existsInjective' n).mp hall
      exact h ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf),
        fun u => (mem_filter.mp (hd u)).2⟩
    push Not at fail
    obtain ⟨s, hs⟩ := fail
    have sub : s.erase t ⊆ s.biUnion n := by
      intro u hu
      obtain ⟨hne, hm⟩ := mem_erase.mp hu
      exact mem_biUnion.mpr ⟨u, hm, mem_filter.mpr ⟨mem_univ _, diag _ hne⟩⟩
    have c := card_le_card sub
    have ht : t ∈ s := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at c
      omega
    rw [card_erase_of_mem ht] at c
    have eqn : s.erase t = s.biUnion n := eq_of_subset_of_card_le sub (by
      rw [card_erase_of_mem ht]; omega)
    refine ⟨(· ∈ s), ht, fun u v hu huv => ?_⟩
    have hv : v ∈ s.biUnion n := mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨mem_univ _, huv⟩⟩
    rw [← eqn, mem_erase] at hv
    exact hv.symm
  · rintro ⟨S, ht, hc⟩ ⟨π, hp⟩
    let s := univ.filter S
    have hm : t ∈ s := mem_filter.mpr ⟨mem_univ _, ht⟩
    have sub : s.image π ⊆ s.erase t := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
      obtain ⟨hs, hn⟩ := hc _ _ (mem_filter.mp hu).2 (hp u)
      exact mem_erase.mpr ⟨hn, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
    have c := card_le_card sub
    rw [card_image_of_injective _ π.injective, card_erase_of_mem hm] at c
    have := card_pos.mpr ⟨_, hm⟩
    omega

variable {D : V → V → Prop} {t a b : V} {S : V → Prop}

theorem closed (h : Cut D t S) (ha : S a) (p : ReflTransGen D a b) : S b := by
  induction p with
  | refl => exact ha
  | tail _ e ih => exact (h.2 _ _ ih e).1

theorem back (h : Cut D t S) (ha : S a) (p : ReflTransGen D a t) : a = t := by
  rcases p.cases_tail with eq | ⟨u, pu, e⟩
  · exact eq.symm
  · exact False.elim ((h.2 _ _ (closed h ha pu) e).2 rfl)

theorem bridge (h : Cut D t S) (p : ReflTransGen D t a) (e : D a b)
    (q : ReflTransGen D b t) : False := by
  obtain ⟨hb, hn⟩ := h.2 _ _ (closed h h.1 p) e
  exact hn (back h hb q)

theorem repair [Fintype V] (diag : ∀ u, u ≠ t → D u u) (hn : ¬ Match D) (a b : V) :
    Match (fun u v => D u v ∨ u = a ∧ v = b) ↔
      ReflTransGen D t a ∧ ReflTransGen D b t := by
  classical
  obtain ⟨S, hc⟩ := (obstruction diag).mp hn
  let E u v := D u v ∨ u = a ∧ v = b
  have obs := obstruction (D := E) (t := t) (fun u hu => Or.inl (diag u hu))
  constructor
  · intro hm
    have nocut := fun (P : V → Prop) (hp : Cut E t P) => obs.mpr ⟨P, hp⟩ hm
    constructor
    · by_contra na
      apply nocut (ReflTransGen D t)
      refine ⟨.refl, ?_⟩
      rintro u v hu (e | ⟨rfl, rfl⟩)
      · exact ⟨hu.tail e, fun eq => bridge hc hu e (eq ▸ ReflTransGen.refl)⟩
      · exact (na hu).elim
    · by_contra nb
      apply nocut (fun v => v = t ∨ ¬ ReflTransGen D v t)
      refine ⟨Or.inl rfl, ?_⟩
      rintro u v hu (e | ⟨rfl, rfl⟩)
      · have nv : ¬ ReflTransGen D v t := by
          intro q
          rcases hu with rfl | hu
          · exact bridge hc .refl e q
          · exact hu (q.head e)
        exact ⟨Or.inr nv, fun eq => nv (eq ▸ ReflTransGen.refl)⟩
      · exact ⟨Or.inr nb, fun eq => nb (eq ▸ ReflTransGen.refl)⟩
  · rintro ⟨p, q⟩
    by_contra ne
    obtain ⟨P, hp⟩ := obs.mp ne
    have liftD : ∀ u v, D u v → E u v := fun _ _ => Or.inl
    exact bridge hp (ReflTransGen.mono liftD _ _ p) (Or.inr ⟨rfl, rfl⟩)
      (ReflTransGen.mono liftD _ _ q)

abbrev Edge (z : Finset (V × V)) (σ : Equiv.Perm V) (u v : V) := (u, σ v) ∈ z

abbrev Perfect (z : Finset (V × V)) := Match (fun u v => (u, v) ∈ z)

theorem coords (z : Finset (V × V)) (σ : Equiv.Perm V) :
    Match (Edge z σ) ↔ Perfect z := by
  constructor
  · rintro ⟨π, hp⟩
    exact ⟨π.trans σ, hp⟩
  · rintro ⟨π, hp⟩
    exact ⟨π.trans σ.symm, fun u => by simpa [Edge] using hp u⟩

variable [DecidableEq V] {x y : Finset (V × V)} {j : V}

theorem missing (hd : x \ y = {(t,j)}) {e : V × V} (hx : e ∈ x) (hy : e ∉ y) :
    e = (t,j) := by
  have hm := mem_sdiff.mpr ⟨hx, hy⟩
  rwa [hd, mem_singleton] at hm

theorem fixed {σ : Equiv.Perm V} (hx : ∀ u, (u, σ u) ∈ x)
    (hy : ¬ Perfect y) (hd : x \ y = {(t,j)}) :
    σ t = j ∧ ∀ u, u ≠ t → Edge y σ u u := by
  classical
  have hn : ¬ ∀ u, (u, σ u) ∈ y := fun h => hy ⟨σ, h⟩
  push Not at hn
  obtain ⟨u, hu⟩ := hn
  obtain ⟨rfl, eq⟩ := Prod.mk.inj (missing hd (hx u) hu)
  refine ⟨eq, fun v hv => ?_⟩
  by_contra hn
  exact hv (Prod.mk.inj (missing hd (hx v) hn)).1

theorem fixEdge [Fintype V] (σ : Equiv.Perm V) (diag : ∀ u, u ≠ t → Edge y σ u u)
    (hy : ¬ Perfect y) (a b : V) :
    Perfect (insert (a, σ b) y) ↔
      ReflTransGen (Edge y σ) t a ∧ ReflTransGen (Edge y σ) b t := by
  rw [← coords _ σ]
  have eqn : Edge (insert (a, σ b) y) σ =
      (fun u v => Edge y σ u v ∨ u = a ∧ v = b) := by
    funext u v
    simp [Edge, or_comm]
  rw [eqn]
  exact repair diag (fun h => hy ((coords y σ).mp h)) a b

theorem seeds (σ : Equiv.Perm V) {A B : Finset V}
    (ha : ∀ u, u ∈ A ↔ ReflTransGen (Edge y σ) t u)
    (hb : ∀ u, σ u ∈ B ↔ ReflTransGen (Edge y σ) u t)
    {S : V → Prop} (hc : Cut (Edge y σ) t S) :
    ∃ R Q : Finset V, R ⊆ A ∧ (∀ q ∈ Q, σ q ∈ B) ∧ t ∈ R ∧ t ∈ Q ∧
      R.card + Q.card ≤ (y \ x).card + 2 ∧
      (∀ a ∈ A, ∃ r ∈ R, ReflTransGen (Edge x σ) r a) ∧
      ∀ w, σ w ∈ B → ∃ q ∈ Q, ReflTransGen (Edge x σ) w q := by
  classical
  let L := (y \ x).filter (fun e => e.1 ∈ A)
  let K := (y \ x).filter (fun e => e.2 ∈ B)
  let R := insert t (L.image (fun e => σ.symm e.2))
  let Q := insert t (K.image Prod.fst)
  have dis : Disjoint L K := by
    apply disjoint_left.mpr
    rintro ⟨u,v⟩ hl hk
    obtain ⟨he, hu⟩ := mem_filter.mp hl
    have e : Edge y σ u (σ.symm v) := by simpa [Edge] using (mem_sdiff.mp he).1
    have hv := (mem_filter.mp hk).2
    exact bridge hc ((ha u).mp hu) e ((hb _).mp (by simpa using hv))
  have tr : t ∈ R := mem_insert_self _ _
  have tq : t ∈ Q := mem_insert_self _ _
  refine ⟨R, Q, ?_, ?_, tr, tq, ?_, ?_, ?_⟩
  · intro r hr
    rcases mem_insert.mp hr with rfl | hr
    · exact (ha _).mpr .refl
    obtain ⟨⟨u,v⟩, he, rfl⟩ := mem_image.mp hr
    obtain ⟨he, hu⟩ := mem_filter.mp he
    apply (ha _).mpr
    exact ((ha u).mp hu).tail (by simpa [Edge] using (mem_sdiff.mp he).1)
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact (hb _).mpr .refl
    obtain ⟨⟨u,v⟩, he, rfl⟩ := mem_image.mp hq
    obtain ⟨he, hv⟩ := mem_filter.mp he
    apply (hb u).mpr
    exact ((hb (σ.symm v)).mp (by simpa using hv)).head
      (by simpa [Edge] using (mem_sdiff.mp he).1)
  · have sub : L ∪ K ⊆ y \ x := union_subset (filter_subset _ _) (filter_subset _ _)
    have bound := card_le_card sub
    rw [card_union_of_disjoint dis] at bound
    have cr := card_insert_le t (L.image (fun e => σ.symm e.2))
    have cq := card_insert_le t (K.image Prod.fst)
    have lr := card_image_le (s := L) (f := fun e => σ.symm e.2)
    have kq := card_image_le (s := K) (f := Prod.fst)
    dsimp only [R,Q]
    omega
  · intro a h
    have p := (ha a).mp h
    clear h
    induction p with
    | refl => exact ⟨_, tr, .refl⟩
    | @tail u v p e ih =>
      by_cases hx : (u, σ v) ∈ x
      · obtain ⟨r, hr, pr⟩ := ih
        exact ⟨r, hr, pr.tail hx⟩
      · have he : (u, σ v) ∈ L := mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,hx⟩, (ha _).mpr p⟩
        exact ⟨v, mem_insert_of_mem (mem_image.mpr ⟨_, he, σ.symm_apply_apply v⟩), .refl⟩
  · intro w h
    have p := (hb w).mp h
    clear h
    induction p using ReflTransGen.head_induction_on with
    | refl => exact ⟨_, tq, .refl⟩
    | @head u v e p ih =>
      by_cases hx : (u, σ v) ∈ x
      · obtain ⟨q, hq, pq⟩ := ih
        exact ⟨q, hq, pq.head hx⟩
      · have he : (u, σ v) ∈ K := mem_filter.mpr ⟨mem_sdiff.mpr ⟨e,hx⟩, (hb _).mpr p⟩
        exact ⟨u, mem_insert_of_mem (mem_image.mpr ⟨_, he, rfl⟩), .refl⟩

end PEqualNP.Outside.L_clb_715

open PEqualNP.Outside.L_clb_715 Finset Relation

theorem PEqualNP.Outside.L_clb_715 : (∀ (m g : ℕ) (x y : Finset (Fin m × Fin m)) (i : Fin m × Fin m),
  (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ x) →
  ¬ (∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ y) →
  x \ y = {i} → (y \ x).card = g + 1 →
  ∃ A B : Finset (Fin m),
    (∀ e : Fin m × Fin m, e ∉ y →
      ((∃ σ : Equiv.Perm (Fin m), ∀ k : Fin m, (k, σ k) ∈ insert e y) ↔ (e.1 ∈ A ∧ e.2 ∈ B))) ∧
    (∀ e ∈ y, ¬ (e.1 ∈ A ∧ e.2 ∈ B)) ∧
    (∀ e ∈ x, e.1 ∈ A → e.2 ∈ B → e = i) ∧
    ∀ σ : Equiv.Perm (Fin m), (∀ k : Fin m, (k, σ k) ∈ x) →
      σ i.1 = i.2 ∧
      (∀ a ∈ A, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) a i.1 → a = i.1) ∧
      ∃ R Q : Finset (Fin m), R ⊆ A ∧ (∀ q ∈ Q, σ q ∈ B) ∧ i.1 ∈ R ∧ i.1 ∈ Q ∧
        R.card + Q.card ≤ g + 3 ∧
        (∀ a ∈ A, ∃ r ∈ R, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) r a) ∧
        ∀ w : Fin m, σ w ∈ B → ∃ q ∈ Q, Relation.ReflTransGen (fun u v : Fin m => (u, σ v) ∈ x) w q) := by
  classical
  intro m g x y ⟨t,j⟩ hp hy hd hg
  let A := univ.filter (fun u => Perfect (insert (u,j) y))
  let B := univ.filter (fun v => Perfect (insert (t,v) y))
  have spec (σ : Equiv.Perm (Fin m)) (hx : ∀ u, (u, σ u) ∈ x) :
      (∀ u, u ∈ A ↔ ReflTransGen (Edge y σ) t u) ∧
      (∀ u, σ u ∈ B ↔ ReflTransGen (Edge y σ) u t) := by
    obtain ⟨eq, dg⟩ := fixed hx hy hd
    have rootPath : ReflTransGen (Edge y σ) t t := .refl
    constructor <;> intro u
    · simpa [A, ← eq, rootPath] using fixEdge σ dg hy u t
    · simpa [B, rootPath] using fixEdge σ dg hy t u
  obtain ⟨π, hπ⟩ := hp
  obtain ⟨_, dg⟩ := fixed hπ hy hd
  obtain ⟨ha, hb⟩ := spec π hπ
  have rect (u v : Fin m) : Perfect (insert (u,v) y) ↔ u ∈ A ∧ v ∈ B := by
    simpa [ha, ← hb] using fixEdge π dg hy u (π.symm v)
  have avoid : ∀ e ∈ y, ¬ (e.1 ∈ A ∧ e.2 ∈ B) := by
    rintro ⟨u,v⟩ he h
    have hfix := (rect u v).mpr h
    rw [insert_eq_of_mem he] at hfix
    exact hy hfix
  refine ⟨A,B, fun e _ => rect e.1 e.2, avoid, fun e he ha' hb' =>
    missing hd he (fun h => avoid e h ⟨ha',hb'⟩), ?_⟩
  intro σ hx
  obtain ⟨eq, dg⟩ := fixed hx hy hd
  obtain ⟨fa, fb⟩ := spec σ hx
  obtain ⟨S, hc⟩ := (obstruction dg).mp (fun h => hy ((coords y σ).mp h))
  refine ⟨eq, ?_, ?_⟩
  · intro a ha' p
    apply back hc (closed hc hc.1 ((fa _).mp ha'))
    apply ReflTransGen.lift' id (r := Edge x σ) _ _ _ p
    intro u v e
    by_cases h : (u, σ v) ∈ y
    · exact .single h
    · obtain ⟨hu,hv⟩ := Prod.mk.inj (missing hd e h)
      have h' : v = u := σ.injective (hv.trans (hu ▸ eq.symm))
      exact h' ▸ ReflTransGen.refl
  · obtain ⟨R,Q,hR,hQ,tr,tq,c,pr,pq⟩ := seeds (x := x) σ fa fb hc
    exact ⟨R,Q,hR,hQ,tr,tq,by omega,pr,pq⟩
