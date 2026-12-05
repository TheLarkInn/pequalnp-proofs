import PEqualNP.Defs
import Mathlib.Order.Extension.Linear

namespace PEqualNP.Outside.L_lib_24596

private theorem assignment {α : Type} (E : α × Bool → α × Bool → Prop)
    (rev : ∀ x y i j, E (x,i) (y,j) → E (y,!j) (x,!i))
    (ok : ¬ ∃ v, Relation.TransGen E (v,true) (v,false) ∧
      Relation.TransGen E (v,false) (v,true)) :
    ∃ s : α → Bool, ∀ x y i j, E (x,i) (y,j) → s x = i → s y = j := by
  classical
  let pred (p : α × Bool) : Set (α × Bool) := {q | Relation.ReflTransGen E q p}
  let rank (p : α × Bool) := toLinearExtension (pred p)
  have mono {p q} (h : E p q) : rank p ≤ rank q :=
    toLinearExtension.monotone (show pred p ⊆ pred q from fun _ hx => hx.tail h)
  have distinct (x : α) : rank (x,true) ≠ rank (x,false) := by
    intro he
    change pred (x,true) = pred (x,false) at he
    have h₁ : (x,true) ∈ pred (x,false) := he ▸ (show (x,true) ∈ pred (x,true) from .refl)
    have h₂ : (x,false) ∈ pred (x,true) := he.symm ▸ (show (x,false) ∈ pred (x,false) from .refl)
    apply ok ⟨x, ?_, ?_⟩
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h₁).resolve_left (by simp)
    · exact (Relation.reflTransGen_iff_eq_or_transGen.mp h₂).resolve_left (by simp)
  let s (x : α) := decide (rank (x,false) < rank (x,true))
  have chosen (x : α) (i : Bool) : s x = i ↔ rank (x,!i) < rank (x,i) := by
    cases i
    · simp [s, lt_iff_le_and_ne, distinct x, (distinct x).symm, not_le]
    · simp [s]
  exact ⟨s, fun x y i j h hs => (chosen y j).2
    (lt_of_lt_of_le (lt_of_le_of_lt (mono (rev x y i j h)) ((chosen x i).1 hs)) (mono h))⟩

private theorem along {α : Type} {E : α → α → Prop} {P : α → Prop}
    (h : ∀ x y, E x y → P x → P y) {x y} (path : Relation.TransGen E x y) :
    P x → P y := by
  induction path with
  | single e => exact h _ _ e
  | tail _ e ih => exact fun hx => h _ _ e (ih hx)

end PEqualNP.Outside.L_lib_24596

open PEqualNP.Outside.L_lib_24596

theorem PEqualNP.Outside.L_lib_24596 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
  (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) → adj a b = true →
  (∀ v, v ≠ a → v ≠ b → (adj a v = true ∨ adj b v = true)) →
  let rest : Fin n → Prop := fun v => v ≠ a ∧ v ≠ b
  let same : Fin n → Fin n → Prop := fun u v =>
    adj a u = adj a v ∧ adj b u = adj b v ∧ ¬ (adj a u = true ∧ adj b u = true)
  let step : Fin n × Bool → Fin n × Bool → Prop := fun p q =>
    rest p.1 ∧ rest q.1 ∧
    ((p.2 = true ∧ q.2 = false ∧ adj p.1 q.1 = true) ∨
     (p.2 = false ∧ q.2 = true ∧
       ((adj p.1 q.1 = true ∧ same p.1 q.1) ∨ (p.1 = q.1 ∧ adj a q.1 = true ∧ adj b q.1 = true))))
  ((∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) ↔
    ¬ ∃ v : Fin n, Relation.TransGen step (v, true) (v, false) ∧ Relation.TransGen step (v, false) (v, true))) := by
  classical
  intro n adj a b loop sym ab seen rest same step
  constructor
  · rintro ⟨c, hc⟩
    let fresh (v : Fin n) := c v ≠ c a ∧ c v ≠ c b
    have cab := hc a b ab
    have unique {u v} (hu : fresh u) (hv : fresh v) : c u = c v := by
      obtain ⟨h₁,h₂⟩ := hu
      obtain ⟨h₃,h₄⟩ := hv
      omega
    let holds (p : Fin n × Bool) := decide (fresh p.1) = p.2
    have sound : ∀ p q, step p q → holds p → holds q := by
      rintro ⟨u,i⟩ ⟨v,j⟩ ⟨ru, _, h⟩
      change decide (fresh u) = i → decide (fresh v) = j
      rcases h with ⟨rfl,rfl,he⟩ | ⟨rfl,rfl,h⟩
      · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
        exact fun hu hv => hc u v he (unique hu hv)
      · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
        rcases h with ⟨he, ha, hb, _⟩ | ⟨huv,ha,hb⟩
        · have huv := hc u v he
          rcases seen u ru.1 ru.2 with hau | hbu
          · have h₁ := hc a u hau
            have h₂ := hc a v (ha ▸ hau)
            unfold fresh
            grind
          · have h₁ := hc b u hbu
            have h₂ := hc b v (hb ▸ hbu)
            unfold fresh
            grind
        · exact fun _ => ⟨(hc a v ha).symm, (hc b v hb).symm⟩
    rintro ⟨v,h₁,h₂⟩
    have hf := along sound h₁
    have ht := along sound h₂
    change decide (fresh v) = true → decide (fresh v) = false at hf
    change decide (fresh v) = false → decide (fresh v) = true at ht
    cases decide (fresh v) <;> simp_all
  · intro ok
    have rev : ∀ x y i j, step (x,i) (y,j) → step (y,!j) (x,!i) := by
      rintro x y i j ⟨rx,ry,h⟩
      refine ⟨ry,rx,?_⟩
      rcases h with ⟨rfl,rfl,he⟩ | ⟨rfl,rfl,h⟩
      · exact Or.inl ⟨rfl,rfl,(sym y x).trans he⟩
      · refine Or.inr ⟨rfl,rfl,?_⟩
        rcases h with ⟨he,ha,hb,hn⟩ | ⟨hxy,ha,hb⟩
        · exact Or.inl ⟨(sym y x).trans he,ha.symm,hb.symm,by rwa [← ha, ← hb]⟩
        · exact Or.inr ⟨hxy.symm,hxy ▸ ha,hxy ▸ hb⟩
    obtain ⟨s,hs⟩ := assignment step rev ok
    have force {x} (rx : rest x) (ha : adj a x = true) (hb : adj b x = true) : s x = true := by
      cases hx : s x with
      | true => rfl
      | false => exact hx.symm.trans (hs x x false true
          ⟨rx,rx,Or.inr ⟨rfl,rfl,Or.inr ⟨rfl,ha,hb⟩⟩⟩ hx)
    let c (v : Fin n) : Fin 3 :=
      if rest v ∧ s v = true then 2 else if adj a v then 1 else 0
    refine ⟨c, ?_⟩
    have ca : c a = 0 := by simp [c, rest, loop]
    have cb : c b = 1 := by simp [c, rest, ab]
    have fromA {v} (he : adj a v = true) : c a ≠ c v := by
      rw [ca]; simp [c, he]; split <;> decide
    have fromB {v} (he : adj b v = true) : c b ≠ c v := by
      by_cases ha : adj a v = true
      · have rx : rest v := ⟨fun e => by simp [e,loop] at ha,
            fun e => by simp [e,loop] at he⟩
        simp [cb,c,rx,force rx ha he]
      · rw [cb]; simp [c,ha]; split <;> decide
    intro u v he
    by_cases ua : u = a
    · subst u; exact fromA he
    by_cases ub : u = b
    · subst u; exact fromB he
    by_cases va : v = a
    · subst v; exact (fromA ((sym a u).trans he)).symm
    by_cases vb : v = b
    · subst v; exact (fromB ((sym b u).trans he)).symm
    have ru : rest u := ⟨ua,ub⟩
    have rv : rest v := ⟨va,vb⟩
    have neg := hs u v true false ⟨ru,rv,Or.inl ⟨rfl,rfl,he⟩⟩
    have pos (h : same u v) := hs u v false true ⟨ru,rv,Or.inr ⟨rfl,rfl,Or.inl ⟨he,h⟩⟩⟩
    have fu := @force u ru
    have fv := @force v rv
    have du := seen u ua ub
    have dv := seen v va vb
    unfold same at pos
    simp only [c,ru,rv,true_and]
    grind
