import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

namespace PEqualNP.Outside.L_lib_28578

def ringN (k m : Nat) : List (List Nat) :=
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List Nat)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List Nat))))

def ringNb (k m v : Nat) : List Nat :=
  ((v / m) * m + (v % m + 1) % m) ::
    ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List Nat)) ++
     (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List Nat)))

theorem ringN_getD (k m w : Nat) (hw : w < k * m) : (ringN k m).getD w [] = ringNb k m w := by
  unfold ringN ringNb
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw]
  rfl

def dec (z : Nat) : Nat × Bool := (z / 2, decide (z % 2 = 0))

theorem dec_pos (y : Nat) : dec (2 * y) = (y, true) := by
  unfold dec
  have h1 : 2 * y / 2 = y := by omega
  have h2 : 2 * y % 2 = 0 := by omega
  rw [h1, h2]; rfl

theorem dec_neg (y : Nat) : dec (2 * y + 1) = (y, false) := by
  unfold dec
  have h1 : (2 * y + 1) / 2 = y := by omega
  have h2 : ¬ (2 * y + 1) % 2 = 0 := by omega
  rw [h1]; simp only [h2, decide_false]

theorem dec_eq_pos (z x : Nat) : dec z = (x, true) ↔ z = 2 * x := by
  unfold dec; simp only [Prod.mk.injEq, decide_eq_true_eq]; omega

theorem dec_eq_neg (z x : Nat) : dec z = (x, false) ↔ z = 2 * x + 1 := by
  unfold dec; simp only [Prod.mk.injEq, decide_eq_false_iff_not]; omega

def fin (c : List Nat) : Finset (Nat × Bool) := (c.map dec).toFinset

theorem mem_fin (c : List Nat) (p : Nat × Bool) : p ∈ fin c ↔ ∃ z ∈ c, dec z = p := by
  unfold fin; simp only [List.mem_toFinset, List.mem_map]

def insS (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    match Nat.beq x y with
    | true => y :: ys
    | false => match Nat.ble x y with | true => x :: y :: ys | false => y :: insS x ys

theorem mem_insS (x z : Nat) : ∀ (L : List Nat), z ∈ insS x L ↔ z = x ∨ z ∈ L
  | [] => by simp [insS]
  | y :: ys => by
    unfold insS
    cases h1 : Nat.beq x y
    · cases h2 : Nat.ble x y
      · simp only [List.mem_cons, mem_insS x z ys]; tauto
      · simp only [List.mem_cons]
    · have := Nat.eq_of_beq_eq_true h1; subst this; simp only [List.mem_cons]; tauto

def normCl : List Nat → List Nat
  | [] => []
  | x :: xs => insS x (normCl xs)

theorem mem_normCl (z : Nat) : ∀ (L : List Nat), z ∈ normCl L ↔ z ∈ L
  | [] => by simp [normCl]
  | x :: xs => by simp only [normCl, mem_insS, List.mem_cons, mem_normCl z xs]

theorem fin_normCl (L : List Nat) : fin (normCl L) = fin L := by
  ext p; rw [mem_fin, mem_fin]; simp only [mem_normCl]

def clsN (N : List (List Nat)) (s t : Nat) : List (List Nat) :=
  [[2 * s], [2 * t + 1]] ++
  (List.range N.length).map (fun w => (2 * w + 1) :: (N.getD w []).map (fun y => 2 * y)) ++
  (List.range N.length).map (fun w => (2 * w) :: (N.getD w []).map (fun y => 2 * y + 1))

theorem fin_cons_map (a : Nat) (L : List Nat) (g : Nat → Nat) (q : Nat × Bool) (f : Nat → Nat × Bool)
    (ha : dec a = q) (hg : ∀ y, dec (g y) = f y) :
    fin (a :: L.map g) = insert q (L.toFinset.image f) := by
  ext p; rw [mem_fin]
  simp only [List.mem_cons, List.mem_map, Finset.mem_insert, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨z, hz | ⟨y, hy, rfl⟩, rfl⟩
    · left; rw [hz, ha]
    · right; exact ⟨y, hy, (hg y).symm⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨a, Or.inl rfl, ha⟩
    · exact ⟨g y, Or.inr ⟨y, hy, rfl⟩, hg y⟩

theorem clsN_eq (N : List (List Nat)) (s t : Nat) :
    (clsN N s t).map fin =
    ([{(s, true)}, {(t, false)}] : List (Finset (Nat × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (Nat × Bool))) ++
    (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (Nat × Bool))) := by
  simp only [clsN, List.map_append, List.map_cons, List.map_nil, List.map_map]
  congr 1
  · congr 1
    · congr 1
      · ext p; rw [mem_fin]; simp only [List.mem_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨z, rfl, rfl⟩; exact dec_pos s
        · rintro rfl; exact ⟨_, rfl, dec_pos s⟩
      · congr 1; ext p; rw [mem_fin]; simp only [List.mem_singleton, Finset.mem_singleton]
        constructor
        · rintro ⟨z, rfl, rfl⟩; exact dec_neg t
        · rintro rfl; exact ⟨_, rfl, dec_neg t⟩
    · apply List.map_congr_left; intro w _; exact fin_cons_map _ _ _ _ _ (dec_neg w) dec_pos
  · apply List.map_congr_left; intro w _; exact fin_cons_map _ _ _ _ _ (dec_pos w) dec_neg

def axAt (k m s t v : Nat) : List Nat :=
  if v = 0 then [2 * s]
  else if v = 1 then [2 * t + 1]
  else if v < 2 + k * m then
    normCl ((2 * (v - 2) + 1) :: (ringNb k m (v - 2)).map (fun y => 2 * y))
  else if v < 2 + k * m + k * m then
    normCl ((2 * (v - 2 - k * m)) :: (ringNb k m (v - 2 - k * m)).map (fun y => 2 * y + 1))
  else [2 * s]

theorem axAt_sound {R : Finset (Nat × Bool) → Prop} (k m s t : Nat)
    (hF : ∀ D ∈ (clsN (ringN k m) s t).map fin, R D) (v : Nat) : R (fin (axAt k m s t v)) := by
  have hmem : ∀ c ∈ clsN (ringN k m) s t, R (fin c) :=
    fun c hc => hF (fin c) (List.mem_map_of_mem hc)
  have hlen : (ringN k m).length = k * m := by simp [ringN]
  have hs : R (fin [2 * s]) := hmem [2 * s] (by simp [clsN])
  have ht : R (fin [2 * t + 1]) := hmem [2 * t + 1] (by simp [clsN])
  unfold axAt
  split_ifs with h0 h1 h2 h3
  · exact hs
  · exact ht
  · rw [fin_normCl]
    have hw : v - 2 < k * m := by omega
    rw [← ringN_getD k m (v - 2) hw]
    apply hmem
    simp only [clsN, hlen, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inr ⟨v - 2, hw, rfl⟩)
  · rw [fin_normCl]
    have hw : v - 2 - k * m < k * m := by omega
    rw [← ringN_getD k m (v - 2 - k * m) hw]
    apply hmem
    simp only [clsN, hlen, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨v - 2 - k * m, hw, rfl⟩
  · exact hs

inductive Fl where
  | z : Fl
  | s : Fl → Fl

def flN : Nat → Fl
  | 0 => .z
  | n + 1 => .s (flN n)

def mgRes (p p1 : Nat) : Fl → Bool → Bool → List Nat → List Nat → List Nat → Bool
  | .z, _, _, _, _, _ => false
  | .s f, h1, h2, r, x :: xs, c2 =>
    match Nat.beq x p with
    | true => mgRes p p1 f true h2 r xs c2
    | false =>
      match c2 with
      | y :: ys =>
        match Nat.beq y p1 with
        | true => mgRes p p1 f h1 true r (x :: xs) ys
        | false =>
          match r with
          | z :: zs =>
            match Nat.beq z x, Nat.beq z y with
            | true, true => mgRes p p1 f h1 h2 zs xs ys
            | true, false => mgRes p p1 f h1 h2 zs xs (y :: ys)
            | false, true => mgRes p p1 f h1 h2 zs (x :: xs) ys
            | false, false => false
          | [] => false
      | [] =>
        match r with
        | z :: zs =>
          match Nat.beq z x with
          | true => mgRes p p1 f h1 h2 zs xs []
          | false => false
        | [] => false
  | .s f, h1, h2, r, [], y :: ys =>
    match Nat.beq y p1 with
    | true => mgRes p p1 f h1 true r [] ys
    | false =>
      match r with
      | z :: zs =>
        match Nat.beq z y with
        | true => mgRes p p1 f h1 h2 zs [] ys
        | false => false
      | [] => false
  | .s _, h1, h2, [], [], [] => match h1 with | true => h2 | false => false
  | .s _, _, _, _ :: _, [], [] => false

theorem mgRes_sound (p p1 : Nat) : ∀ (f : Fl) (h1 h2 : Bool) (r c1 c2 : List Nat),
    mgRes p p1 f h1 h2 r c1 c2 = true →
    (h1 = true ∨ p ∈ c1) ∧ (h2 = true ∨ p1 ∈ c2) ∧
    (∀ z, z ∈ r → z ∈ c1 ∨ z ∈ c2) ∧
    (∀ z, z ∈ c1 → z = p ∨ z ∈ r) ∧
    (∀ z, z ∈ c2 → z = p1 ∨ z ∈ r)
  | .z, _, _, _, _, _, h => by cases h
  | .s _, h1, h2, [], [], [], h => by
    unfold mgRes at h
    cases h1 <;> simp only at h
    · cases h
    · exact ⟨Or.inl rfl, Or.inl h, (fun _ hz => by cases hz), (fun _ hz => by cases hz), (fun _ hz => by cases hz)⟩
  | .s _, _, _, _ :: _, [], [], h => by cases h
  | .s f, h1, h2, r, x :: xs, c2, h => by
    unfold mgRes at h
    cases hxp : Nat.beq x p
    · simp only [hxp] at h
      cases c2 with
      | nil =>
        cases r with
        | nil => cases h
        | cons z zs =>
          cases hzx : Nat.beq z x
          · simp only [hzx] at h; cases h
          · simp only [hzx] at h
            have ezx := Nat.eq_of_beq_eq_true hzx; subst ezx
            obtain ⟨i1, i2, i3, i4, i5⟩ := mgRes_sound p p1 f h1 h2 zs xs [] h
            refine ⟨?_, i2, ?_, ?_, (fun _ hw => by cases hw)⟩
            · rcases i1 with rfl | hm
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem z hm)
            · intro w hw; rcases List.mem_cons.mp hw with rfl | hzs
              · exact Or.inl List.mem_cons_self
              · rcases i3 w hzs with hxs | hnil
                · exact Or.inl (List.mem_cons_of_mem z hxs)
                · cases hnil
            · intro w hw; rcases List.mem_cons.mp hw with rfl | hxs
              · exact Or.inr List.mem_cons_self
              · rcases i4 w hxs with rfl | hzs
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem z hzs)
      | cons y ys =>
        cases hyp : Nat.beq y p1
        · simp only [hyp] at h
          cases r with
          | nil => cases h
          | cons z zs =>
            cases hzx : Nat.beq z x <;> cases hzy : Nat.beq z y
            · simp only [hzx, hzy] at h; cases h
            · simp only [hzx, hzy] at h
              have ezy := Nat.eq_of_beq_eq_true hzy; subst ezy
              obtain ⟨i1, i2, i3, i4, i5⟩ := mgRes_sound p p1 f h1 h2 zs (x :: xs) ys h
              refine ⟨i1, ?_, ?_, ?_, ?_⟩
              · rcases i2 with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem z hm)
              · intro w hw; rcases List.mem_cons.mp hw with rfl | hzs
                · exact Or.inr List.mem_cons_self
                · rcases i3 w hzs with h1m | h2m
                  · exact Or.inl h1m
                  · exact Or.inr (List.mem_cons_of_mem z h2m)
              · intro w hw; rcases i4 w hw with rfl | hzs
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem z hzs)
              · intro w hw; rcases List.mem_cons.mp hw with rfl | hys
                · exact Or.inr List.mem_cons_self
                · rcases i5 w hys with rfl | hzs
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem z hzs)
            · simp only [hzx, hzy] at h
              have ezx := Nat.eq_of_beq_eq_true hzx; subst ezx
              obtain ⟨i1, i2, i3, i4, i5⟩ := mgRes_sound p p1 f h1 h2 zs xs (y :: ys) h
              refine ⟨?_, i2, ?_, ?_, ?_⟩
              · rcases i1 with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem z hm)
              · intro w hw; rcases List.mem_cons.mp hw with rfl | hzs
                · exact Or.inl List.mem_cons_self
                · rcases i3 w hzs with h1m | h2m
                  · exact Or.inl (List.mem_cons_of_mem z h1m)
                  · exact Or.inr h2m
              · intro w hw; rcases List.mem_cons.mp hw with rfl | hxs
                · exact Or.inr List.mem_cons_self
                · rcases i4 w hxs with rfl | hzs
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem z hzs)
              · intro w hw; rcases i5 w hw with rfl | hzs
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem z hzs)
            · simp only [hzx, hzy] at h
              have ezx := Nat.eq_of_beq_eq_true hzx; have ezy := Nat.eq_of_beq_eq_true hzy
              subst ezx; subst ezy
              obtain ⟨i1, i2, i3, i4, i5⟩ := mgRes_sound p p1 f h1 h2 zs xs ys h
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · rcases i1 with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem z hm)
              · rcases i2 with rfl | hm
                · exact Or.inl rfl
                · exact Or.inr (List.mem_cons_of_mem z hm)
              · intro w hw; rcases List.mem_cons.mp hw with rfl | hzs
                · exact Or.inl List.mem_cons_self
                · rcases i3 w hzs with h1m | h2m
                  · exact Or.inl (List.mem_cons_of_mem z h1m)
                  · exact Or.inr (List.mem_cons_of_mem z h2m)
              · intro w hw; rcases List.mem_cons.mp hw with rfl | hxs
                · exact Or.inr List.mem_cons_self
                · rcases i4 w hxs with rfl | hzs
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem z hzs)
              · intro w hw; rcases List.mem_cons.mp hw with rfl | hys
                · exact Or.inr List.mem_cons_self
                · rcases i5 w hys with rfl | hzs
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem z hzs)
        · simp only [hyp] at h
          have eyp := Nat.eq_of_beq_eq_true hyp; subst y
          obtain ⟨i1, _, i3, i4, i5⟩ := mgRes_sound p p1 f h1 true r (x :: xs) ys h
          refine ⟨i1, Or.inr List.mem_cons_self, ?_, i4, ?_⟩
          · intro w hw; rcases i3 w hw with h1m | h2m
            · exact Or.inl h1m
            · exact Or.inr (List.mem_cons_of_mem p1 h2m)
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hys
            · exact Or.inl rfl
            · exact i5 w hys
    · simp only [hxp] at h
      have exp := Nat.eq_of_beq_eq_true hxp; subst x
      obtain ⟨_, i2, i3, i4, i5⟩ := mgRes_sound p p1 f true h2 r xs c2 h
      refine ⟨Or.inr List.mem_cons_self, i2, ?_, ?_, i5⟩
      · intro w hw; rcases i3 w hw with h1m | h2m
        · exact Or.inl (List.mem_cons_of_mem p h1m)
        · exact Or.inr h2m
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hxs
        · exact Or.inl rfl
        · exact i4 w hxs
  | .s f, h1, h2, r, [], y :: ys, h => by
    unfold mgRes at h
    cases hyp : Nat.beq y p1
    · simp only [hyp] at h
      cases r with
      | nil => cases h
      | cons z zs =>
        cases hzy : Nat.beq z y
        · simp only [hzy] at h; cases h
        · simp only [hzy] at h
          have ezy := Nat.eq_of_beq_eq_true hzy; subst ezy
          obtain ⟨i1, i2, i3, _, i5⟩ := mgRes_sound p p1 f h1 h2 zs [] ys h
          refine ⟨i1, ?_, ?_, (fun _ hw => by cases hw), ?_⟩
          · rcases i2 with rfl | hm
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem z hm)
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hzs
            · exact Or.inr List.mem_cons_self
            · rcases i3 w hzs with hnil | hys
              · cases hnil
              · exact Or.inr (List.mem_cons_of_mem z hys)
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hys
            · exact Or.inr List.mem_cons_self
            · rcases i5 w hys with rfl | hzs
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem z hzs)
    · simp only [hyp] at h
      have eyp := Nat.eq_of_beq_eq_true hyp; subst y
      obtain ⟨i1, _, i3, _, i5⟩ := mgRes_sound p p1 f h1 true r [] ys h
      refine ⟨i1, Or.inr List.mem_cons_self, ?_, (fun _ hw => by cases hw), ?_⟩
      · intro w hw; rcases i3 w hw with hnil | hys
        · cases hnil
        · exact Or.inr (List.mem_cons_of_mem p1 hys)
      · intro w hw; rcases List.mem_cons.mp hw with rfl | hys
        · exact Or.inl rfl
        · exact i5 w hys

def okR' (px prev : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | w + 1, a :: zs =>
    let va := Nat.div a 2
    match Nat.blt prev va with
    | false => false
    | true => match Nat.beq va px with
      | true => false
      | false => okR' px va w zs

def okR (px : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | w + 1, a :: zs =>
    let va := Nat.div a 2
    match Nat.beq va px with
    | true => false
    | false => okR' px va w zs

theorem okR'_sound (px : Nat) : ∀ (prev w : Nat) (L : List Nat), okR' px prev w L = true →
    L.length ≤ w ∧ (∀ z ∈ L, prev < z / 2 ∧ z / 2 ≠ px) ∧ (∀ y, 2 * y ∈ L → 2 * y + 1 ∉ L)
  | _, _, [], _ => ⟨Nat.zero_le _, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | _, 0, _ :: _, h => by cases h
  | prev, w + 1, a :: zs, h => by
    unfold okR' at h
    dsimp only at h
    cases hlt : Nat.blt prev (Nat.div a 2)
    · rw [hlt] at h; cases h
    rw [hlt] at h
    cases hne : Nat.beq (Nat.div a 2) px
    · rw [hne] at h
      have hpa : prev < a / 2 := Nat.blt_eq.mp hlt
      have hax : a / 2 ≠ px := fun e => by change Nat.beq (a / 2) px = false at hne; rw [e, Nat.beq_refl] at hne; cases hne
      obtain ⟨ihLen, ihMem, ihTaut⟩ := okR'_sound px (a / 2) w zs h
      refine ⟨Nat.succ_le_succ ihLen, ?_, ?_⟩
      · intro z hz; rcases List.mem_cons.mp hz with rfl | hzs
        · exact ⟨hpa, hax⟩
        · obtain ⟨h1, h2⟩ := ihMem z hzs
          exact ⟨Nat.lt_trans hpa h1, h2⟩
      · intro y hy1 hy2
        rcases List.mem_cons.mp hy1 with ha1 | h1'
        · rcases List.mem_cons.mp hy2 with ha2 | h2'
          · omega
          · have := (ihMem (2 * y + 1) h2').1; omega
        · rcases List.mem_cons.mp hy2 with ha2 | h2'
          · have := (ihMem (2 * y) h1').1; omega
          · exact ihTaut y h1' h2'
    · rw [hne] at h; cases h

theorem okR_sound (px : Nat) : ∀ (w : Nat) (L : List Nat), okR px w L = true →
    L.length ≤ w ∧ (2 * px ∉ L) ∧ (2 * px + 1 ∉ L) ∧ (∀ y, 2 * y ∈ L → 2 * y + 1 ∉ L)
  | _, [], _ => ⟨Nat.zero_le _, (fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h)⟩
  | 0, _ :: _, h => by cases h
  | w + 1, a :: zs, h => by
    unfold okR at h
    dsimp only at h
    cases hne : Nat.beq (Nat.div a 2) px
    · rw [hne] at h
      have hax : a / 2 ≠ px := fun e => by change Nat.beq (a / 2) px = false at hne; rw [e, Nat.beq_refl] at hne; cases hne
      obtain ⟨ihLen, ihMem, ihTaut⟩ := okR'_sound px (a / 2) w zs h
      refine ⟨Nat.succ_le_succ ihLen, ?_, ?_, ?_⟩
      · intro hm; rcases List.mem_cons.mp hm with rfl | hzs
        · exact hax (by omega)
        · exact (ihMem (2 * px) hzs).2 (by omega)
      · intro hm; rcases List.mem_cons.mp hm with rfl | hzs
        · exact hax (by omega)
        · exact (ihMem (2 * px + 1) hzs).2 (by omega)
      · intro y hy1 hy2
        rcases List.mem_cons.mp hy1 with ha1 | h1'
        · rcases List.mem_cons.mp hy2 with ha2 | h2'
          · omega
          · have := (ihMem (2 * y + 1) h2').1; omega
        · rcases List.mem_cons.mp hy2 with ha2 | h2'
          · have := (ihMem (2 * y) h1').1; omega
          · exact ihTaut y h1' h2'
    · rw [hne] at h; cases h

def chkS (w : Nat) (fl : Fl) (c1 c2 : List Nat) (x : Nat) (r : List Nat) : Bool :=
  match okR x w r with
  | false => false
  | true =>
    let p := Nat.mul 2 x
    mgRes p (Nat.add p 1) fl false false r c1 c2

theorem chkS_sound {R : Finset (Nat × Bool) → Prop} {w : Nat} {fl : Fl}
    (hRes : ∀ (C1 C2 : Finset (Nat × Bool)) (x : Nat), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : Nat, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    (x : Nat) (r : List Nat) {c1 c2 : List Nat}
    (h1 : R (fin c1)) (h2 : R (fin c2))
    (hc : chkS w fl c1 c2 x r = true) : R (fin r) := by
  unfold chkS at hc
  cases hok : okR x w r
  · rw [hok] at hc; cases hc
  rw [hok] at hc
  dsimp only at hc
  obtain ⟨hlen, hnp, hnn, hnt⟩ := okR_sound x w r hok
  obtain ⟨hm1, hm2, hrSub, hc1Sub, hc2Sub⟩ := mgRes_sound (2 * x) (2 * x + 1) fl false false r c1 c2 hc
  have hp1 : 2 * x ∈ c1 := hm1.resolve_left (by decide)
  have hp2 : 2 * x + 1 ∈ c2 := hm2.resolve_left (by decide)
  have heq : fin r = (fin c1).erase (x, true) ∪ (fin c2).erase (x, false) := by
    ext q
    rw [mem_fin, Finset.mem_union, Finset.mem_erase, Finset.mem_erase, mem_fin, mem_fin]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hne1 : z ≠ 2 * x := fun e => hnp (e ▸ hz)
      have hne2 : z ≠ 2 * x + 1 := fun e => hnn (e ▸ hz)
      rcases hrSub z hz with h1m | h2m
      · exact Or.inl ⟨fun e => hne1 ((dec_eq_pos z x).mp e), z, h1m, rfl⟩
      · exact Or.inr ⟨fun e => hne2 ((dec_eq_neg z x).mp e), z, h2m, rfl⟩
    · rintro (⟨hn, z, hz, rfl⟩ | ⟨hn, z, hz, rfl⟩)
      · rcases hc1Sub z hz with rfl | hrm
        · exact absurd (dec_pos x) hn
        · exact ⟨z, hrm, rfl⟩
      · rcases hc2Sub z hz with rfl | hrm
        · exact absurd (dec_neg x) hn
        · exact ⟨z, hrm, rfl⟩
  rw [heq]
  apply hRes _ _ x h1 h2
  · rw [mem_fin]; exact ⟨2 * x, hp1, dec_pos x⟩
  · rw [mem_fin]; exact ⟨2 * x + 1, hp2, dec_neg x⟩
  · rw [← heq]
    rintro ⟨y, hyt, hyf⟩
    rw [mem_fin] at hyt hyf
    obtain ⟨z1, hz1, ez1⟩ := hyt
    obtain ⟨z2, hz2, ez2⟩ := hyf
    rw [dec_eq_pos] at ez1; rw [dec_eq_neg] at ez2; subst ez1; subst ez2
    exact hnt y hz1 hz2
  · rw [← heq]; unfold fin
    exact le_trans (List.toFinset_card_le _) (by rw [List.length_map]; exact hlen)

inductive O8 where
  | z | a | b | c | d | e | f | g

inductive Bx8 where
  | lf : List Nat → Bx8
  | n8 : Bx8 → Bx8 → Bx8 → Bx8 → Bx8 → Bx8 → Bx8 → Bx8 → Bx8

def mk8 : Nat → List Nat → Bx8
  | 0, v => .lf v
  | d + 1, v => let t := mk8 d v; .n8 t t t t t t t t

def rd1 : Bx8 → O8 → Bx8
  | .n8 a b c d e f g h, i =>
    match i with
    | .z => a | .a => b | .b => c | .c => d | .d => e | .e => f | .f => g | .g => h
  | t, _ => t

def lfVal : Bx8 → List Nat
  | .lf c => c
  | _ => []

def rd2 (t : Bx8) (i j : O8) : List Nat := lfVal (rd1 (rd1 t i) j)
def rd3 (t : Bx8) (i j k : O8) : List Nat := lfVal (rd1 (rd1 (rd1 t i) j) k)

def wr1 (t : Bx8) (i : O8) (v : List Nat) : Bx8 :=
  match t with
  | .n8 a b c d e f g h =>
    match i with
    | .z => .n8 (.lf v) b c d e f g h
    | .a => .n8 a (.lf v) c d e f g h
    | .b => .n8 a b (.lf v) d e f g h
    | .c => .n8 a b c (.lf v) e f g h
    | .d => .n8 a b c d (.lf v) f g h
    | .e => .n8 a b c d e (.lf v) g h
    | .f => .n8 a b c d e f (.lf v) h
    | .g => .n8 a b c d e f g (.lf v)
  | _ => .lf v

def wr2 (t : Bx8) (i j : O8) (v : List Nat) : Bx8 :=
  match t with
  | .n8 a b c d e f g h =>
    match i with
    | .z => .n8 (wr1 a j v) b c d e f g h
    | .a => .n8 a (wr1 b j v) c d e f g h
    | .b => .n8 a b (wr1 c j v) d e f g h
    | .c => .n8 a b c (wr1 d j v) e f g h
    | .d => .n8 a b c d (wr1 e j v) f g h
    | .e => .n8 a b c d e (wr1 f j v) g h
    | .f => .n8 a b c d e f (wr1 g j v) h
    | .g => .n8 a b c d e f g (wr1 h j v)
  | _ => .lf v

def wr3 (t : Bx8) (i j k : O8) (v : List Nat) : Bx8 :=
  match t with
  | .n8 a b c d e f g h =>
    match i with
    | .z => .n8 (wr2 a j k v) b c d e f g h
    | .a => .n8 a (wr2 b j k v) c d e f g h
    | .b => .n8 a b (wr2 c j k v) d e f g h
    | .c => .n8 a b c (wr2 d j k v) e f g h
    | .d => .n8 a b c d (wr2 e j k v) f g h
    | .e => .n8 a b c d e (wr2 f j k v) g h
    | .f => .n8 a b c d e f (wr2 g j k v) h
    | .g => .n8 a b c d e f g (wr2 h j k v)
  | _ => .lf v

def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => match Nat.beq x y with | true => eqL xs ys | false => false
  | _, _ => false

theorem eqL_eq : ∀ a b, eqL a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold eqL at h
    cases hb : Nat.beq x y
    · rw [hb] at h; cases h
    · rw [hb] at h
      have hxy := Nat.eq_of_beq_eq_true hb; subst hxy
      exact congrArg (List.cons x) (eqL_eq xs ys h)
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def eqBx8 : Bx8 → Bx8 → Bool
  | .lf a, .lf b => eqL a b
  | .n8 a1 b1 c1 d1 e1 f1 g1 h1, .n8 a2 b2 c2 d2 e2 f2 g2 h2 =>
    match eqBx8 a1 a2 with
    | false => false
    | true => match eqBx8 b1 b2 with
      | false => false
      | true => match eqBx8 c1 c2 with
        | false => false
        | true => match eqBx8 d1 d2 with
          | false => false
          | true => match eqBx8 e1 e2 with
            | false => false
            | true => match eqBx8 f1 f2 with
              | false => false
              | true => match eqBx8 g1 g2 with
                | false => false
                | true => eqBx8 h1 h2
  | _, _ => false

theorem eqBx8_eq : ∀ a b, eqBx8 a b = true → a = b
  | .lf a, .lf b, h => congrArg Bx8.lf (eqL_eq a b h)
  | .n8 a1 b1 c1 d1 e1 f1 g1 h1, .n8 a2 b2 c2 d2 e2 f2 g2 h2, h => by
    unfold eqBx8 at h
    cases ha : eqBx8 a1 a2; · rw [ha] at h; cases h
    rw [ha] at h; cases hb : eqBx8 b1 b2; · rw [hb] at h; cases h
    rw [hb] at h; cases hc : eqBx8 c1 c2; · rw [hc] at h; cases h
    rw [hc] at h; cases hd : eqBx8 d1 d2; · rw [hd] at h; cases h
    rw [hd] at h; cases he : eqBx8 e1 e2; · rw [he] at h; cases h
    rw [he] at h; cases hf : eqBx8 f1 f2; · rw [hf] at h; cases h
    rw [hf] at h; cases hg : eqBx8 g1 g2; · rw [hg] at h; cases h
    rw [hg] at h
    rw [eqBx8_eq a1 a2 ha, eqBx8_eq b1 b2 hb, eqBx8_eq c1 c2 hc, eqBx8_eq d1 d2 hd,
        eqBx8_eq e1 e2 he, eqBx8_eq f1 f2 hf, eqBx8_eq g1 g2 hg, eqBx8_eq h1 h2 h]
  | .lf _, .n8 _ _ _ _ _ _ _ _, h => by cases h
  | .n8 _ _ _ _ _ _ _ _, .lf _, h => by cases h

def Bx8Inv (R : Finset (Nat × Bool) → Prop) : Bx8 → Prop
  | .lf c => R (fin c)
  | .n8 a b c d e f g h =>
    Bx8Inv R a ∧ Bx8Inv R b ∧ Bx8Inv R c ∧ Bx8Inv R d ∧
    Bx8Inv R e ∧ Bx8Inv R f ∧ Bx8Inv R g ∧ Bx8Inv R h

def Bx8Leaf (R : Finset (Nat × Bool) → Prop) (d : Nat) : Bx8 → Prop
  | .lf c => d = 0 ∧ R (fin c)
  | .n8 a b c d0 e f g h =>
    ∃ d', d = d' + 1 ∧
      Bx8Leaf R d' a ∧ Bx8Leaf R d' b ∧ Bx8Leaf R d' c ∧ Bx8Leaf R d' d0 ∧
      Bx8Leaf R d' e ∧ Bx8Leaf R d' f ∧ Bx8Leaf R d' g ∧ Bx8Leaf R d' h

theorem rd1_inv {R : Finset (Nat × Bool) → Prop} {d : Nat} : ∀ t i, Bx8Leaf R (d + 1) t → Bx8Leaf R d (rd1 t i)
  | .lf _, _, ⟨h0, _⟩ => by cases h0
  | .n8 a b c d0 e f g h, i, ⟨_, heq, ha, hb, hc, hd, he, hf, hg, hh⟩ => by
    injection heq with heq; subst heq
    unfold rd1
    cases i <;> assumption

theorem lfVal_inv {R : Finset (Nat × Bool) → Prop} : ∀ t, Bx8Leaf R 0 t → R (fin (lfVal t))
  | .lf c, ⟨_, hc⟩ => hc
  | .n8 _ _ _ _ _ _ _ _, ⟨_, heq, _⟩ => by cases heq

theorem rd2_inv {R : Finset (Nat × Bool) → Prop} (t : Bx8) (i j : O8) (h : Bx8Leaf R 2 t) : R (fin (rd2 t i j)) :=
  lfVal_inv _ (rd1_inv _ j (rd1_inv t i h))

theorem rd3_inv {R : Finset (Nat × Bool) → Prop} (t : Bx8) (i j k : O8) (h : Bx8Leaf R 3 t) : R (fin (rd3 t i j k)) :=
  lfVal_inv _ (rd1_inv _ k (rd1_inv _ j (rd1_inv t i h)))

theorem wr1_inv {R : Finset (Nat × Bool) → Prop} : ∀ t i v, Bx8Leaf R 1 t → R (fin v) → Bx8Leaf R 1 (wr1 t i v)
  | .lf _, _, _, ⟨h0, _⟩, _ => by cases h0
  | .n8 a b c d0 e f g h, i, v, ⟨_, heq, ha, hb, hc, hd, he, hf, hg, hh⟩, hv => by
    injection heq with heq; subst heq
    unfold wr1
    cases i <;> exact ⟨0, rfl, by first | exact ⟨rfl, hv⟩ | assumption, by first | exact ⟨rfl, hv⟩ | assumption,
      by first | exact ⟨rfl, hv⟩ | assumption, by first | exact ⟨rfl, hv⟩ | assumption,
      by first | exact ⟨rfl, hv⟩ | assumption, by first | exact ⟨rfl, hv⟩ | assumption,
      by first | exact ⟨rfl, hv⟩ | assumption, by first | exact ⟨rfl, hv⟩ | assumption⟩

theorem wr2_inv {R : Finset (Nat × Bool) → Prop} : ∀ t i j v, Bx8Leaf R 2 t → R (fin v) → Bx8Leaf R 2 (wr2 t i j v)
  | .lf _, _, _, _, ⟨h0, _⟩, _ => by cases h0
  | .n8 a b c d0 e f g h, i, j, v, ⟨_, heq, ha, hb, hc, hd, he, hf, hg, hh⟩, hv => by
    injection heq with heq; subst heq
    unfold wr2
    cases i <;> exact ⟨1, rfl,
      by first | exact wr1_inv a j v ha hv | assumption,
      by first | exact wr1_inv b j v hb hv | assumption,
      by first | exact wr1_inv c j v hc hv | assumption,
      by first | exact wr1_inv d0 j v hd hv | assumption,
      by first | exact wr1_inv e j v he hv | assumption,
      by first | exact wr1_inv f j v hf hv | assumption,
      by first | exact wr1_inv g j v hg hv | assumption,
      by first | exact wr1_inv h j v hh hv | assumption⟩

theorem wr3_inv {R : Finset (Nat × Bool) → Prop} : ∀ t i j k v, Bx8Leaf R 3 t → R (fin v) → Bx8Leaf R 3 (wr3 t i j k v)
  | .lf _, _, _, _, _, ⟨h0, _⟩, _ => by cases h0
  | .n8 a b c d0 e f g h, i, j, k, v, ⟨_, heq, ha, hb, hc, hd, he, hf, hg, hh⟩, hv => by
    injection heq with heq; subst heq
    unfold wr3
    cases i <;> exact ⟨2, rfl,
      by first | exact wr2_inv a j k v ha hv | assumption,
      by first | exact wr2_inv b j k v hb hv | assumption,
      by first | exact wr2_inv c j k v hc hv | assumption,
      by first | exact wr2_inv d0 j k v hd hv | assumption,
      by first | exact wr2_inv e j k v he hv | assumption,
      by first | exact wr2_inv f j k v hf hv | assumption,
      by first | exact wr2_inv g j k v hg hv | assumption,
      by first | exact wr2_inv h j k v hh hv | assumption⟩

theorem mk8_inv {R : Finset (Nat × Bool) → Prop} : ∀ d v, R (fin v) → Bx8Leaf R d (mk8 d v)
  | 0, _, hv => ⟨rfl, hv⟩
  | d + 1, v, hv =>
    let ih := mk8_inv d v hv
    ⟨d, rfl, ih, ih, ih, ih, ih, ih, ih, ih⟩

def chkConst (v : List Nat) : Nat → Bx8 → Bool
  | 0, .lf c => eqL c v
  | d + 1, .n8 a b c d0 e f g h =>
    match chkConst v d a with
    | false => false
    | true => match chkConst v d b with
      | false => false
      | true => match chkConst v d c with
        | false => false
        | true => match chkConst v d d0 with
          | false => false
          | true => match chkConst v d e with
            | false => false
            | true => match chkConst v d f with
              | false => false
              | true => match chkConst v d g with
                | false => false
                | true => chkConst v d h
  | _, _ => false

theorem chkConst_sound {R : Finset (Nat × Bool) → Prop} (v : List Nat) (hv : R (fin v)) :
    ∀ d t, chkConst v d t = true → Bx8Leaf R d t
  | 0, .lf c, h => ⟨rfl, (eqL_eq c v h) ▸ hv⟩
  | 0, .n8 _ _ _ _ _ _ _ _, h => by cases h
  | d + 1, .lf _, h => by cases h
  | d + 1, .n8 a b c d0 e f g h, hok => by
    unfold chkConst at hok
    cases ha : chkConst v d a; · rw [ha] at hok; cases hok
    rw [ha] at hok; cases hb : chkConst v d b; · rw [hb] at hok; cases hok
    rw [hb] at hok; cases hc : chkConst v d c; · rw [hc] at hok; cases hok
    rw [hc] at hok; cases hd : chkConst v d d0; · rw [hd] at hok; cases hok
    rw [hd] at hok; cases he : chkConst v d e; · rw [he] at hok; cases hok
    rw [he] at hok; cases hf : chkConst v d f; · rw [hf] at hok; cases hok
    rw [hf] at hok; cases hg : chkConst v d g; · rw [hg] at hok; cases hok
    rw [hg] at hok
    exact ⟨d, rfl, chkConst_sound v hv d a ha, chkConst_sound v hv d b hb, chkConst_sound v hv d c hc,
      chkConst_sound v hv d d0 hd, chkConst_sound v hv d e he, chkConst_sound v hv d f hf,
      chkConst_sound v hv d g hg, chkConst_sound v hv d h hok⟩

def chkAx8 (k m s t : Nat) : Nat → Bx8 → Nat → Nat → Bool
  | 0, .lf c, off, _ => eqL c (axAt k m s t off)
  | d + 1, b, off, sub =>
    match Nat.ble (2 + k * m + k * m) off with
    | true => chkConst [2 * s] (d + 1) b
    | false =>
      match b with
      | .n8 a0 a1 a2 a3 a4 a5 a6 a7 =>
        let s8 := Nat.div sub 8
        match chkAx8 k m s t d a0 off s8 with
        | false => false
        | true => match chkAx8 k m s t d a1 (Nat.add off sub) s8 with
          | false => false
          | true => match chkAx8 k m s t d a2 (Nat.add off (Nat.mul 2 sub)) s8 with
            | false => false
            | true => match chkAx8 k m s t d a3 (Nat.add off (Nat.mul 3 sub)) s8 with
              | false => false
              | true => match chkAx8 k m s t d a4 (Nat.add off (Nat.mul 4 sub)) s8 with
                | false => false
                | true => match chkAx8 k m s t d a5 (Nat.add off (Nat.mul 5 sub)) s8 with
                  | false => false
                  | true => match chkAx8 k m s t d a6 (Nat.add off (Nat.mul 6 sub)) s8 with
                    | false => false
                    | true => chkAx8 k m s t d a7 (Nat.add off (Nat.mul 7 sub)) s8
      | .lf _ => false
  | 0, .n8 _ _ _ _ _ _ _ _, _, _ => false

theorem chkAx8_sound {R : Finset (Nat × Bool) → Prop} (k m s t : Nat)
    (hF : ∀ D ∈ (clsN (ringN k m) s t).map fin, R D) :
    ∀ d b off sub, chkAx8 k m s t d b off sub = true → Bx8Leaf R d b
  | 0, .lf c, off, _, h => ⟨rfl, (eqL_eq c (axAt k m s t off) h) ▸ axAt_sound k m s t hF off⟩
  | 0, .n8 _ _ _ _ _ _ _ _, _, _, h => by cases h
  | d + 1, b, off, sub, h => by
    unfold chkAx8 at h
    cases hle : Nat.ble (2 + k * m + k * m) off
    · rw [hle] at h
      cases b with
      | lf _ => cases h
      | n8 a0 a1 a2 a3 a4 a5 a6 a7 =>
        dsimp only at h
        cases h0 : chkAx8 k m s t d a0 off (Nat.div sub 8); · rw [h0] at h; cases h
        rw [h0] at h; cases h1 : chkAx8 k m s t d a1 (Nat.add off sub) (Nat.div sub 8); · rw [h1] at h; cases h
        rw [h1] at h; cases h2 : chkAx8 k m s t d a2 (Nat.add off (Nat.mul 2 sub)) (Nat.div sub 8); · rw [h2] at h; cases h
        rw [h2] at h; cases h3 : chkAx8 k m s t d a3 (Nat.add off (Nat.mul 3 sub)) (Nat.div sub 8); · rw [h3] at h; cases h
        rw [h3] at h; cases h4 : chkAx8 k m s t d a4 (Nat.add off (Nat.mul 4 sub)) (Nat.div sub 8); · rw [h4] at h; cases h
        rw [h4] at h; cases h5 : chkAx8 k m s t d a5 (Nat.add off (Nat.mul 5 sub)) (Nat.div sub 8); · rw [h5] at h; cases h
        rw [h5] at h; cases h6 : chkAx8 k m s t d a6 (Nat.add off (Nat.mul 6 sub)) (Nat.div sub 8); · rw [h6] at h; cases h
        rw [h6] at h
        exact ⟨d, rfl,
          chkAx8_sound k m s t hF d a0 _ _ h0, chkAx8_sound k m s t hF d a1 _ _ h1,
          chkAx8_sound k m s t hF d a2 _ _ h2, chkAx8_sound k m s t hF d a3 _ _ h3,
          chkAx8_sound k m s t hF d a4 _ _ h4, chkAx8_sound k m s t hF d a5 _ _ h5,
          chkAx8_sound k m s t hF d a6 _ _ h6, chkAx8_sound k m s t hF d a7 _ _ h⟩
    · rw [hle] at h
      exact chkConst_sound [2 * s] (axAt_sound k m s t hF 0) (d + 1) b h

inductive Ptr where
  | a : O8 → O8 → O8 → Ptr
  | d : O8 → O8 → O8 → Ptr

def getCl (ax db : Bx8) : Ptr → List Nat
  | .a i j k => rd3 ax i j k
  | .d i j k => rd3 db i j k

theorem getCl_inv {R : Finset (Nat × Bool) → Prop} (ax db : Bx8) (p : Ptr)
    (hax : Bx8Leaf R 3 ax) (hdb : Bx8Leaf R 3 db) : R (fin (getCl ax db p)) := by
  cases p with
  | a i j k => exact rd3_inv ax i j k hax
  | d i j k => exact rd3_inv db i j k hdb

structure St where
  r1 : Ptr
  r2 : Ptr
  d1 : O8
  d2 : O8
  d3 : O8
  x : Nat
  r : List Nat

def runSteps (w : Nat) (fl : Fl) (ax : Bx8) : Bx8 → List St → Option Bx8
  | db, [] => some db
  | db, st :: ss =>
    match chkS w fl (getCl ax db st.r1) (getCl ax db st.r2) st.x st.r with
    | true => runSteps w fl ax (wr3 db st.d1 st.d2 st.d3 st.r) ss
    | false => none

theorem runSteps_inv {R : Finset (Nat × Bool) → Prop} {w : Nat} {fl : Fl} {ax : Bx8}
    (hRes : ∀ (C1 C2 : Finset (Nat × Bool)) (x : Nat), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : Nat, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    (hax : Bx8Leaf R 3 ax) :
    ∀ ss db db', Bx8Leaf R 3 db → runSteps w fl ax db ss = some db' → Bx8Leaf R 3 db'
  | [], db, db', hdb, h => by unfold runSteps at h; injection h with h; subst h; exact hdb
  | st :: ss, db, db', hdb, h => by
    unfold runSteps at h
    cases hc : chkS w fl (getCl ax db st.r1) (getCl ax db st.r2) st.x st.r
    · rw [hc] at h; cases h
    · rw [hc] at h
      have hr : R (fin st.r) :=
        chkS_sound hRes st.x st.r (getCl_inv ax db st.r1 hax hdb) (getCl_inv ax db st.r2 hax hdb) hc
      exact runSteps_inv hRes hax ss (wr3 db st.d1 st.d2 st.d3 st.r) db' (wr3_inv db st.d1 st.d2 st.d3 st.r hdb hr) h

def eqOptBx : Option Bx8 → Bx8 → Bool
  | some a, b => eqBx8 a b
  | none, _ => false

theorem eqOptBx_eq : ∀ o b, eqOptBx o b = true → o = some b
  | some a, b, h => congrArg some (eqBx8_eq a b h)
  | none, _, h => by cases h

def chkFinal (w : Nat) (fl : Fl) (f1 f2 f3 : O8) (ax db : Bx8) (ss : List St) : Bool :=
  match runSteps w fl ax db ss with
  | some db' => eqL (rd3 db' f1 f2 f3) []
  | none => false

theorem chkFinal_sound {R : Finset (Nat × Bool) → Prop} {w : Nat} {fl : Fl} {f1 f2 f3 : O8} {ax db : Bx8} {ss : List St}
    (hRes : ∀ (C1 C2 : Finset (Nat × Bool)) (x : Nat), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : Nat, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    (hax : Bx8Leaf R 3 ax) (hdb : Bx8Leaf R 3 db)
    (hok : chkFinal w fl f1 f2 f3 ax db ss = true) : R ∅ := by
  unfold chkFinal at hok
  cases hr : runSteps w fl ax db ss with
  | none => rw [hr] at hok; cases hok
  | some db' =>
    rw [hr] at hok
    have hinv := runSteps_inv hRes hax ss db db' hdb hr
    have hempty := eqL_eq (rd3 db' f1 f2 f3) [] hok
    have hR := rd3_inv db' f1 f2 f3 hinv
    rw [hempty] at hR
    exact hR

noncomputable def fl0 : Fl := flN 16
noncomputable def axBx : Bx8 := .n8 (.n8 (.n8 (.lf [0]) (.lf [19]) (.lf [1,2,36]) (.lf [3,4]) (.lf [5,6,40]) (.lf [7,8]) (.lf [9,10,44]) (.lf [11,12])) (.n8 (.lf [13,14,48]) (.lf [15,16]) (.lf [17,18,52]) (.lf [19,20]) (.lf [21,22,56]) (.lf [23,24]) (.lf [25,26,60]) (.lf [27,28])) (.n8 (.lf [29,30,64]) (.lf [31,32]) (.lf [33,34,68]) (.lf [0,35]) (.lf [37,38,72]) (.lf [2,39,40]) (.lf [41,42,76]) (.lf [6,43,44])) (.n8 (.lf [45,46,80]) (.lf [10,47,48]) (.lf [49,50,84]) (.lf [14,51,52]) (.lf [53,54,88]) (.lf [18,55,56]) (.lf [57,58,92]) (.lf [22,59,60])) (.n8 (.lf [61,62,96]) (.lf [26,63,64]) (.lf [65,66,100]) (.lf [30,67,68]) (.lf [69,70,104]) (.lf [34,36,71]) (.lf [73,74,108]) (.lf [38,75,76])) (.n8 (.lf [77,78,112]) (.lf [42,79,80]) (.lf [81,82,116]) (.lf [46,83,84]) (.lf [85,86,120]) (.lf [50,87,88]) (.lf [89,90,124]) (.lf [54,91,92])) (.n8 (.lf [93,94,128]) (.lf [58,95,96]) (.lf [97,98,132]) (.lf [62,99,100]) (.lf [101,102,136]) (.lf [66,103,104]) (.lf [105,106,140]) (.lf [70,72,107])) (.n8 (.lf [109,110,144]) (.lf [74,111,112]) (.lf [113,114,148]) (.lf [78,115,116]) (.lf [117,118,152]) (.lf [82,119,120]) (.lf [121,122,156]) (.lf [86,123,124]))) (.n8 (.n8 (.lf [125,126,160]) (.lf [90,127,128]) (.lf [129,130,164]) (.lf [94,131,132]) (.lf [133,134,168]) (.lf [98,135,136]) (.lf [137,138,172]) (.lf [102,139,140])) (.n8 (.lf [141,142,176]) (.lf [106,108,143]) (.lf [145,146,180]) (.lf [110,147,148]) (.lf [149,150,184]) (.lf [114,151,152]) (.lf [153,154,188]) (.lf [118,155,156])) (.n8 (.lf [157,158,192]) (.lf [122,159,160]) (.lf [161,162,196]) (.lf [126,163,164]) (.lf [165,166,200]) (.lf [130,167,168]) (.lf [169,170,204]) (.lf [134,171,172])) (.n8 (.lf [173,174,208]) (.lf [138,175,176]) (.lf [177,178,212]) (.lf [142,144,179]) (.lf [181,182,216]) (.lf [146,183,184]) (.lf [185,186,220]) (.lf [150,187,188])) (.n8 (.lf [189,190,224]) (.lf [154,191,192]) (.lf [193,194,228]) (.lf [158,195,196]) (.lf [197,198,232]) (.lf [162,199,200]) (.lf [201,202,236]) (.lf [166,203,204])) (.n8 (.lf [205,206,240]) (.lf [170,207,208]) (.lf [209,210,244]) (.lf [174,211,212]) (.lf [213,214,248]) (.lf [178,180,215]) (.lf [217,218]) (.lf [182,219,220])) (.n8 (.lf [221,222]) (.lf [186,223,224]) (.lf [225,226]) (.lf [190,227,228]) (.lf [229,230]) (.lf [194,231,232]) (.lf [233,234]) (.lf [198,235,236])) (.n8 (.lf [237,238]) (.lf [202,239,240]) (.lf [241,242]) (.lf [206,243,244]) (.lf [245,246]) (.lf [210,247,248]) (.lf [249,250]) (.lf [214,216,251]))) (.n8 (.n8 (.lf [0,3,37]) (.lf [2,5]) (.lf [4,7,41]) (.lf [6,9]) (.lf [8,11,45]) (.lf [10,13]) (.lf [12,15,49]) (.lf [14,17])) (.n8 (.lf [16,19,53]) (.lf [18,21]) (.lf [20,23,57]) (.lf [22,25]) (.lf [24,27,61]) (.lf [26,29]) (.lf [28,31,65]) (.lf [30,33])) (.n8 (.lf [32,35,69]) (.lf [1,34]) (.lf [36,39,73]) (.lf [3,38,41]) (.lf [40,43,77]) (.lf [7,42,45]) (.lf [44,47,81]) (.lf [11,46,49])) (.n8 (.lf [48,51,85]) (.lf [15,50,53]) (.lf [52,55,89]) (.lf [19,54,57]) (.lf [56,59,93]) (.lf [23,58,61]) (.lf [60,63,97]) (.lf [27,62,65])) (.n8 (.lf [64,67,101]) (.lf [31,66,69]) (.lf [68,71,105]) (.lf [35,37,70]) (.lf [72,75,109]) (.lf [39,74,77]) (.lf [76,79,113]) (.lf [43,78,81])) (.n8 (.lf [80,83,117]) (.lf [47,82,85]) (.lf [84,87,121]) (.lf [51,86,89]) (.lf [88,91,125]) (.lf [55,90,93]) (.lf [92,95,129]) (.lf [59,94,97])) (.n8 (.lf [96,99,133]) (.lf [63,98,101]) (.lf [100,103,137]) (.lf [67,102,105]) (.lf [104,107,141]) (.lf [71,73,106]) (.lf [108,111,145]) (.lf [75,110,113])) (.n8 (.lf [112,115,149]) (.lf [79,114,117]) (.lf [116,119,153]) (.lf [83,118,121]) (.lf [120,123,157]) (.lf [87,122,125]) (.lf [124,127,161]) (.lf [91,126,129]))) (.n8 (.n8 (.lf [128,131,165]) (.lf [95,130,133]) (.lf [132,135,169]) (.lf [99,134,137]) (.lf [136,139,173]) (.lf [103,138,141]) (.lf [140,143,177]) (.lf [107,109,142])) (.n8 (.lf [144,147,181]) (.lf [111,146,149]) (.lf [148,151,185]) (.lf [115,150,153]) (.lf [152,155,189]) (.lf [119,154,157]) (.lf [156,159,193]) (.lf [123,158,161])) (.n8 (.lf [160,163,197]) (.lf [127,162,165]) (.lf [164,167,201]) (.lf [131,166,169]) (.lf [168,171,205]) (.lf [135,170,173]) (.lf [172,175,209]) (.lf [139,174,177])) (.n8 (.lf [176,179,213]) (.lf [143,145,178]) (.lf [180,183,217]) (.lf [147,182,185]) (.lf [184,187,221]) (.lf [151,186,189]) (.lf [188,191,225]) (.lf [155,190,193])) (.n8 (.lf [192,195,229]) (.lf [159,194,197]) (.lf [196,199,233]) (.lf [163,198,201]) (.lf [200,203,237]) (.lf [167,202,205]) (.lf [204,207,241]) (.lf [171,206,209])) (.n8 (.lf [208,211,245]) (.lf [175,210,213]) (.lf [212,215,249]) (.lf [179,181,214]) (.lf [216,219]) (.lf [183,218,221]) (.lf [220,223]) (.lf [187,222,225])) (.n8 (.lf [224,227]) (.lf [191,226,229]) (.lf [228,231]) (.lf [195,230,233]) (.lf [232,235]) (.lf [199,234,237]) (.lf [236,239]) (.lf [203,238,241])) (.n8 (.lf [240,243]) (.lf [207,242,245]) (.lf [244,247]) (.lf [211,246,249]) (.lf [248,251]) (.lf [215,217,250]) (.lf [0]) (.lf [0]))) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])

theorem ax_ok : chkAx8 7 18 0 9 3 axBx 0 64 = true := by decide +kernel

noncomputable def db0 : Bx8 := mk8 3 [0]
noncomputable def steps0 : List St := [
  ⟨.a .z .z .z,.a .z .z .b,.z, .z, .z,0,[2,36]⟩,⟨.a .z .a .b,.a .z .z .a,.z, .z, .a,9,[17,52]⟩,⟨.a .z .a .a,.d .z .z .a,.z, .z, .a,8,[15,52]⟩,⟨.d .z .z .a,.a .b .c .a,.z, .z, .b,26,[15,50]⟩,⟨.d .z .z .b,.a .b .c .z,.z, .z, .c,25,[15,48,85]⟩,⟨.a .z .a .z,.d .z .z .c,.z, .z, .c,7,[13,48,85]⟩,
  ⟨.a .z .z .g,.d .z .z .c,.z, .z, .d,6,[11,48,85]⟩,⟨.d .z .z .d,.a .b .b .g,.z, .z, .d,24,[11,46,85]⟩,⟨.a .z .e .c,.d .z .z .d,.z, .z, .e,42,[11,46,83]⟩,⟨.a .z .z .f,.d .z .z .e,.z, .z, .f,5,[9,44,46,83]⟩,⟨.d .z .z .f,.a .b .b .f,.z, .z, .f,23,[9,44,81,83]⟩,⟨.a .z .e .b,.d .z .z .f,.z, .z, .f,41,[9,44,81,116]⟩,
  ⟨.a .z .z .e,.d .z .z .f,.z, .z, .f,4,[7,44,81,116]⟩,⟨.d .z .z .f,.a .b .b .e,.z, .z, .f,22,[7,42,81,116]⟩,⟨.a .z .e .a,.d .z .z .f,.z, .z, .g,40,[7,42,79,116]⟩,⟨.d .z .z .g,.a .b .g .a,.z, .a, .z,58,[7,42,79,114]⟩,⟨.a .z .z .d,.d .z .a .z,.z, .a, .a,3,[5,40,42,79,114]⟩,⟨.d .z .a .a,.a .b .b .d,.z, .a, .a,21,[5,40,77,79,114]⟩,
  ⟨.a .z .e .z,.d .z .a .a,.z, .a, .a,39,[5,40,77,112,114]⟩,⟨.d .z .a .a,.a .b .g .z,.z, .a, .a,57,[5,40,77,112,149]⟩,⟨.a .z .z .c,.d .z .a .a,.z, .a, .a,2,[3,40,77,112,149]⟩,⟨.d .z .a .a,.a .b .b .c,.z, .a, .a,20,[3,38,77,112,149]⟩,⟨.a .z .d .g,.d .z .a .a,.z, .a, .a,38,[3,38,75,112,149]⟩,⟨.d .z .a .a,.a .b .f .g,.z, .a, .b,56,[3,38,75,110,149]⟩,
  ⟨.a .a .a .c,.d .z .a .b,.z, .a, .c,74,[3,38,75,110,147]⟩,⟨.d .z .z .z,.d .z .a .c,.z, .a, .c,1,[36,38,75,110,147]⟩,⟨.d .z .a .c,.a .b .b .b,.z, .a, .c,19,[36,73,75,110,147]⟩,⟨.a .z .d .f,.d .z .a .c,.z, .a, .c,37,[36,73,108,110,147]⟩,⟨.d .z .a .c,.a .b .f .f,.z, .a, .d,55,[36,73,108,145,147]⟩,⟨.a .a .a .b,.d .z .a .d,.z, .a, .e,73,[36,73,108,145,180]⟩,
  ⟨.a .z .z .z,.a .b .b .a,.z, .a, .f,0,[34]⟩,⟨.d .z .a .f,.a .b .d .c,.z, .a, .g,17,[37,70]⟩,⟨.d .z .a .e,.d .z .a .g,.z, .a, .e,18,[70,73,108,145,180]⟩,⟨.a .z .f .g,.d .z .a .e,.z, .a, .e,36,[70,107,108,145,180]⟩,⟨.d .z .a .e,.a .c .z .g,.z, .a, .e,54,[70,107,142,145,180]⟩,⟨.a .a .c .c,.d .z .a .e,.z, .b, .z,72,[70,107,142,179,180]⟩,
  ⟨.d .z .b .z,.a .c .e .c,.z, .b, .a,90,[70,107,142,179,214]⟩,⟨.d .z .b .a,.a .b .d .b,.z, .b, .b,35,[68,105,107,142,179,214]⟩,⟨.a .z .f .f,.d .z .b .b,.z, .b, .b,53,[68,105,140,142,179,214]⟩,⟨.d .z .b .b,.a .c .z .f,.z, .b, .b,71,[68,105,140,177,179,214]⟩,⟨.a .a .c .b,.d .z .b .b,.z, .b, .b,89,[68,105,140,177,212,214]⟩,⟨.d .z .b .b,.a .c .e .b,.z, .b, .b,107,[68,105,140,177,212,249]⟩,
  ⟨.d .z .a .f,.a .b .b .z,.z, .a, .f,17,[32,69]⟩,⟨.d .z .a .f,.a .b .a .g,.z, .a, .f,16,[30,69]⟩,⟨.d .z .a .f,.a .b .d .a,.z, .b, .c,15,[66,69]⟩,⟨.d .z .b .b,.d .z .b .c,.z, .b, .b,34,[66,105,140,177,212,249]⟩,⟨.a .z .f .e,.d .z .b .b,.z, .b, .b,52,[66,103,140,177,212,249]⟩,⟨.d .z .b .b,.a .c .z .e,.z, .b, .b,70,[66,103,138,177,212,249]⟩,
  ⟨.a .a .c .a,.d .z .b .b,.z, .b, .b,88,[66,103,138,175,212,249]⟩,⟨.d .z .b .b,.a .c .e .a,.z, .b, .d,106,[66,103,138,175,210,249]⟩,⟨.a .a .g .e,.d .z .b .d,.z, .b, .d,124,[66,103,138,175,210,247]⟩,⟨.a .c .g .b,.a .c .e .z,.z, .b, .e,122,[208,211,247]⟩,⟨.d .z .b .d,.d .z .b .e,.z, .b, .d,105,[66,103,138,175,208,247]⟩,⟨.a .a .c .z,.d .z .b .d,.z, .b, .f,87,[66,103,138,173,208,247]⟩,
  ⟨.d .z .b .f,.a .c .z .d,.z, .b, .f,69,[66,103,136,173,208,247]⟩,⟨.a .z .f .d,.d .z .b .f,.z, .b, .g,51,[66,101,136,173,208,247]⟩,⟨.d .z .b .g,.a .b .d .z,.z, .c, .z,33,[64,101,136,173,208,247]⟩,⟨.a .a .g .d,.d .z .c .z,.z, .c, .z,123,[64,101,136,173,208,245]⟩,⟨.a .z .d .b,.a .z .f .d,.z, .c, .a,50,[65,66,102,136]⟩,⟨.d .z .c .a,.d .z .b .f,.z, .b, .f,51,[65,66,136,173,208,247]⟩,
  ⟨.a .a .g .d,.d .z .b .f,.z, .b, .f,123,[65,66,136,173,208,245]⟩,⟨.a .z .d .c,.d .z .a .f,.z, .a, .f,34,[30,67]⟩,⟨.d .z .a .f,.a .b .a .f,.z, .c, .b,15,[28,65,67]⟩,⟨.d .z .b .f,.d .z .c .b,.z, .b, .f,33,[28,65,136,173,208,245]⟩,⟨.a .b .a .e,.a .b .c .g,.z, .c, .c,13,[29,62,65]⟩,⟨.d .z .b .f,.d .z .c .c,.z, .b, .f,14,[62,65,136,173,208,245]⟩,
  ⟨.d .z .c .z,.d .z .b .f,.z, .b, .f,32,[62,101,136,173,208,245]⟩,⟨.a .z .f .c,.d .z .b .f,.z, .b, .f,50,[62,99,136,173,208,245]⟩,⟨.d .z .b .f,.a .c .z .c,.z, .b, .f,68,[62,99,134,173,208,245]⟩,⟨.a .a .b .g,.d .z .b .f,.z, .b, .f,86,[62,99,134,171,208,245]⟩,⟨.d .z .b .f,.a .c .d .g,.z, .b, .f,104,[62,99,134,171,206,245]⟩,⟨.a .a .g .c,.d .z .b .f,.z, .b, .f,122,[62,99,134,171,206,243]⟩,
  ⟨.a .c .g .z,.a .c .d .f,.z, .c, .z,120,[204,207,243]⟩,⟨.d .z .b .f,.d .z .c .z,.z, .b, .f,103,[62,99,134,171,204,243]⟩,⟨.a .a .b .f,.d .z .b .f,.z, .b, .f,85,[62,99,134,169,204,243]⟩,⟨.d .z .b .f,.a .c .z .b,.z, .b, .f,67,[62,99,132,169,204,243]⟩,⟨.a .z .f .b,.d .z .b .f,.z, .c, .d,49,[62,97,132,169,204,243]⟩,⟨.d .z .c .d,.a .b .c .f,.z, .c, .d,31,[60,97,132,169,204,243]⟩,
  ⟨.a .a .g .b,.d .z .c .d,.z, .c, .d,121,[60,97,132,169,204,241]⟩,⟨.a .z .d .z,.a .z .f .b,.z, .c, .e,48,[61,62,98,132]⟩,⟨.d .z .c .e,.d .z .b .f,.z, .b, .f,49,[61,62,132,169,204,243]⟩,⟨.a .a .g .d,.d .z .b .g,.z, .b, .g,123,[66,101,136,173,208,245]⟩,⟨.a .b .d .z,.d .z .c .b,.z, .c, .f,32,[28,67,101]⟩,⟨.d .z .b .g,.d .z .c .f,.z, .b, .g,33,[28,101,136,173,208,245]⟩,
  ⟨.d .z .b .g,.a .b .a .e,.z, .b, .g,14,[26,101,136,173,208,245]⟩,⟨.a .z .d .b,.d .z .a .f,.z, .a, .f,33,[30,65,100]⟩,⟨.d .z .a .f,.a .b .a .f,.z, .a, .f,15,[28,65,100]⟩,⟨.d .z .a .f,.a .b .a .e,.z, .a, .f,14,[26,65,100]⟩,⟨.a .z .d .a,.d .z .a .f,.z, .a, .f,32,[26,63,100]⟩,⟨.d .z .a .f,.d .z .b .g,.z, .b, .g,50,[26,63,136,173,208,245]⟩,
  ⟨.d .z .a .f,.a .b .f .a,.z, .c, .g,50,[26,63,98]⟩,⟨.d .z .c .g,.a .c .z .c,.z, .d, .z,49,[26,63,134,137]⟩,⟨.d .z .b .g,.d .z .d .z,.z, .b, .g,68,[26,63,134,173,208,245]⟩,⟨.a .a .b .g,.d .z .b .g,.z, .b, .g,86,[26,63,134,171,208,245]⟩,⟨.d .z .b .g,.a .c .d .g,.z, .b, .g,104,[26,63,134,171,206,245]⟩,⟨.a .a .g .c,.d .z .b .g,.z, .b, .g,122,[26,63,134,171,206,243]⟩,
  ⟨.d .z .b .g,.d .z .c .z,.z, .b, .g,103,[26,63,134,171,204,243]⟩,⟨.a .a .b .f,.d .z .b .g,.z, .b, .g,85,[26,63,134,169,204,243]⟩,⟨.d .z .b .g,.a .c .z .b,.z, .b, .g,67,[26,63,132,169,204,243]⟩,⟨.d .z .b .f,.d .z .b .g,.z, .b, .f,31,[26,61,132,169,204,243]⟩,⟨.d .z .b .f,.a .b .a .d,.z, .b, .f,13,[24,61,132,169,204,243]⟩,⟨.a .a .g .b,.d .z .b .f,.z, .b, .f,121,[24,61,132,169,204,241]⟩,
  ⟨.a .b .a .c,.a .b .c .e,.z, .b, .g,11,[25,58,61]⟩,⟨.d .z .b .f,.d .z .b .g,.z, .d, .a,12,[58,61,132,169,204,241]⟩,⟨.d .z .c .d,.d .z .d .a,.z, .c, .d,30,[58,97,132,169,204,241]⟩,⟨.a .z .f .a,.d .z .c .d,.z, .c, .d,48,[58,95,132,169,204,241]⟩,⟨.d .z .c .d,.a .c .z .a,.z, .c, .d,66,[58,95,130,169,204,241]⟩,⟨.a .a .b .e,.d .z .c .d,.z, .c, .d,84,[58,95,130,167,204,241]⟩,
  ⟨.d .z .c .d,.a .c .d .e,.z, .c, .d,102,[58,95,130,167,202,241]⟩,⟨.a .a .g .a,.d .z .c .d,.z, .c, .d,120,[58,95,130,167,202,239]⟩,⟨.d .z .b .f,.a .b .a .c,.z, .b, .f,12,[22,61,132,169,204,241]⟩,⟨.a .z .c .g,.d .z .b .f,.z, .b, .f,30,[22,59,132,169,204,241]⟩,⟨.d .z .c .g,.a .b .a .d,.z, .d, .a,13,[24,61,63,98]⟩,⟨.a .z .d .z,.d .z .d .a,.z, .d, .a,31,[24,61,96,98]⟩,
  ⟨.d .z .d .a,.a .b .f .z,.z, .d, .a,49,[24,61,96,133]⟩,⟨.d .z .d .a,.a .b .a .c,.z, .d, .a,12,[22,61,96,133]⟩,⟨.a .z .c .g,.d .z .d .a,.z, .d, .a,30,[22,59,96,133]⟩,⟨.a .b .e .g,.a .c .z .a,.z, .d, .b,47,[59,97,130,133]⟩,⟨.d .z .d .a,.d .z .d .b,.z, .d, .b,48,[22,59,130,133]⟩,⟨.d .z .b .f,.d .z .d .b,.z, .d, .c,66,[22,59,130,169,204,241]⟩,
  ⟨.a .a .b .e,.d .z .d .c,.z, .d, .c,84,[22,59,130,167,204,241]⟩,⟨.d .z .d .c,.a .c .d .e,.z, .d, .c,102,[22,59,130,167,202,241]⟩,⟨.a .a .g .a,.d .z .d .c,.z, .d, .c,120,[22,59,130,167,202,239]⟩,⟨.a .b .a .a,.a .z .z .a,.z, .d, .d,9,[21]⟩,⟨.a .b .a .b,.d .z .d .d,.z, .d, .d,10,[23,57]⟩,⟨.a .b .c .d,.d .z .d .d,.z, .d, .e,28,[23,59,93]⟩,
  ⟨.d .z .d .c,.d .z .d .e,.z, .d, .f,11,[59,93,130,167,202,239]⟩,⟨.d .z .c .d,.d .z .d .f,.z, .c, .d,29,[93,95,130,167,202,239]⟩,⟨.a .z .f .z,.d .z .c .d,.z, .c, .d,47,[93,128,130,167,202,239]⟩,⟨.d .z .c .d,.a .c .z .z,.z, .c, .d,65,[93,128,165,167,202,239]⟩,⟨.a .a .b .d,.d .z .c .d,.z, .c, .d,83,[93,128,165,200,202,239]⟩,⟨.a .c .f .f,.a .c .d .d,.z, .d, .f,118,[200,203,239]⟩,
  ⟨.d .z .c .d,.d .z .d .f,.z, .c, .d,101,[93,128,165,200,239]⟩,⟨.a .a .g .z,.d .z .c .d,.z, .c, .d,119,[93,128,165,200,237]⟩,⟨.d .z .c .d,.a .b .g .g,.z, .c, .d,64,[91,93,126,165,200,237]⟩,⟨.a .a .b .c,.d .z .c .d,.z, .d, .g,82,[91,93,126,163,200,237]⟩,⟨.d .z .d .g,.a .c .d .c,.z, .d, .g,100,[91,93,126,163,198,237]⟩,⟨.a .a .f .g,.d .z .d .g,.z, .d, .g,118,[91,93,126,163,198,235]⟩,
  ⟨.a .z .e .g,.d .z .d .g,.z, .d, .g,46,[54,91,126,163,198,235]⟩,⟨.a .c .f .d,.a .c .d .b,.z, .e, .z,116,[196,199,235]⟩,⟨.d .z .d .g,.d .z .e .z,.z, .d, .g,99,[54,91,126,163,196,235]⟩,⟨.a .a .b .b,.d .z .d .g,.z, .d, .g,81,[54,91,126,161,196,235]⟩,⟨.d .z .d .g,.a .b .g .f,.z, .d, .g,63,[54,91,124,161,196,235]⟩,⟨.a .z .c .d,.a .z .e .f,.z, .e, .a,44,[53,54,90,124]⟩,
  ⟨.d .z .e .a,.d .z .d .g,.z, .e, .a,45,[53,54,124,161,196,235]⟩,⟨.d .z .d .c,.d .z .d .d,.z, .d, .c,11,[57,59,130,167,202,239]⟩,⟨.a .z .c .f,.d .z .d .c,.z, .d, .c,29,[57,92,130,167,202,239]⟩,⟨.d .z .d .a,.a .b .e .g,.z, .d, .a,48,[22,59,94,133]⟩,⟨.a .a .z .c,.d .z .d .a,.z, .e, .b,66,[22,59,94,131]⟩,⟨.d .z .e .b,.d .z .d .d,.z, .e, .b,11,[57,59,94,131]⟩,
  ⟨.a .z .c .f,.d .z .e .b,.z, .e, .b,29,[57,92,94,131]⟩,⟨.a .c .z .z,.a .b .e .f,.z, .e, .c,64,[92,95,131,165]⟩,⟨.d .z .e .b,.d .z .e .c,.z, .e, .c,47,[57,92,131,165]⟩,⟨.d .z .d .c,.d .z .e .c,.z, .d, .c,65,[57,92,165,167,202,239]⟩,⟨.a .a .b .d,.d .z .d .c,.z, .d, .c,83,[57,92,165,200,202,239]⟩,⟨.d .z .d .c,.d .z .d .f,.z, .d, .c,101,[57,92,165,200,239]⟩,
  ⟨.a .a .g .z,.d .z .d .c,.z, .d, .c,119,[57,92,165,200,237]⟩,⟨.a .z .c .e,.a .z .z .a,.z, .e, .d,9,[55,56]⟩,⟨.a .z .e .g,.d .z .e .d,.z, .e, .e,27,[56,91,92]⟩,⟨.d .z .e .e,.d .z .d .c,.z, .e, .f,28,[91,92,165,200,237]⟩,⟨.d .z .e .f,.d .z .c .d,.z, .c, .d,46,[91,126,165,200,237]⟩,⟨.a .a .b .c,.d .z .c .d,.z, .c, .d,82,[91,126,163,200,237]⟩,
  ⟨.d .z .c .d,.a .c .d .c,.z, .c, .d,100,[91,126,163,198,237]⟩,⟨.a .a .f .g,.d .z .c .d,.z, .c, .d,118,[91,126,163,198,235]⟩,⟨.d .z .c .d,.d .z .e .z,.z, .c, .d,99,[91,126,163,196,235]⟩,⟨.a .a .b .b,.d .z .c .d,.z, .c, .d,81,[91,126,161,196,235]⟩,⟨.d .z .c .d,.a .b .g .f,.z, .e, .f,63,[91,124,161,196,235]⟩,⟨.d .z .e .d,.d .z .d .c,.z, .d, .c,28,[55,92,165,200,237]⟩,
  ⟨.d .z .d .c,.a .b .e .e,.z, .d, .c,46,[55,90,165,200,237]⟩,⟨.d .z .e .b,.a .b .e .f,.z, .e, .b,47,[57,92,129,131]⟩,⟨.a .a .z .b,.d .z .e .b,.z, .e, .g,65,[57,92,129,164]⟩,⟨.d .z .e .d,.d .z .e .g,.z, .e, .g,28,[55,92,129,164]⟩,⟨.d .z .e .g,.a .b .e .e,.z, .e, .g,46,[55,90,129,164]⟩,⟨.a .a .b .c,.a .a .z .a,.z, .f, .z,63,[90,128,163,164]⟩,
  ⟨.d .z .f .z,.d .z .e .g,.z, .f, .z,64,[55,90,163,164]⟩,⟨.d .z .f .z,.d .z .d .c,.z, .d, .c,82,[55,90,163,200,237]⟩,⟨.d .z .d .c,.a .c .d .c,.z, .d, .c,100,[55,90,163,198,237]⟩,⟨.a .a .f .g,.d .z .d .c,.z, .d, .c,118,[55,90,163,198,235]⟩,⟨.d .z .d .c,.d .z .e .z,.z, .d, .c,99,[55,90,163,196,235]⟩,⟨.a .a .b .b,.d .z .d .c,.z, .d, .c,81,[55,90,161,196,235]⟩,
  ⟨.d .z .d .c,.d .z .e .f,.z, .e, .f,45,[55,124,161,196,235]⟩,⟨.d .z .e .a,.d .z .e .f,.z, .e, .a,27,[53,124,161,196,235]⟩,⟨.a .a .f .f,.d .z .e .a,.z, .e, .a,117,[53,124,161,196,233]⟩,⟨.a .z .e .f,.d .z .d .g,.z, .d, .g,45,[54,89,124,161,196,235]⟩,⟨.d .z .d .g,.a .b .c .b,.z, .d, .g,27,[52,89,124,161,196,235]⟩,⟨.a .a .f .f,.d .z .d .g,.z, .d, .g,117,[52,89,124,161,196,233]⟩,
  ⟨.a .z .c .c,.d .z .z .a,.z, .z, .a,7,[51,52]⟩,⟨.a .z .e .e,.d .z .z .a,.z, .e, .f,25,[52,87,88]⟩,⟨.d .z .e .f,.d .z .d .g,.z, .d, .g,44,[52,87,124,161,196,233]⟩,⟨.d .z .d .g,.d .z .e .a,.z, .d, .g,26,[87,124,161,196,233]⟩,⟨.d .z .d .g,.a .b .g .e,.z, .d, .g,62,[87,122,161,196,233]⟩,⟨.a .a .b .a,.d .z .d .g,.z, .d, .g,80,[87,122,159,196,233]⟩,
  ⟨.d .z .d .g,.a .c .d .a,.z, .d, .g,98,[87,122,159,194,233]⟩,⟨.a .a .f .e,.d .z .d .g,.z, .d, .g,116,[87,122,159,194,231]⟩,⟨.a .c .f .b,.a .c .d .z,.z, .e, .a,114,[192,195,231]⟩,⟨.d .z .d .g,.d .z .e .a,.z, .d, .g,97,[87,122,159,192,231]⟩,⟨.a .a .b .z,.d .z .d .g,.z, .d, .g,79,[87,122,157,192,231]⟩,⟨.a .b .g .d,.a .b .e .b,.z, .f, .a,60,[84,87,123,157]⟩,
  ⟨.d .z .d .g,.d .z .f .a,.z, .f, .b,61,[84,87,157,192,231]⟩,⟨.a .b .g .f,.a .b .e .d,.z, .f, .c,62,[88,91,127,161]⟩,⟨.d .z .c .d,.d .z .f .c,.z, .c, .d,63,[88,91,161,196,235]⟩,⟨.d .z .d .c,.d .z .c .d,.z, .c, .d,45,[55,88,161,196,235]⟩,⟨.a .z .c .d,.d .z .c .d,.z, .c, .d,27,[53,88,161,196,235]⟩,⟨.a .a .f .f,.d .z .c .d,.z, .c, .d,117,[53,88,161,196,233]⟩,
  ⟨.d .z .z .a,.d .z .c .d,.z, .c, .d,26,[51,88,161,196,233]⟩,⟨.d .z .c .d,.a .b .e .c,.z, .c, .d,44,[51,86,161,196,233]⟩,⟨.d .z .b .f,.d .z .d .a,.z, .b, .f,66,[22,59,94,169,204,241]⟩,⟨.a .a .b .e,.a .a .z .c,.z, .d, .c,65,[94,132,167,168]⟩,⟨.d .z .d .c,.d .z .d .a,.z, .d, .c,66,[22,59,94,167,168]⟩,⟨.d .z .d .c,.d .z .b .f,.z, .b, .f,84,[22,59,94,167,204,241]⟩,
  ⟨.d .z .b .f,.a .c .d .e,.z, .b, .f,102,[22,59,94,167,202,241]⟩,⟨.a .a .g .a,.d .z .b .f,.z, .b, .f,120,[22,59,94,167,202,239]⟩,⟨.d .z .b .f,.d .z .d .d,.z, .b, .f,11,[57,59,94,167,202,239]⟩,⟨.a .z .c .f,.d .z .b .f,.z, .b, .f,29,[57,92,94,167,202,239]⟩,⟨.d .z .b .f,.a .b .e .f,.z, .b, .f,47,[57,92,129,167,202,239]⟩,⟨.a .a .z .b,.a .a .b .d,.z, .f, .d,82,[129,130,166,200]⟩,
  ⟨.d .z .f .d,.d .z .e .b,.z, .e, .b,65,[57,92,129,166,200]⟩,⟨.d .z .e .b,.d .z .b .f,.z, .b, .f,83,[57,92,129,200,202,239]⟩,⟨.d .z .b .f,.d .z .d .f,.z, .b, .f,101,[57,92,129,200,239]⟩,⟨.a .a .g .z,.d .z .b .f,.z, .b, .f,119,[57,92,129,200,237]⟩,⟨.d .z .e .d,.d .z .b .f,.z, .b, .f,28,[55,92,129,200,237]⟩,⟨.d .z .b .f,.a .b .e .e,.z, .b, .f,46,[55,90,129,200,237]⟩,
  ⟨.a .a .z .a,.d .z .b .f,.z, .b, .f,64,[55,90,127,200,237]⟩,⟨.a .a .z .a,.d .z .e .g,.z, .e, .g,64,[55,90,127,164]⟩,⟨.a .c .b .a,.a .c .d .c,.z, .f, .e,81,[127,165,198,201]⟩,⟨.d .z .e .g,.d .z .f .e,.z, .f, .f,82,[55,90,127,198,201]⟩,⟨.d .z .b .f,.d .z .f .f,.z, .b, .f,100,[55,90,127,198,237]⟩,⟨.a .a .f .g,.d .z .b .f,.z, .b, .f,118,[55,90,127,198,235]⟩,
  ⟨.d .z .e .g,.a .c .b .a,.z, .f, .f,82,[55,90,127,162]⟩,⟨.d .z .e .z,.a .c .b .z,.z, .f, .g,98,[160,163,199,235]⟩,⟨.d .z .f .f,.d .z .f .g,.z, .g, .z,81,[55,90,127,160,199,235]⟩,⟨.d .z .b .f,.d .z .g .z,.z, .b, .f,99,[55,90,127,160,235]⟩,⟨.a .a .z .z,.d .z .b .f,.z, .b, .f,63,[55,90,125,160,235]⟩,⟨.d .z .b .f,.a .b .e .d,.z, .b, .f,45,[55,88,125,160,235]⟩,
  ⟨.a .z .c .d,.d .z .b .f,.z, .b, .f,27,[53,88,125,160,235]⟩,⟨.a .a .f .f,.d .z .b .f,.z, .b, .f,117,[53,88,125,160,233]⟩,⟨.d .z .z .a,.d .z .b .f,.z, .b, .f,26,[51,88,125,160,233]⟩,⟨.d .z .b .f,.a .b .e .c,.z, .b, .f,44,[51,86,125,160,233]⟩,⟨.a .a .b .a,.a .z .g .g,.z, .g, .z,61,[86,124,159,160]⟩,⟨.d .z .g .z,.d .z .b .f,.z, .g, .a,62,[51,86,159,160,233]⟩,
  ⟨.d .z .g .a,.d .z .c .d,.z, .g, .a,80,[51,86,159,196,233]⟩,⟨.d .z .g .a,.a .c .d .a,.z, .g, .a,98,[51,86,159,194,233]⟩,⟨.a .a .f .e,.d .z .g .a,.z, .g, .a,116,[51,86,159,194,231]⟩,⟨.d .z .g .a,.d .z .e .a,.z, .g, .a,97,[51,86,159,192,231]⟩,⟨.a .a .b .z,.d .z .g .a,.z, .g, .b,79,[51,86,157,192,231]⟩,⟨.d .z .g .b,.d .z .f .b,.z, .f, .b,43,[51,84,157,192,231]⟩,
  ⟨.d .z .f .b,.a .b .c .z,.z, .g, .b,42,[48,51,157,192,231]⟩,⟨.a .a .f .d,.d .z .g .b,.z, .g, .b,115,[48,51,157,192,229]⟩,⟨.a .z .a .z,.d .z .z .b,.z, .z, .b,7,[13,48,50]⟩,⟨.d .z .z .b,.d .z .g .b,.z, .g, .b,25,[13,48,157,192,229]⟩,⟨.a .z .c .a,.a .z .z .g,.z, .g, .c,5,[12,47,48]⟩,⟨.d .z .g .c,.d .z .g .b,.z, .g, .b,6,[47,48,157,192,229]⟩,
  ⟨.a .z .c .b,.d .z .f .b,.z, .g, .d,25,[49,84,157,192,231]⟩,⟨.a .a .f .d,.d .z .g .d,.z, .g, .d,115,[49,84,157,192,229]⟩,⟨.d .z .g .b,.d .z .g .d,.z, .g, .b,24,[47,84,157,192,229]⟩,⟨.d .z .g .b,.a .b .e .a,.z, .g, .d,42,[47,82,157,192,229]⟩,⟨.a .z .g .g,.d .z .b .f,.z, .b, .f,62,[51,86,123,160,233]⟩,⟨.d .z .b .f,.d .z .c .d,.z, .c, .d,80,[51,86,123,196,233]⟩,
  ⟨.a .z .c .d,.d .z .f .f,.z, .f, .f,27,[53,88,90,127,162]⟩,⟨.d .z .f .f,.a .b .e .d,.z, .f, .f,45,[53,88,125,127,162]⟩,⟨.a .a .z .z,.d .z .f .f,.z, .f, .f,63,[53,88,125,160,162]⟩,⟨.d .z .f .f,.a .c .b .z,.z, .f, .f,81,[53,88,125,160,197]⟩,⟨.d .z .z .a,.d .z .f .f,.z, .f, .f,26,[51,88,125,160,197]⟩,⟨.d .z .f .f,.a .b .e .c,.z, .f, .f,44,[51,86,125,160,197]⟩,
  ⟨.a .z .g .g,.d .z .f .f,.z, .f, .f,62,[51,86,123,160,197]⟩,⟨.a .c .a .g,.a .c .d .a,.z, .g, .e,79,[123,161,194,197]⟩,⟨.d .z .f .f,.d .z .g .e,.z, .g, .f,80,[51,86,123,194,197]⟩,⟨.d .z .c .d,.d .z .g .f,.z, .c, .d,98,[51,86,123,194,233]⟩,⟨.a .a .f .e,.d .z .c .d,.z, .c, .d,116,[51,86,123,194,231]⟩,⟨.d .z .f .f,.a .c .a .g,.z, .f, .f,80,[51,86,123,158,197]⟩,
  ⟨.a .a .d .c,.d .z .f .f,.z, .g, .f,98,[51,86,123,158,195]⟩,⟨.d .z .e .a,.a .c .a .f,.z, .g, .g,96,[156,159,195,231]⟩,⟨.d .z .g .f,.d .z .g .g,.a, .z, .z,79,[51,86,123,156,195,231]⟩,⟨.d .z .c .d,.d .a .z .z,.z, .c, .d,97,[51,86,123,156,231]⟩,⟨.a .z .g .f,.d .z .c .d,.z, .c, .d,61,[51,86,121,156,231]⟩,⟨.a .b .e .b,.a .b .c .z,.a, .z, .z,42,[48,51,87,121]⟩,
  ⟨.d .z .c .d,.d .a .z .z,.a, .z, .a,43,[48,51,121,156,231]⟩,⟨.a .a .f .d,.d .a .z .a,.a, .z, .a,115,[48,51,121,156,229]⟩,⟨.d .z .z .b,.d .a .z .a,.a, .z, .a,25,[13,48,121,156,229]⟩,⟨.d .z .g .c,.d .a .z .a,.a, .z, .a,6,[47,48,121,156,229]⟩,⟨.d .z .c .d,.a .b .e .b,.z, .c, .d,43,[51,84,121,156,231]⟩,⟨.a .z .c .b,.d .z .c .d,.a, .z, .b,25,[49,84,121,156,231]⟩,
  ⟨.a .a .f .d,.d .a .z .b,.a, .z, .b,115,[49,84,121,156,229]⟩,⟨.d .a .z .a,.d .a .z .b,.a, .z, .a,24,[47,84,121,156,229]⟩,⟨.d .a .z .a,.a .b .e .a,.a, .z, .a,42,[47,82,121,156,229]⟩,⟨.a .a .a .g,.a .z .g .e,.a, .z, .b,59,[82,120,155,156]⟩,⟨.d .a .z .b,.d .a .z .a,.a, .z, .c,60,[47,82,155,156,229]⟩,⟨.d .a .z .c,.d .z .g .d,.z, .g, .d,78,[47,82,155,192,229]⟩,
  ⟨.d .z .g .d,.a .c .c .g,.z, .g, .d,96,[47,82,155,190,229]⟩,⟨.a .a .f .c,.d .z .g .d,.z, .g, .d,114,[47,82,155,190,227]⟩,⟨.a .c .f .z,.a .c .c .f,.a, .z, .c,112,[188,191,227]⟩,⟨.d .z .g .d,.d .a .z .c,.z, .g, .d,95,[47,82,155,188,227]⟩,⟨.a .a .a .f,.d .z .g .d,.z, .g, .d,77,[47,82,153,188,227]⟩,⟨.a .z .e .c,.d .z .g .b,.z, .g, .b,23,[83,84,157,192,229]⟩,
  ⟨.d .z .d .g,.a .b .g .d,.z, .d, .g,61,[87,120,157,192,231]⟩,⟨.a .z .e .d,.d .z .d .g,.z, .d, .g,43,[85,120,157,192,231]⟩,⟨.a .a .f .d,.d .z .d .g,.z, .d, .g,115,[85,120,157,192,229]⟩,⟨.d .z .g .b,.d .z .d .g,.z, .d, .g,42,[83,120,157,192,229]⟩,⟨.d .z .d .g,.a .b .g .c,.z, .d, .g,60,[83,118,157,192,229]⟩,⟨.a .a .a .g,.d .z .d .g,.z, .d, .g,78,[83,118,155,192,229]⟩,
  ⟨.d .z .d .g,.a .c .c .g,.z, .d, .g,96,[83,118,155,190,229]⟩,⟨.a .a .f .c,.d .z .d .g,.z, .d, .g,114,[83,118,155,190,227]⟩,⟨.d .z .d .g,.d .a .z .c,.z, .d, .g,95,[83,118,155,188,227]⟩,⟨.a .a .a .f,.d .z .d .g,.z, .d, .g,77,[83,118,153,188,227]⟩,⟨.a .b .g .b,.a .b .e .z,.z, .g, .b,58,[80,83,119,153]⟩,⟨.d .z .d .g,.d .z .g .b,.a, .z, .d,59,[80,83,153,188,227]⟩,
  ⟨.d .z .g .d,.d .a .z .d,.z, .g, .d,41,[47,80,153,188,227]⟩,⟨.d .z .g .d,.a .b .b .f,.a, .z, .d,40,[44,47,153,188,227]⟩,⟨.a .a .f .d,.d .z .f .b,.z, .f, .b,115,[51,84,157,192,229]⟩,⟨.d .z .z .b,.a .z .c .b,.a, .z, .e,24,[13,50,84]⟩,⟨.d .a .z .e,.d .z .f .b,.z, .f, .b,25,[13,84,157,192,229]⟩,⟨.a .z .z .g,.d .z .f .b,.z, .f, .b,6,[11,84,157,192,229]⟩,
  ⟨.d .z .f .b,.d .z .z .d,.z, .f, .b,42,[11,46,157,192,229]⟩,⟨.a .a .f .d,.d .z .c .d,.z, .c, .d,115,[51,84,121,156,229]⟩,⟨.d .a .z .e,.d .z .c .d,.z, .c, .d,25,[13,84,121,156,229]⟩,⟨.a .z .z .g,.d .z .c .d,.z, .c, .d,6,[11,84,121,156,229]⟩,⟨.d .z .c .d,.d .z .z .d,.z, .c, .d,42,[11,46,121,156,229]⟩,⟨.d .a .z .b,.d .z .z .e,.a, .z, .b,41,[11,46,120,155,156]⟩,
  ⟨.d .a .z .b,.d .z .c .d,.a, .z, .b,60,[11,46,155,156,229]⟩,⟨.d .a .z .b,.d .z .f .b,.z, .f, .b,78,[11,46,155,192,229]⟩,⟨.d .z .f .b,.a .c .c .g,.z, .f, .b,96,[11,46,155,190,229]⟩,⟨.a .a .f .c,.d .z .f .b,.z, .f, .b,114,[11,46,155,190,227]⟩,⟨.d .z .f .b,.d .a .z .c,.z, .f, .b,95,[11,46,155,188,227]⟩,⟨.a .a .a .f,.d .z .f .b,.z, .f, .b,77,[11,46,153,188,227]⟩,
  ⟨.d .z .f .b,.d .a .z .d,.z, .f, .b,23,[11,44,153,188,227]⟩,⟨.a .z .z .f,.d .z .f .b,.z, .f, .b,5,[9,44,153,188,227]⟩,⟨.a .a .f .b,.d .z .f .b,.z, .f, .b,113,[9,44,153,188,225]⟩,⟨.a .z .b .g,.a .z .z .e,.a, .z, .b,3,[8,43,44]⟩,⟨.d .a .z .b,.d .z .f .b,.a, .z, .d,4,[43,44,153,188,225]⟩,⟨.a .z .c .z,.d .z .g .d,.z, .g, .d,23,[45,80,153,188,227]⟩,
  ⟨.a .a .f .b,.d .z .g .d,.z, .g, .d,113,[45,80,153,188,225]⟩,⟨.d .a .z .d,.d .z .g .d,.z, .g, .d,22,[43,80,153,188,225]⟩,⟨.d .z .g .d,.a .b .d .g,.a, .z, .d,40,[43,78,153,188,225]⟩,⟨.a .z .e .a,.d .z .g .d,.z, .g, .d,21,[79,80,153,188,225]⟩,⟨.d .z .d .g,.a .b .g .b,.z, .d, .g,59,[83,116,153,188,227]⟩,⟨.a .z .e .b,.d .z .d .g,.z, .d, .g,41,[81,116,153,188,227]⟩,
  ⟨.a .a .f .b,.d .z .d .g,.z, .d, .g,113,[81,116,153,188,225]⟩,⟨.d .z .g .d,.d .z .d .g,.z, .d, .g,40,[79,116,153,188,225]⟩,⟨.d .z .d .g,.a .b .g .a,.z, .d, .g,58,[79,114,153,188,225]⟩,⟨.d .a .z .d,.d .z .d .g,.z, .g, .d,39,[43,114,153,188,225]⟩,⟨.a .z .z .e,.d .z .f .b,.z, .f, .b,4,[7,44,153,188,225]⟩,⟨.d .z .f .b,.a .b .b .e,.z, .f, .b,22,[7,42,153,188,225]⟩,
  ⟨.d .z .f .b,.d .z .g .d,.a, .z, .f,21,[7,114,153,188,225]⟩,⟨.a .a .a .e,.d .a .z .f,.a, .z, .f,76,[7,114,151,188,225]⟩,⟨.d .a .z .f,.a .c .c .e,.a, .z, .f,94,[7,114,151,186,225]⟩,⟨.a .a .f .a,.d .a .z .f,.a, .z, .f,112,[7,114,151,186,223]⟩,⟨.a .c .e .f,.a .c .c .d,.a, .z, .g,110,[184,187,223]⟩,⟨.d .a .z .f,.d .a .z .g,.a, .z, .f,93,[7,114,151,184,223]⟩,
  ⟨.a .a .a .d,.d .a .z .f,.a, .a, .z,75,[7,114,149,184,223]⟩,⟨.d .z .b .f,.a .c .a .g,.z, .b, .f,80,[51,86,123,158,233]⟩,⟨.a .a .f .e,.a .a .d .c,.a, .a, .a,97,[158,196,231,232]⟩,⟨.d .a .a .a,.d .z .f .f,.z, .f, .f,98,[51,86,123,158,231,232]⟩,⟨.d .z .f .f,.d .z .b .f,.z, .b, .f,116,[51,86,123,158,231]⟩,⟨.a .z .g .f,.a .a .b .z,.z, .f, .f,78,[121,122,158,192]⟩,
  ⟨.d .z .f .f,.d .z .b .f,.z, .f, .f,61,[51,86,121,158,192,231]⟩,⟨.d .z .f .f,.d .z .g .a,.z, .f, .f,79,[51,86,121,192,231]⟩,⟨.d .z .f .f,.a .b .e .b,.z, .g, .a,43,[51,84,121,192,231]⟩,⟨.a .a .f .d,.d .z .g .a,.a, .a, .a,115,[51,84,121,192,229]⟩,⟨.d .a .z .e,.d .a .a .a,.a, .a, .a,25,[13,84,121,192,229]⟩,⟨.a .z .z .g,.d .a .a .a,.a, .a, .a,6,[11,84,121,192,229]⟩,
  ⟨.d .a .a .a,.d .z .z .d,.a, .a, .a,42,[11,46,121,192,229]⟩,⟨.a .z .g .e,.d .z .z .e,.z, .z, .e,41,[11,46,119,120]⟩,⟨.d .z .z .e,.d .a .a .a,.a, .a, .a,60,[11,46,119,192,229]⟩,⟨.a .a .d .b,.a .a .f .d,.a, .a, .b,114,[193,194,230]⟩,⟨.d .a .a .b,.d .z .g .f,.a, .a, .c,97,[51,86,123,158,193,230]⟩,⟨.d .a .a .c,.d .z .b .f,.z, .b, .f,115,[51,86,123,158,193]⟩,
  ⟨.d .z .b .f,.a .c .a .f,.z, .b, .f,79,[51,86,123,156,193]⟩,⟨.a .z .g .f,.d .z .b .f,.z, .b, .f,61,[51,86,121,156,193]⟩,⟨.d .z .b .f,.a .b .e .b,.a, .a, .c,43,[51,84,121,156,193]⟩,⟨.d .a .z .e,.d .a .a .c,.a, .a, .d,25,[13,84,121,156,193]⟩,⟨.a .z .z .g,.d .a .a .d,.a, .a, .d,6,[11,84,121,156,193]⟩,⟨.d .a .a .d,.d .z .z .d,.a, .a, .d,42,[11,46,121,156,193]⟩,
  ⟨.d .z .z .e,.d .a .a .d,.a, .a, .d,60,[11,46,119,156,193]⟩,⟨.a .c .a .e,.a .c .c .g,.a, .a, .e,77,[119,157,190,193]⟩,⟨.d .a .a .d,.d .a .a .e,.a, .a, .d,78,[11,46,119,190,193]⟩,⟨.d .a .a .a,.d .a .a .d,.a, .a, .a,96,[11,46,119,190,229]⟩,⟨.a .a .f .c,.d .a .a .a,.a, .a, .a,114,[11,46,119,190,227]⟩,⟨.d .a .a .a,.d .a .z .c,.a, .a, .a,95,[11,46,119,188,227]⟩,
  ⟨.a .a .f .b,.d .a .a .a,.a, .a, .a,113,[11,46,119,188,225]⟩,⟨.d .z .z .e,.d .z .c .d,.z, .c, .d,60,[11,46,119,156,229]⟩,⟨.d .z .c .d,.a .c .a .e,.z, .c, .d,78,[11,46,119,154,229]⟩,⟨.d .z .g .f,.a .b .e .b,.a, .a, .d,43,[51,84,121,123,158,195]⟩,⟨.a .z .g .f,.d .a .a .d,.a, .a, .d,61,[51,84,121,156,158,195]⟩,⟨.d .a .a .d,.a .c .a .f,.a, .a, .d,79,[51,84,121,156,193,195]⟩,
  ⟨.a .a .d .b,.d .a .a .d,.a, .a, .d,97,[51,84,121,156,193,228]⟩,⟨.d .a .z .e,.d .a .a .d,.a, .a, .d,25,[13,84,121,156,193,228]⟩,⟨.a .z .z .g,.d .a .a .d,.a, .a, .d,6,[11,84,121,156,193,228]⟩,⟨.d .a .a .d,.d .z .z .d,.a, .a, .d,42,[11,46,121,156,193,228]⟩,⟨.d .z .z .e,.d .a .a .d,.a, .a, .d,60,[11,46,119,156,193,228]⟩,⟨.d .a .a .d,.a .c .a .e,.a, .a, .d,78,[11,46,119,154,193,228]⟩,
  ⟨.a .a .f .c,.a .a .d .a,.a, .a, .f,95,[154,192,227,228]⟩,⟨.d .a .a .f,.d .a .a .d,.a, .a, .g,96,[11,46,119,154,227,228]⟩,⟨.d .a .a .g,.d .z .c .d,.z, .c, .d,114,[11,46,119,154,227]⟩,⟨.a .a .d .a,.d .a .a .d,.a, .a, .d,96,[11,46,119,154,191,228]⟩,⟨.d .a .a .d,.a .c .f .a,.a, .a, .d,114,[11,46,119,154,191,226]⟩,⟨.a .a .d .z,.a .a .f .b,.a, .a, .g,112,[189,190,226]⟩,
  ⟨.d .a .a .g,.d .a .a .d,.a, .a, .d,95,[11,46,119,154,189,226]⟩,⟨.d .a .a .d,.d .z .c .d,.z, .c, .d,113,[11,46,119,154,189]⟩,⟨.d .z .c .d,.a .c .a .d,.z, .c, .d,77,[11,46,119,152,189]⟩,⟨.d .a .a .a,.d .z .c .d,.a, .a, .a,94,[11,46,119,152,225]⟩
]
noncomputable def db1 : Bx8 := .n8 (.n8 (.n8 (.lf [2,36]) (.lf [51,52]) (.lf [13,48,50]) (.lf [13,48,85]) (.lf [11,46,85]) (.lf [11,46,119,120]) (.lf [7,42,81,116]) (.lf [7,42,79,116])) (.n8 (.lf [7,42,79,114]) (.lf [3,38,75,112,149]) (.lf [3,38,75,110,149]) (.lf [36,73,108,110,147]) (.lf [36,73,108,145,147]) (.lf [70,107,142,145,180]) (.lf [26,63,100]) (.lf [37,70])) (.n8 (.lf [70,107,142,179,180]) (.lf [70,107,142,179,214]) (.lf [66,103,138,175,212,249]) (.lf [66,69]) (.lf [66,103,138,175,208,247]) (.lf [208,211,247]) (.lf [51,86,121,156,193]) (.lf [25,58,61])) (.n8 (.lf [204,207,243]) (.lf [65,66,102,136]) (.lf [28,65,67]) (.lf [29,62,65]) (.lf [11,46,119,152,189]) (.lf [61,62,98,132]) (.lf [28,67,101]) (.lf [26,63,98])) (.n8 (.lf [26,63,134,137]) (.lf [22,59,94,133]) (.lf [22,59,130,133]) (.lf [22,59,94,167,168]) (.lf [23,57]) (.lf [23,59,93]) (.lf [200,203,239]) (.lf [79,114,153,188,225])) (.n8 (.lf [196,199,235]) (.lf [192,195,231]) (.lf [57,92,129,166,200]) (.lf [57,92,131,165]) (.lf [55,56]) (.lf [56,91,92]) (.lf [52,87,88]) (.lf [55,90,127,164])) (.n8 (.lf [55,90,163,164]) (.lf [84,87,123,157]) (.lf [7,42,153,188,225]) (.lf [88,91,127,161]) (.lf [129,130,166,200]) (.lf [127,165,198,201]) (.lf [51,86,121,192,231]) (.lf [160,163,199,235])) (.n8 (.lf [86,124,159,160]) (.lf [51,84,121,192,231]) (.lf [80,83,119,153]) (.lf [12,47,48]) (.lf [43,114,153,188,225]) (.lf [123,161,194,197]) (.lf [51,86,123,158,195]) (.lf [156,159,195,231]))) (.n8 (.n8 (.lf [48,51,87,121]) (.lf [47,82,121,156,229]) (.lf [8,43,44]) (.lf [188,191,227]) (.lf [43,78,153,188,225]) (.lf [13,50,84]) (.lf [7,114,151,184,223]) (.lf [184,187,223])) (.n8 (.lf [7,114,149,184,223]) (.lf [11,46,119,152,225]) (.lf [193,194,230]) (.lf [51,84,121,156,193]) (.lf [11,46,119,154,189,226]) (.lf [119,157,190,193]) (.lf [154,192,227,228]) (.lf [189,190,226])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok0 : eqOptBx (runSteps 6 fl0 axBx db0 steps0) db1 = true := by decide +kernel

noncomputable def steps1 : List St := [
  ⟨.a .z .g .d,.d .a .a .a,.a, .a, .a,59,[11,46,117,152,225]⟩,⟨.d .z .f .f,.d .a .z .z,.z, .f, .f,43,[48,51,121,192,231]⟩,⟨.a .a .f .d,.d .z .f .f,.z, .f, .f,115,[48,51,121,192,229]⟩,⟨.d .z .z .b,.d .z .f .f,.z, .f, .f,25,[13,48,121,192,229]⟩,⟨.d .z .g .c,.d .z .f .f,.z, .f, .f,6,[47,48,121,192,229]⟩,⟨.a .z .c .b,.d .z .g .a,.z, .g, .a,25,[49,84,121,192,231]⟩,
  ⟨.a .a .f .d,.d .z .g .a,.z, .g, .a,115,[49,84,121,192,229]⟩,⟨.d .z .f .f,.d .z .g .a,.z, .f, .f,24,[47,84,121,192,229]⟩,⟨.d .z .f .f,.a .b .e .a,.z, .f, .f,42,[47,82,121,192,229]⟩,⟨.a .z .g .e,.d .z .f .f,.z, .f, .f,60,[47,82,119,192,229]⟩,⟨.d .z .b .f,.d .a .z .z,.z, .b, .f,43,[48,51,121,156,193]⟩,⟨.d .z .z .b,.d .z .b .f,.z, .b, .f,25,[13,48,121,156,193]⟩,
  ⟨.d .z .g .c,.d .z .b .f,.z, .b, .f,6,[47,48,121,156,193]⟩,⟨.a .z .c .b,.d .a .a .c,.z, .g, .a,25,[49,84,121,156,193]⟩,⟨.d .z .b .f,.d .z .g .a,.z, .b, .f,24,[47,84,121,156,193]⟩,⟨.d .z .b .f,.a .b .e .a,.z, .b, .f,42,[47,82,121,156,193]⟩,⟨.a .z .g .e,.d .z .b .f,.z, .b, .f,60,[47,82,119,156,193]⟩,⟨.d .z .b .f,.d .a .a .e,.z, .g, .a,78,[47,82,119,190,193]⟩,
  ⟨.d .z .f .f,.d .z .g .a,.z, .f, .f,96,[47,82,119,190,229]⟩,⟨.a .a .f .c,.d .z .f .f,.z, .f, .f,114,[47,82,119,190,227]⟩,⟨.d .z .b .f,.a .c .a .e,.z, .b, .f,78,[47,82,119,154,193]⟩,⟨.a .a .d .a,.d .z .b .f,.z, .b, .f,96,[47,82,119,154,191]⟩,⟨.d .a .z .c,.a .c .a .d,.z, .g, .a,94,[152,155,191,227]⟩,⟨.d .z .b .f,.d .z .g .a,.z, .b, .f,77,[47,82,119,152,191,227]⟩,
  ⟨.d .z .f .f,.d .z .b .f,.z, .b, .f,95,[47,82,119,152,227]⟩,⟨.a .z .g .d,.d .z .b .f,.z, .b, .f,59,[47,82,117,152,227]⟩,⟨.a .b .e .z,.a .b .b .f,.z, .f, .f,40,[44,47,83,117]⟩,⟨.d .z .b .f,.d .z .f .f,.a, .a, .c,41,[44,47,117,152,227]⟩,⟨.a .a .f .b,.d .a .a .c,.a, .a, .c,113,[44,47,117,152,225]⟩,⟨.d .a .a .a,.d .a .a .c,.a, .a, .a,23,[11,44,117,152,225]⟩,
  ⟨.a .z .z .f,.d .a .a .a,.a, .a, .a,5,[9,44,117,152,225]⟩,⟨.a .z .z .e,.d .a .a .a,.a, .a, .c,4,[7,44,117,152,225]⟩,⟨.d .a .a .c,.a .b .b .e,.a, .a, .c,22,[7,42,117,152,225]⟩,⟨.a .z .g .c,.a .z .e .a,.a, .a, .d,39,[42,80,115,116]⟩,⟨.d .a .a .d,.d .z .z .f,.z, .z, .f,40,[7,42,115,116]⟩,⟨.d .z .z .f,.d .a .a .c,.a, .a, .d,58,[7,42,115,152,225]⟩,
  ⟨.d .a .a .d,.d .z .f .b,.a, .a, .d,76,[7,42,115,188,225]⟩,⟨.a .z .g .e,.d .a .z .a,.a, .z, .a,60,[47,82,119,156,229]⟩,⟨.d .a .z .a,.a .c .a .e,.a, .z, .a,78,[47,82,119,154,229]⟩,⟨.d .z .g .f,.d .a .z .z,.a, .a, .e,43,[48,51,121,123,158,195]⟩,⟨.a .z .g .f,.d .a .a .e,.a, .a, .e,61,[48,51,121,156,158,195]⟩,⟨.d .a .a .e,.a .c .a .f,.a, .a, .e,79,[48,51,121,156,193,195]⟩,
  ⟨.a .a .d .b,.d .a .a .e,.a, .a, .e,97,[48,51,121,156,193,228]⟩,⟨.d .z .z .b,.d .a .a .e,.a, .a, .e,25,[13,48,121,156,193,228]⟩,⟨.d .z .g .c,.d .a .a .e,.a, .a, .e,6,[47,48,121,156,193,228]⟩,⟨.a .z .c .b,.d .z .g .f,.z, .g, .f,25,[49,84,86,123,158,195]⟩,⟨.d .z .g .f,.a .b .e .b,.z, .g, .f,43,[49,84,121,123,158,195]⟩,⟨.a .z .g .f,.d .z .g .f,.z, .g, .f,61,[49,84,121,156,158,195]⟩,
  ⟨.d .z .g .f,.a .c .a .f,.z, .g, .f,79,[49,84,121,156,193,195]⟩,⟨.a .a .d .b,.d .z .g .f,.z, .g, .f,97,[49,84,121,156,193,228]⟩,⟨.d .a .a .e,.d .z .g .f,.z, .g, .f,24,[47,84,121,156,193,228]⟩,⟨.d .z .g .f,.a .b .e .a,.z, .g, .f,42,[47,82,121,156,193,228]⟩,⟨.a .z .g .e,.d .z .g .f,.z, .g, .f,60,[47,82,119,156,193,228]⟩,⟨.d .z .g .f,.a .c .a .e,.z, .g, .f,78,[47,82,119,154,193,228]⟩,
  ⟨.d .a .a .f,.d .z .g .f,.a, .a, .e,96,[47,82,119,154,227,228]⟩,⟨.d .a .a .e,.d .a .z .a,.a, .z, .a,114,[47,82,119,154,227]⟩,⟨.a .a .d .a,.d .z .g .f,.z, .g, .f,96,[47,82,119,154,191,228]⟩,⟨.d .z .g .f,.a .c .f .a,.z, .g, .f,114,[47,82,119,154,191,226]⟩,⟨.d .a .a .g,.d .z .g .f,.z, .g, .f,95,[47,82,119,154,189,226]⟩,⟨.d .z .g .f,.d .a .z .a,.z, .g, .f,113,[47,82,119,154,189]⟩,
  ⟨.d .z .g .f,.a .c .a .d,.z, .g, .f,77,[47,82,119,152,189]⟩,⟨.a .z .g .d,.d .z .g .f,.z, .g, .f,59,[47,82,117,152,189]⟩,⟨.d .z .g .f,.d .z .f .f,.a, .z, .a,41,[44,47,117,152,189]⟩,⟨.a .z .g .d,.d .z .c .d,.z, .c, .d,59,[11,46,117,152,189]⟩,⟨.d .z .c .d,.d .a .z .a,.z, .c, .d,23,[11,44,117,152,189]⟩,⟨.a .z .z .f,.d .z .c .d,.z, .c, .d,5,[9,44,117,152,189]⟩,
  ⟨.a .z .z .e,.d .z .c .d,.a, .z, .a,4,[7,44,117,152,189]⟩,⟨.d .a .z .a,.a .b .b .e,.a, .z, .a,22,[7,42,117,152,189]⟩,⟨.d .z .z .f,.d .a .z .a,.a, .a, .e,58,[7,42,115,152,189]⟩,⟨.a .c .a .c,.a .c .c .e,.a, .a, .f,75,[115,153,186,189]⟩,⟨.d .a .a .e,.d .a .a .f,.a, .b, .z,76,[7,42,115,186,189]⟩,⟨.d .a .a .d,.d .a .b .z,.a, .a, .d,94,[7,42,115,186,225]⟩,
  ⟨.a .a .f .a,.d .a .a .d,.a, .a, .d,112,[7,42,115,186,223]⟩,⟨.d .a .a .d,.d .a .z .g,.a, .b, .z,93,[7,42,115,184,223]⟩,⟨.d .a .a .z,.d .a .b .z,.a, .a, .z,57,[7,42,149,184,223]⟩,⟨.a .a .a .e,.d .z .g .d,.z, .g, .d,76,[43,114,151,188,225]⟩,⟨.d .z .g .d,.a .c .c .e,.z, .g, .d,94,[43,114,151,186,225]⟩,⟨.a .a .f .a,.d .z .g .d,.z, .g, .d,112,[43,114,151,186,223]⟩,
  ⟨.d .z .g .d,.d .a .z .g,.z, .g, .d,93,[43,114,151,184,223]⟩,⟨.a .a .a .d,.d .z .g .d,.a, .b, .a,75,[43,114,149,184,223]⟩,⟨.d .a .z .b,.d .a .a .a,.a, .a, .a,4,[43,44,117,152,225]⟩,⟨.d .z .b .f,.a .b .e .z,.z, .b, .f,41,[47,80,117,152,227]⟩,⟨.a .z .c .z,.d .z .b .f,.z, .b, .f,23,[45,80,117,152,227]⟩,⟨.a .a .f .b,.d .z .b .f,.z, .b, .f,113,[45,80,117,152,225]⟩,
  ⟨.d .a .a .a,.d .z .b .f,.z, .b, .f,22,[43,80,117,152,225]⟩,⟨.d .z .b .f,.a .b .d .g,.z, .b, .f,40,[43,78,117,152,225]⟩,⟨.a .z .g .c,.d .z .b .f,.z, .b, .f,58,[43,78,115,152,225]⟩,⟨.d .z .b .f,.d .a .z .d,.z, .b, .f,76,[43,78,115,188,225]⟩,⟨.d .a .z .b,.d .z .c .d,.z, .c, .d,4,[43,44,117,152,189]⟩,⟨.d .z .g .f,.a .b .e .z,.z, .g, .f,41,[47,80,117,152,189]⟩,
  ⟨.a .z .c .z,.d .z .g .f,.z, .g, .f,23,[45,80,117,152,189]⟩,⟨.d .z .c .d,.d .z .g .f,.z, .c, .d,22,[43,80,117,152,189]⟩,⟨.d .z .c .d,.a .b .d .g,.z, .c, .d,40,[43,78,117,152,189]⟩,⟨.a .z .g .c,.d .z .c .d,.z, .c, .d,58,[43,78,115,152,189]⟩,⟨.d .z .c .d,.d .a .a .f,.z, .g, .f,76,[43,78,115,186,189]⟩,⟨.d .z .b .f,.d .z .g .f,.z, .b, .f,94,[43,78,115,186,225]⟩,
  ⟨.a .a .f .a,.d .z .b .f,.z, .b, .f,112,[43,78,115,186,223]⟩,⟨.d .z .b .f,.d .a .z .g,.z, .g, .f,93,[43,78,115,184,223]⟩,⟨.d .a .b .a,.d .z .g .f,.a, .z, .d,57,[43,78,149,184,223]⟩,⟨.a .a .a .e,.d .z .d .g,.z, .d, .g,76,[79,114,151,188,225]⟩,⟨.d .z .d .g,.a .c .c .e,.z, .d, .g,94,[79,114,151,186,225]⟩,⟨.a .a .f .a,.d .z .d .g,.z, .d, .g,112,[79,114,151,186,223]⟩,
  ⟨.d .z .d .g,.d .a .z .g,.z, .d, .g,93,[79,114,151,184,223]⟩,⟨.a .a .a .d,.d .z .d .g,.z, .d, .g,75,[79,114,149,184,223]⟩,⟨.a .b .g .z,.a .b .d .f,.a, .a, .a,56,[76,79,115,149]⟩,⟨.d .z .d .g,.d .a .a .a,.a, .b, .a,57,[76,79,149,184,223]⟩,⟨.d .a .z .d,.d .a .b .a,.a, .z, .d,39,[43,76,149,184,223]⟩,⟨.d .a .z .d,.a .b .b .d,.a, .b, .a,38,[40,43,149,184,223]⟩,
  ⟨.d .a .a .z,.d .a .b .a,.a, .a, .z,21,[7,40,149,184,223]⟩,⟨.a .z .z .d,.d .a .a .z,.a, .a, .z,3,[5,40,149,184,223]⟩,⟨.a .a .f .z,.d .a .a .z,.a, .a, .z,111,[5,40,149,184,221]⟩,⟨.a .z .b .e,.a .z .z .c,.a, .b, .a,1,[4,39,40]⟩,⟨.d .a .b .a,.d .a .a .z,.a, .b, .b,2,[39,40,149,184,221]⟩,⟨.a .z .b .f,.d .a .z .d,.a, .z, .d,21,[41,76,149,184,223]⟩,
  ⟨.a .a .f .z,.d .a .z .d,.a, .z, .d,111,[41,76,149,184,221]⟩,⟨.d .a .b .b,.d .a .z .d,.a, .z, .d,20,[39,76,149,184,221]⟩,⟨.d .a .z .d,.a .b .d .e,.a, .b, .b,38,[39,74,149,184,221]⟩,⟨.a .z .d .g,.d .a .z .d,.a, .z, .d,19,[75,76,149,184,221]⟩,⟨.d .z .d .g,.a .b .g .z,.z, .d, .g,57,[79,112,149,184,223]⟩,⟨.a .z .e .z,.d .z .d .g,.z, .d, .g,39,[77,112,149,184,223]⟩,
  ⟨.a .a .f .z,.d .z .d .g,.z, .d, .g,111,[77,112,149,184,221]⟩,⟨.d .a .z .d,.d .z .d .g,.z, .d, .g,38,[75,112,149,184,221]⟩,⟨.d .z .d .g,.a .b .f .g,.z, .d, .g,56,[75,110,149,184,221]⟩,⟨.d .a .b .b,.d .z .d .g,.a, .z, .d,37,[39,110,149,184,221]⟩,⟨.a .z .z .c,.d .a .a .z,.a, .a, .z,2,[3,40,149,184,221]⟩,⟨.d .a .a .z,.a .b .b .c,.a, .a, .z,20,[3,38,149,184,221]⟩,
  ⟨.d .a .a .z,.d .a .z .d,.a, .a, .z,19,[3,110,149,184,221]⟩,⟨.a .a .a .c,.d .a .a .z,.a, .a, .z,74,[3,110,147,184,221]⟩,⟨.a .z .g .b,.a .a .a .d,.a, .b, .b,74,[113,114,150,184]⟩,⟨.d .a .b .b,.d .a .z .f,.a, .z, .f,75,[7,113,114,184,223]⟩,⟨.d .a .z .f,.d .a .b .z,.a, .z, .f,57,[7,42,113,184,223]⟩,⟨.d .a .b .b,.d .z .g .d,.z, .g, .d,75,[43,113,114,184,223]⟩,
  ⟨.d .z .g .d,.d .z .g .f,.z, .g, .d,57,[43,78,113,184,223]⟩,⟨.a .b .d .f,.a .b .b .d,.z, .g, .f,38,[40,43,79,113]⟩,⟨.d .z .g .d,.d .z .g .f,.a, .b, .z,39,[40,43,113,184,223]⟩,⟨.d .a .z .f,.d .a .b .z,.a, .z, .f,21,[7,40,113,184,223]⟩,⟨.a .z .z .d,.d .a .z .f,.a, .z, .f,3,[5,40,113,184,223]⟩,⟨.a .a .f .z,.d .a .z .f,.a, .z, .f,111,[5,40,113,184,221]⟩,
  ⟨.a .z .z .c,.d .a .z .f,.a, .b, .z,2,[3,40,113,184,221]⟩,⟨.d .a .b .z,.a .b .b .c,.a, .b, .z,20,[3,38,113,184,221]⟩,⟨.d .z .z .g,.d .a .a .c,.a, .a, .c,58,[7,42,79,152,225]⟩,⟨.d .a .a .c,.d .z .f .b,.z, .f, .b,76,[7,42,79,188,225]⟩,⟨.d .z .z .g,.d .a .z .a,.a, .z, .a,58,[7,42,79,152,189]⟩,⟨.d .z .a .z,.d .a .a .f,.a, .a, .c,57,[7,42,79,153,186,189]⟩,
  ⟨.d .a .z .a,.d .a .a .c,.a, .a, .c,76,[7,42,79,186,189]⟩,⟨.d .z .f .b,.d .a .a .c,.z, .f, .b,94,[7,42,79,186,225]⟩,⟨.a .a .f .a,.d .z .f .b,.z, .f, .b,112,[7,42,79,186,223]⟩,⟨.d .z .f .b,.d .a .z .g,.a, .a, .c,93,[7,42,79,184,223]⟩,⟨.a .a .f .z,.d .a .a .c,.a, .a, .c,111,[7,42,79,184,221]⟩,⟨.a .a .c .f,.a .a .f .z,.a, .a, .f,110,[185,186,222]⟩,
  ⟨.d .a .a .f,.d .z .f .b,.z, .f, .b,111,[7,42,79,185,186]⟩,⟨.a .b .g .a,.a .c .a .c,.a, .b, .b,57,[79,117,150,153]⟩,⟨.d .z .z .g,.d .a .b .b,.a, .b, .b,58,[7,42,79,150,153]⟩,⟨.d .a .z .a,.d .a .b .b,.a, .z, .a,76,[7,42,79,150,189]⟩,⟨.a .a .c .g,.d .a .z .a,.a, .z, .a,94,[7,42,79,150,187]⟩,⟨.d .z .f .b,.d .a .z .a,.z, .f, .b,93,[7,42,79,150,185]⟩,
  ⟨.a .c .a .b,.a .b .g .z,.a, .z, .a,74,[112,115,151,185]⟩,⟨.d .z .a .z,.d .a .z .a,.z, .a, .z,57,[7,42,79,112,151,185]⟩,⟨.d .z .f .b,.d .z .a .z,.z, .a, .z,75,[7,42,79,112,185]⟩,⟨.d .a .a .c,.d .z .a .z,.z, .f, .b,92,[7,42,79,112,221]⟩,⟨.a .z .e .z,.d .z .f .b,.z, .f, .b,39,[7,42,77,112,221]⟩,⟨.d .z .f .b,.a .b .b .d,.z, .f, .b,21,[7,40,77,112,221]⟩,
  ⟨.a .z .z .d,.d .z .f .b,.z, .f, .b,3,[5,40,77,112,221]⟩,⟨.a .z .z .c,.d .z .f .b,.z, .f, .b,2,[3,40,77,112,221]⟩,⟨.d .z .f .b,.a .b .b .c,.z, .f, .b,20,[3,38,77,112,221]⟩,⟨.a .z .g .a,.a .z .d .g,.a, .a, .c,37,[38,76,111,112]⟩,⟨.d .a .a .c,.d .z .f .b,.a, .b, .b,38,[3,38,111,112,221]⟩,⟨.d .a .b .b,.d .a .b .z,.a, .b, .b,56,[3,38,111,184,221]⟩,
  ⟨.d .a .a .z,.d .a .b .b,.a, .b, .c,55,[3,38,147,184,221]⟩,⟨.d .a .b .c,.a .c .c .c,.a, .b, .c,92,[3,38,147,182,221]⟩,⟨.a .a .e .g,.d .a .b .c,.a, .b, .c,110,[3,38,147,182,219]⟩,⟨.d .z .z .z,.d .a .b .c,.a, .b, .c,1,[36,38,147,182,219]⟩,⟨.a .c .e .d,.a .c .c .b,.a, .b, .d,108,[180,183,219]⟩,⟨.d .a .b .c,.d .a .b .d,.a, .b, .c,91,[36,38,147,180,219]⟩,
  ⟨.a .a .a .c,.d .a .z .d,.a, .z, .d,74,[39,110,147,184,221]⟩,⟨.d .a .b .a,.d .a .z .f,.a, .z, .f,2,[39,40,113,184,221]⟩,⟨.d .z .g .d,.a .b .d .f,.z, .g, .d,39,[43,76,113,184,223]⟩,⟨.a .z .b .f,.d .z .g .d,.z, .g, .d,21,[41,76,113,184,223]⟩,⟨.a .a .f .z,.d .z .g .d,.z, .g, .d,111,[41,76,113,184,221]⟩,⟨.d .a .z .f,.d .z .g .d,.z, .g, .d,20,[39,76,113,184,221]⟩,
  ⟨.d .z .g .d,.a .b .d .e,.z, .g, .d,38,[39,74,113,184,221]⟩,⟨.a .z .g .a,.d .z .g .d,.z, .g, .d,56,[39,74,111,184,221]⟩,⟨.d .a .z .d,.d .z .g .d,.a, .z, .d,55,[39,74,147,184,221]⟩,⟨.d .a .z .d,.a .c .c .c,.a, .z, .d,92,[39,74,147,182,221]⟩,⟨.a .a .e .g,.d .a .z .d,.a, .z, .d,110,[39,74,147,182,219]⟩,⟨.d .a .z .d,.d .a .b .d,.a, .z, .d,91,[39,74,147,180,219]⟩,
  ⟨.a .a .a .b,.d .a .z .d,.a, .z, .d,73,[39,74,145,180,219]⟩,⟨.a .a .a .c,.d .z .d .g,.z, .d, .g,74,[75,110,147,184,221]⟩,⟨.d .z .d .g,.a .c .c .c,.z, .d, .g,92,[75,110,147,182,221]⟩,⟨.a .a .e .g,.d .z .d .g,.z, .d, .g,110,[75,110,147,182,219]⟩,⟨.d .z .d .g,.d .a .b .d,.z, .d, .g,91,[75,110,147,180,219]⟩,⟨.a .a .a .b,.d .z .d .g,.z, .d, .g,73,[75,110,145,180,219]⟩,
  ⟨.a .b .f .f,.a .b .d .d,.a, .z, .f,54,[72,75,111,145]⟩,⟨.d .z .d .g,.d .a .z .f,.a, .b, .e,55,[72,75,145,180,219]⟩,⟨.d .a .z .d,.d .a .b .e,.a, .z, .d,37,[39,72,145,180,219]⟩,⟨.d .a .z .d,.a .b .b .b,.a, .b, .e,36,[36,39,145,180,219]⟩,⟨.d .a .b .c,.d .a .b .e,.a, .b, .c,19,[36,145,147,180,219]⟩,⟨.a .a .a .b,.d .a .b .c,.a, .b, .c,73,[36,145,180,219]⟩,
  ⟨.a .a .e .f,.d .a .b .c,.a, .b, .c,109,[36,145,180,217]⟩,⟨.d .a .a .z,.a .c .c .c,.a, .a, .z,92,[3,110,147,182,221]⟩,⟨.a .a .e .g,.d .a .a .z,.a, .a, .z,110,[3,110,147,182,219]⟩,⟨.d .z .z .z,.d .a .a .z,.a, .a, .z,1,[36,110,147,182,219]⟩,⟨.d .a .a .z,.d .a .b .d,.a, .a, .z,91,[36,110,147,180,219]⟩,⟨.a .a .a .b,.d .a .a .z,.a, .a, .z,73,[36,110,145,180,219]⟩,
  ⟨.a .z .b .d,.d .a .z .d,.a, .z, .d,19,[37,72,145,180,219]⟩,⟨.d .a .a .z,.d .a .z .d,.a, .a, .z,18,[72,110,145,180,219]⟩,⟨.d .z .d .g,.a .b .f .f,.z, .d, .g,55,[75,108,145,180,219]⟩,⟨.a .z .d .f,.d .z .d .g,.z, .d, .g,37,[73,108,145,180,219]⟩,⟨.d .a .a .z,.d .z .d .g,.z, .d, .g,36,[108,110,145,180,219]⟩,⟨.d .z .d .g,.a .b .f .f,.z, .d, .g,55,[108,145,180,219]⟩,
  ⟨.a .a .e .f,.d .z .d .g,.z, .d, .g,109,[108,145,180,217]⟩,⟨.d .z .d .g,.a .c .z .g,.a, .a, .z,54,[107,142,145,180,217]⟩,⟨.a .a .e .f,.d .a .z .d,.a, .z, .d,109,[37,72,145,180,217]⟩,⟨.d .z .a .g,.a .b .f .e,.a, .b, .e,35,[37,73,106]⟩,⟨.d .a .z .d,.d .a .b .e,.a, .z, .d,36,[37,106,145,180,217]⟩,⟨.d .a .z .d,.d .a .a .z,.a, .a, .z,53,[37,142,145,180,217]⟩,
  ⟨.d .a .b .c,.d .a .a .z,.a, .a, .z,18,[142,145,180,217]⟩,⟨.a .a .c .c,.d .a .a .z,.a, .a, .z,72,[142,179,180,217]⟩,⟨.d .a .a .z,.a .c .e .c,.a, .a, .z,90,[142,179,214,217]⟩,⟨.a .a .g .g,.d .a .a .z,.a, .a, .z,108,[142,179,214,251]⟩,⟨.a .c .g .d,.a .c .e .b,.a, .b, .f,124,[212,215,251]⟩,⟨.d .a .a .z,.d .a .b .f,.a, .a, .z,107,[142,179,212,251]⟩,
  ⟨.a .a .c .b,.d .a .a .z,.a, .b, .g,89,[142,177,212,251]⟩,⟨.d .a .a .f,.d .z .b .f,.z, .b, .f,111,[43,78,115,185,186]⟩,⟨.d .z .c .d,.a .c .a .c,.z, .c, .d,76,[43,78,115,150,189]⟩,⟨.a .a .c .g,.d .z .c .d,.z, .c, .d,94,[43,78,115,150,187]⟩,⟨.d .z .b .f,.d .z .c .d,.z, .b, .f,93,[43,78,115,150,185]⟩,⟨.d .z .b .f,.a .c .a .b,.z, .b, .f,75,[43,78,115,148,185]⟩,
  ⟨.a .z .g .b,.d .z .b .f,.z, .b, .f,57,[43,78,113,148,185]⟩,⟨.d .z .b .f,.d .z .g .f,.z, .c, .d,39,[40,43,113,148,185]⟩,⟨.d .a .a .f,.d .a .a .d,.a, .a, .d,111,[7,42,115,185,186]⟩,⟨.d .a .a .e,.a .c .a .c,.a, .a, .e,76,[7,42,115,150,189]⟩,⟨.a .a .c .g,.d .a .a .e,.a, .a, .e,94,[7,42,115,150,187]⟩,⟨.d .a .a .d,.d .a .a .e,.a, .a, .d,93,[7,42,115,150,185]⟩,
  ⟨.d .a .a .d,.a .c .a .b,.a, .a, .d,75,[7,42,115,148,185]⟩,⟨.a .z .g .b,.d .a .a .d,.a, .a, .d,57,[7,42,113,148,185]⟩,⟨.d .a .a .d,.d .z .c .d,.z, .c, .d,21,[7,40,113,148,185]⟩,⟨.a .z .z .d,.d .z .c .d,.z, .c, .d,3,[5,40,113,148,185]⟩,⟨.a .z .z .c,.d .z .c .d,.a, .a, .d,2,[3,40,113,148,185]⟩,⟨.d .a .a .d,.a .b .b .c,.a, .a, .d,20,[3,38,113,148,185]⟩,
  ⟨.a .z .e .z,.d .z .a .z,.z, .a, .z,39,[7,42,77,112,185]⟩,⟨.d .z .a .z,.a .b .b .d,.z, .a, .z,21,[7,40,77,112,185]⟩,⟨.a .z .z .d,.d .z .a .z,.z, .a, .z,3,[5,40,77,112,185]⟩,⟨.a .z .z .c,.d .z .a .z,.z, .a, .z,2,[3,40,77,112,185]⟩,⟨.d .z .a .z,.a .b .b .c,.z, .a, .z,20,[3,38,77,112,185]⟩,⟨.d .a .a .c,.d .z .a .z,.a, .a, .c,38,[3,38,111,112,185]⟩,
  ⟨.d .a .a .c,.d .a .a .d,.a, .a, .c,56,[3,38,111,148,185]⟩,⟨.a .c .a .a,.a .c .c .c,.a, .a, .e,73,[111,149,182,185]⟩,⟨.d .a .a .c,.d .a .a .e,.a, .c, .z,74,[3,38,111,182,185]⟩,⟨.d .a .b .b,.d .a .c .z,.a, .b, .b,92,[3,38,111,182,221]⟩,⟨.a .a .e .g,.d .a .b .b,.a, .b, .b,110,[3,38,111,182,219]⟩,⟨.d .z .z .z,.a .z .b .d,.a, .c, .z,18,[2,38,72]⟩,
  ⟨.d .a .c .z,.d .a .b .b,.a, .c, .a,1,[38,72,111,182,219]⟩,⟨.d .a .b .a,.d .z .c .d,.z, .c, .d,2,[39,40,113,148,185]⟩,⟨.d .z .b .f,.a .b .d .f,.z, .b, .f,39,[43,76,113,148,185]⟩,⟨.a .z .b .f,.d .z .b .f,.z, .b, .f,21,[41,76,113,148,185]⟩,⟨.d .z .c .d,.d .z .b .f,.z, .b, .f,20,[39,76,113,148,185]⟩,⟨.d .z .b .f,.a .b .d .e,.z, .b, .f,38,[39,74,113,148,185]⟩,
  ⟨.a .z .g .a,.d .z .b .f,.z, .b, .f,56,[39,74,111,148,185]⟩,⟨.d .z .b .f,.d .a .a .e,.z, .c, .d,74,[39,74,111,182,185]⟩,⟨.d .z .g .d,.d .z .c .d,.z, .c, .d,92,[39,74,111,182,221]⟩,⟨.a .a .e .g,.d .z .c .d,.z, .c, .d,110,[39,74,111,182,219]⟩,⟨.d .a .c .a,.d .z .c .d,.z, .c, .d,19,[72,74,111,182,219]⟩,⟨.d .z .c .d,.a .b .d .d,.z, .c, .d,37,[72,109,111,182,219]⟩,
  ⟨.a .z .g .z,.d .z .c .d,.z, .c, .d,55,[72,109,144,182,219]⟩,⟨.d .z .b .f,.a .c .a .a,.z, .b, .f,74,[39,74,111,146,185]⟩,⟨.a .a .c .e,.d .z .b .f,.z, .b, .f,92,[39,74,111,146,183]⟩,⟨.d .a .a .c,.a .c .a .a,.z, .g, .d,74,[3,38,111,146,185]⟩,⟨.a .a .c .e,.d .z .g .d,.z, .g, .d,92,[3,38,111,146,183]⟩,⟨.d .a .c .z,.d .z .g .d,.a, .a, .c,1,[38,72,111,146,183]⟩,
  ⟨.d .a .a .c,.d .z .b .f,.z, .b, .f,19,[72,74,111,146,183]⟩,⟨.d .z .b .f,.a .b .d .d,.z, .b, .f,37,[72,109,111,146,183]⟩,⟨.a .z .g .z,.d .z .b .f,.a, .a, .c,55,[72,109,144,146,183]⟩,⟨.d .a .b .d,.a .c .a .z,.a, .c, .a,90,[144,147,183,219]⟩,⟨.d .a .a .c,.d .a .c .a,.a, .c, .b,73,[72,109,144,183,219]⟩,⟨.d .z .c .d,.d .a .c .b,.z, .c, .d,91,[72,109,144,219]⟩,
  ⟨.a .a .e .f,.d .z .c .d,.z, .c, .d,109,[72,109,144,217]⟩,⟨.a .a .a .a,.d .z .c .d,.a, .c, .b,54,[72,106,143,144,217]⟩,⟨.a .z .d .g,.d .z .f .b,.z, .f, .b,38,[3,38,75,112,221]⟩,⟨.d .z .f .b,.d .a .b .z,.z, .f, .b,56,[3,38,75,184,221]⟩,⟨.a .z .d .g,.d .z .a .z,.z, .a, .z,38,[3,38,75,112,185]⟩,⟨.d .z .a .z,.d .a .a .d,.a, .a, .d,56,[3,38,75,148,185]⟩,
  ⟨.a .b .f .g,.d .a .a .e,.a, .a, .e,55,[75,113,149,182,185]⟩,⟨.d .z .a .a,.d .a .a .e,.a, .a, .e,56,[3,38,75,149,182,185]⟩,⟨.d .a .a .d,.d .a .a .e,.a, .a, .e,74,[3,38,75,182,185]⟩,⟨.d .z .f .b,.d .a .a .e,.z, .f, .b,92,[3,38,75,182,221]⟩,⟨.a .a .e .g,.d .z .f .b,.z, .f, .b,110,[3,38,75,182,219]⟩,⟨.d .z .z .z,.d .z .f .b,.z, .f, .b,1,[36,38,75,182,219]⟩,
  ⟨.d .z .f .b,.a .b .b .b,.z, .f, .b,19,[36,73,75,182,219]⟩,⟨.a .z .d .f,.d .z .f .b,.z, .f, .b,37,[36,73,108,182,219]⟩,⟨.a .b .f .g,.a .c .a .a,.a, .a, .e,55,[75,113,146,149]⟩,⟨.d .z .a .a,.d .a .a .e,.z, .a, .a,56,[3,38,75,146,149]⟩,⟨.d .a .a .d,.d .z .a .a,.z, .a, .a,74,[3,38,75,146,185]⟩,⟨.a .a .c .e,.d .z .a .a,.z, .a, .a,92,[3,38,75,146,183]⟩,
  ⟨.d .z .z .z,.d .z .a .a,.z, .a, .a,1,[36,38,75,146,183]⟩,⟨.d .z .a .a,.a .b .b .b,.z, .a, .a,19,[36,73,75,146,183]⟩,⟨.a .z .d .f,.d .z .a .a,.z, .a, .a,37,[36,73,108,146,183]⟩,⟨.d .a .c .a,.a .b .f .f,.a, .a, .d,72,[108,111,147,183,219]⟩,⟨.d .z .a .c,.d .a .a .d,.a, .a, .d,55,[36,73,108,147,183,219]⟩,⟨.d .z .a .a,.d .a .a .d,.a, .a, .d,73,[36,73,108,183,219]⟩,
  ⟨.d .z .f .b,.d .a .a .d,.z, .f, .b,91,[36,73,108,219]⟩,⟨.d .z .f .b,.a .z .g .z,.a, .a, .d,54,[36,73,110,144,219]⟩,⟨.d .z .z .z,.d .a .b .b,.a, .a, .e,1,[36,38,111,182,219]⟩,⟨.d .a .a .e,.a .b .b .b,.a, .a, .e,19,[36,73,111,182,219]⟩,⟨.d .a .a .d,.d .a .a .e,.a, .a, .d,55,[36,73,144,182,219]⟩,⟨.d .z .z .z,.d .z .g .d,.z, .g, .d,1,[36,38,111,146,183]⟩,
  ⟨.d .z .g .d,.a .b .b .b,.z, .g, .d,19,[36,73,111,146,183]⟩,⟨.d .z .a .z,.a .b .f .g,.z, .a, .z,56,[3,38,75,110,185]⟩,⟨.a .a .c .e,.a .a .a .c,.a, .a, .e,73,[110,148,183,184]⟩,⟨.d .a .a .e,.d .z .a .b,.z, .a, .b,74,[3,38,75,110,183,184]⟩,⟨.d .z .a .b,.d .z .a .z,.z, .a, .z,92,[3,38,75,110,183]⟩,⟨.d .z .z .z,.d .z .a .z,.z, .a, .z,1,[36,38,75,110,183]⟩,
  ⟨.d .z .a .z,.a .b .b .b,.z, .a, .z,19,[36,73,75,110,183]⟩,⟨.a .z .d .f,.a .z .g .z,.z, .a, .b,54,[73,74,110,144]⟩,⟨.d .z .a .b,.d .z .a .z,.z, .a, .b,37,[36,73,110,144,183]⟩,⟨.d .z .a .b,.d .z .g .d,.z, .a, .b,55,[36,73,144,146,183]⟩,⟨.d .z .a .b,.d .a .c .a,.a, .a, .e,73,[36,73,144,183,219]⟩,⟨.d .a .a .d,.d .a .a .e,.a, .a, .d,91,[36,73,144,219]⟩,
  ⟨.a .a .e .f,.d .a .a .d,.a, .a, .d,109,[36,73,144,217]⟩,⟨.d .a .a .d,.d .a .b .e,.a, .a, .e,18,[73,106,144,217]⟩,⟨.d .a .c .b,.d .a .a .e,.a, .a, .e,36,[106,143,144,217]⟩,⟨.d .a .b .c,.d .a .z .d,.a, .z, .d,18,[106,145,180,217]⟩,⟨.a .c .c .a,.a .c .e .c,.a, .b, .z,89,[143,145,181,214]⟩,⟨.d .a .z .d,.d .a .b .z,.a, .z, .d,90,[106,143,145,214,217]⟩,
  ⟨.d .a .a .e,.d .a .z .d,.a, .z, .d,72,[106,143,214,217]⟩,⟨.a .a .g .g,.d .a .z .d,.a, .z, .d,108,[106,143,214,251]⟩,⟨.d .a .z .d,.d .a .b .f,.a, .z, .d,107,[106,143,212,251]⟩,⟨.d .a .b .g,.d .a .z .d,.a, .b, .b,71,[106,177,212,251]⟩,⟨.a .a .c .c,.d .z .d .g,.z, .d, .g,72,[108,142,179,180,217]⟩,⟨.d .z .d .g,.a .c .e .c,.z, .d, .g,90,[108,142,179,214,217]⟩,
  ⟨.a .a .g .g,.d .z .d .g,.z, .d, .g,108,[108,142,179,214,251]⟩,⟨.d .z .d .g,.a .c .z .g,.z, .d, .g,54,[107,142,179,214,251]⟩,⟨.d .z .d .g,.d .a .b .f,.z, .d, .g,107,[107,142,179,212,251]⟩,⟨.a .a .c .b,.d .z .d .g,.z, .d, .g,89,[107,142,177,212,251]⟩,⟨.a .c .z .f,.a .b .f .d,.a, .c, .b,70,[104,107,143,177]⟩,⟨.d .z .d .g,.d .a .c .b,.z, .d, .g,71,[104,107,177,212,251]⟩,
  ⟨.d .a .b .b,.d .z .d .g,.z, .d, .g,53,[104,177,212,251]⟩,⟨.a .a .g .f,.d .z .d .g,.z, .d, .g,125,[104,177,212,249]⟩,⟨.a .a .a .z,.a .a .c .b,.a, .b, .b,88,[141,142,178,212]⟩,⟨.a .z .f .f,.d .a .b .b,.a, .c, .c,70,[105,106,142,178,212]⟩,⟨.d .a .c .c,.d .a .a .z,.a, .c, .c,89,[105,106,142,212,251]⟩,⟨.d .a .c .c,.d .a .z .d,.a, .c, .c,71,[105,106,212,251]⟩,
  ⟨.d .a .b .c,.d .z .a .g,.a, .b, .c,18,[70,145,180,217]⟩,⟨.d .a .b .c,.d .a .b .z,.a, .b, .z,90,[70,143,145,214,217]⟩,⟨.a .a .e .f,.d .z .f .b,.a, .b, .c,109,[36,73,108,217]⟩,⟨.d .a .b .c,.d .z .a .g,.a, .b, .c,18,[70,73,108,217]⟩,⟨.a .z .f .g,.d .a .b .c,.a, .b, .c,36,[70,107,108,217]⟩,⟨.d .a .b .c,.a .c .z .g,.a, .b, .c,54,[70,107,142,217]⟩,
  ⟨.d .a .b .c,.d .a .b .z,.a, .c, .d,71,[70,107,145,214,217]⟩,⟨.d .a .a .d,.d .z .a .g,.a, .a, .d,18,[70,73,144,217]⟩,⟨.a .z .f .g,.d .a .a .d,.a, .c, .e,36,[70,107,144,217]⟩,⟨.d .a .c .e,.d .a .c .d,.a, .c, .d,72,[70,107,214,217]⟩,⟨.a .a .g .g,.d .a .c .d,.a, .c, .d,108,[70,107,214,251]⟩,⟨.d .a .c .d,.d .a .b .f,.a, .c, .d,107,[70,107,212,251]⟩,
  ⟨.d .a .c .c,.d .a .c .d,.a, .c, .c,53,[70,105,212,251]⟩,⟨.d .a .c .c,.a .b .d .b,.a, .c, .d,35,[68,105,212,251]⟩,⟨.a .a .g .f,.d .a .c .d,.a, .c, .d,125,[68,105,212,249]⟩,⟨.d .z .b .c,.a .b .f .c,.a, .c, .f,33,[69,102,105]⟩,⟨.d .a .c .d,.d .a .c .f,.a, .c, .g,34,[102,105,212,249]⟩,⟨.d .z .d .g,.d .a .c .g,.z, .d, .g,52,[102,177,212,249]⟩,
  ⟨.d .a .b .g,.a .c .z .f,.a, .b, .g,71,[140,177,212,251]⟩,⟨.a .a .g .f,.d .a .b .g,.a, .b, .g,125,[140,177,212,249]⟩,⟨.d .a .b .g,.a .c .z .e,.a, .d, .z,70,[103,138,177,212,249]⟩,⟨.d .z .d .g,.d .a .d .z,.z, .d, .g,51,[138,177,212,249]⟩,⟨.a .a .c .a,.d .z .d .g,.z, .d, .g,88,[138,175,212,249]⟩,⟨.d .z .d .g,.a .c .e .a,.z, .d, .g,106,[138,175,210,249]⟩,
  ⟨.a .a .g .e,.d .z .d .g,.z, .d, .g,124,[138,175,210,247]⟩,⟨.d .z .d .g,.d .z .b .e,.z, .d, .g,105,[138,175,208,247]⟩,⟨.a .a .z .f,.a .a .c .z,.a, .d, .z,86,[137,138,174,208]⟩,⟨.d .a .d .z,.d .z .d .g,.a, .d, .z,87,[137,138,208,247]⟩,⟨.d .a .b .b,.d .a .a .z,.a, .a, .z,89,[141,142,212,251]⟩,⟨.d .a .a .z,.d .a .z .d,.a, .z, .d,71,[106,141,212,251]⟩,
  ⟨.d .a .z .d,.a .b .f .d,.a, .z, .d,53,[104,141,212,251]⟩,⟨.a .a .g .f,.d .a .z .d,.a, .z, .d,125,[104,141,212,249]⟩,⟨.d .a .z .d,.d .a .c .g,.a, .z, .d,52,[102,141,212,249]⟩,⟨.a .a .z .g,.d .a .z .d,.a, .b, .b,70,[102,139,212,249]⟩,⟨.d .a .a .e,.a .c .c .a,.a, .a, .e,72,[106,143,178,217]⟩,⟨.d .a .a .c,.a .c .a .z,.a, .a, .c,73,[72,109,144,181,183]⟩,
  ⟨.a .a .c .d,.d .a .a .c,.a, .a, .c,91,[72,109,144,181,216]⟩,⟨.d .z .a .b,.a .c .a .z,.z, .a, .b,73,[36,73,144,181,183]⟩,⟨.a .a .c .d,.d .z .a .b,.z, .a, .b,91,[36,73,144,181,216]⟩,⟨.d .z .a .b,.d .a .b .e,.a, .c, .g,18,[73,106,144,181,216]⟩,⟨.d .a .a .c,.d .a .c .g,.a, .a, .c,36,[106,109,144,181,216]⟩,⟨.a .a .a .a,.d .a .a .c,.a, .a, .c,54,[106,143,144,181,216]⟩,
  ⟨.d .a .a .c,.a .c .c .a,.a, .a, .c,72,[106,143,178,181,216]⟩,⟨.a .a .g .g,.a .a .e .e,.a, .c, .g,107,[178,180,216,251]⟩,⟨.d .a .c .g,.d .a .a .c,.a, .d, .a,90,[106,143,178,216,251]⟩,⟨.d .a .d .a,.d .a .a .e,.a, .a, .e,108,[106,143,178,251]⟩,⟨.a .a .e .e,.d .a .a .c,.a, .a, .c,90,[106,143,178,215,216]⟩,⟨.d .a .a .c,.a .c .g .e,.a, .a, .c,108,[106,143,178,215,250]⟩,
  ⟨.a .a .e .d,.a .a .g .f,.a, .d, .a,124,[213,214,250]⟩,⟨.d .a .d .a,.d .a .a .c,.a, .a, .c,107,[106,143,178,213,250]⟩,⟨.d .a .a .c,.d .a .a .e,.a, .a, .e,125,[106,143,178,213]⟩,⟨.d .a .a .e,.a .c .c .z,.a, .a, .e,89,[106,143,176,213]⟩,⟨.a .a .a .z,.d .a .a .e,.a, .d, .b,71,[106,141,176,213]⟩,⟨.d .a .d .b,.a .b .f .d,.a, .d, .b,53,[104,141,176,213]⟩,
  ⟨.a .z .f .f,.a .a .a .z,.a, .d, .c,70,[105,106,142,176]⟩,⟨.d .a .d .c,.d .a .a .e,.a, .a, .e,71,[105,106,176,213]⟩,⟨.a .z .d .f,.d .z .a .z,.z, .a, .z,37,[36,73,108,110,183]⟩,⟨.d .z .a .z,.a .b .f .f,.z, .a, .z,55,[36,73,108,145,183]⟩
]
noncomputable def db2 : Bx8 := .n8 (.n8 (.n8 (.lf [2,36]) (.lf [51,52]) (.lf [13,48,50]) (.lf [13,48,85]) (.lf [11,46,85]) (.lf [11,46,119,120]) (.lf [7,42,115,116]) (.lf [7,42,79,116])) (.n8 (.lf [36,73,108,145,183]) (.lf [36,73,108,146,183]) (.lf [36,73,144,181,216]) (.lf [36,73,108,110,147]) (.lf [36,73,108,145,147]) (.lf [70,107,142,145,180]) (.lf [26,63,100]) (.lf [37,70])) (.n8 (.lf [70,107,142,179,180]) (.lf [70,107,142,179,214]) (.lf [66,103,138,175,212,249]) (.lf [66,69]) (.lf [66,103,138,175,208,247]) (.lf [208,211,247]) (.lf [72,109,111,146,183]) (.lf [25,58,61])) (.n8 (.lf [204,207,243]) (.lf [65,66,102,136]) (.lf [28,65,67]) (.lf [29,62,65]) (.lf [72,109,144,217]) (.lf [61,62,98,132]) (.lf [28,67,101]) (.lf [26,63,98])) (.n8 (.lf [26,63,134,137]) (.lf [22,59,94,133]) (.lf [22,59,130,133]) (.lf [22,59,94,167,168]) (.lf [23,57]) (.lf [23,59,93]) (.lf [200,203,239]) (.lf [138,175,208,247])) (.n8 (.lf [196,199,235]) (.lf [192,195,231]) (.lf [57,92,129,166,200]) (.lf [57,92,131,165]) (.lf [55,56]) (.lf [56,91,92]) (.lf [52,87,88]) (.lf [55,90,127,164])) (.n8 (.lf [55,90,163,164]) (.lf [84,87,123,157]) (.lf [36,73,108,219]) (.lf [88,91,127,161]) (.lf [129,130,166,200]) (.lf [127,165,198,201]) (.lf [44,47,83,117]) (.lf [160,163,199,235])) (.n8 (.lf [86,124,159,160]) (.lf [152,155,191,227]) (.lf [80,83,119,153]) (.lf [12,47,48]) (.lf [36,73,111,146,183]) (.lf [123,161,194,197]) (.lf [40,43,79,113]) (.lf [156,159,195,231]))) (.n8 (.n8 (.lf [48,51,87,121]) (.lf [112,115,151,185]) (.lf [8,43,44]) (.lf [188,191,227]) (.lf [102,141,212,249]) (.lf [13,50,84]) (.lf [72,75,111,145]) (.lf [184,187,223])) (.n8 (.lf [141,142,212,251]) (.lf [76,79,115,149]) (.lf [193,194,230]) (.lf [106,143,178,213,250]) (.lf [70,73,144,217]) (.lf [105,106,176,213]) (.lf [185,186,222]) (.lf [189,190,226])) (.n8 (.lf [70,143,145,214,217]) (.lf [4,39,40]) (.lf [102,139,212,249]) (.lf [70,107,142,217]) (.lf [180,183,219]) (.lf [37,73,106]) (.lf [212,215,251]) (.lf [140,177,212,249])) (.n8 (.lf [2,38,72]) (.lf [144,147,183,219]) (.lf [104,107,143,177]) (.lf [70,105,212,251]) (.lf [68,105,212,249]) (.lf [70,107,144,217]) (.lf [69,102,105]) (.lf [178,180,216,251])) (.n8 (.lf [137,138,208,247]) (.lf [213,214,250]) (.lf [104,141,176,213]) (.lf [105,106,142,176]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok1 : eqOptBx (runSteps 6 fl0 axBx db1 steps1) db2 = true := by decide +kernel

noncomputable def steps2 : List St := [
  ⟨.a .a .c .d,.a .a .e .f,.a, .d, .d,108,[181,182,218]⟩,⟨.a .a .a .b,.d .a .d .d,.a, .d, .e,90,[145,146,182,218]⟩,⟨.d .a .d .e,.d .z .a .d,.a, .d, .e,73,[36,73,108,145,182,218]⟩,⟨.d .a .d .e,.d .z .a .z,.a, .d, .e,91,[36,73,108,145,218]⟩,⟨.d .a .d .e,.d .z .f .b,.z, .f, .b,109,[36,73,108,145]⟩,⟨.d .z .f .b,.d .z .a .g,.z, .f, .b,18,[70,73,108,145]⟩,
  ⟨.a .z .f .g,.d .z .f .b,.z, .f, .b,36,[70,107,108,145]⟩,⟨.a .c .z .g,.a .c .c .a,.a, .d, .e,71,[107,109,145,178]⟩,⟨.d .z .f .b,.d .a .d .e,.z, .f, .b,54,[70,107,145,178]⟩,⟨.d .a .c .e,.d .z .f .b,.z, .f, .b,72,[70,107,178,217]⟩,⟨.d .z .a .b,.d .z .a .g,.z, .a, .b,18,[70,73,144,181,216]⟩,⟨.a .z .f .g,.d .z .a .b,.z, .a, .b,36,[70,107,144,181,216]⟩,
  ⟨.a .a .a .b,.a .a .c .d,.a, .c, .e,90,[145,146,182,216]⟩,⟨.d .a .c .e,.d .z .a .d,.z, .a, .d,73,[36,73,108,145,182,216]⟩,⟨.d .z .a .d,.d .z .a .z,.z, .a, .z,91,[36,73,108,145,216]⟩,⟨.d .z .a .z,.d .z .a .g,.z, .a, .z,18,[70,73,108,145,216]⟩,⟨.a .z .f .g,.d .z .a .z,.z, .a, .z,36,[70,107,108,145,216]⟩,⟨.d .z .a .z,.d .a .d .e,.z, .a, .d,54,[70,107,145,178,216]⟩,
  ⟨.d .z .a .b,.d .z .a .d,.z, .a, .b,72,[70,107,178,181,216]⟩,⟨.d .a .c .g,.d .z .a .b,.z, .a, .d,90,[70,107,178,216,251]⟩,⟨.d .z .a .d,.d .z .f .b,.z, .a, .d,108,[70,107,178,251]⟩,⟨.a .a .e .e,.d .z .a .b,.z, .a, .b,90,[70,107,178,215,216]⟩,⟨.d .z .a .b,.a .c .g .e,.z, .a, .b,108,[70,107,178,215,250]⟩,⟨.d .a .d .a,.d .z .a .b,.z, .a, .b,107,[70,107,178,213,250]⟩,
  ⟨.d .z .a .b,.d .z .a .d,.z, .a, .d,125,[70,107,178,213]⟩,⟨.d .z .a .d,.a .c .c .z,.z, .a, .d,89,[70,107,176,213]⟩,⟨.d .a .a .e,.d .z .a .d,.z, .a, .d,53,[70,105,176,213]⟩,⟨.d .z .a .d,.a .b .d .b,.z, .f, .b,35,[68,105,176,213]⟩,⟨.d .z .f .b,.d .a .c .f,.a, .a, .e,34,[102,105,176,213]⟩,⟨.d .a .d .b,.d .a .a .e,.a, .a, .e,52,[102,141,176,213]⟩,
  ⟨.a .a .z .g,.d .a .a .e,.a, .a, .e,70,[102,139,176,213]⟩,⟨.a .c .b .g,.a .c .e .a,.a, .c, .e,87,[139,177,210,213]⟩,⟨.d .a .a .e,.d .a .c .e,.a, .d, .b,88,[102,139,210,213]⟩,⟨.d .a .b .b,.d .a .d .b,.a, .d, .b,106,[102,139,210,249]⟩,⟨.a .a .g .e,.d .a .d .b,.a, .d, .b,124,[102,139,210,247]⟩,⟨.d .a .d .b,.d .z .b .e,.a, .d, .b,105,[102,139,208,247]⟩,
  ⟨.d .a .d .z,.d .a .d .b,.a, .d, .z,69,[102,137,208,247]⟩,⟨.a .z .f .d,.d .a .d .z,.a, .d, .b,68,[101,102,208,247]⟩,⟨.d .a .c .d,.d .z .b .c,.a, .c, .d,34,[66,105,212,249]⟩,⟨.a .z .f .e,.d .a .c .d,.a, .c, .d,52,[66,103,212,249]⟩,⟨.d .z .f .b,.d .z .b .c,.z, .f, .b,34,[66,105,176,213]⟩,⟨.a .z .f .e,.d .z .f .b,.z, .f, .b,52,[66,103,176,213]⟩,
  ⟨.a .c .a .z,.a .b .f .f,.a, .d, .e,72,[108,111,147,181]⟩,⟨.d .z .a .c,.d .a .d .e,.z, .a, .c,55,[36,73,108,147,181]⟩,⟨.d .z .a .a,.d .z .a .c,.z, .a, .a,73,[36,73,108,181,183]⟩,⟨.a .a .c .d,.d .z .a .a,.z, .a, .a,91,[36,73,108,181,216]⟩,⟨.d .z .a .a,.d .z .a .g,.z, .a, .a,18,[70,73,108,181,216]⟩,⟨.a .z .f .g,.d .z .a .a,.z, .a, .c,36,[70,107,108,181,216]⟩,
  ⟨.d .z .a .c,.a .c .z .g,.z, .a, .c,54,[70,107,142,181,216]⟩,⟨.d .a .c .g,.a .a .c .c,.a, .d, .f,89,[142,144,180,216,251]⟩,⟨.d .a .d .f,.d .z .a .e,.a, .d, .f,72,[70,107,142,180,216,251]⟩,⟨.d .a .d .f,.d .z .a .c,.a, .d, .f,90,[70,107,142,216,251]⟩,⟨.d .a .d .f,.d .a .b .c,.a, .b, .c,108,[70,107,142,251]⟩,⟨.a .a .e .e,.a .a .c .c,.a, .d, .f,89,[142,144,180,215]⟩,
  ⟨.d .a .d .f,.d .z .a .e,.z, .a, .e,72,[70,107,142,180,215]⟩,⟨.d .z .a .e,.d .z .a .c,.z, .a, .c,90,[70,107,142,215,216]⟩,⟨.d .z .a .c,.a .c .g .e,.z, .a, .c,108,[70,107,142,215,250]⟩,⟨.a .a .c .b,.d .a .d .a,.z, .a, .e,106,[177,178,214,250]⟩,⟨.d .z .a .e,.d .z .b .a,.z, .a, .e,89,[70,107,142,177,214,250]⟩,⟨.d .z .a .e,.d .z .a .c,.z, .a, .e,107,[70,107,142,177,250]⟩,
  ⟨.d .z .a .e,.d .a .b .c,.a, .d, .g,125,[70,107,142,177]⟩,⟨.d .a .d .g,.a .c .z .f,.a, .d, .g,71,[70,107,140,177]⟩,⟨.a .z .f .f,.d .a .d .g,.a, .e, .z,53,[70,105,140,177]⟩,⟨.d .a .e .z,.a .b .d .b,.a, .e, .z,35,[68,105,140,177]⟩,⟨.d .a .e .z,.d .z .b .c,.a, .e, .z,34,[66,105,140,177]⟩,⟨.a .z .f .e,.d .a .e .z,.a, .e, .z,52,[66,103,140,177]⟩,
  ⟨.a .c .z .e,.d .a .c .e,.a, .c, .e,69,[103,141,177,210,213]⟩,⟨.d .a .e .z,.d .a .c .e,.a, .c, .e,70,[66,103,177,210,213]⟩,⟨.d .z .f .b,.d .a .c .e,.z, .f, .b,88,[66,103,210,213]⟩,⟨.d .a .c .d,.d .z .f .b,.z, .f, .b,106,[66,103,210,249]⟩,⟨.a .a .g .e,.d .z .f .b,.z, .f, .b,124,[66,103,210,247]⟩,⟨.d .z .f .b,.d .z .b .e,.z, .f, .b,105,[66,103,208,247]⟩,
  ⟨.d .a .d .b,.d .z .f .b,.z, .f, .b,51,[66,101,208,247]⟩,⟨.d .z .f .b,.a .b .d .z,.a, .c, .e,33,[64,101,208,247]⟩,⟨.a .a .g .d,.d .a .c .e,.a, .c, .e,123,[64,101,208,245]⟩,⟨.a .z .d .b,.d .z .f .b,.a, .d, .b,50,[65,66,208,247]⟩,⟨.a .a .g .d,.d .a .d .b,.a, .d, .b,123,[65,66,208,245]⟩,⟨.d .a .d .b,.d .z .c .b,.a, .d, .b,33,[28,65,208,245]⟩,
  ⟨.d .a .d .b,.d .z .c .c,.a, .d, .b,14,[62,65,208,245]⟩,⟨.d .a .c .e,.d .a .d .b,.a, .c, .e,32,[62,101,208,245]⟩,⟨.d .a .c .e,.a .b .f .a,.a, .d, .b,31,[98,101,208,245]⟩,⟨.d .a .d .z,.a .b .f .b,.a, .d, .z,51,[100,137,208,247]⟩,⟨.a .a .g .d,.d .a .d .z,.a, .d, .z,123,[100,137,208,245]⟩,⟨.d .a .d .z,.d .a .d .b,.a, .d, .z,50,[98,137,208,245]⟩,
  ⟨.d .a .d .z,.a .c .z .c,.a, .d, .b,49,[134,137,208,245]⟩,⟨.a .a .c .z,.d .z .d .g,.z, .d, .g,87,[138,173,208,247]⟩,⟨.d .z .d .g,.a .c .z .d,.z, .d, .g,69,[136,173,208,247]⟩,⟨.a .a .g .d,.d .z .d .g,.z, .d, .g,123,[136,173,208,245]⟩,⟨.d .z .d .g,.d .a .d .b,.z, .d, .g,68,[134,173,208,245]⟩,⟨.a .a .b .g,.d .z .d .g,.z, .d, .g,86,[134,171,208,245]⟩,
  ⟨.d .z .d .g,.a .c .d .g,.a, .d, .b,104,[134,171,206,245]⟩,⟨.a .a .g .c,.d .a .d .b,.a, .d, .b,122,[134,171,206,243]⟩,⟨.a .a .g .b,.d .a .d .b,.a, .e, .a,121,[134,171,206,241]⟩,⟨.a .a .z .e,.d .a .d .z,.a, .d, .z,68,[98,135,208,245]⟩,⟨.d .a .a .e,.a .c .b .g,.a, .a, .e,88,[102,139,174,213]⟩,⟨.d .a .b .b,.d .a .a .e,.a, .a, .e,106,[102,139,174,249]⟩,
  ⟨.d .a .a .c,.a .c .c .z,.a, .a, .c,89,[106,143,176,213,250]⟩,⟨.a .a .a .z,.d .a .a .c,.a, .b, .b,71,[106,141,176,213,250]⟩,⟨.d .a .b .b,.a .b .f .d,.a, .b, .b,53,[104,141,176,213,250]⟩,⟨.d .a .b .b,.a .c .g .d,.a, .b, .b,125,[104,141,176,213,248]⟩,⟨.d .a .d .c,.d .a .a .c,.a, .a, .c,71,[105,106,176,213,250]⟩,⟨.d .z .a .b,.a .c .c .z,.z, .a, .b,89,[70,107,176,213,250]⟩,
  ⟨.d .a .a .c,.d .z .a .b,.z, .a, .b,53,[70,105,176,213,250]⟩,⟨.d .z .a .b,.a .b .d .b,.z, .a, .b,35,[68,105,176,213,250]⟩,⟨.d .z .a .b,.a .c .g .d,.z, .a, .b,125,[68,105,176,213,248]⟩,⟨.d .z .a .b,.d .a .c .f,.a, .a, .c,34,[102,105,176,213,248]⟩,⟨.d .a .b .b,.d .a .a .c,.a, .a, .c,52,[102,141,176,213,248]⟩,⟨.a .a .z .g,.d .a .a .c,.a, .a, .c,70,[102,139,176,213,248]⟩,
  ⟨.d .a .a .c,.a .c .b .g,.a, .a, .c,88,[102,139,174,213,248]⟩,⟨.a .a .g .e,.a .a .e .c,.a, .b, .b,105,[174,212,247,248]⟩,⟨.d .a .b .b,.d .a .a .c,.a, .e, .b,106,[102,139,174,247,248]⟩,⟨.d .a .e .b,.d .a .a .e,.a, .a, .e,124,[102,139,174,247]⟩,⟨.a .a .e .c,.d .a .a .c,.a, .a, .c,106,[102,139,174,211,248]⟩,⟨.d .a .a .c,.a .c .g .c,.a, .a, .c,124,[102,139,174,211,246]⟩,
  ⟨.a .a .e .b,.a .a .g .d,.a, .e, .b,122,[209,210,246]⟩,⟨.d .a .e .b,.d .a .a .c,.a, .a, .c,105,[102,139,174,209,246]⟩,⟨.d .a .a .c,.d .a .a .e,.a, .e, .c,123,[102,139,174,209]⟩,⟨.d .a .e .c,.a .c .b .f,.a, .e, .c,87,[102,139,172,209]⟩,⟨.a .z .f .d,.a .a .z .f,.a, .e, .d,68,[101,102,138,172]⟩,⟨.d .a .e .d,.d .a .e .c,.a, .e, .e,69,[101,102,172,209]⟩,
  ⟨.a .a .g .f,.d .a .c .c,.a, .c, .c,125,[70,105,212,249]⟩,⟨.d .a .c .c,.d .z .a .d,.z, .a, .d,106,[70,105,176,249]⟩,⟨.d .z .a .d,.a .b .d .b,.z, .a, .d,35,[68,105,176,249]⟩,⟨.d .z .a .d,.d .z .b .c,.z, .a, .d,34,[66,105,176,249]⟩,⟨.a .z .f .e,.d .z .a .d,.z, .a, .d,52,[66,103,176,249]⟩,⟨.a .c .z .e,.a .c .b .g,.a, .c, .c,69,[103,141,174,177]⟩,
  ⟨.d .a .e .z,.d .a .c .c,.a, .e, .f,70,[66,103,174,177]⟩,⟨.d .z .a .d,.d .a .e .f,.a, .e, .f,88,[66,103,174,249]⟩,⟨.d .z .a .b,.d .z .b .c,.z, .a, .b,34,[66,105,176,213,248]⟩,⟨.a .z .f .e,.d .z .a .b,.z, .a, .b,52,[66,103,176,213,248]⟩,⟨.d .z .a .e,.a .c .z .f,.z, .a, .e,71,[70,107,140,177,250]⟩,⟨.a .z .f .f,.d .z .a .e,.z, .a, .e,53,[70,105,140,177,250]⟩,
  ⟨.d .z .a .e,.a .b .d .b,.z, .a, .e,35,[68,105,140,177,250]⟩,⟨.d .z .a .e,.a .c .g .d,.z, .a, .e,125,[68,105,140,177,248]⟩,⟨.d .z .a .e,.d .z .b .c,.z, .a, .e,34,[66,105,140,177,248]⟩,⟨.a .z .f .e,.d .z .a .e,.z, .a, .e,52,[66,103,140,177,248]⟩,⟨.d .z .a .e,.d .a .c .c,.a, .c, .c,70,[66,103,174,177,248]⟩,⟨.d .z .a .b,.d .a .c .c,.a, .c, .c,88,[66,103,174,213,248]⟩,
  ⟨.d .a .b .b,.d .a .c .c,.a, .b, .b,106,[66,103,174,247,248]⟩,⟨.d .a .b .b,.d .a .e .f,.a, .b, .b,124,[66,103,174,247]⟩,⟨.a .a .e .c,.d .a .c .c,.a, .c, .c,106,[66,103,174,211,248]⟩,⟨.d .a .c .c,.a .c .g .c,.a, .c, .c,124,[66,103,174,211,246]⟩,⟨.d .a .e .b,.d .a .c .c,.a, .c, .c,105,[66,103,174,209,246]⟩,⟨.d .a .c .c,.d .a .b .b,.a, .e, .f,123,[66,103,174,209]⟩,
  ⟨.d .a .e .f,.a .c .b .f,.a, .e, .g,87,[66,103,172,209]⟩,⟨.d .a .e .e,.d .a .e .g,.a, .e, .e,51,[66,101,172,209]⟩,⟨.d .a .e .e,.a .b .d .z,.a, .e, .g,33,[64,101,172,209]⟩,⟨.a .z .d .b,.d .a .e .e,.a, .f, .z,50,[65,66,172,209]⟩,⟨.d .a .f .z,.d .z .c .b,.a, .f, .z,33,[28,65,172,209]⟩,⟨.d .a .f .z,.d .z .c .c,.a, .f, .z,14,[62,65,172,209]⟩,
  ⟨.d .a .e .g,.d .a .f .z,.a, .e, .g,32,[62,101,172,209]⟩,⟨.d .a .e .g,.a .b .f .a,.a, .f, .a,31,[98,101,172,209]⟩,⟨.a .a .z .f,.d .a .e .c,.a, .e, .c,69,[102,137,172,209]⟩,⟨.d .a .e .c,.a .b .f .b,.a, .e, .c,51,[100,137,172,209]⟩,⟨.d .a .e .c,.d .a .f .a,.a, .e, .c,50,[98,137,172,209]⟩,⟨.a .a .z .e,.d .a .e .c,.a, .e, .c,68,[98,135,172,209]⟩,
  ⟨.a .c .b .e,.a .c .d .g,.a, .f, .a,85,[135,173,206,209]⟩,⟨.d .a .e .c,.d .a .f .a,.a, .f, .b,86,[98,135,206,209]⟩,⟨.d .a .d .z,.d .a .f .b,.a, .f, .b,104,[98,135,206,245]⟩,⟨.a .a .g .c,.d .a .f .b,.a, .f, .b,122,[98,135,206,243]⟩,⟨.a .a .g .b,.d .a .f .b,.a, .f, .c,121,[98,135,206,241]⟩,⟨.d .a .e .a,.d .a .f .c,.a, .e, .a,67,[98,171,206,241]⟩,
  ⟨.a .c .d .f,.a .c .b .d,.a, .f, .d,102,[168,171,207,241]⟩,⟨.d .a .e .a,.d .a .f .d,.a, .f, .e,103,[98,168,171,241]⟩,⟨.d .a .e .c,.a .c .b .e,.a, .e, .c,86,[98,135,170,209]⟩,⟨.a .a .e .a,.d .a .e .c,.a, .e, .c,104,[98,135,170,207]⟩,⟨.d .a .f .c,.d .a .e .c,.a, .f, .f,103,[98,135,170,241]⟩,⟨.d .a .f .f,.d .a .f .e,.a, .f, .e,85,[98,135,168,241]⟩,
  ⟨.a .z .f .b,.a .a .z .d,.a, .f, .f,66,[97,98,134,168]⟩,⟨.d .a .f .f,.d .a .f .e,.a, .f, .g,67,[97,98,168,241]⟩,⟨.a .z .f .c,.d .a .c .e,.a, .c, .e,50,[62,99,208,245]⟩,⟨.a .z .f .c,.d .a .e .g,.a, .e, .g,50,[62,99,172,209]⟩,⟨.d .a .e .z,.a .c .z .e,.a, .e, .z,70,[66,103,138,177]⟩,⟨.d .z .a .d,.d .a .e .z,.z, .a, .d,88,[66,103,138,249]⟩,
  ⟨.d .z .a .e,.a .c .z .e,.z, .a, .e,70,[66,103,138,177,248]⟩,⟨.d .z .a .b,.d .z .a .e,.z, .a, .b,88,[66,103,138,213,248]⟩,⟨.d .z .a .z,.a .c .z .g,.z, .a, .z,54,[70,107,142,145,216]⟩,⟨.a .a .c .c,.d .z .a .z,.z, .a, .z,72,[70,107,142,179,216]⟩,⟨.a .c .e .c,.a .c .g .e,.a, .g, .z,107,[179,181,217,250]⟩,⟨.d .z .b .z,.d .a .g .z,.z, .b, .z,90,[70,107,142,179,217,250]⟩,
  ⟨.d .z .a .z,.d .z .b .z,.z, .a, .z,108,[70,107,142,179,250]⟩,⟨.d .z .b .a,.d .a .b .f,.z, .b, .z,107,[70,107,142,179,212,251]⟩,⟨.d .z .a .z,.d .z .b .z,.z, .a, .z,125,[70,107,142,179,212]⟩,⟨.a .a .c .b,.d .z .a .z,.z, .a, .z,89,[70,107,142,177,212]⟩,⟨.d .z .a .z,.a .c .z .f,.z, .a, .z,71,[70,107,140,177,212]⟩,⟨.a .z .f .f,.d .z .a .z,.z, .a, .z,53,[70,105,140,177,212]⟩,
  ⟨.d .z .a .z,.a .b .d .b,.z, .a, .z,35,[68,105,140,177,212]⟩,⟨.d .z .a .z,.d .z .b .c,.z, .a, .z,34,[66,105,140,177,212]⟩,⟨.a .z .f .e,.d .z .a .z,.z, .a, .z,52,[66,103,140,177,212]⟩,⟨.d .z .a .z,.a .c .z .e,.z, .a, .z,70,[66,103,138,177,212]⟩,⟨.a .a .e .c,.a .a .c .a,.z, .b, .z,87,[138,176,211,212]⟩,⟨.d .z .b .z,.d .z .a .z,.z, .a, .z,88,[66,103,138,211,212]⟩,
  ⟨.d .z .a .z,.d .z .a .b,.z, .a, .z,106,[66,103,138,211,248]⟩,⟨.a .a .g .e,.d .z .a .z,.z, .a, .b,105,[66,103,138,247,248]⟩,⟨.d .z .a .b,.d .z .a .d,.z, .a, .b,124,[66,103,138,247]⟩,⟨.d .z .a .z,.a .c .g .c,.z, .a, .z,124,[66,103,138,211,246]⟩,⟨.d .a .e .b,.d .z .a .z,.z, .a, .z,105,[66,103,138,209,246]⟩,⟨.a .a .c .a,.d .z .a .e,.z, .a, .d,88,[66,103,138,175,248]⟩,
  ⟨.a .c .e .a,.a .c .g .c,.z, .a, .e,105,[175,213,246,249]⟩,⟨.d .z .b .b,.d .z .a .e,.z, .a, .e,106,[66,103,138,175,246,249]⟩,⟨.d .z .a .d,.d .z .a .e,.z, .a, .d,124,[66,103,138,175,246]⟩,⟨.d .z .a .d,.d .z .b .d,.z, .a, .d,123,[66,103,138,175,208]⟩,⟨.a .a .c .z,.d .z .a .d,.z, .a, .d,87,[66,103,138,173,208]⟩,⟨.d .z .a .d,.d .z .a .z,.z, .a, .z,104,[66,103,138,173,246]⟩,
  ⟨.d .z .a .z,.d .z .a .b,.z, .a, .z,123,[66,103,138,173]⟩,⟨.d .z .a .z,.a .c .z .d,.z, .a, .z,69,[66,103,136,173]⟩,⟨.a .z .f .d,.d .z .a .z,.z, .a, .b,51,[66,101,136,173]⟩,⟨.d .z .a .b,.a .b .d .z,.z, .a, .d,33,[64,101,136,173]⟩,⟨.d .z .c .a,.d .z .a .z,.z, .a, .z,51,[65,66,136,173]⟩,⟨.d .z .a .z,.d .z .c .b,.z, .a, .z,33,[28,65,136,173]⟩,
  ⟨.d .z .a .z,.d .z .c .c,.z, .a, .z,14,[62,65,136,173]⟩,⟨.d .z .a .d,.d .z .a .z,.z, .a, .z,32,[62,101,136,173]⟩,⟨.a .z .f .c,.d .z .a .z,.z, .a, .z,50,[62,99,136,173]⟩,⟨.a .c .z .c,.a .c .b .e,.z, .a, .d,67,[99,137,170,173]⟩,⟨.d .z .a .z,.d .z .a .d,.z, .a, .e,68,[62,99,170,173]⟩,⟨.d .a .e .g,.d .z .a .e,.z, .a, .e,86,[62,99,170,209]⟩,
  ⟨.d .z .a .e,.a .c .d .g,.z, .b, .z,85,[62,99,206,209]⟩,⟨.d .a .c .e,.d .z .b .z,.z, .b, .z,104,[62,99,206,245]⟩,⟨.a .a .g .c,.d .z .b .z,.z, .b, .z,122,[62,99,206,243]⟩,⟨.a .a .g .b,.d .z .b .z,.z, .b, .a,121,[62,99,206,241]⟩,⟨.d .a .e .a,.d .z .b .a,.z, .b, .b,49,[62,171,206,241]⟩,⟨.d .z .b .b,.d .a .f .d,.z, .b, .b,103,[62,168,171,241]⟩,
  ⟨.a .a .e .a,.d .z .a .e,.z, .a, .e,104,[62,99,170,207]⟩,⟨.d .z .b .a,.d .z .a .e,.z, .b, .d,103,[62,99,170,241]⟩,⟨.d .z .b .d,.d .z .b .b,.z, .b, .d,85,[62,99,168,241]⟩,⟨.d .a .f .g,.d .z .b .d,.z, .b, .d,49,[62,97,168,241]⟩,⟨.a .z .d .z,.d .z .b .d,.a, .e, .a,48,[61,62,168,241]⟩,⟨.d .z .d .g,.d .a .d .z,.z, .d, .g,67,[98,171,208,245]⟩,
  ⟨.d .z .d .g,.d .a .c .e,.z, .d, .g,49,[62,171,208,245]⟩,⟨.a .a .g .d,.d .z .f .b,.z, .f, .b,123,[66,101,208,245]⟩,⟨.d .z .f .b,.d .z .c .f,.a, .e, .g,33,[28,101,208,245]⟩,⟨.d .a .e .g,.a .b .a .e,.a, .e, .g,14,[26,101,208,245]⟩,⟨.d .z .a .f,.d .a .e .g,.a, .e, .g,50,[26,63,208,245]⟩,⟨.d .z .d .g,.d .a .e .g,.z, .d, .g,31,[26,171,208,245]⟩,
  ⟨.d .z .d .g,.a .c .d .g,.z, .d, .g,104,[26,171,206,245]⟩,⟨.d .z .f .b,.d .a .e .e,.z, .f, .b,104,[66,101,172,245]⟩,⟨.d .z .f .b,.d .z .c .f,.z, .f, .b,33,[28,101,172,245]⟩,⟨.d .z .f .b,.a .b .a .e,.z, .f, .b,14,[26,101,172,245]⟩,⟨.d .z .a .f,.d .z .f .b,.z, .f, .b,50,[26,63,172,245]⟩,⟨.d .z .a .b,.d .z .c .f,.z, .a, .b,33,[28,101,136,173]⟩,
  ⟨.d .z .a .b,.a .b .a .e,.z, .a, .b,14,[26,101,136,173]⟩,⟨.d .z .a .f,.d .z .a .b,.z, .a, .b,50,[26,63,136,173]⟩,⟨.d .z .c .g,.d .z .a .d,.z, .a, .d,49,[26,63,137,170,173]⟩,⟨.d .z .a .b,.d .z .a .d,.z, .a, .d,68,[26,63,170,173]⟩,⟨.d .z .f .b,.d .z .a .d,.z, .c, .g,86,[26,63,170,245]⟩,⟨.d .z .c .g,.d .z .d .g,.z, .c, .g,85,[26,63,206,245]⟩,
  ⟨.a .a .g .c,.d .z .c .g,.z, .c, .g,122,[26,63,206,243]⟩,⟨.a .a .g .b,.d .z .c .g,.z, .f, .b,121,[26,63,206,241]⟩,⟨.d .a .e .e,.d .z .c .f,.a, .e, .e,33,[28,101,172,209]⟩,⟨.d .a .e .e,.a .b .a .e,.a, .e, .e,14,[26,101,172,209]⟩,⟨.d .z .a .f,.d .a .e .e,.a, .e, .e,50,[26,63,172,209]⟩,⟨.d .a .e .e,.d .z .a .d,.z, .a, .d,86,[26,63,170,209]⟩,
  ⟨.a .a .e .a,.d .z .a .d,.z, .a, .d,104,[26,63,170,207]⟩,⟨.d .z .f .b,.d .z .a .d,.a, .f, .d,103,[26,63,170,241]⟩,⟨.a .a .g .c,.d .z .d .g,.z, .d, .g,122,[26,171,206,243]⟩,⟨.d .z .c .z,.a .c .b .d,.a, .f, .g,102,[168,171,207,243]⟩,⟨.d .z .d .g,.d .a .f .g,.z, .d, .g,103,[26,168,171,243]⟩,⟨.a .a .g .b,.d .z .d .g,.z, .d, .g,121,[26,168,171,241]⟩,
  ⟨.d .a .f .d,.d .z .d .g,.a, .f, .d,85,[26,63,168,241]⟩,⟨.d .a .e .a,.d .a .f .d,.a, .e, .a,31,[26,61,168,241]⟩,⟨.d .a .e .a,.a .b .a .d,.a, .e, .a,13,[24,61,168,241]⟩,⟨.d .a .e .a,.d .z .b .g,.a, .f, .d,12,[58,61,168,241]⟩,⟨.d .z .b .d,.a .b .c .f,.z, .b, .d,31,[60,97,168,241]⟩,⟨.d .z .b .d,.d .a .f .d,.z, .b, .d,30,[58,97,168,241]⟩,
  ⟨.d .z .b .d,.a .b .e .g,.a, .f, .d,29,[94,97,168,241]⟩,⟨.a .a .z .d,.d .a .f .e,.a, .f, .e,67,[98,133,168,241]⟩,⟨.d .a .f .e,.a .b .f .z,.a, .f, .e,49,[96,133,168,241]⟩,⟨.d .a .f .e,.d .a .f .d,.a, .f, .d,48,[94,133,168,241]⟩,⟨.a .a .z .c,.d .a .f .d,.a, .f, .d,66,[94,131,168,241]⟩,⟨.d .a .f .d,.a .c .b .c,.a, .f, .e,84,[94,131,166,241]⟩,
  ⟨.d .a .d .b,.d .z .c .z,.a, .d, .b,103,[134,171,204,243]⟩,⟨.a .a .z .d,.a .a .b .f,.a, .f, .g,84,[133,134,170,204]⟩,⟨.d .a .f .g,.d .a .d .b,.a, .f, .g,85,[133,134,204,243]⟩,⟨.d .a .f .b,.d .z .c .z,.a, .g, .a,103,[98,135,204,243]⟩,⟨.d .a .f .g,.d .a .g .a,.a, .f, .g,67,[98,133,204,243]⟩,⟨.a .z .f .b,.d .a .f .g,.a, .g, .a,66,[97,98,204,243]⟩,
  ⟨.d .z .b .z,.d .z .c .z,.a, .g, .b,103,[62,99,204,243]⟩,⟨.d .a .g .a,.d .a .g .b,.a, .g, .a,49,[62,97,204,243]⟩,⟨.a .z .d .z,.d .a .g .a,.a, .g, .b,48,[61,62,204,243]⟩,⟨.d .z .c .g,.d .z .c .z,.a, .g, .c,103,[26,63,204,243]⟩,⟨.d .a .g .b,.d .a .g .c,.a, .g, .b,31,[26,61,204,243]⟩,⟨.d .a .g .b,.a .b .a .d,.a, .g, .b,13,[24,61,204,243]⟩,
  ⟨.a .a .g .b,.d .a .g .b,.a, .g, .b,121,[24,61,204,241]⟩,⟨.d .a .g .b,.d .z .b .g,.a, .g, .c,12,[58,61,204,241]⟩,⟨.d .a .g .a,.a .b .c .f,.a, .g, .a,31,[60,97,204,243]⟩,⟨.a .a .g .b,.d .a .g .a,.a, .g, .a,121,[60,97,204,241]⟩,⟨.d .a .g .a,.d .a .g .c,.a, .g, .a,30,[58,97,204,241]⟩,⟨.d .a .g .a,.a .b .e .g,.a, .g, .c,29,[94,97,204,241]⟩,
  ⟨.d .a .f .g,.a .b .f .z,.a, .f, .g,49,[96,133,204,243]⟩,⟨.a .a .g .b,.d .a .f .g,.a, .f, .g,121,[96,133,204,241]⟩,⟨.d .a .f .g,.d .a .g .c,.a, .f, .g,48,[94,133,204,241]⟩,⟨.d .a .f .g,.a .c .z .a,.a, .g, .c,47,[130,133,204,241]⟩,⟨.a .a .b .f,.d .a .d .b,.a, .d, .b,85,[134,169,204,243]⟩,⟨.d .a .d .b,.a .c .z .b,.a, .d, .b,67,[132,169,204,243]⟩,
  ⟨.a .a .g .b,.d .a .d .b,.a, .d, .b,121,[132,169,204,241]⟩,⟨.d .a .d .b,.d .a .g .c,.a, .d, .b,66,[130,169,204,241]⟩,⟨.a .a .b .e,.d .a .d .b,.a, .d, .b,84,[130,167,204,241]⟩,⟨.a .a .z .c,.d .a .f .g,.a, .f, .g,66,[94,131,204,241]⟩,⟨.d .a .d .b,.d .a .f .g,.a, .f, .g,65,[94,167,204,241]⟩,⟨.d .a .f .g,.a .c .d .e,.a, .g, .c,102,[94,167,202,241]⟩,
  ⟨.d .a .f .e,.d .a .g .c,.a, .f, .e,83,[94,131,202,241]⟩,⟨.a .a .g .a,.d .a .f .e,.a, .f, .e,120,[94,131,202,239]⟩,⟨.a .a .g .z,.d .a .f .e,.a, .g, .d,119,[94,131,202,237]⟩,⟨.a .a .e .z,.a .a .g .b,.a, .g, .e,120,[205,206,242]⟩,⟨.d .a .g .e,.d .a .f .b,.a, .f, .b,121,[98,135,205,206]⟩,⟨.d .a .f .b,.d .a .e .c,.a, .e, .c,103,[98,135,170,205]⟩,
  ⟨.d .a .e .c,.a .c .b .d,.a, .e, .c,85,[98,135,168,205]⟩,⟨.d .a .f .f,.d .a .e .c,.a, .f, .f,67,[97,98,168,205]⟩,⟨.d .a .g .e,.d .z .b .z,.z, .b, .z,121,[62,99,205,206]⟩,⟨.d .z .b .z,.d .z .a .e,.a, .g, .f,103,[62,99,170,205]⟩,⟨.d .a .g .f,.a .c .b .d,.a, .g, .g,85,[62,99,168,205]⟩,⟨.d .a .f .f,.d .a .g .g,.a, .f, .f,49,[62,97,168,205]⟩,
  ⟨.a .z .d .z,.d .a .f .f,.a, .g, .g,48,[61,62,168,205]⟩,⟨.d .a .g .e,.d .z .c .g,.z, .c, .g,121,[26,63,205,206]⟩,⟨.d .z .c .g,.d .z .a .d,.b, .z, .z,103,[26,63,170,205]⟩,⟨.d .b .z .z,.a .c .b .d,.b, .z, .a,85,[26,63,168,205]⟩,⟨.d .a .g .g,.d .b .z .a,.a, .g, .g,31,[26,61,168,205]⟩,⟨.d .a .g .g,.a .b .a .d,.a, .g, .g,13,[24,61,168,205]⟩,
  ⟨.d .a .g .g,.d .z .b .g,.b, .z, .a,12,[58,61,168,205]⟩,⟨.d .a .f .f,.a .b .c .f,.a, .f, .f,31,[60,97,168,205]⟩,⟨.d .a .f .f,.d .b .z .a,.a, .f, .f,30,[58,97,168,205]⟩,⟨.d .a .f .f,.a .b .e .g,.b, .z, .a,29,[94,97,168,205]⟩,⟨.a .a .z .d,.d .a .e .c,.a, .e, .c,67,[98,133,168,205]⟩,⟨.d .a .e .c,.a .b .f .z,.a, .e, .c,49,[96,133,168,205]⟩,
  ⟨.d .a .e .c,.d .b .z .a,.a, .e, .c,48,[94,133,168,205]⟩,⟨.a .a .z .c,.d .a .e .c,.a, .e, .c,66,[94,131,168,205]⟩,⟨.d .a .e .c,.a .c .b .c,.b, .z, .a,84,[94,131,166,205]⟩,⟨.a .a .d .g,.d .b .z .a,.b, .z, .a,102,[94,131,166,203]⟩,⟨.d .a .g .d,.d .b .z .a,.a, .g, .d,101,[94,131,166,237]⟩,⟨.a .a .g .a,.d .a .g .c,.a, .g, .c,120,[94,167,202,239]⟩,
  ⟨.d .z .d .f,.a .c .b .b,.b, .z, .b,100,[164,167,203,239]⟩,⟨.d .a .g .c,.d .b .z .b,.a, .g, .c,101,[94,164,167,239]⟩,⟨.a .a .g .z,.d .a .g .c,.a, .g, .c,119,[94,164,167,237]⟩,⟨.d .a .g .d,.d .a .g .c,.a, .g, .c,83,[94,131,164,237]⟩,⟨.a .z .f .z,.a .a .z .b,.a, .g, .d,64,[93,94,130,164]⟩,⟨.d .a .g .d,.d .a .g .c,.b, .z, .c,65,[93,94,164,237]⟩,
  ⟨.a .z .f .a,.d .z .b .d,.z, .b, .d,48,[58,95,168,241]⟩,⟨.d .a .f .d,.d .z .b .d,.z, .b, .d,47,[58,131,168,241]⟩,⟨.d .z .b .d,.a .c .b .c,.a, .f, .d,84,[58,131,166,241]⟩,⟨.a .z .f .a,.d .a .g .a,.a, .g, .a,48,[58,95,204,241]⟩,⟨.d .a .f .g,.d .a .g .a,.a, .f, .g,47,[58,167,204,241]⟩,⟨.d .a .f .g,.a .c .d .e,.a, .g, .a,102,[58,167,202,241]⟩,
  ⟨.d .a .f .d,.d .a .g .a,.a, .f, .d,83,[58,131,202,241]⟩,⟨.d .a .f .c,.d .z .b .a,.a, .f, .c,49,[62,135,206,241]⟩,⟨.a .a .c .a,.a .a .z .g,.b, .z, .d,69,[102,140,175,176]⟩,⟨.d .b .z .d,.d .a .b .g,.a, .b, .g,88,[102,140,175,212,249]⟩,⟨.d .a .b .g,.d .a .z .d,.a, .z, .d,70,[102,175,212,249]⟩,⟨.d .a .z .d,.a .c .e .a,.a, .b, .g,106,[102,175,210,249]⟩,
  ⟨.a .a .g .e,.d .a .b .g,.a, .b, .g,124,[102,175,210,247]⟩,⟨.d .z .b .e,.a .c .b .f,.b, .z, .d,104,[172,175,211,247]⟩,⟨.d .a .b .g,.d .b .z .d,.a, .b, .g,105,[102,172,175,247]⟩,⟨.d .a .a .e,.d .a .b .g,.a, .a, .e,87,[102,139,172,247]⟩,⟨.a .a .z .f,.d .a .a .e,.a, .b, .g,69,[102,137,172,247]⟩,⟨.d .a .b .g,.a .b .f .b,.a, .b, .g,51,[100,137,172,247]⟩,
  ⟨.d .a .e .d,.d .a .a .e,.a, .a, .e,69,[101,102,172,247]⟩,⟨.d .a .z .d,.d .a .c .d,.a, .z, .d,51,[66,175,212,249]⟩,⟨.d .a .z .d,.a .c .e .a,.a, .z, .d,106,[66,175,210,249]⟩,⟨.a .a .g .e,.d .a .z .d,.a, .z, .d,124,[66,175,210,247]⟩,⟨.d .a .z .d,.d .b .z .d,.a, .z, .d,105,[66,172,175,247]⟩,⟨.d .a .b .b,.d .a .z .d,.a, .z, .d,87,[66,103,172,247]⟩,
  ⟨.d .a .a .e,.d .a .z .d,.a, .z, .d,51,[66,101,172,247]⟩,⟨.d .a .z .d,.a .b .d .z,.a, .z, .d,33,[64,101,172,247]⟩,⟨.d .a .b .g,.d .a .z .d,.a, .z, .d,50,[64,137,172,247]⟩,⟨.d .a .a .c,.a .c .b .f,.a, .a, .c,87,[102,139,172,209,246]⟩,⟨.a .a .z .f,.d .a .a .c,.a, .a, .e,69,[102,137,172,209,246]⟩,⟨.d .a .a .e,.a .b .f .b,.a, .a, .e,51,[100,137,172,209,246]⟩,
  ⟨.d .a .e .d,.d .a .a .c,.a, .a, .c,69,[101,102,172,209,246]⟩,⟨.d .a .c .c,.a .c .b .f,.a, .b, .b,87,[66,103,172,209,246]⟩,⟨.d .a .a .c,.d .a .b .b,.a, .a, .c,51,[66,101,172,209,246]⟩,⟨.d .a .a .c,.a .b .d .z,.a, .a, .c,33,[64,101,172,209,246]⟩,⟨.d .a .a .e,.d .a .a .c,.a, .a, .c,50,[64,137,172,209,246]⟩,⟨.d .a .a .c,.d .a .z .d,.a, .z, .d,123,[64,137,172,209]⟩,
  ⟨.d .a .z .d,.d .a .f .z,.a, .z, .d,32,[62,137,172,209]⟩,⟨.a .a .c .a,.d .a .e .z,.a, .a, .c,88,[66,103,138,175]⟩,⟨.a .c .b .f,.a .c .z .d,.a, .a, .e,86,[136,139,175,209]⟩,⟨.d .a .a .c,.d .a .a .e,.a, .a, .c,69,[66,103,136,175,209]⟩,⟨.d .a .e .f,.d .a .a .c,.a, .a, .c,87,[66,103,136,209]⟩,⟨.a .z .f .d,.d .a .a .c,.a, .a, .e,51,[66,101,136,209]⟩,
  ⟨.d .a .a .e,.a .b .d .z,.a, .a, .e,33,[64,101,136,209]⟩,⟨.d .z .c .a,.d .a .a .c,.z, .c, .a,51,[65,66,136,209]⟩,⟨.d .z .c .a,.d .z .c .b,.z, .c, .a,33,[28,65,136,209]⟩,⟨.d .z .c .a,.d .z .c .c,.z, .c, .a,14,[62,65,136,209]⟩,⟨.d .a .a .e,.d .z .c .a,.z, .c, .a,32,[62,101,136,209]⟩,⟨.a .a .z .e,.a .z .f .c,.a, .a, .c,49,[62,100,135,136]⟩,
  ⟨.d .a .a .c,.d .z .c .a,.z, .c, .a,50,[62,135,136,209]⟩,⟨.d .z .c .a,.d .a .z .d,.z, .c, .a,68,[62,135,172,209]⟩,⟨.d .z .c .a,.a .c .b .e,.a, .z, .d,86,[62,135,170,209]⟩,⟨.a .a .e .a,.d .a .z .d,.a, .z, .d,104,[62,135,170,207]⟩,⟨.d .a .f .c,.d .a .z .d,.a, .a, .c,103,[62,135,170,241]⟩,⟨.d .a .a .c,.d .z .b .b,.z, .b, .b,85,[62,135,168,241]⟩,
  ⟨.d .z .b .b,.a .c .z .b,.z, .b, .b,84,[62,132,135,241]⟩,⟨.d .z .a .z,.a .c .z .c,.z, .a, .z,68,[62,99,134,173]⟩,⟨.a .a .b .g,.d .z .a .z,.z, .a, .z,86,[62,99,134,171]⟩,⟨.d .z .a .e,.d .z .a .z,.z, .a, .e,85,[62,99,134,207]⟩,⟨.d .z .b .a,.d .z .a .e,.z, .b, .a,103,[62,99,134,241]⟩,⟨.d .z .b .a,.d .z .b .b,.z, .b, .a,67,[62,99,132,241]⟩,
  ⟨.d .z .c .e,.d .z .b .a,.z, .b, .b,49,[61,62,132,241]⟩,⟨.d .a .d .z,.d .a .c .e,.a, .a, .c,49,[62,135,208,245]⟩,⟨.d .a .a .c,.d .a .e .g,.a, .a, .c,31,[26,135,208,245]⟩,⟨.d .z .c .a,.d .a .e .e,.z, .c, .a,31,[26,135,172,209]⟩
]
noncomputable def db3 : Bx8 := .n8 (.n8 (.n8 (.lf [2,36]) (.lf [51,52]) (.lf [13,48,50]) (.lf [13,48,85]) (.lf [11,46,85]) (.lf [11,46,119,120]) (.lf [7,42,115,116]) (.lf [7,42,79,116])) (.n8 (.lf [62,99,134,171]) (.lf [70,73,108,181,216]) (.lf [26,63,136,173]) (.lf [70,107,142,215,250]) (.lf [26,63,170,207]) (.lf [62,99,134,207]) (.lf [26,63,100]) (.lf [37,70])) (.n8 (.lf [62,99,205,206]) (.lf [62,99,132,241]) (.lf [61,62,132,241]) (.lf [66,69]) (.lf [58,131,168,241]) (.lf [208,211,247]) (.lf [72,109,111,146,183]) (.lf [25,58,61])) (.n8 (.lf [204,207,243]) (.lf [26,135,172,209]) (.lf [28,65,67]) (.lf [29,62,65]) (.lf [72,109,144,217]) (.lf [61,62,98,132]) (.lf [28,67,101]) (.lf [26,63,205,206])) (.n8 (.lf [26,63,134,137]) (.lf [22,59,94,133]) (.lf [22,59,130,133]) (.lf [22,59,94,167,168]) (.lf [23,57]) (.lf [23,59,93]) (.lf [200,203,239]) (.lf [26,168,171,241])) (.n8 (.lf [196,199,235]) (.lf [192,195,231]) (.lf [57,92,129,166,200]) (.lf [57,92,131,165]) (.lf [55,56]) (.lf [56,91,92]) (.lf [52,87,88]) (.lf [55,90,127,164])) (.n8 (.lf [55,90,163,164]) (.lf [84,87,123,157]) (.lf [26,63,206,241]) (.lf [88,91,127,161]) (.lf [129,130,166,200]) (.lf [127,165,198,201]) (.lf [44,47,83,117]) (.lf [160,163,199,235])) (.n8 (.lf [86,124,159,160]) (.lf [152,155,191,227]) (.lf [80,83,119,153]) (.lf [12,47,48]) (.lf [36,73,111,146,183]) (.lf [123,161,194,197]) (.lf [40,43,79,113]) (.lf [156,159,195,231]))) (.n8 (.n8 (.lf [48,51,87,121]) (.lf [112,115,151,185]) (.lf [8,43,44]) (.lf [188,191,227]) (.lf [62,135,170,207]) (.lf [13,50,84]) (.lf [72,75,111,145]) (.lf [184,187,223])) (.n8 (.lf [141,142,212,251]) (.lf [76,79,115,149]) (.lf [193,194,230]) (.lf [26,135,208,245]) (.lf [70,73,144,217]) (.lf [64,101,136,209]) (.lf [185,186,222]) (.lf [189,190,226])) (.n8 (.lf [70,143,145,214,217]) (.lf [4,39,40]) (.lf [66,103,172,209,246]) (.lf [70,107,142,251]) (.lf [180,183,219]) (.lf [37,73,106]) (.lf [212,215,251]) (.lf [100,137,172,247])) (.n8 (.lf [2,38,72]) (.lf [144,147,183,219]) (.lf [104,107,143,177]) (.lf [66,103,174,209,246]) (.lf [66,103,212,249]) (.lf [62,99,208,245]) (.lf [69,102,105]) (.lf [178,180,216,251])) (.n8 (.lf [98,135,208,245]) (.lf [213,214,250]) (.lf [130,167,204,241]) (.lf [105,106,142,176]) (.lf [181,182,218]) (.lf [108,111,147,181]) (.lf [142,144,180,215]) (.lf [70,107,140,177])) (.n8 (.lf [66,103,138,177]) (.lf [24,61,168,241]) (.lf [209,210,246]) (.lf [94,131,168,205]) (.lf [101,102,138,172]) (.lf [26,63,172,209]) (.lf [66,103,174,209]) (.lf [26,63,208,245])) (.n8 (.lf [62,65,172,209]) (.lf [135,173,206,209]) (.lf [98,135,205,206]) (.lf [62,135,206,241]) (.lf [58,131,202,241]) (.lf [94,131,202,239]) (.lf [58,97,168,205]) (.lf [58,167,204,241])) (.n8 (.lf [179,181,217,250]) (.lf [58,167,202,241]) (.lf [24,61,204,241]) (.lf [94,131,164,237]) (.lf [93,94,130,164]) (.lf [205,206,242]) (.lf [62,99,170,205]) (.lf [24,61,168,205]))) (.n8 (.n8 (.lf [26,63,170,205]) (.lf [94,131,166,203]) (.lf [164,167,203,239]) (.lf [93,94,164,237]) (.lf [172,175,211,247]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok2 : eqOptBx (runSteps 6 fl0 axBx db2 steps2) db3 = true := by decide +kernel

noncomputable def steps3 : List St := [
  ⟨.d .z .c .a,.d .a .f .a,.a, .a, .e,86,[26,135,206,209]⟩,⟨.d .a .a .c,.d .a .a .e,.a, .a, .c,104,[26,135,206,245]⟩,⟨.a .a .g .c,.d .a .a .c,.a, .a, .c,122,[26,135,206,243]⟩,⟨.a .a .g .b,.d .a .a .c,.a, .a, .e,121,[26,135,206,241]⟩,⟨.d .z .c .a,.a .c .b .e,.z, .c, .a,86,[26,135,170,209]⟩,⟨.a .a .e .a,.d .z .c .a,.z, .c, .a,104,[26,135,170,207]⟩,
  ⟨.d .a .a .e,.d .z .c .a,.a, .a, .e,103,[26,135,170,241]⟩,⟨.d .a .a .e,.d .z .d .g,.z, .d, .g,85,[26,135,168,241]⟩,⟨.d .z .d .g,.a .c .z .b,.z, .d, .g,84,[26,132,135,241]⟩,⟨.d .z .a .b,.d .z .d .z,.z, .a, .b,68,[26,63,134,173]⟩,⟨.a .a .b .g,.d .z .a .b,.z, .a, .b,86,[26,63,134,171]⟩,⟨.d .z .a .d,.d .z .a .b,.z, .a, .d,85,[26,63,134,207]⟩,
  ⟨.d .z .f .b,.d .z .a .d,.z, .d, .z,103,[26,63,134,241]⟩,⟨.d .z .d .z,.d .z .d .g,.z, .d, .z,67,[26,63,132,241]⟩,⟨.d .z .b .b,.d .z .d .z,.z, .b, .b,31,[26,61,132,241]⟩,⟨.d .z .b .b,.a .b .a .d,.z, .b, .b,13,[24,61,132,241]⟩,⟨.d .z .b .b,.d .z .b .g,.z, .d, .z,12,[58,61,132,241]⟩,⟨.a .z .f .b,.d .z .b .a,.z, .b, .a,49,[62,97,132,241]⟩,
  ⟨.d .z .b .a,.a .b .c .f,.z, .b, .a,31,[60,97,132,241]⟩,⟨.d .z .b .a,.d .z .d .z,.z, .b, .a,30,[58,97,132,241]⟩,⟨.a .z .f .a,.d .z .b .a,.z, .b, .a,48,[58,95,132,241]⟩,⟨.d .z .b .a,.a .c .z .a,.z, .b, .a,66,[58,95,130,241]⟩,⟨.d .z .b .a,.d .a .f .d,.z, .b, .a,65,[58,95,202,241]⟩,⟨.a .a .g .a,.d .z .b .a,.z, .b, .a,120,[58,95,202,239]⟩,
  ⟨.a .a .g .z,.d .z .b .a,.z, .d, .z,119,[58,95,202,237]⟩,⟨.a .z .f .a,.d .a .f .f,.z, .d, .g,48,[58,95,168,205]⟩,⟨.d .a .e .c,.d .z .d .g,.z, .d, .g,47,[58,131,168,205]⟩,⟨.d .z .d .g,.a .c .b .c,.z, .f, .b,84,[58,131,166,205]⟩,⟨.d .z .c .g,.d .z .a .d,.z, .a, .d,103,[26,63,134,205]⟩,⟨.d .a .g .e,.d .a .a .c,.z, .c, .g,121,[26,135,205,206]⟩,
  ⟨.d .z .c .g,.d .z .c .a,.z, .c, .a,103,[26,135,170,205]⟩,⟨.a .c .b .d,.a .c .z .b,.z, .c, .g,84,[132,135,171,205]⟩,⟨.d .z .c .a,.d .z .c .g,.z, .c, .a,85,[26,132,135,205]⟩,⟨.d .z .a .d,.d .z .c .a,.z, .a, .d,67,[26,63,132,205]⟩,⟨.d .a .f .b,.d .z .b .z,.z, .c, .a,49,[62,135,205,206]⟩,⟨.d .z .c .a,.d .a .z .d,.z, .c, .a,103,[62,135,170,205]⟩,
  ⟨.d .z .c .a,.d .z .c .g,.z, .c, .a,85,[62,132,135,205]⟩,⟨.d .z .b .z,.d .z .a .e,.z, .a, .e,103,[62,99,134,205]⟩,⟨.d .z .a .e,.d .z .c .a,.z, .a, .e,67,[62,99,132,205]⟩,⟨.d .z .c .e,.d .z .a .e,.z, .b, .z,49,[61,62,132,205]⟩,⟨.d .z .b .z,.d .z .a .d,.z, .a, .d,31,[26,61,132,205]⟩,⟨.d .z .a .d,.a .b .a .d,.z, .a, .d,13,[24,61,132,205]⟩,
  ⟨.d .z .a .d,.d .z .b .g,.z, .b, .z,12,[58,61,132,205]⟩,⟨.a .z .f .b,.d .z .a .e,.z, .a, .e,49,[62,97,132,205]⟩,⟨.d .z .a .e,.a .b .c .f,.z, .a, .e,31,[60,97,132,205]⟩,⟨.d .z .a .e,.d .z .b .z,.z, .a, .e,30,[58,97,132,205]⟩,⟨.a .z .f .a,.d .z .a .e,.z, .a, .e,48,[58,95,132,205]⟩,⟨.d .z .a .e,.a .c .z .a,.z, .a, .e,66,[58,95,130,205]⟩,
  ⟨.d .z .a .e,.d .z .f .b,.z, .a, .e,65,[58,95,166,205]⟩,⟨.a .a .d .g,.d .z .a .e,.z, .a, .e,102,[58,95,166,203]⟩,⟨.d .z .d .z,.d .z .a .e,.z, .b, .z,101,[58,95,166,237]⟩,⟨.a .a .g .a,.d .a .g .a,.z, .c, .a,120,[58,167,202,239]⟩,⟨.d .z .c .a,.d .b .z .b,.z, .c, .a,101,[58,164,167,239]⟩,⟨.a .a .g .z,.d .z .c .a,.z, .c, .a,119,[58,164,167,237]⟩,
  ⟨.d .z .b .z,.d .z .c .a,.z, .b, .z,83,[58,95,164,237]⟩,⟨.d .b .z .c,.d .z .b .z,.z, .b, .z,47,[58,93,164,237]⟩,⟨.d .z .b .z,.a .b .c .d,.z, .c, .a,29,[56,93,164,237]⟩,⟨.d .z .e .e,.d .z .c .a,.z, .c, .g,46,[56,91,164,237]⟩,⟨.a .z .c .f,.d .z .b .z,.z, .b, .z,46,[57,58,164,237]⟩,⟨.a .c .f .f,.d .z .b .z,.z, .b, .z,118,[57,58,164,239]⟩,
  ⟨.d .a .e .a,.a .b .a .c,.z, .d, .z,12,[22,61,168,241]⟩,⟨.a .z .c .g,.d .z .d .z,.z, .d, .z,30,[22,59,168,241]⟩,⟨.d .z .b .d,.d .z .d .z,.z, .b, .d,29,[22,131,168,241]⟩,⟨.d .z .b .d,.a .c .b .c,.z, .b, .d,84,[22,131,166,241]⟩,⟨.d .a .g .b,.a .b .a .c,.z, .d, .z,12,[22,61,204,241]⟩,⟨.a .z .c .g,.d .z .d .z,.z, .d, .z,30,[22,59,204,241]⟩,
  ⟨.d .a .f .g,.d .z .d .z,.z, .d, .z,29,[22,167,204,241]⟩,⟨.d .z .d .z,.a .c .d .e,.z, .d, .z,102,[22,167,202,241]⟩,⟨.d .z .b .d,.d .z .d .z,.z, .b, .d,83,[22,131,202,241]⟩,⟨.d .z .b .b,.a .b .a .c,.z, .b, .b,12,[22,61,132,241]⟩,⟨.a .z .c .g,.d .z .b .b,.z, .b, .b,30,[22,59,132,241]⟩,⟨.d .z .b .b,.d .z .d .b,.z, .b, .b,66,[22,59,130,241]⟩,
  ⟨.d .z .b .b,.d .z .b .d,.z, .b, .b,65,[22,59,202,241]⟩,⟨.a .a .g .a,.d .z .b .b,.z, .b, .b,120,[22,59,202,239]⟩,⟨.d .z .b .b,.d .z .d .d,.z, .f, .b,11,[57,59,202,239]⟩,⟨.d .a .g .g,.a .b .a .c,.a, .z, .d,12,[22,61,168,205]⟩,⟨.a .z .c .g,.d .a .z .d,.a, .z, .d,30,[22,59,168,205]⟩,⟨.d .z .d .g,.d .a .z .d,.z, .d, .g,29,[22,131,168,205]⟩,
  ⟨.d .z .d .g,.a .c .b .c,.z, .d, .g,84,[22,131,166,205]⟩,⟨.d .z .a .d,.a .b .a .c,.z, .a, .d,12,[22,61,132,205]⟩,⟨.a .z .c .g,.d .z .a .d,.z, .a, .d,30,[22,59,132,205]⟩,⟨.d .z .a .d,.d .z .d .b,.z, .a, .d,66,[22,59,130,205]⟩,⟨.d .z .a .d,.d .z .d .g,.z, .a, .d,65,[22,59,166,205]⟩,⟨.a .a .d .g,.d .z .a .d,.z, .a, .d,102,[22,59,166,203]⟩,
  ⟨.d .z .a .d,.d .z .d .d,.a, .z, .d,11,[57,59,166,203]⟩,⟨.d .z .f .b,.d .a .z .d,.a, .a, .c,101,[57,59,166,239]⟩,⟨.d .z .b .z,.d .a .a .c,.z, .b, .z,29,[57,164,166,239]⟩,⟨.a .a .g .a,.d .z .d .z,.z, .d, .z,120,[22,167,202,239]⟩,⟨.d .z .d .z,.d .z .d .d,.z, .d, .z,11,[57,167,202,239]⟩,⟨.d .z .d .z,.d .b .z .b,.a, .a, .c,101,[57,164,167,239]⟩,
  ⟨.d .z .b .z,.d .a .a .c,.z, .b, .z,83,[57,164,239]⟩,⟨.a .a .g .z,.d .z .b .z,.z, .b, .z,119,[57,164,237]⟩,⟨.d .z .c .g,.d .z .b .z,.a, .a, .e,28,[91,164,237]⟩,⟨.a .a .f .g,.d .a .a .e,.a, .a, .e,118,[91,164,198,235]⟩,⟨.a .a .d .f,.a .a .g .z,.a, .b, .b,118,[201,202,238]⟩,⟨.d .a .b .b,.d .a .f .e,.a, .b, .g,119,[94,131,201,202]⟩,
  ⟨.d .a .b .g,.d .b .z .a,.a, .b, .g,101,[94,131,166,201]⟩,⟨.d .a .b .g,.a .c .b .b,.a, .b, .g,83,[94,131,164,201]⟩,⟨.d .a .g .d,.d .a .b .g,.a, .c, .c,65,[93,94,164,201]⟩,⟨.d .a .b .b,.d .z .b .a,.a, .c, .d,119,[58,95,201,202]⟩,⟨.d .a .c .d,.d .z .a .e,.a, .c, .d,101,[58,95,166,201]⟩,⟨.d .a .c .d,.a .c .b .b,.a, .c, .d,83,[58,95,164,201]⟩,
  ⟨.d .a .c .c,.d .a .c .d,.a, .c, .c,47,[58,93,164,201]⟩,⟨.d .a .c .c,.a .b .c .d,.a, .c, .d,29,[56,93,164,201]⟩,⟨.d .z .e .e,.d .a .c .d,.a, .c, .e,46,[56,91,164,201]⟩,⟨.a .z .c .f,.d .a .c .c,.a, .c, .c,46,[57,58,164,201]⟩,⟨.d .a .b .b,.d .z .f .b,.a, .d, .z,119,[57,59,201,202]⟩,⟨.d .a .d .z,.d .a .z .d,.a, .d, .z,101,[57,59,166,201]⟩,
  ⟨.d .a .c .c,.d .a .d .z,.a, .c, .c,29,[57,164,166,201]⟩,⟨.d .a .c .c,.a .c .b .b,.a, .c, .c,83,[57,164,201]⟩,⟨.d .a .c .e,.d .a .c .c,.a, .d, .z,28,[91,164,201]⟩,⟨.a .a .d .e,.a .a .b .c,.a, .e, .z,81,[126,164,199,200]⟩,⟨.d .a .e .z,.d .a .d .z,.a, .e, .a,100,[91,126,164,199]⟩,⟨.d .a .a .e,.d .a .e .a,.a, .a, .e,99,[91,126,164,235]⟩,
  ⟨.d .z .b .b,.d .z .d .e,.z, .b, .b,11,[59,93,202,239]⟩,⟨.d .z .b .a,.d .z .b .b,.z, .b, .b,29,[93,95,202,239]⟩,⟨.a .z .f .z,.d .z .b .b,.z, .b, .b,47,[93,128,202,239]⟩,⟨.d .a .b .b,.d .z .b .b,.z, .b, .b,119,[93,128,201,202]⟩,⟨.d .z .a .d,.d .z .d .e,.z, .a, .d,11,[59,93,166,203]⟩,⟨.d .z .a .e,.d .z .a .d,.z, .a, .d,29,[93,95,166,203]⟩,
  ⟨.a .z .f .z,.d .z .a .d,.z, .a, .d,47,[93,128,166,203]⟩,⟨.d .z .b .b,.d .z .a .d,.z, .a, .d,101,[93,128,166,201]⟩,⟨.a .a .b .d,.d .z .a .d,.z, .a, .d,100,[93,128,165,166]⟩,⟨.a .a .b .f,.d .b .z .z,.z, .a, .e,102,[26,63,169,170]⟩,⟨.d .z .a .e,.d .z .a .b,.z, .a, .b,85,[26,63,134,169]⟩,⟨.d .z .a .b,.a .c .z .b,.z, .a, .b,67,[26,63,132,169]⟩,
  ⟨.a .a .b .f,.d .a .g .f,.z, .a, .e,102,[62,99,169,170]⟩,⟨.d .z .a .e,.d .z .a .z,.z, .a, .z,85,[62,99,134,169]⟩,⟨.d .z .a .z,.a .c .z .b,.z, .a, .z,67,[62,99,132,169]⟩,⟨.d .z .c .e,.d .z .a .z,.z, .a, .e,49,[61,62,132,169]⟩,⟨.d .z .a .e,.d .z .a .b,.z, .a, .b,31,[26,61,132,169]⟩,⟨.d .z .a .b,.a .b .a .d,.z, .a, .b,13,[24,61,132,169]⟩,
  ⟨.d .z .a .b,.d .z .b .g,.z, .a, .e,12,[58,61,132,169]⟩,⟨.a .z .f .b,.d .z .a .z,.z, .a, .z,49,[62,97,132,169]⟩,⟨.d .z .a .z,.a .b .c .f,.z, .a, .z,31,[60,97,132,169]⟩,⟨.d .z .a .z,.d .z .a .e,.z, .a, .z,30,[58,97,132,169]⟩,⟨.a .z .f .a,.d .z .a .z,.z, .a, .z,48,[58,95,132,169]⟩,⟨.d .z .a .z,.a .c .z .a,.z, .a, .z,66,[58,95,130,169]⟩,
  ⟨.a .a .b .e,.d .z .a .z,.z, .a, .z,84,[58,95,130,167]⟩,⟨.d .z .a .b,.a .b .a .c,.z, .a, .b,12,[22,61,132,169]⟩,⟨.a .z .c .g,.d .z .a .b,.z, .a, .b,30,[22,59,132,169]⟩,⟨.d .z .a .b,.d .z .d .b,.z, .a, .e,66,[22,59,130,169]⟩,⟨.a .a .b .e,.d .z .a .e,.z, .a, .e,84,[22,59,130,167]⟩,⟨.d .z .a .e,.d .z .d .e,.z, .b, .b,11,[59,93,130,167]⟩,
  ⟨.d .z .a .z,.d .z .b .b,.z, .a, .z,29,[93,95,130,167]⟩,⟨.a .z .f .z,.d .z .a .z,.z, .a, .z,47,[93,128,130,167]⟩,⟨.d .z .a .z,.a .c .z .z,.z, .a, .z,65,[93,128,165,167]⟩,⟨.d .z .a .d,.d .z .a .z,.z, .a, .z,83,[93,128,165]⟩,⟨.d .z .a .z,.a .b .g .g,.z, .a, .d,64,[91,93,126,165]⟩,⟨.a .z .c .f,.d .z .f .b,.z, .b, .b,29,[57,92,202,239]⟩,
  ⟨.d .a .b .b,.d .z .b .b,.z, .b, .b,119,[57,92,201,202]⟩,⟨.a .z .c .f,.d .a .z .d,.z, .c, .e,29,[57,92,166,203]⟩,⟨.d .z .b .b,.d .z .c .e,.z, .b, .b,101,[57,92,166,201]⟩,⟨.a .a .b .d,.d .z .b .b,.z, .c, .e,100,[57,92,165,166]⟩,⟨.d .z .a .e,.d .z .d .d,.z, .a, .e,11,[57,59,130,167]⟩,⟨.a .z .c .f,.d .z .a .e,.z, .a, .e,29,[57,92,130,167]⟩,
  ⟨.d .z .a .e,.d .z .e .c,.z, .a, .e,65,[57,92,165,167]⟩,⟨.d .z .c .e,.d .z .a .e,.z, .a, .e,83,[57,92,165]⟩,⟨.d .z .e .e,.d .z .a .e,.z, .c, .e,28,[91,92,165]⟩,⟨.d .z .c .e,.d .z .a .d,.z, .a, .d,46,[91,126,165]⟩,⟨.d .a .a .e,.d .z .a .d,.z, .d, .b,82,[91,126,235]⟩,⟨.d .a .f .e,.d .z .d .f,.z, .d, .e,101,[94,131,200,239]⟩,
  ⟨.d .a .d .b,.a .c .d .e,.z, .e, .c,102,[130,167,202,241]⟩,⟨.a .a .g .a,.d .z .e .c,.z, .e, .c,120,[130,167,202,239]⟩,⟨.d .z .e .c,.d .z .d .f,.z, .e, .c,101,[130,167,200,239]⟩,⟨.d .z .f .d,.d .z .e .c,.z, .f, .d,83,[129,130,200,239]⟩,⟨.d .z .f .d,.d .z .d .e,.z, .d, .e,65,[94,129,200,239]⟩,⟨.a .z .f .z,.d .z .d .e,.a, .z, .d,64,[93,94,200,239]⟩,
  ⟨.d .z .b .a,.d .z .d .f,.z, .b, .a,101,[58,95,200,239]⟩,⟨.d .a .z .d,.d .z .b .a,.z, .b, .a,47,[58,93,200,239]⟩,⟨.d .z .b .a,.a .b .c .d,.a, .z, .d,29,[56,93,200,239]⟩,⟨.a .a .g .a,.d .z .b .d,.z, .b, .d,120,[22,131,202,239]⟩,⟨.d .z .b .d,.d .z .d .d,.z, .b, .d,11,[57,131,202,239]⟩,⟨.d .z .b .d,.d .z .d .f,.a, .a, .e,101,[57,131,200,239]⟩,
  ⟨.d .a .z .d,.d .a .a .e,.a, .a, .e,28,[93,131,200,239]⟩,⟨.d .z .d .e,.a .b .e .f,.z, .d, .e,47,[92,129,200,239]⟩,⟨.d .z .d .e,.d .a .a .e,.a, .a, .e,46,[129,131,200,239]⟩,⟨.d .z .f .d,.d .a .a .e,.z, .f, .d,65,[129,200,239]⟩,⟨.a .a .g .z,.d .z .f .d,.z, .f, .d,119,[129,200,237]⟩,⟨.a .a .z .a,.d .z .f .d,.a, .a, .e,64,[90,127,200,237]⟩,
  ⟨.a .a .g .z,.d .a .z .d,.a, .d, .b,119,[56,93,200,237]⟩,⟨.d .z .e .e,.d .a .d .b,.a, .d, .b,46,[56,91,200,237]⟩,⟨.d .a .a .e,.d .a .d .b,.a, .e, .c,45,[56,127,200,237]⟩,⟨.a .z .c .f,.d .z .b .a,.z, .b, .a,46,[57,58,200,239]⟩,⟨.d .z .b .a,.d .z .f .b,.z, .b, .a,29,[57,200,202,239]⟩,⟨.d .z .b .a,.d .z .d .f,.z, .b, .a,101,[57,200,239]⟩,
  ⟨.a .a .g .z,.d .z .b .a,.z, .b, .a,119,[57,200,237]⟩,⟨.d .a .e .c,.d .z .b .a,.z, .f, .b,28,[127,200,237]⟩,⟨.a .a .f .g,.a .a .d .e,.a, .e, .c,99,[162,200,235,236]⟩,⟨.d .a .e .c,.d .z .f .b,.z, .f, .b,118,[127,162,200,235]⟩,⟨.d .a .b .b,.d .z .b .d,.a, .e, .d,119,[57,131,201,202]⟩,⟨.a .a .d .g,.d .z .d .g,.z, .d, .g,102,[22,131,166,203]⟩,
  ⟨.d .z .d .g,.d .z .d .d,.z, .d, .g,11,[57,131,166,203]⟩,⟨.d .a .e .d,.d .z .d .g,.a, .e, .d,101,[57,131,166,201]⟩,⟨.d .a .e .d,.a .c .b .b,.a, .e, .d,83,[57,131,164,201]⟩,⟨.d .a .c .d,.d .a .e .d,.a, .c, .d,28,[93,131,164,201]⟩,⟨.a .a .z .b,.d .a .b .g,.a, .b, .g,65,[94,129,164,201]⟩,⟨.d .a .b .g,.a .b .e .f,.a, .b, .g,47,[92,129,164,201]⟩,
  ⟨.d .a .b .g,.d .a .c .d,.a, .b, .g,46,[129,131,164,201]⟩,⟨.a .a .z .b,.d .a .b .g,.a, .b, .g,65,[129,164,201]⟩,⟨.a .a .z .a,.d .a .b .g,.a, .c, .d,64,[90,127,164,201]⟩,⟨.d .a .c .d,.d .a .c .e,.a, .c, .d,45,[56,127,164,201]⟩,⟨.d .a .c .d,.d .a .c .c,.a, .c, .d,28,[127,164,201]⟩,⟨.d .a .c .d,.a .c .b .a,.a, .c, .d,82,[127,162,201]⟩,
  ⟨.d .z .f .b,.d .a .c .d,.z, .f, .b,100,[127,162,235]⟩,⟨.d .z .d .z,.d .z .d .f,.z, .d, .z,101,[57,167,200,239]⟩,⟨.d .a .z .d,.d .z .d .z,.z, .d, .z,28,[93,167,200,239]⟩,⟨.a .a .b .d,.d .z .e .c,.z, .e, .c,83,[130,165,200,239]⟩,⟨.d .z .e .c,.a .c .z .z,.z, .e, .c,65,[128,165,200,239]⟩,⟨.d .z .e .c,.d .z .d .e,.z, .d, .e,64,[92,165,200,239]⟩,
  ⟨.d .z .d .e,.d .z .d .z,.z, .d, .z,46,[165,167,200,239]⟩,⟨.a .a .b .d,.d .z .d .z,.z, .d, .z,83,[165,200,239]⟩,⟨.a .a .g .z,.d .z .d .z,.z, .d, .z,119,[165,200,237]⟩,⟨.a .a .b .c,.d .z .d .z,.z, .d, .e,82,[126,163,200,237]⟩,⟨.d .z .d .e,.d .a .a .e,.z, .d, .e,63,[90,163,200,237]⟩,⟨.d .z .d .e,.d .a .d .b,.z, .e, .c,45,[56,163,200,237]⟩,
  ⟨.d .z .e .c,.d .z .b .a,.z, .b, .a,28,[163,200,237]⟩,⟨.d .z .b .a,.a .c .d .c,.z, .b, .a,100,[163,198,237]⟩,⟨.a .a .f .g,.d .z .b .a,.z, .b, .a,118,[163,198,235]⟩,⟨.d .z .b .a,.d .z .f .g,.z, .e, .c,99,[160,163,235]⟩,⟨.d .z .f .b,.d .z .e .c,.a, .z, .d,81,[127,160,235]⟩,⟨.d .a .z .d,.d .z .f .c,.a, .a, .e,80,[88,91,127,235]⟩,
  ⟨.d .z .d .b,.d .a .a .e,.a, .a, .e,63,[88,91,235]⟩,⟨.d .z .e .d,.d .z .b .z,.a, .c, .e,28,[55,164,237]⟩,⟨.a .a .f .g,.d .a .c .e,.a, .c, .e,118,[55,164,198,235]⟩,⟨.d .z .e .d,.d .a .c .c,.a, .c, .c,28,[55,164,201]⟩,⟨.d .a .e .z,.d .z .e .g,.z, .e, .g,63,[55,90,164,199,200]⟩,⟨.d .z .e .g,.d .a .c .c,.z, .e, .g,100,[55,90,164,199]⟩,
  ⟨.d .a .c .e,.d .z .e .g,.a, .c, .e,99,[55,90,164,235]⟩,⟨.d .z .e .d,.d .z .a .e,.z, .a, .e,28,[55,92,165]⟩,⟨.d .z .a .e,.a .b .e .e,.a, .d, .b,46,[55,90,165]⟩,⟨.d .a .c .e,.d .a .d .b,.a, .c, .e,82,[55,90,235]⟩,⟨.d .a .c .e,.d .a .a .e,.a, .a, .e,45,[55,88,235]⟩,⟨.a .z .c .d,.d .a .a .e,.a, .a, .e,27,[53,88,235]⟩,
  ⟨.a .a .f .f,.d .a .a .e,.a, .a, .e,117,[53,88,233]⟩,⟨.d .z .e .f,.d .a .a .e,.a, .e, .z,26,[87,88,233]⟩,⟨.d .z .f .g,.a .b .g .f,.a, .e, .d,80,[124,127,163,199,235]⟩,⟨.d .z .b .a,.d .a .e .d,.a, .e, .d,99,[124,127,163,235]⟩,⟨.d .z .f .b,.d .a .e .d,.z, .f, .b,81,[124,127,235]⟩,⟨.d .z .d .b,.d .z .f .b,.z, .f, .b,63,[91,124,235]⟩,
  ⟨.a .z .e .f,.d .z .f .b,.z, .f, .b,45,[89,124,235]⟩,⟨.a .a .f .f,.d .z .f .b,.z, .f, .b,117,[89,124,233]⟩,⟨.d .a .e .z,.d .z .f .b,.z, .f, .b,44,[87,124,233]⟩,⟨.a .a .g .z,.d .z .b .d,.z, .b, .d,119,[57,131,202,237]⟩,⟨.d .z .b .d,.d .z .d .g,.z, .b, .d,101,[57,131,166,237]⟩,⟨.a .a .g .z,.d .a .a .c,.z, .d, .g,119,[57,164,167,237]⟩,
  ⟨.d .z .b .d,.d .z .d .g,.z, .b, .d,83,[57,131,164,237]⟩,⟨.d .z .c .a,.d .z .b .d,.z, .b, .d,28,[93,131,164,237]⟩,⟨.a .a .z .b,.d .a .g .c,.z, .c, .a,65,[94,129,164,237]⟩,⟨.d .z .c .a,.a .b .e .f,.z, .c, .a,47,[92,129,164,237]⟩,⟨.d .z .c .a,.d .z .b .d,.z, .b, .d,46,[129,131,164,237]⟩,⟨.a .a .z .b,.d .z .b .d,.z, .b, .d,65,[129,164,237]⟩,
  ⟨.a .a .z .a,.d .z .b .d,.z, .c, .a,64,[90,127,164,237]⟩,⟨.d .z .c .a,.d .z .c .g,.z, .c, .a,45,[56,127,164,237]⟩,⟨.d .z .c .a,.d .z .b .z,.z, .b, .z,28,[127,164,237]⟩,⟨.d .z .d .z,.d .z .f .e,.z, .c, .a,100,[127,165,198,237]⟩,⟨.d .z .b .z,.d .z .c .a,.z, .b, .z,82,[127,198,237]⟩,⟨.a .a .f .g,.d .z .b .z,.z, .b, .z,118,[127,198,235]⟩,
  ⟨.a .a .f .f,.d .z .b .z,.z, .c, .g,117,[127,198,233]⟩,⟨.a .a .d .e,.d .a .c .d,.z, .d, .g,100,[127,162,199]⟩,⟨.d .z .c .g,.d .z .d .g,.z, .c, .g,99,[127,162,233]⟩,⟨.a .a .f .f,.d .z .e .c,.z, .e, .c,117,[160,163,233]⟩,⟨.d .z .c .g,.d .z .e .c,.z, .c, .g,81,[127,160,233]⟩,⟨.a .a .z .z,.d .z .c .g,.z, .c, .g,63,[125,160,233]⟩,
  ⟨.d .z .b .a,.d .z .e .z,.z, .b, .a,99,[163,196,235]⟩,⟨.a .a .b .b,.d .z .b .a,.z, .b, .a,81,[161,196,235]⟩,⟨.a .a .f .f,.d .z .b .a,.z, .b, .a,117,[161,196,233]⟩,⟨.d .z .b .a,.d .z .g .e,.z, .e, .c,98,[123,161,194,233]⟩,⟨.d .z .c .g,.d .z .e .c,.z, .f, .e,80,[123,125,194,233]⟩,⟨.a .b .g .e,.d .z .f .e,.z, .f, .e,61,[87,125,194,233]⟩,
  ⟨.d .z .f .b,.d .z .f .e,.z, .f, .b,62,[87,194,233]⟩,⟨.a .a .f .e,.d .z .f .b,.z, .f, .e,116,[87,194,231]⟩,⟨.a .a .f .d,.d .z .f .e,.z, .g, .e,115,[87,194,229]⟩,⟨.d .z .d .b,.d .z .b .z,.a, .a, .c,63,[91,198,235]⟩,⟨.a .a .d .d,.a .a .f .f,.a, .c, .d,116,[197,198,234]⟩,⟨.d .a .c .d,.d .a .a .c,.a, .e, .d,117,[91,197,198]⟩,
  ⟨.d .a .e .a,.d .z .a .d,.a, .e, .a,82,[91,126,199]⟩,⟨.d .a .e .d,.d .a .e .a,.a, .e, .a,99,[91,126,197]⟩,⟨.d .a .c .d,.d .z .b .z,.a, .e, .e,117,[127,197,198]⟩,⟨.d .a .e .e,.d .z .d .g,.z, .d, .g,99,[127,162,197]⟩,⟨.a .c .b .z,.a .b .g .f,.a, .e, .e,80,[124,127,163,197]⟩,⟨.d .a .e .e,.a .b .e .d,.a, .e, .f,62,[88,91,127,163,197]⟩,
  ⟨.d .z .d .g,.d .a .e .f,.a, .e, .f,81,[88,91,127,197]⟩,⟨.d .a .e .a,.d .a .e .f,.a, .e, .f,63,[88,91,197]⟩,⟨.d .a .c .e,.d .a .a .c,.a, .a, .c,45,[55,198,235]⟩,⟨.d .a .c .d,.d .a .a .c,.a, .a, .c,117,[55,197,198]⟩,⟨.d .z .e .g,.d .a .d .b,.z, .e, .g,82,[55,90,199]⟩,⟨.d .a .a .c,.d .z .e .g,.z, .e, .g,99,[55,90,197]⟩,
  ⟨.d .z .e .g,.d .a .e .f,.z, .e, .g,45,[55,88,197]⟩,⟨.a .z .c .d,.d .z .e .g,.z, .e, .g,27,[53,88,197]⟩,⟨.d .z .e .f,.d .z .e .g,.a, .c, .e,26,[87,88,197]⟩,⟨.d .z .d .g,.d .a .e .e,.a, .e, .e,81,[124,127,197]⟩,⟨.d .a .e .a,.d .a .e .e,.a, .e, .e,63,[91,124,197]⟩,⟨.a .z .e .f,.d .a .e .e,.a, .e, .e,45,[89,124,197]⟩,
  ⟨.d .a .c .e,.d .a .e .e,.a, .e, .e,44,[87,124,197]⟩,⟨.d .z .d .g,.a .c .b .z,.z, .d, .g,81,[127,160,197]⟩,⟨.a .a .z .z,.d .z .d .g,.a, .e, .f,63,[125,160,197]⟩,⟨.a .b .g .e,.a .c .a .g,.a, .e, .g,61,[87,125,158,161]⟩,⟨.d .a .e .f,.d .a .e .g,.a, .e, .g,80,[87,125,158,197]⟩,⟨.d .a .e .e,.d .a .e .g,.a, .e, .e,62,[87,158,197]⟩,
  ⟨.a .a .d .c,.d .a .e .e,.a, .e, .g,98,[87,158,195]⟩,⟨.d .z .g .e,.d .a .e .g,.z, .g, .e,97,[87,158,229]⟩,⟨.a .a .d .e,.d .a .c .c,.a, .c, .c,100,[55,162,164,199]⟩,⟨.a .b .g .g,.a .c .b .a,.a, .f, .z,63,[91,129,162,165]⟩,⟨.a .b .e .e,.d .a .f .z,.a, .f, .a,45,[55,93,129,162,165]⟩,⟨.d .z .a .z,.d .a .f .a,.a, .f, .a,64,[55,93,162,165]⟩,
  ⟨.d .z .a .e,.d .a .f .a,.z, .a, .e,46,[55,162,165]⟩,⟨.d .a .c .c,.d .z .a .e,.z, .a, .e,82,[55,162,199]⟩,⟨.d .a .a .c,.d .z .a .e,.z, .a, .e,99,[55,162,197]⟩,⟨.a .a .b .b,.d .z .a .e,.z, .a, .e,98,[55,161,162]⟩,⟨.d .z .f .z,.d .a .d .b,.z, .f, .z,82,[55,90,163]⟩,⟨.d .z .a .e,.d .z .f .z,.z, .a, .e,81,[55,90,161]⟩,
  ⟨.a .a .d .e,.d .a .d .z,.z, .f, .z,100,[91,162,164,199]⟩,⟨.d .z .a .z,.d .a .f .z,.z, .a, .z,64,[91,93,162,165]⟩,⟨.d .z .c .e,.d .z .a .z,.z, .a, .z,46,[91,162,165]⟩,⟨.d .z .f .z,.d .z .a .z,.z, .a, .z,82,[91,162,199]⟩,⟨.d .a .e .d,.d .z .a .z,.z, .a, .z,99,[91,162,197]⟩,⟨.a .a .b .b,.d .z .a .z,.z, .a, .z,98,[91,161,162]⟩,
  ⟨.a .a .b .c,.d .z .a .d,.z, .a, .d,82,[91,126,163]⟩,⟨.d .z .a .z,.d .z .a .d,.z, .a, .z,81,[91,126,161]⟩,⟨.d .z .a .z,.d .z .f .c,.z, .a, .d,63,[88,91,161]⟩,⟨.d .z .a .e,.d .z .a .d,.z, .a, .d,45,[55,88,161]⟩,⟨.a .z .c .d,.d .z .a .d,.z, .a, .d,27,[53,88,161]⟩,⟨.d .z .e .f,.d .z .a .d,.z, .a, .e,26,[87,88,161]⟩,
  ⟨.d .z .a .z,.a .b .g .f,.z, .a, .z,63,[91,124,161]⟩,⟨.a .z .e .f,.d .z .a .z,.z, .a, .z,45,[89,124,161]⟩,⟨.d .z .a .e,.d .z .a .z,.z, .a, .z,44,[87,124,161]⟩,⟨.d .z .a .z,.a .b .g .e,.z, .a, .z,62,[87,122,161]⟩,⟨.a .a .b .a,.d .z .a .z,.z, .a, .e,80,[87,122,159]⟩,⟨.d .z .g .e,.d .z .a .e,.z, .c, .e,79,[87,122,229]⟩,
  ⟨.d .z .d .b,.d .a .z .d,.z, .f, .z,63,[91,160,235]⟩,⟨.d .a .e .c,.d .z .f .d,.z, .f, .c,118,[129,162,200,235]⟩,⟨.d .a .b .g,.a .c .b .a,.z, .f, .d,82,[127,129,162,201]⟩,⟨.d .z .f .c,.d .z .f .d,.z, .f, .c,100,[127,129,162,235]⟩,⟨.a .a .z .a,.d .z .f .c,.z, .f, .c,64,[90,127,162,235]⟩,⟨.d .z .d .e,.a .c .d .c,.z, .d, .e,100,[90,163,198,237]⟩,
  ⟨.a .a .f .g,.d .z .d .e,.z, .d, .e,118,[90,163,198,235]⟩,⟨.d .z .d .e,.d .z .f .g,.z, .d, .e,99,[90,160,163,235]⟩,⟨.d .z .f .c,.d .z .d .e,.z, .d, .e,81,[90,127,160,235]⟩,⟨.a .z .e .f,.a .a .z .z,.z, .f, .c,62,[89,90,126,160]⟩,⟨.d .z .f .c,.d .z .d .e,.z, .d, .e,63,[89,90,160,235]⟩,⟨.d .z .d .e,.d .z .f .z,.z, .d, .e,45,[89,160,235]⟩,
  ⟨.a .a .f .f,.d .z .d .e,.z, .d, .e,117,[89,160,233]⟩,⟨.d .a .e .z,.d .z .d .e,.z, .d, .e,44,[87,160,233]⟩,⟨.a .z .g .g,.d .z .c .g,.z, .c, .g,62,[86,123,160,233]⟩,⟨.d .z .c .g,.d .z .d .e,.z, .c, .g,43,[123,160,233]⟩,⟨.d .z .c .g,.d .z .e .c,.z, .c, .g,80,[123,194,233]⟩,⟨.a .a .f .e,.d .z .c .g,.z, .c, .g,116,[123,194,231]⟩,
  ⟨.a .a .f .d,.d .z .c .g,.z, .d, .e,115,[123,194,229]⟩,⟨.d .a .e .a,.d .z .d .g,.z, .d, .g,63,[91,160,197]⟩,⟨.d .z .b .d,.d .z .c .a,.z, .b, .d,82,[127,129,198,237]⟩,⟨.a .a .f .g,.d .z .b .d,.z, .b, .d,118,[127,129,198,235]⟩,⟨.a .a .z .a,.d .z .b .d,.z, .b, .d,64,[90,127,198,235]⟩,⟨.d .a .c .d,.d .z .b .d,.z, .c, .a,117,[90,127,197,198]⟩,
  ⟨.a .a .d .e,.d .z .f .d,.z, .e, .c,100,[127,129,162,199]⟩,⟨.a .a .z .a,.d .z .e .c,.z, .e, .c,64,[90,127,162,199]⟩,⟨.d .z .c .a,.d .z .e .c,.z, .c, .a,99,[90,127,162,197]⟩,⟨.d .z .c .a,.a .c .b .z,.z, .c, .a,81,[90,127,160,197]⟩,⟨.d .z .f .c,.d .z .c .a,.z, .c, .a,63,[89,90,160,197]⟩,⟨.d .z .c .a,.d .z .d .g,.z, .c, .a,45,[89,160,197]⟩,
  ⟨.d .a .c .e,.d .z .c .a,.z, .c, .a,44,[87,160,197]⟩,⟨.a .z .g .g,.d .a .e .f,.z, .d, .g,62,[86,123,160,197]⟩,⟨.d .z .d .g,.d .z .c .a,.z, .c, .a,43,[123,160,197]⟩,⟨.d .z .c .a,.a .c .a .g,.z, .c, .a,80,[123,158,197]⟩,⟨.a .a .d .c,.d .z .c .a,.z, .c, .a,98,[123,158,195]⟩,⟨.d .z .d .e,.d .z .c .a,.z, .d, .e,97,[123,158,229]⟩,
  ⟨.d .z .b .z,.d .z .e .z,.z, .b, .z,99,[127,196,235]⟩,⟨.d .z .d .b,.d .z .b .z,.z, .d, .b,63,[91,196,235]⟩,⟨.d .z .b .d,.d .z .e .z,.z, .b, .d,99,[90,127,196,235]⟩,⟨.d .z .d .z,.a .c .d .c,.z, .d, .z,100,[163,165,198,237]⟩,⟨.a .a .f .g,.d .z .d .z,.z, .d, .z,118,[163,165,198,235]⟩,⟨.a .a .b .c,.d .z .d .z,.z, .d, .z,82,[126,163,198,235]⟩,
  ⟨.d .z .d .z,.d .z .e .z,.z, .d, .z,99,[126,163,196,235]⟩,⟨.a .a .z .z,.a .a .b .b,.z, .d, .g,80,[125,126,162,196]⟩,⟨.d .z .d .g,.d .z .d .z,.z, .d, .z,81,[125,126,196,235]⟩,⟨.d .z .d .z,.d .z .b .d,.z, .b, .d,63,[90,125,196,235]⟩,⟨.a .z .e .f,.d .z .b .d,.z, .b, .d,62,[89,90,196,235]⟩,⟨.d .z .b .d,.d .z .d .b,.z, .b, .d,45,[89,196,235]⟩,
  ⟨.a .a .f .f,.d .z .b .d,.z, .b, .d,117,[89,196,233]⟩,⟨.d .a .e .z,.d .z .b .d,.z, .b, .d,44,[87,196,233]⟩,⟨.a .a .b .a,.d .z .b .a,.z, .b, .a,80,[122,159,196,233]⟩,⟨.d .z .d .z,.d .z .b .z,.z, .b, .z,63,[125,196,235]⟩,⟨.a .a .f .f,.d .z .b .z,.z, .b, .z,117,[125,196,233]⟩,⟨.a .z .g .g,.d .z .b .z,.z, .b, .z,62,[86,123,196,233]⟩,
  ⟨.d .z .b .a,.d .z .b .z,.z, .b, .z,61,[86,159,196,233]⟩,⟨.d .z .b .z,.d .z .b .d,.z, .b, .z,43,[159,196,233]⟩,⟨.d .z .b .z,.a .c .d .a,.z, .b, .z,98,[159,194,233]⟩,⟨.a .a .f .e,.d .z .b .z,.z, .b, .z,116,[159,194,231]⟩,⟨.d .z .b .z,.d .z .g .g,.z, .b, .a,97,[156,159,231]⟩,⟨.a .a .f .d,.d .z .b .a,.z, .b, .a,115,[156,159,229]⟩,
  ⟨.d .z .d .e,.d .z .b .a,.z, .b, .a,79,[123,156,229]⟩,⟨.d .z .b .a,.a .b .g .d,.z, .b, .d,78,[120,123,229]⟩,⟨.d .z .c .e,.d .z .b .d,.z, .b, .d,61,[87,120,229]⟩,⟨.d .z .b .d,.a .b .e .b,.z, .c, .e,60,[84,87,229]⟩,⟨.d .z .z .a,.d .a .a .e,.z, .d, .z,26,[51,88,233]⟩,⟨.d .z .d .z,.a .b .e .c,.z, .d, .z,44,[51,86,233]⟩,
  ⟨.d .z .d .z,.d .z .f .b,.z, .d, .z,43,[51,194,233]⟩,⟨.a .a .f .e,.d .z .d .z,.z, .d, .z,116,[51,194,231]⟩,⟨.a .a .f .d,.d .z .d .z,.z, .d, .b,115,[51,194,229]⟩,⟨.d .z .z .a,.d .z .e .g,.z, .d, .e,26,[51,88,197]⟩
]
noncomputable def db4 : Bx8 := .n8 (.n8 (.n8 (.lf [2,36]) (.lf [51,52]) (.lf [13,48,50]) (.lf [13,48,85]) (.lf [11,46,85]) (.lf [11,46,119,120]) (.lf [7,42,115,116]) (.lf [7,42,79,116])) (.n8 (.lf [87,122,161]) (.lf [70,73,108,181,216]) (.lf [22,59,132,169]) (.lf [70,107,142,215,250]) (.lf [53,88,161]) (.lf [87,122,159]) (.lf [26,63,100]) (.lf [37,70])) (.n8 (.lf [159,194,231]) (.lf [123,156,229]) (.lf [57,92,166,201]) (.lf [66,69]) (.lf [87,120,229]) (.lf [208,211,247]) (.lf [72,109,111,146,183]) (.lf [25,58,61])) (.n8 (.lf [204,207,243]) (.lf [123,158,195]) (.lf [28,65,67]) (.lf [29,62,65]) (.lf [72,109,144,217]) (.lf [84,87,229]) (.lf [28,67,101]) (.lf [123,194,231])) (.n8 (.lf [51,194,231]) (.lf [22,59,94,133]) (.lf [51,194,229]) (.lf [22,59,94,167,168]) (.lf [23,57]) (.lf [51,88,197]) (.lf [200,203,239]) (.lf [125,126,162,196])) (.n8 (.lf [196,199,235]) (.lf [192,195,231]) (.lf [57,92,129,166,200]) (.lf [90,127,162,199]) (.lf [55,56]) (.lf [56,91,92]) (.lf [52,87,88]) (.lf [53,88,197])) (.n8 (.lf [91,160,235]) (.lf [84,87,123,157]) (.lf [87,194,233]) (.lf [89,90,126,160]) (.lf [127,129,162,201]) (.lf [87,194,231]) (.lf [44,47,83,117]) (.lf [160,163,199,235])) (.n8 (.lf [86,124,159,160]) (.lf [152,155,191,227]) (.lf [80,83,119,153]) (.lf [12,47,48]) (.lf [36,73,111,146,183]) (.lf [87,158,229]) (.lf [40,43,79,113]) (.lf [156,159,195,231]))) (.n8 (.n8 (.lf [48,51,87,121]) (.lf [112,115,151,185]) (.lf [8,43,44]) (.lf [188,191,227]) (.lf [127,160,235]) (.lf [13,50,84]) (.lf [72,75,111,145]) (.lf [184,187,223])) (.n8 (.lf [141,142,212,251]) (.lf [76,79,115,149]) (.lf [193,194,230]) (.lf [55,197,198]) (.lf [70,73,144,217]) (.lf [53,88,233]) (.lf [185,186,222]) (.lf [189,190,226])) (.n8 (.lf [70,143,145,214,217]) (.lf [4,39,40]) (.lf [201,202,238]) (.lf [70,107,142,251]) (.lf [180,183,219]) (.lf [37,73,106]) (.lf [212,215,251]) (.lf [129,164,201])) (.n8 (.lf [2,38,72]) (.lf [144,147,183,219]) (.lf [104,107,143,177]) (.lf [55,162,164,199]) (.lf [197,198,234]) (.lf [87,88,197]) (.lf [69,102,105]) (.lf [178,180,216,251])) (.n8 (.lf [91,164,201]) (.lf [213,214,250]) (.lf [55,90,165]) (.lf [105,106,142,176]) (.lf [181,182,218]) (.lf [108,111,147,181]) (.lf [142,144,180,215]) (.lf [70,107,140,177])) (.n8 (.lf [87,88,233]) (.lf [91,126,197]) (.lf [209,210,246]) (.lf [162,200,235,236]) (.lf [91,197,198]) (.lf [87,158,197]) (.lf [125,160,197]) (.lf [87,158,195])) (.n8 (.lf [91,129,162,165]) (.lf [55,93,162,165]) (.lf [98,135,205,206]) (.lf [62,135,206,241]) (.lf [58,131,202,241]) (.lf [94,131,202,239]) (.lf [58,97,168,205]) (.lf [58,167,204,241])) (.n8 (.lf [179,181,217,250]) (.lf [58,167,202,241]) (.lf [24,61,204,241]) (.lf [94,131,164,237]) (.lf [93,94,130,164]) (.lf [205,206,242]) (.lf [62,99,170,205]) (.lf [24,61,168,205]))) (.n8 (.n8 (.lf [26,63,170,205]) (.lf [94,131,166,203]) (.lf [164,167,203,239]) (.lf [93,94,164,237]) (.lf [172,175,211,247]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok3 : eqOptBx (runSteps 6 fl0 axBx db3 steps3) db4 = true := by decide +kernel

noncomputable def steps4 : List St := [
  ⟨.d .z .d .e,.a .b .e .c,.z, .d, .e,44,[51,86,197]⟩,⟨.d .z .d .e,.d .a .e .e,.z, .d, .e,43,[51,158,197]⟩,⟨.a .a .d .c,.d .z .d .e,.z, .d, .e,98,[51,158,195]⟩,⟨.d .z .z .a,.d .z .a .d,.z, .a, .d,26,[51,88,161]⟩,⟨.d .z .a .d,.a .b .e .c,.z, .a, .d,44,[51,86,161]⟩,⟨.d .z .e .b,.d .z .b .b,.z, .b, .b,100,[57,92,129,166]⟩,
  ⟨.d .z .a .b,.d .z .d .a,.z, .a, .b,66,[22,59,94,169]⟩,⟨.d .z .d .c,.d .z .a .b,.z, .a, .b,84,[22,59,94,167]⟩,⟨.d .z .a .b,.d .z .d .d,.z, .a, .b,11,[57,59,94,167]⟩,⟨.a .z .c .f,.d .z .a .b,.z, .a, .b,29,[57,92,94,167]⟩,⟨.d .z .a .b,.a .b .e .f,.z, .a, .b,47,[57,92,129,167]⟩,⟨.d .z .b .b,.d .z .a .b,.z, .a, .b,83,[57,92,129]⟩,
  ⟨.d .z .e .d,.d .z .a .b,.z, .a, .b,28,[55,92,129]⟩,⟨.d .z .a .b,.a .b .e .e,.z, .a, .b,46,[55,90,129]⟩,⟨.a .a .z .a,.d .z .a .b,.z, .a, .b,64,[55,90,127]⟩,⟨.a .z .c .d,.d .z .a .b,.z, .a, .b,27,[53,88,90,127]⟩,⟨.d .z .a .b,.a .b .e .d,.z, .a, .b,45,[53,88,125,127]⟩,⟨.a .a .z .z,.d .z .a .b,.z, .a, .b,63,[53,88,125,160]⟩,
  ⟨.d .z .z .a,.d .z .a .b,.z, .a, .b,26,[51,88,125,160]⟩,⟨.d .z .a .b,.a .b .e .c,.z, .a, .b,44,[51,86,125,160]⟩,⟨.d .z .g .z,.d .z .a .b,.z, .b, .b,62,[51,86,159,160]⟩,⟨.d .z .b .b,.d .z .a .d,.z, .b, .b,80,[51,86,159]⟩,⟨.d .z .d .e,.d .z .b .b,.z, .d, .a,79,[51,86,195]⟩,⟨.d .z .d .b,.d .z .d .a,.z, .d, .b,97,[51,86,229]⟩,
  ⟨.d .z .d .b,.d .z .c .e,.z, .c, .e,43,[51,84,229]⟩,⟨.d .z .c .e,.a .b .c .z,.z, .d, .b,42,[48,51,229]⟩,⟨.d .z .z .b,.d .z .d .b,.z, .d, .b,25,[13,48,229]⟩,⟨.d .z .g .c,.d .z .d .b,.z, .d, .b,6,[47,48,229]⟩,⟨.a .z .c .b,.d .z .c .e,.z, .d, .c,25,[49,84,229]⟩,⟨.d .z .d .b,.d .z .d .c,.z, .d, .b,24,[47,84,229]⟩,
  ⟨.a .z .e .c,.d .z .d .b,.z, .d, .c,23,[83,84,229]⟩,⟨.a .z .e .d,.d .z .b .d,.z, .b, .d,43,[85,120,229]⟩,⟨.d .z .d .c,.d .z .b .d,.z, .b, .d,42,[83,120,229]⟩,⟨.a .z .g .e,.d .z .b .d,.z, .d, .c,41,[119,120,229]⟩,⟨.a .z .g .f,.d .z .b .a,.z, .b, .a,61,[121,156,229]⟩,⟨.d .z .d .c,.d .z .b .a,.z, .b, .a,60,[119,156,229]⟩,
  ⟨.d .z .b .a,.a .c .a .e,.z, .d, .c,78,[119,154,229]⟩,⟨.a .a .a .g,.d .z .b .a,.z, .b, .a,59,[155,156,229]⟩,⟨.d .z .b .z,.d .z .e .a,.z, .b, .z,97,[159,192,231]⟩,⟨.a .a .b .z,.d .z .b .z,.z, .b, .z,79,[157,192,231]⟩,⟨.a .a .f .d,.d .z .b .z,.z, .b, .z,115,[157,192,229]⟩,⟨.d .z .b .a,.d .z .b .z,.z, .b, .z,78,[155,192,229]⟩,
  ⟨.d .z .b .z,.a .c .c .g,.z, .b, .z,96,[155,190,229]⟩,⟨.d .z .d .c,.d .z .b .z,.z, .b, .a,77,[119,190,229]⟩,⟨.d .z .b .d,.a .b .g .c,.z, .b, .d,60,[83,118,229]⟩,⟨.d .z .b .d,.d .z .b .a,.z, .b, .d,59,[83,190,229]⟩,⟨.d .z .d .b,.a .b .e .a,.z, .d, .b,42,[47,82,229]⟩,⟨.d .z .d .b,.d .z .b .d,.z, .d, .b,41,[47,190,229]⟩,
  ⟨.a .a .f .c,.d .z .d .b,.z, .d, .c,114,[47,190,227]⟩,⟨.d .a .a .b,.d .z .f .e,.z, .d, .g,115,[87,193,194]⟩,⟨.d .z .d .g,.d .a .e .g,.z, .d, .g,97,[87,158,193]⟩,⟨.d .z .d .g,.d .z .a .e,.z, .e, .z,79,[87,122,193]⟩,⟨.d .a .a .b,.d .z .c .g,.z, .c, .g,115,[123,193,194]⟩,⟨.d .z .c .g,.d .z .c .a,.z, .c, .a,97,[123,158,193]⟩,
  ⟨.a .c .a .f,.a .b .g .d,.z, .c, .g,78,[120,123,159,193]⟩,⟨.d .z .c .a,.d .z .c .g,.z, .c, .g,79,[120,123,193]⟩,⟨.d .z .e .z,.d .z .c .g,.z, .c, .g,61,[87,120,193]⟩,⟨.d .z .c .g,.a .b .e .b,.z, .e, .z,60,[84,87,193]⟩,⟨.d .a .a .b,.d .z .d .z,.z, .d, .z,115,[51,193,194]⟩,⟨.d .z .d .z,.d .z .d .a,.z, .d, .a,97,[51,86,193]⟩,
  ⟨.d .z .d .a,.d .z .e .z,.z, .d, .a,43,[51,84,193]⟩,⟨.d .z .d .a,.a .b .c .z,.z, .e, .z,42,[48,51,193]⟩,⟨.d .z .z .b,.d .z .e .z,.z, .e, .z,25,[13,48,193]⟩,⟨.d .z .g .c,.d .z .e .z,.z, .e, .z,6,[47,48,193]⟩,⟨.a .z .c .b,.d .z .d .a,.z, .e, .a,25,[49,84,193]⟩,⟨.d .z .e .z,.d .z .e .a,.z, .e, .z,24,[47,84,193]⟩,
  ⟨.a .z .e .c,.d .z .e .z,.z, .e, .a,23,[83,84,193]⟩,⟨.a .z .e .d,.d .z .c .g,.z, .c, .g,43,[85,120,193]⟩,⟨.d .z .e .a,.d .z .c .g,.z, .c, .g,42,[83,120,193]⟩,⟨.d .z .c .g,.a .b .g .c,.z, .e, .a,60,[83,118,193]⟩,⟨.a .z .g .e,.d .z .c .g,.z, .c, .g,41,[119,120,193]⟩,⟨.d .z .c .a,.a .c .a .f,.z, .c, .a,79,[123,156,193]⟩,
  ⟨.a .z .g .f,.d .z .c .a,.z, .c, .a,61,[121,156,193]⟩,⟨.d .z .c .g,.d .z .c .a,.z, .c, .a,60,[119,156,193]⟩,⟨.d .z .c .a,.a .c .a .e,.z, .c, .a,78,[119,154,193]⟩,⟨.d .z .e .a,.d .z .c .a,.z, .c, .g,59,[83,154,193]⟩,⟨.d .z .e .z,.a .b .e .a,.z, .e, .z,42,[47,82,193]⟩,⟨.d .z .e .z,.d .z .c .g,.z, .e, .z,41,[47,154,193]⟩,
  ⟨.a .a .d .a,.d .z .e .z,.z, .e, .a,96,[47,154,191]⟩,⟨.d .z .d .c,.d .z .e .a,.z, .e, .b,95,[47,154,227]⟩,⟨.d .z .d .z,.d .z .d .e,.z, .d, .z,97,[51,158,193]⟩,⟨.a .a .b .z,.d .z .d .z,.z, .d, .z,96,[51,157,158]⟩,⟨.d .z .d .z,.d .z .b .b,.z, .b, .b,79,[51,86,157]⟩,⟨.a .a .b .z,.d .z .d .g,.z, .d, .e,96,[87,157,158]⟩,
  ⟨.d .z .d .e,.d .z .a .e,.z, .a, .e,79,[87,122,157]⟩,⟨.d .z .a .e,.d .z .f .a,.z, .d, .e,61,[84,87,157]⟩,⟨.d .z .b .b,.d .z .d .e,.z, .b, .b,43,[51,84,157]⟩,⟨.d .z .b .b,.a .b .c .z,.z, .d, .e,42,[48,51,157]⟩,⟨.d .z .z .b,.d .z .d .e,.z, .d, .e,25,[13,48,157]⟩,⟨.d .z .g .c,.d .z .d .e,.z, .d, .e,6,[47,48,157]⟩,
  ⟨.a .z .c .b,.d .z .b .b,.z, .d, .g,25,[49,84,157]⟩,⟨.d .z .d .e,.d .z .d .g,.z, .d, .e,24,[47,84,157]⟩,⟨.d .z .d .e,.a .b .e .a,.z, .d, .g,42,[47,82,157]⟩,⟨.a .z .e .c,.d .z .d .e,.z, .d, .e,23,[83,84,157]⟩,⟨.d .z .a .e,.a .b .g .d,.z, .a, .e,61,[87,120,157]⟩,⟨.a .z .e .d,.d .z .a .e,.z, .a, .e,43,[85,120,157]⟩,
  ⟨.d .z .d .e,.d .z .a .e,.z, .a, .e,42,[83,120,157]⟩,⟨.d .z .a .e,.a .b .g .c,.z, .a, .e,60,[83,118,157]⟩,⟨.d .z .d .g,.d .z .a .e,.z, .d, .e,41,[47,118,157]⟩,⟨.a .a .a .g,.d .z .d .e,.z, .d, .g,78,[47,118,155]⟩,⟨.d .z .e .b,.d .z .d .g,.z, .e, .b,77,[47,118,227]⟩,⟨.d .z .a .d,.d .z .a .z,.z, .a, .z,43,[51,122,161]⟩,
  ⟨.a .a .b .a,.d .z .a .z,.z, .a, .z,80,[51,122,159]⟩,⟨.d .z .d .z,.d .z .a .z,.z, .a, .z,79,[51,122,157]⟩,⟨.a .z .g .f,.d .z .a .z,.z, .a, .z,78,[51,121,122]⟩,⟨.a .z .g .g,.d .z .a .b,.z, .a, .b,62,[51,86,123,160]⟩,⟨.d .z .a .b,.d .z .a .d,.z, .a, .b,80,[51,86,123]⟩,⟨.d .z .a .z,.d .z .a .b,.z, .a, .z,61,[51,86,121]⟩,
  ⟨.d .z .a .z,.d .a .z .z,.z, .a, .b,43,[48,51,121]⟩,⟨.d .z .z .b,.d .z .a .b,.z, .z, .b,25,[13,48,121]⟩,⟨.d .z .g .c,.d .z .z .b,.z, .z, .b,6,[47,48,121]⟩,⟨.d .z .a .z,.a .b .e .b,.z, .a, .z,43,[51,84,121]⟩,⟨.a .z .c .b,.d .z .a .z,.z, .a, .b,25,[49,84,121]⟩,⟨.d .z .z .b,.d .z .a .b,.z, .z, .b,24,[47,84,121]⟩,
  ⟨.d .z .z .b,.a .b .e .a,.z, .z, .b,42,[47,82,121]⟩,⟨.a .z .g .e,.d .z .z .b,.z, .z, .b,60,[47,82,119]⟩,⟨.d .z .e .b,.d .z .z .b,.z, .a, .b,59,[47,82,227]⟩,⟨.a .a .f .c,.d .z .b .d,.z, .a, .d,114,[83,190,227]⟩,⟨.a .a .d .a,.d .z .c .g,.z, .b, .d,96,[83,154,191]⟩,⟨.d .z .a .d,.d .z .b .d,.z, .c, .g,95,[83,154,227]⟩,
  ⟨.a .a .a .g,.d .z .a .e,.z, .a, .e,78,[83,118,155]⟩,⟨.d .z .c .g,.d .z .a .e,.z, .c, .g,77,[83,118,227]⟩,⟨.a .a .f .c,.d .z .b .a,.z, .b, .a,114,[119,190,227]⟩,⟨.a .a .d .a,.d .z .c .a,.z, .c, .a,96,[119,154,191]⟩,⟨.d .z .b .a,.d .z .c .a,.z, .d, .z,95,[119,154,227]⟩,⟨.a .a .f .c,.d .z .b .z,.z, .b, .z,114,[155,190,227]⟩,
  ⟨.d .z .b .z,.d .z .g .a,.z, .e, .b,95,[152,155,227]⟩,⟨.d .z .d .z,.d .z .e .b,.z, .d, .z,77,[119,152,227]⟩,⟨.d .z .d .z,.a .b .g .b,.z, .d, .z,76,[116,119,227]⟩,⟨.d .z .c .g,.d .z .d .z,.z, .c, .g,59,[83,116,227]⟩,⟨.d .z .c .g,.a .b .e .z,.z, .c, .g,58,[80,83,227]⟩,⟨.d .z .a .b,.d .z .c .g,.z, .a, .b,41,[47,80,227]⟩,
  ⟨.d .z .a .b,.a .b .b .f,.z, .a, .b,40,[44,47,227]⟩,⟨.d .a .z .e,.d .z .c .e,.z, .c, .e,25,[13,84,229]⟩,⟨.a .b .z .e,.a .b .b .g,.z, .c, .g,5,[13,46,49]⟩,⟨.d .z .z .c,.d .z .c .g,.z, .z, .c,24,[13,46,85]⟩,⟨.d .z .c .e,.d .z .z .c,.z, .c, .g,42,[13,46,229]⟩,⟨.d .z .c .g,.d .z .d .b,.z, .c, .g,23,[13,190,229]⟩,
  ⟨.a .a .f .c,.d .z .c .g,.z, .c, .g,114,[13,190,227]⟩,⟨.d .a .z .e,.d .z .d .a,.z, .d, .z,25,[13,84,193]⟩,⟨.d .z .d .z,.d .z .z .c,.z, .d, .a,42,[13,46,193]⟩,⟨.d .z .d .a,.d .z .e .z,.z, .d, .a,23,[13,154,193]⟩,⟨.a .a .d .a,.d .z .d .a,.z, .d, .a,96,[13,154,191]⟩,⟨.d .z .c .g,.d .z .d .a,.z, .c, .g,95,[13,154,227]⟩,
  ⟨.d .a .z .e,.d .z .b .b,.z, .b, .b,25,[13,84,157]⟩,⟨.d .z .b .b,.d .z .z .c,.z, .e, .c,42,[13,46,157]⟩,⟨.d .z .e .c,.d .z .d .e,.z, .e, .c,23,[13,118,157]⟩,⟨.a .a .a .g,.d .z .e .c,.z, .e, .c,78,[13,118,155]⟩,⟨.d .a .z .e,.d .z .a .z,.z, .a, .z,25,[13,84,121]⟩,⟨.d .z .a .z,.d .z .z .c,.z, .e, .g,42,[13,46,121]⟩,
  ⟨.a .z .e .c,.d .z .z .c,.z, .z, .c,42,[13,46,83]⟩,⟨.a .z .g .e,.d .z .z .c,.z, .z, .c,41,[13,46,119,120]⟩,⟨.d .z .z .c,.d .z .e .g,.z, .z, .c,60,[13,46,119]⟩,⟨.d .z .e .c,.d .z .z .c,.z, .z, .c,59,[13,46,155]⟩,⟨.d .z .c .g,.d .z .z .c,.z, .c, .g,77,[13,46,227]⟩,⟨.a .z .z .g,.d .z .c .g,.z, .c, .g,6,[11,46,227]⟩,
  ⟨.d .z .c .g,.d .z .a .b,.z, .a, .b,23,[11,44,227]⟩,⟨.a .z .z .f,.d .z .a .b,.z, .a, .b,5,[9,44,227]⟩,⟨.a .a .f .b,.d .z .a .b,.z, .a, .b,113,[9,44,225]⟩,⟨.d .a .z .b,.d .z .a .b,.z, .c, .g,4,[43,44,225]⟩,⟨.a .a .f .b,.d .z .d .c,.z, .e, .c,113,[47,190,225]⟩,⟨.d .z .e .c,.d .z .e .a,.z, .e, .c,95,[47,154,225]⟩,
  ⟨.d .z .e .c,.d .z .d .g,.z, .e, .c,77,[47,118,225]⟩,⟨.d .z .e .c,.d .z .z .b,.z, .e, .c,59,[47,82,225]⟩,⟨.a .a .f .b,.d .z .a .d,.z, .e, .g,113,[83,190,225]⟩,⟨.d .z .e .g,.d .z .b .d,.z, .e, .g,95,[83,154,225]⟩,⟨.d .z .e .g,.d .z .a .e,.z, .e, .g,77,[83,118,225]⟩,⟨.a .a .f .b,.d .z .b .a,.z, .f, .z,113,[119,190,225]⟩,
  ⟨.d .z .f .z,.d .z .c .a,.z, .f, .z,95,[119,154,225]⟩,⟨.a .a .f .b,.d .z .e .b,.z, .e, .b,113,[152,155,225]⟩,⟨.d .z .f .z,.d .z .e .b,.z, .e, .b,77,[119,152,225]⟩,⟨.d .z .e .b,.a .b .g .b,.z, .f, .z,76,[116,119,225]⟩,⟨.d .z .e .g,.d .z .f .z,.z, .e, .g,59,[83,116,225]⟩,⟨.d .z .e .g,.a .b .e .z,.z, .f, .z,58,[80,83,225]⟩,
  ⟨.d .z .e .c,.d .z .f .z,.z, .e, .c,41,[47,80,225]⟩,⟨.a .z .c .z,.d .z .e .c,.z, .e, .c,23,[45,80,225]⟩,⟨.d .z .c .g,.d .z .e .c,.z, .c, .g,22,[43,80,225]⟩,⟨.a .z .e .a,.d .z .c .g,.z, .e, .c,21,[79,80,225]⟩,⟨.a .z .e .b,.d .z .e .g,.z, .e, .g,41,[81,116,225]⟩,⟨.d .z .e .c,.d .z .e .g,.z, .e, .c,40,[79,116,225]⟩,
  ⟨.a .z .g .c,.d .z .e .c,.z, .e, .g,39,[115,116,225]⟩,⟨.a .z .g .d,.d .z .e .b,.z, .e, .b,59,[117,152,225]⟩,⟨.d .z .e .g,.d .z .e .b,.z, .e, .b,58,[115,152,225]⟩,⟨.d .z .e .b,.a .c .a .c,.z, .e, .g,76,[115,150,225]⟩,⟨.a .a .a .e,.d .z .e .b,.z, .e, .b,57,[151,152,225]⟩,⟨.d .z .b .z,.d .a .z .c,.z, .b, .z,95,[155,188,227]⟩,
  ⟨.a .a .a .f,.d .z .b .z,.z, .b, .z,77,[153,188,227]⟩,⟨.a .a .f .b,.d .z .b .z,.z, .b, .z,113,[153,188,225]⟩,⟨.d .z .e .b,.d .z .b .z,.z, .b, .z,76,[151,188,225]⟩,⟨.d .z .b .z,.a .c .c .e,.z, .b, .z,94,[151,186,225]⟩,⟨.d .z .e .g,.d .z .b .z,.z, .e, .b,75,[115,186,225]⟩,⟨.d .z .e .c,.a .b .g .a,.z, .e, .c,58,[79,114,225]⟩,
  ⟨.d .z .e .c,.d .z .e .b,.z, .e, .c,57,[79,186,225]⟩,⟨.d .z .c .g,.a .b .d .g,.z, .c, .g,40,[43,78,225]⟩,⟨.d .z .c .g,.d .z .e .c,.z, .c, .g,39,[43,186,225]⟩,⟨.a .a .f .a,.d .z .c .g,.z, .e, .g,112,[43,186,223]⟩,⟨.a .a .f .z,.d .z .e .g,.z, .f, .z,111,[43,186,221]⟩,⟨.d .a .a .g,.d .z .d .c,.z, .d, .c,113,[47,189,190]⟩,
  ⟨.d .z .d .c,.d .z .e .a,.z, .d, .c,95,[47,154,189]⟩,⟨.d .z .d .c,.d .z .d .g,.z, .e, .a,77,[47,118,189]⟩,⟨.d .z .e .a,.d .z .z .b,.z, .e, .a,59,[47,82,189]⟩,⟨.d .a .a .g,.d .z .a .d,.z, .a, .d,113,[83,189,190]⟩,⟨.d .z .a .d,.d .z .b .d,.z, .a, .d,95,[83,154,189]⟩,⟨.d .z .a .d,.d .z .a .e,.z, .b, .d,77,[83,118,189]⟩,
  ⟨.d .a .a .g,.d .z .b .a,.z, .b, .a,113,[119,189,190]⟩,⟨.d .z .b .a,.d .z .c .a,.z, .b, .a,95,[119,154,189]⟩,⟨.a .c .a .d,.a .b .g .b,.z, .c, .a,76,[116,119,155,189]⟩,⟨.d .z .b .a,.d .z .c .a,.z, .c, .a,77,[116,119,189]⟩,⟨.d .z .b .d,.d .z .c .a,.z, .b, .d,59,[83,116,189]⟩,⟨.d .z .b .d,.a .b .e .z,.z, .c, .a,58,[80,83,189]⟩,
  ⟨.d .z .e .a,.d .z .c .a,.z, .c, .a,41,[47,80,189]⟩,⟨.d .z .c .a,.a .b .b .f,.z, .e, .a,40,[44,47,189]⟩,⟨.d .z .d .a,.d .z .z .c,.z, .d, .a,77,[13,46,191]⟩,⟨.a .z .z .g,.d .z .d .a,.z, .d, .a,6,[11,46,191]⟩,⟨.a .z .z .g,.d .z .c .e,.z, .c, .e,6,[11,84,229]⟩,⟨.d .z .c .e,.d .z .z .d,.z, .c, .e,42,[11,46,229]⟩,
  ⟨.d .z .c .e,.d .z .d .b,.z, .c, .e,23,[11,190,229]⟩,⟨.a .a .f .c,.d .z .c .e,.z, .c, .e,114,[11,190,227]⟩,⟨.d .a .a .g,.d .z .c .e,.z, .c, .e,113,[11,189,190]⟩,⟨.d .z .c .e,.d .z .d .a,.z, .d, .a,95,[11,46,189]⟩,⟨.d .z .d .a,.d .z .e .a,.z, .d, .a,23,[11,44,189]⟩,⟨.a .z .z .f,.d .z .d .a,.z, .d, .a,5,[9,44,189]⟩,
  ⟨.d .a .z .b,.d .z .d .a,.z, .d, .b,4,[43,44,189]⟩,⟨.a .z .c .z,.d .z .c .a,.z, .c, .a,23,[45,80,189]⟩,⟨.d .z .d .b,.d .z .c .a,.z, .c, .a,22,[43,80,189]⟩,⟨.a .z .e .a,.d .z .c .a,.z, .d, .b,21,[79,80,189]⟩,⟨.a .z .e .b,.d .z .b .d,.z, .b, .d,41,[81,116,189]⟩,⟨.d .z .d .b,.d .z .b .d,.z, .b, .d,40,[79,116,189]⟩,
  ⟨.d .z .b .d,.a .b .g .a,.z, .d, .b,58,[79,114,189]⟩,⟨.a .z .g .c,.d .z .b .d,.z, .b, .d,39,[115,116,189]⟩,⟨.d .z .b .a,.a .c .a .d,.z, .b, .a,77,[119,152,189]⟩,⟨.a .z .g .d,.d .z .b .a,.z, .b, .a,59,[117,152,189]⟩,⟨.d .z .b .d,.d .z .b .a,.z, .b, .a,58,[115,152,189]⟩,⟨.d .z .b .a,.a .c .a .c,.z, .b, .a,76,[115,150,189]⟩,
  ⟨.d .z .d .b,.d .z .b .a,.z, .b, .d,57,[79,150,189]⟩,⟨.d .z .c .a,.a .b .d .g,.z, .c, .a,40,[43,78,189]⟩,⟨.d .z .c .a,.d .z .b .d,.z, .c, .a,39,[43,150,189]⟩,⟨.a .a .c .g,.d .z .c .a,.z, .d, .b,94,[43,150,187]⟩,⟨.d .z .f .z,.d .z .d .b,.z, .e, .a,93,[43,150,221]⟩,⟨.a .a .a .f,.d .z .d .c,.z, .d, .c,94,[47,153,154]⟩,
  ⟨.d .z .d .c,.d .z .d .g,.z, .d, .c,77,[47,118,153]⟩,⟨.d .z .d .c,.d .z .z .b,.z, .d, .g,59,[47,82,153]⟩,⟨.a .a .a .f,.d .z .a .d,.z, .a, .d,94,[83,153,154]⟩,⟨.d .z .a .d,.d .z .a .e,.z, .a, .d,77,[83,118,153]⟩,⟨.d .z .a .d,.d .z .g .b,.z, .a, .e,59,[80,83,153]⟩,⟨.d .z .d .g,.d .z .a .e,.z, .a, .e,41,[47,80,153]⟩,
  ⟨.d .z .a .e,.a .b .b .f,.z, .d, .g,40,[44,47,153]⟩,⟨.a .z .z .g,.d .z .d .z,.z, .d, .z,6,[11,84,193]⟩,⟨.d .z .d .z,.d .z .z .d,.z, .d, .z,42,[11,46,193]⟩,⟨.d .z .d .z,.d .z .e .z,.z, .d, .z,23,[11,154,193]⟩,⟨.a .a .d .a,.d .z .d .z,.z, .d, .z,96,[11,154,191]⟩,⟨.d .z .c .e,.d .z .d .z,.z, .c, .e,95,[11,154,189]⟩,
  ⟨.a .a .a .f,.d .z .c .e,.z, .c, .e,94,[11,153,154]⟩,⟨.a .z .z .g,.d .z .z .c,.z, .z, .c,6,[11,46,155]⟩,⟨.d .z .c .e,.d .z .z .c,.z, .z, .c,77,[11,46,153]⟩,⟨.d .z .z .c,.d .z .d .g,.z, .z, .c,23,[11,44,153]⟩,⟨.a .z .z .f,.d .z .z .c,.z, .z, .c,5,[9,44,153]⟩,⟨.d .a .z .b,.d .z .z .c,.z, .d, .z,4,[43,44,153]⟩,
  ⟨.a .z .c .z,.d .z .a .e,.z, .a, .e,23,[45,80,153]⟩,⟨.d .z .d .z,.d .z .a .e,.z, .a, .e,22,[43,80,153]⟩,⟨.d .z .a .e,.a .b .d .g,.z, .d, .z,40,[43,78,153]⟩,⟨.a .z .e .a,.d .z .a .e,.z, .a, .e,21,[79,80,153]⟩,⟨.d .z .a .d,.a .b .g .b,.z, .a, .d,59,[83,116,153]⟩,⟨.a .z .e .b,.d .z .a .d,.z, .a, .d,41,[81,116,153]⟩,
  ⟨.d .z .a .e,.d .z .a .d,.z, .a, .d,40,[79,116,153]⟩,⟨.d .z .a .d,.a .b .g .a,.z, .a, .d,58,[79,114,153]⟩,⟨.d .z .d .z,.d .z .a .d,.z, .a, .e,39,[43,114,153]⟩,⟨.a .a .a .e,.d .z .a .e,.z, .d, .z,76,[43,114,151]⟩,⟨.d .z .e .a,.d .z .d .z,.z, .d, .g,75,[43,114,221]⟩,⟨.a .z .z .g,.d .z .b .b,.z, .b, .b,6,[11,84,157]⟩,
  ⟨.d .z .b .b,.d .z .z .d,.z, .b, .b,42,[11,46,157]⟩,⟨.d .z .b .b,.d .z .d .e,.z, .b, .b,23,[11,118,157]⟩,⟨.a .a .a .g,.d .z .b .b,.z, .b, .b,78,[11,118,155]⟩,⟨.d .z .c .e,.d .z .b .b,.z, .b, .b,77,[11,118,153]⟩,⟨.a .z .g .d,.d .z .b .b,.z, .b, .b,76,[11,117,118]⟩,⟨.a .z .z .g,.d .z .a .z,.z, .a, .z,6,[11,84,121]⟩,
  ⟨.d .z .a .z,.d .z .z .d,.z, .z, .d,42,[11,46,121]⟩,⟨.d .z .z .e,.d .z .z .d,.z, .z, .d,60,[11,46,119]⟩,⟨.d .z .b .b,.d .z .z .d,.z, .z, .d,59,[11,46,117]⟩,⟨.a .z .g .d,.d .z .d .c,.z, .z, .e,76,[47,117,118]⟩,⟨.d .z .z .e,.d .z .z .b,.z, .z, .b,59,[47,82,117]⟩,⟨.d .z .z .b,.d .z .f .f,.z, .z, .e,41,[44,47,117]⟩,
  ⟨.d .z .z .d,.d .z .z .e,.z, .z, .d,23,[11,44,117]⟩,⟨.a .z .z .f,.d .z .z .d,.z, .z, .d,5,[9,44,117]⟩,⟨.d .a .z .b,.d .z .z .d,.z, .z, .e,4,[43,44,117]⟩,⟨.d .z .z .b,.a .b .e .z,.z, .z, .b,41,[47,80,117]⟩,⟨.a .z .c .z,.d .z .z .b,.z, .z, .b,23,[45,80,117]⟩,⟨.d .z .z .e,.d .z .z .b,.z, .z, .b,22,[43,80,117]⟩,
  ⟨.d .z .z .b,.a .b .d .g,.z, .z, .b,40,[43,78,117]⟩,⟨.a .z .g .c,.d .z .z .b,.z, .z, .b,58,[43,78,115]⟩,⟨.d .z .d .g,.d .z .z .b,.z, .z, .e,57,[43,78,221]⟩,⟨.a .a .f .a,.d .z .e .c,.z, .a, .z,112,[79,186,223]⟩,⟨.a .a .f .z,.d .z .a .z,.z, .b, .b,111,[79,186,221]⟩,⟨.a .a .c .g,.d .z .b .d,.z, .b, .d,94,[79,150,187]⟩,
  ⟨.d .z .b .b,.d .z .b .d,.z, .b, .b,93,[79,150,221]⟩,⟨.a .a .a .e,.d .z .a .d,.z, .a, .d,76,[79,114,151]⟩,⟨.d .z .b .b,.d .z .a .d,.z, .b, .b,75,[79,114,221]⟩,⟨.a .a .f .a,.d .z .e .b,.z, .c, .e,112,[115,186,223]⟩,⟨.a .a .f .z,.d .z .c .e,.z, .d, .c,111,[115,186,221]⟩,⟨.a .a .c .g,.d .z .b .a,.z, .b, .a,94,[115,150,187]⟩,
  ⟨.d .z .d .c,.d .z .b .a,.z, .d, .c,93,[115,150,221]⟩,⟨.a .a .f .a,.d .z .b .z,.z, .b, .z,112,[151,186,223]⟩,⟨.d .a .z .g,.a .c .a .b,.z, .d, .e,92,[148,151,187,223]⟩,⟨.d .z .b .z,.d .z .d .e,.z, .d, .e,93,[148,151,223]⟩,⟨.a .a .f .z,.d .z .d .e,.z, .d, .e,111,[148,151,221]⟩,⟨.d .z .d .c,.d .z .d .e,.z, .d, .c,75,[115,148,221]⟩,
  ⟨.d .z .d .c,.a .b .g .z,.z, .d, .e,74,[112,115,221]⟩,⟨.d .z .b .b,.d .z .d .e,.z, .b, .b,57,[79,112,221]⟩,⟨.d .z .b .b,.a .b .d .f,.z, .d, .e,56,[76,79,221]⟩,⟨.d .z .z .e,.d .z .d .e,.z, .z, .e,39,[43,76,221]⟩,⟨.d .z .z .e,.a .b .b .d,.z, .d, .e,38,[40,43,221]⟩,⟨.a .z .z .e,.d .z .a .b,.z, .a, .b,4,[7,44,225]⟩,
  ⟨.d .z .a .b,.a .b .b .e,.z, .a, .b,22,[7,42,225]⟩,⟨.d .z .a .b,.d .z .c .g,.z, .a, .b,21,[7,186,225]⟩,⟨.a .a .f .a,.d .z .a .b,.z, .a, .b,112,[7,186,223]⟩,⟨.a .a .f .z,.d .z .a .b,.z, .c, .g,111,[7,186,221]⟩,⟨.a .z .z .e,.d .z .d .a,.z, .d, .a,4,[7,44,189]⟩,⟨.d .z .d .a,.a .b .b .e,.z, .d, .a,22,[7,42,189]⟩,
  ⟨.d .z .d .a,.d .z .c .a,.z, .c, .a,21,[7,150,189]⟩,⟨.a .a .c .g,.d .z .c .a,.z, .c, .a,94,[7,150,187]⟩,⟨.d .z .c .g,.d .z .c .a,.z, .c, .g,93,[7,150,221]⟩,⟨.a .z .z .e,.d .z .z .c,.z, .z, .c,4,[7,44,153]⟩,⟨.d .z .z .c,.a .b .b .e,.z, .z, .c,22,[7,42,153]⟩,⟨.d .z .z .c,.d .z .a .e,.z, .z, .c,21,[7,114,153]⟩,
  ⟨.a .a .a .e,.d .z .z .c,.z, .z, .c,76,[7,114,151]⟩,⟨.d .z .c .g,.d .z .z .c,.z, .a, .e,75,[7,114,221]⟩,⟨.a .z .z .e,.d .z .z .d,.z, .z, .d,4,[7,44,117]⟩,⟨.d .z .z .d,.a .b .b .e,.z, .z, .d,22,[7,42,117]⟩,⟨.d .z .z .f,.d .z .z .d,.z, .z, .f,58,[7,42,115]⟩,⟨.d .z .a .e,.d .z .z .f,.z, .a, .e,57,[7,42,221]⟩,
  ⟨.d .z .a .e,.d .z .d .e,.z, .a, .e,21,[7,40,221]⟩,⟨.a .z .z .d,.d .z .a .e,.z, .a, .e,3,[5,40,221]⟩,⟨.d .a .b .a,.d .z .a .e,.z, .c, .g,2,[39,40,221]⟩,⟨.a .z .b .f,.d .z .z .e,.z, .z, .e,21,[41,76,221]⟩,⟨.d .z .c .g,.d .z .z .e,.z, .z, .e,20,[39,76,221]⟩,⟨.a .z .d .g,.d .z .z .e,.z, .c, .g,19,[75,76,221]⟩,
  ⟨.a .z .e .z,.d .z .b .b,.z, .b, .b,39,[77,112,221]⟩,⟨.d .z .c .g,.d .z .b .b,.z, .b, .b,38,[75,112,221]⟩,⟨.a .z .g .a,.d .z .b .b,.z, .c, .g,37,[111,112,221]⟩,⟨.a .z .g .b,.d .z .d .c,.z, .d, .a,57,[113,148,221]⟩,⟨.d .z .c .g,.d .z .d .a,.z, .c, .g,56,[111,148,221]⟩,⟨.d .z .c .g,.a .c .a .a,.z, .d, .a,74,[111,146,221]⟩,
  ⟨.a .a .a .c,.d .z .c .g,.z, .c, .g,55,[147,148,221]⟩,⟨.d .z .b .z,.d .a .z .g,.z, .b, .z,93,[151,184,223]⟩,⟨.a .a .a .d,.d .z .b .z,.z, .b, .z,75,[149,184,223]⟩,⟨.a .a .f .z,.d .z .b .z,.z, .b, .z,111,[149,184,221]⟩,⟨.d .z .c .g,.d .z .b .z,.z, .b, .z,74,[147,184,221]⟩,⟨.d .z .b .z,.a .c .c .c,.z, .b, .z,92,[147,182,221]⟩,
  ⟨.d .z .d .a,.d .z .b .z,.z, .c, .g,73,[111,182,221]⟩,⟨.d .z .b .b,.a .b .f .g,.z, .b, .b,56,[75,110,221]⟩,⟨.d .z .b .b,.d .z .c .g,.z, .b, .b,55,[75,182,221]⟩,⟨.d .z .z .e,.a .b .d .e,.z, .z, .e,38,[39,74,221]⟩,⟨.d .z .z .e,.d .z .b .b,.z, .z, .e,37,[39,182,221]⟩,⟨.a .a .e .g,.d .z .z .e,.z, .d, .a,110,[39,182,219]⟩,
  ⟨.a .a .e .f,.d .z .d .a,.z, .d, .c,109,[39,182,217]⟩,⟨.d .a .a .f,.d .z .e .g,.z, .d, .e,111,[43,185,186]⟩,⟨.d .z .d .e,.d .z .d .b,.z, .d, .b,93,[43,150,185]⟩,⟨.d .z .d .b,.d .z .d .z,.z, .d, .e,75,[43,114,185]⟩,⟨.d .z .d .e,.d .z .z .b,.z, .d, .e,57,[43,78,185]⟩,⟨.d .a .a .f,.d .z .a .z,.z, .a, .z,111,[79,185,186]⟩,
  ⟨.d .z .a .z,.d .z .b .d,.z, .a, .z,93,[79,150,185]⟩,⟨.d .z .a .z,.d .z .a .d,.z, .b, .d,75,[79,114,185]⟩,⟨.d .a .a .f,.d .z .c .e,.z, .c, .e,111,[115,185,186]⟩,⟨.d .z .c .e,.d .z .b .a,.z, .b, .a,93,[115,150,185]⟩,⟨.d .z .b .a,.d .a .z .a,.z, .c, .e,75,[112,115,185]⟩,⟨.d .z .b .d,.d .z .c .e,.z, .b, .d,57,[79,112,185]⟩,
  ⟨.d .z .b .d,.a .b .d .f,.z, .c, .e,56,[76,79,185]⟩,⟨.d .z .d .e,.d .z .c .e,.z, .c, .e,39,[43,76,185]⟩,⟨.d .z .c .e,.a .b .b .d,.z, .d, .e,38,[40,43,185]⟩,⟨.d .a .a .f,.d .z .a .b,.z, .a, .b,111,[7,185,186]⟩,⟨.d .z .a .b,.d .z .c .a,.z, .a, .b,93,[7,150,185]⟩,⟨.d .z .a .b,.d .z .z .c,.z, .c, .a,75,[7,114,185]⟩,
  ⟨.d .z .c .a,.d .z .z .f,.z, .c, .a,57,[7,42,185]⟩,⟨.d .z .c .a,.d .z .d .e,.z, .c, .a,21,[7,40,185]⟩,⟨.a .z .z .d,.d .z .c .a,.z, .d, .e,3,[5,40,185]⟩,⟨.d .a .b .a,.d .z .d .e,.z, .d, .g,2,[39,40,185]⟩,⟨.a .z .b .f,.d .z .c .e,.z, .c, .e,21,[41,76,185]⟩,⟨.d .z .d .g,.d .z .c .e,.z, .c, .e,20,[39,76,185]⟩,
  ⟨.a .z .d .g,.d .z .c .e,.z, .d, .g,19,[75,76,185]⟩,⟨.a .z .e .z,.d .z .b .d,.z, .b, .d,39,[77,112,185]⟩,⟨.d .z .d .g,.d .z .b .d,.z, .b, .d,38,[75,112,185]⟩,⟨.d .z .b .d,.a .b .f .g,.z, .d, .g,56,[75,110,185]⟩,⟨.a .z .g .a,.d .z .b .d,.z, .b, .d,37,[111,112,185]⟩,⟨.d .z .b .a,.a .c .a .b,.z, .b, .a,75,[115,148,185]⟩,
  ⟨.a .z .g .b,.d .z .b .a,.z, .b, .a,57,[113,148,185]⟩,⟨.d .z .b .d,.d .z .b .a,.z, .b, .a,56,[111,148,185]⟩,⟨.d .z .b .a,.a .c .a .a,.z, .b, .a,74,[111,146,185]⟩,⟨.d .z .d .g,.d .z .b .a,.z, .b, .d,55,[75,146,185]⟩,⟨.d .z .c .e,.a .b .d .e,.z, .c, .e,38,[39,74,185]⟩,⟨.d .z .c .e,.d .z .b .d,.z, .c, .e,37,[39,146,185]⟩,
  ⟨.a .a .c .e,.d .z .c .e,.z, .d, .g,92,[39,146,183]⟩,⟨.d .z .d .c,.d .z .d .g,.z, .d, .c,91,[39,146,217]⟩,⟨.a .a .a .d,.d .z .d .b,.z, .d, .b,92,[43,149,150]⟩,⟨.d .z .d .b,.d .z .d .z,.z, .d, .z,75,[43,114,149]⟩,⟨.d .z .d .z,.d .z .z .b,.z, .d, .b,57,[43,78,149]⟩,⟨.a .a .a .d,.d .z .a .z,.z, .a, .z,92,[79,149,150]⟩,
  ⟨.d .z .a .z,.d .z .a .d,.z, .a, .z,75,[79,114,149]⟩,⟨.d .z .a .z,.d .a .a .a,.z, .a, .d,57,[76,79,149]⟩,⟨.d .z .d .b,.d .z .a .d,.z, .a, .d,39,[43,76,149]⟩,⟨.d .z .a .d,.a .b .b .d,.z, .d, .b,38,[40,43,149]⟩
]
noncomputable def db5 : Bx8 := .n8 (.n8 (.n8 (.lf [2,36]) (.lf [51,52]) (.lf [43,78,115]) (.lf [7,114,151]) (.lf [7,42,117]) (.lf [39,182,221]) (.lf [7,42,115]) (.lf [7,42,79,116])) (.n8 (.lf [79,114,149]) (.lf [70,73,108,181,216]) (.lf [7,150,185]) (.lf [70,107,142,215,250]) (.lf [43,76,149]) (.lf [5,40,221]) (.lf [26,63,100]) (.lf [37,70])) (.n8 (.lf [147,182,221]) (.lf [111,146,185]) (.lf [75,182,221]) (.lf [66,69]) (.lf [75,146,185]) (.lf [208,211,247]) (.lf [72,109,111,146,183]) (.lf [25,58,61])) (.n8 (.lf [204,207,243]) (.lf [7,40,185]) (.lf [28,65,67]) (.lf [29,62,65]) (.lf [72,109,144,217]) (.lf [39,146,185]) (.lf [28,67,101]) (.lf [111,182,221])) (.n8 (.lf [43,114,149]) (.lf [39,182,219]) (.lf [40,43,149]) (.lf [39,146,217]) (.lf [23,57]) (.lf [5,40,185]) (.lf [200,203,239]) (.lf [39,146,183])) (.n8 (.lf [47,154,193]) (.lf [43,150,221]) (.lf [115,186,225]) (.lf [79,186,225]) (.lf [55,56]) (.lf [56,91,92]) (.lf [52,87,88]) (.lf [43,186,223])) (.n8 (.lf [43,186,221]) (.lf [84,87,123,157]) (.lf [87,194,233]) (.lf [89,90,126,160]) (.lf [127,129,162,201]) (.lf [87,194,231]) (.lf [44,47,83,117]) (.lf [160,163,199,235])) (.n8 (.lf [86,124,159,160]) (.lf [152,155,191,227]) (.lf [80,83,119,153]) (.lf [12,47,48]) (.lf [36,73,111,146,183]) (.lf [87,158,229]) (.lf [40,43,79,113]) (.lf [156,159,195,231]))) (.n8 (.n8 (.lf [48,51,87,121]) (.lf [112,115,151,185]) (.lf [8,43,44]) (.lf [188,191,227]) (.lf [127,160,235]) (.lf [13,50,84]) (.lf [72,75,111,145]) (.lf [184,187,223])) (.n8 (.lf [141,142,212,251]) (.lf [76,79,115,149]) (.lf [193,194,230]) (.lf [55,197,198]) (.lf [70,73,144,217]) (.lf [53,88,233]) (.lf [185,186,222]) (.lf [189,190,226])) (.n8 (.lf [70,143,145,214,217]) (.lf [4,39,40]) (.lf [201,202,238]) (.lf [70,107,142,251]) (.lf [180,183,219]) (.lf [37,73,106]) (.lf [212,215,251]) (.lf [129,164,201])) (.n8 (.lf [2,38,72]) (.lf [144,147,183,219]) (.lf [104,107,143,177]) (.lf [55,162,164,199]) (.lf [197,198,234]) (.lf [87,88,197]) (.lf [69,102,105]) (.lf [178,180,216,251])) (.n8 (.lf [91,164,201]) (.lf [213,214,250]) (.lf [55,90,165]) (.lf [105,106,142,176]) (.lf [181,182,218]) (.lf [108,111,147,181]) (.lf [142,144,180,215]) (.lf [70,107,140,177])) (.n8 (.lf [87,88,233]) (.lf [91,126,197]) (.lf [209,210,246]) (.lf [162,200,235,236]) (.lf [91,197,198]) (.lf [87,158,197]) (.lf [125,160,197]) (.lf [87,158,195])) (.n8 (.lf [91,129,162,165]) (.lf [55,93,162,165]) (.lf [98,135,205,206]) (.lf [62,135,206,241]) (.lf [58,131,202,241]) (.lf [94,131,202,239]) (.lf [58,97,168,205]) (.lf [58,167,204,241])) (.n8 (.lf [179,181,217,250]) (.lf [58,167,202,241]) (.lf [24,61,204,241]) (.lf [94,131,164,237]) (.lf [93,94,130,164]) (.lf [205,206,242]) (.lf [62,99,170,205]) (.lf [24,61,168,205]))) (.n8 (.n8 (.lf [26,63,170,205]) (.lf [94,131,166,203]) (.lf [164,167,203,239]) (.lf [93,94,164,237]) (.lf [172,175,211,247]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok4 : eqOptBx (runSteps 6 fl0 axBx db4 steps4) db5 = true := by decide +kernel

noncomputable def steps5 : List St := [
  ⟨.a .a .a .d,.d .z .a .b,.z, .a, .b,92,[7,149,150]⟩,⟨.d .z .a .b,.d .z .z .c,.z, .z, .c,75,[7,114,149]⟩,⟨.d .z .z .c,.d .z .z .f,.z, .a, .b,57,[7,42,149]⟩,⟨.d .z .a .b,.d .z .d .b,.z, .a, .b,21,[7,40,149]⟩,⟨.a .z .z .d,.d .z .a .b,.z, .d, .b,3,[5,40,149]⟩,⟨.d .a .b .a,.d .z .d .b,.z, .e, .z,2,[39,40,149]⟩,
  ⟨.a .z .b .f,.d .z .a .d,.z, .a, .d,21,[41,76,149]⟩,⟨.d .z .e .z,.d .z .a .d,.z, .a, .d,20,[39,76,149]⟩,⟨.d .z .a .d,.a .b .d .e,.z, .e, .z,38,[39,74,149]⟩,⟨.a .z .d .g,.d .z .a .d,.z, .a, .d,19,[75,76,149]⟩,⟨.d .z .a .z,.a .b .g .z,.z, .a, .z,57,[79,112,149]⟩,⟨.a .z .e .z,.d .z .a .z,.z, .a, .z,39,[77,112,149]⟩,
  ⟨.d .z .a .d,.d .z .a .z,.z, .a, .z,38,[75,112,149]⟩,⟨.d .z .a .z,.a .b .f .g,.z, .a, .z,56,[75,110,149]⟩,⟨.d .z .e .z,.d .z .a .z,.z, .a, .d,37,[39,110,149]⟩,⟨.a .a .a .c,.d .z .a .d,.z, .e, .z,74,[39,110,147]⟩,⟨.d .z .d .c,.d .z .e .z,.z, .d, .c,73,[39,110,217]⟩,⟨.a .z .g .b,.d .z .z .c,.z, .z, .c,74,[7,113,114]⟩,
  ⟨.d .z .z .c,.d .z .z .f,.z, .z, .c,57,[7,42,113]⟩,⟨.a .z .g .b,.d .z .d .z,.z, .z, .f,74,[43,113,114]⟩,⟨.d .z .z .f,.d .z .z .b,.z, .z, .b,57,[43,78,113]⟩,⟨.d .z .z .b,.d .z .g .f,.z, .z, .f,39,[40,43,113]⟩,⟨.d .z .z .c,.d .z .z .f,.z, .z, .f,21,[7,40,113]⟩,⟨.a .z .z .d,.d .z .z .f,.z, .d, .z,3,[5,40,113]⟩,
  ⟨.d .a .b .a,.d .z .d .z,.z, .e, .a,2,[39,40,113]⟩,⟨.d .z .z .b,.a .b .d .f,.z, .e, .b,39,[43,76,113]⟩,⟨.a .z .b .f,.d .z .e .b,.z, .e, .b,21,[41,76,113]⟩,⟨.d .z .e .a,.d .z .e .b,.z, .e, .a,20,[39,76,113]⟩,⟨.d .z .e .a,.a .b .d .e,.z, .e, .a,38,[39,74,113]⟩,⟨.a .z .g .a,.d .z .e .a,.z, .e, .b,56,[39,74,111]⟩,
  ⟨.d .z .d .c,.d .z .e .b,.z, .d, .c,55,[39,74,217]⟩,⟨.a .a .e .g,.d .z .b .b,.z, .b, .b,110,[75,182,219]⟩,⟨.a .a .e .f,.d .z .b .b,.z, .e, .c,109,[75,182,217]⟩,⟨.a .a .c .e,.d .z .b .d,.z, .b, .d,92,[75,146,183]⟩,⟨.d .z .e .c,.d .z .b .d,.z, .e, .c,91,[75,146,217]⟩,⟨.a .a .a .c,.d .z .a .z,.z, .a, .z,74,[75,110,147]⟩,
  ⟨.d .z .e .c,.d .z .a .z,.z, .e, .g,73,[75,110,217]⟩,⟨.a .a .e .g,.d .z .c .g,.z, .c, .g,110,[111,182,219]⟩,⟨.a .a .e .f,.d .z .c .g,.z, .f, .z,109,[111,182,217]⟩,⟨.a .a .c .e,.d .z .b .a,.z, .b, .a,92,[111,146,183]⟩,⟨.d .z .f .z,.d .z .b .a,.z, .f, .z,91,[111,146,217]⟩,⟨.a .a .e .g,.d .z .b .z,.z, .b, .z,110,[147,182,219]⟩,
  ⟨.d .z .b .z,.d .a .c .a,.z, .f, .a,91,[144,147,219]⟩,⟨.a .a .e .f,.d .z .f .a,.z, .f, .a,109,[144,147,217]⟩,⟨.d .z .f .z,.d .z .f .a,.z, .f, .z,73,[111,144,217]⟩,⟨.d .z .f .z,.a .b .f .f,.z, .f, .b,72,[108,111,217]⟩,⟨.d .z .e .g,.d .z .f .b,.z, .e, .g,55,[75,108,217]⟩,⟨.d .z .e .g,.a .b .d .d,.z, .f, .c,54,[72,75,217]⟩,
  ⟨.d .z .d .c,.d .z .f .c,.z, .d, .c,37,[39,72,217]⟩,⟨.a .z .b .d,.d .z .d .c,.z, .d, .c,19,[37,72,217]⟩,⟨.a .c .e .d,.d .z .d .c,.z, .f, .c,108,[37,72,219]⟩,⟨.a .z .z .c,.d .z .a .e,.z, .a, .e,2,[3,40,221]⟩,⟨.d .z .a .e,.a .b .b .c,.z, .a, .e,20,[3,38,221]⟩,⟨.d .z .a .e,.d .z .z .e,.z, .z, .e,19,[3,182,221]⟩,
  ⟨.a .a .e .g,.d .z .z .e,.z, .z, .e,110,[3,182,219]⟩,⟨.d .z .z .z,.d .z .z .e,.z, .z, .e,1,[36,182,219]⟩,⟨.a .z .z .c,.d .z .d .e,.z, .a, .e,2,[3,40,185]⟩,⟨.d .z .a .e,.a .b .b .c,.z, .a, .e,20,[3,38,185]⟩,⟨.d .z .a .e,.d .z .c .e,.z, .a, .e,19,[3,146,185]⟩,⟨.a .a .c .e,.d .z .a .e,.z, .a, .e,92,[3,146,183]⟩,
  ⟨.d .z .z .z,.d .z .a .e,.z, .a, .e,1,[36,146,183]⟩,⟨.d .z .z .e,.d .z .a .e,.z, .f, .d,91,[36,146,219]⟩,⟨.a .z .z .c,.d .z .d .b,.z, .f, .e,2,[3,40,149]⟩,⟨.d .z .f .e,.a .b .b .c,.z, .f, .e,20,[3,38,149]⟩,⟨.d .z .f .e,.d .z .a .d,.z, .f, .e,19,[3,110,149]⟩,⟨.a .a .a .c,.d .z .f .e,.z, .f, .e,74,[3,110,147]⟩,
  ⟨.d .z .z .z,.d .z .f .e,.z, .f, .e,1,[36,110,147]⟩,⟨.d .z .f .d,.d .z .f .e,.z, .f, .d,73,[36,110,219]⟩,⟨.a .z .z .c,.d .z .d .z,.z, .f, .f,2,[3,40,113]⟩,⟨.d .z .f .f,.a .b .b .c,.z, .f, .f,20,[3,38,113]⟩,⟨.d .z .f .f,.d .z .e .a,.z, .f, .f,19,[3,74,113]⟩,⟨.a .z .g .a,.d .z .f .f,.z, .f, .f,56,[3,74,111]⟩,
  ⟨.d .z .z .z,.d .z .f .f,.z, .f, .f,1,[36,74,111]⟩,⟨.d .z .f .d,.d .z .f .f,.z, .f, .d,55,[36,74,219]⟩,⟨.d .z .f .d,.d .z .f .c,.z, .f, .c,18,[72,74,219]⟩,⟨.d .z .e .c,.d .z .f .a,.z, .e, .c,73,[75,144,217]⟩,⟨.a .c .e .d,.d .z .e .c,.z, .e, .c,108,[75,144,219]⟩,⟨.d .a .d .d,.d .z .b .b,.z, .b, .b,109,[75,181,182]⟩,
  ⟨.d .z .b .b,.d .z .b .d,.z, .b, .b,91,[75,146,181]⟩,⟨.a .a .a .b,.d .z .b .b,.z, .b, .d,90,[75,145,146]⟩,⟨.d .z .b .d,.d .z .a .z,.z, .b, .d,73,[75,110,145]⟩,⟨.d .z .b .d,.d .a .z .f,.z, .f, .d,55,[72,75,145]⟩,⟨.d .z .e .c,.d .z .f .d,.z, .e, .c,72,[72,75,219]⟩,⟨.d .z .f .c,.d .z .e .c,.z, .e, .c,37,[72,219]⟩,
  ⟨.a .a .e .f,.d .z .e .c,.z, .e, .c,109,[72,217]⟩,⟨.d .z .e .c,.a .b .f .e,.z, .f, .c,36,[71,106,217]⟩,⟨.a .a .e .f,.d .z .z .e,.z, .f, .g,109,[36,182,217]⟩,⟨.d .z .f .g,.d .z .a .e,.z, .g, .z,91,[36,146,217]⟩,⟨.d .z .g .z,.d .z .d .c,.z, .g, .a,18,[72,146,217]⟩,⟨.a .z .d .f,.d .z .e .g,.z, .e, .g,37,[73,108,217]⟩,
  ⟨.a .z .g .z,.d .z .f .z,.z, .f, .z,55,[109,144,217]⟩,⟨.d .z .e .g,.d .z .f .z,.z, .g, .b,54,[73,144,217]⟩,⟨.d .z .g .a,.d .z .g .b,.z, .g, .a,36,[144,146,217]⟩,⟨.d .z .g .a,.d .z .f .a,.z, .f, .a,73,[144,217]⟩,⟨.d .z .f .a,.a .c .c .a,.z, .f, .a,72,[143,178,217]⟩,⟨.d .z .f .g,.d .z .d .c,.z, .f, .g,18,[72,182,217]⟩,
  ⟨.d .z .b .z,.d .a .b .d,.z, .b, .z,91,[147,180,219]⟩,⟨.a .a .a .b,.d .z .b .z,.z, .b, .z,73,[145,180,219]⟩,⟨.a .a .e .f,.d .z .b .z,.z, .b, .z,109,[145,180,217]⟩,⟨.d .z .f .z,.d .z .b .z,.z, .b, .z,72,[109,180,217]⟩,⟨.d .z .e .g,.d .z .b .z,.z, .b, .z,54,[73,180,217]⟩,⟨.d .z .f .g,.d .z .b .z,.z, .b, .z,36,[180,182,217]⟩,
  ⟨.d .z .b .z,.a .c .c .b,.z, .b, .z,91,[180,217]⟩,⟨.d .z .b .z,.a .c .e .c,.z, .f, .z,90,[179,214,217]⟩,⟨.d .z .f .a,.d .z .f .z,.z, .f, .z,89,[143,214,217]⟩,⟨.d .z .g .z,.d .z .f .e,.z, .f, .g,73,[36,110,217]⟩,⟨.d .z .f .g,.d .z .d .c,.z, .d, .c,18,[72,110,217]⟩,⟨.d .z .d .c,.d .z .e .g,.z, .d, .c,36,[108,110,217]⟩,
  ⟨.d .z .d .c,.d .z .f .b,.z, .d, .c,55,[108,217]⟩,⟨.d .z .d .c,.a .c .z .g,.z, .d, .c,54,[107,142,217]⟩,⟨.d .z .d .c,.d .z .f .z,.z, .e, .g,71,[107,214,217]⟩,⟨.d .z .f .c,.d .z .e .g,.z, .f, .b,53,[71,214,217]⟩,⟨.a .a .g .g,.d .z .f .b,.z, .f, .b,108,[71,214,251]⟩,⟨.d .a .d .a,.d .z .f .b,.z, .f, .b,125,[71,213,214]⟩,
  ⟨.d .a .d .d,.d .z .d .a,.z, .d, .a,109,[39,181,182]⟩,⟨.d .z .d .a,.d .z .d .g,.z, .d, .a,91,[39,146,181]⟩,⟨.d .z .d .a,.d .z .e .z,.z, .d, .g,73,[39,110,181]⟩,⟨.d .z .d .g,.d .z .e .b,.z, .d, .g,55,[39,74,181]⟩,⟨.d .z .b .b,.d .z .a .z,.z, .a, .z,73,[75,110,181]⟩,⟨.d .a .d .d,.d .z .c .g,.z, .b, .b,109,[111,181,182]⟩,
  ⟨.d .z .b .b,.d .z .b .a,.z, .b, .a,91,[111,146,181]⟩,⟨.d .z .b .a,.d .a .d .e,.z, .b, .b,73,[108,111,181]⟩,⟨.d .z .a .z,.d .z .b .b,.z, .a, .z,55,[75,108,181]⟩,⟨.d .z .a .z,.a .b .d .d,.z, .c, .g,54,[72,75,181]⟩,⟨.d .z .d .g,.d .z .c .g,.z, .d, .g,37,[39,72,181]⟩,⟨.a .z .b .d,.d .z .d .g,.z, .d, .g,19,[37,72,181]⟩,
  ⟨.d .a .d .d,.d .z .z .e,.z, .z, .e,109,[36,181,182]⟩,⟨.d .z .z .e,.d .z .a .e,.z, .z, .e,91,[36,146,181]⟩,⟨.d .z .z .e,.d .z .d .g,.z, .a, .e,18,[72,146,181]⟩,⟨.a .z .d .f,.d .z .a .z,.z, .a, .z,37,[73,108,181]⟩,⟨.d .z .b .a,.a .c .a .z,.z, .b, .a,73,[111,144,181]⟩,⟨.a .z .g .z,.d .z .b .a,.z, .b, .a,55,[109,144,181]⟩,
  ⟨.d .z .a .z,.d .z .b .a,.z, .b, .a,54,[73,144,181]⟩,⟨.d .z .a .e,.d .z .b .a,.z, .a, .e,36,[144,146,181]⟩,⟨.d .z .a .e,.a .c .a .z,.z, .a, .e,73,[144,181]⟩,⟨.d .a .d .f,.d .z .a .e,.z, .b, .a,90,[142,144,215]⟩,⟨.a .a .a .b,.d .z .d .a,.z, .d, .a,90,[39,145,146]⟩,⟨.d .z .d .a,.d .z .e .z,.z, .d, .a,73,[39,110,145]⟩,
  ⟨.d .z .d .a,.d .z .e .b,.z, .e, .z,55,[39,74,145]⟩,⟨.d .z .e .z,.d .z .f .d,.z, .e, .z,37,[39,72,145]⟩,⟨.a .z .b .d,.d .z .e .z,.z, .e, .z,19,[37,72,145]⟩,⟨.a .a .a .b,.d .z .z .e,.z, .f, .c,90,[36,145,146]⟩,⟨.d .z .f .c,.d .z .f .e,.z, .f, .c,73,[36,110,145]⟩,⟨.d .z .f .c,.d .z .e .z,.z, .f, .g,18,[72,110,145]⟩,
  ⟨.d .z .b .d,.a .b .f .f,.z, .b, .d,55,[75,108,145]⟩,⟨.a .z .d .f,.d .z .b .d,.z, .b, .d,37,[73,108,145]⟩,⟨.d .z .f .g,.d .z .b .d,.z, .b, .d,36,[108,110,145]⟩,⟨.d .z .b .d,.a .b .f .f,.z, .b, .d,55,[108,145]⟩,⟨.d .z .b .a,.d .z .b .d,.z, .b, .a,72,[108,142,215]⟩,⟨.d .z .b .a,.a .a .a .a,.z, .b, .a,71,[106,108,215]⟩,
  ⟨.a .z .g .z,.d .z .f .c,.z, .f, .g,72,[36,109,110]⟩,⟨.d .z .f .g,.d .z .f .f,.z, .f, .g,55,[36,74,109]⟩,⟨.a .z .g .z,.d .z .d .a,.z, .d, .a,72,[39,109,110]⟩,⟨.d .z .d .a,.d .z .e .b,.z, .d, .a,55,[39,74,109]⟩,⟨.d .z .d .a,.a .b .d .d,.z, .d, .a,37,[39,72,109]⟩,⟨.a .z .b .d,.d .z .d .a,.z, .d, .a,19,[37,72,109]⟩,
  ⟨.d .z .f .g,.d .z .d .a,.z, .d, .a,18,[72,74,109]⟩,⟨.d .z .d .a,.a .b .d .d,.z, .d, .a,37,[72,109]⟩,⟨.d .z .b .a,.d .z .d .a,.z, .b, .a,54,[72,106,215]⟩,⟨.d .z .b .a,.a .b .f .e,.z, .b, .a,36,[71,106,215]⟩,⟨.d .z .f .b,.d .z .b .a,.z, .b, .a,107,[71,106,213]⟩,⟨.a .a .g .g,.d .z .e .g,.z, .e, .b,108,[107,214,251]⟩,
  ⟨.d .a .d .a,.d .z .e .b,.z, .g, .z,125,[107,213,214]⟩,⟨.d .z .z .e,.d .z .f .e,.z, .z, .e,73,[36,110,181]⟩,⟨.d .z .z .e,.d .z .d .g,.z, .f, .e,18,[72,110,181]⟩,⟨.d .z .f .e,.d .z .a .z,.z, .a, .z,36,[108,110,181]⟩,⟨.d .z .a .z,.d .z .b .b,.z, .a, .z,55,[108,181]⟩,⟨.d .z .a .z,.a .c .z .g,.z, .a, .z,54,[107,142,181]⟩,
  ⟨.d .z .a .e,.a .c .c .a,.z, .b, .b,72,[143,178,181]⟩,⟨.d .z .a .z,.d .z .b .b,.z, .a, .z,71,[107,178,181]⟩,⟨.a .a .e .e,.d .z .a .z,.z, .b, .b,90,[107,178,215]⟩,⟨.d .z .g .z,.d .z .b .b,.z, .b, .b,107,[107,178,213]⟩,⟨.d .z .b .b,.a .c .c .z,.z, .f, .e,89,[107,176,213]⟩,⟨.d .z .b .a,.d .z .f .e,.z, .f, .e,53,[71,176,213]⟩,
  ⟨.a .a .a .a,.a .z .f .g,.z, .g, .z,53,[70,72,108,143]⟩,⟨.d .z .g .z,.d .z .c .d,.z, .c, .d,54,[70,72,143,144,217]⟩,⟨.d .z .c .d,.d .a .a .d,.z, .c, .d,36,[70,143,144,217]⟩,⟨.d .z .c .d,.a .c .c .a,.z, .g, .a,72,[70,143,178,217]⟩,⟨.d .z .b .f,.d .z .g .d,.z, .b, .f,36,[36,109,111,146,183]⟩,⟨.a .z .g .z,.d .z .b .f,.z, .b, .f,55,[36,109,144,146,183]⟩,
  ⟨.d .z .b .f,.a .c .a .z,.z, .b, .f,73,[36,109,144,181,183]⟩,⟨.a .a .c .d,.d .z .b .f,.z, .b, .f,91,[36,109,144,181,216]⟩,⟨.d .z .b .f,.d .z .a .g,.z, .b, .f,18,[70,109,144,181,216]⟩,⟨.d .z .g .z,.d .z .a .a,.z, .a, .a,36,[70,108,143,181,216]⟩,⟨.d .z .a .a,.d .z .b .f,.z, .a, .a,54,[70,143,144,181,216]⟩,⟨.d .z .a .a,.a .c .c .a,.z, .a, .a,72,[70,143,178,181,216]⟩,
  ⟨.d .a .c .g,.d .z .a .a,.z, .b, .f,90,[70,143,178,216,251]⟩,⟨.d .z .b .f,.d .z .g .a,.z, .b, .f,108,[70,143,178,251]⟩,⟨.a .a .e .e,.d .z .a .a,.z, .a, .a,90,[70,143,178,215,216]⟩,⟨.d .z .a .a,.a .c .g .e,.z, .a, .a,108,[70,143,178,215,250]⟩,⟨.d .a .d .a,.d .z .a .a,.z, .a, .a,107,[70,143,178,213,250]⟩,⟨.d .z .a .a,.d .z .b .f,.z, .a, .a,125,[70,143,178,213]⟩,
  ⟨.d .z .a .a,.a .c .c .z,.z, .a, .a,89,[70,143,176,213]⟩,⟨.d .a .d .a,.d .z .a .c,.z, .a, .c,107,[70,107,142,213,250]⟩,⟨.d .z .a .c,.d .a .b .c,.z, .a, .c,125,[70,107,142,213]⟩,⟨.a .z .d .d,.d .a .d .c,.z, .b, .f,52,[69,70,106,142,176]⟩,⟨.d .z .b .f,.d .z .a .c,.z, .a, .c,53,[69,70,142,176,213]⟩,⟨.d .z .a .c,.d .z .a .a,.z, .a, .a,71,[69,70,176,213]⟩,
  ⟨.d .z .a .a,.d .z .f .e,.z, .a, .a,35,[69,176,213]⟩,⟨.d .z .z .e,.d .z .f .f,.z, .z, .e,55,[36,74,181]⟩,⟨.d .z .z .e,.d .z .d .g,.z, .z, .e,18,[72,74,181]⟩,⟨.d .z .z .e,.d .z .c .g,.z, .z, .e,37,[72,181]⟩,⟨.d .z .z .e,.a .b .f .e,.z, .a, .c,36,[71,106,181]⟩,⟨.d .z .a .c,.d .z .a .z,.z, .a, .c,53,[71,178,181]⟩,
  ⟨.a .a .e .e,.d .z .a .c,.z, .a, .c,90,[71,178,215]⟩,⟨.d .z .f .b,.d .z .a .c,.z, .a, .c,107,[71,178,213]⟩,⟨.a .a .c .b,.d .z .a .c,.z, .a, .c,106,[71,177,178]⟩,⟨.a .a .c .c,.a .a .a .a,.z, .b, .f,71,[106,108,144,179]⟩,⟨.d .z .b .f,.d .z .b .d,.z, .b, .f,72,[106,108,179]⟩,⟨.d .z .b .f,.d .z .d .a,.z, .b, .f,54,[72,106,179]⟩,
  ⟨.d .z .b .f,.a .b .f .e,.z, .b, .f,36,[71,106,179]⟩,⟨.d .z .a .c,.d .z .b .f,.z, .b, .f,89,[71,106,177]⟩,⟨.a .a .c .b,.d .z .b .b,.z, .c, .g,106,[107,177,178]⟩,⟨.a .a .c .c,.d .z .b .d,.z, .d, .g,72,[108,142,179]⟩,⟨.d .z .d .g,.a .c .z .g,.z, .f, .b,54,[107,142,179]⟩,⟨.d .z .c .g,.d .z .f .b,.z, .c, .g,89,[107,142,177]⟩,
  ⟨.d .z .c .g,.a .c .z .f,.z, .f, .e,71,[107,140,177]⟩,⟨.d .z .b .f,.d .z .f .e,.z, .f, .e,53,[71,140,177]⟩,⟨.a .z .d .d,.a .z .f .f,.z, .g, .z,52,[69,70,106,140]⟩,⟨.d .z .g .z,.d .a .d .g,.z, .g, .a,53,[69,70,140,177]⟩,⟨.d .z .g .a,.d .z .f .e,.z, .f, .e,35,[69,140,177]⟩,⟨.a .b .f .e,.a .c .z .g,.z, .g, .a,53,[71,73,109,142]⟩,
  ⟨.d .z .d .a,.d .z .g .a,.z, .g, .a,36,[71,109,142]⟩,⟨.d .z .d .g,.d .z .g .a,.z, .d, .g,54,[71,142,179]⟩,⟨.d .z .a .c,.d .z .d .g,.z, .a, .c,89,[71,142,177]⟩,⟨.a .a .a .z,.d .z .a .c,.z, .a, .c,88,[71,141,142]⟩,⟨.a .a .a .a,.d .z .d .a,.z, .d, .g,54,[72,106,143]⟩,⟨.d .z .d .g,.a .b .f .e,.z, .g, .a,36,[71,106,143]⟩,
  ⟨.d .z .a .c,.d .z .g .a,.z, .a, .c,71,[71,106,141]⟩,⟨.d .z .a .c,.a .b .f .d,.z, .g, .a,53,[71,104,141]⟩,⟨.a .z .d .d,.d .z .g .a,.z, .g, .a,35,[69,104,141]⟩,⟨.d .a .c .f,.a .c .z .e,.z, .g, .b,51,[69,105,138,141]⟩,⟨.d .z .g .a,.d .z .g .b,.z, .g, .b,52,[69,138,141]⟩,⟨.d .z .f .e,.d .z .g .b,.z, .f, .e,70,[69,138,177]⟩,
  ⟨.d .z .f .e,.a .c .b .g,.z, .g, .b,69,[69,174,177]⟩,⟨.d .z .a .a,.d .z .g .b,.z, .a, .a,88,[69,174,213]⟩,⟨.d .z .a .a,.a .c .e .a,.z, .g, .b,87,[69,210,213]⟩,⟨.d .a .c .g,.d .z .b .z,.z, .g, .d,108,[178,180,251]⟩,⟨.d .z .g .d,.d .z .a .e,.z, .g, .d,90,[144,178,251]⟩,⟨.d .z .g .d,.a .a .c .c,.z, .g, .e,89,[142,144,251]⟩,
  ⟨.d .z .g .e,.d .z .b .d,.z, .g, .e,72,[108,142,251]⟩,⟨.d .z .g .e,.a .a .a .a,.z, .g, .f,71,[106,108,251]⟩,⟨.d .z .g .f,.d .z .d .a,.z, .d, .a,54,[72,106,251]⟩,⟨.d .z .d .a,.a .b .f .e,.z, .d, .a,36,[71,106,251]⟩,⟨.d .z .e .b,.d .a .b .f,.z, .e, .b,107,[107,212,251]⟩,⟨.d .z .d .a,.d .z .e .b,.z, .e, .b,53,[71,212,251]⟩,
  ⟨.d .z .g .z,.d .a .b .c,.z, .g, .z,53,[69,70,140,142,251]⟩,⟨.d .z .g .z,.d .a .a .z,.z, .g, .z,70,[69,70,142,212,251]⟩,⟨.d .z .c .d,.d .a .b .z,.z, .c, .d,72,[70,143,214,217]⟩,⟨.a .a .g .g,.d .z .c .d,.z, .c, .d,108,[70,143,214,251]⟩,⟨.d .z .c .d,.d .a .b .f,.z, .c, .d,107,[70,143,212,251]⟩,⟨.d .z .g .z,.d .z .c .d,.z, .c, .d,71,[69,70,212,251]⟩,
  ⟨.d .z .c .d,.d .z .e .b,.z, .c, .d,35,[69,212,251]⟩,⟨.a .a .g .f,.d .z .c .d,.z, .c, .d,125,[69,212,249]⟩,⟨.d .z .c .d,.d .z .g .b,.z, .c, .d,106,[69,210,249]⟩,⟨.a .z .d .f,.d .z .f .g,.z, .e, .b,54,[36,73,74]⟩,⟨.d .z .z .c,.d .z .z .b,.z, .z, .b,21,[7,78,113]⟩,⟨.a .z .e .z,.d .z .z .b,.z, .z, .b,56,[7,77,78]⟩,
  ⟨.d .z .z .g,.d .z .z .d,.z, .z, .c,58,[7,42,79]⟩,⟨.d .z .z .b,.d .z .z .c,.z, .z, .b,39,[7,42,77]⟩,⟨.d .z .z .b,.a .b .b .d,.z, .z, .c,21,[7,40,77]⟩,⟨.a .z .z .d,.d .z .z .c,.z, .z, .c,3,[5,40,77]⟩,⟨.a .z .z .c,.d .z .z .c,.z, .z, .d,2,[3,40,77]⟩,⟨.d .z .z .d,.a .b .b .c,.z, .z, .d,20,[3,38,77]⟩,
  ⟨.a .z .d .g,.d .z .z .d,.z, .z, .d,38,[3,38,75]⟩,⟨.d .z .z .z,.d .z .z .d,.z, .z, .z,1,[36,38,75]⟩,⟨.d .z .z .z,.a .b .b .b,.z, .z, .z,19,[36,73,75]⟩,⟨.d .z .e .b,.d .z .z .z,.z, .z, .z,37,[36,73]⟩,⟨.d .z .z .z,.d .a .b .e,.z, .z, .d,18,[73,106]⟩,⟨.d .z .e .c,.d .z .z .d,.z, .z, .g,36,[106,217]⟩,
  ⟨.d .z .z .g,.d .z .e .g,.z, .e, .b,53,[214,217]⟩,⟨.a .a .g .g,.d .z .e .b,.z, .e, .b,108,[214,251]⟩,⟨.a .a .g .f,.d .z .e .b,.z, .e, .c,125,[214,249]⟩,⟨.d .z .z .e,.d .z .z .d,.z, .z, .e,36,[106,181]⟩,⟨.d .z .z .e,.d .z .a .z,.z, .z, .e,53,[178,181]⟩,⟨.a .a .e .e,.d .z .z .e,.z, .z, .e,90,[178,215]⟩,
  ⟨.d .z .e .c,.d .z .z .e,.z, .a, .z,107,[178,249]⟩,⟨.d .z .f .c,.d .z .f .f,.z, .e, .c,55,[36,74,145]⟩,⟨.d .z .e .c,.d .z .e .z,.z, .e, .z,18,[72,74,145]⟩,⟨.d .z .e .z,.d .z .f .d,.z, .e, .z,37,[72,145]⟩,⟨.d .z .e .z,.d .z .z .d,.z, .e, .z,36,[106,145]⟩,⟨.d .z .b .d,.a .c .z .g,.z, .b, .d,54,[107,142,145]⟩,
  ⟨.d .z .e .z,.d .z .b .d,.z, .b, .d,53,[142,145]⟩,⟨.a .a .c .c,.d .z .b .d,.z, .b, .d,72,[142,179]⟩,⟨.d .z .a .z,.d .z .b .d,.z, .a, .z,89,[142,249]⟩,⟨.d .z .d .g,.d .z .z .d,.z, .z, .d,36,[106,143]⟩,⟨.d .z .a .z,.d .z .z .d,.z, .a, .z,71,[106,249]⟩,⟨.d .z .z .z,.d .z .a .g,.z, .z, .z,18,[70,73]⟩,
  ⟨.a .z .f .g,.d .z .z .z,.z, .z, .z,36,[70,107]⟩,⟨.d .z .a .z,.d .z .z .z,.z, .a, .z,53,[70,249]⟩,⟨.d .z .g .e,.a .c .z .g,.z, .a, .g,54,[107,142,251]⟩,⟨.d .z .g .d,.a .c .c .a,.z, .d, .g,72,[143,178,251]⟩,⟨.a .a .g .g,.d .z .b .z,.z, .e, .z,108,[180,214,251]⟩,⟨.d .z .e .z,.a .c .e .c,.z, .e, .z,90,[179,214,251]⟩,
  ⟨.d .a .b .f,.a .c .c .z,.z, .e, .c,106,[176,179,215,251]⟩,⟨.d .z .e .z,.d .z .e .c,.z, .e, .z,107,[176,179,251]⟩,⟨.d .z .d .g,.d .z .e .z,.z, .d, .g,89,[143,176,251]⟩,⟨.d .z .d .g,.a .c .z .f,.z, .d, .g,88,[140,143,251]⟩,⟨.d .z .a .g,.d .z .d .g,.z, .a, .g,71,[107,140,251]⟩,⟨.d .z .a .g,.a .b .f .d,.z, .a, .g,70,[104,107,251]⟩,
  ⟨.d .z .d .a,.d .z .a .g,.z, .a, .g,53,[71,104,251]⟩,⟨.d .z .a .g,.a .b .d .b,.z, .a, .g,52,[68,71,251]⟩,⟨.a .a .g .f,.d .z .a .g,.z, .a, .g,125,[68,71,249]⟩,⟨.d .z .a .z,.d .z .a .g,.z, .a, .z,35,[68,249]⟩,⟨.d .z .a .z,.d .z .c .d,.z, .a, .g,34,[210,249]⟩,⟨.a .a .g .e,.d .z .a .g,.z, .a, .g,124,[210,247]⟩,
  ⟨.d .a .e .b,.d .z .a .g,.z, .d, .a,123,[209,210]⟩,⟨.d .z .b .b,.d .z .f .b,.z, .b, .b,89,[107,142,213]⟩,⟨.a .a .g .g,.d .z .f .z,.z, .d, .g,108,[143,214,251]⟩,⟨.d .a .d .a,.d .z .d .g,.z, .d, .g,125,[143,213,214]⟩,⟨.a .a .e .e,.d .z .a .e,.z, .a, .e,90,[144,178,215]⟩,⟨.d .z .a .e,.a .c .c .a,.z, .a, .e,72,[143,178,215]⟩,
  ⟨.d .z .d .g,.d .z .a .e,.z, .a, .e,107,[143,178,213]⟩,⟨.a .c .c .z,.a .c .z .f,.z, .d, .g,88,[140,143,179,213]⟩,⟨.d .z .a .e,.d .z .d .g,.z, .a, .e,89,[140,143,213]⟩,⟨.d .z .b .b,.d .z .a .e,.z, .a, .e,71,[107,140,213]⟩,⟨.d .z .a .e,.a .b .f .d,.z, .a, .e,70,[104,107,213]⟩,⟨.d .z .b .a,.d .z .a .e,.z, .a, .e,53,[71,104,213]⟩,
  ⟨.d .z .a .e,.a .b .d .b,.z, .a, .e,52,[68,71,213]⟩,⟨.d .a .d .a,.d .z .e .b,.z, .b, .a,125,[213,214]⟩,⟨.d .z .b .a,.d .z .z .e,.z, .z, .e,107,[178,213]⟩,⟨.d .z .z .e,.d .z .b .d,.z, .b, .a,89,[142,213]⟩,⟨.d .z .b .a,.d .z .z .d,.z, .b, .a,71,[106,213]⟩,⟨.d .z .b .a,.d .z .z .z,.z, .b, .a,53,[70,213]⟩,
  ⟨.d .z .b .a,.d .z .a .e,.z, .a, .e,35,[68,213]⟩,⟨.d .z .a .e,.d .z .a .a,.z, .a, .a,34,[174,213]⟩,⟨.a .a .e .c,.d .z .a .a,.z, .a, .a,106,[174,211]⟩,⟨.d .z .d .a,.d .z .a .a,.z, .a, .a,105,[174,209]⟩,⟨.a .a .c .z,.d .z .a .a,.z, .a, .e,104,[173,174]⟩,⟨.d .z .c .g,.d .a .c .b,.z, .b, .a,71,[104,107,177]⟩,
  ⟨.d .z .b .f,.d .z .b .a,.z, .b, .a,53,[71,104,177]⟩,⟨.d .z .b .a,.a .b .d .b,.z, .b, .a,52,[68,71,177]⟩,⟨.a .a .c .b,.d .z .z .e,.z, .z, .e,106,[177,178]⟩,⟨.d .z .z .e,.d .z .b .d,.z, .z, .e,89,[142,177]⟩,⟨.d .z .z .e,.d .z .z .d,.z, .b, .b,71,[106,177]⟩,⟨.d .z .b .b,.d .z .z .z,.z, .b, .b,53,[70,177]⟩,
  ⟨.d .z .b .b,.d .z .b .a,.z, .b, .a,35,[68,177]⟩,⟨.d .z .b .a,.d .z .f .e,.z, .b, .a,34,[138,177]⟩,⟨.a .a .c .a,.d .z .b .a,.z, .b, .a,88,[138,175]⟩,⟨.d .z .a .e,.d .z .b .a,.z, .a, .e,87,[138,173]⟩,⟨.a .a .z .f,.d .z .a .e,.z, .b, .a,86,[137,138]⟩,⟨.a .a .a .z,.d .z .z .e,.z, .z, .e,88,[141,142]⟩,
  ⟨.d .z .z .e,.d .z .z .d,.z, .z, .d,71,[106,141]⟩,⟨.d .z .z .d,.d .z .z .z,.z, .z, .e,53,[70,141]⟩,⟨.a .b .f .d,.a .b .d .b,.z, .b, .b,52,[68,71,107,141]⟩,⟨.d .z .a .c,.d .z .b .b,.z, .a, .c,53,[68,71,141]⟩,⟨.d .z .z .e,.d .z .a .c,.z, .z, .e,35,[68,141]⟩,⟨.d .z .g .a,.d .a .c .f,.z, .a, .c,52,[69,102,141]⟩,
  ⟨.d .z .z .e,.d .z .a .c,.z, .z, .e,34,[102,141]⟩,⟨.a .a .z .g,.d .z .z .e,.z, .z, .e,70,[102,139]⟩,⟨.d .z .b .a,.d .z .z .e,.z, .z, .e,69,[102,137]⟩,⟨.a .z .f .d,.d .z .z .e,.z, .a, .c,68,[101,102]⟩,⟨.a .z .f .f,.d .z .z .d,.z, .z, .d,70,[105,106]⟩,⟨.d .z .z .d,.d .z .z .z,.z, .z, .z,53,[70,105]⟩,
  ⟨.d .z .z .z,.a .b .d .b,.z, .z, .z,35,[68,105]⟩,⟨.d .z .z .z,.d .z .b .c,.z, .z, .z,34,[66,105]⟩,⟨.a .z .f .e,.d .z .z .z,.z, .z, .z,52,[66,103]⟩,⟨.d .z .a .c,.d .z .z .z,.z, .z, .z,51,[66,101]⟩,⟨.d .z .z .z,.a .b .d .z,.z, .z, .d,33,[64,101]⟩,⟨.a .z .d .b,.d .z .z .z,.z, .a, .c,50,[65,66]⟩,
  ⟨.d .z .a .c,.d .z .c .b,.z, .a, .c,33,[28,65]⟩,⟨.d .z .a .c,.d .z .c .c,.z, .a, .c,14,[62,65]⟩,⟨.d .z .z .d,.d .z .a .c,.z, .z, .d,32,[62,101]⟩,⟨.d .z .z .d,.a .b .f .a,.z, .a, .c,31,[98,101]⟩,⟨.d .z .z .e,.a .b .f .b,.z, .z, .e,51,[100,137]⟩,⟨.d .z .z .e,.d .z .a .c,.z, .z, .e,50,[98,137]⟩,
  ⟨.d .z .z .e,.a .c .z .c,.z, .a, .c,49,[134,137]⟩,⟨.d .z .a .e,.a .c .z .d,.z, .a, .e,69,[136,173]⟩,⟨.d .z .a .e,.d .z .a .c,.z, .a, .c,68,[134,173]⟩,⟨.d .z .a .c,.a .c .b .e,.z, .a, .e,67,[170,173]⟩,⟨.d .z .a .a,.a .c .b .f,.z, .a, .a,87,[172,209]⟩,⟨.d .z .a .a,.d .z .a .e,.z, .a, .a,86,[170,209]⟩,
  ⟨.d .z .a .a,.a .c .d .g,.z, .a, .e,85,[206,209]⟩,⟨.d .z .a .g,.d .z .b .e,.z, .a, .g,105,[208,247]⟩,⟨.a .a .g .d,.d .z .a .g,.z, .a, .g,123,[208,245]⟩,⟨.d .z .a .g,.d .z .a .e,.z, .a, .e,104,[206,245]⟩,⟨.a .a .g .c,.d .z .a .e,.z, .a, .g,122,[206,243]⟩,⟨.d .a .g .e,.d .z .a .g,.z, .b, .a,121,[205,206]⟩,
  ⟨.a .a .e .a,.d .z .a .a,.z, .a, .a,104,[170,207]⟩,⟨.d .z .b .a,.d .z .a .a,.z, .a, .a,103,[170,205]⟩,⟨.a .a .b .f,.d .z .a .a,.z, .b, .a,102,[169,170]⟩,⟨.a .a .b .g,.d .z .a .c,.z, .a, .c,86,[134,171]⟩,⟨.d .z .b .a,.d .z .a .c,.z, .a, .c,85,[134,169]⟩,⟨.a .a .z .d,.d .z .a .c,.z, .b, .a,84,[133,134]⟩,
  ⟨.a .a .z .e,.d .z .z .e,.z, .z, .e,68,[98,135]⟩,⟨.d .z .b .a,.d .z .z .e,.z, .z, .e,67,[98,133]⟩,⟨.a .z .f .b,.d .z .z .e,.z, .b, .a,66,[97,98]⟩,⟨.a .z .f .c,.d .z .z .d,.z, .z, .d,50,[62,99]⟩,⟨.d .z .b .a,.d .z .z .d,.z, .z, .d,49,[62,97]⟩,⟨.d .z .z .d,.a .b .c .f,.z, .b, .a,31,[60,97]⟩,
  ⟨.a .z .d .z,.d .z .z .d,.z, .z, .d,48,[61,62]⟩,⟨.d .z .z .z,.d .z .c .f,.z, .z, .z,33,[28,101]⟩,⟨.d .z .z .z,.a .b .a .e,.z, .z, .z,14,[26,101]⟩,⟨.d .z .a .f,.d .z .z .z,.z, .z, .z,50,[26,63]⟩,⟨.d .z .z .d,.d .z .z .z,.z, .z, .z,31,[26,61]⟩,⟨.d .z .z .z,.a .b .a .d,.z, .z, .z,13,[24,61]⟩,
  ⟨.d .z .z .z,.d .z .b .g,.z, .z, .d,12,[58,61]⟩,⟨.d .z .b .a,.d .z .z .d,.z, .z, .d,30,[58,97]⟩,⟨.d .z .z .d,.a .b .e .g,.z, .a, .f,29,[94,97]⟩,⟨.d .z .z .e,.a .b .f .z,.z, .z, .e,49,[96,133]⟩
]
noncomputable def db6 : Bx8 := .n8 (.n8 (.n8 (.lf [24,61]) (.lf [51,52]) (.lf [7,42,77]) (.lf [5,40,77]) (.lf [58,97]) (.lf [96,133]) (.lf [7,40,113]) (.lf [106,217])) (.n8 (.lf [68,249]) (.lf [170,205]) (.lf [7,40,149]) (.lf [134,169]) (.lf [39,110,149]) (.lf [206,245]) (.lf [94,97]) (.lf [206,243])) (.n8 (.lf [180,217]) (.lf [60,97]) (.lf [68,71,107,141]) (.lf [66,69]) (.lf [142,179]) (.lf [208,211,247]) (.lf [71,106,177]) (.lf [25,58,61])) (.n8 (.lf [204,207,243]) (.lf [7,40,185]) (.lf [28,65,67]) (.lf [29,62,65]) (.lf [69,210,249]) (.lf [39,146,185]) (.lf [28,67,101]) (.lf [107,142,177])) (.n8 (.lf [5,40,113]) (.lf [209,210]) (.lf [5,40,149]) (.lf [107,142,217]) (.lf [23,57]) (.lf [5,40,185]) (.lf [200,203,239]) (.lf [140,143,179,213])) (.n8 (.lf [176,179,251]) (.lf [39,74,113]) (.lf [214,251]) (.lf [176,179,215,251]) (.lf [55,56]) (.lf [56,91,92]) (.lf [52,87,88]) (.lf [107,214,217])) (.n8 (.lf [143,214,217]) (.lf [143,178,217]) (.lf [107,142,179]) (.lf [36,110,145]) (.lf [72,75,145]) (.lf [69,138,177]) (.lf [36,74,111]) (.lf [36,74,109])) (.n8 (.lf [69,70,142,212,251]) (.lf [69,104,141]) (.lf [69,210,213]) (.lf [12,47,48]) (.lf [144,178,251]) (.lf [108,142,251]) (.lf [106,108,251]) (.lf [156,159,195,231]))) (.n8 (.n8 (.lf [48,51,87,121]) (.lf [112,115,151,185]) (.lf [8,43,44]) (.lf [188,191,227]) (.lf [127,160,235]) (.lf [13,50,84]) (.lf [72,75,111,145]) (.lf [184,187,223])) (.n8 (.lf [141,142,212,251]) (.lf [76,79,115,149]) (.lf [193,194,230]) (.lf [55,197,198]) (.lf [70,73,144,217]) (.lf [53,88,233]) (.lf [185,186,222]) (.lf [189,190,226])) (.n8 (.lf [70,143,145,214,217]) (.lf [4,39,40]) (.lf [201,202,238]) (.lf [70,107,142,251]) (.lf [180,183,219]) (.lf [37,73,106]) (.lf [212,215,251]) (.lf [129,164,201])) (.n8 (.lf [2,38,72]) (.lf [144,147,183,219]) (.lf [104,107,143,177]) (.lf [55,162,164,199]) (.lf [197,198,234]) (.lf [87,88,197]) (.lf [69,102,105]) (.lf [178,180,216,251])) (.n8 (.lf [91,164,201]) (.lf [213,214,250]) (.lf [55,90,165]) (.lf [105,106,142,176]) (.lf [181,182,218]) (.lf [108,111,147,181]) (.lf [142,144,180,215]) (.lf [70,107,140,177])) (.n8 (.lf [87,88,233]) (.lf [91,126,197]) (.lf [209,210,246]) (.lf [162,200,235,236]) (.lf [91,197,198]) (.lf [87,158,197]) (.lf [125,160,197]) (.lf [87,158,195])) (.n8 (.lf [91,129,162,165]) (.lf [55,93,162,165]) (.lf [98,135,205,206]) (.lf [62,135,206,241]) (.lf [58,131,202,241]) (.lf [94,131,202,239]) (.lf [58,97,168,205]) (.lf [58,167,204,241])) (.n8 (.lf [179,181,217,250]) (.lf [58,167,202,241]) (.lf [24,61,204,241]) (.lf [94,131,164,237]) (.lf [93,94,130,164]) (.lf [205,206,242]) (.lf [62,99,170,205]) (.lf [24,61,168,205]))) (.n8 (.n8 (.lf [26,63,170,205]) (.lf [94,131,166,203]) (.lf [164,167,203,239]) (.lf [93,94,164,237]) (.lf [172,175,211,247]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok5 : eqOptBx (runSteps 6 fl0 axBx db5 steps5) db6 = true := by decide +kernel

noncomputable def steps6 : List St := [
  ⟨.d .z .z .e,.d .z .a .f,.z, .a, .f,48,[94,133]⟩,⟨.d .z .a .f,.a .c .z .a,.z, .b, .b,47,[130,133]⟩,⟨.d .z .a .c,.a .c .z .b,.z, .a, .c,67,[132,169]⟩,⟨.d .z .a .c,.d .z .b .b,.z, .b, .b,66,[130,169]⟩,⟨.d .z .b .b,.a .c .b .c,.z, .b, .c,65,[166,169]⟩,⟨.d .z .a .a,.a .c .b .d,.z, .a, .a,85,[168,205]⟩,
  ⟨.d .z .a .a,.d .z .b .c,.z, .b, .c,84,[166,205]⟩,⟨.d .z .b .c,.a .c .d .e,.z, .b, .d,83,[202,205]⟩,⟨.d .z .a .g,.d .z .c .z,.z, .a, .g,103,[204,243]⟩,⟨.a .a .g .b,.d .z .a .g,.z, .a, .g,121,[204,241]⟩,⟨.d .z .a .g,.d .z .b .d,.z, .b, .d,102,[202,241]⟩,⟨.a .a .g .a,.d .z .b .d,.z, .b, .e,120,[202,239]⟩,
  ⟨.d .a .b .b,.d .z .b .e,.z, .b, .f,119,[201,202]⟩,⟨.a .a .d .g,.d .z .b .c,.z, .b, .c,102,[166,203]⟩,⟨.d .z .b .f,.d .z .b .c,.z, .b, .c,101,[166,201]⟩,⟨.d .z .b .c,.a .c .b .b,.z, .b, .f,83,[164,201]⟩,⟨.d .z .b .e,.d .z .d .f,.z, .b, .e,101,[200,239]⟩,⟨.a .a .g .z,.d .z .b .e,.z, .b, .g,119,[200,237]⟩,
  ⟨.d .z .b .g,.d .z .b .f,.z, .b, .g,100,[164,237]⟩,⟨.a .a .b .d,.d .z .b .c,.z, .b, .c,100,[165,166]⟩,⟨.a .a .b .e,.d .z .b .b,.z, .b, .b,84,[130,167]⟩,⟨.d .z .b .c,.d .z .b .b,.z, .b, .b,83,[130,165]⟩,⟨.d .z .b .b,.a .c .z .z,.z, .b, .c,65,[128,165]⟩,⟨.d .z .b .g,.d .z .b .c,.z, .b, .g,82,[128,237]⟩,
  ⟨.a .a .z .b,.d .z .b .b,.z, .b, .b,82,[129,130]⟩,⟨.a .a .z .c,.d .z .a .f,.z, .a, .f,66,[94,131]⟩,⟨.d .z .b .b,.d .z .a .f,.z, .a, .f,65,[94,129]⟩,⟨.d .z .a .f,.a .b .e .f,.z, .b, .b,47,[92,129]⟩,⟨.d .z .b .g,.d .z .b .b,.z, .b, .g,64,[92,237]⟩,⟨.a .z .f .z,.d .z .a .f,.z, .a, .f,64,[93,94]⟩,
  ⟨.a .z .f .a,.d .z .z .d,.z, .z, .d,48,[58,95]⟩,⟨.d .z .a .f,.d .z .z .d,.z, .z, .d,47,[58,93]⟩,⟨.d .z .z .d,.a .b .c .d,.z, .a, .f,29,[56,93]⟩,⟨.d .z .b .g,.d .z .a .f,.z, .b, .g,46,[56,237]⟩,⟨.a .z .c .f,.d .z .z .d,.z, .z, .d,46,[57,58]⟩,⟨.d .z .z .z,.a .b .a .c,.z, .z, .z,12,[22,61]⟩,
  ⟨.a .z .c .g,.d .z .z .z,.z, .c, .z,30,[22,59]⟩,⟨.d .z .c .z,.d .z .d .d,.z, .c, .z,11,[57,59]⟩,⟨.d .z .z .d,.d .z .c .z,.z, .z, .d,29,[57]⟩,⟨.d .z .b .g,.d .z .z .d,.z, .b, .g,28,[237]⟩,⟨.a .a .f .g,.d .z .b .g,.z, .b, .g,118,[198,235]⟩,⟨.a .a .f .f,.d .z .b .g,.z, .c, .z,117,[198,233]⟩,
  ⟨.d .z .b .f,.d .z .b .c,.z, .c, .b,82,[128,201]⟩,⟨.d .z .c .b,.d .z .b .b,.z, .c, .b,64,[92,201]⟩,⟨.d .z .c .b,.d .z .a .f,.z, .c, .b,46,[56,201]⟩,⟨.d .z .c .b,.d .z .z .d,.z, .c, .b,28,[201]⟩,⟨.a .a .d .e,.d .z .c .b,.z, .c, .b,100,[162,199]⟩,⟨.d .z .c .z,.d .z .c .b,.z, .c, .z,99,[162,233]⟩,
  ⟨.d .z .e .e,.d .z .a .f,.z, .c, .c,46,[56,91]⟩,⟨.d .z .c .c,.d .z .z .d,.z, .c, .c,28,[91]⟩,⟨.a .a .z .a,.d .z .c .c,.z, .c, .f,45,[127,128]⟩,⟨.d .z .b .b,.d .z .a .f,.z, .c, .g,46,[56,129]⟩,⟨.d .z .c .g,.d .z .z .d,.z, .c, .g,28,[129]⟩,⟨.d .z .c .f,.d .z .c .g,.z, .c, .f,64,[127]⟩,
  ⟨.a .a .b .c,.d .z .c .f,.z, .c, .g,63,[163,164]⟩,⟨.d .z .b .c,.d .z .b .b,.z, .d, .a,64,[92,165]⟩,⟨.d .z .d .a,.d .z .a .f,.z, .d, .a,46,[56,165]⟩,⟨.d .z .d .a,.d .z .z .d,.z, .d, .a,28,[165]⟩,⟨.d .z .c .g,.d .z .d .a,.z, .c, .g,82,[163]⟩,⟨.d .z .c .z,.d .z .c .g,.z, .c, .z,81,[233]⟩,
  ⟨.a .a .f .e,.d .z .c .z,.z, .c, .z,116,[194,231]⟩,⟨.a .a .f .d,.d .z .c .z,.z, .d, .a,115,[194,229]⟩,⟨.d .a .c .d,.d .z .b .g,.z, .b, .g,117,[197,198]⟩,⟨.d .z .b .g,.d .z .c .b,.z, .b, .g,99,[162,197]⟩,⟨.d .z .b .g,.d .z .c .g,.z, .c, .b,81,[197]⟩,⟨.a .a .d .c,.d .z .c .b,.z, .c, .b,98,[158,195]⟩,
  ⟨.d .z .d .a,.d .z .c .b,.z, .d, .a,97,[158,229]⟩,⟨.a .a .b .b,.d .z .b .g,.z, .b, .g,98,[161,162]⟩,⟨.d .z .b .g,.d .z .c .g,.z, .b, .g,81,[161]⟩,⟨.a .a .b .a,.d .z .b .g,.z, .c, .g,80,[122,159]⟩,⟨.d .z .d .a,.d .z .c .g,.z, .d, .a,79,[122,229]⟩,⟨.a .a .z .z,.d .z .b .g,.z, .b, .g,80,[125,126]⟩,
  ⟨.d .z .b .g,.d .z .c .f,.z, .b, .g,63,[125]⟩,⟨.a .z .g .g,.d .z .b .g,.z, .c, .f,62,[86,123]⟩,⟨.d .z .d .a,.d .z .c .f,.z, .d, .a,61,[86,229]⟩,⟨.a .z .e .f,.d .z .b .g,.z, .b, .g,62,[89,90]⟩,⟨.d .z .b .g,.d .z .c .c,.z, .b, .g,45,[89]⟩,⟨.a .z .c .d,.d .z .b .g,.z, .c, .c,44,[53,54]⟩,
  ⟨.d .z .e .d,.d .z .z .d,.z, .z, .d,28,[55]⟩,⟨.d .z .c .c,.d .z .z .d,.z, .z, .d,27,[53]⟩,⟨.d .z .e .f,.d .z .z .d,.z, .c, .c,26,[87,88]⟩,⟨.d .z .c .c,.d .z .b .g,.z, .b, .g,44,[87]⟩,⟨.d .z .d .a,.d .z .b .g,.z, .c, .c,43,[229]⟩,⟨.a .a .f .c,.d .z .c .c,.z, .c, .c,114,[190,227]⟩,
  ⟨.a .a .f .b,.d .z .c .c,.z, .d, .a,113,[190,225]⟩,⟨.d .a .a .b,.d .z .c .z,.z, .c, .z,115,[193,194]⟩,⟨.d .z .c .z,.d .z .c .b,.z, .c, .z,97,[158,193]⟩,⟨.d .z .c .z,.d .z .c .g,.z, .c, .b,79,[122,193]⟩,⟨.d .z .c .b,.d .z .c .f,.z, .c, .b,61,[86,193]⟩,⟨.d .z .c .b,.d .z .b .g,.z, .c, .b,43,[193]⟩,
  ⟨.a .a .d .a,.d .z .c .b,.z, .c, .b,96,[154,191]⟩,⟨.d .z .d .a,.d .z .c .b,.z, .d, .a,95,[154,225]⟩,⟨.a .a .b .z,.d .z .c .z,.z, .c, .z,96,[157,158]⟩,⟨.d .z .c .z,.d .z .c .g,.z, .c, .z,79,[122,157]⟩,⟨.d .z .c .z,.d .z .c .f,.z, .c, .g,61,[86,157]⟩,⟨.d .z .c .g,.d .z .b .g,.z, .c, .g,43,[157]⟩,
  ⟨.a .a .a .g,.d .z .c .g,.z, .c, .g,78,[118,155]⟩,⟨.d .z .d .a,.d .z .c .g,.z, .d, .a,77,[118,225]⟩,⟨.a .z .g .f,.d .z .c .z,.z, .c, .z,78,[121,122]⟩,⟨.d .z .c .z,.d .z .c .f,.z, .c, .z,61,[86,121]⟩,⟨.d .z .c .z,.d .z .b .g,.z, .c, .f,43,[121]⟩,⟨.a .z .g .e,.d .z .c .f,.z, .c, .f,60,[82,119]⟩,
  ⟨.d .z .d .a,.d .z .c .f,.z, .d, .a,59,[82,225]⟩,⟨.a .z .e .d,.d .z .c .z,.z, .c, .z,60,[85,86]⟩,⟨.d .z .c .z,.d .z .b .g,.z, .b, .g,43,[85]⟩,⟨.a .z .e .c,.d .z .b .g,.z, .c, .z,42,[46,83]⟩,⟨.d .z .d .a,.d .z .c .z,.z, .d, .a,41,[46,225]⟩,⟨.d .a .z .e,.d .z .b .g,.z, .d, .f,42,[13,50]⟩,
  ⟨.d .z .z .a,.d .z .z .d,.z, .z, .a,26,[51]⟩,⟨.d .z .d .f,.d .z .z .a,.z, .z, .d,25,[13]⟩,⟨.d .z .g .c,.d .z .z .d,.z, .d, .f,6,[47,48]⟩,⟨.a .z .c .b,.d .z .b .g,.z, .b, .g,42,[49,50]⟩,⟨.d .z .b .g,.d .z .z .a,.z, .z, .a,25,[49]⟩,⟨.d .z .d .f,.d .z .z .a,.z, .z, .a,24,[47]⟩,
  ⟨.d .z .d .a,.d .z .z .a,.z, .b, .g,23,[225]⟩,⟨.a .a .f .a,.d .z .b .g,.z, .b, .g,112,[186,223]⟩,⟨.d .a .a .f,.d .z .b .g,.z, .b, .g,111,[185,186]⟩,⟨.d .a .a .g,.d .z .c .c,.z, .c, .c,113,[189,190]⟩,⟨.d .z .c .c,.d .z .c .b,.z, .c, .b,95,[154,189]⟩,⟨.d .z .c .b,.d .z .c .g,.z, .c, .c,77,[118,189]⟩,
  ⟨.d .z .c .c,.d .z .c .f,.z, .c, .c,59,[82,189]⟩,⟨.d .z .c .c,.d .z .c .z,.z, .c, .c,41,[46,189]⟩,⟨.d .z .c .c,.d .z .z .a,.z, .c, .c,23,[189]⟩,⟨.a .a .c .g,.d .z .c .c,.z, .c, .c,94,[150,187]⟩,⟨.d .z .b .g,.d .z .c .c,.z, .b, .g,93,[150,185]⟩,⟨.a .a .a .f,.d .z .c .b,.z, .c, .b,94,[153,154]⟩,
  ⟨.d .z .c .b,.d .z .c .g,.z, .c, .b,77,[118,153]⟩,⟨.d .z .c .b,.d .z .c .f,.z, .c, .c,59,[82,153]⟩,⟨.d .z .c .c,.d .z .c .z,.z, .c, .c,41,[46,153]⟩,⟨.d .z .c .c,.d .z .z .a,.z, .c, .c,23,[153]⟩,⟨.a .a .a .e,.d .z .c .c,.z, .c, .c,76,[114,151]⟩,⟨.d .z .b .g,.d .z .c .c,.z, .c, .g,75,[114,185]⟩,
  ⟨.a .z .g .d,.d .z .c .b,.z, .c, .b,76,[117,118]⟩,⟨.d .z .c .b,.d .z .c .f,.z, .c, .b,59,[82,117]⟩,⟨.d .z .c .b,.d .z .c .z,.z, .c, .f,41,[46,117]⟩,⟨.d .z .c .f,.d .z .z .a,.z, .c, .f,23,[117]⟩,⟨.a .z .g .c,.d .z .c .f,.z, .c, .f,58,[78,115]⟩,⟨.d .z .c .g,.d .z .c .f,.z, .c, .g,57,[78,185]⟩,
  ⟨.a .z .e .b,.d .z .c .b,.z, .c, .b,58,[81,82]⟩,⟨.d .z .c .b,.d .z .c .z,.z, .c, .z,41,[46,81]⟩,⟨.d .z .c .z,.d .z .z .a,.z, .c, .b,23,[81]⟩,⟨.a .z .e .a,.d .z .c .b,.z, .c, .b,40,[42,79]⟩,⟨.d .z .c .g,.d .z .c .b,.z, .c, .g,39,[42,185]⟩,⟨.a .z .c .z,.d .z .c .z,.z, .c, .z,40,[45,46]⟩,
  ⟨.d .z .c .z,.d .z .z .a,.z, .z, .a,23,[45]⟩,⟨.a .z .b .g,.d .z .z .a,.z, .c, .z,22,[6,43]⟩,⟨.d .z .c .g,.d .z .c .z,.z, .c, .g,21,[6,185]⟩,⟨.d .z .c .a,.a .b .z .b,.z, .c, .a,20,[4,7,185]⟩,⟨.d .z .c .g,.d .z .c .a,.z, .c, .a,3,[4,185]⟩,⟨.a .b .z .a,.a .b .b .c,.z, .c, .g,1,[5,38,41]⟩,
  ⟨.d .z .d .e,.d .z .c .g,.z, .d, .a,20,[5,38,185]⟩,⟨.d .z .d .a,.d .z .c .e,.z, .c, .e,19,[5,146,185]⟩,⟨.d .z .c .a,.d .z .c .e,.z, .c, .a,2,[146,185]⟩,⟨.a .a .c .e,.d .z .c .a,.z, .c, .a,92,[146,183]⟩,⟨.d .z .b .e,.d .z .b .f,.z, .b, .e,100,[164,239]⟩,⟨.d .z .b .e,.d .z .b .c,.z, .b, .c,82,[128,239]⟩,
  ⟨.d .z .b .c,.d .z .b .b,.z, .b, .b,64,[92,239]⟩,⟨.d .z .b .b,.d .z .a .f,.z, .a, .f,46,[56,239]⟩,⟨.d .z .a .f,.d .z .d .d,.z, .a, .f,28,[23,239]⟩,⟨.d .z .z .z,.d .z .a .f,.z, .z, .z,11,[61,239]⟩,⟨.d .z .a .g,.d .z .a .a,.z, .a, .a,102,[168,241]⟩,⟨.d .z .a .a,.d .z .a .c,.z, .a, .a,84,[132,241]⟩,
  ⟨.d .z .a .a,.d .z .z .e,.z, .z, .e,66,[96,241]⟩,⟨.d .z .z .e,.d .z .b .a,.z, .z, .e,48,[60,241]⟩,⟨.d .z .z .e,.d .z .z .z,.z, .z, .z,30,[239,241]⟩,⟨.d .z .b .d,.a .c .f .g,.z, .z, .e,101,[238,241]⟩,⟨.d .z .z .e,.d .z .z .z,.z, .z, .z,119,[241]⟩,⟨.a .c .g .z,.d .z .z .z,.z, .z, .z,120,[243]⟩,
  ⟨.d .z .a .e,.a .c .g .a,.z, .z, .e,103,[242,245]⟩,⟨.d .z .z .e,.d .z .z .z,.z, .z, .z,121,[245]⟩,⟨.a .c .g .b,.d .z .z .z,.z, .z, .z,122,[247]⟩,⟨.d .z .c .d,.a .c .g .c,.z, .z, .e,105,[69,246,249]⟩,⟨.d .z .a .z,.d .z .z .e,.z, .z, .e,34,[246,249]⟩,⟨.d .z .z .e,.d .z .z .z,.z, .z, .z,123,[249]⟩,
  ⟨.a .c .g .d,.d .z .z .z,.z, .z, .z,124,[251]⟩,⟨.d .z .b .z,.d .a .g .z,.z, .z, .e,90,[179,217,250]⟩,⟨.d .z .f .a,.d .z .z .e,.z, .z, .e,89,[143,217,250]⟩,⟨.d .z .d .c,.d .z .z .e,.z, .z, .e,71,[107,217,250]⟩,⟨.d .z .z .g,.d .z .z .e,.z, .z, .e,53,[217,250]⟩,⟨.d .z .z .e,.d .z .z .z,.z, .z, .z,125,[217]⟩,
  ⟨.a .a .c .d,.d .z .z .z,.z, .z, .z,108,[181,182]⟩,⟨.d .z .z .z,.d .z .c .a,.z, .z, .z,91,[146,181]⟩,⟨.a .a .a .b,.d .z .z .z,.z, .z, .z,90,[145,146]⟩,⟨.a .a .a .d,.d .z .b .g,.z, .z, .e,92,[149,150]⟩,⟨.d .z .z .e,.d .z .c .c,.z, .z, .e,75,[114,149]⟩,⟨.d .z .z .e,.d .z .c .f,.z, .z, .g,57,[78,149]⟩,
  ⟨.d .z .z .g,.d .z .c .b,.z, .z, .g,39,[42,149]⟩,⟨.d .z .z .g,.d .z .c .z,.z, .z, .g,21,[6,149]⟩,⟨.d .z .a .b,.a .b .z .b,.z, .a, .z,20,[4,7,149]⟩,⟨.d .z .z .g,.d .z .a .z,.z, .z, .g,3,[4,149]⟩,⟨.d .z .d .b,.d .z .c .g,.z, .a, .z,20,[5,38,149]⟩,⟨.d .z .a .z,.d .z .a .d,.z, .a, .z,19,[5,110,149]⟩,
  ⟨.d .z .z .g,.d .z .a .z,.z, .z, .g,2,[110,149]⟩,⟨.a .a .a .c,.d .z .z .g,.z, .z, .g,74,[110,147]⟩,⟨.d .z .z .z,.d .z .z .g,.z, .z, .z,73,[110,145]⟩,⟨.a .z .g .z,.d .z .z .z,.z, .z, .z,72,[109,110]⟩,⟨.a .z .g .b,.d .z .z .e,.z, .z, .e,74,[113,114]⟩,⟨.d .z .z .e,.d .z .c .f,.z, .z, .e,57,[78,113]⟩,
  ⟨.d .z .z .e,.d .z .c .b,.z, .z, .g,39,[42,113]⟩,⟨.d .z .z .g,.d .z .c .z,.z, .z, .g,21,[6,113]⟩,⟨.d .z .z .f,.a .b .z .b,.z, .z, .f,20,[4,7,113]⟩,⟨.d .z .z .g,.d .z .z .f,.z, .z, .f,3,[4,113]⟩,⟨.d .z .d .z,.d .z .c .g,.z, .z, .g,20,[5,38,113]⟩,⟨.d .z .z .g,.d .z .e .a,.z, .z, .g,19,[5,74,113]⟩,
  ⟨.d .z .z .f,.d .z .z .g,.z, .z, .f,2,[74,113]⟩,⟨.a .z .g .a,.d .z .z .f,.z, .z, .f,56,[74,111]⟩,⟨.d .z .z .z,.d .z .z .f,.z, .z, .z,55,[74,109]⟩,⟨.a .z .d .f,.d .z .z .z,.z, .z, .z,54,[73,74]⟩,⟨.a .z .e .z,.d .z .z .e,.z, .z, .e,56,[77,78]⟩,⟨.d .z .z .e,.d .z .c .b,.z, .z, .e,39,[42,77]⟩,
  ⟨.d .z .z .e,.d .z .c .z,.z, .z, .f,21,[6,77]⟩,⟨.a .b .b .d,.a .b .z .b,.z, .z, .g,20,[4,7,43,77]⟩,⟨.d .z .z .b,.d .z .z .g,.z, .z, .b,21,[4,7,77]⟩,⟨.d .z .z .f,.d .z .z .b,.z, .z, .b,3,[4,77]⟩,⟨.d .z .z .c,.d .z .c .g,.z, .z, .c,20,[5,38,77]⟩,⟨.d .z .z .b,.d .z .z .c,.z, .z, .b,2,[38,77]⟩,
  ⟨.a .z .d .g,.d .z .z .b,.z, .z, .b,38,[38,75]⟩,⟨.d .z .z .z,.d .z .z .b,.z, .z, .z,37,[38,73]⟩,⟨.d .a .c .z,.d .z .z .z,.z, .z, .z,36,[2,38]⟩,⟨.d .z .z .z,.a .z .b .e,.z, .z, .z,19,[2,40]⟩,⟨.a .z .b .f,.d .z .z .e,.z, .z, .b,38,[41,42]⟩,⟨.d .z .z .b,.d .z .c .z,.z, .z, .b,21,[6,41]⟩,
  ⟨.d .z .z .b,.a .b .z .b,.z, .z, .c,3,[4,41]⟩,⟨.d .z .z .c,.a .b .z .a,.z, .z, .c,2,[2,41]⟩,⟨.d .z .z .z,.d .z .z .c,.z, .z, .z,20,[2]⟩,⟨.d .z .z .z,.a .z .z .c,.z, .z, .z,1,[4]⟩,⟨.a .z .z .d,.d .z .z .b,.z, .z, .b,20,[5,6]⟩,⟨.d .z .z .z,.d .z .z .b,.z, .z, .z,2,[6]⟩,
  ⟨.d .z .z .z,.a .z .z .e,.z, .z, .z,3,[8]⟩,⟨.a .z .z .g,.d .z .z .d,.z, .z, .b,6,[11]⟩,⟨.a .z .z .f,.d .z .z .b,.z, .z, .b,5,[9,44]⟩,⟨.d .z .z .z,.d .z .z .b,.z, .z, .z,4,[44]⟩,⟨.d .z .z .z,.d .z .z .a,.z, .z, .z,22,[]⟩
]
theorem ok6 : chkFinal 6 fl0 .z .z .z axBx db6 steps6 = true := by decide +kernel

theorem main_der {R : Finset (Nat × Bool) → Prop}
    (hF : ∀ D ∈ (clsN (ringN 7 18) 0 9).map fin, R D)
    (hRes : ∀ (C1 C2 : Finset (Nat × Bool)) (x : Nat), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : Nat, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 6 →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) : R ∅ := by
  have hax : Bx8Leaf R 3 axBx := chkAx8_sound 7 18 0 9 hF 3 axBx 0 64 ax_ok
  have hs : R (fin [0]) := axAt_sound 7 18 0 9 hF 0
  have hdb0 : Bx8Leaf R 3 db0 := mk8_inv 3 [0] hs
  have hdb1 : Bx8Leaf R 3 db1 := runSteps_inv hRes hax steps0 db0 db1 hdb0 (eqOptBx_eq _ _ ok0)
  have hdb2 : Bx8Leaf R 3 db2 := runSteps_inv hRes hax steps1 db1 db2 hdb1 (eqOptBx_eq _ _ ok1)
  have hdb3 : Bx8Leaf R 3 db3 := runSteps_inv hRes hax steps2 db2 db3 hdb2 (eqOptBx_eq _ _ ok2)
  have hdb4 : Bx8Leaf R 3 db4 := runSteps_inv hRes hax steps3 db3 db4 hdb3 (eqOptBx_eq _ _ ok3)
  have hdb5 : Bx8Leaf R 3 db5 := runSteps_inv hRes hax steps4 db4 db5 hdb4 (eqOptBx_eq _ _ ok4)
  have hdb6 : Bx8Leaf R 3 db6 := runSteps_inv hRes hax steps5 db5 db6 hdb5 (eqOptBx_eq _ _ ok5)
  exact chkFinal_sound hRes hax hdb6 ok6

end PEqualNP.Outside.L_lib_28578

theorem PEqualNP.Outside.L_lib_28578 : (
¬ (let Der : List (Finset (ℕ × Bool)) → ℕ → Finset (ℕ × Bool) → Prop := fun F w C =>
  ∀ R : Finset (ℕ × Bool) → Prop, (∀ D ∈ F, R D) →
    (∀ (C1 C2 : Finset (ℕ × Bool)) (x : ℕ), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : ℕ, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) →
    R C
let Cls : List (List ℕ) → ℕ → ℕ → List (Finset (ℕ × Bool)) := fun N s t =>
  ([{(s, true)}, {(t, false)}] : List (Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, false) ((N.getD w []).toFinset.image (fun y => (y, true))) : Finset (ℕ × Bool))) ++
  (List.range N.length).map (fun w => (insert (w, true) ((N.getD w []).toFinset.image (fun y => (y, false))) : Finset (ℕ × Bool)))
let Ring : ℕ → ℕ → List (List ℕ) := fun k m =>
  (List.range (k * m)).map (fun v =>
    ((v / m) * m + (v % m + 1) % m) ::
      ((if (v % m) % 2 = 0 ∧ v / m + 1 < k then [v + m] else ([] : List ℕ)) ++
       (if (v % m) % 2 = 1 ∧ 1 ≤ v / m then [v - m] else ([] : List ℕ))))
¬ Der (Cls (Ring 7 18) 0 9) 6 ∅)
) := by
  intro hNot
  apply hNot
  intro R hF hRes
  have hF' : ∀ D ∈ (PEqualNP.Outside.L_lib_28578.clsN (PEqualNP.Outside.L_lib_28578.ringN 7 18) 0 9).map PEqualNP.Outside.L_lib_28578.fin, R D := by
    rw [PEqualNP.Outside.L_lib_28578.clsN_eq]; exact hF
  exact PEqualNP.Outside.L_lib_28578.main_der hF' hRes
