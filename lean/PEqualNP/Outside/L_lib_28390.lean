import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

namespace PEqualNP.Outside.L_lib_28390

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
  | d : O8 → O8 → Ptr

def getCl (ax db : Bx8) : Ptr → List Nat
  | .a i j k => rd3 ax i j k
  | .d i j => rd2 db i j

theorem getCl_inv {R : Finset (Nat × Bool) → Prop} (ax db : Bx8) (p : Ptr)
    (hax : Bx8Leaf R 3 ax) (hdb : Bx8Leaf R 2 db) : R (fin (getCl ax db p)) := by
  cases p with
  | a i j k => exact rd3_inv ax i j k hax
  | d i j => exact rd2_inv db i j hdb

structure St where
  r1 : Ptr
  r2 : Ptr
  d1 : O8
  d2 : O8
  x : Nat
  r : List Nat

def runSteps (w : Nat) (fl : Fl) (ax : Bx8) : Bx8 → List St → Option Bx8
  | db, [] => some db
  | db, st :: ss =>
    match chkS w fl (getCl ax db st.r1) (getCl ax db st.r2) st.x st.r with
    | true => runSteps w fl ax (wr2 db st.d1 st.d2 st.r) ss
    | false => none

theorem runSteps_inv {R : Finset (Nat × Bool) → Prop} {w : Nat} {fl : Fl} {ax : Bx8}
    (hRes : ∀ (C1 C2 : Finset (Nat × Bool)) (x : Nat), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : Nat, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    (hax : Bx8Leaf R 3 ax) :
    ∀ ss db db', Bx8Leaf R 2 db → runSteps w fl ax db ss = some db' → Bx8Leaf R 2 db'
  | [], db, db', hdb, h => by unfold runSteps at h; injection h with h; subst h; exact hdb
  | st :: ss, db, db', hdb, h => by
    unfold runSteps at h
    cases hc : chkS w fl (getCl ax db st.r1) (getCl ax db st.r2) st.x st.r
    · rw [hc] at h; cases h
    · rw [hc] at h
      have hr : R (fin st.r) :=
        chkS_sound hRes st.x st.r (getCl_inv ax db st.r1 hax hdb) (getCl_inv ax db st.r2 hax hdb) hc
      exact runSteps_inv hRes hax ss (wr2 db st.d1 st.d2 st.r) db' (wr2_inv db st.d1 st.d2 st.r hdb hr) h

def eqOptBx : Option Bx8 → Bx8 → Bool
  | some a, b => eqBx8 a b
  | none, _ => false

theorem eqOptBx_eq : ∀ o b, eqOptBx o b = true → o = some b
  | some a, b, h => congrArg some (eqBx8_eq a b h)
  | none, _, h => by cases h

def chkFinal (w : Nat) (fl : Fl) (f1 f2 : O8) (ax db : Bx8) (ss : List St) : Bool :=
  match runSteps w fl ax db ss with
  | some db' => eqL (rd2 db' f1 f2) []
  | none => false

theorem chkFinal_sound {R : Finset (Nat × Bool) → Prop} {w : Nat} {fl : Fl} {f1 f2 : O8} {ax db : Bx8} {ss : List St}
    (hRes : ∀ (C1 C2 : Finset (Nat × Bool)) (x : Nat), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : Nat, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ w →
      R (C1.erase (x, true) ∪ C2.erase (x, false)))
    (hax : Bx8Leaf R 3 ax) (hdb : Bx8Leaf R 2 db)
    (hok : chkFinal w fl f1 f2 ax db ss = true) : R ∅ := by
  unfold chkFinal at hok
  cases hr : runSteps w fl ax db ss with
  | none => rw [hr] at hok; cases hok
  | some db' =>
    rw [hr] at hok
    have hinv := runSteps_inv hRes hax ss db db' hdb hr
    have hempty := eqL_eq (rd2 db' f1 f2) [] hok
    have hR := rd2_inv db' f1 f2 hinv
    rw [hempty] at hR
    exact hR

noncomputable def fl0 : Fl := flN 12
noncomputable def axBx : Bx8 := .n8 (.n8 (.n8 (.lf [0]) (.lf [3]) (.lf [1,2,28]) (.lf [3,4]) (.lf [5,6,32]) (.lf [7,8]) (.lf [9,10,36]) (.lf [11,12])) (.n8 (.lf [13,14,40]) (.lf [15,16]) (.lf [17,18,44]) (.lf [19,20]) (.lf [21,22,48]) (.lf [23,24]) (.lf [25,26,52]) (.lf [0,27])) (.n8 (.lf [29,30,56]) (.lf [2,31,32]) (.lf [33,34,60]) (.lf [6,35,36]) (.lf [37,38,64]) (.lf [10,39,40]) (.lf [41,42,68]) (.lf [14,43,44])) (.n8 (.lf [45,46,72]) (.lf [18,47,48]) (.lf [49,50,76]) (.lf [22,51,52]) (.lf [53,54,80]) (.lf [26,28,55]) (.lf [57,58,84]) (.lf [30,59,60])) (.n8 (.lf [61,62,88]) (.lf [34,63,64]) (.lf [65,66,92]) (.lf [38,67,68]) (.lf [69,70,96]) (.lf [42,71,72]) (.lf [73,74,100]) (.lf [46,75,76])) (.n8 (.lf [77,78,104]) (.lf [50,79,80]) (.lf [81,82,108]) (.lf [54,56,83]) (.lf [85,86,112]) (.lf [58,87,88]) (.lf [89,90,116]) (.lf [62,91,92])) (.n8 (.lf [93,94,120]) (.lf [66,95,96]) (.lf [97,98,124]) (.lf [70,99,100]) (.lf [101,102,128]) (.lf [74,103,104]) (.lf [105,106,132]) (.lf [78,107,108])) (.n8 (.lf [109,110,136]) (.lf [82,84,111]) (.lf [113,114]) (.lf [86,115,116]) (.lf [117,118]) (.lf [90,119,120]) (.lf [121,122]) (.lf [94,123,124]))) (.n8 (.n8 (.lf [125,126]) (.lf [98,127,128]) (.lf [129,130]) (.lf [102,131,132]) (.lf [133,134]) (.lf [106,135,136]) (.lf [137,138]) (.lf [110,112,139])) (.n8 (.lf [0,3,29]) (.lf [2,5]) (.lf [4,7,33]) (.lf [6,9]) (.lf [8,11,37]) (.lf [10,13]) (.lf [12,15,41]) (.lf [14,17])) (.n8 (.lf [16,19,45]) (.lf [18,21]) (.lf [20,23,49]) (.lf [22,25]) (.lf [24,27,53]) (.lf [1,26]) (.lf [28,31,57]) (.lf [3,30,33])) (.n8 (.lf [32,35,61]) (.lf [7,34,37]) (.lf [36,39,65]) (.lf [11,38,41]) (.lf [40,43,69]) (.lf [15,42,45]) (.lf [44,47,73]) (.lf [19,46,49])) (.n8 (.lf [48,51,77]) (.lf [23,50,53]) (.lf [52,55,81]) (.lf [27,29,54]) (.lf [56,59,85]) (.lf [31,58,61]) (.lf [60,63,89]) (.lf [35,62,65])) (.n8 (.lf [64,67,93]) (.lf [39,66,69]) (.lf [68,71,97]) (.lf [43,70,73]) (.lf [72,75,101]) (.lf [47,74,77]) (.lf [76,79,105]) (.lf [51,78,81])) (.n8 (.lf [80,83,109]) (.lf [55,57,82]) (.lf [84,87,113]) (.lf [59,86,89]) (.lf [88,91,117]) (.lf [63,90,93]) (.lf [92,95,121]) (.lf [67,94,97])) (.n8 (.lf [96,99,125]) (.lf [71,98,101]) (.lf [100,103,129]) (.lf [75,102,105]) (.lf [104,107,133]) (.lf [79,106,109]) (.lf [108,111,137]) (.lf [83,85,110]))) (.n8 (.n8 (.lf [112,115]) (.lf [87,114,117]) (.lf [116,119]) (.lf [91,118,121]) (.lf [120,123]) (.lf [95,122,125]) (.lf [124,127]) (.lf [99,126,129])) (.n8 (.lf [128,131]) (.lf [103,130,133]) (.lf [132,135]) (.lf [107,134,137]) (.lf [136,139]) (.lf [111,113,138]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])

theorem ax_ok : chkAx8 5 14 0 1 3 axBx 0 64 = true := by decide +kernel

noncomputable def db0 : Bx8 := mk8 2 [0]
noncomputable def steps0 : List St := [
  ⟨.a .z .z .z,.a .z .z .b,.z, .z,0,[2,28]⟩,⟨.d .z .z,.a .z .z .a,.z, .z,1,[28]⟩,⟨.d .z .z,.a .z .b .z,.z, .a,14,[30,56]⟩,⟨.d .z .a,.a .z .c .f,.z, .b,28,[30,58,84]⟩,⟨.a .z .e .d,.a .z .g .b,.z, .c,56,[85,86,114]⟩,⟨.d .z .b,.d .z .c,.z, .b,42,[30,58,86,114]⟩,
  ⟨.a .z .b .a,.a .z .z .a,.z, .c,1,[31,32]⟩,⟨.d .z .b,.d .z .c,.z, .b,15,[32,58,86,114]⟩,⟨.a .z .c .g,.d .z .c,.z, .d,15,[32,59,60]⟩,⟨.d .z .b,.d .z .d,.z, .b,29,[32,60,86,114]⟩,⟨.d .z .b,.a .z .g .c,.z, .b,57,[32,60,86,116]⟩,⟨.a .z .e .e,.d .z .d,.z, .e,29,[32,60,87,88]⟩,
  ⟨.d .z .b,.d .z .e,.z, .b,43,[32,60,88,116]⟩,⟨.d .z .b,.a .z .b .b,.z, .e,16,[34,60,88,116]⟩,⟨.d .z .e,.a .z .d .z,.z, .e,30,[34,62,88,116]⟩,⟨.d .z .e,.a .z .e .f,.z, .e,44,[34,62,90,116]⟩,⟨.d .z .e,.a .z .g .d,.z, .e,58,[34,62,90,118]⟩,⟨.d .z .e,.a .z .d .a,.z, .e,31,[34,64,90,118]⟩,
  ⟨.d .z .b,.a .a .c .z,.z, .b,30,[32,35,88,116]⟩,⟨.d .z .b,.a .z .e .f,.z, .f,44,[32,35,90,116]⟩,⟨.d .z .f,.a .z .g .d,.z, .f,58,[32,35,90,118]⟩,⟨.a .a .a .a,.a .z .z .a,.z, .g,1,[5]⟩,⟨.a .a .a .b,.d .z .g,.z, .g,2,[7,33]⟩,⟨.d .z .f,.d .z .g,.z, .f,16,[7,35,90,118]⟩,
  ⟨.a .z .b .c,.d .z .f,.a, .z,3,[35,36,90,118]⟩,⟨.d .z .e,.d .a .z,.z, .e,17,[36,64,90,118]⟩,⟨.d .z .e,.a .z .g .e,.z, .e,59,[36,64,90,120]⟩,⟨.d .z .b,.a .a .f .d,.z, .b,58,[32,35,88,91]⟩,⟨.a .a .d .f,.a .a .c .z,.a, .z,30,[32,35,63,89]⟩,⟨.d .z .b,.d .a .z,.z, .b,44,[32,35,63,91]⟩,
  ⟨.d .z .b,.d .z .g,.z, .b,16,[7,35,63,91]⟩,⟨.a .z .b .c,.d .z .b,.a, .z,3,[35,36,63,91]⟩,⟨.a .z .d .a,.d .a .z,.a, .z,17,[36,63,64,91]⟩,⟨.a .z .e .g,.d .a .z,.a, .z,31,[36,64,91,92]⟩,⟨.d .z .e,.d .a .z,.z, .e,45,[36,64,92,120]⟩,⟨.d .z .e,.a .a .c .b,.a, .z,32,[36,39,92,120]⟩,
  ⟨.a .a .a .c,.d .z .f,.z, .f,3,[9,35,90,118]⟩,⟨.a .a .a .c,.a .a .c .a,.a, .a,3,[9,34,37]⟩,⟨.d .a .a,.d .z .f,.z, .f,17,[9,37,90,118]⟩,⟨.d .z .f,.a .z .g .e,.z, .f,59,[9,37,90,120]⟩,⟨.a .a .a .c,.d .z .b,.z, .b,3,[9,35,63,91]⟩,⟨.d .a .a,.d .z .b,.z, .b,17,[9,37,63,91]⟩,
  ⟨.a .z .e .g,.d .z .b,.a, .b,31,[9,37,91,92]⟩,⟨.d .z .f,.d .a .b,.z, .f,45,[9,37,92,120]⟩,⟨.a .a .a .d,.d .z .f,.z, .f,4,[11,37,92,120]⟩,⟨.d .a .z,.d .z .f,.z, .f,18,[11,39,92,120]⟩,⟨.d .z .f,.a .z .f .z,.a, .z,46,[11,39,94,120]⟩,⟨.d .a .z,.a .z .g .f,.a, .z,60,[11,39,94,122]⟩,
  ⟨.a .z .b .e,.d .a .z,.a, .b,5,[39,40,94,122]⟩,⟨.d .z .e,.a .z .b .d,.z, .e,18,[38,64,92,120]⟩,⟨.d .z .e,.a .z .d .b,.z, .e,32,[38,66,92,120]⟩,⟨.d .z .e,.a .z .f .z,.z, .e,46,[38,66,94,120]⟩,⟨.d .z .e,.a .z .g .f,.z, .e,60,[38,66,94,122]⟩,⟨.d .z .e,.a .z .d .c,.z, .e,33,[38,68,94,122]⟩,
  ⟨.d .z .e,.d .a .b,.z, .e,19,[40,68,94,122]⟩,⟨.d .z .e,.a .z .g .g,.z, .e,61,[40,68,94,124]⟩,⟨.d .z .f,.a .a .f .f,.z, .f,60,[11,39,92,95]⟩,⟨.a .a .f .e,.d .z .b,.z, .b,45,[9,37,63,93]⟩,⟨.d .a .a,.a .a .d .g,.a, .b,17,[9,37,62,65]⟩,⟨.d .a .b,.d .z .b,.z, .b,31,[9,37,65,93]⟩,
  ⟨.a .a .a .d,.d .z .b,.z, .b,4,[11,37,65,93]⟩,⟨.a .a .c .b,.d .z .b,.z, .b,18,[11,39,65,93]⟩,⟨.a .a .e .z,.d .z .b,.z, .b,32,[11,39,67,93]⟩,⟨.d .z .f,.d .z .b,.z, .b,46,[11,39,67,95]⟩,⟨.a .z .b .e,.d .z .b,.z, .f,5,[39,40,67,95]⟩,⟨.a .z .d .c,.d .z .f,.z, .f,19,[40,67,68,95]⟩,
  ⟨.a .z .f .a,.d .z .f,.z, .f,33,[40,68,95,96]⟩,⟨.d .z .e,.d .z .f,.z, .e,47,[40,68,96,124]⟩,⟨.d .z .e,.a .a .c .d,.z, .f,34,[40,43,96,124]⟩,⟨.a .a .a .e,.d .a .z,.a, .z,5,[13,39,94,122]⟩,⟨.a .a .a .e,.a .a .c .c,.a, .b,5,[13,38,41]⟩,⟨.d .a .b,.d .a .z,.a, .z,19,[13,41,94,122]⟩,
  ⟨.d .a .z,.a .z .g .g,.a, .z,61,[13,41,94,124]⟩,⟨.a .a .a .e,.d .z .b,.z, .b,5,[13,39,67,95]⟩,⟨.d .a .b,.d .z .b,.z, .b,19,[13,41,67,95]⟩,⟨.a .z .f .a,.d .z .b,.a, .c,33,[13,41,95,96]⟩,⟨.d .a .z,.d .a .c,.a, .z,47,[13,41,96,124]⟩,⟨.a .a .a .f,.d .a .z,.a, .z,6,[15,41,96,124]⟩,
  ⟨.d .z .f,.d .a .z,.z, .f,20,[15,43,96,124]⟩,⟨.d .z .f,.a .z .f .b,.a, .z,48,[15,43,98,124]⟩,⟨.d .a .z,.a .a .z .z,.a, .z,62,[15,43,98,126]⟩,⟨.a .z .b .g,.d .a .z,.a, .c,7,[43,44,98,126]⟩,⟨.d .z .e,.a .z .b .f,.z, .e,20,[42,68,96,124]⟩,⟨.d .z .e,.a .z .d .d,.z, .e,34,[42,70,96,124]⟩,
  ⟨.d .z .e,.a .z .f .b,.z, .e,48,[42,70,98,124]⟩,⟨.d .z .e,.a .a .z .z,.z, .e,62,[42,70,98,126]⟩,⟨.d .z .e,.a .z .d .e,.z, .e,35,[42,72,98,126]⟩,⟨.d .z .e,.d .a .c,.z, .e,21,[44,72,98,126]⟩,⟨.d .z .e,.a .a .z .a,.z, .e,63,[44,72,98,128]⟩,⟨.d .z .f,.a .a .g .z,.z, .f,62,[15,43,96,99]⟩,
  ⟨.a .a .f .g,.d .z .b,.z, .b,47,[13,41,67,97]⟩,⟨.d .a .b,.a .a .e .a,.a, .c,19,[13,41,66,69]⟩,⟨.d .a .c,.d .z .b,.z, .b,33,[13,41,69,97]⟩,⟨.a .a .a .f,.d .z .b,.z, .b,6,[15,41,69,97]⟩,⟨.a .a .c .d,.d .z .b,.z, .b,20,[15,43,69,97]⟩,⟨.a .a .e .b,.d .z .b,.z, .b,34,[15,43,71,97]⟩,
  ⟨.d .z .f,.d .z .b,.z, .b,48,[15,43,71,99]⟩,⟨.a .z .b .g,.d .z .b,.z, .f,7,[43,44,71,99]⟩,⟨.a .z .d .e,.d .z .f,.z, .f,21,[44,71,72,99]⟩,⟨.a .z .f .c,.d .z .f,.z, .f,35,[44,72,99,100]⟩,⟨.d .z .e,.d .z .f,.z, .e,49,[44,72,100,128]⟩,⟨.a .z .z .z,.a .a .b .e,.z, .f,0,[26]⟩,
  ⟨.d .z .f,.a .a .d .c,.a, .c,13,[29,54]⟩,⟨.d .z .z,.d .a .c,.z, .z,14,[54]⟩,⟨.d .z .z,.a .a .d .b,.a, .c,27,[52,81]⟩,⟨.a .z .e .a,.d .a .c,.a, .d,40,[50,52,79]⟩,⟨.d .z .f,.a .a .b .d,.z, .f,13,[24,53]⟩,⟨.d .z .f,.a .a .b .c,.z, .f,12,[22,53]⟩,
  ⟨.d .z .f,.a .a .d .a,.a, .e,11,[50,53]⟩,⟨.d .a .d,.d .a .e,.a, .d,26,[50,79]⟩,⟨.d .a .d,.a .a .d .z,.a, .f,25,[48,77,79]⟩,⟨.a .z .e .z,.d .a .f,.a, .f,39,[48,77,104]⟩,⟨.a .z .e .z,.d .a .d,.a, .g,39,[50,77,104]⟩,⟨.a .z .c .b,.d .a .g,.a, .g,38,[49,50,104]⟩,
  ⟨.a .z .c .c,.d .z .f,.z, .f,26,[22,51]⟩,⟨.d .a .g,.d .z .f,.a, .g,25,[22,49,104]⟩,⟨.d .a .g,.a .a .b .b,.a, .g,11,[20,49,104]⟩,⟨.a .a .b .a,.a .a .c .g,.b, .z,9,[21,46,49]⟩,⟨.d .a .g,.d .b .z,.b, .a,10,[46,49,104]⟩,⟨.d .a .f,.d .b .a,.a, .f,24,[46,77,104]⟩,
  ⟨.a .z .d .g,.d .a .f,.a, .f,38,[46,75,104]⟩,⟨.d .a .f,.a .a .g .c,.b, .a,52,[46,75,102]⟩,⟨.d .b .a,.a .a .c .f,.b, .b,23,[44,73,75,102]⟩,⟨.a .z .d .f,.d .b .b,.b, .b,37,[44,73,100,102]⟩,⟨.d .z .e,.d .b .b,.b, .b,36,[44,100,102,128]⟩,⟨.a .a .a .g,.d .a .z,.a, .z,7,[17,43,98,126]⟩,
  ⟨.a .a .a .g,.a .a .c .e,.b, .c,7,[17,42,45]⟩,⟨.d .b .c,.d .a .z,.a, .z,21,[17,45,98,126]⟩,⟨.d .a .z,.a .a .z .a,.a, .z,63,[17,45,98,128]⟩,⟨.a .a .a .g,.d .z .b,.z, .b,7,[17,43,71,99]⟩,⟨.d .b .c,.d .z .b,.z, .b,21,[17,45,71,99]⟩,⟨.a .z .f .c,.d .z .b,.b, .d,35,[17,45,99,100]⟩,
  ⟨.d .a .z,.d .b .d,.a, .z,49,[17,45,100,128]⟩,⟨.a .z .c .z,.a .z .d .f,.b, .d,36,[45,46,74,100]⟩,⟨.d .b .d,.d .b .a,.b, .d,37,[45,46,100,102]⟩,⟨.a .z .c .a,.a .z .a .c,.b, .e,9,[20,47,48]⟩,⟨.d .b .e,.d .a .g,.b, .f,24,[20,47,104]⟩,⟨.d .a .f,.d .b .f,.b, .f,23,[20,75,104]⟩,
  ⟨.d .b .f,.a .a .g .c,.b, .f,52,[20,75,102]⟩,⟨.a .z .c .b,.d .z .f,.b, .g,25,[22,49,76]⟩,⟨.d .b .g,.a .a .b .b,.b, .g,11,[20,49,76]⟩,⟨.d .b .e,.d .b .g,.b, .e,24,[20,47,76]⟩,⟨.d .b .e,.a .a .e .e,.b, .e,38,[20,47,74]⟩,⟨.d .b .e,.d .b .f,.b, .g,37,[20,47,102]⟩,
  ⟨.d .b .g,.a .a .b .a,.b, .g,10,[18,47,102]⟩,⟨.d .b .g,.a .a .b .z,.b, .g,9,[16,45,47,102]⟩,⟨.d .b .d,.d .b .g,.b, .d,23,[16,45,100,102]⟩,⟨.d .b .d,.d .a .z,.b, .d,8,[45,100,102,128]⟩,⟨.d .b .b,.d .b .d,.b, .b,22,[100,102,128]⟩,⟨.d .b .b,.a .z .f .d,.b, .b,50,[102,128]⟩,
  ⟨.d .b .b,.a .a .z .b,.b, .b,64,[102,130]⟩,⟨.d .b .b,.a .a .z .c,.b, .b,65,[102,132]⟩,⟨.d .z .e,.a .a .c .f,.z, .e,36,[44,47,100,128]⟩,⟨.a .a .b .z,.d .a .z,.a, .z,8,[19,45,100,128]⟩,⟨.d .z .e,.d .a .z,.z, .e,22,[19,47,100,128]⟩,⟨.d .z .e,.a .a .g .b,.z, .e,64,[19,47,100,103]⟩,
  ⟨.a .a .g .a,.d .z .b,.z, .b,49,[17,45,71,101]⟩,⟨.d .b .c,.a .a .e .c,.a, .z,21,[17,45,70,73]⟩,⟨.d .a .z,.d .z .b,.z, .b,35,[17,45,73,101]⟩,⟨.a .a .b .z,.d .z .b,.z, .b,8,[19,45,73,101]⟩,⟨.a .a .c .f,.d .z .b,.z, .b,22,[19,47,73,101]⟩,⟨.a .a .e .d,.d .z .b,.z, .b,36,[19,47,75,101]⟩,
  ⟨.d .z .e,.d .z .b,.z, .b,50,[19,47,75,103]⟩,⟨.d .a .g,.a .a .b .a,.z, .e,10,[18,49,104]⟩,⟨.a .z .c .a,.d .z .e,.z, .e,24,[18,47,104]⟩,⟨.d .z .e,.d .z .b,.z, .e,9,[47,75,103,104]⟩,⟨.d .a .f,.d .z .e,.z, .e,23,[75,103,104]⟩,⟨.a .z .f .e,.d .z .e,.z, .e,37,[103,104]⟩,
  ⟨.d .b .b,.d .z .e,.z, .e,51,[104,132]⟩,⟨.d .z .e,.a .z .f .f,.a, .z,52,[106,132]⟩,⟨.d .a .z,.a .a .z .d,.a, .z,66,[106,134]⟩,⟨.d .a .z,.a .a .z .e,.a, .z,67,[106,136]⟩,⟨.d .z .e,.a .a .g .d,.z, .e,66,[104,107]⟩,⟨.a .a .b .a,.d .z .b,.z, .b,9,[21,47,75,103]⟩,
  ⟨.d .b .z,.d .z .b,.z, .b,23,[21,49,75,103]⟩,⟨.a .a .g .c,.d .z .b,.z, .b,51,[21,49,75,105]⟩,⟨.d .b .z,.a .a .e .e,.a, .f,23,[21,49,74,77]⟩,⟨.d .a .f,.d .z .b,.z, .b,37,[21,49,77,105]⟩,⟨.d .z .f,.a .a .b .b,.z, .f,11,[20,49,51]⟩,⟨.d .z .f,.d .z .b,.z, .b,10,[49,51,77,105]⟩,
  ⟨.a .a .d .z,.d .z .b,.z, .b,24,[51,77,105]⟩,⟨.d .a .d,.d .z .b,.z, .b,25,[77,79,105]⟩,⟨.a .a .e .f,.d .z .b,.z, .b,38,[79,105]⟩,⟨.d .z .e,.d .z .b,.z, .b,52,[79,107]⟩,⟨.a .z .f .g,.d .z .b,.z, .e,39,[107,108]⟩,⟨.d .a .z,.d .z .e,.z, .e,53,[108,136]⟩,
  ⟨.d .z .e,.a .z .g .z,.z, .f,54,[110,136]⟩,⟨.d .z .f,.a .a .z .f,.z, .f,68,[110,138]⟩,⟨.d .z .f,.a .a .z .g,.z, .f,69,[110,112]⟩,⟨.d .z .e,.a .a .g .f,.z, .e,68,[108,111]⟩,⟨.d .a .c,.d .a .e,.a, .z,26,[50,81]⟩,⟨.d .a .z,.a .a .e .g,.a, .z,25,[78,81]⟩,
  ⟨.d .a .z,.d .z .b,.z, .b,39,[81,107]⟩,⟨.d .a .z,.a .a .g .e,.a, .z,39,[81,106,109]⟩,⟨.d .a .z,.d .z .b,.z, .b,53,[81,109]⟩,⟨.a .a .f .z,.d .z .b,.z, .b,40,[83,109]⟩,⟨.d .z .e,.d .z .b,.z, .b,54,[83,111]⟩,⟨.a .z .g .a,.d .z .b,.z, .e,41,[84,111]⟩,
  ⟨.d .z .f,.d .z .e,.z, .e,55,[84,112]⟩,⟨.d .z .e,.a .z .e .d,.z, .f,42,[86,112]⟩,⟨.d .z .f,.a .z .g .b,.z, .f,56,[86,114]⟩,⟨.d .z .f,.a .z .g .c,.z, .f,57,[86,116]⟩,⟨.d .z .e,.a .a .f .b,.z, .e,56,[84,87]⟩,⟨.d .z .z,.a .a .f .a,.z, .z,27,[57,82]⟩,
  ⟨.d .z .z,.d .z .b,.z, .b,41,[57,111]⟩,⟨.d .z .z,.a .a .g .g,.z, .z,41,[57,85,110]⟩,⟨.d .z .z,.d .z .b,.z, .z,55,[57,85]⟩,⟨.a .a .d .d,.d .z .z,.z, .b,28,[59,85]⟩,⟨.d .z .e,.d .z .b,.z, .b,42,[59,87]⟩,⟨.a .z .e .e,.d .z .b,.z, .e,29,[87,88]⟩,
  ⟨.d .z .f,.d .z .e,.z, .e,43,[88,116]⟩,⟨.d .z .e,.a .z .e .f,.z, .f,44,[90,116]⟩,⟨.d .z .f,.a .z .g .d,.z, .f,58,[90,118]⟩,⟨.d .z .f,.a .z .g .e,.z, .f,59,[90,120]⟩,⟨.d .z .e,.a .a .f .d,.z, .e,58,[88,91]⟩,⟨.a .a .f .c,.d .z .b,.z, .b,43,[59,89]⟩,
  ⟨.a .z .c .f,.d .z .z,.z, .z,42,[57,58]⟩,⟨.d .z .a,.d .z .z,.z, .z,28,[30,58]⟩,⟨.d .z .z,.a .a .d .e,.z, .a,15,[58,61]⟩,⟨.d .z .a,.d .z .b,.z, .a,29,[61,89]⟩,⟨.a .a .d .f,.d .z .a,.z, .b,30,[63,89]⟩,⟨.d .z .e,.d .z .b,.z, .b,44,[63,91]⟩,
  ⟨.a .z .e .g,.d .z .b,.z, .e,31,[91,92]⟩,⟨.d .z .f,.d .z .e,.z, .e,45,[92,120]⟩,⟨.d .z .e,.a .z .f .z,.z, .f,46,[94,120]⟩,⟨.d .z .f,.a .z .g .f,.z, .f,60,[94,122]⟩,⟨.d .z .f,.a .z .g .g,.z, .f,61,[94,124]⟩,⟨.d .z .e,.a .a .f .f,.z, .e,60,[92,95]⟩,
  ⟨.a .a .f .e,.d .z .b,.z, .b,45,[63,93]⟩,⟨.a .z .d .z,.d .z .a,.z, .a,44,[61,62]⟩,⟨.d .z .z,.d .z .c,.z, .z,15,[32,58]⟩,⟨.d .z .z,.d .z .d,.z, .z,29,[32,60]⟩,⟨.d .z .z,.a .z .b .b,.z, .c,16,[34,60]⟩,⟨.d .z .c,.d .z .a,.z, .a,30,[34,62]⟩,
  ⟨.d .z .a,.a .a .d .g,.z, .c,17,[62,65]⟩,⟨.d .z .c,.d .z .b,.z, .b,31,[65,93]⟩,⟨.a .a .e .z,.d .z .b,.z, .c,32,[67,93]⟩,⟨.d .z .e,.d .z .c,.z, .c,46,[67,95]⟩,⟨.a .z .f .a,.d .z .c,.z, .d,33,[95,96]⟩,⟨.d .z .f,.d .z .d,.z, .d,47,[96,124]⟩,
  ⟨.d .z .d,.a .z .f .b,.z, .e,48,[98,124]⟩,⟨.d .z .e,.a .a .z .z,.z, .e,62,[98,126]⟩,⟨.d .z .e,.a .a .z .a,.z, .e,63,[98,128]⟩,⟨.d .z .d,.a .a .g .z,.z, .d,62,[96,99]⟩,⟨.a .a .f .g,.d .z .c,.z, .c,47,[67,97]⟩,⟨.a .z .d .b,.d .z .b,.z, .b,46,[65,66]⟩,
  ⟨.d .z .a,.a .z .d .a,.z, .a,31,[34,64]⟩,⟨.d .z .z,.a .a .c .z,.z, .z,30,[32,35]⟩,⟨.d .z .z,.d .z .g,.z, .z,16,[7,35]⟩,⟨.a .z .b .c,.d .z .z,.z, .f,3,[35,36]⟩,⟨.d .z .a,.d .z .f,.z, .a,17,[36,64]⟩,⟨.d .z .a,.a .z .b .d,.z, .f,18,[38,64]⟩,
  ⟨.d .z .f,.d .z .b,.z, .b,32,[38,66]⟩,⟨.d .z .b,.a .a .e .a,.z, .f,19,[66,69]⟩,⟨.d .z .f,.d .z .c,.z, .c,33,[69,97]⟩,⟨.a .a .e .b,.d .z .c,.z, .f,34,[71,97]⟩,⟨.d .z .d,.d .z .f,.z, .d,48,[71,99]⟩,⟨.a .z .f .c,.d .z .d,.z, .f,35,[99,100]⟩,
  ⟨.d .z .e,.d .z .f,.z, .e,49,[100,128]⟩,⟨.d .z .e,.a .a .g .b,.z, .e,64,[100,103]⟩,⟨.a .a .g .a,.d .z .d,.z, .d,49,[71,101]⟩,⟨.a .z .d .d,.d .z .c,.z, .c,48,[69,70]⟩,⟨.d .z .b,.a .z .d .c,.z, .b,33,[38,68]⟩,⟨.d .z .a,.a .a .c .b,.z, .a,32,[36,39]⟩,
  ⟨.a .a .a .c,.d .z .z,.z, .z,3,[9,35]⟩,⟨.d .a .a,.d .z .z,.z, .z,17,[9,37]⟩,⟨.a .a .a .d,.d .z .z,.z, .z,4,[11,37]⟩,⟨.d .z .a,.d .z .z,.z, .z,18,[11,39]⟩,⟨.a .z .b .e,.d .z .z,.z, .a,5,[39,40]⟩,⟨.d .z .b,.d .z .a,.z, .a,19,[40,68]⟩,
  ⟨.d .z .a,.a .z .b .f,.z, .b,20,[42,68]⟩,⟨.d .z .b,.d .z .c,.z, .b,34,[42,70]⟩,⟨.d .z .b,.a .a .e .c,.z, .c,21,[70,73]⟩,⟨.d .z .c,.d .z .d,.z, .c,35,[73,101]⟩,⟨.a .a .e .d,.d .z .c,.z, .d,36,[75,101]⟩,⟨.d .z .e,.d .z .d,.z, .d,50,[75,103]⟩,
  ⟨.d .b .a,.d .z .d,.z, .e,51,[46,75]⟩,⟨.a .z .d .f,.d .z .c,.z, .c,50,[73,74]⟩,⟨.d .z .c,.d .z .e,.z, .c,37,[46,73]⟩,⟨.a .z .c .z,.d .z .c,.z, .e,36,[45,46]⟩,⟨.d .b .f,.d .z .d,.z, .d,51,[20,75]⟩,⟨.d .b .e,.d .z .d,.z, .d,37,[20,47]⟩,
  ⟨.d .z .d,.a .a .b .a,.z, .d,10,[18,47]⟩,⟨.d .z .e,.d .z .d,.z, .d,23,[18,45]⟩,⟨.d .z .c,.a .a .c .f,.z, .c,23,[44,73]⟩,⟨.d .z .b,.a .z .d .e,.z, .b,35,[42,72]⟩,⟨.d .z .b,.d .z .c,.z, .b,36,[42,44]⟩,⟨.a .z .b .g,.a .z .a .a,.z, .c,7,[16,43,44]⟩,
  ⟨.d .z .b,.d .z .c,.z, .c,21,[16,44]⟩,⟨.d .z .c,.a .z .a .b,.z, .e,8,[18,44]⟩,⟨.d .z .e,.d .z .d,.z, .d,22,[18]⟩,⟨.d .z .c,.a .a .b .z,.z, .c,22,[16,19]⟩,⟨.d .z .d,.d .z .c,.z, .c,9,[16]⟩,⟨.d .z .c,.d .b .c,.z, .d,8,[42,45]⟩,
  ⟨.d .z .c,.a .a .a .g,.z, .c,8,[14]⟩,⟨.a .a .a .e,.d .z .z,.z, .z,5,[13,39]⟩,⟨.d .a .b,.d .z .z,.z, .z,19,[13,41]⟩,⟨.a .a .a .f,.d .z .z,.z, .z,6,[15,41]⟩,⟨.d .z .c,.d .z .z,.z, .z,7,[41]⟩,⟨.d .z .a,.a .a .c .d,.z, .a,34,[40,43]⟩,
  ⟨.d .z .a,.d .z .z,.z, .z,20,[43]⟩,⟨.d .z .d,.d .z .z,.z, .a,21,[45]⟩,⟨.d .z .b,.d .z .z,.z, .z,21,[44]⟩,⟨.d .z .z,.d .z .a,.z, .z,22,[]⟩
]
theorem ok0 : chkFinal 4 fl0 .z .z axBx db0 steps0 = true := by decide +kernel

theorem main_der {R : Finset (Nat × Bool) → Prop}
    (hF : ∀ D ∈ (clsN (ringN 5 14) 0 1).map fin, R D)
    (hRes : ∀ (C1 C2 : Finset (Nat × Bool)) (x : Nat), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : Nat, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 4 →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) : R ∅ := by
  have hax : Bx8Leaf R 3 axBx := chkAx8_sound 5 14 0 1 hF 3 axBx 0 64 ax_ok
  have hs : R (fin [0]) := axAt_sound 5 14 0 1 hF 0
  have hdb0 : Bx8Leaf R 2 db0 := mk8_inv 2 [0] hs
  exact chkFinal_sound hRes hax hdb0 ok0

end PEqualNP.Outside.L_lib_28390

theorem PEqualNP.Outside.L_lib_28390 : (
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
¬ Der (Cls (Ring 5 14) 0 1) 4 ∅)
) := by
  intro hNot
  apply hNot
  intro R hF hRes
  have hF' : ∀ D ∈ (PEqualNP.Outside.L_lib_28390.clsN (PEqualNP.Outside.L_lib_28390.ringN 5 14) 0 1).map PEqualNP.Outside.L_lib_28390.fin, R D := by
    rw [PEqualNP.Outside.L_lib_28390.clsN_eq]; exact hF
  exact PEqualNP.Outside.L_lib_28390.main_der hF' hRes
