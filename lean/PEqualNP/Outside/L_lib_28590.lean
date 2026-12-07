import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

namespace PEqualNP.Outside.L_lib_28590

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
noncomputable def axBx : Bx8 := .n8 (.n8 (.n8 (.lf [0]) (.lf [3]) (.lf [1,2,24]) (.lf [3,4]) (.lf [5,6,28]) (.lf [7,8]) (.lf [9,10,32]) (.lf [11,12])) (.n8 (.lf [13,14,36]) (.lf [15,16]) (.lf [17,18,40]) (.lf [19,20]) (.lf [21,22,44]) (.lf [0,23]) (.lf [25,26,48]) (.lf [2,27,28])) (.n8 (.lf [29,30,52]) (.lf [6,31,32]) (.lf [33,34,56]) (.lf [10,35,36]) (.lf [37,38,60]) (.lf [14,39,40]) (.lf [41,42,64]) (.lf [18,43,44])) (.n8 (.lf [45,46,68]) (.lf [22,24,47]) (.lf [49,50,72]) (.lf [26,51,52]) (.lf [53,54,76]) (.lf [30,55,56]) (.lf [57,58,80]) (.lf [34,59,60])) (.n8 (.lf [61,62,84]) (.lf [38,63,64]) (.lf [65,66,88]) (.lf [42,67,68]) (.lf [69,70,92]) (.lf [46,48,71]) (.lf [73,74,96]) (.lf [50,75,76])) (.n8 (.lf [77,78,100]) (.lf [54,79,80]) (.lf [81,82,104]) (.lf [58,83,84]) (.lf [85,86,108]) (.lf [62,87,88]) (.lf [89,90,112]) (.lf [66,91,92])) (.n8 (.lf [93,94,116]) (.lf [70,72,95]) (.lf [97,98,120]) (.lf [74,99,100]) (.lf [101,102,124]) (.lf [78,103,104]) (.lf [105,106,128]) (.lf [82,107,108])) (.n8 (.lf [109,110,132]) (.lf [86,111,112]) (.lf [113,114,136]) (.lf [90,115,116]) (.lf [117,118,140]) (.lf [94,96,119]) (.lf [121,122,144]) (.lf [98,123,124]))) (.n8 (.n8 (.lf [125,126,148]) (.lf [102,127,128]) (.lf [129,130,152]) (.lf [106,131,132]) (.lf [133,134,156]) (.lf [110,135,136]) (.lf [137,138,160]) (.lf [114,139,140])) (.n8 (.lf [141,142,164]) (.lf [118,120,143]) (.lf [145,146,168]) (.lf [122,147,148]) (.lf [149,150,172]) (.lf [126,151,152]) (.lf [153,154,176]) (.lf [130,155,156])) (.n8 (.lf [157,158,180]) (.lf [134,159,160]) (.lf [161,162,184]) (.lf [138,163,164]) (.lf [165,166,188]) (.lf [142,144,167]) (.lf [169,170]) (.lf [146,171,172])) (.n8 (.lf [173,174]) (.lf [150,175,176]) (.lf [177,178]) (.lf [154,179,180]) (.lf [181,182]) (.lf [158,183,184]) (.lf [185,186]) (.lf [162,187,188])) (.n8 (.lf [189,190]) (.lf [166,168,191]) (.lf [0,3,25]) (.lf [2,5]) (.lf [4,7,29]) (.lf [6,9]) (.lf [8,11,33]) (.lf [10,13])) (.n8 (.lf [12,15,37]) (.lf [14,17]) (.lf [16,19,41]) (.lf [18,21]) (.lf [20,23,45]) (.lf [1,22]) (.lf [24,27,49]) (.lf [3,26,29])) (.n8 (.lf [28,31,53]) (.lf [7,30,33]) (.lf [32,35,57]) (.lf [11,34,37]) (.lf [36,39,61]) (.lf [15,38,41]) (.lf [40,43,65]) (.lf [19,42,45])) (.n8 (.lf [44,47,69]) (.lf [23,25,46]) (.lf [48,51,73]) (.lf [27,50,53]) (.lf [52,55,77]) (.lf [31,54,57]) (.lf [56,59,81]) (.lf [35,58,61]))) (.n8 (.n8 (.lf [60,63,85]) (.lf [39,62,65]) (.lf [64,67,89]) (.lf [43,66,69]) (.lf [68,71,93]) (.lf [47,49,70]) (.lf [72,75,97]) (.lf [51,74,77])) (.n8 (.lf [76,79,101]) (.lf [55,78,81]) (.lf [80,83,105]) (.lf [59,82,85]) (.lf [84,87,109]) (.lf [63,86,89]) (.lf [88,91,113]) (.lf [67,90,93])) (.n8 (.lf [92,95,117]) (.lf [71,73,94]) (.lf [96,99,121]) (.lf [75,98,101]) (.lf [100,103,125]) (.lf [79,102,105]) (.lf [104,107,129]) (.lf [83,106,109])) (.n8 (.lf [108,111,133]) (.lf [87,110,113]) (.lf [112,115,137]) (.lf [91,114,117]) (.lf [116,119,141]) (.lf [95,97,118]) (.lf [120,123,145]) (.lf [99,122,125])) (.n8 (.lf [124,127,149]) (.lf [103,126,129]) (.lf [128,131,153]) (.lf [107,130,133]) (.lf [132,135,157]) (.lf [111,134,137]) (.lf [136,139,161]) (.lf [115,138,141])) (.n8 (.lf [140,143,165]) (.lf [119,121,142]) (.lf [144,147,169]) (.lf [123,146,149]) (.lf [148,151,173]) (.lf [127,150,153]) (.lf [152,155,177]) (.lf [131,154,157])) (.n8 (.lf [156,159,181]) (.lf [135,158,161]) (.lf [160,163,185]) (.lf [139,162,165]) (.lf [164,167,189]) (.lf [143,145,166]) (.lf [168,171]) (.lf [147,170,173])) (.n8 (.lf [172,175]) (.lf [151,174,177]) (.lf [176,179]) (.lf [155,178,181]) (.lf [180,183]) (.lf [159,182,185]) (.lf [184,187]) (.lf [163,186,189]))) (.n8 (.n8 (.lf [188,191]) (.lf [167,169,190]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])

theorem ax_ok : chkAx8 8 12 0 1 3 axBx 0 64 = true := by decide +kernel

noncomputable def db0 : Bx8 := mk8 3 [0]
noncomputable def steps0 : List St := [
  ⟨.a .z .z .z,.a .z .z .b,.z, .z, .z,0,[2,24]⟩,⟨.d .z .z .z,.a .z .z .a,.z, .z, .z,1,[24]⟩,⟨.a .z .z .z,.a .a .e .e,.z, .z, .a,0,[22]⟩,⟨.d .z .z .a,.a .a .g .a,.z, .z, .b,11,[25,46]⟩,⟨.d .z .z .z,.d .z .z .b,.z, .z, .b,12,[46]⟩,⟨.d .z .z .b,.a .a .g .z,.z, .z, .c,23,[44,69]⟩,
  ⟨.a .z .d .c,.d .z .z .c,.z, .z, .d,34,[42,44,67]⟩,⟨.d .z .z .a,.a .a .e .d,.z, .z, .a,11,[20,45]⟩,⟨.d .z .z .a,.a .a .e .c,.z, .z, .a,10,[18,45]⟩,⟨.d .z .z .a,.a .a .f .g,.z, .z, .e,9,[42,45]⟩,⟨.d .z .z .d,.d .z .z .e,.z, .z, .d,22,[42,67]⟩,⟨.d .z .z .d,.a .a .f .f,.z, .z, .f,21,[40,65,67]⟩,
  ⟨.a .z .d .b,.d .z .z .f,.z, .z, .g,33,[40,65,88]⟩,⟨.a .z .d .b,.d .z .z .d,.z, .a, .z,33,[42,65,88]⟩,⟨.a .z .b .f,.d .z .a .z,.z, .a, .z,32,[41,42,88]⟩,⟨.a .z .b .g,.d .z .z .a,.z, .z, .a,22,[18,43]⟩,⟨.d .z .a .z,.d .z .z .a,.z, .a, .a,21,[18,41,88]⟩,⟨.d .z .a .a,.a .a .e .b,.z, .a, .a,9,[16,41,88]⟩,
  ⟨.a .a .e .a,.a .a .f .e,.z, .a, .b,7,[17,38,41]⟩,⟨.d .z .a .a,.d .z .a .b,.z, .a, .c,8,[38,41,88]⟩,⟨.d .z .z .g,.d .z .a .c,.z, .z, .g,20,[38,65,88]⟩,⟨.a .z .d .a,.d .z .z .g,.z, .z, .g,32,[38,63,88]⟩,⟨.d .z .z .g,.a .b .a .e,.z, .a, .c,44,[38,63,86]⟩,⟨.a .z .b .d,.a .z .d .z,.z, .a, .d,30,[37,38,62,84]⟩,
  ⟨.d .z .a .d,.d .z .a .c,.z, .a, .d,31,[37,38,84,86]⟩,⟨.a .z .b .e,.a .z .a .a,.z, .a, .e,7,[16,39,40]⟩,⟨.d .z .a .e,.d .z .a .a,.z, .a, .f,20,[16,39,88]⟩,⟨.d .z .z .g,.d .z .a .f,.z, .a, .g,19,[16,63,88]⟩,⟨.d .z .a .g,.a .b .a .e,.z, .a, .g,44,[16,63,86]⟩,⟨.a .z .b .f,.d .z .z .a,.z, .b, .z,21,[18,41,64]⟩,
  ⟨.d .z .b .z,.a .a .e .b,.z, .b, .z,9,[16,41,64]⟩,⟨.d .z .a .e,.d .z .b .z,.z, .a, .e,20,[16,39,64]⟩,⟨.d .z .a .e,.a .b .z .a,.z, .a, .e,32,[16,39,62]⟩,⟨.d .z .a .e,.d .z .a .g,.z, .a, .e,31,[16,39,86]⟩,⟨.d .z .a .e,.a .a .e .a,.z, .a, .g,8,[14,39,86]⟩,⟨.d .z .a .g,.a .a .e .z,.z, .b, .a,7,[12,37,39,86]⟩,
  ⟨.d .z .a .d,.d .z .b .a,.z, .a, .d,19,[12,37,84,86]⟩,⟨.d .z .a .d,.a .b .a .d,.z, .a, .d,43,[12,37,84,109]⟩,⟨.a .a .d .g,.a .a .f .c,.z, .b, .a,5,[13,34,37]⟩,⟨.d .z .a .d,.d .z .b .a,.z, .b, .b,6,[34,37,84,109]⟩,⟨.d .z .a .c,.a .a .f .d,.z, .b, .c,19,[36,61,63,86]⟩,⟨.a .z .d .z,.d .z .b .c,.z, .b, .c,31,[36,61,84,86]⟩,
  ⟨.d .z .b .c,.a .b .a .d,.z, .b, .c,43,[36,61,84,109]⟩,⟨.d .z .b .c,.d .z .b .b,.z, .b, .b,18,[34,61,84,109]⟩,⟨.a .z .c .g,.d .z .b .b,.z, .b, .b,30,[34,59,84,109]⟩,⟨.d .z .b .b,.a .b .a .c,.z, .b, .c,42,[34,59,82,109]⟩,⟨.a .z .f .g,.d .z .b .c,.z, .b, .d,54,[34,59,82,107]⟩,⟨.a .z .b .b,.a .z .c .f,.z, .b, .e,28,[33,34,58,80]⟩,
  ⟨.d .z .b .e,.d .z .b .d,.z, .b, .f,29,[33,34,80,82,107]⟩,⟨.d .z .a .d,.a .a .d .g,.z, .a, .d,6,[10,37,84,109]⟩,⟨.a .z .b .c,.d .z .a .d,.z, .a, .d,18,[10,35,84,109]⟩,⟨.d .z .b .z,.a .a .e .a,.z, .b, .z,8,[14,41,64]⟩,⟨.a .z .b .e,.d .z .b .z,.z, .b, .z,20,[14,39,64]⟩,⟨.d .z .b .z,.a .b .z .a,.z, .b, .z,32,[14,39,62]⟩,
  ⟨.d .z .b .z,.a .a .e .z,.z, .b, .z,7,[12,37,39,62]⟩,⟨.a .z .b .d,.d .z .b .z,.z, .b, .z,19,[12,37,60,62]⟩,⟨.d .z .b .z,.a .b .z .z,.z, .b, .z,31,[12,37,60,85]⟩,⟨.d .z .b .z,.a .a .d .g,.z, .b, .z,6,[10,37,60,85]⟩,⟨.a .z .b .c,.d .z .b .z,.z, .b, .z,18,[10,35,60,85]⟩,⟨.a .a .g .g,.a .b .a .c,.z, .b, .g,29,[35,61,82,85]⟩,
  ⟨.d .z .b .z,.d .z .b .g,.z, .b, .g,30,[10,35,82,85]⟩,⟨.d .z .a .d,.d .z .b .g,.z, .b, .g,42,[10,35,82,109]⟩,⟨.a .z .f .g,.d .z .b .g,.z, .c, .z,54,[10,35,82,107]⟩,⟨.d .z .c .z,.a .a .d .f,.z, .c, .a,5,[8,33,35,82,107]⟩,⟨.d .z .b .f,.d .z .c .a,.z, .b, .f,17,[8,33,80,82,107]⟩,⟨.d .z .b .f,.a .b .a .b,.z, .b, .f,41,[8,33,80,105,107]⟩,
  ⟨.a .z .f .f,.d .z .b .f,.z, .b, .f,53,[8,33,80,105,128]⟩,⟨.a .a .d .e,.a .a .f .a,.z, .c, .a,3,[9,30,33]⟩,⟨.d .z .b .f,.d .z .c .a,.z, .c, .b,4,[30,33,80,105,128]⟩,⟨.d .z .b .d,.a .a .f .b,.z, .c, .c,17,[32,57,59,82,107]⟩,⟨.a .z .c .f,.d .z .c .c,.z, .c, .c,29,[32,57,80,82,107]⟩,⟨.d .z .c .c,.a .b .a .b,.z, .c, .c,41,[32,57,80,105,107]⟩,
  ⟨.a .z .f .f,.d .z .c .c,.z, .c, .c,53,[32,57,80,105,128]⟩,⟨.d .z .c .c,.d .z .c .b,.z, .c, .b,16,[30,57,80,105,128]⟩,⟨.a .z .c .e,.d .z .c .b,.z, .c, .b,28,[30,55,80,105,128]⟩,⟨.d .z .b .f,.a .a .d .e,.z, .b, .f,4,[6,33,80,105,128]⟩,⟨.a .z .b .a,.d .z .b .f,.z, .b, .f,16,[6,31,80,105,128]⟩,⟨.d .z .c .b,.d .z .b .f,.z, .b, .f,15,[6,55,80,105,128]⟩,
  ⟨.d .z .b .f,.a .b .a .a,.z, .b, .f,40,[6,55,78,105,128]⟩,⟨.a .z .f .e,.d .z .b .f,.z, .c, .c,52,[6,55,78,103,128]⟩,⟨.d .z .c .c,.a .b .d .a,.z, .c, .c,64,[6,55,78,103,126]⟩,⟨.a .a .d .c,.a .z .z .a,.z, .c, .d,1,[5]⟩,⟨.a .a .d .d,.d .z .c .d,.z, .c, .d,2,[7,29]⟩,⟨.d .z .c .c,.d .z .c .d,.z, .c, .c,3,[29,55,78,103,126]⟩,
  ⟨.a .z .f .f,.d .z .c .z,.z, .c, .e,53,[10,35,82,105,128]⟩,⟨.d .z .b .z,.a .a .g .g,.z, .b, .z,30,[10,35,58,85]⟩,⟨.a .z .e .c,.d .z .b .z,.z, .c, .f,42,[10,35,58,83]⟩,⟨.a .b .a .b,.a .a .g .f,.z, .c, .g,40,[56,59,83,105]⟩,⟨.d .z .c .f,.d .z .c .g,.z, .c, .g,29,[10,35,56,83,105]⟩,⟨.d .z .c .e,.d .z .c .g,.z, .c, .e,41,[10,35,56,105,128]⟩,
  ⟨.a .z .b .b,.d .z .c .e,.z, .c, .e,17,[10,33,56,105,128]⟩,⟨.d .z .c .e,.a .a .d .f,.z, .c, .e,5,[8,33,56,105,128]⟩,⟨.d .z .c .e,.a .a .d .e,.z, .c, .e,4,[6,33,56,105,128]⟩,⟨.a .z .b .a,.d .z .c .e,.z, .c, .e,16,[6,31,56,105,128]⟩,⟨.d .z .c .e,.a .a .g .e,.z, .c, .e,28,[6,31,54,105,128]⟩,⟨.a .z .f .e,.a .z .e .a,.z, .c, .g,39,[54,80,103,104]⟩,
  ⟨.d .z .c .f,.a .a .d .f,.z, .d, .z,5,[8,33,35,58,83]⟩,⟨.a .z .b .b,.d .z .d .z,.z, .d, .z,17,[8,33,56,58,83]⟩,⟨.d .z .d .z,.a .a .g .f,.z, .d, .z,29,[8,33,56,81,83]⟩,⟨.a .z .e .b,.d .z .d .z,.z, .d, .z,41,[8,33,56,81,104]⟩,⟨.d .z .d .z,.a .a .d .e,.z, .d, .z,4,[6,33,56,81,104]⟩,⟨.a .z .b .a,.d .z .d .z,.z, .d, .z,16,[6,31,56,81,104]⟩,
  ⟨.d .z .d .z,.a .a .g .e,.z, .d, .z,28,[6,31,54,81,104]⟩,⟨.d .z .c .g,.d .z .d .z,.z, .c, .g,40,[6,31,54,103,104]⟩,⟨.d .z .c .g,.d .z .c .e,.z, .c, .e,52,[6,31,54,103,128]⟩,⟨.d .z .c .e,.a .b .d .a,.z, .c, .g,64,[6,31,54,103,126]⟩,⟨.d .z .c .g,.d .z .c .d,.z, .c, .g,3,[29,31,54,103,126]⟩,⟨.a .z .b .z,.a .z .c .d,.z, .d, .a,26,[29,30,54,76]⟩,
  ⟨.d .z .d .a,.d .z .c .g,.z, .d, .a,15,[29,54,76,103,126]⟩,⟨.d .z .d .a,.d .z .c .c,.z, .d, .a,27,[29,76,78,103,126]⟩,⟨.d .z .d .a,.a .b .a .z,.z, .d, .a,39,[29,76,101,103,126]⟩,⟨.a .z .f .d,.d .z .d .a,.z, .d, .a,51,[29,76,101,124,126]⟩,⟨.d .z .d .a,.a .b .d .z,.z, .d, .a,63,[29,76,101,124,149]⟩,⟨.a .z .a .g,.a .z .z .a,.z, .d, .b,1,[27,28]⟩,
  ⟨.d .z .d .b,.d .z .d .a,.z, .d, .a,14,[27,76,101,124,149]⟩,⟨.a .z .b .z,.d .z .c .g,.z, .d, .c,15,[29,52,54,103,126]⟩,⟨.d .z .d .c,.a .a .g .d,.z, .d, .d,27,[29,52,77,103,126]⟩,⟨.a .z .e .a,.d .z .d .z,.z, .d, .z,40,[6,31,54,79,104]⟩,⟨.d .z .d .z,.a .b .b .e,.z, .d, .z,52,[6,31,54,79,102]⟩,⟨.d .z .d .z,.d .z .c .d,.z, .d, .z,3,[29,31,54,79,102]⟩,
  ⟨.a .z .b .z,.d .z .d .z,.z, .d, .z,15,[29,52,54,79,102]⟩,⟨.d .z .d .z,.a .a .g .d,.z, .d, .e,27,[29,52,77,79,102]⟩,⟨.a .z .e .z,.a .z .f .d,.z, .d, .f,50,[77,78,102,124]⟩,⟨.d .z .d .f,.d .z .d .e,.z, .d, .g,39,[29,52,77,102,124]⟩,⟨.d .z .d .g,.d .z .d .d,.z, .d, .g,51,[29,52,77,124,126]⟩,⟨.d .z .d .g,.a .b .d .z,.z, .e, .z,63,[29,52,77,124,149]⟩,
  ⟨.d .z .d .b,.d .z .e .z,.z, .e, .a,14,[27,52,77,124,149]⟩,⟨.d .z .d .a,.d .z .e .a,.z, .e, .b,38,[27,52,101,124,149]⟩,⟨.a .z .c .c,.d .z .e .b,.z, .e, .b,13,[51,52,101,124,149]⟩,⟨.d .z .c .g,.d .z .c .c,.z, .c, .g,27,[29,31,78,103,126]⟩,⟨.a .a .f .z,.d .z .c .g,.z, .c, .g,14,[31,53,78,103,126]⟩,⟨.d .z .c .b,.a .b .a .a,.z, .c, .b,40,[30,55,78,105,128]⟩,
  ⟨.a .z .f .e,.d .z .c .b,.z, .e, .c,52,[30,55,78,103,128]⟩,⟨.d .z .e .c,.a .b .d .a,.z, .e, .c,64,[30,55,78,103,126]⟩,⟨.d .z .e .c,.d .z .c .g,.z, .c, .g,15,[53,55,78,103,126]⟩,⟨.a .z .c .d,.d .z .c .g,.z, .c, .g,27,[53,76,78,103,126]⟩,⟨.d .z .c .g,.a .b .a .z,.z, .c, .g,39,[53,76,101,103,126]⟩,⟨.a .z .f .d,.d .z .c .g,.z, .c, .g,51,[53,76,101,124,126]⟩,
  ⟨.d .z .c .g,.a .b .d .z,.z, .c, .g,63,[53,76,101,124,149]⟩,⟨.d .z .e .b,.d .z .c .g,.z, .c, .g,26,[51,76,101,124,149]⟩,⟨.d .z .c .g,.a .b .z .g,.z, .c, .g,38,[51,74,101,124,149]⟩,⟨.a .z .f .c,.d .z .c .g,.z, .c, .g,50,[51,74,99,124,149]⟩,⟨.d .z .c .g,.a .b .c .g,.z, .e, .b,62,[51,74,99,122,149]⟩,⟨.a .a .a .c,.d .z .e .b,.z, .e, .d,74,[51,74,99,122,147]⟩,
  ⟨.d .z .e .a,.a .a .g .c,.z, .e, .a,26,[27,50,77,124,149]⟩,⟨.d .z .d .a,.d .z .e .a,.z, .d, .a,38,[27,50,101,124,149]⟩,⟨.a .z .e .z,.d .z .d .e,.z, .d, .e,39,[29,52,77,100,102]⟩,⟨.d .z .d .e,.a .b .b .d,.z, .e, .e,51,[29,52,77,100,125]⟩,⟨.d .z .d .b,.d .z .e .e,.z, .e, .f,14,[27,52,77,100,125]⟩,⟨.d .z .e .f,.a .a .g .c,.z, .e, .f,26,[27,50,77,100,125]⟩,
  ⟨.d .z .e .a,.d .z .e .f,.z, .e, .g,62,[27,50,77,100,149]⟩,⟨.a .z .f .c,.a .z .d .g,.z, .f, .z,37,[50,76,99,100]⟩,⟨.d .z .f .z,.d .z .e .g,.z, .e, .g,38,[27,50,99,100,149]⟩,⟨.d .z .e .g,.d .z .d .a,.z, .d, .a,50,[27,50,99,124,149]⟩,⟨.d .z .d .a,.a .b .c .g,.z, .e, .g,62,[27,50,99,122,149]⟩,⟨.a .a .a .c,.d .z .e .g,.z, .f, .a,74,[27,50,99,122,147]⟩,
  ⟨.d .z .z .z,.a .z .a .f,.z, .z, .z,12,[26,48]⟩,⟨.d .z .z .z,.a .z .c .b,.z, .f, .b,24,[26,50,72]⟩,⟨.d .z .f .b,.d .z .f .a,.z, .f, .c,13,[50,72,99,122,147]⟩,⟨.d .z .f .c,.d .z .e .d,.z, .e, .d,25,[72,74,99,122,147]⟩,⟨.d .z .e .d,.a .b .z .f,.z, .e, .d,37,[72,97,99,122,147]⟩,⟨.a .z .f .b,.d .z .e .d,.z, .e, .d,49,[72,97,120,122,147]⟩,
  ⟨.d .z .e .d,.a .b .c .f,.z, .f, .c,61,[72,97,120,145,147]⟩,⟨.a .a .a .b,.d .z .f .c,.z, .f, .c,73,[72,97,120,145,168]⟩,⟨.d .z .z .z,.d .z .f .a,.z, .f, .a,13,[48,50,99,122,147]⟩,⟨.d .z .f .a,.a .a .g .b,.z, .f, .a,25,[48,73,99,122,147]⟩,⟨.a .z .d .g,.d .z .e .a,.z, .e, .a,38,[27,50,75,124,149]⟩,⟨.a .z .d .g,.d .z .e .f,.z, .e, .f,38,[27,50,75,100,125]⟩,
  ⟨.a .b .b .c,.a .b .c .g,.z, .f, .d,49,[75,101,122,125]⟩,⟨.d .z .e .f,.d .z .f .d,.z, .f, .e,50,[27,50,75,122,125]⟩,⟨.d .z .e .a,.d .z .f .e,.z, .e, .a,62,[27,50,75,122,149]⟩,⟨.a .a .a .c,.d .z .e .a,.z, .f, .e,74,[27,50,75,122,147]⟩,⟨.d .z .z .z,.d .z .f .e,.z, .f, .e,13,[48,50,75,122,147]⟩,⟨.d .z .f .e,.a .a .g .b,.z, .f, .e,25,[48,73,75,122,147]⟩,
  ⟨.d .z .e .f,.a .b .b .c,.z, .e, .f,50,[27,50,75,98,125]⟩,⟨.a .z .g .g,.d .z .e .f,.z, .e, .f,62,[27,50,75,98,123]⟩,⟨.d .z .z .z,.d .z .e .f,.z, .e, .f,13,[48,50,75,98,123]⟩,⟨.d .z .e .f,.a .a .g .b,.z, .e, .f,25,[48,73,75,98,123]⟩,⟨.d .z .f .e,.d .z .e .f,.z, .f, .f,61,[48,73,75,98,147]⟩,⟨.a .z .d .f,.a .z .f .b,.z, .f, .g,48,[73,74,98,120]⟩,
  ⟨.d .z .f .g,.d .z .f .f,.z, .f, .f,37,[48,73,98,120,147]⟩,⟨.d .z .f .f,.d .z .f .a,.z, .f, .a,49,[48,73,120,122,147]⟩,⟨.d .z .f .a,.a .b .c .f,.z, .f, .f,61,[48,73,120,145,147]⟩,⟨.a .a .a .b,.d .z .f .f,.z, .f, .f,73,[48,73,120,145,168]⟩,⟨.d .z .z .b,.a .b .z .e,.z, .z, .b,23,[49,70]⟩,⟨.d .z .z .b,.a .b .b .a,.z, .g, .z,35,[49,73,94]⟩,
  ⟨.d .z .f .f,.d .z .g .z,.z, .g, .a,24,[73,94,120,145,168]⟩,⟨.d .z .f .c,.d .z .g .a,.z, .f, .c,36,[94,97,120,145,168]⟩,⟨.a .z .g .e,.d .z .f .c,.z, .f, .c,48,[94,119,120,145,168]⟩,⟨.d .z .f .c,.a .b .e .a,.z, .f, .c,60,[94,119,142,145,168]⟩,⟨.a .a .b .e,.d .z .f .c,.z, .f, .c,72,[94,119,142,167,168]⟩,⟨.d .z .f .c,.a .c .z .a,.z, .f, .c,84,[94,119,142,167,190]⟩,
  ⟨.a .a .b .d,.a .a .d .z,.z, .g, .a,94,[165,166,190]⟩,⟨.d .z .g .a,.d .z .f .c,.z, .f, .c,83,[94,119,142,165,190]⟩,⟨.d .z .f .c,.a .b .e .z,.z, .f, .c,71,[94,119,140,165,190]⟩,⟨.a .z .g .d,.d .z .f .c,.z, .g, .b,59,[94,117,140,165,190]⟩,⟨.d .z .g .b,.a .b .b .z,.z, .g, .b,47,[92,117,140,165,190]⟩,⟨.d .z .g .b,.a .c .z .z,.z, .g, .b,95,[92,117,140,165,188]⟩,
  ⟨.a .z .f .z,.a .z .g .d,.z, .g, .c,58,[93,94,118,140]⟩,⟨.d .z .g .c,.d .z .f .c,.z, .f, .c,59,[93,94,140,165,190]⟩,⟨.d .z .f .f,.d .z .z .b,.z, .f, .f,24,[70,73,120,145,168]⟩,⟨.a .z .f .a,.d .z .f .f,.z, .f, .f,36,[70,95,120,145,168]⟩,⟨.a .z .d .f,.d .z .f .e,.z, .f, .e,37,[48,73,96,122,147]⟩,⟨.a .z .d .f,.d .z .e .f,.z, .e, .f,37,[48,73,96,98,123]⟩,
  ⟨.a .b .c .f,.a .b .b .b,.z, .g, .d,60,[96,99,123,145]⟩,⟨.d .z .e .f,.d .z .g .d,.z, .g, .e,49,[48,73,96,123,145]⟩,⟨.d .z .f .e,.d .z .g .e,.z, .f, .e,61,[48,73,96,145,147]⟩,⟨.a .a .a .b,.d .z .f .e,.z, .g, .e,73,[48,73,96,145,168]⟩,⟨.d .z .g .e,.d .z .z .b,.z, .g, .e,24,[70,73,96,145,168]⟩,⟨.a .z .f .a,.d .z .g .e,.z, .g, .e,36,[70,95,96,145,168]⟩,
  ⟨.d .z .e .f,.a .b .b .b,.z, .e, .f,49,[48,73,96,121,123]⟩,⟨.a .z .g .f,.d .z .e .f,.z, .e, .f,61,[48,73,96,121,144]⟩,⟨.d .z .e .f,.d .z .z .b,.z, .e, .f,24,[70,73,96,121,144]⟩,⟨.a .z .f .a,.d .z .e .f,.z, .e, .f,36,[70,95,96,121,144]⟩,⟨.d .z .e .f,.d .z .g .e,.z, .g, .f,72,[70,95,96,121,168]⟩,⟨.a .b .c .e,.a .b .e .a,.z, .g, .g,59,[95,97,121,142]⟩,
  ⟨.d .z .g .f,.d .z .g .g,.z, .g, .f,48,[70,95,121,142,168]⟩,⟨.d .z .f .f,.d .z .g .f,.z, .f, .f,60,[70,95,142,145,168]⟩,⟨.a .a .b .e,.d .z .f .f,.z, .f, .f,72,[70,95,142,167,168]⟩,⟨.d .z .f .f,.a .c .z .a,.z, .f, .f,84,[70,95,142,167,190]⟩,⟨.d .z .g .a,.d .z .f .f,.z, .f, .f,83,[70,95,142,165,190]⟩,⟨.d .z .f .f,.a .b .e .z,.z, .f, .f,71,[70,95,140,165,190]⟩,
  ⟨.d .z .f .c,.d .z .f .f,.z, .f, .c,47,[70,93,140,165,190]⟩,⟨.d .z .f .c,.a .b .z .d,.z, .f, .c,35,[68,93,140,165,190]⟩,⟨.d .z .f .c,.a .c .z .z,.z, .f, .c,95,[68,93,140,165,188]⟩,⟨.d .z .z .c,.d .z .z .e,.z, .z, .c,22,[42,69]⟩,⟨.d .z .z .c,.a .b .z .c,.z, .z, .c,21,[66,69]⟩,⟨.d .z .z .c,.a .b .a .g,.z, .z, .e,33,[69,90,93]⟩,
  ⟨.d .z .f .c,.d .z .z .e,.z, .f, .f,34,[90,93,140,165,188]⟩,⟨.d .z .g .b,.d .z .f .f,.z, .f, .f,46,[90,117,140,165,188]⟩,⟨.a .z .g .c,.d .z .f .f,.z, .f, .f,58,[90,115,140,165,188]⟩,⟨.d .z .f .f,.a .b .d .g,.z, .g, .b,70,[90,115,138,165,188]⟩,⟨.a .a .b .c,.d .z .g .b,.z, .g, .b,82,[90,115,138,163,188]⟩,⟨.d .z .g .b,.a .b .g .g,.z, .g, .b,94,[90,115,138,163,186]⟩,
  ⟨.a .a .b .b,.a .a .c .f,.z, .g, .f,92,[161,162,186]⟩,⟨.d .z .g .f,.d .z .g .b,.z, .g, .b,81,[90,115,138,161,186]⟩,⟨.d .z .g .b,.a .b .d .f,.z, .g, .b,69,[90,115,136,161,186]⟩,⟨.a .z .e .f,.a .z .g .b,.a, .z, .z,56,[89,90,114,136]⟩,⟨.d .a .z .z,.d .z .g .b,.a, .z, .a,57,[89,90,136,161,186]⟩,⟨.d .z .f .c,.d .z .z .c,.z, .f, .c,34,[66,93,140,165,188]⟩,
  ⟨.a .z .e .g,.d .z .f .c,.z, .f, .c,46,[66,91,140,165,188]⟩,⟨.d .z .g .e,.a .b .c .e,.z, .g, .e,48,[70,95,118,145,168]⟩,⟨.d .z .e .f,.a .b .c .e,.z, .e, .f,48,[70,95,118,121,144]⟩,⟨.a .a .b .e,.a .a .a .a,.a, .z, .b,71,[118,120,144,167]⟩,⟨.d .a .z .b,.d .z .e .f,.a, .z, .c,60,[70,95,118,144,167]⟩,⟨.d .a .z .c,.d .z .g .e,.z, .g, .e,72,[70,95,118,167,168]⟩,
  ⟨.d .z .g .e,.a .c .z .a,.a, .z, .c,84,[70,95,118,167,190]⟩,⟨.a .c .z .z,.a .b .f .d,.a, .z, .d,94,[164,167,191]⟩,⟨.d .a .z .c,.d .a .z .d,.a, .z, .e,95,[70,95,118,164,167]⟩,⟨.a .a .a .a,.d .z .e .f,.z, .e, .f,60,[70,95,118,143,144]⟩,⟨.d .z .e .f,.a .b .f .e,.z, .e, .f,72,[70,95,118,143,166]⟩,⟨.d .z .e .f,.d .a .z .e,.z, .e, .f,83,[70,95,118,143,164]⟩,
  ⟨.a .a .a .z,.d .z .e .f,.z, .e, .f,71,[70,95,118,141,164]⟩,⟨.d .z .g .a,.d .a .z .c,.a, .z, .c,83,[70,95,118,165,190]⟩,⟨.d .a .z .c,.a .c .z .z,.a, .z, .e,95,[70,95,118,165,188]⟩,⟨.d .z .e .f,.d .a .z .e,.a, .z, .e,82,[70,95,118,141,188]⟩,⟨.d .a .z .e,.a .b .c .d,.a, .z, .e,59,[70,95,116,141,188]⟩,⟨.a .z .f .z,.d .a .z .e,.a, .z, .e,47,[70,93,116,141,188]⟩,
  ⟨.d .a .z .e,.a .b .z .d,.a, .z, .e,35,[68,93,116,141,188]⟩,⟨.d .a .z .e,.d .z .z .c,.a, .z, .e,34,[66,93,116,141,188]⟩,⟨.a .z .e .g,.d .a .z .e,.a, .z, .e,46,[66,91,116,141,188]⟩,⟨.a .b .c .c,.a .b .d .g,.a, .z, .f,57,[91,117,138,141]⟩,⟨.d .a .z .e,.d .a .z .f,.a, .z, .g,58,[66,91,138,141,188]⟩,⟨.d .z .f .c,.d .a .z .g,.a, .z, .g,70,[66,91,138,165,188]⟩,
  ⟨.a .a .b .c,.d .a .z .g,.a, .z, .g,82,[66,91,138,163,188]⟩,⟨.d .a .z .g,.a .b .g .g,.a, .z, .g,94,[66,91,138,163,186]⟩,⟨.d .z .g .f,.d .a .z .g,.a, .a, .z,81,[66,91,138,161,186]⟩,⟨.d .a .a .z,.a .b .d .f,.a, .a, .z,69,[66,91,136,161,186]⟩,⟨.d .a .z .a,.d .a .a .z,.a, .z, .a,45,[66,89,136,161,186]⟩,⟨.a .z .d .b,.d .a .z .a,.a, .a, .z,44,[65,66,136,161,186]⟩,
  ⟨.d .a .a .z,.a .b .g .f,.a, .a, .z,93,[65,66,136,161,184]⟩,⟨.d .a .a .z,.d .z .z .f,.a, .a, .z,33,[40,65,136,161,184]⟩,⟨.d .a .z .a,.a .b .g .f,.a, .a, .a,93,[66,89,136,161,184]⟩,⟨.d .a .a .a,.d .z .z .d,.a, .a, .b,33,[42,89,136,161,184]⟩,⟨.d .z .a .z,.d .a .a .b,.a, .a, .b,44,[41,42,136,161,184]⟩,⟨.d .z .z .a,.a .a .e .b,.a, .a, .c,9,[16,41,43]⟩,
  ⟨.d .a .a .b,.d .a .a .c,.a, .a, .b,21,[16,41,136,161,184]⟩,⟨.d .a .a .b,.d .z .a .b,.a, .a, .b,8,[38,41,136,161,184]⟩,⟨.d .a .a .z,.d .a .a .b,.a, .a, .z,20,[38,65,136,161,184]⟩,⟨.d .a .a .z,.a .b .z .a,.a, .a, .z,19,[62,65,136,161,184]⟩,⟨.d .a .z .a,.a .b .z .b,.a, .z, .a,33,[64,89,136,161,186]⟩,⟨.d .a .z .a,.a .b .g .f,.a, .z, .a,93,[64,89,136,161,184]⟩,
  ⟨.d .a .z .a,.d .a .a .z,.a, .z, .a,32,[62,89,136,161,184]⟩,⟨.a .z .e .e,.d .a .z .a,.a, .a, .z,44,[62,87,136,161,184]⟩,⟨.a .a .z .f,.d .z .g .f,.a, .a, .d,80,[137,138,162,186]⟩,⟨.d .a .a .d,.d .a .z .g,.a, .z, .g,81,[66,91,137,138,186]⟩,⟨.d .a .z .e,.a .b .c .c,.a, .z, .e,58,[66,91,114,141,188]⟩,⟨.d .z .f .c,.d .a .z .e,.a, .z, .e,70,[66,91,114,165,188]⟩,
  ⟨.d .z .e .f,.a .b .c .d,.a, .a, .e,59,[70,95,116,141,164]⟩,⟨.a .z .f .z,.d .a .a .e,.a, .a, .e,47,[70,93,116,141,164]⟩,⟨.d .a .a .e,.a .b .z .d,.a, .a, .e,35,[68,93,116,141,164]⟩,⟨.d .a .a .e,.d .z .z .c,.a, .a, .e,34,[66,93,116,141,164]⟩,⟨.a .z .e .g,.d .a .a .e,.a, .a, .e,46,[66,91,116,141,164]⟩,⟨.d .a .a .e,.a .b .c .c,.a, .a, .e,58,[66,91,114,141,164]⟩,
  ⟨.a .a .b .c,.a .a .z .g,.a, .a, .f,69,[114,140,163,164]⟩,⟨.d .a .a .f,.d .a .a .e,.a, .a, .g,70,[66,91,114,163,164]⟩,⟨.d .a .a .g,.d .a .z .e,.a, .z, .e,82,[66,91,114,163,188]⟩,⟨.d .a .z .e,.a .b .g .g,.a, .z, .e,94,[66,91,114,163,186]⟩,⟨.a .a .z .g,.d .a .a .e,.a, .a, .e,70,[66,91,114,139,164]⟩,⟨.d .a .a .e,.a .b .f .c,.a, .a, .e,82,[66,91,114,139,162]⟩,
  ⟨.d .a .a .e,.d .a .z .e,.a, .a, .g,81,[66,91,114,139,186]⟩,⟨.d .a .z .g,.d .a .a .g,.a, .z, .g,69,[66,91,114,137,186]⟩,⟨.d .a .z .g,.a .b .c .b,.a, .z, .g,57,[66,91,112,137,186]⟩,⟨.a .z .d .b,.a .z .e .f,.a, .a, .g,44,[65,66,90,112]⟩,⟨.d .a .a .g,.d .a .z .g,.a, .b, .z,45,[65,66,112,137,186]⟩,⟨.d .a .b .z,.a .b .g .f,.a, .b, .z,93,[65,66,112,137,184]⟩,
  ⟨.d .a .b .z,.d .z .z .f,.a, .b, .z,33,[40,65,112,137,184]⟩,⟨.d .a .z .g,.a .b .g .f,.a, .b, .a,93,[66,91,112,137,184]⟩,⟨.d .a .b .a,.d .z .z .d,.a, .b, .a,33,[42,91,112,137,184]⟩,⟨.d .z .a .z,.a .z .e .f,.a, .b, .b,44,[41,42,90,112]⟩,⟨.d .a .b .b,.d .a .b .a,.a, .b, .a,45,[41,42,112,137,184]⟩,⟨.d .a .b .a,.d .a .a .c,.a, .b, .a,21,[16,41,112,137,184]⟩,
  ⟨.d .a .b .a,.d .z .a .b,.a, .b, .a,8,[38,41,112,137,184]⟩,⟨.d .a .b .z,.d .a .b .a,.a, .b, .z,20,[38,65,112,137,184]⟩,⟨.d .a .b .z,.a .b .z .a,.a, .b, .z,19,[62,65,112,137,184]⟩,⟨.a .z .e .f,.d .a .z .g,.a, .z, .g,45,[66,89,112,137,186]⟩,⟨.d .a .z .g,.a .b .z .b,.a, .b, .c,33,[64,89,112,137,186]⟩,⟨.d .a .b .c,.a .b .g .f,.a, .b, .c,93,[64,89,112,137,184]⟩,
  ⟨.d .a .b .c,.d .a .b .z,.a, .b, .z,32,[62,89,112,137,184]⟩,⟨.a .z .e .e,.d .a .b .z,.a, .b, .z,44,[62,87,112,137,184]⟩,⟨.d .a .b .z,.a .b .c .a,.a, .b, .z,56,[62,87,110,137,184]⟩,⟨.d .a .a .z,.d .a .b .z,.a, .b, .z,68,[62,87,110,161,184]⟩,⟨.a .b .g .f,.a .b .f .b,.a, .b, .c,92,[160,163,187]⟩,⟨.d .a .z .e,.d .a .b .c,.a, .b, .d,93,[66,91,114,160,163]⟩,
  ⟨.d .a .a .e,.d .a .b .d,.a, .a, .e,81,[66,91,114,139,160]⟩,⟨.a .a .z .f,.d .a .a .e,.a, .a, .e,69,[66,91,114,137,160]⟩,⟨.d .a .a .e,.a .b .c .b,.a, .a, .e,57,[66,91,112,137,160]⟩,⟨.d .a .a .g,.d .a .a .e,.a, .b, .d,45,[65,66,112,137,160]⟩,⟨.d .a .b .d,.d .z .z .f,.a, .b, .d,33,[40,65,112,137,160]⟩,⟨.d .a .a .e,.d .z .z .d,.a, .b, .e,33,[42,91,112,137,160]⟩,
  ⟨.d .a .b .b,.d .a .b .e,.a, .b, .e,45,[41,42,112,137,160]⟩,⟨.d .a .b .e,.d .a .a .c,.a, .b, .e,21,[16,41,112,137,160]⟩,⟨.d .a .b .e,.d .z .a .b,.a, .b, .e,8,[38,41,112,137,160]⟩,⟨.d .a .b .d,.d .a .b .e,.a, .b, .d,20,[38,65,112,137,160]⟩,⟨.d .a .b .d,.a .b .z .a,.a, .b, .d,19,[62,65,112,137,160]⟩,⟨.a .z .e .f,.d .a .a .e,.a, .a, .e,45,[66,89,112,137,160]⟩,
  ⟨.d .a .a .e,.a .b .z .b,.a, .b, .f,33,[64,89,112,137,160]⟩,⟨.d .a .b .f,.d .a .b .d,.a, .b, .d,32,[62,89,112,137,160]⟩,⟨.a .z .e .e,.d .a .b .d,.a, .b, .d,44,[62,87,112,137,160]⟩,⟨.d .a .b .d,.a .b .c .a,.a, .b, .d,56,[62,87,110,137,160]⟩,⟨.a .a .b .a,.a .a .z .e,.a, .b, .f,67,[110,136,159,160]⟩,⟨.d .a .b .f,.d .a .b .d,.a, .b, .g,68,[62,87,110,159,160]⟩,
  ⟨.d .a .b .g,.d .a .b .z,.a, .b, .z,80,[62,87,110,159,184]⟩,⟨.d .a .b .z,.a .b .g .e,.a, .b, .z,92,[62,87,110,159,182]⟩,⟨.a .a .b .z,.a .a .c .d,.a, .b, .g,90,[157,158,182]⟩,⟨.d .a .b .g,.d .a .b .z,.a, .c, .z,79,[62,87,110,157,182]⟩,⟨.d .a .z .a,.a .b .a .e,.a, .z, .a,31,[86,89,136,161,184]⟩,⟨.a .z .g .b,.d .z .g .b,.z, .g, .b,57,[90,113,136,161,186]⟩,
  ⟨.d .z .g .b,.a .b .a .f,.z, .g, .b,45,[88,113,136,161,186]⟩,⟨.d .z .g .b,.a .b .g .f,.z, .g, .b,93,[88,113,136,161,184]⟩,⟨.d .z .g .b,.d .a .z .a,.z, .g, .b,44,[86,113,136,161,184]⟩,⟨.a .z .g .a,.d .z .g .b,.z, .g, .b,56,[86,111,136,161,184]⟩,⟨.d .z .g .b,.d .a .a .z,.a, .z, .a,43,[62,111,136,161,184]⟩,⟨.d .a .z .a,.a .b .d .e,.a, .a, .z,68,[62,111,134,161,184]⟩,
  ⟨.a .a .b .a,.d .a .a .z,.a, .a, .z,80,[62,111,134,159,184]⟩,⟨.d .a .a .z,.a .b .g .e,.a, .a, .z,92,[62,111,134,159,182]⟩,⟨.d .a .b .g,.d .a .a .z,.a, .a, .z,79,[62,111,134,157,182]⟩,⟨.d .a .a .z,.a .b .d .d,.a, .c, .a,67,[62,111,132,157,182]⟩,⟨.d .a .c .z,.d .a .c .a,.a, .c, .a,55,[62,87,132,157,182]⟩,⟨.d .z .g .b,.a .b .d .e,.z, .g, .b,68,[86,111,134,161,184]⟩,
  ⟨.a .a .b .a,.d .z .g .b,.z, .g, .b,80,[86,111,134,159,184]⟩,⟨.d .z .g .b,.a .b .g .e,.z, .g, .b,92,[86,111,134,159,182]⟩,⟨.d .a .b .g,.d .z .g .b,.z, .g, .b,79,[86,111,134,157,182]⟩,⟨.d .z .g .b,.a .b .d .d,.z, .g, .b,67,[86,111,132,157,182]⟩,⟨.a .z .e .d,.a .z .g .z,.a, .c, .b,54,[85,86,110,132]⟩,⟨.d .a .c .b,.d .z .g .b,.a, .c, .c,55,[85,86,132,157,182]⟩,
  ⟨.d .a .c .c,.d .a .c .a,.a, .c, .a,43,[62,85,132,157,182]⟩,⟨.a .z .d .z,.d .a .c .a,.a, .c, .c,42,[61,62,132,157,182]⟩,⟨.a .b .z .b,.d .z .z .f,.a, .c, .d,32,[40,67,89]⟩,⟨.d .a .a .a,.d .a .c .d,.a, .c, .e,33,[40,89,136,161,184]⟩,⟨.d .a .c .e,.d .a .a .b,.a, .a, .b,20,[38,89,136,161,184]⟩,⟨.d .z .z .g,.d .a .a .b,.a, .c, .e,44,[38,63,136,161,184]⟩,
  ⟨.d .a .z .g,.a .b .g .f,.a, .z, .g,93,[66,89,112,137,184]⟩,⟨.d .a .z .g,.d .a .c .d,.a, .c, .f,33,[40,89,112,137,184]⟩,⟨.d .a .c .f,.d .a .b .a,.a, .b, .a,20,[38,89,112,137,184]⟩,⟨.d .z .z .g,.d .a .b .a,.a, .c, .f,44,[38,63,112,137,184]⟩,⟨.d .z .a .c,.a .b .c .a,.a, .c, .g,43,[38,63,110,113]⟩,⟨.d .a .c .f,.d .a .c .g,.a, .c, .f,56,[38,63,110,137,184]⟩,
  ⟨.d .a .c .e,.d .a .c .f,.a, .c, .f,68,[38,63,110,161,184]⟩,⟨.d .a .a .e,.d .a .c .d,.a, .d, .z,33,[40,89,112,137,160]⟩,⟨.d .a .d .z,.d .a .b .e,.a, .b, .e,20,[38,89,112,137,160]⟩,⟨.d .z .z .g,.d .a .b .e,.a, .d, .z,44,[38,63,112,137,160]⟩,⟨.d .a .d .z,.d .a .c .g,.a, .d, .z,56,[38,63,110,137,160]⟩,⟨.d .a .b .f,.d .a .d .z,.a, .d, .a,68,[38,63,110,159,160]⟩,
  ⟨.d .a .d .a,.d .a .c .f,.a, .c, .f,80,[38,63,110,159,184]⟩,⟨.d .a .c .f,.a .b .g .e,.a, .c, .f,92,[38,63,110,159,182]⟩,⟨.d .a .b .g,.d .a .c .f,.a, .d, .a,79,[38,63,110,157,182]⟩,⟨.d .a .z .a,.d .a .c .e,.a, .z, .a,31,[38,111,136,161,184]⟩,⟨.d .a .z .a,.a .b .d .e,.a, .c, .e,68,[38,111,134,161,184]⟩,⟨.a .a .b .a,.d .a .c .e,.a, .c, .e,80,[38,111,134,159,184]⟩,
  ⟨.d .a .c .e,.a .b .g .e,.a, .c, .e,92,[38,111,134,159,182]⟩,⟨.d .a .b .g,.d .a .c .e,.a, .c, .e,79,[38,111,134,157,182]⟩,⟨.d .a .c .e,.a .b .d .d,.a, .d, .b,67,[38,111,132,157,182]⟩,⟨.d .a .d .a,.d .a .d .b,.a, .d, .b,55,[38,63,132,157,182]⟩,⟨.d .a .c .c,.d .a .d .b,.a, .c, .c,31,[38,61,132,157,182]⟩,⟨.d .a .c .c,.a .a .f .d,.a, .d, .b,19,[36,61,132,157,182]⟩,
  ⟨.d .a .d .b,.a .b .g .d,.a, .d, .b,91,[36,61,132,157,180]⟩,⟨.a .z .b .d,.d .a .c .c,.a, .c, .c,30,[37,38,132,157,182]⟩,⟨.d .z .z .d,.d .z .z .a,.z, .z, .a,21,[18,67]⟩,⟨.d .z .z .a,.a .a .e .b,.z, .z, .a,9,[16,41,67]⟩
]
noncomputable def db1 : Bx8 := .n8 (.n8 (.n8 (.lf [26,48]) (.lf [16,41,67]) (.lf [49,70]) (.lf [66,69]) (.lf [42,67]) (.lf [69,90,93]) (.lf [40,65,67]) (.lf [38,63,88])) (.n8 (.lf [41,42,88]) (.lf [16,41,88]) (.lf [17,38,41]) (.lf [38,63,86]) (.lf [10,35,84,109]) (.lf [16,39,86]) (.lf [16,39,88]) (.lf [14,39,86])) (.n8 (.lf [10,35,58,85]) (.lf [13,34,37]) (.lf [34,59,84,109]) (.lf [34,59,82,109]) (.lf [34,59,82,107]) (.lf [33,34,58,80]) (.lf [6,55,78,105,128]) (.lf [10,35,82,109])) (.n8 (.lf [10,35,82,107]) (.lf [9,30,33]) (.lf [30,55,78,105,128]) (.lf [29,55,78,103,126]) (.lf [7,29]) (.lf [6,31,54,103,128]) (.lf [10,35,58,83]) (.lf [51,74,99,124,149])) (.n8 (.lf [29,52,54,79,102]) (.lf [27,50,99,124,149]) (.lf [27,28]) (.lf [29,52,54,103,126]) (.lf [29,52,77,103,126]) (.lf [29,52,77,100,102]) (.lf [77,78,102,124]) (.lf [29,52,77,124,126])) (.n8 (.lf [29,52,77,124,149]) (.lf [27,50,75,122,149]) (.lf [51,74,99,122,149]) (.lf [30,55,78,103,126]) (.lf [72,97,120,122,147]) (.lf [29,52,77,100,125]) (.lf [70,95,118,141,164]) (.lf [27,50,99,122,149])) (.n8 (.lf [50,76,99,100]) (.lf [48,73,120,122,147]) (.lf [26,50,72]) (.lf [66,91,140,165,188]) (.lf [75,101,122,125]) (.lf [48,73,96,145,147]) (.lf [90,115,140,165,188]) (.lf [73,74,98,120])) (.n8 (.lf [49,73,94]) (.lf [165,166,190]) (.lf [86,111,132,157,182]) (.lf [93,94,118,140]) (.lf [96,99,123,145]) (.lf [70,95,118,167,168]) (.lf [161,162,186]) (.lf [95,97,121,142]))) (.n8 (.n8 (.lf [89,90,114,136]) (.lf [38,111,136,161,184]) (.lf [118,120,144,167]) (.lf [70,95,118,165,190]) (.lf [164,167,191]) (.lf [66,91,114,163,186]) (.lf [91,117,138,141]) (.lf [66,89,112,137,184])) (.n8 (.lf [62,111,134,157,182]) (.lf [66,89,136,161,184]) (.lf [38,89,136,161,184]) (.lf [16,41,43]) (.lf [137,138,162,186]) (.lf [66,89,112,137,160]) (.lf [114,140,163,164]) (.lf [65,66,90,112])) (.n8 (.lf [62,87,110,159,182]) (.lf [38,89,112,137,184]) (.lf [41,42,90,112]) (.lf [160,163,187]) (.lf [62,87,110,137,160]) (.lf [38,89,112,137,160]) (.lf [110,136,159,160]) (.lf [157,158,182])) (.n8 (.lf [62,87,110,157,182]) (.lf [62,85,132,157,182]) (.lf [85,86,110,132]) (.lf [37,38,132,157,182]) (.lf [40,67,89]) (.lf [38,111,134,157,182]) (.lf [38,63,110,159,182]) (.lf [38,63,110,113])) (.n8 (.lf [38,63,110,137,160]) (.lf [38,63,110,157,182]) (.lf [36,61,132,157,180]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok0 : eqOptBx (runSteps 6 fl0 axBx db0 steps0) db1 = true := by decide +kernel

noncomputable def steps1 : List St := [
  ⟨.d .a .c .d,.d .z .z .a,.z, .z, .a,20,[16,67,89]⟩,⟨.d .a .a .a,.d .z .z .a,.a, .a, .a,33,[16,89,136,161,184]⟩,⟨.d .a .a .a,.a .a .e .a,.a, .a, .a,8,[14,89,136,161,184]⟩,⟨.d .z .a .a,.a .a .e .a,.z, .a, .a,8,[14,41,88]⟩,⟨.a .z .b .e,.d .z .a .a,.z, .a, .a,20,[14,39,88]⟩,⟨.d .z .a .a,.d .a .a .a,.a, .a, .a,44,[14,39,136,161,184]⟩,
  ⟨.d .a .z .g,.d .z .z .a,.a, .z, .g,33,[16,89,112,137,184]⟩,⟨.d .a .z .g,.a .a .e .a,.a, .z, .g,8,[14,89,112,137,184]⟩,⟨.d .z .a .a,.d .a .z .g,.a, .z, .g,44,[14,39,112,137,184]⟩,⟨.a .b .c .a,.a .b .d .e,.a, .d, .c,55,[87,113,134,137]⟩,⟨.d .z .a .g,.d .a .d .c,.a, .d, .c,43,[14,39,113,134,137]⟩,⟨.d .a .z .g,.d .a .d .c,.a, .z, .g,56,[14,39,134,137,184]⟩,
  ⟨.d .a .a .a,.d .a .z .g,.a, .z, .g,68,[14,39,134,161,184]⟩,⟨.a .a .b .a,.d .a .z .g,.a, .z, .g,80,[14,39,134,159,184]⟩,⟨.d .a .z .g,.a .b .g .e,.a, .z, .g,92,[14,39,134,159,182]⟩,⟨.d .a .b .g,.d .a .z .g,.a, .z, .g,79,[14,39,134,157,182]⟩,⟨.d .a .z .g,.a .b .d .d,.a, .z, .g,67,[14,39,132,157,182]⟩,⟨.d .a .c .c,.d .a .z .g,.a, .z, .g,19,[14,37,132,157,182]⟩,
  ⟨.d .a .z .g,.a .a .e .z,.a, .z, .g,7,[12,37,132,157,182]⟩,⟨.d .a .z .g,.a .b .g .d,.a, .z, .g,91,[12,37,132,157,180]⟩,⟨.d .a .z .g,.d .z .b .a,.a, .c, .c,6,[34,37,132,157,180]⟩,⟨.d .a .d .b,.d .a .c .c,.a, .c, .c,18,[34,61,132,157,180]⟩,⟨.d .a .c .c,.a .a .g .g,.a, .d, .b,17,[58,61,132,157,180]⟩,⟨.d .a .c .a,.a .b .z .z,.a, .c, .a,31,[60,85,132,157,182]⟩,
  ⟨.d .a .c .a,.a .b .g .d,.a, .c, .a,91,[60,85,132,157,180]⟩,⟨.d .a .c .a,.d .a .d .b,.a, .c, .a,30,[58,85,132,157,180]⟩,⟨.d .a .c .a,.a .b .a .c,.a, .d, .b,29,[82,85,132,157,180]⟩,⟨.a .z .g .z,.d .z .g .b,.z, .g, .b,55,[86,109,132,157,182]⟩,⟨.d .z .g .b,.a .b .a .d,.z, .g, .b,43,[84,109,132,157,182]⟩,⟨.d .z .g .b,.a .b .g .d,.z, .g, .b,91,[84,109,132,157,180]⟩,
  ⟨.d .z .g .b,.d .a .d .b,.z, .g, .b,42,[82,109,132,157,180]⟩,⟨.a .z .f .g,.d .z .g .b,.z, .g, .b,54,[82,107,132,157,180]⟩,⟨.a .z .e .c,.d .a .c .a,.a, .c, .a,42,[58,83,132,157,180]⟩,⟨.d .z .g .b,.d .a .c .a,.a, .c, .a,41,[58,107,132,157,180]⟩,⟨.d .a .c .a,.a .b .d .c,.a, .d, .b,66,[58,107,130,157,180]⟩,⟨.a .a .a .g,.d .a .d .b,.a, .d, .c,78,[58,107,130,155,180]⟩,
  ⟨.d .a .d .c,.a .b .g .c,.a, .d, .c,90,[58,107,130,155,178]⟩,⟨.a .a .a .f,.a .a .c .b,.a, .d, .d,88,[153,154,178]⟩,⟨.d .a .d .d,.d .a .d .c,.a, .d, .c,77,[58,107,130,153,178]⟩,⟨.a .b .d .b,.a .b .b .f,.a, .d, .e,64,[104,107,131,153]⟩,⟨.d .a .d .c,.d .a .d .e,.a, .d, .c,65,[58,104,107,153,178]⟩,⟨.a .b .d .d,.a .b .c .z,.a, .d, .f,66,[108,111,135,157]⟩,
  ⟨.d .a .a .z,.d .a .d .f,.a, .a, .z,67,[62,108,111,157,182]⟩,⟨.d .a .c .z,.d .a .a .z,.a, .a, .z,55,[62,87,108,157,182]⟩,⟨.a .z .d .z,.a .z .e .d,.a, .c, .z,42,[61,62,86,108]⟩,⟨.d .a .c .z,.d .a .a .z,.a, .d, .g,43,[61,62,108,157,182]⟩,⟨.d .a .c .e,.d .a .d .f,.a, .c, .e,67,[38,108,111,157,182]⟩,⟨.d .a .d .a,.d .a .c .e,.a, .d, .a,55,[38,63,108,157,182]⟩,
  ⟨.d .a .d .g,.d .a .d .a,.a, .d, .a,31,[38,61,108,157,182]⟩,⟨.d .a .d .a,.a .a .f .d,.a, .d, .a,19,[36,61,108,157,182]⟩,⟨.d .a .d .a,.a .b .g .d,.a, .d, .a,91,[36,61,108,157,180]⟩,⟨.a .z .e .e,.d .z .z .g,.a, .d, .g,31,[38,87,88]⟩,⟨.d .a .d .g,.d .a .a .b,.a, .a, .b,44,[38,87,136,161,184]⟩,⟨.d .a .d .g,.d .a .b .a,.a, .b, .a,44,[38,87,112,137,184]⟩,
  ⟨.d .a .b .a,.a .b .c .a,.a, .b, .a,56,[38,87,110,137,184]⟩,⟨.d .a .a .b,.d .a .b .a,.a, .a, .b,68,[38,87,110,161,184]⟩,⟨.d .a .d .g,.d .a .b .e,.a, .b, .a,44,[38,87,112,137,160]⟩,⟨.d .a .b .a,.a .b .c .a,.a, .b, .a,56,[38,87,110,137,160]⟩,⟨.d .a .b .f,.d .a .b .a,.a, .b, .e,68,[38,87,110,159,160]⟩,⟨.d .a .b .e,.d .a .a .b,.a, .a, .b,80,[38,87,110,159,184]⟩,
  ⟨.d .a .a .b,.a .b .g .e,.a, .a, .b,92,[38,87,110,159,182]⟩,⟨.d .a .b .g,.d .a .a .b,.a, .b, .e,79,[38,87,110,157,182]⟩,⟨.d .a .b .e,.d .a .c .e,.a, .b, .e,55,[38,87,108,157,182]⟩,⟨.d .a .c .z,.d .z .a .c,.z, .a, .c,31,[38,61,86,108]⟩,⟨.a .z .b .d,.d .z .a .c,.z, .a, .c,30,[37,38,86,108]⟩,⟨.d .z .a .c,.d .a .b .e,.a, .b, .e,43,[37,38,108,157,182]⟩,
  ⟨.d .a .z .a,.d .a .a .a,.a, .z, .a,19,[14,111,136,161,184]⟩,⟨.d .a .z .a,.a .b .d .e,.a, .z, .a,68,[14,111,134,161,184]⟩,⟨.a .a .b .a,.d .a .z .a,.a, .z, .a,80,[14,111,134,159,184]⟩,⟨.d .a .z .a,.a .b .g .e,.a, .z, .a,92,[14,111,134,159,182]⟩,⟨.d .a .b .g,.d .a .z .a,.a, .z, .a,79,[14,111,134,157,182]⟩,⟨.d .a .z .a,.d .a .d .f,.a, .z, .a,67,[14,108,111,157,182]⟩,
  ⟨.d .z .f .f,.d .z .f .c,.z, .f, .c,45,[66,115,140,165,188]⟩,⟨.d .z .f .c,.a .b .d .g,.z, .f, .c,70,[66,115,138,165,188]⟩,⟨.a .a .b .c,.d .z .f .c,.z, .f, .c,82,[66,115,138,163,188]⟩,⟨.d .z .f .c,.a .b .g .g,.z, .f, .c,94,[66,115,138,163,186]⟩,⟨.d .z .g .f,.d .z .f .c,.z, .f, .c,81,[66,115,138,161,186]⟩,⟨.a .b .d .f,.a .b .c .b,.z, .f, .f,68,[112,115,139,161]⟩,
  ⟨.d .z .f .c,.d .z .f .f,.z, .f, .c,69,[66,112,115,161,186]⟩,⟨.d .z .g .f,.d .a .z .e,.z, .f, .f,81,[66,91,114,161,186]⟩,⟨.d .z .f .f,.d .z .f .c,.z, .f, .c,57,[66,91,112,161,186]⟩,⟨.a .z .e .f,.d .z .f .c,.z, .f, .c,45,[66,89,112,161,186]⟩,⟨.d .z .f .c,.a .b .g .f,.z, .f, .c,93,[66,89,112,161,184]⟩,⟨.d .z .f .c,.d .z .z .a,.z, .f, .c,33,[16,89,112,161,184]⟩,
  ⟨.d .z .f .c,.a .a .e .a,.z, .f, .c,8,[14,89,112,161,184]⟩,⟨.d .z .a .a,.d .z .f .c,.z, .f, .c,44,[14,39,112,161,184]⟩,⟨.d .z .a .g,.a .b .c .a,.z, .a, .g,43,[14,39,110,113]⟩,⟨.d .z .f .c,.d .z .a .g,.z, .f, .c,56,[14,39,110,161,184]⟩,⟨.d .a .a .e,.d .z .z .a,.z, .f, .f,33,[16,89,112,137,160]⟩,⟨.d .z .f .f,.a .a .e .a,.z, .f, .f,8,[14,89,112,137,160]⟩,
  ⟨.d .z .a .a,.d .z .f .f,.z, .f, .f,44,[14,39,112,137,160]⟩,⟨.d .z .f .f,.d .z .a .g,.z, .f, .f,56,[14,39,110,137,160]⟩,⟨.d .a .b .f,.d .z .f .f,.a, .z, .e,68,[14,39,110,159,160]⟩,⟨.d .a .z .e,.d .z .f .c,.z, .f, .c,80,[14,39,110,159,184]⟩,⟨.d .z .f .c,.a .b .g .e,.z, .f, .c,92,[14,39,110,159,182]⟩,⟨.d .a .b .g,.d .z .f .c,.a, .z, .e,79,[14,39,110,157,182]⟩,
  ⟨.d .a .z .e,.d .a .z .a,.a, .z, .a,55,[14,39,108,157,182]⟩,⟨.d .a .b .e,.d .a .z .a,.a, .z, .a,19,[14,37,108,157,182]⟩,⟨.d .a .z .a,.a .a .e .z,.a, .z, .a,7,[12,37,108,157,182]⟩,⟨.d .a .z .a,.a .b .g .d,.a, .z, .a,91,[12,37,108,157,180]⟩,⟨.d .a .z .a,.d .z .b .a,.a, .z, .e,6,[34,37,108,157,180]⟩,⟨.d .a .d .a,.d .a .z .e,.a, .z, .e,18,[34,61,108,157,180]⟩,
  ⟨.d .a .z .e,.a .a .g .g,.a, .a, .a,17,[58,61,108,157,180]⟩,⟨.a .z .e .d,.d .a .a .z,.a, .a, .z,43,[62,85,108,157,182]⟩,⟨.d .a .a .z,.a .b .z .z,.a, .a, .z,31,[60,85,108,157,182]⟩,⟨.d .a .a .z,.a .b .g .d,.a, .a, .z,91,[60,85,108,157,180]⟩,⟨.d .a .a .z,.d .a .a .a,.a, .a, .z,30,[58,85,108,157,180]⟩,⟨.a .z .e .c,.d .a .a .z,.a, .a, .z,42,[58,83,108,157,180]⟩,
  ⟨.d .a .a .z,.a .b .b .g,.a, .a, .z,54,[58,83,106,157,180]⟩,⟨.a .b .g .d,.a .b .f .z,.a, .a, .a,90,[156,159,183]⟩,⟨.d .a .b .z,.d .a .a .a,.a, .a, .e,91,[62,87,110,156,159]⟩,⟨.a .a .z .e,.d .a .b .d,.a, .b, .z,68,[62,87,110,135,160]⟩,⟨.d .a .b .z,.a .b .f .a,.a, .b, .z,80,[62,87,110,135,158]⟩,⟨.d .a .b .z,.d .a .a .e,.a, .a, .e,79,[62,87,110,135,156]⟩,
  ⟨.a .a .z .d,.d .a .a .e,.a, .a, .e,67,[62,87,110,133,156]⟩,⟨.d .a .a .e,.a .b .c .z,.a, .a, .e,55,[62,87,108,133,156]⟩,⟨.d .a .c .z,.d .a .a .e,.a, .b, .z,43,[61,62,108,133,156]⟩,⟨.d .a .c .f,.d .a .a .a,.a, .b, .d,91,[38,63,110,156,159]⟩,⟨.a .a .z .e,.d .a .d .z,.a, .b, .e,68,[38,63,110,135,160]⟩,⟨.d .a .b .e,.a .b .f .a,.a, .b, .e,80,[38,63,110,135,158]⟩,
  ⟨.d .a .b .e,.d .a .b .d,.a, .b, .d,79,[38,63,110,135,156]⟩,⟨.a .a .z .d,.d .a .b .d,.a, .b, .d,67,[38,63,110,133,156]⟩,⟨.d .a .b .d,.a .b .c .z,.a, .b, .d,55,[38,63,108,133,156]⟩,⟨.d .a .b .z,.d .a .b .d,.a, .b, .z,31,[38,61,108,133,156]⟩,⟨.d .a .b .z,.a .a .f .d,.a, .b, .z,19,[36,61,108,133,156]⟩,⟨.d .a .a .b,.d .a .a .a,.a, .a, .b,91,[38,87,110,156,159]⟩,
  ⟨.a .a .z .e,.d .a .b .a,.a, .b, .a,68,[38,87,110,135,160]⟩,⟨.d .a .b .a,.a .b .f .a,.a, .b, .a,80,[38,87,110,135,158]⟩,⟨.d .a .b .a,.d .a .a .b,.a, .a, .b,79,[38,87,110,135,156]⟩,⟨.a .a .z .d,.d .a .a .b,.a, .a, .b,67,[38,87,110,133,156]⟩,⟨.d .a .a .b,.a .b .c .z,.a, .a, .b,55,[38,87,108,133,156]⟩,⟨.d .z .a .c,.d .a .a .b,.a, .a, .b,43,[37,38,108,133,156]⟩,
  ⟨.d .z .f .c,.d .a .a .a,.z, .f, .c,91,[14,39,110,156,159]⟩,⟨.a .a .z .e,.d .z .f .f,.z, .f, .f,68,[14,39,110,135,160]⟩,⟨.d .z .f .f,.a .b .f .a,.z, .f, .f,80,[14,39,110,135,158]⟩,⟨.d .z .f .f,.d .z .f .c,.z, .f, .c,79,[14,39,110,135,156]⟩,⟨.a .a .z .d,.d .z .f .c,.z, .f, .c,67,[14,39,110,133,156]⟩,⟨.d .z .f .c,.a .b .c .z,.z, .f, .c,55,[14,39,108,133,156]⟩,
  ⟨.d .a .a .b,.d .z .f .c,.z, .f, .c,19,[14,37,108,133,156]⟩,⟨.d .z .f .c,.a .a .e .z,.z, .f, .c,7,[12,37,108,133,156]⟩,⟨.d .z .f .c,.d .z .b .a,.z, .f, .f,6,[34,37,108,133,156]⟩,⟨.d .a .b .z,.d .z .f .f,.z, .f, .f,18,[34,61,108,133,156]⟩,⟨.d .z .f .f,.a .a .g .g,.a, .a, .b,17,[58,61,108,133,156]⟩,⟨.a .z .e .d,.d .a .a .e,.a, .a, .e,43,[62,85,108,133,156]⟩,
  ⟨.d .a .a .e,.a .b .z .z,.a, .a, .e,31,[60,85,108,133,156]⟩,⟨.d .a .a .e,.d .a .a .b,.a, .a, .b,30,[58,85,108,133,156]⟩,⟨.a .z .e .c,.d .a .a .b,.a, .a, .b,42,[58,83,108,133,156]⟩,⟨.d .a .a .b,.a .b .b .g,.a, .a, .b,54,[58,83,106,133,156]⟩,⟨.a .a .a .g,.a .a .z .c,.a, .a, .e,65,[106,132,155,156]⟩,⟨.d .a .a .e,.d .a .a .b,.a, .b, .z,66,[58,83,106,155,156]⟩,
  ⟨.d .a .b .z,.d .a .a .z,.a, .b, .z,78,[58,83,106,155,180]⟩,⟨.d .a .b .z,.a .b .g .c,.a, .b, .z,90,[58,83,106,155,178]⟩,⟨.d .a .d .d,.d .a .b .z,.a, .b, .a,77,[58,83,106,153,178]⟩,⟨.d .a .b .a,.d .a .d .c,.a, .b, .a,53,[58,83,104,153,178]⟩,⟨.a .z .c .f,.a .z .e .b,.a, .b, .d,40,[57,58,82,104]⟩,⟨.d .a .b .d,.d .a .b .a,.a, .b, .e,41,[57,58,104,153,178]⟩,
  ⟨.a .z .c .g,.d .a .c .c,.a, .b, .f,30,[34,59,132,157,180]⟩,⟨.d .a .c .a,.d .a .b .f,.a, .b, .f,29,[34,107,132,157,180]⟩,⟨.d .a .b .f,.a .b .d .c,.a, .c, .a,66,[34,107,130,157,180]⟩,⟨.a .a .a .g,.d .a .c .a,.a, .c, .c,78,[34,107,130,155,180]⟩,⟨.d .a .c .c,.a .b .g .c,.a, .c, .c,90,[34,107,130,155,178]⟩,⟨.d .a .d .d,.d .a .c .c,.a, .c, .c,77,[34,107,130,153,178]⟩,
  ⟨.d .a .c .c,.d .a .d .e,.a, .c, .c,65,[34,104,107,153,178]⟩,⟨.a .z .c .g,.d .a .z .e,.a, .z, .e,30,[34,59,108,157,180]⟩,⟨.a .b .a .c,.a .b .b .g,.a, .c, .e,41,[59,85,106,109]⟩,⟨.d .z .b .b,.d .a .c .e,.z, .b, .b,42,[34,59,106,109]⟩,⟨.d .a .z .e,.d .z .b .b,.a, .z, .e,54,[34,59,106,157,180]⟩,⟨.a .z .c .g,.d .z .f .f,.z, .f, .f,30,[34,59,108,133,156]⟩,
  ⟨.d .z .f .f,.d .z .b .b,.z, .f, .f,54,[34,59,106,133,156]⟩,⟨.d .a .a .e,.d .z .f .f,.a, .c, .e,66,[34,59,106,155,156]⟩,⟨.d .a .c .e,.d .a .z .e,.a, .c, .e,78,[34,59,106,155,180]⟩,⟨.d .a .c .e,.a .b .g .c,.a, .c, .e,90,[34,59,106,155,178]⟩,⟨.d .a .d .d,.d .a .c .e,.a, .c, .f,77,[34,59,106,153,178]⟩,⟨.d .a .c .f,.d .a .c .c,.a, .c, .c,53,[34,59,104,153,178]⟩,
  ⟨.d .a .b .e,.d .a .c .c,.a, .b, .e,29,[34,57,104,153,178]⟩,⟨.d .a .b .e,.a .a .f .b,.a, .c, .c,17,[32,57,104,153,178]⟩,⟨.d .a .c .c,.a .b .g .b,.a, .c, .c,89,[32,57,104,153,176]⟩,⟨.a .z .b .b,.d .a .b .e,.a, .b, .e,28,[33,34,104,153,178]⟩,⟨.d .a .z .g,.a .a .d .g,.a, .z, .g,6,[10,37,132,157,180]⟩,⟨.a .z .b .c,.d .a .z .g,.a, .z, .g,18,[10,35,132,157,180]⟩,
  ⟨.d .a .b .f,.d .a .z .g,.a, .z, .g,17,[10,107,132,157,180]⟩,⟨.d .a .z .g,.a .b .d .c,.a, .z, .g,66,[10,107,130,157,180]⟩,⟨.a .a .a .g,.d .a .z .g,.a, .b, .f,78,[10,107,130,155,180]⟩,⟨.d .a .b .f,.a .b .g .c,.a, .b, .f,90,[10,107,130,155,178]⟩,⟨.d .a .d .d,.d .a .b .f,.a, .b, .f,77,[10,107,130,153,178]⟩,⟨.d .a .b .f,.d .a .d .e,.a, .b, .f,65,[10,104,107,153,178]⟩,
  ⟨.d .a .z .a,.a .a .d .g,.a, .z, .a,6,[10,37,108,157,180]⟩,⟨.a .z .b .c,.d .a .z .a,.a, .z, .a,18,[10,35,108,157,180]⟩,⟨.d .z .b .g,.a .b .b .g,.a, .c, .f,41,[10,35,106,109]⟩,⟨.d .a .z .a,.d .a .c .f,.a, .z, .a,54,[10,35,106,157,180]⟩,⟨.d .z .f .c,.a .a .d .g,.z, .f, .c,6,[10,37,108,133,156]⟩,⟨.a .z .b .c,.d .z .f .c,.z, .f, .c,18,[10,35,108,133,156]⟩,
  ⟨.d .z .f .c,.d .a .c .f,.z, .f, .c,54,[10,35,106,133,156]⟩,⟨.d .a .a .e,.d .z .f .c,.a, .a, .e,66,[10,35,106,155,156]⟩,⟨.d .a .a .e,.d .a .z .a,.a, .a, .e,78,[10,35,106,155,180]⟩,⟨.d .a .a .e,.a .b .g .c,.a, .a, .e,90,[10,35,106,155,178]⟩,⟨.d .a .d .d,.d .a .a .e,.a, .d, .z,77,[10,35,106,153,178]⟩,⟨.d .a .d .z,.d .a .b .f,.a, .b, .f,53,[10,35,104,153,178]⟩,
  ⟨.d .a .b .e,.d .a .b .f,.a, .b, .e,17,[10,33,104,153,178]⟩,⟨.d .a .b .e,.a .a .d .f,.a, .b, .e,5,[8,33,104,153,178]⟩,⟨.d .a .b .e,.a .b .g .b,.a, .b, .e,89,[8,33,104,153,176]⟩,⟨.d .a .b .e,.d .z .c .a,.a, .b, .f,4,[30,33,104,153,176]⟩,⟨.d .a .c .c,.d .a .b .f,.a, .b, .f,16,[30,57,104,153,176]⟩,⟨.d .a .b .f,.a .a .g .e,.a, .c, .c,15,[54,57,104,153,176]⟩,
  ⟨.a .z .e .b,.d .a .b .a,.a, .b, .a,41,[58,81,104,153,178]⟩,⟨.d .a .b .a,.a .a .g .f,.a, .b, .a,29,[56,81,104,153,178]⟩,⟨.d .a .b .a,.a .b .g .b,.a, .b, .a,89,[56,81,104,153,176]⟩,⟨.d .a .b .a,.d .a .c .c,.a, .b, .a,28,[54,81,104,153,176]⟩,⟨.a .z .e .a,.d .a .b .a,.a, .b, .a,40,[54,79,104,153,176]⟩,⟨.a .z .c .e,.d .a .b .f,.a, .b, .f,28,[30,55,104,153,176]⟩,
  ⟨.d .a .b .a,.d .a .b .f,.a, .b, .f,27,[30,79,104,153,176]⟩,⟨.d .a .b .f,.a .b .b .e,.a, .c, .c,52,[30,79,102,153,176]⟩,⟨.d .a .a .z,.d .a .d .b,.a, .a, .z,53,[58,83,130,157,180]⟩,⟨.a .a .a .g,.d .a .a .z,.a, .a, .z,78,[58,83,130,155,180]⟩,⟨.d .a .a .z,.a .b .g .c,.a, .a, .z,90,[58,83,130,155,178]⟩,⟨.d .a .d .d,.d .a .a .z,.a, .d, .z,77,[58,83,130,153,178]⟩,
  ⟨.d .a .d .z,.a .b .d .b,.a, .d, .z,65,[58,83,128,153,178]⟩,⟨.d .z .g .b,.a .b .d .c,.z, .g, .b,66,[82,107,130,157,180]⟩,⟨.a .a .a .g,.d .z .g .b,.z, .g, .b,78,[82,107,130,155,180]⟩,⟨.d .z .g .b,.a .b .g .c,.z, .g, .b,90,[82,107,130,155,178]⟩,⟨.d .a .d .d,.d .z .g .b,.z, .g, .b,77,[82,107,130,153,178]⟩,⟨.d .z .g .b,.a .b .d .b,.z, .g, .b,65,[82,107,128,153,178]⟩,
  ⟨.a .z .e .b,.a .z .f .f,.a, .d, .a,52,[81,82,106,128]⟩,⟨.d .a .d .a,.d .z .g .b,.a, .d, .b,53,[81,82,128,153,178]⟩,⟨.d .a .d .b,.d .a .d .z,.a, .d, .z,41,[58,81,128,153,178]⟩,⟨.a .z .c .f,.d .a .d .z,.a, .d, .b,40,[57,58,128,153,178]⟩,⟨.d .a .z .e,.d .a .c .a,.a, .z, .e,53,[34,59,130,157,180]⟩,⟨.a .a .a .g,.d .a .z .e,.a, .z, .e,78,[34,59,130,155,180]⟩,
  ⟨.d .a .z .e,.a .b .g .c,.a, .z, .e,90,[34,59,130,155,178]⟩,⟨.d .a .d .d,.d .a .z .e,.a, .c, .a,77,[34,59,130,153,178]⟩,⟨.d .a .c .a,.a .b .d .b,.a, .c, .a,65,[34,59,128,153,178]⟩,⟨.d .a .d .b,.d .a .c .a,.a, .c, .a,29,[34,57,128,153,178]⟩,⟨.d .a .c .a,.a .a .f .b,.a, .d, .b,17,[32,57,128,153,178]⟩,⟨.d .a .d .b,.a .b .g .b,.a, .d, .b,89,[32,57,128,153,176]⟩,
  ⟨.a .z .b .b,.d .a .c .a,.a, .c, .a,28,[33,34,128,153,178]⟩,⟨.d .a .z .a,.d .a .z .g,.a, .z, .a,53,[10,35,130,157,180]⟩,⟨.a .a .a .g,.d .a .z .a,.a, .z, .a,78,[10,35,130,155,180]⟩,⟨.d .a .z .a,.a .b .g .c,.a, .z, .a,90,[10,35,130,155,178]⟩,⟨.d .a .d .d,.d .a .z .a,.a, .z, .g,77,[10,35,130,153,178]⟩,⟨.d .a .z .g,.a .b .d .b,.a, .z, .g,65,[10,35,128,153,178]⟩,
  ⟨.d .a .c .a,.d .a .z .g,.a, .z, .g,17,[10,33,128,153,178]⟩,⟨.d .a .z .g,.a .a .d .f,.a, .z, .g,5,[8,33,128,153,178]⟩,⟨.d .a .z .g,.a .b .g .b,.a, .z, .g,89,[8,33,128,153,176]⟩,⟨.d .a .z .g,.d .z .c .a,.a, .c, .a,4,[30,33,128,153,176]⟩,⟨.d .a .d .b,.d .a .c .a,.a, .c, .a,16,[30,57,128,153,176]⟩,⟨.d .a .c .a,.a .a .g .e,.a, .d, .b,15,[54,57,128,153,176]⟩,
  ⟨.d .a .d .z,.a .a .g .f,.a, .d, .z,29,[56,81,128,153,178]⟩,⟨.d .a .d .z,.a .b .g .b,.a, .d, .z,89,[56,81,128,153,176]⟩,⟨.d .a .d .z,.d .a .d .b,.a, .d, .z,28,[54,81,128,153,176]⟩,⟨.d .a .d .z,.a .b .a .a,.a, .d, .b,27,[78,81,128,153,176]⟩,⟨.a .z .f .f,.d .z .g .b,.z, .g, .b,53,[82,105,128,153,178]⟩,⟨.d .z .g .b,.a .b .a .b,.z, .g, .b,41,[80,105,128,153,178]⟩,
  ⟨.d .z .g .b,.a .b .g .b,.z, .g, .b,89,[80,105,128,153,176]⟩,⟨.d .z .g .b,.d .a .d .b,.z, .g, .b,40,[78,105,128,153,176]⟩,⟨.a .z .f .e,.d .z .g .b,.z, .g, .b,52,[78,103,128,153,176]⟩,⟨.a .z .e .a,.d .a .d .z,.a, .d, .z,40,[54,79,128,153,176]⟩,⟨.d .z .g .b,.d .a .d .z,.a, .d, .z,39,[54,103,128,153,176]⟩,⟨.a .z .c .e,.d .a .c .a,.a, .c, .a,28,[30,55,128,153,176]⟩,
  ⟨.d .a .d .z,.d .a .c .a,.a, .d, .b,27,[30,103,128,153,176]⟩,⟨.d .a .d .b,.a .b .d .a,.a, .d, .c,64,[30,103,126,153,176]⟩,⟨.d .a .c .c,.d .a .d .c,.a, .c, .c,51,[30,79,126,153,176]⟩,⟨.a .a .a .e,.d .a .c .c,.a, .c, .c,76,[30,79,126,151,176]⟩,⟨.a .a .z .b,.d .a .d .d,.a, .d, .e,76,[129,130,154,178]⟩,⟨.d .a .d .e,.d .a .a .z,.a, .a, .z,77,[58,83,129,130,178]⟩,
  ⟨.d .a .a .z,.a .b .g .b,.a, .a, .z,89,[58,83,129,130,176]⟩,⟨.d .a .b .z,.a .b .g .b,.a, .d, .f,89,[58,83,106,155,176]⟩,⟨.a .a .z .c,.d .a .a .b,.a, .a, .b,66,[58,83,106,131,156]⟩,⟨.d .a .a .b,.a .b .e .g,.a, .a, .b,78,[58,83,106,131,154]⟩,⟨.d .a .a .b,.d .a .d .f,.a, .d, .f,77,[58,83,106,131,176]⟩,⟨.d .a .a .z,.d .a .d .f,.a, .a, .z,65,[58,83,106,129,176]⟩,
  ⟨.d .a .a .z,.a .b .b .f,.a, .a, .z,53,[58,83,104,129,176]⟩,⟨.d .a .b .d,.d .a .a .z,.a, .d, .f,41,[57,58,104,129,176]⟩,⟨.d .a .d .e,.d .a .z .e,.a, .z, .e,77,[34,59,129,130,178]⟩,⟨.d .a .z .e,.a .b .g .b,.a, .z, .e,89,[34,59,129,130,176]⟩,⟨.d .a .c .e,.a .b .g .b,.a, .e, .z,89,[34,59,106,155,176]⟩,⟨.a .a .z .c,.d .z .f .f,.z, .f, .f,66,[34,59,106,131,156]⟩,
  ⟨.d .z .f .f,.a .b .e .g,.z, .f, .f,78,[34,59,106,131,154]⟩,⟨.d .z .f .f,.d .a .e .z,.a, .e, .z,77,[34,59,106,131,176]⟩,⟨.d .a .z .e,.d .a .e .z,.a, .z, .e,65,[34,59,106,129,176]⟩,⟨.d .a .z .e,.a .b .b .f,.a, .e, .z,53,[34,59,104,129,176]⟩,⟨.d .a .d .f,.d .a .e .z,.a, .d, .f,29,[34,57,104,129,176]⟩,⟨.d .a .d .f,.a .a .f .b,.a, .e, .z,17,[32,57,104,129,176]⟩,
  ⟨.a .z .b .b,.d .a .d .f,.a, .d, .f,28,[33,34,104,129,176]⟩,⟨.d .a .d .e,.d .a .z .a,.a, .z, .a,77,[10,35,129,130,178]⟩,⟨.d .a .z .a,.a .b .g .b,.a, .z, .a,89,[10,35,129,130,176]⟩,⟨.d .a .a .e,.a .b .g .b,.a, .e, .a,89,[10,35,106,155,176]⟩,⟨.a .a .z .c,.d .z .f .c,.z, .f, .c,66,[10,35,106,131,156]⟩,⟨.d .z .f .c,.a .b .e .g,.z, .f, .c,78,[10,35,106,131,154]⟩,
  ⟨.d .z .f .c,.d .a .e .a,.a, .e, .a,77,[10,35,106,131,176]⟩,⟨.d .a .z .a,.d .a .e .a,.a, .z, .a,65,[10,35,106,129,176]⟩,⟨.d .a .z .a,.a .b .b .f,.a, .e, .a,53,[10,35,104,129,176]⟩,⟨.d .a .d .f,.d .a .e .a,.a, .d, .f,17,[10,33,104,129,176]⟩,⟨.d .a .d .f,.a .a .d .f,.a, .d, .f,5,[8,33,104,129,176]⟩,⟨.d .a .d .f,.d .z .c .a,.a, .e, .a,4,[30,33,104,129,176]⟩,
  ⟨.d .a .e .z,.d .a .e .a,.a, .e, .z,16,[30,57,104,129,176]⟩,⟨.d .a .e .z,.a .a .g .e,.a, .e, .a,15,[54,57,104,129,176]⟩,⟨.a .z .e .b,.d .a .a .z,.a, .a, .z,41,[58,81,104,129,176]⟩,⟨.d .a .a .z,.a .a .g .f,.a, .a, .z,29,[56,81,104,129,176]⟩,⟨.d .a .a .z,.d .a .e .a,.a, .a, .z,28,[54,81,104,129,176]⟩,⟨.a .z .e .a,.d .a .a .z,.a, .a, .z,40,[54,79,104,129,176]⟩,
  ⟨.a .z .c .e,.d .a .e .z,.a, .e, .z,28,[30,55,104,129,176]⟩,⟨.d .a .a .z,.d .a .e .z,.a, .e, .z,27,[30,79,104,129,176]⟩,⟨.d .a .e .z,.a .b .b .e,.a, .e, .a,52,[30,79,102,129,176]⟩,⟨.a .a .z .a,.d .a .e .a,.a, .e, .a,64,[30,79,102,127,176]⟩,⟨.d .a .c .c,.d .a .e .a,.a, .e, .a,63,[30,79,102,151,176]⟩,⟨.d .a .e .a,.a .b .g .a,.a, .e, .a,88,[30,79,102,151,174]⟩,
  ⟨.a .a .a .d,.a .a .c .z,.a, .e, .b,86,[149,150,174]⟩,⟨.d .a .e .b,.d .a .e .a,.a, .e, .c,75,[30,79,102,149,174]⟩,⟨.a .a .a .e,.d .a .d .c,.a, .d, .c,76,[30,103,126,151,176]⟩,⟨.d .a .d .c,.a .b .g .a,.a, .d, .c,88,[30,103,126,151,174]⟩,⟨.d .a .e .b,.d .a .d .c,.a, .d, .c,75,[30,103,126,149,174]⟩,⟨.a .b .d .z,.a .b .b .d,.a, .e, .d,62,[100,103,127,149]⟩,
  ⟨.d .a .d .c,.d .a .e .d,.a, .d, .c,63,[30,100,103,149,174]⟩,⟨.d .a .e .c,.d .a .d .c,.a, .d, .c,51,[30,79,100,149,174]⟩,⟨.d .a .d .c,.a .b .a .z,.a, .e, .c,50,[30,76,79,149,174]⟩,⟨.a .b .b .e,.a .b .d .a,.a, .e, .e,51,[79,105,126,129]⟩,⟨.d .a .e .z,.d .a .e .e,.a, .e, .f,52,[30,79,126,129,176]⟩,⟨.a .b .b .f,.a .b .a .b,.a, .e, .g,52,[80,83,107,129]⟩,
  ⟨.d .z .b .d,.d .a .e .g,.z, .b, .d,41,[34,59,80,107,129]⟩,⟨.d .a .z .e,.d .z .b .d,.a, .z, .e,53,[34,59,80,129,176]⟩,⟨.d .z .b .e,.d .a .z .e,.a, .f, .z,29,[33,34,80,129,176]⟩,⟨.d .z .c .z,.d .a .e .g,.a, .e, .g,41,[10,35,80,107,129]⟩,⟨.d .a .z .a,.d .a .e .g,.a, .f, .a,53,[10,35,80,129,176]⟩,⟨.d .a .f .z,.d .a .f .a,.a, .f, .z,17,[10,33,80,129,176]⟩,
  ⟨.d .a .f .z,.a .a .d .f,.a, .f, .z,5,[8,33,80,129,176]⟩,⟨.d .a .f .z,.d .z .c .a,.a, .f, .a,4,[30,33,80,129,176]⟩,⟨.a .z .c .f,.d .a .z .e,.a, .z, .e,29,[34,57,80,129,176]⟩,⟨.d .a .z .e,.a .a .f .b,.a, .z, .e,17,[32,57,80,129,176]⟩,⟨.d .a .z .e,.d .a .f .a,.a, .z, .e,16,[30,57,80,129,176]⟩,⟨.a .z .c .e,.d .a .z .e,.a, .z, .e,28,[30,55,80,129,176]⟩,
  ⟨.d .a .z .e,.a .b .a .a,.a, .f, .a,40,[30,55,78,129,176]⟩,⟨.d .a .f .a,.d .a .e .f,.a, .e, .f,39,[30,55,126,129,176]⟩,⟨.d .a .c .a,.d .a .e .f,.a, .e, .f,64,[30,55,126,153,176]⟩,⟨.a .a .a .e,.d .a .e .f,.a, .e, .f,76,[30,55,126,151,176]⟩,⟨.a .a .z .a,.a .z .f .e,.a, .f, .b,51,[78,104,127,128]⟩,⟨.d .a .f .b,.d .z .c .b,.z, .c, .b,52,[30,55,78,127,128]⟩,
  ⟨.d .z .c .b,.d .a .f .a,.a, .f, .a,64,[30,55,78,127,176]⟩,⟨.d .a .e .f,.d .a .f .a,.a, .f, .a,63,[30,55,78,151,176]⟩,⟨.d .a .f .a,.a .b .g .a,.a, .f, .a,88,[30,55,78,151,174]⟩,⟨.d .a .e .b,.d .a .f .a,.a, .f, .c,75,[30,55,78,149,174]⟩,⟨.d .a .f .c,.d .a .e .c,.a, .e, .c,39,[30,55,76,149,174]⟩,⟨.a .z .c .d,.d .a .e .c,.a, .e, .c,27,[30,53,76,149,174]⟩,
  ⟨.d .a .e .c,.a .a .f .z,.a, .e, .c,15,[28,53,76,149,174]⟩,⟨.d .a .b .e,.a .a .d .e,.a, .b, .e,4,[6,33,104,153,176]⟩,⟨.a .z .b .a,.d .a .b .e,.a, .b, .e,16,[6,31,104,153,176]⟩,⟨.d .a .b .f,.d .a .b .e,.a, .b, .e,15,[6,79,104,153,176]⟩,⟨.d .a .b .e,.a .b .b .e,.a, .b, .e,52,[6,79,102,153,176]⟩,⟨.d .a .z .g,.a .a .d .e,.a, .z, .g,4,[6,33,128,153,176]⟩,
  ⟨.a .z .b .a,.d .a .z .g,.a, .z, .g,16,[6,31,128,153,176]⟩,⟨.d .a .d .b,.d .a .z .g,.a, .b, .f,15,[6,103,128,153,176]⟩,⟨.d .a .b .f,.a .b .d .a,.a, .b, .f,64,[6,103,126,153,176]⟩,⟨.d .a .b .e,.d .a .b .f,.a, .b, .e,51,[6,79,126,153,176]⟩,⟨.a .a .a .e,.d .a .b .e,.a, .b, .e,76,[6,79,126,151,176]⟩,⟨.d .a .d .f,.a .a .d .e,.a, .d, .b,4,[6,33,104,129,176]⟩,
  ⟨.a .z .b .a,.d .a .d .b,.a, .d, .b,16,[6,31,104,129,176]⟩,⟨.d .a .e .z,.d .a .d .b,.a, .d, .b,15,[6,79,104,129,176]⟩,⟨.d .a .d .b,.a .b .b .e,.a, .d, .f,52,[6,79,102,129,176]⟩,⟨.a .a .z .a,.d .a .d .f,.a, .d, .f,64,[6,79,102,127,176]⟩,⟨.d .a .b .e,.d .a .d .f,.a, .d, .f,63,[6,79,102,151,176]⟩,⟨.d .a .d .f,.a .b .g .a,.a, .d, .f,88,[6,79,102,151,174]⟩,
  ⟨.d .a .d .f,.d .z .c .d,.a, .d, .f,3,[29,79,102,151,174]⟩,⟨.d .a .e .b,.d .a .d .f,.a, .e, .z,75,[29,79,102,149,174]⟩,⟨.a .a .a .e,.d .a .b .f,.a, .b, .f,76,[6,103,126,151,176]⟩,⟨.d .a .b .f,.a .b .g .a,.a, .b, .f,88,[6,103,126,151,174]⟩,⟨.d .a .b .f,.d .z .c .d,.a, .b, .f,3,[29,103,126,151,174]⟩,⟨.d .a .e .b,.d .a .b .f,.a, .b, .f,75,[29,103,126,149,174]⟩,
  ⟨.d .a .b .f,.d .a .e .d,.a, .f, .d,63,[29,100,103,149,174]⟩,⟨.d .a .e .z,.d .a .f .d,.a, .e, .z,51,[29,79,100,149,174]⟩,⟨.d .a .e .z,.a .b .a .z,.a, .f, .d,50,[29,76,79,149,174]⟩,⟨.d .a .d .b,.d .a .e .e,.a, .d, .b,52,[6,79,126,129,176]⟩,⟨.d .a .f .z,.a .a .d .e,.a, .e, .e,4,[6,33,80,129,176]⟩,⟨.a .z .b .a,.d .a .e .e,.a, .e, .e,16,[6,31,80,129,176]⟩,
  ⟨.d .a .z .e,.d .a .e .e,.a, .z, .e,15,[6,55,80,129,176]⟩,⟨.d .a .z .e,.a .b .a .a,.a, .z, .e,40,[6,55,78,129,176]⟩,⟨.d .a .z .e,.d .a .d .b,.a, .d, .b,39,[6,55,126,129,176]⟩,⟨.d .a .c .a,.d .a .z .g,.a, .c, .a,15,[6,55,128,153,176]⟩,⟨.d .a .c .a,.d .a .d .b,.a, .c, .a,64,[6,55,126,153,176]⟩,⟨.a .a .a .e,.d .a .c .a,.a, .c, .a,76,[6,55,126,151,176]⟩,
  ⟨.d .a .f .b,.d .z .b .f,.z, .b, .f,52,[6,55,78,127,128]⟩,⟨.d .z .b .f,.d .a .z .e,.a, .z, .e,64,[6,55,78,127,176]⟩,⟨.d .a .c .a,.d .a .z .e,.a, .z, .e,63,[6,55,78,151,176]⟩,⟨.d .a .z .e,.a .b .g .a,.a, .z, .e,88,[6,55,78,151,174]⟩,⟨.d .a .z .e,.d .z .c .d,.a, .z, .e,3,[29,55,78,151,174]⟩,⟨.d .a .e .b,.d .a .z .e,.a, .e, .e,75,[29,55,78,149,174]⟩,
  ⟨.d .a .e .e,.d .a .f .d,.a, .f, .z,39,[29,55,76,149,174]⟩,⟨.d .a .e .c,.d .a .f .z,.a, .e, .c,14,[53,55,76,149,174]⟩,⟨.a .z .c .d,.d .a .e .c,.a, .e, .c,27,[53,76,149,174]⟩,⟨.d .a .e .c,.a .b .g .z,.a, .e, .c,87,[53,76,149,172]⟩,⟨.d .a .d .z,.a .b .d .a,.a, .d, .z,64,[54,103,126,153,176]⟩,⟨.d .a .b .a,.a .b .b .e,.a, .b, .a,52,[54,79,102,153,176]⟩,
  ⟨.d .a .b .a,.d .a .d .z,.a, .b, .a,51,[54,79,126,153,176]⟩,⟨.a .a .a .e,.d .a .b .a,.a, .b, .a,76,[54,79,126,151,176]⟩,⟨.d .a .a .z,.a .b .b .e,.a, .a, .z,52,[54,79,102,129,176]⟩,⟨.a .a .z .a,.d .a .a .z,.a, .a, .z,64,[54,79,102,127,176]⟩,⟨.d .a .b .a,.d .a .a .z,.a, .a, .z,63,[54,79,102,151,176]⟩,⟨.d .a .a .z,.a .b .g .a,.a, .a, .z,88,[54,79,102,151,174]⟩,
  ⟨.d .a .e .b,.d .a .a .z,.a, .f, .b,75,[54,79,102,149,174]⟩,⟨.a .a .a .e,.d .a .d .z,.a, .d, .z,76,[54,103,126,151,176]⟩,⟨.d .a .d .z,.a .b .g .a,.a, .d, .z,88,[54,103,126,151,174]⟩,⟨.d .a .e .b,.d .a .d .z,.a, .d, .z,75,[54,103,126,149,174]⟩
]
noncomputable def db2 : Bx8 := .n8 (.n8 (.n8 (.lf [26,48]) (.lf [16,67,89]) (.lf [49,70]) (.lf [66,69]) (.lf [42,67]) (.lf [69,90,93]) (.lf [40,65,67]) (.lf [38,63,88])) (.n8 (.lf [41,42,88]) (.lf [14,39,88]) (.lf [17,38,41]) (.lf [37,38,86,108]) (.lf [10,35,84,109]) (.lf [16,39,86]) (.lf [16,39,88]) (.lf [14,39,110,113])) (.n8 (.lf [10,35,58,85]) (.lf [13,34,37]) (.lf [34,59,106,109]) (.lf [34,59,82,109]) (.lf [34,59,80,107,129]) (.lf [33,34,58,80]) (.lf [6,55,78,127,128]) (.lf [10,35,82,109])) (.n8 (.lf [10,35,82,107]) (.lf [9,30,33]) (.lf [30,55,78,127,128]) (.lf [29,55,78,103,126]) (.lf [7,29]) (.lf [6,31,54,103,128]) (.lf [10,35,58,83]) (.lf [51,74,99,124,149])) (.n8 (.lf [29,52,54,79,102]) (.lf [27,50,99,124,149]) (.lf [27,28]) (.lf [29,52,54,103,126]) (.lf [29,52,77,103,126]) (.lf [29,52,77,100,102]) (.lf [77,78,102,124]) (.lf [29,52,77,124,126])) (.n8 (.lf [29,52,77,124,149]) (.lf [27,50,75,122,149]) (.lf [51,74,99,122,149]) (.lf [30,55,78,103,126]) (.lf [72,97,120,122,147]) (.lf [29,52,77,100,125]) (.lf [70,95,118,141,164]) (.lf [27,50,99,122,149])) (.n8 (.lf [50,76,99,100]) (.lf [48,73,120,122,147]) (.lf [26,50,72]) (.lf [10,35,106,131,154]) (.lf [75,101,122,125]) (.lf [48,73,96,145,147]) (.lf [34,59,106,131,154]) (.lf [73,74,98,120])) (.n8 (.lf [49,73,94]) (.lf [165,166,190]) (.lf [78,103,128,153,176]) (.lf [93,94,118,140]) (.lf [96,99,123,145]) (.lf [70,95,118,167,168]) (.lf [161,162,186]) (.lf [95,97,121,142]))) (.n8 (.n8 (.lf [89,90,114,136]) (.lf [10,35,106,129,176]) (.lf [118,120,144,167]) (.lf [70,95,118,165,190]) (.lf [164,167,191]) (.lf [29,55,78,151,174]) (.lf [91,117,138,141]) (.lf [6,31,128,153,176])) (.n8 (.lf [54,79,102,151,174]) (.lf [156,159,183]) (.lf [58,83,106,131,154]) (.lf [16,41,43]) (.lf [137,138,162,186]) (.lf [10,35,106,155,178]) (.lf [114,140,163,164]) (.lf [65,66,90,112])) (.n8 (.lf [58,83,106,155,178]) (.lf [54,79,126,151,176]) (.lf [41,42,90,112]) (.lf [160,163,187]) (.lf [57,58,82,104]) (.lf [6,79,126,151,176]) (.lf [29,103,126,149,174]) (.lf [157,158,182])) (.n8 (.lf [61,62,86,108]) (.lf [6,55,126,151,176]) (.lf [85,86,110,132]) (.lf [30,79,126,151,176]) (.lf [40,67,89]) (.lf [34,59,106,155,178]) (.lf [10,35,106,109]) (.lf [38,63,110,113])) (.n8 (.lf [54,103,126,149,174]) (.lf [81,82,106,128]) (.lf [6,55,126,129,176]) (.lf [30,79,100,149,174]) (.lf [153,154,178]) (.lf [129,130,154,178]) (.lf [29,79,102,151,174]) (.lf [38,87,88])) (.n8 (.lf [29,79,100,149,174]) (.lf [30,79,102,151,174]) (.lf [149,150,174]) (.lf [53,76,149,172]) (.lf [100,103,127,149]) (.lf [29,55,78,149,174]) (.lf [30,55,126,151,176]) (.lf [10,35,80,107,129])) (.n8 (.lf [29,55,76,149,174]) (.lf [30,55,78,151,174]) (.lf [54,79,102,149,174]) (.lf [30,55,78,149,174]) (.lf [29,76,79,149,174]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok1 : eqOptBx (runSteps 6 fl0 axBx db1 steps1) db2 = true := by decide +kernel

noncomputable def steps2 : List St := [
  ⟨.d .a .d .z,.d .a .e .d,.a, .d, .z,63,[54,100,103,149,174]⟩,⟨.d .a .f .b,.d .a .d .z,.a, .d, .z,51,[54,79,100,149,174]⟩,⟨.a .z .c .d,.a .z .e .z,.a, .e, .d,38,[53,54,78,100]⟩,⟨.d .a .e .d,.d .a .d .z,.a, .f, .b,39,[53,54,100,149,174]⟩,⟨.d .a .f .c,.d .a .d .c,.a, .d, .c,39,[30,55,100,149,174]⟩,⟨.d .a .f .b,.d .a .d .c,.a, .d, .c,27,[30,53,100,149,174]⟩,
  ⟨.d .a .d .c,.a .a .f .z,.a, .d, .c,15,[28,53,100,149,174]⟩,⟨.d .a .d .c,.d .a .e .z,.a, .f, .c,14,[53,79,100,149,174]⟩,⟨.a .z .e .z,.d .a .d .z,.a, .d, .z,39,[54,77,100,149,174]⟩,⟨.d .a .d .z,.a .a .g .d,.a, .d, .z,27,[52,77,100,149,174]⟩,⟨.d .a .d .z,.d .a .f .c,.a, .d, .z,26,[77,79,100,149,174]⟩,⟨.a .z .e .z,.d .a .d .z,.a, .d, .z,39,[77,100,149,174]⟩,
  ⟨.d .a .d .z,.a .b .g .z,.a, .d, .z,87,[77,100,149,172]⟩,⟨.d .a .b .a,.a .b .g .a,.a, .b, .a,88,[54,79,126,151,174]⟩,⟨.d .a .e .b,.d .a .b .a,.a, .f, .c,75,[54,79,126,149,174]⟩,⟨.d .a .f .c,.a .b .d .z,.a, .f, .c,63,[54,79,124,149,174]⟩,⟨.d .z .g .b,.a .b .d .a,.z, .g, .b,64,[78,103,126,153,176]⟩,⟨.a .a .a .e,.d .z .g .b,.z, .g, .b,76,[78,103,126,151,176]⟩,
  ⟨.d .z .g .b,.a .b .g .a,.z, .g, .b,88,[78,103,126,151,174]⟩,⟨.d .a .e .b,.d .z .g .b,.z, .g, .b,75,[78,103,126,149,174]⟩,⟨.d .z .g .b,.a .b .d .z,.z, .g, .b,63,[78,103,124,149,174]⟩,⟨.d .z .d .f,.d .z .g .b,.a, .f, .d,51,[77,78,124,149,174]⟩,⟨.d .a .f .d,.d .a .f .c,.a, .f, .c,39,[54,77,124,149,174]⟩,⟨.a .z .c .d,.d .a .f .c,.a, .f, .e,38,[53,54,124,149,174]⟩,
  ⟨.d .a .e .f,.a .b .g .a,.a, .e, .f,88,[30,55,126,151,174]⟩,⟨.d .a .e .b,.d .a .e .f,.a, .f, .f,75,[30,55,126,149,174]⟩,⟨.d .a .f .f,.a .b .d .z,.a, .f, .f,63,[30,55,124,149,174]⟩,⟨.d .a .f .e,.d .a .f .f,.a, .f, .f,27,[30,53,124,149,174]⟩,⟨.d .a .f .f,.a .a .f .z,.a, .f, .g,15,[28,53,124,149,174]⟩,⟨.d .a .b .f,.a .b .d .z,.a, .b, .f,63,[29,103,124,149,174]⟩,
  ⟨.d .a .f .g,.d .a .b .f,.a, .b, .f,14,[53,103,124,149,174]⟩,⟨.d .a .f .c,.a .a .g .d,.a, .f, .c,27,[52,77,124,149,174]⟩,⟨.a .z .f .d,.d .z .g .b,.z, .g, .b,51,[78,101,124,149,174]⟩,⟨.d .z .g .b,.a .b .a .z,.z, .g, .b,39,[76,101,124,149,174]⟩,⟨.d .z .g .b,.d .a .f .c,.z, .g, .b,38,[52,101,124,149,174]⟩,⟨.d .z .g .b,.d .a .b .f,.z, .g, .b,26,[101,103,124,149,174]⟩,
  ⟨.a .z .f .d,.d .z .g .b,.z, .g, .b,51,[101,124,149,174]⟩,⟨.d .z .g .b,.a .b .g .z,.z, .g, .b,87,[101,124,149,172]⟩,⟨.d .z .g .b,.d .z .f .d,.z, .f, .d,62,[75,101,122,149,172]⟩,⟨.d .a .d .z,.d .z .f .d,.z, .f, .d,50,[75,77,122,149,172]⟩,⟨.a .b .z .g,.d .z .f .d,.a, .b, .f,37,[51,77,122,149,172]⟩,⟨.d .a .e .c,.d .a .b .f,.a, .b, .f,38,[51,53,122,149,172]⟩,
  ⟨.a .a .a .c,.d .a .b .f,.a, .g, .z,74,[51,53,122,147,172]⟩,⟨.d .a .g .z,.a .b .f .g,.a, .g, .z,86,[51,53,122,147,170]⟩,⟨.a .z .c .c,.d .a .g .z,.a, .g, .z,26,[26,51,122,147,170]⟩,⟨.a .a .a .c,.d .z .f .d,.z, .f, .d,74,[75,77,122,147,172]⟩,⟨.d .z .f .d,.a .b .f .g,.z, .f, .d,86,[75,77,122,147,170]⟩,⟨.a .z .d .g,.d .z .f .d,.z, .f, .d,38,[50,75,122,147,170]⟩,
  ⟨.a .b .f .f,.a .b .e .b,.a, .g, .a,84,[144,147,171]⟩,⟨.d .z .f .d,.d .a .g .a,.a, .g, .b,85,[50,75,122,144,147]⟩,⟨.d .z .g .b,.a .b .c .g,.a, .g, .c,62,[99,101,122,149,172]⟩,⟨.a .a .a .c,.d .a .g .c,.a, .g, .c,74,[99,101,122,147,172]⟩,⟨.d .a .g .c,.a .b .f .g,.a, .g, .c,86,[99,101,122,147,170]⟩,⟨.a .z .f .c,.d .a .g .c,.a, .g, .c,50,[74,99,122,147,170]⟩,
  ⟨.d .a .g .c,.d .a .g .a,.a, .g, .d,85,[74,99,122,144,147]⟩,⟨.a .z .f .b,.a .z .g .f,.a, .g, .e,60,[97,98,122,144]⟩,⟨.a .z .d .f,.d .a .g .e,.a, .g, .f,48,[73,74,98,122,144]⟩,⟨.d .a .g .f,.d .a .g .d,.a, .g, .d,49,[73,74,122,144,147]⟩,⟨.d .a .g .d,.d .a .g .b,.a, .g, .b,37,[50,73,122,144,147]⟩,⟨.d .z .f .b,.d .a .g .b,.a, .g, .b,36,[26,50,122,144,147]⟩,
  ⟨.d .a .g .b,.d .a .g .z,.a, .g, .b,25,[26,122,144,147,170]⟩,⟨.a .a .a .b,.a .a .b .f,.a, .g, .d,84,[145,146,170]⟩,⟨.d .a .g .d,.d .a .g .z,.a, .g, .g,73,[26,51,122,145,170]⟩,⟨.d .a .g .d,.d .z .f .d,.b, .z, .z,73,[50,75,122,145,170]⟩,⟨.d .b .z .z,.a .b .c .f,.b, .z, .z,61,[50,75,120,145,170]⟩,⟨.d .a .g .d,.d .a .g .c,.a, .g, .c,73,[74,99,122,145,170]⟩,
  ⟨.d .a .g .c,.a .b .c .f,.a, .g, .c,61,[74,99,120,145,170]⟩,⟨.d .z .f .g,.d .a .g .c,.a, .g, .c,49,[73,74,120,145,170]⟩,⟨.d .a .g .c,.d .b .z .z,.a, .g, .c,37,[50,73,120,145,170]⟩,⟨.d .z .f .b,.d .a .g .c,.a, .g, .c,36,[26,50,120,145,170]⟩,⟨.d .a .g .c,.d .a .g .g,.a, .g, .c,25,[26,120,122,145,170]⟩,⟨.d .a .g .b,.d .a .g .c,.a, .g, .b,72,[26,120,122,147,170]⟩,
  ⟨.a .b .g .z,.a .b .e .d,.a, .g, .c,86,[148,151,175]⟩,⟨.d .a .e .a,.d .a .g .c,.a, .g, .g,87,[30,79,102,148,151]⟩,⟨.a .b .g .b,.a .b .e .f,.b, .z, .z,88,[152,155,179]⟩,⟨.d .a .b .z,.d .b .z .z,.a, .b, .z,89,[58,83,106,152,155]⟩,⟨.d .a .a .b,.d .a .b .z,.a, .a, .b,77,[58,83,106,131,152]⟩,⟨.a .a .z .b,.d .a .a .b,.a, .a, .b,65,[58,83,106,129,152]⟩,
  ⟨.d .a .a .b,.a .b .b .f,.a, .a, .b,53,[58,83,104,129,152]⟩,⟨.d .a .b .d,.d .a .a .b,.a, .b, .z,41,[57,58,104,129,152]⟩,⟨.d .a .c .e,.d .b .z .z,.a, .c, .e,89,[34,59,106,152,155]⟩,⟨.d .z .f .f,.d .a .c .e,.z, .f, .f,77,[34,59,106,131,152]⟩,⟨.a .a .z .b,.d .z .f .f,.z, .f, .f,65,[34,59,106,129,152]⟩,⟨.d .z .f .f,.a .b .b .f,.a, .c, .e,53,[34,59,104,129,152]⟩,
  ⟨.d .a .b .z,.d .a .c .e,.a, .b, .z,29,[34,57,104,129,152]⟩,⟨.d .a .b .z,.a .a .f .b,.a, .c, .e,17,[32,57,104,129,152]⟩,⟨.a .z .b .b,.d .a .b .z,.a, .b, .z,28,[33,34,104,129,152]⟩,⟨.d .a .a .e,.d .b .z .z,.a, .a, .e,89,[10,35,106,152,155]⟩,⟨.d .z .f .c,.d .a .a .e,.z, .f, .c,77,[10,35,106,131,152]⟩,⟨.a .a .z .b,.d .z .f .c,.z, .f, .c,65,[10,35,106,129,152]⟩,
  ⟨.d .z .f .c,.a .b .b .f,.a, .a, .e,53,[10,35,104,129,152]⟩,⟨.d .a .b .z,.d .a .a .e,.a, .a, .e,17,[10,33,104,129,152]⟩,⟨.d .a .a .e,.a .a .d .f,.a, .a, .e,5,[8,33,104,129,152]⟩,⟨.d .a .a .e,.d .z .c .a,.a, .b, .z,4,[30,33,104,129,152]⟩,⟨.d .a .c .e,.d .a .b .z,.a, .b, .z,16,[30,57,104,129,152]⟩,⟨.d .a .b .z,.a .a .g .e,.a, .c, .e,15,[54,57,104,129,152]⟩,
  ⟨.a .z .e .b,.d .a .a .b,.a, .a, .b,41,[58,81,104,129,152]⟩,⟨.d .a .a .b,.a .a .g .f,.a, .a, .b,29,[56,81,104,129,152]⟩,⟨.d .a .a .b,.d .a .c .e,.a, .a, .b,28,[54,81,104,129,152]⟩,⟨.a .z .e .a,.d .a .a .b,.a, .a, .b,40,[54,79,104,129,152]⟩,⟨.a .z .c .e,.d .a .b .z,.a, .b, .z,28,[30,55,104,129,152]⟩,⟨.d .a .a .b,.d .a .b .z,.a, .b, .z,27,[30,79,104,129,152]⟩,
  ⟨.d .a .b .z,.a .b .b .e,.a, .c, .e,52,[30,79,102,129,152]⟩,⟨.a .a .z .a,.d .a .c .e,.a, .c, .e,64,[30,79,102,127,152]⟩,⟨.d .a .c .e,.a .b .e .e,.a, .c, .e,76,[30,79,102,127,150]⟩,⟨.d .a .c .e,.d .a .g .g,.a, .g, .g,75,[30,79,102,127,148]⟩,⟨.a .a .z .z,.d .a .g .g,.b, .z, .a,63,[30,79,102,125,148]⟩,⟨.a .b .b .d,.a .b .a .z,.b, .z, .b,50,[76,79,103,125]⟩,
  ⟨.d .b .z .a,.d .b .z .b,.b, .z, .c,51,[30,76,79,125,148]⟩,⟨.d .a .f .a,.d .a .g .c,.b, .z, .d,87,[30,55,78,148,151]⟩,⟨.d .z .f .f,.d .z .b .d,.z, .b, .d,53,[34,59,80,129,152]⟩,⟨.a .z .c .f,.d .z .b .d,.z, .f, .f,29,[34,57,80,129,152]⟩,⟨.d .z .f .f,.a .a .f .b,.z, .f, .f,17,[32,57,80,129,152]⟩,⟨.d .z .b .e,.d .z .b .d,.z, .b, .d,29,[33,34,80,129,152]⟩,
  ⟨.d .z .f .c,.d .a .e .g,.b, .z, .e,53,[10,35,80,129,152]⟩,⟨.d .z .b .d,.d .b .z .e,.z, .b, .d,17,[10,33,80,129,152]⟩,⟨.d .z .b .d,.a .a .d .f,.z, .b, .d,5,[8,33,80,129,152]⟩,⟨.d .z .b .d,.d .z .c .a,.b, .z, .e,4,[30,33,80,129,152]⟩,⟨.d .z .f .f,.d .b .z .e,.z, .f, .f,16,[30,57,80,129,152]⟩,⟨.a .z .c .e,.d .z .f .f,.z, .f, .f,28,[30,55,80,129,152]⟩,
  ⟨.d .z .f .f,.a .b .a .a,.b, .z, .e,40,[30,55,78,129,152]⟩,⟨.d .z .c .b,.d .b .z .e,.z, .c, .b,64,[30,55,78,127,152]⟩,⟨.d .z .c .b,.a .b .e .e,.z, .c, .b,76,[30,55,78,127,150]⟩,⟨.d .z .c .b,.d .b .z .d,.b, .z, .d,75,[30,55,78,127,148]⟩,⟨.a .a .z .z,.d .b .z .d,.b, .z, .e,63,[30,55,78,125,148]⟩,⟨.d .b .z .e,.d .b .z .c,.b, .z, .c,39,[30,55,76,125,148]⟩,
  ⟨.a .z .c .d,.d .b .z .c,.b, .z, .c,27,[30,53,76,125,148]⟩,⟨.d .b .z .c,.a .a .f .z,.b, .z, .c,15,[28,53,76,125,148]⟩,⟨.d .a .d .f,.d .a .g .c,.b, .z, .f,87,[29,79,102,148,151]⟩,⟨.d .a .a .e,.a .a .d .e,.a, .a, .e,4,[6,33,104,129,152]⟩,⟨.a .z .b .a,.d .a .a .e,.a, .a, .e,16,[6,31,104,129,152]⟩,⟨.d .a .b .z,.d .a .a .e,.a, .a, .e,15,[6,79,104,129,152]⟩,
  ⟨.d .a .a .e,.a .b .b .e,.a, .a, .e,52,[6,79,102,129,152]⟩,⟨.a .a .z .a,.d .a .a .e,.a, .a, .e,64,[6,79,102,127,152]⟩,⟨.d .a .a .e,.a .b .e .e,.a, .a, .e,76,[6,79,102,127,150]⟩,⟨.d .a .a .e,.d .z .c .d,.a, .a, .e,3,[29,79,102,127,150]⟩,⟨.d .a .a .e,.d .b .z .f,.a, .b, .z,75,[29,79,102,127,148]⟩,⟨.a .a .z .z,.d .a .b .z,.a, .b, .z,63,[29,79,102,125,148]⟩,
  ⟨.d .a .b .z,.d .b .z .b,.b, .z, .f,51,[29,76,79,125,148]⟩,⟨.d .a .z .e,.d .a .g .c,.b, .z, .g,87,[29,55,78,148,151]⟩,⟨.d .z .b .d,.a .a .d .e,.z, .b, .d,4,[6,33,80,129,152]⟩,⟨.a .z .b .a,.d .z .b .d,.z, .b, .d,16,[6,31,80,129,152]⟩,⟨.d .z .f .f,.d .z .b .d,.z, .b, .d,15,[6,55,80,129,152]⟩,⟨.d .z .b .d,.a .b .a .a,.z, .b, .d,40,[6,55,78,129,152]⟩,
  ⟨.d .z .b .f,.d .z .b .d,.z, .b, .d,64,[6,55,78,127,152]⟩,⟨.d .z .b .d,.a .b .e .e,.z, .b, .d,76,[6,55,78,127,150]⟩,⟨.d .z .b .d,.d .z .c .d,.z, .b, .d,3,[29,55,78,127,150]⟩,⟨.d .z .b .d,.d .b .z .g,.z, .b, .f,75,[29,55,78,127,148]⟩,⟨.a .a .z .z,.d .z .b .f,.z, .b, .f,63,[29,55,78,125,148]⟩,⟨.d .z .b .f,.d .b .z .f,.z, .f, .f,39,[29,55,76,125,148]⟩,
  ⟨.d .b .z .c,.d .z .f .f,.b, .z, .c,14,[53,55,76,125,148]⟩,⟨.a .z .c .d,.d .b .z .c,.b, .z, .c,27,[53,76,125,148]⟩,⟨.d .b .z .a,.a .b .b .d,.b, .z, .a,51,[30,79,100,125,148]⟩,⟨.d .b .z .e,.d .b .z .a,.b, .z, .a,39,[30,55,100,125,148]⟩,⟨.d .a .a .z,.d .a .g .c,.b, .z, .e,87,[54,79,102,148,151]⟩,⟨.d .a .a .b,.a .b .b .e,.a, .a, .b,52,[54,79,102,129,152]⟩,
  ⟨.a .a .z .a,.d .a .a .b,.a, .a, .b,64,[54,79,102,127,152]⟩,⟨.d .a .a .b,.a .b .e .e,.a, .a, .b,76,[54,79,102,127,150]⟩,⟨.d .a .a .b,.d .b .z .e,.b, .z, .e,75,[54,79,102,127,148]⟩,⟨.a .a .z .z,.d .b .z .e,.b, .z, .e,63,[54,79,102,125,148]⟩,⟨.d .b .z .e,.a .b .b .d,.b, .z, .e,51,[54,79,100,125,148]⟩,⟨.d .a .e .d,.d .b .z .e,.b, .z, .f,39,[53,54,100,125,148]⟩,
  ⟨.d .b .z .f,.d .b .z .a,.b, .z, .a,27,[30,53,100,125,148]⟩,⟨.d .b .z .a,.a .a .f .z,.b, .z, .a,15,[28,53,100,125,148]⟩,⟨.d .a .b .z,.a .b .b .d,.a, .b, .z,51,[29,79,100,125,148]⟩,⟨.d .b .z .a,.d .a .b .z,.b, .a, .z,14,[53,79,100,125,148]⟩,⟨.a .z .e .z,.d .b .z .e,.b, .z, .e,39,[54,77,100,125,148]⟩,⟨.d .b .z .e,.a .a .g .d,.b, .z, .e,27,[52,77,100,125,148]⟩,
  ⟨.d .b .z .e,.d .b .a .z,.b, .z, .e,26,[77,79,100,125,148]⟩,⟨.a .z .e .z,.d .b .z .e,.b, .z, .e,39,[77,100,125,148]⟩,⟨.a .b .z .g,.a .b .b .c,.b, .a, .z,37,[51,77,98,101]⟩,⟨.d .b .z .e,.d .b .a .z,.b, .a, .a,50,[51,77,98,125,148]⟩,⟨.d .b .z .c,.d .b .a .a,.b, .z, .c,38,[51,53,98,125,148]⟩,⟨.a .z .g .g,.d .b .z .c,.b, .a, .a,62,[51,53,98,123,148]⟩,
  ⟨.d .a .d .z,.d .b .a .z,.b, .a, .b,50,[51,77,98,149,172]⟩,⟨.d .a .e .c,.d .b .a .b,.b, .a, .b,38,[51,53,98,149,172]⟩,⟨.d .a .f .z,.a .a .g .d,.a, .f, .z,38,[29,52,55,149,174]⟩,⟨.d .z .c .z,.d .z .c .f,.z, .c, .z,41,[10,35,58,107]⟩,⟨.d .z .c .z,.a .a .g .f,.z, .c, .z,29,[10,35,56,81,107]⟩,⟨.d .a .e .g,.d .z .c .z,.z, .c, .z,40,[10,35,56,107,129]⟩,
  ⟨.d .a .z .a,.d .z .c .z,.z, .c, .f,53,[10,35,56,129,176]⟩,⟨.a .z .b .b,.d .z .c .f,.z, .c, .f,17,[10,33,56,129,176]⟩,⟨.d .z .c .f,.a .a .d .f,.z, .c, .f,5,[8,33,56,129,176]⟩,⟨.d .z .c .f,.a .a .d .e,.z, .c, .f,4,[6,33,56,129,176]⟩,⟨.a .z .b .a,.d .z .c .f,.z, .c, .f,16,[6,31,56,129,176]⟩,⟨.d .z .c .f,.a .a .g .e,.z, .c, .f,28,[6,31,54,129,176]⟩,
  ⟨.d .z .c .f,.d .a .d .b,.a, .z, .a,27,[6,31,126,129,176]⟩,⟨.d .a .z .g,.d .a .z .a,.a, .z, .a,64,[6,31,126,153,176]⟩,⟨.a .a .a .e,.d .a .z .a,.a, .z, .a,76,[6,31,126,151,176]⟩,⟨.a .a .z .a,.d .z .c .e,.z, .c, .e,51,[6,31,54,127,128]⟩,⟨.d .z .c .e,.d .z .c .f,.z, .c, .f,64,[6,31,54,127,176]⟩,⟨.d .a .z .a,.d .z .c .f,.z, .c, .f,63,[6,31,54,151,176]⟩,
  ⟨.d .z .c .f,.a .b .g .a,.z, .c, .f,88,[6,31,54,151,174]⟩,⟨.d .z .c .f,.d .z .c .d,.z, .c, .f,3,[29,31,54,151,174]⟩,⟨.a .z .b .z,.d .z .c .f,.z, .c, .f,15,[29,52,54,151,174]⟩,⟨.d .z .c .f,.d .a .f .z,.a, .z, .g,27,[29,52,149,151,174]⟩,⟨.d .a .e .b,.d .a .z .g,.a, .z, .g,75,[29,52,149,174]⟩,⟨.d .a .z .g,.a .b .g .z,.a, .z, .g,87,[29,52,149,172]⟩,
  ⟨.a .z .c .c,.d .z .d .b,.a, .d, .b,13,[28,51,52]⟩,⟨.d .a .d .b,.d .a .z .g,.a, .e, .g,14,[51,52,149,172]⟩,⟨.d .a .e .g,.d .b .a .b,.a, .f, .z,26,[51,98,149,172]⟩,⟨.a .b .e .c,.a .b .f .g,.b, .a, .b,73,[123,149,170,173]⟩,⟨.d .a .f .z,.d .b .a .b,.a, .f, .z,86,[51,98,123,149,170]⟩,⟨.d .b .a .a,.d .a .f .z,.a, .f, .z,74,[51,53,98,123,170]⟩,
  ⟨.a .z .c .c,.d .a .f .z,.a, .f, .z,26,[26,51,98,123,170]⟩,⟨.d .a .c .c,.a .b .g .a,.a, .c, .c,88,[30,79,126,151,174]⟩,⟨.a .a .z .z,.d .a .e .b,.b, .a, .c,74,[125,126,150,174]⟩,⟨.d .b .a .c,.d .a .c .c,.a, .c, .c,75,[30,79,125,126,174]⟩,⟨.d .a .c .c,.a .b .g .z,.a, .c, .c,87,[30,79,125,126,172]⟩,⟨.d .a .e .a,.a .b .g .z,.a, .e, .a,87,[30,79,102,151,172]⟩,
  ⟨.d .a .c .e,.d .a .e .a,.a, .c, .e,75,[30,79,102,127,172]⟩,⟨.d .a .c .c,.d .a .c .e,.a, .c, .c,63,[30,79,102,125,172]⟩,⟨.d .a .c .c,.a .b .b .d,.a, .c, .e,51,[30,79,100,125,172]⟩,⟨.d .b .a .c,.d .a .e .f,.a, .e, .a,75,[30,55,125,126,174]⟩,⟨.d .a .e .a,.a .b .g .z,.a, .e, .a,87,[30,55,125,126,172]⟩,⟨.d .a .f .a,.a .b .g .z,.a, .e, .f,87,[30,55,78,151,172]⟩,
  ⟨.d .z .c .b,.d .a .e .f,.z, .c, .b,75,[30,55,78,127,172]⟩,⟨.d .a .e .a,.d .z .c .b,.z, .c, .b,63,[30,55,78,125,172]⟩,⟨.d .z .c .b,.d .a .c .e,.a, .c, .e,39,[30,55,100,125,172]⟩,⟨.d .b .a .c,.d .a .b .a,.a, .b, .a,75,[54,79,125,126,174]⟩,⟨.d .a .b .a,.a .b .g .z,.a, .b, .a,87,[54,79,125,126,172]⟩,⟨.d .a .a .z,.a .b .g .z,.a, .a, .z,87,[54,79,102,151,172]⟩,
  ⟨.d .a .a .b,.d .a .a .z,.a, .a, .z,75,[54,79,102,127,172]⟩,⟨.d .a .b .a,.d .a .a .z,.a, .a, .z,63,[54,79,102,125,172]⟩,⟨.d .a .a .z,.a .b .b .d,.a, .a, .z,51,[54,79,100,125,172]⟩,⟨.d .a .e .d,.d .a .a .z,.a, .a, .b,39,[53,54,100,125,172]⟩,⟨.d .a .a .b,.d .a .c .e,.a, .b, .a,27,[30,53,100,125,172]⟩,⟨.d .a .b .a,.a .a .f .z,.a, .b, .a,15,[28,53,100,125,172]⟩,
  ⟨.d .a .b .e,.a .b .g .a,.a, .b, .e,88,[6,79,126,151,174]⟩,⟨.d .a .b .e,.d .z .c .d,.a, .b, .e,3,[29,79,126,151,174]⟩,⟨.d .b .a .c,.d .a .b .e,.a, .c, .e,75,[29,79,125,126,174]⟩,⟨.d .a .c .e,.a .b .g .z,.a, .e, .a,87,[29,79,125,126,172]⟩,⟨.d .a .d .f,.a .b .g .z,.a, .e, .f,87,[29,79,102,151,172]⟩,⟨.d .a .a .e,.d .a .e .f,.a, .e, .f,75,[29,79,102,127,172]⟩,
  ⟨.d .a .e .a,.d .a .e .f,.a, .e, .a,63,[29,79,102,125,172]⟩,⟨.d .a .e .a,.a .b .b .d,.a, .e, .a,51,[29,79,100,125,172]⟩,⟨.d .a .b .a,.d .a .e .a,.a, .e, .a,14,[53,79,100,125,172]⟩,⟨.a .z .e .z,.d .a .a .z,.a, .a, .z,39,[54,77,100,125,172]⟩,⟨.d .a .a .z,.a .a .g .d,.a, .a, .z,27,[52,77,100,125,172]⟩,⟨.d .a .a .z,.d .a .e .a,.a, .a, .z,26,[77,79,100,125,172]⟩,
  ⟨.a .z .e .z,.d .a .a .z,.a, .a, .z,39,[77,100,125,172]⟩,⟨.d .a .a .z,.a .b .b .c,.a, .e, .a,50,[75,77,98,125,172]⟩,⟨.d .a .e .b,.d .a .b .e,.a, .b, .e,75,[29,79,126,149,174]⟩,⟨.d .a .b .e,.a .b .d .z,.a, .b, .e,63,[29,79,124,149,174]⟩,⟨.d .a .f .g,.d .a .b .e,.a, .b, .e,14,[53,79,124,149,174]⟩,⟨.d .a .f .c,.d .a .b .e,.a, .b, .e,26,[77,79,124,149,174]⟩,
  ⟨.d .a .f .d,.d .a .b .e,.a, .b, .e,39,[77,124,149,174]⟩,⟨.d .a .b .e,.a .b .g .z,.a, .b, .e,87,[77,124,149,172]⟩,⟨.a .a .a .c,.a .z .g .g,.a, .e, .f,61,[98,124,147,148]⟩,⟨.d .a .e .f,.d .a .b .e,.a, .f, .a,74,[77,98,124,147,172]⟩,⟨.d .a .f .a,.d .a .e .a,.a, .e, .a,62,[75,77,98,147,172]⟩,⟨.d .a .e .a,.a .b .f .g,.a, .e, .a,86,[75,77,98,147,170]⟩,
  ⟨.a .z .d .g,.d .a .e .a,.a, .e, .a,38,[50,75,98,147,170]⟩,⟨.d .a .e .a,.d .a .g .a,.a, .e, .a,85,[50,75,98,144,147]⟩,⟨.d .b .z .e,.a .b .b .c,.a, .f, .a,50,[75,77,98,125,148]⟩,⟨.a .z .g .g,.d .a .f .a,.a, .f, .a,62,[75,77,98,123,148]⟩,⟨.d .a .f .a,.a .b .e .c,.a, .f, .c,74,[75,77,98,123,146]⟩,⟨.a .z .d .g,.d .a .f .c,.a, .f, .c,38,[50,75,98,123,146]⟩,
  ⟨.d .a .f .c,.d .a .e .a,.a, .e, .a,73,[50,75,98,123,144]⟩,⟨.d .a .e .a,.a .b .c .f,.a, .e, .a,72,[50,75,98,120,123]⟩,⟨.d .z .f .b,.d .z .f .g,.a, .f, .c,36,[26,50,74,98,120]⟩,⟨.d .a .f .c,.d .a .e .a,.a, .e, .a,37,[26,50,98,120,123]⟩,⟨.d .a .e .a,.d .a .f .z,.a, .e, .a,25,[26,98,120,123,170]⟩,⟨.d .a .g .b,.d .a .e .a,.a, .e, .a,61,[26,98,120,147,170]⟩,
  ⟨.a .z .g .f,.d .a .g .d,.a, .f, .c,72,[121,122,146,170]⟩,⟨.d .a .f .c,.d .a .g .z,.a, .f, .d,73,[26,51,121,122,170]⟩,⟨.d .a .f .d,.d .a .f .z,.a, .f, .z,61,[26,51,98,121,170]⟩,⟨.a .z .d .g,.d .a .d .z,.a, .d, .z,38,[50,75,100,149,172]⟩,⟨.d .a .e .e,.d .a .e .z,.a, .e, .z,39,[29,55,100,149,174]⟩,⟨.d .a .d .c,.d .a .e .z,.a, .d, .c,14,[53,55,100,149,174]⟩,
  ⟨.d .a .f .b,.d .a .d .c,.a, .d, .c,27,[53,100,149,174]⟩,⟨.d .a .d .c,.a .b .g .z,.a, .d, .c,87,[53,100,149,172]⟩,⟨.d .a .e .g,.d .a .d .c,.a, .d, .c,26,[51,100,149,172]⟩,⟨.d .a .d .z,.d .a .d .c,.a, .d, .z,25,[75,100,149,172]⟩,⟨.d .a .d .z,.a .b .b .c,.a, .d, .z,50,[75,98,149,172]⟩,⟨.d .a .d .z,.d .b .a .b,.a, .d, .z,86,[75,98,123,149,170]⟩,
  ⟨.d .a .f .a,.d .a .d .z,.a, .d, .z,74,[75,77,98,123,170]⟩,⟨.a .z .d .g,.d .a .d .z,.a, .d, .z,38,[50,75,98,123,170]⟩,⟨.d .a .f .c,.d .z .f .d,.z, .f, .d,73,[50,75,121,122,170]⟩,⟨.d .z .f .d,.d .a .d .z,.z, .f, .d,61,[50,75,98,121,170]⟩,⟨.d .z .f .d,.a .b .b .b,.z, .f, .d,49,[50,75,96,121,170]⟩,⟨.d .z .f .b,.a .z .d .f,.a, .d, .z,36,[26,50,74,96]⟩,
  ⟨.d .a .d .z,.d .z .f .d,.z, .f, .d,37,[26,50,96,121,170]⟩,⟨.d .z .f .d,.d .a .f .z,.z, .f, .d,25,[26,96,98,121,170]⟩,⟨.d .a .e .a,.d .z .f .d,.z, .f, .d,60,[26,96,98,147,170]⟩,⟨.d .a .c .c,.d .b .z .b,.a, .c, .c,51,[30,76,79,125,172]⟩,⟨.d .z .c .b,.d .a .c .c,.z, .c, .b,39,[30,55,76,125,172]⟩,⟨.a .z .c .d,.d .z .c .b,.z, .c, .b,27,[30,53,76,125,172]⟩,
  ⟨.d .z .c .b,.a .a .f .z,.z, .c, .b,15,[28,53,76,125,172]⟩,⟨.d .z .c .b,.a .a .c .z,.z, .c, .b,86,[28,53,76,125,174]⟩,⟨.d .a .a .e,.d .a .d .f,.a, .c, .c,75,[29,79,102,127,174]⟩,⟨.d .a .c .e,.d .a .c .c,.a, .c, .c,63,[29,79,102,125,174]⟩,⟨.d .a .c .c,.d .b .z .b,.a, .c, .e,51,[29,76,79,125,174]⟩,⟨.d .a .c .a,.a .b .g .a,.a, .c, .a,88,[6,55,126,151,174]⟩,
  ⟨.d .a .c .a,.d .z .c .d,.a, .c, .a,3,[29,55,126,151,174]⟩,⟨.d .b .a .c,.d .a .c .a,.a, .d, .c,75,[29,55,125,126,174]⟩,⟨.d .z .b .d,.d .a .z .e,.a, .e, .z,75,[29,55,78,127,174]⟩,⟨.d .a .d .c,.d .a .e .z,.a, .e, .z,63,[29,55,78,125,174]⟩,⟨.d .a .e .z,.d .a .c .e,.a, .c, .e,39,[29,55,76,125,174]⟩,⟨.d .z .c .b,.d .a .c .e,.z, .c, .b,14,[53,55,76,125,174]⟩,
  ⟨.a .z .c .d,.d .z .c .b,.z, .c, .b,27,[53,76,125,174]⟩,⟨.d .z .c .b,.a .b .g .z,.z, .c, .b,87,[53,76,125,172]⟩,⟨.d .a .a .z,.d .b .a .z,.a, .e, .a,50,[51,77,98,125,172]⟩,⟨.d .z .c .b,.d .a .e .a,.z, .c, .b,38,[51,53,98,125,172]⟩,⟨.a .a .g .c,.d .z .c .b,.a, .e, .a,25,[27,53,98,125,172]⟩,⟨.d .a .c .e,.a .a .g .d,.a, .c, .e,38,[29,52,55,125,174]⟩,
  ⟨.d .z .f .c,.d .z .c .z,.z, .c, .z,53,[10,35,56,129,152]⟩,⟨.a .z .b .b,.d .z .c .z,.z, .c, .z,17,[10,33,56,129,152]⟩,⟨.d .z .c .z,.a .a .d .f,.z, .c, .z,5,[8,33,56,129,152]⟩,⟨.d .z .c .z,.a .a .d .e,.z, .c, .z,4,[6,33,56,129,152]⟩,⟨.a .z .b .a,.d .z .c .z,.z, .c, .z,16,[6,31,56,129,152]⟩,⟨.d .z .c .z,.a .a .g .e,.z, .c, .z,28,[6,31,54,129,152]⟩,
  ⟨.d .z .c .e,.d .z .c .z,.z, .c, .z,64,[6,31,54,127,152]⟩,⟨.d .z .c .z,.a .b .e .e,.z, .c, .z,76,[6,31,54,127,150]⟩,⟨.d .z .c .z,.d .z .c .d,.z, .c, .z,3,[29,31,54,127,150]⟩,⟨.a .z .b .z,.d .z .c .z,.z, .c, .z,15,[29,52,54,127,150]⟩,⟨.d .z .c .z,.d .z .c .f,.z, .c, .e,75,[29,52,54,127,174]⟩,⟨.d .z .c .e,.d .a .c .e,.z, .f, .c,27,[29,52,125,127,174]⟩,
  ⟨.d .a .z .a,.a .b .g .a,.a, .z, .a,88,[6,31,126,151,174]⟩,⟨.d .a .z .a,.d .z .c .d,.a, .z, .a,3,[29,31,126,151,174]⟩,⟨.a .z .b .z,.d .a .z .a,.a, .c, .e,15,[29,52,126,151,174]⟩,⟨.d .b .a .c,.d .a .c .e,.a, .e, .e,75,[29,52,125,126,174]⟩,⟨.d .a .e .e,.d .z .f .c,.z, .f, .c,63,[29,52,125,174]⟩,⟨.d .z .f .c,.a .b .g .z,.z, .f, .c,87,[29,52,125,172]⟩,
  ⟨.d .z .d .b,.d .z .f .c,.a, .e, .e,14,[27,52,125,172]⟩,⟨.d .a .e .e,.d .a .e .a,.a, .e, .a,26,[27,98,125,172]⟩,⟨.a .z .b .z,.d .a .f .f,.a, .e, .e,26,[29,30,124,149,174]⟩,⟨.d .a .e .b,.d .a .z .a,.a, .z, .a,75,[29,31,126,149,174]⟩,⟨.d .a .e .e,.d .a .z .a,.a, .z, .a,15,[29,124,126,149,174]⟩,⟨.d .a .z .a,.a .b .d .z,.a, .z, .a,63,[29,124,149,174]⟩,
  ⟨.d .a .z .a,.a .b .g .z,.a, .z, .a,87,[29,124,149,172]⟩,⟨.d .z .d .b,.d .a .z .a,.a, .e, .e,14,[27,124,149,172]⟩,⟨.d .a .e .f,.d .a .e .e,.a, .e, .e,74,[27,98,124,147,172]⟩,⟨.d .a .e .e,.d .a .e .a,.a, .e, .a,62,[27,98,147,172]⟩,⟨.d .a .e .a,.a .b .f .g,.a, .e, .e,86,[27,98,147,170]⟩,⟨.d .z .f .d,.d .a .e .e,.z, .f, .d,13,[96,98,147,170]⟩,
  ⟨.d .z .f .d,.a .b .b .b,.a, .e, .g,49,[96,121,147,170]⟩,⟨.d .a .e .g,.d .a .g .a,.a, .e, .g,85,[96,121,144,147]⟩,⟨.d .z .b .f,.d .a .b .z,.z, .b, .f,39,[29,55,100,125,148]⟩,⟨.d .b .z .a,.d .z .b .f,.z, .b, .f,14,[53,55,100,125,148]⟩,⟨.d .b .z .f,.d .z .b .f,.z, .b, .f,27,[53,100,125,148]⟩,⟨.a .z .g .g,.a .z .f .c,.a, .b, .z,49,[74,100,123,124]⟩,
  ⟨.d .a .b .z,.d .z .b .f,.a, .b, .z,62,[53,74,100,123,148]⟩,⟨.d .b .z .d,.d .a .g .g,.a, .f, .z,39,[30,55,102,127,148]⟩,⟨.a .z .f .d,.a .a .z .z,.a, .f, .a,62,[101,102,126,148]⟩,⟨.d .a .f .a,.d .a .f .z,.a, .f, .z,63,[30,55,101,102,148]⟩,⟨.d .z .e .c,.d .b .z .d,.z, .e, .c,63,[30,55,78,103,148]⟩,⟨.d .a .f .z,.d .z .e .c,.z, .e, .c,51,[30,55,78,101,148]⟩,
  ⟨.d .z .e .c,.a .b .a .z,.z, .e, .c,39,[30,55,76,101,148]⟩,⟨.a .z .c .d,.d .z .e .c,.z, .e, .c,27,[30,53,76,101,148]⟩,⟨.d .z .e .c,.a .a .f .z,.z, .e, .c,15,[28,53,76,101,148]⟩,⟨.d .a .z .e,.d .a .d .f,.a, .d, .f,39,[29,55,102,151,174]⟩,⟨.d .a .d .f,.d .a .g .c,.a, .f, .z,87,[29,55,102,148,151]⟩,⟨.d .z .b .d,.d .a .a .e,.a, .a, .e,39,[29,55,102,127,150]⟩,
  ⟨.d .a .a .e,.d .a .f .z,.a, .f, .z,75,[29,55,102,127,148]⟩,⟨.d .a .f .a,.d .a .f .z,.a, .f, .z,63,[29,55,101,102,148]⟩,⟨.d .z .c .c,.d .z .b .d,.z, .b, .d,63,[29,55,78,103,150]⟩,⟨.d .z .b .d,.d .b .z .g,.a, .f, .b,75,[29,55,78,103,148]⟩,⟨.d .a .f .z,.d .a .f .b,.a, .f, .z,51,[29,55,78,101,148]⟩,⟨.d .a .f .z,.a .b .a .z,.a, .f, .b,39,[29,55,76,101,148]⟩,
  ⟨.d .z .e .c,.d .a .f .b,.z, .e, .c,14,[53,55,76,101,148]⟩,⟨.a .z .c .d,.d .z .e .c,.z, .e, .c,27,[53,76,101,148]⟩,⟨.d .z .e .c,.a .b .z .g,.a, .f, .b,38,[51,53,74,101,148]⟩,⟨.d .a .b .z,.d .a .f .b,.a, .b, .z,50,[51,53,74,123,148]⟩,⟨.d .a .b .z,.a .b .e .c,.a, .b, .z,74,[51,53,74,123,146]⟩,⟨.a .z .c .c,.d .a .b .z,.a, .b, .z,26,[26,51,74,123,146]⟩,
  ⟨.d .a .d .z,.d .a .b .z,.a, .b, .z,25,[26,74,96,123,146]⟩,⟨.a .z .d .g,.d .b .z .e,.a, .d, .z,38,[50,75,100,125,148]⟩,⟨.a .z .c .c,.d .z .b .f,.z, .b, .f,26,[26,51,100,125,148]⟩,⟨.d .a .d .z,.d .z .b .f,.z, .b, .f,25,[26,75,100,125,148]⟩,⟨.d .z .b .f,.a .b .b .c,.z, .b, .f,50,[26,75,98,125,148]⟩,⟨.a .z .g .g,.d .z .b .f,.z, .b, .f,62,[26,75,98,123,148]⟩,
  ⟨.d .z .b .f,.a .b .e .c,.z, .b, .f,74,[26,75,98,123,146]⟩,⟨.d .a .b .z,.d .z .b .f,.z, .b, .f,37,[26,96,98,123,146]⟩,⟨.a .a .g .c,.d .b .z .c,.a, .b, .z,25,[27,53,98,125,148]⟩,⟨.d .z .f .f,.a .a .g .d,.z, .f, .f,38,[29,52,55,125,148]⟩,⟨.d .z .c .f,.d .a .g .c,.a, .d, .z,87,[29,52,54,148,151]⟩,⟨.d .z .c .z,.d .a .d .z,.a, .d, .z,75,[29,52,54,127,148]⟩,
  ⟨.d .a .d .z,.d .z .f .f,.z, .f, .f,27,[29,52,125,127,148]⟩,⟨.a .a .z .z,.d .z .f .f,.z, .f, .f,63,[29,52,125,148]⟩,⟨.d .z .d .b,.d .z .f .f,.z, .f, .f,14,[27,52,125,148]⟩,⟨.d .z .f .f,.d .a .b .z,.z, .f, .f,26,[27,98,125,148]⟩,⟨.a .z .g .g,.d .z .f .f,.z, .f, .f,62,[27,98,123,148]⟩,⟨.d .z .f .f,.a .b .e .c,.z, .f, .f,74,[27,98,123,146]⟩,
  ⟨.d .z .b .f,.d .z .f .f,.z, .b, .f,13,[96,98,123,146]⟩,⟨.d .z .b .f,.a .b .b .b,.z, .b, .f,49,[96,121,123,146]⟩,⟨.a .z .g .f,.d .z .b .f,.z, .b, .f,61,[96,121,144,146]⟩,⟨.d .z .b .f,.d .a .e .g,.z, .b, .f,73,[96,121,144]⟩,⟨.a .z .d .g,.d .a .b .e,.a, .b, .z,38,[50,75,124,149,172]⟩,⟨.a .z .f .c,.d .z .g .b,.z, .g, .b,50,[74,99,124,149,172]⟩,
  ⟨.d .z .g .b,.d .a .b .z,.z, .g, .b,37,[50,99,124,149,172]⟩,⟨.d .a .f .g,.a .b .g .z,.a, .b, .e,87,[28,53,124,149,172]⟩,⟨.d .a .d .b,.d .a .b .e,.a, .b, .e,26,[28,51,124,149,172]⟩,⟨.d .z .g .b,.d .a .b .e,.z, .g, .b,25,[28,99,124,149,172]⟩,⟨.d .z .g .b,.d .a .z .a,.z, .g, .b,14,[99,124,149,172]⟩,⟨.d .z .g .b,.a .b .c .g,.z, .g, .b,62,[99,122,149,172]⟩,
  ⟨.a .a .a .c,.d .z .g .b,.z, .g, .b,74,[99,122,147,172]⟩,⟨.d .z .g .b,.a .b .f .g,.z, .g, .b,86,[99,122,147,170]⟩,⟨.d .a .g .d,.d .z .g .b,.z, .g, .b,73,[99,122,145,170]⟩,⟨.d .z .g .b,.d .z .g .d,.a, .e, .g,61,[96,99,145,170]⟩
]
noncomputable def db3 : Bx8 := .n8 (.n8 (.n8 (.lf [26,48]) (.lf [16,67,89]) (.lf [49,70]) (.lf [66,69]) (.lf [42,67]) (.lf [69,90,93]) (.lf [40,65,67]) (.lf [38,63,88])) (.n8 (.lf [41,42,88]) (.lf [14,39,88]) (.lf [17,38,41]) (.lf [37,38,86,108]) (.lf [10,35,84,109]) (.lf [16,39,86]) (.lf [16,39,88]) (.lf [14,39,110,113])) (.n8 (.lf [10,35,58,85]) (.lf [13,34,37]) (.lf [34,59,106,109]) (.lf [34,59,82,109]) (.lf [29,55,78,103,150]) (.lf [33,34,58,80]) (.lf [96,121,144]) (.lf [10,35,82,109])) (.n8 (.lf [29,52,54,127,150]) (.lf [9,30,33]) (.lf [51,53,98,125,172]) (.lf [29,55,78,103,126]) (.lf [7,29]) (.lf [29,52,54,127,174]) (.lf [29,52,54,151,174]) (.lf [51,74,99,124,149])) (.n8 (.lf [29,52,54,79,102]) (.lf [27,50,99,124,149]) (.lf [27,28]) (.lf [29,52,54,103,126]) (.lf [29,52,77,103,126]) (.lf [29,52,77,100,102]) (.lf [77,78,102,124]) (.lf [29,52,77,124,126])) (.n8 (.lf [29,52,77,124,149]) (.lf [27,50,75,122,149]) (.lf [51,74,99,122,149]) (.lf [53,76,101,148]) (.lf [72,97,120,122,147]) (.lf [29,52,77,100,125]) (.lf [70,95,118,141,164]) (.lf [27,50,99,122,149])) (.n8 (.lf [50,76,99,100]) (.lf [48,73,120,122,147]) (.lf [26,50,72]) (.lf [29,52,125,172]) (.lf [96,98,147,170]) (.lf [48,73,96,145,147]) (.lf [27,98,123,146]) (.lf [73,74,98,120])) (.n8 (.lf [49,73,94]) (.lf [165,166,190]) (.lf [99,122,145,170]) (.lf [93,94,118,140]) (.lf [96,99,123,145]) (.lf [70,95,118,167,168]) (.lf [161,162,186]) (.lf [95,97,121,142]))) (.n8 (.n8 (.lf [89,90,114,136]) (.lf [29,124,149,172]) (.lf [118,120,144,167]) (.lf [70,95,118,165,190]) (.lf [164,167,191]) (.lf [29,55,78,151,174]) (.lf [91,117,138,141]) (.lf [29,52,149,172])) (.n8 (.lf [77,100,125,172]) (.lf [156,159,183]) (.lf [53,54,100,125,172]) (.lf [16,41,43]) (.lf [137,138,162,186]) (.lf [29,55,102,127,150]) (.lf [114,140,163,164]) (.lf [65,66,90,112])) (.n8 (.lf [50,75,124,149,172]) (.lf [28,53,100,125,172]) (.lf [41,42,90,112]) (.lf [160,163,187]) (.lf [57,58,82,104]) (.lf [28,51,124,149,172]) (.lf [51,53,122,149,172]) (.lf [157,158,182])) (.n8 (.lf [61,62,86,108]) (.lf [29,55,126,151,174]) (.lf [85,86,110,132]) (.lf [29,79,102,125,174]) (.lf [40,67,89]) (.lf [29,52,126,151,174]) (.lf [10,35,106,109]) (.lf [38,63,110,113])) (.n8 (.lf [29,52,54,127,148]) (.lf [81,82,106,128]) (.lf [28,51,52]) (.lf [29,55,125,126,174]) (.lf [153,154,178]) (.lf [129,130,154,178]) (.lf [29,55,102,151,174]) (.lf [38,87,88])) (.n8 (.lf [29,55,78,125,174]) (.lf [27,98,147,172]) (.lf [149,150,174]) (.lf [53,76,149,172]) (.lf [53,54,78,100]) (.lf [27,98,147,170]) (.lf [98,124,147,148]) (.lf [96,99,145,170])) (.n8 (.lf [29,55,78,101,148]) (.lf [101,102,126,148]) (.lf [51,53,74,101,148]) (.lf [121,122,146,170]) (.lf [26,51,121,122,170]) (.lf [53,54,124,149,174]) (.lf [30,53,124,149,174]) (.lf [28,53,124,149,174])) (.n8 (.lf [26,51,122,147,170]) (.lf [144,147,171]) (.lf [26,120,122,147,170]) (.lf [148,151,175]) (.lf [145,146,170]) (.lf [97,98,122,144]) (.lf [73,74,98,122,144]) (.lf [30,79,102,127,148]))) (.n8 (.n8 (.lf [152,155,179]) (.lf [28,53,100,125,148]) (.lf [76,79,103,125]) (.lf [51,53,98,125,148]) (.lf [30,55,78,127,148]) (.lf [77,100,125,148]) (.lf [53,54,100,125,148]) (.lf [29,55,78,148,151])) (.n8 (.lf [51,77,98,101]) (.lf [51,53,98,123,148]) (.lf [123,149,170,173]) (.lf [125,126,150,174]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok2 : eqOptBx (runSteps 6 fl0 axBx db2 steps2) db3 = true := by decide +kernel

noncomputable def steps3 : List St := [
  ⟨.d .z .f .d,.d .a .e .g,.z, .f, .d,49,[96,145,147,170]⟩,⟨.d .a .g .d,.d .z .f .d,.z, .f, .d,73,[96,145,170]⟩,⟨.d .z .f .d,.a .b .f .f,.z, .f, .d,85,[96,145,168]⟩,⟨.d .z .b .f,.d .z .f .d,.a, .e, .g,72,[96,121,168]⟩,⟨.a .a .g .c,.d .a .b .f,.a, .b, .f,25,[27,53,122,149,172]⟩,⟨.d .z .d .b,.d .a .z .g,.a, .z, .g,14,[27,52,149,172]⟩,
  ⟨.d .a .z .g,.d .a .b .f,.a, .b, .f,26,[27,122,149,172]⟩,⟨.a .a .a .c,.d .a .b .f,.a, .b, .f,74,[27,122,147,172]⟩,⟨.d .a .b .f,.a .b .f .g,.a, .b, .f,86,[27,122,147,170]⟩,⟨.d .a .g .b,.d .a .b .f,.a, .f, .d,13,[120,122,147,170]⟩,⟨.d .a .f .d,.a .b .c .f,.a, .f, .d,61,[120,145,147,170]⟩,⟨.d .a .g .d,.d .a .f .d,.a, .f, .d,73,[120,145,170]⟩,
  ⟨.d .a .f .d,.a .b .f .f,.a, .f, .d,85,[120,145,168]⟩,⟨.d .a .z .b,.d .a .f .d,.a, .f, .f,72,[118,120,167,168]⟩,⟨.d .a .f .f,.d .a .e .g,.a, .f, .f,60,[96,118,167,168]⟩,⟨.d .a .e .b,.d .a .c .a,.a, .c, .a,75,[29,55,126,149,174]⟩,⟨.d .a .c .a,.a .b .d .z,.a, .c, .a,63,[29,55,124,149,174]⟩,⟨.d .a .f .g,.d .a .c .a,.a, .c, .a,14,[53,55,124,149,174]⟩,
  ⟨.d .a .f .e,.d .a .c .a,.a, .c, .a,27,[53,124,149,174]⟩,⟨.d .a .c .a,.a .b .g .z,.a, .c, .a,87,[53,124,149,172]⟩,⟨.d .a .e .f,.d .a .c .a,.a, .c, .a,74,[53,98,124,147,172]⟩,⟨.d .a .c .a,.d .z .c .b,.a, .c, .a,62,[51,53,98,147,172]⟩,⟨.d .a .c .a,.a .b .f .g,.a, .c, .a,86,[51,53,98,147,170]⟩,⟨.a .z .c .c,.d .a .c .a,.a, .c, .a,26,[26,51,98,147,170]⟩,
  ⟨.d .z .f .b,.d .a .c .a,.a, .c, .a,25,[26,72,98,147,170]⟩,⟨.d .a .c .a,.d .a .e .e,.a, .c, .a,13,[72,98,147,170]⟩,⟨.d .b .a .a,.a .b .e .c,.a, .f, .e,74,[51,53,98,123,146]⟩,⟨.a .z .c .c,.d .a .f .e,.a, .f, .e,26,[26,51,98,123,146]⟩,⟨.d .z .f .b,.d .a .f .e,.a, .f, .e,25,[26,72,98,123,146]⟩,⟨.d .a .f .e,.d .z .f .f,.a, .f, .e,13,[72,98,123,146]⟩,
  ⟨.d .a .f .e,.d .a .c .a,.a, .f, .g,73,[72,98,123,170]⟩,⟨.d .z .f .b,.d .a .g .z,.a, .g, .z,25,[26,72,122,147,170]⟩,⟨.d .a .g .z,.d .a .b .f,.a, .g, .z,13,[72,122,147,170]⟩,⟨.a .z .f .b,.d .a .f .c,.a, .g, .b,60,[97,98,122,146,170]⟩,⟨.d .a .g .b,.d .a .g .z,.a, .g, .z,73,[72,97,98,122,170]⟩,⟨.d .a .g .z,.d .a .f .g,.a, .f, .g,61,[72,97,98,170]⟩,
  ⟨.a .b .a .z,.a .a .g .d,.a, .g, .z,38,[52,55,79,101]⟩,⟨.d .a .f .z,.d .a .g .z,.a, .f, .z,39,[29,52,55,101,148]⟩,⟨.d .a .d .z,.d .a .f .z,.a, .d, .z,27,[29,52,101,127,148]⟩,⟨.d .z .d .c,.d .z .c .c,.z, .c, .c,27,[29,52,78,103,126]⟩,⟨.d .z .d .z,.d .z .d .c,.z, .d, .z,51,[29,52,54,79,126]⟩,⟨.d .z .d .z,.d .a .g .z,.z, .d, .z,27,[29,52,79,101,126]⟩,
  ⟨.d .z .c .c,.d .z .d .z,.z, .c, .c,39,[29,52,101,103,126]⟩,⟨.d .a .f .a,.d .z .c .c,.z, .c, .c,51,[29,52,101,126,148]⟩,⟨.d .z .c .c,.d .a .d .z,.z, .d, .z,63,[29,52,101,148]⟩,⟨.d .a .d .b,.d .z .d .z,.z, .d, .c,14,[51,52,101,148]⟩,⟨.d .z .d .c,.d .a .f .b,.z, .d, .c,26,[51,74,101,148]⟩,⟨.a .z .f .c,.d .z .d .c,.z, .d, .c,50,[51,74,99,148]⟩,
  ⟨.a .b .c .g,.a .b .e .c,.a, .d, .z,61,[99,125,146,149]⟩,⟨.d .z .c .g,.d .a .d .z,.z, .c, .g,62,[51,74,99,146,149]⟩,⟨.d .z .d .c,.d .z .c .g,.z, .c, .g,74,[51,74,99,146]⟩,⟨.d .z .d .b,.d .z .d .z,.z, .d, .z,14,[27,52,101,148]⟩,⟨.d .z .d .z,.a .a .g .c,.z, .d, .z,26,[27,50,101,148]⟩,⟨.d .z .c .f,.a .a .g .d,.z, .c, .f,27,[29,52,77,151,174]⟩,
  ⟨.d .z .c .f,.d .a .g .c,.z, .c, .f,87,[29,52,77,148,151]⟩,⟨.d .z .e .z,.d .z .e .e,.z, .e, .z,62,[29,52,77,100,149]⟩,⟨.d .z .c .f,.d .z .e .z,.z, .e, .z,74,[29,52,77,100,151]⟩,⟨.d .z .c .z,.a .a .g .d,.z, .c, .z,27,[29,52,77,127,150]⟩,⟨.d .z .d .e,.d .z .d .d,.z, .d, .d,51,[29,52,77,100,126]⟩,⟨.d .z .d .d,.d .z .c .z,.z, .d, .d,63,[29,52,77,100,150]⟩,
  ⟨.d .z .d .d,.d .z .e .z,.z, .d, .d,75,[29,52,77,100]⟩,⟨.d .z .d .b,.d .z .d .d,.z, .d, .d,14,[27,52,77,100]⟩,⟨.d .z .d .d,.a .a .g .c,.z, .d, .d,26,[27,50,77,100]⟩,⟨.d .z .f .z,.d .z .d .d,.z, .d, .e,38,[27,50,99,100]⟩,⟨.d .z .d .e,.d .z .d .z,.z, .d, .z,50,[27,50,99,148]⟩,⟨.d .z .d .a,.d .a .d .z,.z, .d, .a,62,[27,50,99,146,149]⟩,
  ⟨.d .z .d .z,.d .z .d .a,.z, .d, .a,74,[27,50,99,146]⟩,⟨.d .z .f .b,.d .z .d .a,.z, .e, .z,13,[50,72,99,146]⟩,⟨.d .z .e .z,.d .z .c .g,.z, .c, .g,25,[72,74,99,146]⟩,⟨.d .z .c .g,.a .b .z .f,.z, .c, .g,37,[72,97,99,146]⟩,⟨.d .a .f .g,.d .z .c .g,.z, .e, .z,49,[72,97,146,170]⟩,⟨.d .a .e .a,.d .z .d .e,.z, .d, .e,49,[27,50,100,147,172]⟩,
  ⟨.d .a .a .e,.d .a .d .f,.z, .e, .e,75,[29,55,102,127,174]⟩,⟨.d .a .d .c,.d .z .e .e,.z, .e, .e,63,[29,55,102,125,174]⟩,⟨.a .z .f .d,.d .z .e .e,.z, .e, .e,62,[29,55,101,102,174]⟩,⟨.d .z .b .d,.d .a .z .e,.z, .b, .d,75,[29,55,78,103,174]⟩,⟨.d .z .e .e,.d .z .b .d,.z, .b, .d,51,[29,55,78,101,174]⟩,⟨.d .z .b .d,.d .a .g .z,.z, .b, .d,39,[29,52,55,101,174]⟩,
  ⟨.d .z .c .e,.d .z .b .d,.z, .b, .d,27,[29,52,101,127,174]⟩,⟨.d .a .e .b,.d .a .c .e,.z, .c, .e,75,[29,52,126,149,174]⟩,⟨.d .z .c .c,.d .z .c .e,.z, .c, .c,74,[29,52,101,126,174]⟩,⟨.d .z .c .c,.d .z .b .d,.z, .b, .d,63,[29,52,101,174]⟩,⟨.d .z .b .d,.a .b .g .z,.z, .b, .d,87,[29,52,101,172]⟩,⟨.d .z .d .b,.d .z .b .d,.z, .c, .c,14,[27,52,101,172]⟩,
  ⟨.d .z .c .c,.a .a .g .c,.z, .c, .c,26,[27,50,101,172]⟩,⟨.d .z .d .e,.d .z .c .c,.z, .c, .c,50,[27,50,147,172]⟩,⟨.d .z .c .c,.a .b .f .g,.z, .c, .c,86,[27,50,147,170]⟩,⟨.d .z .f .b,.d .z .c .c,.z, .c, .e,13,[50,72,147,170]⟩,⟨.d .a .d .b,.d .z .f .c,.z, .d, .e,14,[51,52,125,172]⟩,⟨.d .z .d .e,.d .z .c .b,.z, .c, .b,26,[51,98,125,172]⟩,
  ⟨.d .a .b .e,.d .a .z .a,.z, .e, .e,14,[51,124,149,172]⟩,⟨.d .a .e .f,.d .z .e .e,.z, .e, .e,74,[51,98,124,147,172]⟩,⟨.d .z .e .e,.d .z .c .b,.z, .c, .b,62,[51,98,147,172]⟩,⟨.d .z .c .b,.a .z .f .c,.z, .c, .b,49,[51,74,100,147,172]⟩,⟨.d .z .e .c,.d .a .e .c,.z, .e, .c,74,[53,76,101,172]⟩,⟨.d .z .e .c,.a .b .z .g,.z, .e, .c,38,[51,53,74,101,172]⟩,
  ⟨.d .a .d .b,.d .z .b .d,.z, .b, .d,14,[51,52,101,172]⟩,⟨.d .z .b .d,.d .z .e .c,.z, .b, .d,26,[51,74,101,172]⟩,⟨.d .z .c .b,.d .z .b .d,.z, .b, .d,50,[51,74,147,172]⟩,⟨.d .z .b .d,.a .b .f .g,.z, .b, .d,86,[51,74,147,170]⟩,⟨.d .z .c .e,.d .z .b .d,.z, .c, .b,25,[72,74,147,170]⟩,⟨.d .z .c .b,.a .b .z .f,.z, .c, .b,37,[72,97,147,170]⟩,
  ⟨.d .z .e .z,.d .z .c .b,.z, .c, .e,73,[72,97,170]⟩,⟨.d .z .c .e,.a .b .f .f,.z, .c, .e,85,[72,97,168]⟩,⟨.d .z .z .z,.d .a .e .e,.z, .e, .z,13,[48,98,147,170]⟩,⟨.d .z .z .z,.d .z .f .f,.z, .e, .c,13,[48,98,123,146]⟩,⟨.d .z .e .c,.d .z .e .z,.z, .e, .e,73,[48,98,123,170]⟩,⟨.d .z .z .z,.d .a .b .f,.z, .f, .z,13,[48,122,147,170]⟩,
  ⟨.d .a .g .b,.d .z .f .z,.z, .f, .z,73,[48,97,98,122,170]⟩,⟨.a .z .d .g,.d .z .d .d,.z, .d, .d,38,[27,50,75,100]⟩,⟨.d .z .d .d,.a .b .b .c,.z, .d, .d,50,[27,50,75,98]⟩,⟨.d .z .z .z,.d .z .d .d,.z, .d, .d,13,[48,50,75,98]⟩,⟨.d .z .d .d,.a .a .g .b,.z, .d, .d,25,[48,73,75,98]⟩,⟨.a .z .d .f,.d .z .d .d,.z, .f, .c,37,[48,73,96,98]⟩,
  ⟨.d .z .f .c,.d .z .f .z,.z, .f, .z,48,[48,73,98,122,170]⟩,⟨.d .z .f .z,.d .z .e .e,.z, .e, .e,61,[48,73,98,170]⟩,⟨.d .z .z .z,.d .z .d .a,.z, .d, .a,13,[48,50,99,146]⟩,⟨.d .z .d .a,.a .a .g .b,.z, .d, .a,25,[48,73,99,146]⟩,⟨.d .z .e .e,.d .z .d .a,.z, .e, .e,49,[48,73,146,170]⟩,⟨.d .z .z .z,.d .z .c .c,.z, .c, .c,13,[48,50,147,170]⟩,
  ⟨.d .z .c .c,.a .a .g .b,.z, .f, .z,25,[48,73,147,170]⟩,⟨.d .z .e .e,.d .z .f .z,.z, .e, .e,73,[48,73,170]⟩,⟨.d .z .e .e,.a .b .f .f,.z, .e, .e,85,[48,73,168]⟩,⟨.d .z .e .e,.d .z .g .z,.z, .f, .f,24,[73,94,168]⟩,⟨.d .z .c .e,.d .z .f .f,.a, .z, .e,36,[94,97,168]⟩,⟨.d .a .z .e,.a .b .c .e,.a, .z, .e,47,[97,118,168]⟩,
  ⟨.d .a .f .f,.d .a .z .e,.a, .z, .e,48,[118,167,168]⟩,⟨.d .a .z .e,.a .c .z .a,.a, .z, .e,84,[118,167,190]⟩,⟨.d .a .z .e,.d .a .z .d,.a, .a, .e,95,[118,164,167]⟩,⟨.d .a .c .a,.d .a .g .a,.a, .b, .f,85,[72,98,144,147]⟩,⟨.d .a .f .e,.d .a .b .f,.a, .b, .f,73,[72,98,123,144]⟩,⟨.d .a .g .e,.d .a .b .f,.a, .b, .f,61,[72,97,98,144]⟩,
  ⟨.d .a .b .f,.d .z .c .g,.a, .b, .f,49,[72,97,144,146]⟩,⟨.d .z .c .b,.d .a .g .a,.a, .c, .a,85,[72,97,144,147]⟩,⟨.d .a .b .f,.d .a .c .a,.a, .b, .f,73,[72,97,144]⟩,⟨.d .z .e .z,.d .a .g .a,.z, .e, .z,85,[48,98,144,147]⟩,⟨.d .z .e .c,.d .z .e .z,.z, .e, .z,73,[48,98,123,144]⟩,⟨.d .a .g .f,.d .z .d .d,.z, .e, .c,37,[48,73,98,122,144]⟩,
  ⟨.d .z .e .c,.d .z .e .z,.z, .e, .z,61,[48,73,98,144]⟩,⟨.d .z .e .z,.d .z .d .a,.z, .e, .z,49,[48,73,144,146]⟩,⟨.d .z .f .z,.d .a .g .a,.z, .e, .c,85,[48,73,144,147]⟩,⟨.d .z .e .z,.d .z .e .c,.z, .e, .z,73,[48,73,144]⟩,⟨.d .z .e .z,.d .z .g .z,.z, .e, .c,24,[73,94,144]⟩,⟨.d .a .b .f,.d .z .e .c,.a, .c, .a,36,[94,97,144]⟩,
  ⟨.d .a .c .a,.a .b .c .e,.a, .c, .a,47,[97,118,144]⟩,⟨.a .a .a .a,.d .z .b .f,.a, .c, .e,60,[96,118,143,144]⟩,⟨.d .a .c .e,.d .a .c .a,.a, .c, .a,48,[118,143,144]⟩,⟨.d .a .c .a,.a .b .f .e,.a, .c, .a,72,[118,143,166]⟩,⟨.d .a .c .a,.d .a .a .e,.a, .a, .e,83,[118,143,164]⟩,⟨.a .z .g .d,.a .a .a .z,.a, .d, .z,70,[117,118,142,164]⟩,
  ⟨.d .a .d .z,.d .a .a .e,.a, .d, .c,71,[117,118,164]⟩,⟨.d .a .z .b,.a .z .g .e,.a, .z, .b,59,[94,96,120,144,167]⟩,⟨.d .a .z .b,.d .a .f .d,.a, .z, .b,72,[94,96,120,167,168]⟩,⟨.d .a .z .b,.d .a .e .g,.a, .d, .f,60,[94,96,167,168]⟩,⟨.d .a .d .f,.d .z .c .e,.a, .d, .f,48,[72,94,167,168]⟩,⟨.d .a .d .f,.d .z .f .f,.z, .f, .f,36,[94,167,168]⟩,
  ⟨.d .z .f .f,.a .c .z .a,.z, .f, .f,84,[94,167,190]⟩,⟨.d .z .f .f,.d .a .z .d,.a, .d, .f,95,[94,164,167]⟩,⟨.a .z .g .e,.d .a .b .f,.a, .e, .a,48,[72,94,119,144]⟩,⟨.d .a .e .a,.d .z .e .c,.a, .e, .a,36,[94,119,144]⟩,⟨.d .z .d .c,.d .z .e .b,.z, .d, .c,74,[51,74,99,122]⟩,⟨.d .z .d .z,.d .z .e .g,.z, .d, .z,74,[27,50,99,122]⟩,
  ⟨.d .z .f .b,.d .z .d .z,.z, .e, .b,13,[50,72,99,122]⟩,⟨.d .z .e .b,.d .z .d .c,.z, .d, .c,25,[72,74,99,122]⟩,⟨.d .z .d .c,.a .b .z .f,.z, .d, .c,37,[72,97,99,122]⟩,⟨.a .z .f .b,.d .z .d .c,.z, .d, .c,49,[72,97,120,122]⟩,⟨.d .z .d .c,.a .b .c .f,.z, .d, .c,61,[72,97,120,145]⟩,⟨.d .z .z .z,.d .z .d .z,.z, .d, .z,13,[48,50,99,122]⟩,
  ⟨.d .z .d .z,.a .a .g .b,.z, .d, .z,25,[48,73,99,122]⟩,⟨.d .z .f .g,.d .z .d .d,.z, .d, .d,37,[48,73,98,120]⟩,⟨.d .z .d .d,.d .z .d .z,.z, .d, .z,49,[48,73,120,122]⟩,⟨.d .z .d .z,.a .b .c .f,.z, .d, .z,61,[48,73,120,145]⟩,⟨.d .z .d .z,.d .z .g .z,.z, .e, .b,24,[73,94,120,145]⟩,⟨.d .z .d .c,.d .z .e .b,.z, .d, .c,36,[94,97,120,145]⟩,
  ⟨.a .z .g .e,.d .z .d .c,.z, .d, .c,48,[94,119,120,145]⟩,⟨.a .b .e .a,.a .b .f .e,.z, .e, .b,71,[119,121,145,166]⟩,⟨.d .z .d .c,.d .z .e .b,.z, .d, .c,60,[94,119,145,166]⟩,⟨.d .a .e .a,.d .z .d .c,.z, .d, .c,72,[94,119,166]⟩,⟨.d .z .d .c,.d .a .d .f,.z, .e, .g,83,[94,119,164]⟩,⟨.d .a .d .c,.d .z .e .g,.z, .e, .g,59,[94,117,164]⟩,
  ⟨.d .z .e .g,.a .b .b .z,.z, .e, .g,47,[92,117,164]⟩,⟨.a .a .a .a,.a .z .g .e,.a, .d, .c,59,[94,96,120,143]⟩,⟨.d .a .d .c,.d .z .b .f,.a, .e, .a,60,[94,96,143,144]⟩,⟨.d .a .e .a,.d .a .b .f,.a, .e, .a,48,[72,94,143,144]⟩,⟨.d .a .e .a,.d .z .e .c,.z, .e, .c,36,[94,143,144]⟩,⟨.d .z .e .c,.a .b .f .e,.z, .e, .c,72,[94,143,166]⟩,
  ⟨.d .z .e .c,.d .a .d .f,.a, .e, .a,83,[94,143,164]⟩,⟨.d .a .g .a,.a .b .c .f,.a, .e, .c,72,[120,123,147,171]⟩,⟨.d .z .e .d,.d .a .e .c,.z, .e, .d,61,[72,97,120,147,171]⟩,⟨.d .z .c .b,.d .z .e .d,.z, .c, .b,85,[72,97,120,147]⟩,⟨.a .z .f .b,.d .z .c .g,.z, .c, .g,49,[72,97,120,146]⟩,⟨.d .z .c .g,.d .z .c .b,.z, .c, .b,73,[72,97,120]⟩,
  ⟨.a .z .g .e,.d .z .c .b,.z, .c, .b,48,[72,94,119,120]⟩,⟨.d .z .f .a,.d .a .e .c,.z, .c, .g,61,[48,73,120,147,171]⟩,⟨.d .z .f .z,.d .z .c .g,.z, .c, .g,85,[48,73,120,147]⟩,⟨.d .z .d .d,.d .z .d .a,.z, .d, .a,49,[48,73,120,146]⟩,⟨.d .z .d .a,.d .z .c .g,.z, .c, .g,73,[48,73,120]⟩,⟨.d .z .c .g,.d .z .g .z,.z, .d, .a,24,[73,94,120]⟩,
  ⟨.d .z .c .b,.d .z .d .a,.z, .c, .b,36,[94,119,120]⟩,⟨.d .z .c .b,.a .b .e .a,.z, .c, .b,60,[94,119,142]⟩,⟨.a .z .f .z,.d .a .d .z,.z, .d, .a,58,[93,94,118,142,164]⟩,⟨.d .z .d .a,.d .z .c .b,.z, .d, .d,59,[93,94,142,164]⟩,⟨.d .z .d .d,.d .a .e .a,.z, .d, .d,71,[93,94,164]⟩,⟨.d .a .z .g,.a .a .g .c,.z, .e, .d,26,[27,50,149,172]⟩,
  ⟨.d .z .e .d,.a .b .f .g,.z, .e, .d,86,[27,50,147,149,170]⟩,⟨.d .z .e .a,.a .b .e .c,.z, .e, .a,61,[27,50,75,146,149]⟩,⟨.d .z .e .a,.d .z .e .d,.z, .e, .d,73,[27,50,75,149,170]⟩,⟨.d .z .d .g,.a .a .z .z,.z, .d, .g,62,[29,52,77,126,148]⟩,⟨.d .z .d .g,.d .z .c .z,.z, .c, .z,63,[29,52,77,148,150]⟩,⟨.d .z .c .z,.d .z .c .f,.z, .c, .z,75,[29,52,77,148]⟩,
  ⟨.d .z .d .b,.d .z .c .z,.z, .c, .z,14,[27,52,77,148]⟩,⟨.d .z .c .z,.a .a .g .c,.z, .c, .z,26,[27,50,77,148]⟩,⟨.a .z .d .g,.d .z .c .z,.z, .c, .z,38,[27,50,75,148]⟩,⟨.d .z .c .z,.d .z .e .d,.z, .c, .f,74,[27,50,75,170]⟩,⟨.d .z .z .z,.d .z .c .f,.z, .c, .f,13,[48,50,75,170]⟩,⟨.d .z .c .f,.a .a .g .b,.z, .c, .f,25,[48,73,75,170]⟩,
  ⟨.a .z .d .f,.d .z .c .f,.z, .d, .g,37,[48,73,96,170]⟩,⟨.d .z .c .z,.d .z .e .a,.z, .c, .z,74,[27,50,75,146]⟩,⟨.d .z .z .z,.d .z .c .z,.z, .c, .z,13,[48,50,75,146]⟩,⟨.d .z .c .z,.a .a .g .b,.z, .c, .z,25,[48,73,75,146]⟩,⟨.a .z .d .f,.d .z .c .z,.z, .c, .z,37,[48,73,96,146]⟩,⟨.d .a .g .a,.d .z .f .e,.z, .e, .a,72,[48,73,96,147,171]⟩,
  ⟨.d .z .c .z,.d .z .e .a,.z, .e, .a,73,[48,73,96,171]⟩,⟨.d .z .d .g,.d .z .e .a,.z, .d, .g,85,[48,73,96]⟩,⟨.d .z .d .g,.d .z .z .b,.z, .d, .g,24,[70,73,96]⟩,⟨.a .z .f .a,.d .z .d .g,.z, .e, .a,36,[70,95,96]⟩,⟨.d .a .z .b,.d .z .e .a,.z, .e, .a,47,[70,96,120,167,168]⟩,⟨.d .z .e .a,.d .a .e .g,.z, .e, .a,60,[70,96,167,168]⟩,
  ⟨.d .z .e .a,.d .z .c .e,.z, .c, .e,48,[70,72,167,168]⟩,⟨.d .z .e .e,.d .z .z .b,.z, .e, .a,24,[70,73,168]⟩,⟨.d .z .c .e,.d .z .e .a,.z, .c, .e,36,[70,167,168]⟩,⟨.d .z .c .e,.a .c .z .a,.z, .c, .e,84,[70,167,190]⟩,⟨.d .z .c .e,.d .a .z .d,.z, .e, .a,95,[70,164,167]⟩,⟨.d .z .e .z,.d .z .z .b,.z, .e, .z,24,[70,73,144]⟩,
  ⟨.a .z .f .a,.d .z .e .z,.z, .e, .d,36,[70,95,144]⟩,⟨.d .z .d .z,.d .z .z .b,.z, .d, .z,24,[70,73,120,145]⟩,⟨.a .z .f .a,.d .z .d .z,.z, .d, .z,36,[70,95,120,145]⟩,⟨.d .z .f .c,.a .b .b .b,.z, .e, .e,49,[48,73,96,121]⟩,⟨.d .z .e .e,.d .z .z .b,.z, .e, .e,24,[70,73,96,121]⟩,⟨.a .z .f .a,.d .z .e .e,.z, .e, .e,36,[70,95,96,121]⟩,
  ⟨.a .b .c .e,.d .z .e .b,.z, .e, .b,59,[95,97,121,145,166]⟩,⟨.d .z .e .e,.d .z .e .b,.z, .e, .b,48,[70,95,121,145,166]⟩,⟨.d .z .d .z,.d .z .e .b,.z, .d, .z,60,[70,95,145,166]⟩,⟨.d .z .e .d,.d .z .d .z,.z, .d, .z,72,[70,95,166]⟩,⟨.d .z .d .z,.d .z .e .a,.z, .e, .b,83,[70,95,164]⟩,⟨.d .z .d .d,.d .z .e .b,.z, .d, .d,47,[70,93,164]⟩,
  ⟨.d .z .d .d,.a .b .z .d,.z, .d, .d,35,[68,93,164]⟩,⟨.d .z .d .d,.d .z .z .e,.z, .e, .b,34,[90,93,164]⟩,⟨.d .z .e .g,.d .z .e .b,.z, .e, .b,46,[90,117,164]⟩,⟨.d .z .e .b,.a .b .c .c,.z, .e, .d,45,[114,117,164]⟩,⟨.a .a .a .z,.d .a .a .e,.z, .e, .g,71,[118,141,164]⟩,⟨.d .z .e .g,.a .b .c .d,.z, .e, .g,59,[116,141,164]⟩,
  ⟨.d .z .e .g,.d .z .e .d,.z, .e, .d,58,[114,141,164]⟩,⟨.a .a .z .g,.d .z .e .d,.z, .e, .d,70,[114,139,164]⟩,⟨.a .z .g .c,.d .z .e .b,.z, .e, .b,58,[90,115,164]⟩,⟨.d .z .e .d,.d .z .e .b,.z, .e, .b,57,[90,139,164]⟩,⟨.d .z .e .b,.a .b .f .c,.z, .e, .g,82,[90,139,162]⟩,⟨.d .a .z .e,.a .c .z .z,.z, .f, .z,95,[118,167,188]⟩,
  ⟨.d .a .c .a,.d .z .f .z,.z, .f, .z,83,[118,143,188]⟩,⟨.d .a .g .d,.d .z .b .d,.z, .b, .d,73,[51,74,145,170]⟩,⟨.a .z .d .g,.d .a .a .z,.z, .f, .a,38,[50,75,100,125,172]⟩,⟨.d .a .b .a,.a .a .c .z,.z, .f, .c,86,[28,53,100,125,174]⟩,⟨.d .a .c .c,.a .b .b .d,.a, .z, .b,51,[29,79,100,125,174]⟩,⟨.d .a .e .z,.d .a .z .b,.a, .z, .b,39,[29,55,100,125,174]⟩,
  ⟨.d .z .f .c,.d .a .z .b,.z, .f, .c,14,[53,55,100,125,174]⟩,⟨.d .a .a .b,.a .a .c .z,.a, .z, .b,86,[53,54,100,125,174]⟩,⟨.d .a .z .b,.d .z .f .c,.z, .f, .c,27,[53,100,125,174]⟩,⟨.d .z .f .c,.a .b .g .z,.z, .f, .c,87,[53,100,125,172]⟩,⟨.d .z .d .e,.d .z .f .c,.z, .d, .e,26,[51,100,125,172]⟩,⟨.d .z .f .a,.d .z .d .e,.z, .d, .e,25,[75,100,125,172]⟩,
  ⟨.d .z .d .e,.a .b .b .c,.z, .d, .e,50,[75,98,125,172]⟩,⟨.d .a .b .z,.d .a .b .e,.z, .f, .a,25,[28,75,124,149,172]⟩,⟨.d .z .f .a,.d .a .z .a,.z, .f, .a,14,[75,124,149,172]⟩,⟨.d .a .e .f,.d .z .f .a,.z, .f, .a,74,[75,98,124,147,172]⟩,⟨.d .z .f .a,.d .z .d .e,.z, .d, .e,62,[75,98,147,172]⟩,⟨.d .z .d .e,.a .b .f .g,.z, .d, .e,86,[75,98,147,170]⟩,
  ⟨.d .a .g .d,.d .z .d .e,.z, .d, .e,73,[75,98,145,170]⟩,⟨.d .z .g .d,.a .b .z .f,.z, .f, .a,48,[72,75,99,123,145]⟩,⟨.d .z .g .b,.d .z .f .a,.z, .f, .a,61,[72,75,99,145,170]⟩,⟨.d .z .d .e,.d .z .f .a,.z, .f, .c,49,[72,75,145,170]⟩,⟨.d .z .b .d,.d .z .f .c,.z, .f, .c,37,[51,72,145,170]⟩,⟨.a .z .c .b,.d .z .f .c,.z, .f, .c,25,[49,72,145,170]⟩,
  ⟨.d .z .f .c,.a .b .f .f,.z, .f, .c,85,[49,72,145,168]⟩,⟨.d .z .g .b,.a .b .c .f,.z, .g, .b,61,[99,120,145,170]⟩,⟨.a .z .f .b,.d .z .g .b,.z, .g, .b,49,[97,120,145,170]⟩,⟨.d .z .g .b,.a .b .f .f,.z, .g, .b,85,[97,120,145,168]⟩,⟨.d .z .g .b,.d .z .g .g,.z, .g, .d,60,[95,97,142,145,168]⟩,⟨.d .z .f .d,.d .z .g .d,.z, .g, .d,48,[95,142,145,168]⟩,
  ⟨.d .z .g .z,.d .z .g .d,.z, .g, .d,47,[49,73,142,145,168]⟩,⟨.d .z .f .c,.d .z .g .d,.z, .f, .c,36,[49,142,145,168]⟩,⟨.d .z .f .a,.d .z .c .f,.z, .c, .f,36,[48,75,99,145,170]⟩,⟨.d .z .d .e,.d .z .c .f,.z, .c, .f,49,[48,75,145,170]⟩,⟨.d .z .b .d,.d .z .c .f,.z, .b, .d,37,[48,51,145,170]⟩,⟨.d .z .c .c,.d .z .b .d,.z, .b, .d,25,[48,145,147,170]⟩,
  ⟨.d .a .g .d,.d .z .b .d,.z, .b, .d,73,[48,145,170]⟩,⟨.d .z .b .d,.a .b .f .f,.z, .b, .d,85,[48,145,168]⟩,⟨.d .z .b .d,.d .z .f .c,.z, .b, .d,24,[142,145,168]⟩,⟨.a .a .b .e,.d .z .b .d,.z, .b, .d,72,[142,167,168]⟩,⟨.d .z .b .d,.a .c .z .a,.z, .b, .d,84,[142,167,190]⟩,⟨.d .z .b .d,.a .c .z .z,.z, .c, .c,95,[142,167,188]⟩,
  ⟨.a .a .a .z,.a .a .b .d,.z, .c, .f,82,[141,142,166,188]⟩,⟨.a .z .g .d,.d .z .c .f,.z, .c, .f,70,[117,118,142,166,188]⟩,⟨.d .z .c .f,.d .z .c .c,.z, .c, .c,83,[117,118,142,188]⟩,⟨.d .z .c .c,.d .z .f .z,.z, .c, .c,71,[117,118,188]⟩,⟨.d .z .f .f,.a .c .z .z,.z, .c, .f,95,[94,167,188]⟩,⟨.d .z .d .c,.d .z .c .f,.z, .d, .e,83,[94,119,188]⟩,
  ⟨.d .z .c .c,.d .z .d .e,.z, .c, .c,59,[94,117,188]⟩,⟨.d .z .c .c,.a .b .b .z,.z, .c, .c,47,[92,117,188]⟩,⟨.d .z .e .c,.d .z .c .f,.z, .c, .f,83,[94,143,188]⟩,⟨.d .z .g .a,.d .z .b .d,.z, .d, .e,83,[142,165,190]⟩,⟨.d .z .d .e,.a .c .z .z,.z, .e, .c,95,[142,165,188]⟩,⟨.d .z .d .a,.d .z .e .c,.z, .d, .a,82,[93,94,118,142,188]⟩,
  ⟨.d .z .d .a,.d .z .c .b,.z, .d, .a,59,[93,94,142,188]⟩,⟨.d .z .d .a,.d .z .c .f,.z, .c, .f,71,[93,94,188]⟩,⟨.d .z .c .e,.a .c .z .z,.z, .c, .e,95,[70,167,188]⟩,⟨.d .z .d .z,.d .z .c .e,.z, .c, .e,83,[70,95,188]⟩,⟨.d .z .c .f,.d .z .c .e,.z, .c, .e,47,[70,93,188]⟩,⟨.d .z .c .e,.a .b .z .d,.z, .c, .e,35,[68,93,188]⟩,
  ⟨.d .z .c .e,.d .z .z .e,.z, .c, .f,34,[90,93,188]⟩,⟨.d .z .c .c,.d .z .c .f,.z, .c, .c,46,[90,117,188]⟩,⟨.d .z .c .c,.a .b .c .c,.z, .d, .z,45,[114,117,188]⟩,⟨.a .a .a .z,.d .z .g .a,.z, .d, .a,82,[141,142,166,190]⟩,⟨.d .z .d .a,.d .z .b .d,.z, .b, .d,83,[141,142,190]⟩,⟨.d .z .b .d,.a .c .z .z,.z, .b, .d,95,[141,142,188]⟩,
  ⟨.d .z .b .d,.d .z .f .z,.z, .b, .d,71,[118,141,188]⟩,⟨.d .z .b .d,.a .b .c .d,.z, .b, .d,59,[116,141,188]⟩,⟨.d .z .b .d,.d .z .d .z,.z, .b, .d,58,[114,141,188]⟩,⟨.d .z .d .e,.a .b .e .z,.z, .d, .z,71,[140,165,190]⟩,⟨.d .z .d .z,.a .c .z .z,.z, .d, .z,95,[140,165,188]⟩,⟨.d .a .a .f,.d .z .d .z,.z, .d, .z,82,[114,140,163,188]⟩,
  ⟨.d .z .d .z,.d .z .b .d,.z, .b, .d,70,[114,163,188]⟩,⟨.a .z .g .c,.d .z .c .c,.z, .c, .c,58,[90,115,188]⟩,⟨.d .z .b .d,.d .z .c .c,.z, .c, .c,57,[90,163,188]⟩,⟨.d .z .c .c,.a .b .g .g,.z, .d, .z,94,[90,163,186]⟩,⟨.d .z .d .z,.d .a .b .c,.z, .d, .a,93,[90,160,163]⟩,⟨.d .z .e .g,.d .z .d .a,.z, .d, .a,81,[90,139,160]⟩,
  ⟨.d .z .c .b,.a .b .e .z,.z, .c, .b,71,[94,119,140,165]⟩,⟨.d .a .d .f,.d .z .c .b,.z, .c, .b,82,[94,119,140,167]⟩,⟨.d .z .d .c,.d .z .c .b,.z, .c, .b,83,[94,119,140]⟩,⟨.d .z .g .c,.d .z .c .b,.z, .d, .c,59,[93,94,140]⟩,⟨.d .a .d .c,.a .z .f .a,.z, .d, .e,47,[70,72,96,120,143]⟩,⟨.d .z .d .e,.d .z .d .g,.z, .d, .e,36,[70,96,120,143]⟩,
  ⟨.d .z .d .e,.d .z .b .f,.z, .b, .f,60,[70,96,143,144]⟩,⟨.d .z .b .f,.d .a .b .f,.z, .b, .f,48,[70,72,143,144]⟩,⟨.d .z .b .f,.d .z .e .z,.z, .b, .f,36,[70,143,144]⟩,⟨.d .z .b .f,.a .b .f .e,.z, .b, .f,72,[70,143,166]⟩,⟨.d .z .b .f,.d .z .e .a,.z, .b, .f,83,[70,143,164]⟩,⟨.d .z .b .f,.a .b .e .z,.z, .b, .f,82,[70,140,143]⟩,
  ⟨.d .z .c .g,.d .z .z .b,.z, .c, .g,24,[70,73,120]⟩,⟨.a .z .f .a,.d .z .c .g,.z, .c, .g,36,[70,95,120]⟩,⟨.d .z .e .e,.d .z .g .g,.z, .d, .e,48,[70,95,121,142]⟩,⟨.d .z .c .g,.d .z .d .e,.z, .c, .g,60,[70,95,142]⟩,⟨.d .z .c .g,.d .z .b .f,.z, .b, .f,71,[70,95,140]⟩,⟨.d .z .d .c,.d .z .b .f,.z, .b, .f,47,[70,93,140]⟩,
  ⟨.d .z .b .f,.a .b .z .d,.z, .b, .f,35,[68,93,140]⟩,⟨.d .z .b .f,.d .z .z .e,.z, .c, .g,34,[90,93,140]⟩,⟨.a .z .g .d,.d .z .c .b,.z, .c, .b,59,[94,117,140]⟩,⟨.d .z .c .b,.a .b .b .z,.z, .c, .b,47,[92,117,140]⟩,⟨.d .z .c .b,.d .z .c .g,.z, .c, .b,46,[90,117,140]⟩,⟨.a .z .g .c,.d .z .c .b,.z, .c, .b,58,[90,115,140]⟩,
  ⟨.d .z .c .b,.a .b .d .g,.z, .c, .g,70,[90,115,138]⟩,⟨.d .z .c .g,.d .z .d .a,.z, .d, .c,69,[90,115,160]⟩,⟨.d .z .e .d,.a .b .f .c,.z, .d, .e,82,[114,139,162]⟩,⟨.d .z .b .d,.a .b .g .g,.z, .b, .d,94,[114,163,186]⟩,⟨.d .z .b .d,.d .a .b .c,.z, .d, .g,93,[114,160,163]⟩,⟨.d .z .d .e,.d .z .d .g,.z, .d, .g,81,[114,139,160]⟩,
  ⟨.a .z .g .b,.a .a .z .f,.z, .e, .z,68,[113,114,138,160]⟩,⟨.d .z .e .z,.d .z .d .g,.z, .e, .z,69,[113,114,160]⟩,⟨.d .z .e .z,.d .z .d .c,.z, .d, .c,57,[90,113,160]⟩,⟨.a .z .e .f,.d .z .d .c,.z, .e, .z,56,[89,90,160]⟩,⟨.d .z .d .d,.d .z .z .c,.z, .d, .d,34,[66,93,164]⟩,⟨.a .z .e .g,.d .z .d .d,.z, .d, .d,46,[66,91,164]⟩,
  ⟨.d .z .e .b,.d .z .d .d,.z, .d, .d,45,[66,139,164]⟩,⟨.d .z .d .d,.a .b .f .c,.z, .d, .d,82,[66,139,162]⟩,⟨.d .z .b .f,.d .z .z .c,.z, .b, .f,34,[66,93,140]⟩,⟨.a .z .e .g,.d .z .b .f,.z, .b, .f,46,[66,91,140]⟩,⟨.a .b .e .b,.d .z .f .e,.z, .e, .a,72,[48,73,96,147,169]⟩,⟨.d .z .c .z,.d .z .e .a,.z, .c, .z,73,[48,73,96,169]⟩,
  ⟨.d .z .c .z,.d .z .z .b,.z, .c, .z,24,[70,73,96,169]⟩,⟨.a .z .f .a,.d .z .c .z,.z, .c, .z,36,[70,95,96,169]⟩,⟨.d .z .c .z,.a .b .c .e,.z, .c, .z,48,[70,95,118,169]⟩,⟨.a .a .d .a,.d .z .g .e,.z, .e, .a,83,[70,95,118,168,191]⟩,⟨.d .z .e .a,.d .z .c .z,.z, .c, .z,84,[70,95,118,191]⟩,⟨.d .z .e .f,.d .a .z .c,.z, .e, .a,82,[70,95,118,141,190]⟩,
  ⟨.d .z .e .a,.d .z .c .z,.z, .c, .z,95,[70,95,118,141]⟩,⟨.d .z .c .z,.a .b .c .d,.z, .c, .z,59,[70,95,116,141]⟩,⟨.a .z .f .z,.d .z .c .z,.z, .c, .z,47,[70,93,116,141]⟩,⟨.d .z .c .z,.a .b .z .d,.z, .c, .z,35,[68,93,116,141]⟩,⟨.d .z .c .z,.d .z .z .c,.z, .c, .z,34,[66,93,116,141]⟩,⟨.a .z .e .g,.d .z .c .z,.z, .c, .z,46,[66,91,116,141]⟩,
  ⟨.d .z .c .z,.d .a .z .f,.z, .e, .a,58,[66,91,138,141]⟩,⟨.d .z .b .f,.d .z .e .a,.z, .e, .a,70,[66,91,138]⟩,⟨.d .z .e .a,.d .z .d .d,.z, .e, .b,69,[66,91,162]⟩,⟨.d .z .c .e,.d .z .z .c,.z, .c, .e,34,[66,93,188]⟩,⟨.a .z .e .g,.d .z .c .e,.z, .c, .e,46,[66,91,188]⟩,⟨.d .z .c .c,.d .z .c .e,.z, .c, .c,45,[66,163,188]⟩,
  ⟨.d .z .c .c,.a .b .g .g,.z, .c, .c,94,[66,163,186]⟩,⟨.d .z .c .c,.d .a .b .c,.z, .c, .e,93,[66,160,163]⟩,⟨.d .z .e .b,.d .z .c .e,.z, .e, .c,81,[66,91,160]⟩,⟨.d .z .e .z,.d .z .e .c,.z, .e, .z,45,[66,89,160]⟩
]
noncomputable def db4 : Bx8 := .n8 (.n8 (.n8 (.lf [26,48]) (.lf [16,67,89]) (.lf [49,70]) (.lf [66,69]) (.lf [42,67]) (.lf [69,90,93]) (.lf [40,65,67]) (.lf [38,63,88])) (.n8 (.lf [41,42,88]) (.lf [14,39,88]) (.lf [17,38,41]) (.lf [37,38,86,108]) (.lf [10,35,84,109]) (.lf [16,39,86]) (.lf [16,39,88]) (.lf [14,39,110,113])) (.n8 (.lf [10,35,58,85]) (.lf [13,34,37]) (.lf [34,59,106,109]) (.lf [34,59,82,109]) (.lf [114,163,186]) (.lf [33,34,58,80]) (.lf [66,91,140]) (.lf [10,35,82,109])) (.n8 (.lf [66,91,116,141]) (.lf [9,30,33]) (.lf [90,115,140]) (.lf [66,163,186]) (.lf [7,29]) (.lf [66,160,163]) (.lf [90,93,188]) (.lf [90,115,138])) (.n8 (.lf [90,163,186]) (.lf [90,139,160]) (.lf [27,28]) (.lf [90,113,160]) (.lf [66,139,162]) (.lf [114,139,162]) (.lf [77,78,102,124]) (.lf [114,139,160])) (.n8 (.lf [66,89,160]) (.lf [66,91,138]) (.lf [66,91,162]) (.lf [66,91,160]) (.lf [114,139,164]) (.lf [70,95,96,121]) (.lf [70,95,118,141,164]) (.lf [90,139,162])) (.n8 (.lf [118,143,188]) (.lf [72,75,99,145,170]) (.lf [26,50,72]) (.lf [49,142,145,168]) (.lf [96,145,168]) (.lf [48,73,96,145,147]) (.lf [94,167,190]) (.lf [73,74,98,120])) (.n8 (.lf [49,73,94]) (.lf [165,166,190]) (.lf [97,120,145,168]) (.lf [93,94,118,140]) (.lf [49,73,142,145,168]) (.lf [70,95,118,167,168]) (.lf [161,162,186]) (.lf [95,97,121,142]))) (.n8 (.n8 (.lf [89,90,114,136]) (.lf [29,124,149,172]) (.lf [53,54,100,125,174]) (.lf [70,95,118,165,190]) (.lf [164,167,191]) (.lf [118,167,190]) (.lf [91,117,138,141]) (.lf [27,52,149,172])) (.n8 (.lf [77,100,125,172]) (.lf [156,159,183]) (.lf [53,54,100,125,172]) (.lf [16,41,43]) (.lf [137,138,162,186]) (.lf [118,143,164]) (.lf [114,140,163,164]) (.lf [65,66,90,112])) (.n8 (.lf [50,75,124,149,172]) (.lf [28,53,100,125,172]) (.lf [41,42,90,112]) (.lf [160,163,187]) (.lf [57,58,82,104]) (.lf [28,51,124,149,172]) (.lf [72,97,144]) (.lf [157,158,182])) (.n8 (.lf [61,62,86,108]) (.lf [118,143,166]) (.lf [85,86,110,132]) (.lf [29,79,102,125,174]) (.lf [40,67,89]) (.lf [96,118,143,144]) (.lf [10,35,106,109]) (.lf [38,63,110,113])) (.n8 (.lf [117,118,142,164]) (.lf [81,82,106,128]) (.lf [28,51,52]) (.lf [94,96,120,143]) (.lf [153,154,178]) (.lf [129,130,154,178]) (.lf [94,164,167]) (.lf [38,87,88])) (.n8 (.lf [29,55,78,125,174]) (.lf [94,143,164]) (.lf [149,150,174]) (.lf [120,123,147,171]) (.lf [53,54,78,100]) (.lf [27,98,147,170]) (.lf [98,124,147,148]) (.lf [96,121,168])) (.n8 (.lf [29,52,55,101,148]) (.lf [101,102,126,148]) (.lf [51,53,74,101,148]) (.lf [121,122,146,170]) (.lf [120,145,168]) (.lf [72,98,123,146]) (.lf [96,118,167,168]) (.lf [72,97,98,170])) (.n8 (.lf [52,55,79,101]) (.lf [144,147,171]) (.lf [97,98,122,146,170]) (.lf [148,151,175]) (.lf [145,146,170]) (.lf [97,98,122,144]) (.lf [73,74,98,122,144]) (.lf [30,79,102,127,148]))) (.n8 (.n8 (.lf [152,155,179]) (.lf [28,53,100,125,148]) (.lf [76,79,103,125]) (.lf [51,53,98,125,148]) (.lf [30,55,78,127,148]) (.lf [77,100,125,148]) (.lf [53,54,100,125,148]) (.lf [29,55,78,148,151])) (.n8 (.lf [51,77,98,101]) (.lf [51,53,98,123,148]) (.lf [123,149,170,173]) (.lf [125,126,150,174]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok3 : eqOptBx (runSteps 6 fl0 axBx db3 steps3) db4 = true := by decide +kernel

noncomputable def steps4 : List St := [
  ⟨.a .z .d .b,.d .z .e .z,.z, .e, .c,44,[65,66,160]⟩,⟨.d .z .e .c,.d .z .z .f,.z, .e, .c,33,[40,65,160]⟩,⟨.d .z .e .z,.d .z .z .d,.z, .e, .d,33,[42,89,160]⟩,⟨.d .z .a .z,.d .z .e .d,.z, .e, .d,44,[41,42,160]⟩,⟨.d .z .e .d,.d .a .a .c,.z, .e, .d,21,[16,41,160]⟩,⟨.d .z .e .d,.d .z .a .b,.z, .e, .d,8,[38,41,160]⟩,
  ⟨.d .z .e .c,.d .z .e .d,.z, .e, .c,20,[38,65,160]⟩,⟨.d .z .e .c,.a .b .z .a,.z, .e, .c,19,[62,65,160]⟩,⟨.d .z .e .z,.a .b .z .b,.z, .e, .e,33,[64,89,160]⟩,⟨.d .z .e .e,.d .z .e .c,.z, .e, .c,32,[62,89,160]⟩,⟨.d .z .e .c,.a .b .a .e,.z, .e, .e,31,[86,89,160]⟩,⟨.d .z .d .c,.a .b .a .f,.z, .d, .c,45,[88,113,160]⟩,
  ⟨.d .z .d .c,.d .z .e .e,.z, .d, .c,44,[86,113,160]⟩,⟨.d .z .d .c,.a .b .c .a,.z, .e, .e,43,[110,113,160]⟩,⟨.a .a .z .f,.d .z .d .g,.z, .d, .g,69,[114,137,160]⟩,⟨.d .z .d .g,.a .b .c .b,.z, .d, .g,57,[112,137,160]⟩,⟨.d .z .d .g,.d .z .e .e,.z, .d, .g,56,[110,137,160]⟩,⟨.a .a .z .e,.d .z .d .g,.z, .d, .g,68,[110,135,160]⟩,
  ⟨.a .z .g .a,.d .z .d .c,.z, .d, .c,56,[86,111,160]⟩,⟨.d .z .d .g,.d .z .d .c,.z, .d, .c,55,[86,135,160]⟩,⟨.d .z .d .c,.a .b .f .a,.z, .e, .e,80,[86,135,158]⟩,⟨.d .z .d .z,.a .b .g .f,.z, .d, .z,93,[90,163,184]⟩,⟨.d .z .e .g,.d .z .d .z,.z, .d, .z,81,[90,139,184]⟩,⟨.d .z .c .g,.d .z .d .z,.z, .d, .z,69,[90,115,184]⟩,
  ⟨.d .z .b .d,.a .b .g .f,.z, .b, .d,93,[114,163,184]⟩,⟨.d .z .d .e,.d .z .b .d,.z, .b, .d,81,[114,139,184]⟩,⟨.d .z .g .a,.d .z .f .f,.z, .d, .e,83,[94,165,190]⟩,⟨.a .b .f .e,.a .c .z .a,.z, .e, .f,83,[143,145,169,190]⟩,⟨.d .z .f .d,.d .z .e .f,.z, .e, .f,84,[96,143,145,190]⟩,⟨.d .a .c .e,.d .z .e .f,.z, .e, .f,72,[96,118,143,190]⟩,
  ⟨.d .z .e .f,.a .b .c .e,.z, .e, .f,48,[95,118,143,190]⟩,⟨.a .a .b .e,.d .z .f .d,.z, .e, .g,72,[96,142,167,168]⟩,⟨.d .z .e .g,.a .c .z .a,.z, .e, .g,84,[96,142,167,190]⟩,⟨.a .a .b .e,.d .z .g .b,.z, .f, .z,72,[97,120,142,167,168]⟩,⟨.d .z .f .z,.a .c .z .a,.z, .f, .z,84,[97,120,142,167,190]⟩,⟨.d .z .f .z,.d .z .g .g,.z, .f, .z,60,[95,97,142,167,190]⟩,
  ⟨.d .z .e .g,.d .z .f .z,.z, .e, .g,48,[95,142,167,190]⟩,⟨.d .z .g .a,.d .z .e .g,.z, .e, .g,83,[95,142,165,190]⟩,⟨.d .z .e .g,.d .z .e .f,.z, .e, .f,71,[95,118,165,190]⟩,⟨.a .a .b .e,.d .a .f .d,.z, .e, .g,72,[120,142,167,168]⟩,⟨.d .z .e .g,.a .c .z .a,.z, .e, .g,84,[120,142,167,190]⟩,⟨.d .z .e .g,.a .b .e .a,.z, .e, .g,60,[119,142,167,190]⟩,
  ⟨.d .z .g .a,.d .z .e .g,.z, .e, .g,83,[119,142,165,190]⟩,⟨.a .b .e .z,.a .b .c .d,.z, .f, .z,70,[116,119,143,165]⟩,⟨.d .z .f .z,.a .b .b .z,.z, .f, .a,58,[92,95,119,143,165]⟩,⟨.d .z .e .g,.d .z .f .a,.z, .f, .a,71,[92,95,119,165,190]⟩,⟨.d .z .e .f,.d .z .f .a,.z, .e, .f,59,[92,95,165,190]⟩,⟨.d .z .d .e,.d .z .e .f,.z, .d, .e,47,[92,165,190]⟩,
  ⟨.d .z .d .e,.a .c .z .z,.z, .d, .e,95,[92,165,188]⟩,⟨.d .z .d .e,.d .z .c .f,.z, .c, .f,46,[90,165,188]⟩,⟨.d .z .g .a,.d .a .z .e,.z, .d, .e,83,[118,165,190]⟩,⟨.d .z .e .g,.d .z .f .z,.z, .e, .f,71,[116,119,165,190]⟩,⟨.d .z .d .e,.d .z .e .f,.z, .d, .e,59,[116,165,190]⟩,⟨.d .z .d .e,.a .c .z .z,.z, .d, .e,95,[116,165,188]⟩,
  ⟨.d .z .e .g,.a .b .e .z,.z, .e, .f,71,[119,140,165,190]⟩,⟨.a .z .g .d,.d .z .e .f,.z, .e, .f,59,[117,140,165,190]⟩,⟨.d .z .e .f,.a .c .z .z,.z, .e, .f,95,[117,140,165,188]⟩,⟨.d .z .e .f,.d .a .z .f,.z, .e, .f,70,[91,117,138,165,188]⟩,⟨.d .z .d .e,.d .z .e .f,.z, .d, .e,58,[91,138,165,188]⟩,⟨.d .z .c .f,.d .z .d .e,.z, .c, .f,45,[138,165,188]⟩,
  ⟨.a .a .b .c,.d .z .c .f,.z, .c, .f,82,[138,163,188]⟩,⟨.d .z .c .f,.a .b .g .g,.z, .c, .f,94,[138,163,186]⟩,⟨.d .a .a .d,.d .z .c .f,.z, .d, .e,81,[137,138,186]⟩,⟨.d .z .d .e,.a .b .g .f,.z, .d, .e,93,[137,138,184]⟩,⟨.d .z .d .e,.d .z .b .d,.z, .b, .d,69,[114,137,184]⟩,⟨.a .z .g .b,.d .z .b .d,.z, .d, .e,68,[113,114,184]⟩,
  ⟨.d .z .d .e,.d .z .d .z,.z, .d, .z,57,[90,113,184]⟩,⟨.a .z .e .f,.d .z .d .z,.z, .d, .e,56,[89,90,184]⟩,⟨.d .z .c .c,.a .b .g .f,.z, .c, .c,93,[66,163,184]⟩,⟨.d .z .e .b,.d .z .c .c,.z, .c, .c,81,[66,91,184]⟩,⟨.d .z .d .e,.d .z .c .c,.z, .c, .c,45,[66,89,184]⟩,⟨.a .z .d .b,.d .z .c .c,.z, .d, .e,44,[65,66,184]⟩,
  ⟨.d .z .d .e,.d .z .z .f,.z, .d, .e,33,[40,65,184]⟩,⟨.d .z .c .c,.d .z .z .d,.z, .e, .b,33,[42,89,184]⟩,⟨.d .z .a .z,.d .z .e .b,.z, .e, .b,44,[41,42,184]⟩,⟨.d .z .e .b,.d .a .a .c,.z, .e, .b,21,[16,41,184]⟩,⟨.d .z .e .b,.d .z .a .b,.z, .e, .b,8,[38,41,184]⟩,⟨.d .z .d .e,.d .z .e .b,.z, .d, .e,20,[38,65,184]⟩,
  ⟨.d .z .d .e,.a .b .z .a,.z, .d, .e,19,[62,65,184]⟩,⟨.d .z .c .c,.a .b .z .b,.z, .e, .f,33,[64,89,184]⟩,⟨.d .z .e .f,.d .z .d .e,.z, .d, .e,32,[62,89,184]⟩,⟨.d .z .d .e,.a .b .a .e,.z, .e, .f,31,[86,89,184]⟩,⟨.d .z .d .z,.a .b .a .f,.z, .d, .z,45,[88,113,184]⟩,⟨.d .z .d .z,.d .z .e .f,.z, .d, .z,44,[86,113,184]⟩,
  ⟨.d .z .d .z,.a .b .c .a,.z, .e, .f,43,[110,113,184]⟩,⟨.d .z .b .d,.a .b .c .b,.z, .b, .d,57,[112,137,184]⟩,⟨.d .z .b .d,.d .z .e .f,.z, .b, .d,56,[110,137,184]⟩,⟨.d .z .b .d,.a .b .d .e,.z, .e, .f,55,[134,137,184]⟩,⟨.d .z .g .f,.d .z .c .f,.z, .c, .f,81,[138,161,186]⟩,⟨.d .z .c .f,.a .b .d .f,.z, .c, .f,69,[136,161,186]⟩,
  ⟨.d .z .c .f,.a .b .g .f,.z, .c, .f,93,[136,161,184]⟩,⟨.d .z .c .f,.d .z .e .f,.z, .c, .f,68,[134,161,184]⟩,⟨.a .a .b .a,.d .z .c .f,.z, .c, .f,80,[134,159,184]⟩,⟨.a .a .z .e,.d .z .b .d,.z, .b, .d,68,[110,135,184]⟩,⟨.d .z .c .f,.d .z .b .d,.z, .b, .d,67,[110,159,184]⟩,⟨.a .z .g .a,.d .z .d .z,.z, .d, .z,56,[86,111,184]⟩,
  ⟨.d .z .b .d,.d .z .d .z,.z, .d, .z,55,[86,159,184]⟩,⟨.d .z .d .z,.a .b .g .e,.z, .e, .f,92,[86,159,182]⟩,⟨.d .z .e .f,.d .a .a .a,.z, .e, .g,91,[86,156,159]⟩,⟨.d .z .e .e,.d .z .e .g,.z, .e, .g,79,[86,135,156]⟩,⟨.d .z .d .a,.a .b .d .f,.z, .d, .a,80,[90,136,139]⟩,⟨.d .z .c .g,.d .z .d .a,.z, .c, .g,69,[90,115,136]⟩,
  ⟨.d .a .z .z,.d .z .c .g,.z, .d, .a,57,[89,90,136]⟩,⟨.d .z .d .d,.d .z .c .e,.z, .c, .e,81,[66,139,160]⟩,⟨.d .z .c .e,.a .b .d .f,.z, .c, .e,80,[66,136,139]⟩,⟨.d .z .e .a,.d .z .c .e,.z, .d, .d,69,[66,91,136]⟩,⟨.d .z .d .a,.d .z .d .d,.z, .d, .a,45,[66,89,136]⟩,⟨.a .z .d .b,.d .z .d .a,.z, .d, .d,44,[65,66,136]⟩,
  ⟨.d .z .d .d,.d .z .z .f,.z, .d, .d,33,[40,65,136]⟩,⟨.d .z .d .a,.d .z .z .d,.z, .e, .a,33,[42,89,136]⟩,⟨.d .z .a .z,.d .z .e .a,.z, .a, .z,44,[41,42,136]⟩,⟨.d .z .a .z,.d .a .a .c,.z, .a, .z,21,[16,41,136]⟩,⟨.d .z .a .z,.d .z .a .b,.z, .a, .z,8,[38,41,136]⟩,⟨.d .z .d .d,.d .z .a .z,.z, .d, .d,20,[38,65,136]⟩,
  ⟨.d .z .d .d,.a .b .z .a,.z, .d, .d,19,[62,65,136]⟩,⟨.d .z .d .a,.a .b .z .b,.z, .e, .a,33,[64,89,136]⟩,⟨.d .z .e .a,.d .z .d .d,.z, .d, .d,32,[62,89,136]⟩,⟨.d .z .d .d,.a .b .a .e,.z, .e, .a,31,[86,89,136]⟩,⟨.a .z .g .b,.d .z .c .g,.z, .c, .g,57,[90,113,136]⟩,⟨.d .z .c .g,.a .b .a .f,.z, .c, .g,45,[88,113,136]⟩,
  ⟨.d .z .c .g,.d .z .e .a,.z, .c, .g,44,[86,113,136]⟩,⟨.a .z .g .a,.d .z .c .g,.z, .c, .g,56,[86,111,136]⟩,⟨.d .z .c .g,.a .b .d .e,.z, .e, .a,68,[86,111,134]⟩,⟨.d .z .e .a,.d .z .e .g,.z, .f, .z,67,[86,111,156]⟩,⟨.d .z .b .d,.a .b .g .e,.z, .b, .d,92,[110,159,182]⟩,⟨.d .z .b .d,.d .a .a .a,.z, .f, .a,91,[110,156,159]⟩,
  ⟨.d .z .d .g,.a .b .f .a,.z, .d, .g,80,[110,135,158]⟩,⟨.d .z .d .g,.d .z .f .a,.z, .f, .a,79,[110,135,156]⟩,⟨.a .z .g .z,.a .a .z .d,.z, .f, .c,66,[109,110,134,156]⟩,⟨.d .z .f .c,.d .z .f .a,.z, .f, .c,67,[109,110,156]⟩,⟨.d .z .f .c,.d .z .f .z,.z, .f, .z,55,[86,109,156]⟩,⟨.a .z .e .d,.d .z .f .z,.z, .f, .c,54,[85,86,156]⟩,
  ⟨.a .z .e .e,.d .z .e .c,.z, .e, .c,44,[62,87,160]⟩,⟨.d .z .d .c,.d .z .e .c,.z, .d, .c,43,[62,135,160]⟩,⟨.d .z .d .c,.a .b .f .a,.z, .e, .c,80,[62,135,158]⟩,⟨.a .z .e .e,.d .z .d .e,.z, .d, .e,44,[62,87,184]⟩,⟨.d .z .d .z,.d .z .d .e,.z, .d, .z,43,[62,159,184]⟩,⟨.d .z .d .z,.a .b .g .e,.z, .d, .e,92,[62,159,182]⟩,
  ⟨.d .z .d .e,.d .a .a .a,.z, .f, .d,91,[62,156,159]⟩,⟨.d .z .e .c,.d .z .f .d,.z, .f, .d,79,[62,135,156]⟩,⟨.a .z .e .e,.d .z .d .d,.z, .d, .d,44,[62,87,136]⟩,⟨.d .z .c .g,.d .z .d .d,.z, .c, .g,43,[62,111,136]⟩,⟨.d .z .c .g,.a .b .d .e,.z, .d, .d,68,[62,111,134]⟩,⟨.d .z .d .d,.d .z .f .d,.z, .f, .e,67,[62,111,156]⟩,
  ⟨.d .z .c .b,.d .z .b .f,.z, .c, .b,45,[66,115,140]⟩,⟨.d .z .c .b,.a .b .d .g,.z, .c, .b,70,[66,115,138]⟩,⟨.d .z .c .b,.d .z .c .e,.z, .c, .b,69,[66,115,136]⟩,⟨.d .z .c .b,.a .b .c .b,.z, .c, .b,68,[66,112,115]⟩,⟨.d .z .c .z,.a .b .c .c,.z, .c, .z,58,[66,91,114,141]⟩,⟨.d .z .b .f,.d .z .c .z,.z, .b, .f,70,[66,91,114]⟩,
  ⟨.d .z .b .f,.d .z .c .b,.z, .b, .f,57,[66,91,112]⟩,⟨.d .a .a .g,.d .z .b .f,.z, .c, .z,45,[65,66,112]⟩,⟨.d .z .c .z,.d .z .z .f,.z, .z, .f,33,[40,65,112]⟩,⟨.d .z .b .f,.d .z .z .d,.z, .z, .d,33,[42,91,112]⟩,⟨.d .a .b .b,.d .z .z .d,.z, .z, .d,45,[41,42,112]⟩,⟨.d .z .z .d,.d .a .a .c,.z, .z, .d,21,[16,41,112]⟩,
  ⟨.d .z .z .d,.d .z .a .b,.z, .z, .d,8,[38,41,112]⟩,⟨.d .z .z .f,.d .z .z .d,.z, .z, .f,20,[38,65,112]⟩,⟨.d .z .z .f,.a .b .z .a,.z, .z, .f,19,[62,65,112]⟩,⟨.a .z .e .f,.d .z .b .f,.z, .b, .f,45,[66,89,112]⟩,⟨.d .z .b .f,.a .b .z .b,.z, .c, .z,33,[64,89,112]⟩,⟨.d .z .c .z,.d .z .z .f,.z, .z, .f,32,[62,89,112]⟩,
  ⟨.a .z .e .e,.d .z .z .f,.z, .z, .f,44,[62,87,112]⟩,⟨.d .z .z .f,.a .b .c .a,.z, .z, .f,56,[62,87,110]⟩,⟨.d .z .z .f,.d .z .f .e,.z, .c, .z,55,[62,87,156]⟩,⟨.d .z .f .c,.d .z .c .z,.z, .c, .z,43,[62,85,156]⟩,⟨.a .z .d .z,.d .z .c .z,.z, .c, .b,42,[61,62,156]⟩,⟨.d .z .e .z,.d .a .c .d,.z, .c, .e,33,[40,89,160]⟩,
  ⟨.d .z .c .e,.d .z .e .d,.z, .c, .e,20,[38,89,160]⟩,⟨.d .z .z .g,.d .z .c .e,.z, .c, .e,44,[38,63,160]⟩,⟨.d .z .d .c,.d .z .c .e,.z, .c, .e,31,[38,135,160]⟩,⟨.d .z .c .e,.a .b .f .a,.z, .d, .c,80,[38,135,158]⟩,⟨.d .z .c .c,.d .a .c .d,.z, .e, .d,33,[40,89,184]⟩,⟨.d .z .e .d,.d .z .e .b,.z, .e, .b,20,[38,89,184]⟩,
  ⟨.d .z .z .g,.d .z .e .b,.z, .e, .b,44,[38,63,184]⟩,⟨.d .z .d .z,.d .z .e .b,.z, .d, .z,31,[38,159,184]⟩,⟨.d .z .d .z,.a .b .g .e,.z, .e, .b,92,[38,159,182]⟩,⟨.d .z .e .b,.d .a .a .a,.z, .e, .d,91,[38,156,159]⟩,⟨.d .z .d .c,.d .z .e .d,.z, .e, .d,79,[38,135,156]⟩,⟨.d .z .d .a,.d .a .c .d,.z, .f, .c,33,[40,89,136]⟩,
  ⟨.d .z .f .c,.d .z .a .z,.z, .a, .z,20,[38,89,136]⟩,⟨.d .z .z .g,.d .z .a .z,.z, .a, .z,44,[38,63,136]⟩,⟨.d .z .c .g,.d .z .a .z,.z, .a, .z,31,[38,111,136]⟩,⟨.d .z .a .z,.a .b .d .e,.z, .c, .g,68,[38,111,134]⟩,⟨.d .z .c .g,.d .z .e .d,.z, .f, .c,67,[38,111,156]⟩,⟨.d .z .b .f,.d .a .c .d,.z, .f, .e,33,[40,89,112]⟩,
  ⟨.d .z .f .e,.d .z .z .d,.z, .z, .d,20,[38,89,112]⟩,⟨.d .z .z .g,.d .z .z .d,.z, .z, .g,44,[38,63,112]⟩,⟨.d .z .z .g,.d .a .c .g,.z, .z, .g,56,[38,63,110]⟩,⟨.d .z .z .g,.d .z .f .c,.z, .f, .c,55,[38,63,156]⟩,⟨.d .z .c .b,.d .z .f .c,.z, .c, .b,31,[38,61,156]⟩,⟨.d .z .c .b,.a .a .f .d,.z, .f, .c,19,[36,61,156]⟩,
  ⟨.a .z .b .d,.d .z .c .b,.z, .c, .b,30,[37,38,156]⟩,⟨.d .z .d .a,.d .z .z .a,.z, .d, .a,33,[16,89,136]⟩,⟨.d .z .a .f,.d .z .d .a,.z, .f, .e,44,[16,39,136]⟩,⟨.d .z .a .z,.d .z .f .e,.z, .f, .e,19,[16,111,136]⟩,⟨.d .z .f .e,.a .b .d .e,.z, .f, .e,68,[16,111,134]⟩,⟨.d .z .b .f,.d .z .z .a,.z, .b, .f,33,[16,89,112]⟩,
  ⟨.d .z .a .f,.d .z .b .f,.z, .f, .f,44,[16,39,112]⟩,⟨.d .z .a .e,.a .b .c .a,.z, .a, .e,43,[16,39,110,113]⟩,⟨.d .z .f .f,.d .z .a .e,.z, .a, .e,56,[16,39,110]⟩,⟨.d .z .a .e,.d .z .f .e,.z, .a, .e,55,[16,39,134]⟩,⟨.d .z .e .z,.d .z .z .a,.z, .e, .z,33,[16,89,160]⟩,⟨.d .z .a .f,.d .z .e .z,.z, .f, .e,44,[16,39,160]⟩,
  ⟨.d .z .c .e,.d .z .f .e,.z, .f, .e,19,[16,135,160]⟩,⟨.d .z .f .e,.a .b .f .a,.z, .f, .e,80,[16,135,158]⟩,⟨.d .z .a .e,.d .z .f .e,.z, .f, .f,67,[16,39,158]⟩,⟨.d .z .f .f,.a .a .e .a,.z, .f, .f,8,[14,39,158]⟩,⟨.d .z .c .c,.d .z .z .a,.z, .c, .c,33,[16,89,184]⟩,⟨.d .z .c .c,.a .a .e .a,.z, .g, .a,8,[14,89,184]⟩,
  ⟨.d .z .a .a,.d .z .g .a,.z, .g, .a,44,[14,39,184]⟩,⟨.d .z .d .z,.d .z .g .a,.z, .g, .a,19,[14,159,184]⟩,⟨.d .z .g .a,.a .b .g .e,.z, .g, .a,92,[14,159,182]⟩,⟨.d .z .g .a,.d .a .a .a,.z, .g, .a,91,[14,156,159]⟩,⟨.d .z .f .f,.d .z .g .a,.z, .f, .f,79,[14,39,156]⟩,⟨.d .z .c .b,.d .z .f .f,.z, .c, .b,19,[14,37,156]⟩,
  ⟨.d .z .c .b,.a .a .e .z,.z, .c, .b,7,[12,37,156]⟩,⟨.d .z .c .b,.d .z .b .a,.z, .f, .f,6,[34,37,156]⟩,⟨.d .z .f .c,.d .z .f .f,.z, .f, .c,18,[34,61,156]⟩,⟨.d .z .f .c,.a .a .g .g,.z, .f, .f,17,[58,61,156]⟩,⟨.d .z .c .z,.a .b .z .z,.z, .c, .z,31,[60,85,156]⟩,⟨.d .z .c .z,.d .z .f .f,.z, .c, .z,30,[58,85,156]⟩,
  ⟨.d .z .c .z,.a .b .a .c,.z, .f, .f,29,[82,85,156]⟩,⟨.d .z .f .z,.a .b .a .d,.z, .f, .z,43,[84,109,156]⟩,⟨.d .z .f .z,.d .z .f .f,.z, .f, .z,42,[82,109,156]⟩,⟨.d .z .f .z,.a .b .b .g,.z, .f, .f,41,[106,109,156]⟩,⟨.a .a .z .d,.d .z .f .a,.z, .f, .a,67,[110,133,156]⟩,⟨.d .z .f .a,.a .b .c .z,.z, .f, .a,55,[108,133,156]⟩,
  ⟨.d .z .f .a,.d .z .f .f,.z, .f, .a,54,[106,133,156]⟩,⟨.a .a .z .c,.d .z .f .a,.z, .f, .a,66,[106,131,156]⟩,⟨.a .z .f .g,.d .z .f .z,.z, .f, .z,54,[82,107,156]⟩,⟨.d .z .f .a,.d .z .f .z,.z, .f, .z,53,[82,131,156]⟩,⟨.d .z .f .z,.a .b .e .g,.z, .f, .f,78,[82,131,154]⟩,⟨.d .z .e .f,.a .b .g .d,.z, .g, .b,91,[86,159,180]⟩,
  ⟨.d .z .e .e,.d .z .g .b,.z, .g, .b,79,[86,135,180]⟩,⟨.d .z .e .a,.d .z .g .b,.z, .g, .b,67,[86,111,180]⟩,⟨.d .z .b .d,.a .b .g .d,.z, .g, .c,91,[110,159,180]⟩,⟨.d .z .d .g,.d .z .g .c,.z, .g, .c,79,[110,135,180]⟩,⟨.d .z .c .f,.a .b .g .e,.z, .c, .f,92,[134,159,182]⟩,⟨.a .a .z .d,.d .a .b .g,.z, .g, .d,78,[133,134,158,182]⟩,
  ⟨.d .z .g .d,.d .z .c .f,.z, .g, .d,79,[133,134,182]⟩,⟨.d .z .g .d,.a .b .g .d,.z, .g, .e,91,[133,134,180]⟩,⟨.d .z .g .e,.d .z .g .c,.z, .g, .c,67,[110,133,180]⟩,⟨.a .z .g .z,.d .z .g .c,.z, .g, .e,66,[109,110,180]⟩,⟨.d .z .g .e,.d .z .g .b,.z, .g, .b,55,[86,109,180]⟩,⟨.a .z .e .d,.d .z .g .b,.z, .g, .e,54,[85,86,180]⟩,
  ⟨.d .z .d .e,.a .b .g .d,.z, .g, .f,91,[62,159,180]⟩,⟨.d .z .e .c,.d .z .g .f,.z, .g, .f,79,[62,135,180]⟩,⟨.d .z .d .d,.d .z .g .f,.z, .g, .f,67,[62,111,180]⟩,⟨.d .z .z .f,.d .z .g .f,.z, .g, .f,55,[62,87,180]⟩,⟨.d .z .g .e,.d .z .g .f,.z, .g, .e,43,[62,85,180]⟩,⟨.a .z .d .z,.d .z .g .e,.z, .g, .f,42,[61,62,180]⟩,
  ⟨.d .z .e .b,.a .b .g .d,.z, .g, .g,91,[38,159,180]⟩,⟨.d .z .d .c,.d .z .g .g,.z, .g, .g,79,[38,135,180]⟩,⟨.d .z .c .g,.d .z .g .g,.z, .g, .g,67,[38,111,180]⟩,⟨.d .z .z .g,.d .z .g .g,.z, .g, .g,55,[38,63,180]⟩,⟨.d .z .g .f,.d .z .g .g,.z, .g, .f,31,[38,61,180]⟩,⟨.d .z .g .f,.a .a .f .d,.z, .g, .f,19,[36,61,180]⟩,
  ⟨.d .z .e .e,.d .z .e .f,.z, .e, .e,79,[86,135,182]⟩,⟨.d .z .e .a,.d .z .e .e,.z, .e, .e,67,[86,111,182]⟩,⟨.d .z .d .g,.d .z .b .d,.z, .b, .d,79,[110,135,182]⟩,⟨.d .z .g .d,.d .z .b .d,.z, .b, .d,67,[110,133,182]⟩,⟨.a .z .g .z,.d .z .b .d,.z, .b, .d,66,[109,110,182]⟩,⟨.d .z .b .d,.d .z .e .e,.z, .b, .d,55,[86,109,182]⟩,
  ⟨.a .z .e .d,.d .z .b .d,.z, .b, .d,54,[85,86,182]⟩,⟨.d .z .e .c,.d .z .d .e,.z, .d, .e,79,[62,135,182]⟩,⟨.d .z .d .d,.d .z .d .e,.z, .d, .e,67,[62,111,182]⟩,⟨.d .z .z .f,.d .z .d .e,.z, .d, .e,55,[62,87,182]⟩,⟨.d .z .b .d,.d .z .d .e,.z, .b, .d,43,[62,85,182]⟩,⟨.a .z .d .z,.d .z .b .d,.z, .b, .d,42,[61,62,182]⟩,
  ⟨.d .z .d .c,.d .z .e .b,.z, .d, .c,79,[38,135,182]⟩,⟨.d .z .c .g,.d .z .d .c,.z, .d, .c,67,[38,111,182]⟩,⟨.d .z .z .g,.d .z .d .c,.z, .d, .c,55,[38,63,182]⟩,⟨.d .z .b .d,.d .z .d .c,.z, .b, .d,31,[38,61,182]⟩,⟨.a .z .b .d,.d .z .b .d,.z, .b, .d,30,[37,38,182]⟩,⟨.d .z .a .f,.d .z .c .c,.z, .a, .f,44,[16,39,184]⟩,
  ⟨.d .z .d .z,.d .z .a .f,.z, .a, .f,19,[16,159,184]⟩,⟨.d .z .a .f,.a .b .g .e,.z, .a, .f,92,[16,159,182]⟩,⟨.d .z .f .e,.d .z .a .f,.z, .a, .f,79,[16,135,182]⟩,⟨.d .z .a .e,.d .z .a .f,.z, .a, .f,67,[16,39,182]⟩,⟨.d .z .a .f,.a .a .e .a,.z, .a, .f,8,[14,39,182]⟩,⟨.d .z .b .d,.d .z .a .f,.z, .a, .f,19,[14,37,182]⟩,
  ⟨.d .z .a .f,.a .a .e .z,.z, .b, .d,7,[12,37,182]⟩,⟨.d .z .b .d,.a .b .g .d,.z, .b, .d,91,[12,37,180]⟩,⟨.d .z .b .d,.d .z .b .a,.z, .c, .c,6,[34,37,180]⟩,⟨.d .z .g .f,.d .z .c .c,.z, .c, .c,18,[34,61,180]⟩,⟨.d .z .c .c,.a .a .g .g,.z, .d, .z,17,[58,61,180]⟩,⟨.d .z .g .e,.a .b .z .z,.z, .d, .c,31,[60,85,180]⟩,
  ⟨.d .z .d .c,.d .z .d .z,.z, .d, .z,30,[58,85,180]⟩,⟨.d .z .d .z,.a .b .a .c,.z, .d, .c,29,[82,85,180]⟩,⟨.d .z .g .b,.a .b .a .d,.z, .d, .e,43,[84,109,180]⟩,⟨.d .z .d .e,.d .z .d .c,.z, .d, .c,42,[82,109,180]⟩,⟨.d .z .d .c,.a .b .b .g,.z, .d, .e,41,[106,109,180]⟩,⟨.d .z .g .c,.a .b .c .z,.z, .d, .g,55,[108,133,180]⟩,
  ⟨.d .z .d .g,.d .z .d .e,.z, .d, .e,54,[106,133,180]⟩,⟨.d .z .d .e,.a .b .d .c,.z, .d, .g,53,[130,133,180]⟩,⟨.d .a .b .g,.d .z .c .f,.z, .c, .f,79,[134,157,182]⟩,⟨.d .z .c .f,.a .b .d .d,.z, .c, .f,67,[132,157,182]⟩,⟨.d .z .c .f,.a .b .g .d,.z, .c, .f,91,[132,157,180]⟩,⟨.d .z .c .f,.d .z .d .g,.z, .c, .f,66,[130,157,180]⟩,
  ⟨.a .a .a .g,.d .z .c .f,.z, .d, .g,78,[130,155,180]⟩,⟨.a .a .z .c,.d .z .d .e,.z, .d, .e,66,[106,131,180]⟩,⟨.d .z .d .g,.d .z .d .e,.z, .e, .b,65,[106,155,180]⟩,⟨.a .z .f .g,.d .z .d .c,.z, .d, .c,54,[82,107,180]⟩,⟨.d .z .e .b,.d .z .d .c,.z, .e, .c,53,[82,155,180]⟩,⟨.d .z .e .c,.a .b .g .c,.z, .e, .e,90,[82,155,178]⟩,
  ⟨.d .z .e .e,.d .b .z .z,.z, .e, .f,89,[82,152,155]⟩,⟨.d .z .f .f,.d .z .e .f,.z, .e, .f,77,[82,131,152]⟩,⟨.d .z .e .g,.a .b .d .d,.z, .e, .g,78,[86,132,135]⟩,⟨.d .z .e .a,.d .z .e .g,.z, .e, .a,67,[86,111,132]⟩,⟨.d .a .c .b,.d .z .e .a,.z, .e, .g,55,[85,86,132]⟩,⟨.d .z .f .d,.a .b .d .d,.z, .f, .d,78,[62,132,135]⟩,
  ⟨.d .z .d .d,.d .z .f .d,.z, .d, .d,67,[62,111,132]⟩,⟨.d .z .z .f,.d .z .d .d,.z, .f, .d,55,[62,87,132]⟩,⟨.d .z .e .g,.d .z .f .d,.z, .e, .g,43,[62,85,132]⟩,⟨.a .z .d .z,.d .z .e .g,.z, .f, .d,42,[61,62,132]⟩,⟨.d .z .e .d,.a .b .d .d,.z, .e, .d,78,[38,132,135]⟩,⟨.d .z .c .g,.d .z .e .d,.z, .c, .g,67,[38,111,132]⟩,
  ⟨.d .z .z .g,.d .z .c .g,.z, .e, .d,55,[38,63,132]⟩,⟨.d .z .f .d,.d .z .e .d,.z, .e, .d,31,[38,61,132]⟩,⟨.d .z .e .d,.a .a .f .d,.z, .f, .d,19,[36,61,132]⟩,⟨.a .z .b .d,.d .z .e .d,.z, .e, .d,30,[37,38,132]⟩,⟨.d .z .e .z,.a .a .e .a,.z, .e, .z,8,[14,89,160]⟩,⟨.d .z .a .a,.d .z .e .z,.z, .e, .z,44,[14,39,160]⟩,
  ⟨.d .z .c .e,.d .z .e .z,.z, .c, .e,19,[14,135,160]⟩,⟨.d .z .c .e,.a .b .f .a,.z, .c, .e,80,[14,135,158]⟩,⟨.d .z .c .e,.d .z .g .a,.z, .c, .e,79,[14,135,156]⟩,⟨.d .z .c .e,.a .b .d .d,.z, .c, .e,78,[14,132,135]⟩,⟨.d .z .a .e,.a .a .e .a,.z, .a, .e,8,[14,39,134]⟩,⟨.d .z .a .e,.d .z .c .e,.z, .a, .e,67,[14,39,132]⟩,
  ⟨.d .z .e .d,.d .z .a .e,.z, .a, .e,19,[14,37,132]⟩,⟨.d .z .a .e,.a .a .e .z,.z, .a, .e,7,[12,37,132]⟩,⟨.d .z .a .e,.d .z .b .a,.z, .e, .z,6,[34,37,132]⟩,⟨.d .z .f .d,.d .z .e .z,.z, .e, .z,18,[34,61,132]⟩,⟨.d .z .e .z,.a .a .g .g,.z, .e, .d,17,[58,61,132]⟩,⟨.d .z .e .g,.a .b .z .z,.z, .e, .g,31,[60,85,132]⟩,
  ⟨.d .z .e .g,.d .z .e .d,.z, .e, .d,30,[58,85,132]⟩,⟨.d .z .e .d,.a .b .a .c,.z, .e, .g,29,[82,85,132]⟩,⟨.a .z .g .z,.d .z .e .a,.z, .e, .a,55,[86,109,132]⟩,⟨.d .z .e .a,.a .b .a .d,.z, .e, .a,43,[84,109,132]⟩,⟨.d .z .e .a,.d .z .e .g,.z, .e, .a,42,[82,109,132]⟩,⟨.a .z .f .g,.d .z .e .a,.z, .e, .a,54,[82,107,132]⟩,
  ⟨.d .z .e .a,.a .b .d .c,.z, .e, .g,66,[82,107,130]⟩,⟨.d .z .e .g,.d .z .e .f,.z, .f, .d,65,[82,107,152]⟩,⟨.d .z .e .b,.a .b .g .c,.z, .e, .b,90,[106,155,178]⟩,⟨.d .z .e .b,.d .b .z .z,.z, .f, .e,89,[106,152,155]⟩,⟨.d .z .f .a,.a .b .e .g,.z, .f, .a,78,[106,131,154]⟩,⟨.d .z .f .a,.d .z .f .e,.z, .f, .e,77,[106,131,152]⟩,
  ⟨.a .z .f .f,.a .a .z .b,.z, .g, .a,64,[105,106,130,152]⟩,⟨.d .z .g .a,.d .z .f .e,.z, .g, .a,65,[105,106,152]⟩,⟨.d .z .g .a,.d .z .f .d,.z, .f, .d,53,[82,105,152]⟩,⟨.a .z .e .b,.d .z .f .d,.z, .g, .a,52,[81,82,152]⟩,⟨.a .z .e .c,.d .z .c .z,.z, .c, .z,42,[58,83,156]⟩,⟨.d .z .f .z,.d .z .c .z,.z, .c, .z,41,[58,131,156]⟩,
  ⟨.d .z .c .z,.a .b .e .g,.z, .f, .z,78,[58,131,154]⟩,⟨.a .z .e .c,.d .z .d .z,.z, .d, .z,42,[58,83,180]⟩,⟨.d .z .e .c,.d .z .d .z,.z, .e, .c,41,[58,155,180]⟩,⟨.d .z .e .c,.a .b .g .c,.z, .g, .b,90,[58,155,178]⟩,⟨.d .z .g .b,.d .b .z .z,.z, .g, .c,89,[58,152,155]⟩,⟨.d .z .f .z,.d .z .g .c,.z, .g, .c,77,[58,131,152]⟩,
  ⟨.a .z .e .c,.d .z .e .d,.z, .e, .d,42,[58,83,132]⟩,⟨.d .z .e .a,.d .z .e .d,.z, .e, .a,41,[58,107,132]⟩,⟨.d .z .e .a,.a .b .d .c,.z, .e, .d,66,[58,107,130]⟩,⟨.d .z .e .d,.d .z .g .c,.z, .g, .d,65,[58,107,152]⟩,⟨.d .z .d .d,.a .b .c .z,.z, .d, .d,66,[62,108,111]⟩,⟨.d .z .z .f,.d .z .d .d,.z, .z, .f,55,[62,87,108]⟩,
  ⟨.d .a .c .z,.d .z .z .f,.z, .d, .d,43,[61,62,108]⟩,⟨.d .z .c .g,.a .b .c .z,.z, .c, .g,66,[38,108,111]⟩,⟨.d .z .z .g,.d .z .c .g,.z, .z, .g,55,[38,63,108]⟩,⟨.d .z .d .d,.d .z .z .g,.z, .z, .g,31,[38,61,108]⟩,⟨.d .z .z .g,.a .a .f .d,.z, .z, .g,19,[36,61,108]⟩,⟨.d .a .d .g,.d .z .z .d,.z, .z, .d,44,[38,87,112]⟩,
  ⟨.d .z .z .d,.a .b .c .a,.z, .z, .d,56,[38,87,110]⟩,⟨.d .z .z .d,.d .z .c .g,.z, .z, .d,55,[38,87,108]⟩,⟨.d .z .a .c,.d .z .z .d,.z, .z, .d,43,[37,38,108]⟩,⟨.d .z .d .a,.a .a .e .a,.z, .a, .c,8,[14,89,136]⟩,⟨.d .z .a .a,.d .z .a .c,.z, .a, .c,44,[14,39,136]⟩,⟨.d .z .a .z,.d .z .a .c,.z, .a, .z,19,[14,111,136]⟩,
  ⟨.d .z .a .z,.a .b .d .e,.z, .a, .z,68,[14,111,134]⟩,⟨.d .z .a .z,.d .z .c .e,.z, .a, .z,67,[14,111,132]⟩,⟨.d .z .a .z,.a .b .c .z,.z, .a, .z,66,[14,108,111]⟩,⟨.d .z .b .f,.a .a .e .a,.z, .a, .c,8,[14,89,112]⟩,⟨.d .z .a .a,.d .z .a .c,.z, .a, .a,44,[14,39,112]⟩,⟨.d .z .a .a,.d .z .a .g,.z, .a, .a,56,[14,39,110]⟩,
  ⟨.d .z .a .a,.d .z .a .z,.z, .a, .z,55,[14,39,108]⟩,⟨.d .z .z .d,.d .z .a .z,.z, .z, .d,19,[14,37,108]⟩,⟨.d .z .z .d,.a .a .e .z,.z, .z, .d,7,[12,37,108]⟩,⟨.d .z .z .d,.d .z .b .a,.z, .a, .z,6,[34,37,108]⟩,⟨.d .z .z .g,.d .z .a .z,.z, .z, .g,18,[34,61,108]⟩,⟨.d .z .z .g,.a .a .g .g,.z, .a, .z,17,[58,61,108]⟩,
  ⟨.a .z .e .d,.d .z .z .f,.z, .z, .f,43,[62,85,108]⟩,⟨.d .z .z .f,.a .b .z .z,.z, .z, .f,31,[60,85,108]⟩,⟨.d .z .z .f,.d .z .a .z,.z, .z, .f,30,[58,85,108]⟩,⟨.a .z .e .c,.d .z .z .f,.z, .z, .f,42,[58,83,108]⟩,⟨.d .z .z .f,.a .b .b .g,.z, .z, .f,54,[58,83,106]⟩,⟨.d .z .z .f,.d .z .g .d,.z, .a, .z,53,[58,83,152]⟩,
  ⟨.d .z .g .a,.d .z .a .z,.z, .a, .z,41,[58,81,152]⟩,⟨.a .z .c .f,.d .z .a .z,.z, .a, .a,40,[57,58,152]⟩,⟨.a .z .c .g,.d .z .f .c,.z, .a, .c,30,[34,59,156]⟩,⟨.d .z .c .z,.d .z .a .c,.z, .a, .c,29,[34,131,156]⟩
]
noncomputable def db5 : Bx8 := .n8 (.n8 (.n8 (.lf [26,48]) (.lf [16,67,89]) (.lf [49,70]) (.lf [66,69]) (.lf [12,37,108]) (.lf [69,90,93]) (.lf [58,83,106]) (.lf [34,61,108])) (.n8 (.lf [58,81,152]) (.lf [57,58,152]) (.lf [17,38,41]) (.lf [34,131,156]) (.lf [10,35,84,109]) (.lf [12,37,132]) (.lf [14,37,182]) (.lf [14,39,110,113])) (.n8 (.lf [10,35,58,85]) (.lf [13,34,37]) (.lf [34,59,106,109]) (.lf [34,59,82,109]) (.lf [12,37,180]) (.lf [33,34,58,80]) (.lf [16,89,112]) (.lf [10,35,82,109])) (.n8 (.lf [58,131,156]) (.lf [9,30,33]) (.lf [12,37,156]) (.lf [34,61,180]) (.lf [7,29]) (.lf [14,132,135]) (.lf [130,157,180]) (.lf [38,108,111])) (.n8 (.lf [58,83,180]) (.lf [16,89,136]) (.lf [27,28]) (.lf [82,107,180]) (.lf [61,62,108]) (.lf [106,131,180]) (.lf [77,78,102,124]) (.lf [130,155,180])) (.n8 (.lf [34,61,132]) (.lf [58,107,132]) (.lf [106,155,178]) (.lf [58,155,180]) (.lf [58,107,130]) (.lf [82,155,178]) (.lf [82,131,152]) (.lf [82,107,130])) (.n8 (.lf [58,131,154]) (.lf [106,131,154]) (.lf [26,50,72]) (.lf [34,61,156]) (.lf [82,105,152]) (.lf [106,131,152]) (.lf [82,131,154]) (.lf [73,74,98,120])) (.n8 (.lf [49,73,94]) (.lf [81,82,152]) (.lf [58,155,178]) (.lf [58,131,152]) (.lf [58,107,152]) (.lf [62,85,180]) (.lf [36,61,180]) (.lf [38,63,180]))) (.n8 (.n8 (.lf [89,90,114,136]) (.lf [29,124,149,172]) (.lf [53,54,100,125,174]) (.lf [70,95,118,165,190]) (.lf [164,167,191]) (.lf [118,167,190]) (.lf [91,117,138,141]) (.lf [27,52,149,172])) (.n8 (.lf [77,100,125,172]) (.lf [156,159,183]) (.lf [53,54,100,125,172]) (.lf [16,41,43]) (.lf [137,138,162,186]) (.lf [118,143,164]) (.lf [114,140,163,164]) (.lf [65,66,90,112])) (.n8 (.lf [50,75,124,149,172]) (.lf [28,53,100,125,172]) (.lf [41,42,90,112]) (.lf [160,163,187]) (.lf [57,58,82,104]) (.lf [28,51,124,149,172]) (.lf [72,97,144]) (.lf [157,158,182])) (.n8 (.lf [61,62,86,108]) (.lf [118,143,166]) (.lf [85,86,110,132]) (.lf [29,79,102,125,174]) (.lf [40,67,89]) (.lf [96,118,143,144]) (.lf [10,35,106,109]) (.lf [38,63,110,113])) (.n8 (.lf [117,118,142,164]) (.lf [81,82,106,128]) (.lf [28,51,52]) (.lf [94,96,120,143]) (.lf [153,154,178]) (.lf [129,130,154,178]) (.lf [94,164,167]) (.lf [38,87,88])) (.n8 (.lf [29,55,78,125,174]) (.lf [94,143,164]) (.lf [149,150,174]) (.lf [120,123,147,171]) (.lf [53,54,78,100]) (.lf [27,98,147,170]) (.lf [98,124,147,148]) (.lf [96,121,168])) (.n8 (.lf [29,52,55,101,148]) (.lf [101,102,126,148]) (.lf [51,53,74,101,148]) (.lf [121,122,146,170]) (.lf [120,145,168]) (.lf [72,98,123,146]) (.lf [96,118,167,168]) (.lf [72,97,98,170])) (.n8 (.lf [52,55,79,101]) (.lf [144,147,171]) (.lf [97,98,122,146,170]) (.lf [148,151,175]) (.lf [145,146,170]) (.lf [97,98,122,144]) (.lf [73,74,98,122,144]) (.lf [30,79,102,127,148]))) (.n8 (.n8 (.lf [152,155,179]) (.lf [28,53,100,125,148]) (.lf [76,79,103,125]) (.lf [51,53,98,125,148]) (.lf [30,55,78,127,148]) (.lf [77,100,125,148]) (.lf [53,54,100,125,148]) (.lf [29,55,78,148,151])) (.n8 (.lf [51,77,98,101]) (.lf [51,53,98,123,148]) (.lf [123,149,170,173]) (.lf [125,126,150,174]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok4 : eqOptBx (runSteps 6 fl0 axBx db4 steps4) db5 = true := by decide +kernel

noncomputable def steps5 : List St := [
  ⟨.d .z .a .c,.a .b .e .g,.z, .a, .g,78,[34,131,154]⟩,⟨.a .z .c .g,.d .z .c .c,.z, .b, .a,30,[34,59,180]⟩,⟨.d .z .e .c,.d .z .b .a,.z, .b, .f,29,[34,155,180]⟩,⟨.d .z .b .f,.a .b .g .c,.z, .c, .z,90,[34,155,178]⟩,⟨.d .z .c .z,.d .b .z .z,.z, .c, .c,89,[34,152,155]⟩,⟨.d .z .a .g,.d .z .c .c,.z, .c, .c,77,[34,131,152]⟩,
  ⟨.a .z .c .g,.d .z .e .z,.z, .c, .e,30,[34,59,132]⟩,⟨.d .z .e .a,.d .z .c .e,.z, .c, .e,29,[34,107,132]⟩,⟨.d .z .c .e,.a .b .d .c,.z, .c, .g,66,[34,107,130]⟩,⟨.d .z .c .g,.d .z .c .c,.z, .d, .a,65,[34,107,152]⟩,⟨.a .z .c .g,.d .z .z .g,.z, .z, .g,30,[34,59,108]⟩,⟨.d .z .z .g,.d .z .b .b,.z, .b, .b,54,[34,59,106]⟩,
  ⟨.d .z .b .b,.d .z .d .a,.z, .d, .a,53,[34,59,152]⟩,⟨.d .z .a .a,.d .z .d .a,.z, .a, .a,29,[34,57,152]⟩,⟨.d .z .a .a,.a .a .f .b,.z, .d, .a,17,[32,57,152]⟩,⟨.a .z .b .b,.d .z .a .a,.z, .a, .a,28,[33,34,152]⟩,⟨.d .z .c .b,.a .a .d .g,.z, .c, .b,6,[10,37,156]⟩,⟨.a .z .b .c,.d .z .c .b,.z, .c, .b,18,[10,35,156]⟩,
  ⟨.d .z .a .c,.d .z .c .b,.z, .a, .c,17,[10,131,156]⟩,⟨.d .z .a .c,.a .b .e .g,.z, .a, .c,78,[10,131,154]⟩,⟨.d .z .b .d,.a .a .d .g,.z, .c, .b,6,[10,37,180]⟩,⟨.a .z .b .c,.d .z .c .b,.z, .c, .b,18,[10,35,180]⟩,⟨.d .z .b .f,.d .z .c .b,.z, .b, .f,17,[10,155,180]⟩,⟨.d .z .b .f,.a .b .g .c,.z, .b, .f,90,[10,155,178]⟩,
  ⟨.d .z .b .f,.d .b .z .z,.z, .c, .b,89,[10,152,155]⟩,⟨.d .z .a .c,.d .z .c .b,.z, .c, .b,77,[10,131,152]⟩,⟨.d .z .a .e,.a .a .d .g,.z, .a, .e,6,[10,37,132]⟩,⟨.a .z .b .c,.d .z .a .e,.z, .a, .e,18,[10,35,132]⟩,⟨.d .z .c .e,.d .z .a .e,.z, .a, .e,17,[10,107,132]⟩,⟨.d .z .a .e,.a .b .d .c,.z, .a, .e,66,[10,107,130]⟩,
  ⟨.d .z .a .e,.d .z .c .b,.z, .c, .e,65,[10,107,152]⟩,⟨.d .z .z .d,.a .a .d .g,.z, .z, .d,6,[10,37,108]⟩,⟨.a .z .b .c,.d .z .z .d,.z, .z, .d,18,[10,35,108]⟩,⟨.d .z .z .d,.d .a .c .f,.z, .d, .d,54,[10,35,106]⟩,⟨.d .z .d .d,.d .z .c .e,.z, .c, .e,53,[10,35,152]⟩,⟨.d .z .a .a,.d .z .c .e,.z, .a, .a,17,[10,33,152]⟩,
  ⟨.d .z .a .a,.a .a .d .f,.z, .c, .e,5,[8,33,152]⟩,⟨.d .z .c .e,.d .z .c .a,.z, .e, .z,4,[30,33,152]⟩,⟨.d .z .d .a,.d .z .e .z,.z, .d, .a,16,[30,57,152]⟩,⟨.d .z .d .a,.a .a .g .e,.z, .e, .z,15,[54,57,152]⟩,⟨.d .z .a .z,.a .a .g .f,.z, .a, .z,29,[56,81,152]⟩,⟨.d .z .a .z,.d .z .e .z,.z, .a, .z,28,[54,81,152]⟩,
  ⟨.d .z .a .z,.a .b .a .a,.z, .e, .z,27,[78,81,152]⟩,⟨.d .z .f .d,.a .b .a .b,.z, .e, .a,41,[80,105,152]⟩,⟨.d .z .e .a,.d .z .e .z,.z, .e, .z,40,[78,105,152]⟩,⟨.d .z .e .z,.a .b .b .e,.z, .e, .a,39,[102,105,152]⟩,⟨.a .a .z .b,.d .z .f .e,.z, .e, .c,65,[106,129,152]⟩,⟨.d .z .e .c,.a .b .b .f,.z, .e, .c,53,[104,129,152]⟩,
  ⟨.d .z .e .c,.d .z .e .a,.z, .e, .a,52,[102,129,152]⟩,⟨.a .a .z .a,.d .z .e .a,.z, .e, .a,64,[102,127,152]⟩,⟨.a .z .f .e,.d .z .e .z,.z, .e, .z,52,[78,103,152]⟩,⟨.d .z .e .a,.d .z .e .z,.z, .e, .z,51,[78,127,152]⟩,⟨.d .z .e .z,.a .b .e .e,.z, .e, .c,76,[78,127,150]⟩,⟨.d .z .e .e,.a .b .g .b,.z, .e, .e,89,[82,155,176]⟩,
  ⟨.d .z .f .f,.d .z .e .e,.z, .e, .e,77,[82,131,176]⟩,⟨.d .z .e .g,.d .z .e .e,.z, .e, .e,65,[82,107,176]⟩,⟨.d .z .e .b,.a .b .g .b,.z, .e, .b,89,[106,155,176]⟩,⟨.d .z .f .a,.d .z .e .b,.z, .e, .b,77,[106,131,176]⟩,⟨.d .z .d .g,.a .b .g .c,.z, .d, .g,90,[130,155,178]⟩,⟨.d .a .d .e,.d .z .d .g,.z, .f, .a,77,[129,130,178]⟩,
  ⟨.d .z .f .a,.a .b .g .b,.z, .f, .a,89,[129,130,176]⟩,⟨.d .z .f .a,.d .z .e .b,.z, .e, .b,65,[106,129,176]⟩,⟨.a .z .f .f,.d .z .e .b,.z, .f, .a,64,[105,106,176]⟩,⟨.d .z .f .a,.d .z .e .e,.z, .e, .e,53,[82,105,176]⟩,⟨.a .z .e .b,.d .z .e .e,.z, .f, .a,52,[81,82,176]⟩,⟨.d .z .g .b,.a .b .g .b,.z, .f, .c,89,[58,155,176]⟩,
  ⟨.d .z .f .z,.d .z .f .c,.z, .f, .z,77,[58,131,176]⟩,⟨.d .z .e .d,.d .z .f .z,.z, .f, .z,65,[58,107,176]⟩,⟨.d .z .z .f,.d .z .f .z,.z, .f, .z,53,[58,83,176]⟩,⟨.d .z .f .a,.d .z .f .z,.z, .f, .z,41,[58,81,176]⟩,⟨.a .z .c .f,.d .z .f .z,.z, .f, .a,40,[57,58,176]⟩,⟨.d .z .c .z,.a .b .g .b,.z, .c, .z,89,[34,155,176]⟩,
  ⟨.d .z .a .g,.d .z .c .z,.z, .a, .g,77,[34,131,176]⟩,⟨.d .z .c .g,.d .z .a .g,.z, .a, .g,65,[34,107,176]⟩,⟨.d .z .b .b,.d .z .a .g,.z, .a, .g,53,[34,59,176]⟩,⟨.d .z .f .a,.d .z .a .g,.z, .a, .g,29,[34,57,176]⟩,⟨.d .z .a .g,.a .a .f .b,.z, .c, .z,17,[32,57,176]⟩,⟨.a .z .b .b,.d .z .a .g,.z, .a, .g,28,[33,34,176]⟩,
  ⟨.d .z .b .f,.a .b .g .b,.z, .b, .f,89,[10,155,176]⟩,⟨.d .z .a .c,.d .z .b .f,.z, .a, .c,77,[10,131,176]⟩,⟨.d .z .a .e,.d .z .a .c,.z, .a, .c,65,[10,107,176]⟩,⟨.d .z .d .d,.d .z .a .c,.z, .a, .c,53,[10,35,176]⟩,⟨.d .z .a .g,.d .z .a .c,.z, .a, .c,17,[10,33,176]⟩,⟨.d .z .a .c,.a .a .d .f,.z, .a, .g,5,[8,33,176]⟩,
  ⟨.d .z .a .g,.d .z .c .a,.z, .b, .f,4,[30,33,176]⟩,⟨.d .z .c .z,.d .z .b .f,.z, .b, .f,16,[30,57,176]⟩,⟨.d .z .b .f,.a .a .g .e,.z, .c, .z,15,[54,57,176]⟩,⟨.d .z .f .z,.a .a .g .f,.z, .f, .z,29,[56,81,176]⟩,⟨.d .z .f .z,.d .z .c .z,.z, .c, .z,28,[54,81,176]⟩,⟨.d .z .c .z,.a .b .a .a,.z, .f, .z,27,[78,81,176]⟩,
  ⟨.d .z .e .e,.a .b .a .b,.z, .e, .e,41,[80,105,176]⟩,⟨.d .z .e .e,.d .z .f .z,.z, .e, .e,40,[78,105,176]⟩,⟨.d .z .e .e,.a .b .b .e,.z, .f, .z,39,[102,105,176]⟩,⟨.d .z .e .b,.a .b .b .f,.z, .e, .b,53,[104,129,176]⟩,⟨.d .z .e .b,.d .z .f .z,.z, .e, .b,52,[102,129,176]⟩,⟨.d .z .e .b,.a .b .d .a,.z, .f, .z,51,[126,129,176]⟩,
  ⟨.d .a .d .d,.d .z .d .g,.z, .d, .g,77,[130,153,178]⟩,⟨.d .z .d .g,.a .b .d .b,.z, .d, .g,65,[128,153,178]⟩,⟨.d .z .d .g,.a .b .g .b,.z, .d, .g,89,[128,153,176]⟩,⟨.d .z .d .g,.d .z .f .z,.z, .d, .g,64,[126,153,176]⟩,⟨.a .a .a .e,.d .z .d .g,.z, .f, .z,76,[126,151,176]⟩,⟨.a .a .z .a,.d .z .e .b,.z, .e, .b,64,[102,127,176]⟩,
  ⟨.d .z .f .z,.d .z .e .b,.z, .f, .a,63,[102,151,176]⟩,⟨.a .z .f .e,.d .z .e .e,.z, .e, .e,52,[78,103,176]⟩,⟨.d .z .f .a,.d .z .e .e,.z, .f, .c,51,[78,151,176]⟩,⟨.d .z .f .c,.a .b .g .a,.z, .f, .d,88,[78,151,174]⟩,⟨.d .z .f .d,.d .a .g .c,.z, .f, .e,87,[78,148,151]⟩,⟨.d .z .e .c,.d .z .f .e,.z, .f, .e,75,[78,127,148]⟩,
  ⟨.d .z .e .f,.a .b .d .b,.z, .e, .f,76,[82,128,131]⟩,⟨.d .z .e .g,.d .z .e .f,.z, .e, .f,65,[82,107,128]⟩,⟨.d .a .d .a,.d .z .e .f,.z, .e, .g,53,[81,82,128]⟩,⟨.d .z .g .c,.a .b .d .b,.z, .f, .f,76,[58,128,131]⟩,⟨.d .z .e .d,.d .z .f .f,.z, .e, .d,65,[58,107,128]⟩,⟨.d .z .z .f,.d .z .e .d,.z, .f, .f,53,[58,83,128]⟩,
  ⟨.d .z .e .g,.d .z .f .f,.z, .e, .g,41,[58,81,128]⟩,⟨.a .z .c .f,.d .z .e .g,.z, .f, .f,40,[57,58,128]⟩,⟨.d .z .c .c,.a .b .d .b,.z, .c, .c,76,[34,128,131]⟩,⟨.d .z .c .g,.d .z .c .c,.z, .c, .c,65,[34,107,128]⟩,⟨.d .z .b .b,.d .z .c .c,.z, .c, .g,53,[34,59,128]⟩,⟨.d .z .f .f,.d .z .c .g,.z, .c, .g,29,[34,57,128]⟩,
  ⟨.d .z .c .g,.a .a .f .b,.z, .f, .f,17,[32,57,128]⟩,⟨.a .z .b .b,.d .z .c .g,.z, .c, .g,28,[33,34,128]⟩,⟨.d .z .c .b,.a .b .d .b,.z, .c, .b,76,[10,128,131]⟩,⟨.d .z .a .e,.d .z .c .b,.z, .a, .e,65,[10,107,128]⟩,⟨.d .z .d .d,.d .z .a .e,.z, .c, .b,53,[10,35,128]⟩,⟨.d .z .c .g,.d .z .c .b,.z, .c, .b,17,[10,33,128]⟩,
  ⟨.d .z .c .b,.a .a .d .f,.z, .c, .g,5,[8,33,128]⟩,⟨.d .z .c .g,.d .z .c .a,.z, .g, .a,4,[30,33,128]⟩,⟨.d .z .f .f,.d .z .g .a,.z, .f, .f,16,[30,57,128]⟩,⟨.d .z .f .f,.a .a .g .e,.z, .g, .a,15,[54,57,128]⟩,⟨.d .z .e .g,.a .a .g .f,.z, .e, .g,29,[56,81,128]⟩,⟨.d .z .e .g,.d .z .g .a,.z, .e, .g,28,[54,81,128]⟩,
  ⟨.d .z .e .g,.a .b .a .a,.z, .g, .a,27,[78,81,128]⟩,⟨.a .z .f .f,.d .z .e .f,.z, .e, .f,53,[82,105,128]⟩,⟨.d .z .e .f,.a .b .a .b,.z, .e, .f,41,[80,105,128]⟩,⟨.d .z .e .f,.d .z .g .a,.z, .e, .f,40,[78,105,128]⟩,⟨.a .z .f .e,.d .z .e .f,.z, .e, .f,52,[78,103,128]⟩,⟨.d .z .e .f,.a .b .d .a,.z, .g, .a,64,[78,103,126]⟩,
  ⟨.d .z .g .a,.d .z .f .e,.z, .g, .b,63,[78,103,148]⟩,⟨.d .z .f .a,.a .b .g .a,.z, .f, .a,88,[102,151,174]⟩,⟨.d .z .f .a,.d .a .g .c,.z, .g, .c,87,[102,148,151]⟩,⟨.d .z .e .a,.a .b .e .e,.z, .e, .a,76,[102,127,150]⟩,⟨.d .z .e .a,.d .z .g .c,.z, .g, .c,75,[102,127,148]⟩,⟨.d .a .f .a,.d .z .g .c,.z, .g, .d,63,[101,102,148]⟩,
  ⟨.d .z .g .d,.d .z .g .b,.z, .g, .b,51,[78,101,148]⟩,⟨.a .z .e .z,.d .z .g .b,.z, .g, .e,50,[77,78,148]⟩,⟨.a .z .e .a,.d .z .a .z,.z, .a, .z,40,[54,79,152]⟩,⟨.d .z .e .z,.d .z .a .z,.z, .a, .z,39,[54,127,152]⟩,⟨.d .z .a .z,.a .b .e .e,.z, .e, .z,76,[54,127,150]⟩,⟨.a .z .e .a,.d .z .c .z,.z, .c, .z,40,[54,79,176]⟩,
  ⟨.d .z .f .c,.d .z .c .z,.z, .f, .c,39,[54,151,176]⟩,⟨.d .z .f .c,.a .b .g .a,.z, .g, .f,88,[54,151,174]⟩,⟨.d .z .g .f,.d .a .g .c,.z, .g, .g,87,[54,148,151]⟩,⟨.d .z .e .z,.d .z .g .g,.z, .g, .g,75,[54,127,148]⟩,⟨.a .z .e .a,.d .z .e .g,.z, .e, .g,40,[54,79,128]⟩,⟨.d .z .e .f,.d .z .e .g,.z, .e, .f,39,[54,103,128]⟩,
  ⟨.d .z .e .f,.a .b .d .a,.z, .e, .g,64,[54,103,126]⟩,⟨.d .z .e .g,.d .z .g .g,.a, .z, .z,63,[54,103,148]⟩,⟨.d .z .e .d,.a .b .b .f,.z, .e, .d,64,[58,104,107]⟩,⟨.d .z .z .f,.d .z .e .d,.z, .z, .f,53,[58,83,104]⟩,⟨.d .a .b .d,.d .z .z .f,.z, .e, .d,41,[57,58,104]⟩,⟨.d .z .c .c,.a .b .b .f,.z, .c, .c,64,[34,104,107]⟩,
  ⟨.d .z .b .b,.d .z .c .c,.z, .b, .b,53,[34,59,104]⟩,⟨.d .z .e .d,.d .z .b .b,.z, .c, .c,29,[34,57,104]⟩,⟨.d .z .c .c,.a .a .f .b,.z, .e, .d,17,[32,57,104]⟩,⟨.a .z .b .b,.d .z .c .c,.z, .c, .c,28,[33,34,104]⟩,⟨.d .z .a .e,.a .b .b .f,.z, .a, .e,64,[10,104,107]⟩,⟨.d .z .d .d,.d .z .a .e,.z, .a, .e,53,[10,35,104]⟩,
  ⟨.d .z .c .c,.d .z .a .e,.z, .c, .c,17,[10,33,104]⟩,⟨.d .z .c .c,.a .a .d .f,.z, .d, .d,5,[8,33,104]⟩,⟨.d .z .d .d,.d .z .c .a,.a, .z, .a,4,[30,33,104]⟩,⟨.d .z .e .d,.d .a .z .a,.z, .e, .d,16,[30,57,104]⟩,⟨.d .z .e .d,.a .a .g .e,.a, .z, .a,15,[54,57,104]⟩,⟨.a .z .e .b,.d .z .z .f,.a, .z, .b,41,[58,81,104]⟩,
  ⟨.d .a .z .b,.a .a .g .f,.a, .z, .b,29,[56,81,104]⟩,⟨.d .a .z .b,.d .a .z .a,.a, .z, .a,28,[54,81,104]⟩,⟨.a .z .e .a,.d .a .z .a,.a, .z, .a,40,[54,79,104]⟩,⟨.d .a .z .a,.a .b .b .e,.a, .z, .b,52,[54,79,102]⟩,⟨.d .a .z .b,.d .a .z .z,.a, .z, .z,51,[54,79,148]⟩,⟨.d .z .g .e,.d .a .z .z,.a, .z, .z,39,[54,77,148]⟩,
  ⟨.d .a .z .z,.a .a .g .d,.a, .z, .c,27,[52,77,148]⟩,⟨.d .z .g .b,.a .b .a .z,.z, .g, .b,39,[76,101,148]⟩,⟨.a .a .z .z,.d .z .g .c,.z, .g, .c,63,[102,125,148]⟩,⟨.d .z .g .c,.a .b .b .d,.z, .g, .c,51,[100,125,148]⟩,⟨.d .z .g .c,.d .z .g .b,.z, .g, .c,50,[76,125,148]⟩,⟨.d .z .g .c,.d .a .z .c,.z, .g, .c,38,[52,125,148]⟩,
  ⟨.a .z .c .d,.d .a .z .z,.a, .z, .z,38,[53,54,148]⟩,⟨.a .z .c .e,.d .z .d .a,.z, .d, .a,28,[30,55,152]⟩,⟨.d .z .a .z,.d .z .d .a,.z, .a, .z,27,[30,127,152]⟩,⟨.d .z .a .z,.a .b .e .e,.z, .d, .a,76,[30,127,150]⟩,⟨.a .z .c .e,.d .z .b .f,.z, .b, .f,28,[30,55,176]⟩,⟨.d .z .f .c,.d .z .b .f,.z, .f, .c,27,[30,151,176]⟩,
  ⟨.d .z .f .c,.a .b .g .a,.a, .z, .e,88,[30,151,174]⟩,⟨.d .a .z .e,.d .a .g .c,.a, .z, .f,87,[30,148,151]⟩,⟨.d .z .d .a,.d .a .z .f,.a, .z, .f,75,[30,127,148]⟩,⟨.a .z .c .e,.d .z .f .f,.z, .f, .f,28,[30,55,128]⟩,⟨.d .z .e .f,.d .z .f .f,.z, .e, .f,27,[30,103,128]⟩,⟨.d .z .e .f,.a .b .d .a,.z, .f, .f,64,[30,103,126]⟩,
  ⟨.d .z .f .f,.d .a .z .f,.a, .z, .g,63,[30,103,148]⟩,⟨.a .z .c .e,.d .z .e .d,.z, .e, .d,28,[30,55,104]⟩,⟨.d .a .z .a,.d .z .e .d,.z, .e, .d,27,[30,79,104]⟩,⟨.d .z .e .d,.a .b .b .e,.a, .z, .a,52,[30,79,102]⟩,⟨.d .a .z .a,.d .a .z .g,.a, .z, .g,51,[30,79,148]⟩,⟨.d .z .z .f,.d .z .b .b,.z, .z, .f,29,[34,83,104]⟩,
  ⟨.d .z .z .f,.a .b .a .b,.z, .b, .b,52,[34,80,83]⟩,⟨.d .z .z .g,.d .z .b .c,.z, .z, .g,54,[34,59,82]⟩,⟨.d .z .z .g,.d .z .b .b,.z, .z, .g,41,[34,59,80]⟩,⟨.d .z .b .e,.d .z .z .g,.z, .b, .b,29,[33,34,80]⟩,⟨.d .z .z .f,.d .z .a .e,.z, .z, .f,17,[10,83,104]⟩,⟨.d .z .z .f,.a .b .a .b,.z, .z, .f,52,[10,80,83]⟩,
  ⟨.d .z .z .d,.d .z .b .g,.z, .a, .e,54,[10,35,82]⟩,⟨.d .z .a .e,.d .z .z .f,.z, .z, .f,41,[10,35,80]⟩,⟨.d .z .b .b,.d .z .z .f,.z, .a, .e,17,[10,33,80]⟩,⟨.d .z .a .e,.a .a .d .f,.z, .b, .b,5,[8,33,80]⟩,⟨.d .z .b .b,.d .z .c .a,.z, .b, .c,4,[30,33,80]⟩,⟨.a .z .c .f,.d .z .z .g,.z, .b, .e,29,[34,57,80]⟩,
  ⟨.d .z .b .e,.a .a .f .b,.z, .b, .e,17,[32,57,80]⟩,⟨.d .z .b .e,.d .z .b .c,.z, .b, .c,16,[30,57,80]⟩,⟨.a .z .c .e,.d .z .b .c,.z, .b, .c,28,[30,55,80]⟩,⟨.d .z .b .c,.a .b .a .a,.z, .b, .e,40,[30,55,78]⟩,⟨.d .z .b .e,.d .a .z .g,.z, .b, .g,39,[30,55,148]⟩,⟨.d .a .z .z,.d .z .b .g,.z, .b, .g,27,[30,53,148]⟩,
  ⟨.d .z .b .g,.a .a .f .z,.z, .b, .g,15,[28,53,148]⟩,⟨.d .z .c .e,.a .a .d .e,.z, .c, .a,4,[6,33,152]⟩,⟨.a .z .b .a,.d .z .c .a,.z, .c, .a,16,[6,31,152]⟩,⟨.d .z .a .z,.d .z .c .a,.z, .c, .a,15,[6,127,152]⟩,⟨.d .z .c .a,.a .b .e .e,.z, .c, .a,76,[6,127,150]⟩,⟨.d .z .c .a,.d .z .c .d,.z, .c, .a,3,[29,127,150]⟩,
  ⟨.d .z .a .g,.a .a .d .e,.a, .z, .g,4,[6,33,176]⟩,⟨.a .z .b .a,.d .a .z .g,.a, .z, .g,16,[6,31,176]⟩,⟨.d .z .f .c,.d .a .z .g,.z, .f, .c,15,[6,151,176]⟩,⟨.d .z .f .c,.a .b .g .a,.z, .f, .c,88,[6,151,174]⟩,⟨.d .z .f .c,.d .z .c .d,.z, .f, .c,3,[29,151,174]⟩,⟨.d .z .f .c,.d .a .g .c,.a, .z, .g,87,[29,148,151]⟩,
  ⟨.d .z .c .a,.d .a .z .g,.a, .z, .g,75,[29,127,148]⟩,⟨.d .z .b .g,.d .a .z .g,.a, .a, .z,14,[53,127,148]⟩,⟨.d .z .g .c,.d .a .a .z,.z, .g, .c,26,[125,127,148]⟩,⟨.a .a .z .z,.d .z .g .c,.z, .g, .c,63,[125,148]⟩,⟨.d .z .f .d,.a .b .g .z,.z, .f, .d,87,[78,151,172]⟩,⟨.d .z .e .c,.d .z .f .d,.z, .e, .c,75,[78,127,172]⟩,
  ⟨.d .z .g .a,.d .z .e .c,.z, .e, .c,63,[78,103,172]⟩,⟨.d .z .f .a,.a .b .g .z,.z, .f, .a,87,[102,151,172]⟩,⟨.d .z .e .a,.d .z .f .a,.z, .e, .a,75,[102,127,172]⟩,⟨.d .z .f .z,.a .b .g .a,.z, .f, .z,88,[126,151,174]⟩,⟨.d .b .a .c,.d .z .f .z,.z, .f, .a,75,[125,126,174]⟩,⟨.d .z .f .a,.a .b .g .z,.z, .f, .a,87,[125,126,172]⟩,
  ⟨.d .z .f .a,.d .z .e .a,.z, .e, .a,63,[102,125,172]⟩,⟨.a .z .f .d,.d .z .e .a,.z, .f, .d,62,[101,102,172]⟩,⟨.d .z .f .d,.d .z .e .c,.z, .e, .c,51,[78,101,172]⟩,⟨.a .z .e .z,.d .z .e .c,.a, .a, .z,50,[77,78,172]⟩,⟨.d .z .g .f,.a .b .g .z,.z, .g, .f,87,[54,151,172]⟩,⟨.d .z .e .z,.d .z .g .f,.z, .e, .z,75,[54,127,172]⟩,
  ⟨.d .z .e .g,.d .z .e .z,.z, .e, .z,63,[54,103,172]⟩,⟨.d .a .z .b,.d .z .e .z,.z, .e, .z,51,[54,79,172]⟩,⟨.d .a .a .z,.d .z .e .z,.z, .e, .z,39,[54,77,172]⟩,⟨.d .z .e .z,.a .a .g .d,.z, .g, .f,27,[52,77,172]⟩,⟨.d .z .e .c,.a .b .a .z,.z, .e, .c,39,[76,101,172]⟩,⟨.d .z .e .a,.a .b .b .d,.z, .e, .a,51,[100,125,172]⟩,
  ⟨.d .a .e .b,.d .z .f .z,.z, .f, .z,75,[126,149,174]⟩,⟨.d .z .f .z,.a .b .d .z,.z, .f, .z,63,[124,149,174]⟩,⟨.d .z .f .z,.a .b .g .z,.z, .f, .z,87,[124,149,172]⟩,⟨.d .z .f .z,.d .z .e .a,.z, .f, .z,62,[100,149,172]⟩,⟨.d .z .f .z,.d .z .e .c,.z, .f, .z,50,[76,149,172]⟩,⟨.d .z .f .z,.d .z .g .f,.z, .f, .z,38,[52,149,172]⟩,
  ⟨.a .z .c .d,.d .z .e .z,.z, .e, .z,38,[53,54,172]⟩,⟨.d .a .z .e,.a .b .g .z,.a, .z, .e,87,[30,151,172]⟩,⟨.d .z .d .a,.d .a .z .e,.z, .d, .a,75,[30,127,172]⟩,⟨.d .z .f .f,.d .z .d .a,.z, .d, .a,63,[30,103,172]⟩,⟨.d .a .z .a,.d .z .d .a,.z, .d, .a,51,[30,79,172]⟩,⟨.d .z .b .e,.d .z .d .a,.z, .d, .a,39,[30,55,172]⟩,
  ⟨.d .z .e .z,.d .z .d .a,.z, .d, .a,27,[30,53,172]⟩,⟨.d .z .d .a,.a .a .f .z,.z, .e, .z,15,[28,53,172]⟩,⟨.d .z .f .c,.a .b .g .z,.z, .f, .c,87,[29,151,172]⟩,⟨.d .z .e .z,.d .z .f .c,.a, .z, .e,14,[53,151,172]⟩,⟨.d .z .f .z,.d .a .z .e,.z, .f, .z,26,[149,151,172]⟩,⟨.a .a .a .d,.d .z .f .z,.z, .f, .z,75,[149,172]⟩,
  ⟨.d .z .f .z,.d .b .a .b,.a, .z, .e,86,[123,149,170]⟩,⟨.d .z .g .c,.d .a .z .e,.a, .z, .e,74,[123,125,170]⟩,⟨.a .z .g .g,.d .a .z .e,.a, .a, .b,62,[98,123,170]⟩,⟨.d .z .f .z,.a .b .f .g,.a, .a, .c,86,[147,149,170]⟩,⟨.a .a .a .c,.d .a .a .c,.a, .a, .c,74,[122,147,170]⟩,⟨.d .a .f .c,.d .a .a .c,.a, .a, .c,73,[121,122,170]⟩,
  ⟨.d .a .a .c,.d .a .a .b,.a, .a, .b,61,[98,121,170]⟩,⟨.a .z .f .b,.d .a .a .b,.a, .a, .b,60,[97,98,170]⟩,⟨.a .b .c .g,.d .a .z .e,.a, .z, .e,61,[99,125,170]⟩,⟨.d .z .f .e,.a .b .d .z,.z, .f, .e,74,[78,124,127]⟩,⟨.d .z .g .a,.d .z .f .e,.z, .f, .e,63,[78,103,124]⟩,⟨.d .z .d .f,.d .z .f .e,.z, .d, .f,51,[77,78,124]⟩,
  ⟨.d .z .g .g,.a .b .d .z,.z, .g, .a,74,[54,124,127]⟩,⟨.d .z .e .g,.d .z .g .a,.z, .e, .g,63,[54,103,124]⟩,⟨.d .a .z .b,.d .z .e .g,.z, .g, .a,51,[54,79,124]⟩,⟨.d .z .d .f,.d .z .g .a,.z, .g, .a,39,[54,77,124]⟩,⟨.d .z .g .a,.a .a .g .d,.z, .g, .g,27,[52,77,124]⟩,⟨.a .z .f .d,.d .z .f .e,.z, .f, .e,51,[78,101,124]⟩,
  ⟨.d .z .f .e,.a .b .a .z,.z, .f, .e,39,[76,101,124]⟩,⟨.d .z .f .e,.d .z .g .g,.z, .f, .e,38,[52,101,124]⟩,⟨.a .z .c .d,.d .z .g .a,.z, .g, .a,38,[53,54,124]⟩,⟨.d .a .z .f,.a .b .d .z,.a, .z, .f,74,[30,124,127]⟩,⟨.d .z .f .f,.d .a .z .f,.z, .f, .f,63,[30,103,124]⟩,⟨.d .a .z .a,.d .z .f .f,.a, .z, .f,51,[30,79,124]⟩,
  ⟨.d .z .b .e,.d .a .z .f,.a, .z, .f,39,[30,55,124]⟩,⟨.d .z .g .a,.d .a .z .f,.a, .z, .f,27,[30,53,124]⟩,⟨.d .a .z .f,.a .a .f .z,.a, .z, .f,15,[28,53,124]⟩,⟨.d .a .z .g,.a .b .d .z,.a, .a, .c,74,[29,124,127]⟩,⟨.d .z .c .g,.a .a .d .e,.a, .a, .d,4,[6,33,128]⟩,⟨.a .z .b .a,.d .a .a .d,.a, .a, .d,16,[6,31,128]⟩,
  ⟨.d .z .e .f,.d .a .a .d,.a, .a, .d,15,[6,103,128]⟩,⟨.d .a .a .d,.a .b .d .a,.a, .a, .d,64,[6,103,126]⟩,⟨.d .a .a .d,.d .z .c .d,.a, .a, .d,3,[29,103,126]⟩,⟨.d .a .a .d,.d .a .a .c,.a, .a, .c,63,[29,103,124]⟩,⟨.d .a .z .f,.d .a .a .c,.a, .a, .e,14,[53,103,124]⟩,⟨.d .z .f .e,.d .a .a .e,.z, .f, .e,26,[101,103,124]⟩,
  ⟨.a .z .f .d,.d .z .f .e,.z, .f, .e,51,[101,124]⟩,⟨.d .z .f .e,.d .a .z .e,.a, .z, .e,62,[99,101,170]⟩,⟨.a .z .f .c,.d .a .z .e,.a, .a, .e,50,[74,99,170]⟩,⟨.d .a .a .b,.d .a .a .e,.a, .a, .b,49,[74,97,170]⟩,⟨.a .z .d .f,.d .a .a .b,.a, .a, .b,48,[73,74,170]⟩,⟨.a .b .b .c,.d .a .z .e,.a, .z, .e,49,[75,101,170]⟩,
  ⟨.d .z .e .g,.a .b .b .d,.z, .e, .g,62,[54,100,103]⟩,⟨.d .a .z .b,.d .z .e .g,.z, .e, .g,51,[54,79,100]⟩,⟨.d .a .e .d,.d .z .e .g,.a, .z, .b,39,[53,54,100]⟩,⟨.d .z .f .f,.a .b .b .d,.z, .f, .f,62,[30,100,103]⟩,⟨.d .a .z .a,.d .z .f .f,.z, .f, .f,51,[30,79,100]⟩,⟨.d .z .b .e,.d .z .f .f,.a, .z, .a,39,[30,55,100]⟩,
  ⟨.d .a .z .b,.d .a .z .a,.a, .z, .a,27,[30,53,100]⟩,⟨.d .a .z .a,.a .a .f .z,.a, .z, .a,15,[28,53,100]⟩,⟨.d .a .a .c,.a .b .b .d,.a, .a, .e,62,[29,100,103]⟩,⟨.d .z .d .d,.a .a .d .e,.a, .a, .f,4,[6,33,104]⟩,⟨.a .z .b .a,.d .a .a .f,.a, .a, .f,16,[6,31,104]⟩,⟨.d .z .e .d,.d .a .a .f,.a, .a, .f,15,[6,79,104]⟩,
  ⟨.d .a .a .f,.a .b .b .e,.a, .a, .f,52,[6,79,102]⟩,⟨.d .a .a .f,.d .z .c .d,.a, .a, .f,3,[29,79,102]⟩,⟨.d .a .a .f,.d .a .a .e,.a, .a, .e,51,[29,79,100]⟩,⟨.d .a .z .a,.d .a .a .e,.a, .a, .g,14,[53,79,100]⟩,⟨.a .z .e .z,.d .z .e .g,.z, .e, .g,39,[54,77,100]⟩,⟨.d .z .e .g,.a .a .g .d,.z, .e, .g,27,[52,77,100]⟩,
  ⟨.d .z .e .g,.d .a .a .g,.z, .e, .g,26,[77,79,100]⟩,⟨.a .z .e .z,.d .z .e .g,.z, .e, .g,39,[77,100]⟩,⟨.d .z .e .g,.d .a .z .e,.a, .z, .e,50,[75,77,170]⟩,⟨.a .z .d .g,.d .a .z .e,.a, .a, .g,38,[50,75,170]⟩,⟨.d .a .a .b,.d .a .a .g,.a, .a, .b,37,[50,73,170]⟩,⟨.d .z .f .b,.d .a .a .b,.z, .f, .b,36,[26,50,170]⟩,
  ⟨.d .z .f .b,.d .z .d .b,.a, .a, .b,13,[28,50,170]⟩,⟨.d .a .d .b,.d .z .e .z,.a, .a, .g,26,[28,51,172]⟩,⟨.d .a .a .b,.d .a .a .g,.a, .b, .z,25,[28,170,172]⟩,⟨.a .a .b .g,.a .a .a .c,.a, .b, .a,73,[122,148,171,172]⟩,⟨.d .a .b .a,.d .z .f .z,.a, .b, .a,74,[122,171,172]⟩,⟨.d .z .e .a,.d .z .e .c,.z, .e, .a,50,[76,125,172]⟩,
  ⟨.d .z .e .a,.d .z .g .f,.z, .e, .a,38,[52,125,172]⟩,⟨.d .z .c .a,.d .z .f .c,.z, .c, .a,75,[29,127,172]⟩,⟨.d .z .e .z,.d .z .c .a,.a, .b, .b,14,[53,127,172]⟩,⟨.d .z .e .a,.d .a .b .b,.z, .e, .a,26,[125,127,172]⟩,⟨.d .z .f .a,.d .z .e .a,.z, .e, .a,63,[125,172]⟩,⟨.a .z .g .g,.d .z .e .a,.z, .e, .a,62,[98,123,172]⟩,
  ⟨.d .a .b .a,.d .z .e .a,.z, .f, .a,61,[98,171,172]⟩,⟨.d .z .e .c,.d .z .g .f,.z, .e, .c,38,[52,101,172]⟩,⟨.d .a .a .d,.d .z .c .a,.z, .c, .a,63,[29,103,172]⟩,⟨.d .z .e .z,.d .z .c .a,.a, .b, .a,14,[53,103,172]⟩,⟨.d .z .e .c,.d .a .b .a,.z, .e, .c,26,[101,103,172]⟩,⟨.d .z .f .d,.d .z .e .c,.z, .e, .c,51,[101,172]⟩,
  ⟨.a .z .f .c,.d .z .e .c,.z, .e, .c,50,[74,99,172]⟩,⟨.d .z .f .a,.d .z .e .c,.z, .f, .a,49,[74,171,172]⟩,⟨.d .a .a .f,.d .z .c .a,.z, .c, .a,51,[29,79,172]⟩,⟨.d .z .e .z,.d .z .c .a,.z, .e, .z,14,[53,79,172]⟩,⟨.d .z .g .f,.d .z .e .z,.z, .e, .z,26,[77,79,172]⟩,⟨.d .a .a .z,.d .z .e .z,.z, .e, .z,39,[77,172]⟩,
  ⟨.a .z .d .g,.d .z .e .z,.z, .e, .z,38,[50,75,172]⟩,⟨.d .z .f .a,.d .z .e .z,.z, .f, .a,37,[50,171,172]⟩,⟨.d .z .f .a,.d .a .a .g,.z, .f, .a,25,[28,171,172]⟩,⟨.d .a .b .z,.d .z .f .a,.z, .f, .a,85,[28,172]⟩,⟨.a .z .b .z,.d .z .d .a,.z, .d, .a,26,[29,30,172]⟩,⟨.d .z .f .a,.d .z .d .a,.z, .d, .a,14,[30,172]⟩,
  ⟨.d .z .d .a,.a .a .c .z,.z, .d, .a,86,[30,174]⟩,⟨.d .z .f .a,.a .a .c .z,.z, .f, .d,86,[28,174]⟩,⟨.d .z .f .d,.d .z .c .d,.z, .f, .d,14,[7,174]⟩,⟨.a .z .b .a,.d .z .f .d,.z, .g, .f,3,[31,32,174]⟩,⟨.d .z .d .a,.d .z .g .f,.z, .g, .f,15,[32,174]⟩,⟨.a .a .d .e,.d .z .f .d,.z, .f, .d,3,[9,174]⟩,
  ⟨.d .z .b .b,.d .z .f .d,.a, .a, .z,4,[33,80,174]⟩,⟨.d .z .g .f,.d .a .a .z,.a, .a, .z,16,[80,174]⟩,⟨.d .z .d .a,.a .a .g .e,.a, .a, .g,15,[54,57,174]⟩,⟨.d .z .f .a,.d .z .c .a,.z, .c, .a,14,[79,172]⟩,⟨.d .z .c .a,.a .a .c .z,.z, .c, .a,86,[79,174]⟩,⟨.a .b .a .a,.d .z .c .a,.z, .c, .a,39,[55,81,174]⟩,
  ⟨.d .a .a .g,.d .z .c .a,.z, .c, .a,27,[57,81,174]⟩,⟨.d .a .a .z,.d .z .c .a,.z, .c, .a,40,[57,174]⟩,⟨.d .z .z .g,.d .z .z .f,.z, .z, .f,17,[10,59,80]⟩,⟨.d .z .z .f,.a .a .g .f,.z, .z, .f,40,[10,56,59]⟩,⟨.d .z .a .d,.d .z .b .z,.z, .z, .g,42,[10,35,58,109]⟩,⟨.d .z .z .d,.d .z .z .g,.z, .z, .d,54,[10,35,58]⟩,
  ⟨.d .z .z .d,.d .z .z .f,.z, .z, .d,29,[10,35,56]⟩,⟨.a .z .b .b,.d .z .z .d,.z, .z, .f,17,[10,33,56]⟩,⟨.d .z .z .f,.a .a .d .f,.z, .z, .f,5,[8,33,56]⟩,⟨.d .z .z .f,.d .z .f .d,.z, .z, .g,4,[33,56,174]⟩,⟨.d .z .g .f,.d .z .z .g,.z, .z, .g,16,[56,174]⟩,⟨.d .z .z .g,.d .z .c .a,.z, .z, .g,28,[174]⟩,
  ⟨.d .z .z .g,.a .b .g .z,.z, .z, .g,87,[172]⟩,⟨.d .z .z .g,.a .b .f .g,.z, .z, .g,86,[147,170]⟩,⟨.d .z .z .g,.d .a .e .c,.z, .a, .d,85,[120,123,147]⟩,⟨.a .z .g .g,.d .z .g .c,.z, .b, .z,62,[98,123,148]⟩
]
noncomputable def db6 : Bx8 := .n8 (.n8 (.n8 (.lf [26,48]) (.lf [16,67,89]) (.lf [49,70]) (.lf [66,69]) (.lf [10,35,56]) (.lf [69,90,93]) (.lf [8,33,56]) (.lf [147,170])) (.n8 (.lf [30,127,152]) (.lf [10,33,152]) (.lf [17,38,41]) (.lf [10,33,176]) (.lf [120,123,147]) (.lf [10,33,80]) (.lf [14,37,182]) (.lf [8,33,176])) (.n8 (.lf [98,123,148]) (.lf [34,59,180]) (.lf [8,33,80]) (.lf [30,55,80]) (.lf [12,37,180]) (.lf [30,55,78]) (.lf [30,55,176]) (.lf [28,53,148])) (.n8 (.lf [54,79,176]) (.lf [57,174]) (.lf [10,33,128]) (.lf [10,33,104]) (.lf [7,29]) (.lf [8,33,152]) (.lf [130,157,180]) (.lf [8,33,128])) (.n8 (.lf [58,83,180]) (.lf [30,174]) (.lf [27,28]) (.lf [82,107,180]) (.lf [8,33,104]) (.lf [106,131,180]) (.lf [77,78,124]) (.lf [126,153,176])) (.n8 (.lf [50,75,172]) (.lf [98,123,172]) (.lf [102,127,176]) (.lf [74,99,172]) (.lf [30,79,104]) (.lf [78,103,176]) (.lf [30,103,128]) (.lf [77,100])) (.n8 (.lf [149,172]) (.lf [28,172]) (.lf [26,50,170]) (.lf [29,151,172]) (.lf [9,174]) (.lf [101,124]) (.lf [30,79,100]) (.lf [73,74,98,120])) (.n8 (.lf [49,73,94]) (.lf [53,54,124]) (.lf [76,101,148]) (.lf [125,148]) (.lf [101,102,148]) (.lf [77,78,148]) (.lf [32,174]) (.lf [52,77,124]))) (.n8 (.n8 (.lf [53,54,148]) (.lf [28,53,100]) (.lf [53,54,100]) (.lf [52,77,148]) (.lf [164,167,191]) (.lf [75,77,170]) (.lf [28,53,124]) (.lf [29,127,148])) (.n8 (.lf [80,174]) (.lf [156,159,183]) (.lf [28,50,170]) (.lf [29,103,124]) (.lf [29,103,126]) (.lf [29,79,100]) (.lf [29,79,102]) (.lf [54,57,174])) (.n8 (.lf [28,170,172]) (.lf [53,103,172]) (.lf [53,127,172]) (.lf [160,163,187]) (.lf [57,58,82,104]) (.lf [28,51,124,149,172]) (.lf [72,97,144]) (.lf [157,158,182])) (.n8 (.lf [61,62,86,108]) (.lf [118,143,166]) (.lf [85,86,110,132]) (.lf [29,79,102,125,174]) (.lf [40,67,89]) (.lf [96,118,143,144]) (.lf [10,35,106,109]) (.lf [38,63,110,113])) (.n8 (.lf [117,118,142,164]) (.lf [81,82,106,128]) (.lf [28,51,52]) (.lf [94,96,120,143]) (.lf [153,154,178]) (.lf [129,130,154,178]) (.lf [94,164,167]) (.lf [38,87,88])) (.n8 (.lf [29,55,78,125,174]) (.lf [94,143,164]) (.lf [149,150,174]) (.lf [120,123,147,171]) (.lf [53,54,78,100]) (.lf [27,98,147,170]) (.lf [98,124,147,148]) (.lf [96,121,168])) (.n8 (.lf [29,52,55,101,148]) (.lf [101,102,126,148]) (.lf [51,53,74,101,148]) (.lf [121,122,146,170]) (.lf [120,145,168]) (.lf [72,98,123,146]) (.lf [96,118,167,168]) (.lf [72,97,98,170])) (.n8 (.lf [52,55,79,101]) (.lf [144,147,171]) (.lf [97,98,122,146,170]) (.lf [148,151,175]) (.lf [145,146,170]) (.lf [97,98,122,144]) (.lf [73,74,98,122,144]) (.lf [30,79,102,127,148]))) (.n8 (.n8 (.lf [152,155,179]) (.lf [28,53,100,125,148]) (.lf [76,79,103,125]) (.lf [51,53,98,125,148]) (.lf [30,55,78,127,148]) (.lf [77,100,125,148]) (.lf [53,54,100,125,148]) (.lf [29,55,78,148,151])) (.n8 (.lf [51,77,98,101]) (.lf [51,53,98,123,148]) (.lf [123,149,170,173]) (.lf [125,126,150,174]) (.lf [0]) (.lf [0]) (.lf [0]) (.lf [0])) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0]) (mk8 1 [0])) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0]) (mk8 2 [0])
theorem ok5 : eqOptBx (runSteps 6 fl0 axBx db5 steps5) db6 = true := by decide +kernel

noncomputable def steps6 : List St := [
  ⟨.d .z .g .b,.d .a .z .c,.z, .c, .a,38,[52,101,148]⟩,⟨.d .a .a .d,.d .a .z .g,.z, .f, .d,63,[29,103,148]⟩,⟨.d .z .b .g,.d .z .f .d,.z, .g, .b,14,[53,103,148]⟩,⟨.d .z .c .a,.d .z .g .b,.z, .c, .a,26,[101,103,148]⟩,⟨.d .z .g .d,.d .z .c .a,.z, .c, .a,51,[101,148]⟩,⟨.a .z .f .c,.d .z .c .a,.z, .c, .a,50,[74,99,148]⟩,
  ⟨.d .z .b .z,.d .z .c .a,.z, .b, .z,49,[74,123,148]⟩,⟨.d .a .a .f,.d .z .f .d,.z, .c, .a,51,[29,79,148]⟩,⟨.d .z .b .g,.d .z .c .a,.z, .f, .d,14,[53,79,148]⟩,⟨.d .a .z .c,.d .z .f .d,.z, .f, .d,26,[77,79,148]⟩,⟨.d .z .g .e,.d .z .f .d,.z, .f, .d,39,[77,148]⟩,⟨.a .z .d .g,.d .z .f .d,.z, .f, .d,38,[50,75,148]⟩,
  ⟨.d .z .b .z,.d .z .f .d,.z, .f, .d,37,[50,123,148]⟩,⟨.d .z .b .b,.a .a .d .e,.z, .g, .b,4,[6,33,80]⟩,⟨.a .z .b .a,.d .z .g .b,.z, .g, .b,16,[6,31,80]⟩,⟨.d .z .b .c,.d .z .g .b,.z, .g, .b,15,[6,55,80]⟩,⟨.d .z .g .b,.a .b .a .a,.z, .g, .b,40,[6,55,78]⟩,⟨.d .z .g .b,.d .z .c .d,.z, .g, .b,3,[29,55,78]⟩,
  ⟨.d .z .g .b,.d .z .c .a,.z, .c, .a,39,[29,55,148]⟩,⟨.d .z .b .g,.d .z .c .a,.z, .b, .g,14,[53,55,148]⟩,⟨.d .a .z .z,.d .z .b .g,.z, .b, .g,27,[53,148]⟩,⟨.d .a .a .e,.a .b .a .z,.z, .c, .a,50,[29,76,79]⟩,⟨.d .z .g .b,.d .z .c .a,.z, .c, .a,39,[29,55,76]⟩,⟨.d .z .c .a,.a .a .g .d,.z, .g, .d,38,[29,52,55]⟩,
  ⟨.d .z .z .f,.a .a .d .e,.z, .g, .e,4,[6,33,56]⟩,⟨.a .z .b .a,.d .z .g .e,.z, .g, .e,16,[6,31,56]⟩,⟨.d .z .g .e,.a .a .g .e,.z, .g, .e,28,[6,31,54]⟩,⟨.d .z .g .e,.d .z .c .d,.z, .g, .e,3,[29,31,54]⟩,⟨.a .z .b .z,.d .z .g .e,.z, .g, .e,15,[29,52,54]⟩,⟨.d .z .g .e,.d .z .g .d,.z, .g, .d,27,[29,52]⟩,
  ⟨.d .a .d .b,.d .z .g .d,.z, .g, .e,14,[51,52]⟩,⟨.d .z .g .e,.d .z .b .g,.z, .b, .g,26,[51,148]⟩,⟨.d .z .f .d,.d .z .b .g,.z, .b, .g,25,[123,148]⟩,⟨.d .z .b .g,.a .b .e .c,.z, .b, .g,74,[123,146]⟩,⟨.d .z .b .g,.d .z .a .d,.z, .a, .d,73,[120,123]⟩,⟨.a .z .f .c,.d .z .f .e,.z, .g, .f,50,[74,99,124]⟩,
  ⟨.d .a .a .f,.d .a .a .c,.a, .z, .z,51,[29,79,124]⟩,⟨.d .a .z .f,.d .a .z .z,.a, .z, .c,14,[53,79,124]⟩,⟨.d .z .g .g,.d .a .z .c,.z, .g, .g,26,[77,79,124]⟩,⟨.d .z .d .f,.d .z .g .g,.z, .d, .f,39,[77,124]⟩,⟨.a .z .d .g,.d .z .d .f,.z, .d, .f,38,[50,75,124]⟩,⟨.d .z .g .f,.d .z .d .f,.z, .d, .f,37,[50,99,124]⟩,
  ⟨.d .z .g .b,.d .a .z .z,.z, .g, .f,39,[29,55,124]⟩,⟨.d .a .z .f,.d .z .g .f,.z, .g, .f,14,[53,55,124]⟩,⟨.d .z .g .a,.d .z .g .f,.z, .g, .a,27,[53,124]⟩,⟨.d .z .g .e,.d .z .g .a,.z, .g, .a,26,[51,124]⟩,⟨.d .z .d .f,.d .z .g .a,.z, .g, .a,25,[99,124]⟩,⟨.d .z .g .a,.a .b .c .g,.z, .g, .a,62,[99,122]⟩,
  ⟨.d .z .g .a,.d .z .a .d,.z, .a, .d,61,[99,120]⟩,⟨.d .z .a .d,.a .b .b .b,.z, .g, .f,60,[96,99]⟩,⟨.a .z .d .g,.d .z .e .g,.z, .g, .g,38,[50,75,100]⟩,⟨.d .z .g .b,.d .a .a .e,.z, .g, .b,39,[29,55,100]⟩,⟨.d .a .z .a,.d .z .g .b,.z, .g, .b,14,[53,55,100]⟩,⟨.d .a .z .b,.d .z .g .b,.z, .g, .b,27,[53,100]⟩,
  ⟨.d .z .g .e,.d .z .g .b,.z, .g, .b,26,[51,100]⟩,⟨.d .z .g .g,.d .z .g .b,.z, .g, .b,25,[75,100]⟩,⟨.d .z .g .b,.a .b .b .c,.z, .g, .b,50,[75,98]⟩,⟨.d .z .g .b,.d .z .g .f,.z, .g, .f,49,[75,96]⟩,⟨.d .z .g .f,.a .b .z .f,.z, .g, .g,48,[72,75]⟩,⟨.d .z .f .f,.a .b .a .z,.z, .f, .f,50,[30,76,79]⟩,
  ⟨.d .z .b .e,.d .z .f .f,.z, .b, .e,39,[30,55,76]⟩,⟨.a .z .c .d,.d .z .b .e,.z, .b, .e,27,[30,53,76]⟩,⟨.d .z .b .e,.a .a .f .z,.z, .b, .e,15,[28,53,76]⟩,⟨.d .z .b .e,.d .z .c .a,.z, .b, .e,14,[53,55,76]⟩,⟨.a .z .c .d,.d .z .b .e,.z, .b, .e,27,[53,76]⟩,⟨.d .z .b .e,.a .b .z .g,.z, .c, .a,38,[51,53,74]⟩,
  ⟨.d .z .g .e,.d .z .c .a,.z, .c, .a,26,[51,74]⟩,⟨.d .z .c .a,.d .z .g .g,.z, .f, .f,37,[51,72]⟩,⟨.d .z .f .f,.a .a .g .b,.z, .g, .e,36,[48,51]⟩,⟨.d .z .d .b,.d .z .g .d,.z, .d, .b,14,[27,52]⟩,⟨.d .z .d .b,.a .a .g .c,.z, .d, .b,26,[27,50]⟩,⟨.d .z .z .z,.d .z .d .b,.z, .z, .z,13,[48,50]⟩,
  ⟨.d .z .z .z,.d .z .g .e,.z, .z, .z,25,[48]⟩,⟨.d .z .c .a,.d .z .g .f,.z, .d, .b,37,[51,96]⟩,⟨.d .z .f .d,.a .b .e .c,.z, .f, .d,74,[50,123,146]⟩,⟨.a .a .a .c,.d .z .f .z,.z, .f, .z,74,[122,147,172]⟩,⟨.d .z .f .z,.d .z .e .a,.z, .e, .a,61,[98,147,172]⟩,⟨.d .z .e .a,.d .z .e .c,.z, .e, .c,49,[74,147,172]⟩,
  ⟨.d .z .e .c,.d .z .e .z,.z, .e, .z,37,[50,147,172]⟩,⟨.d .z .e .z,.a .b .f .g,.z, .e, .z,86,[50,147,170]⟩,⟨.d .z .e .z,.d .a .g .a,.z, .e, .z,85,[50,144,147]⟩,⟨.d .z .f .d,.d .z .e .z,.z, .e, .z,73,[50,123,144]⟩,⟨.d .z .e .z,.a .b .c .f,.z, .f, .z,72,[50,120,123]⟩,⟨.d .z .d .f,.a .b .c .g,.z, .d, .f,62,[50,99,122]⟩,
  ⟨.d .z .d .f,.d .z .f .z,.z, .f, .z,61,[50,99,120]⟩,⟨.d .z .f .z,.a .b .b .b,.z, .f, .d,60,[50,96,99]⟩,⟨.d .z .e .g,.a .b .b .c,.z, .e, .g,50,[75,77,98]⟩,⟨.a .z .d .g,.d .z .e .g,.z, .e, .g,38,[50,75,98]⟩,⟨.d .z .e .g,.d .z .f .d,.z, .f, .d,49,[50,75,96]⟩,⟨.a .z .c .b,.a .z .d .f,.z, .g, .e,36,[49,50,74,96]⟩,
  ⟨.d .z .g .e,.d .z .f .d,.z, .f, .d,37,[49,50,96]⟩,⟨.d .z .f .d,.d .z .d .b,.z, .d, .b,25,[49,96]⟩,⟨.d .z .z .z,.d .z .d .b,.z, .d, .b,24,[96]⟩,⟨.a .z .c .b,.d .z .f .f,.z, .f, .d,25,[49,72]⟩,⟨.d .z .f .d,.d .z .g .z,.z, .f, .d,36,[49,94]⟩,⟨.d .z .z .z,.d .z .f .d,.z, .f, .d,24,[94]⟩,
  ⟨.d .z .f .d,.a .b .c .e,.z, .f, .f,47,[97,118]⟩,⟨.d .z .d .b,.d .z .f .f,.z, .d, .b,48,[118]⟩,⟨.d .z .d .b,.a .b .e .a,.z, .f, .f,59,[121,142]⟩,⟨.d .z .g .b,.d .z .a .d,.z, .a, .d,49,[75,120]⟩,⟨.d .z .c .a,.d .z .a .d,.z, .a, .d,37,[51,120]⟩,⟨.d .z .b .z,.a .b .e .c,.z, .b, .z,74,[74,123,146]⟩,
  ⟨.d .z .e .c,.a .b .f .g,.z, .e, .c,86,[74,147,170]⟩,⟨.d .z .e .c,.d .a .g .a,.z, .e, .c,85,[74,144,147]⟩,⟨.d .z .b .z,.d .z .e .c,.z, .b, .z,73,[74,123,144]⟩,⟨.d .z .b .z,.a .b .c .f,.z, .e, .c,72,[74,120,123]⟩,⟨.d .z .f .e,.a .b .c .g,.z, .f, .e,62,[99,101,122]⟩,⟨.a .z .f .c,.d .z .f .e,.z, .f, .e,50,[74,99,122]⟩,
  ⟨.d .z .f .e,.d .z .e .c,.z, .e, .c,61,[74,99,120]⟩,⟨.d .z .f .g,.d .z .e .c,.z, .e, .c,49,[73,74,120]⟩,⟨.d .z .e .g,.d .z .f .z,.z, .f, .z,49,[50,75,120]⟩,⟨.d .z .e .c,.d .z .f .z,.z, .e, .c,37,[50,73,120]⟩,⟨.a .z .c .b,.d .z .e .c,.z, .e, .c,36,[49,50,120]⟩,⟨.d .z .e .c,.d .z .a .d,.z, .a, .d,25,[49,120]⟩,
  ⟨.d .z .z .z,.d .z .a .d,.z, .a, .d,24,[120]⟩,⟨.d .z .a .d,.d .z .f .f,.z, .a, .d,60,[142]⟩,⟨.d .z .z .g,.d .a .g .a,.z, .z, .g,85,[144,147]⟩,⟨.d .z .b .g,.d .z .z .g,.z, .z, .g,73,[123,144]⟩,⟨.d .z .g .a,.d .z .z .g,.z, .z, .g,61,[99,144]⟩,⟨.d .z .g .b,.d .z .z .g,.z, .z, .g,49,[75,144]⟩,
  ⟨.d .z .c .a,.d .z .z .g,.z, .z, .g,37,[51,144]⟩,⟨.d .z .f .e,.d .z .b .z,.z, .b, .z,61,[74,99,144]⟩,⟨.d .z .e .a,.a .b .f .g,.z, .b, .g,86,[98,147,170]⟩,⟨.d .z .b .g,.d .a .g .a,.z, .b, .g,85,[98,144,147]⟩,⟨.d .z .g .c,.a .b .e .c,.z, .c, .a,74,[123,125,146]⟩,⟨.a .z .g .g,.d .z .c .a,.z, .c, .a,62,[98,123,146]⟩,
  ⟨.d .z .c .a,.d .z .b .g,.z, .b, .g,73,[98,123,144]⟩,⟨.d .a .g .e,.d .z .b .g,.z, .b, .g,61,[97,98,144]⟩,⟨.d .z .b .g,.d .z .b .z,.z, .b, .z,49,[74,97,144]⟩,⟨.a .z .d .f,.d .z .b .z,.z, .b, .z,48,[73,74,144]⟩,⟨.d .z .d .f,.d .z .e .z,.z, .b, .g,61,[50,99,144]⟩,⟨.d .z .e .g,.d .z .b .g,.z, .b, .g,49,[50,75,144]⟩,
  ⟨.d .z .b .z,.d .z .b .g,.z, .b, .z,37,[50,73,144]⟩,⟨.a .z .c .b,.d .z .b .z,.z, .b, .z,36,[49,50,144]⟩,⟨.d .z .b .z,.d .z .z .g,.z, .z, .g,25,[49,144]⟩,⟨.d .z .z .z,.d .z .z .g,.z, .z, .g,24,[144]⟩,⟨.d .z .z .g,.a .b .f .e,.z, .z, .g,72,[143,166]⟩,⟨.d .a .a .b,.d .a .d .b,.z, .b, .z,25,[28,52,170]⟩,
  ⟨.d .z .b .z,.d .z .g .d,.z, .b, .z,14,[52,170]⟩,⟨.d .z .f .b,.a .a .g .c,.z, .b, .g,13,[50,53,170]⟩,⟨.a .b .z .g,.d .a .z .e,.z, .c, .a,37,[51,77,170]⟩,⟨.d .z .b .g,.d .z .c .a,.z, .b, .g,25,[53,77,170]⟩,⟨.d .z .b .e,.d .z .b .g,.z, .b, .e,38,[53,170]⟩,⟨.d .z .b .z,.d .z .b .e,.z, .b, .z,26,[170]⟩,
  ⟨.d .z .b .z,.a .b .f .f,.z, .b, .z,85,[168]⟩,⟨.d .z .b .z,.a .c .z .a,.z, .b, .z,84,[167,190]⟩,⟨.d .z .b .z,.d .a .z .d,.z, .b, .e,95,[164,167]⟩,⟨.d .z .z .g,.d .z .b .e,.z, .b, .e,83,[143,164]⟩,⟨.d .z .b .e,.a .b .e .z,.z, .b, .g,82,[140,143]⟩,⟨.d .z .a .d,.d .z .b .g,.z, .b, .g,71,[140]⟩,
  ⟨.d .z .b .g,.a .b .c .d,.z, .c, .a,70,[116,119]⟩,⟨.d .z .d .b,.d .z .c .a,.z, .c, .a,59,[116]⟩,⟨.d .z .c .a,.a .b .b .z,.z, .d, .b,58,[92,95]⟩,⟨.d .z .f .d,.d .z .d .b,.z, .d, .b,47,[92]⟩,⟨.d .z .d .b,.a .b .z .d,.z, .d, .f,46,[68,71]⟩,⟨.d .z .z .z,.d .z .z .b,.z, .z, .z,24,[70]⟩,
  ⟨.d .z .z .z,.d .z .d .f,.z, .z, .z,35,[68]⟩,⟨.d .z .z .z,.d .z .z .e,.z, .z, .b,34,[90,93]⟩,⟨.d .z .d .b,.d .z .z .b,.z, .z, .b,46,[90]⟩,⟨.d .z .c .a,.a .b .c .c,.z, .z, .e,58,[91,114]⟩,⟨.d .z .a .d,.d .z .b .e,.z, .b, .e,71,[164]⟩,⟨.d .z .b .e,.a .b .f .c,.z, .b, .e,82,[139,162]⟩,
  ⟨.d .z .b .z,.a .c .z .z,.z, .b, .z,95,[167,188]⟩,⟨.d .z .z .g,.d .z .b .z,.z, .z, .g,83,[143,188]⟩,⟨.d .z .a .d,.d .z .z .g,.z, .z, .g,71,[188]⟩,⟨.d .z .z .g,.a .b .g .g,.z, .z, .g,94,[163,186]⟩,⟨.d .z .z .g,.d .a .b .c,.z, .a, .d,93,[160,163]⟩,⟨.d .z .b .e,.d .z .a .d,.z, .a, .d,81,[139,160]⟩,
  ⟨.d .z .a .d,.a .b .d .f,.z, .b, .z,80,[136,139]⟩,⟨.d .z .b .g,.a .b .d .g,.z, .b, .g,70,[115,138]⟩,⟨.d .z .b .g,.d .z .b .z,.z, .b, .z,69,[115,136]⟩,⟨.d .z .b .z,.a .b .c .b,.z, .c, .a,68,[112,115]⟩,⟨.d .z .z .e,.d .z .c .a,.z, .c, .a,57,[91,112]⟩,⟨.d .z .c .a,.a .b .a .f,.z, .d, .b,56,[88,91]⟩,
  ⟨.d .z .z .b,.d .z .d .b,.z, .d, .b,45,[88]⟩,⟨.d .z .d .b,.d .a .c .d,.z, .d, .f,44,[40,67]⟩,⟨.d .z .z .z,.d .z .z .c,.z, .z, .z,34,[66]⟩,⟨.d .z .z .z,.d .z .d .f,.z, .z, .c,33,[40]⟩,⟨.d .z .d .b,.d .z .z .a,.z, .z, .a,44,[16,67]⟩,⟨.d .z .z .z,.d .z .z .a,.z, .z, .a,33,[16]⟩,
  ⟨.d .z .z .a,.d .z .a .b,.z, .a, .b,8,[38,41]⟩,⟨.d .z .z .c,.d .z .a .b,.z, .a, .b,20,[38]⟩,⟨.d .z .b .g,.d .z .a .d,.z, .a, .d,69,[115,160]⟩,⟨.d .z .z .e,.d .z .a .d,.z, .a, .d,57,[91,160]⟩,⟨.d .z .z .b,.d .z .a .d,.z, .a, .d,45,[160]⟩,⟨.d .z .a .d,.a .b .f .a,.z, .a, .d,80,[135,158]⟩,
  ⟨.d .z .z .g,.a .b .g .f,.z, .z, .g,93,[163,184]⟩,⟨.d .z .b .e,.d .z .z .g,.z, .z, .g,81,[139,184]⟩,⟨.d .z .b .g,.d .z .z .g,.z, .z, .g,69,[115,184]⟩,⟨.d .z .z .e,.d .z .z .g,.z, .z, .g,57,[91,184]⟩,⟨.d .z .z .b,.d .z .z .g,.z, .z, .g,45,[184]⟩,⟨.d .z .z .g,.a .b .g .e,.z, .z, .g,92,[159,182]⟩,
  ⟨.d .z .z .g,.d .a .a .a,.z, .b, .e,91,[156,159]⟩,⟨.d .z .a .d,.d .z .b .e,.z, .b, .e,79,[135,156]⟩,⟨.d .z .z .e,.d .z .b .z,.z, .z, .e,57,[91,136]⟩,⟨.d .z .z .b,.d .z .z .e,.z, .z, .e,45,[136]⟩,⟨.d .z .z .e,.a .b .d .e,.z, .z, .e,68,[111,134]⟩,⟨.d .z .z .e,.d .z .b .e,.z, .b, .z,67,[111,156]⟩,
  ⟨.d .z .z .b,.d .z .c .a,.z, .z, .b,45,[112]⟩,⟨.d .z .z .b,.a .b .c .a,.z, .z, .b,56,[87,110]⟩,⟨.d .z .z .b,.d .z .b .z,.z, .b, .z,55,[87,156]⟩,⟨.d .z .d .b,.a .b .a .e,.z, .b, .g,44,[63,86]⟩,⟨.d .z .b .g,.d .z .b .z,.z, .b, .z,43,[63,156]⟩,⟨.d .z .d .b,.a .b .z .b,.z, .c, .a,44,[64,67]⟩,
  ⟨.d .z .z .z,.d .z .c .a,.z, .z, .z,33,[64]⟩,⟨.d .z .z .z,.a .b .z .a,.z, .z, .z,32,[39,62]⟩,⟨.d .z .z .z,.d .z .b .z,.z, .b, .z,31,[39,156]⟩,⟨.d .z .a .b,.d .z .b .z,.z, .b, .z,19,[156]⟩,⟨.d .z .b .z,.a .b .e .g,.z, .b, .z,78,[131,154]⟩,⟨.a .a .c .a,.a .a .a .e,.z, .c, .a,75,[126,152,175,176]⟩,
  ⟨.d .z .c .a,.d .z .d .g,.z, .c, .a,76,[126,175,176]⟩,⟨.d .z .c .a,.d .z .e .b,.z, .c, .a,63,[102,175,176]⟩,⟨.d .z .c .a,.d .z .e .e,.z, .c, .a,51,[78,175,176]⟩,⟨.d .z .c .a,.d .z .c .z,.z, .c, .z,39,[54,175,176]⟩,⟨.d .z .c .z,.d .z .b .f,.z, .b, .f,27,[30,175,176]⟩,⟨.d .z .d .a,.d .z .b .f,.z, .b, .f,87,[30,176]⟩,
  ⟨.a .z .b .a,.a .z .z .e,.z, .c, .z,3,[8,31,32]⟩,⟨.d .z .c .z,.d .z .a .g,.z, .a, .g,16,[8,31,176]⟩,⟨.d .z .b .f,.d .z .a .g,.z, .a, .g,15,[8,176]⟩,⟨.a .z .z .f,.d .z .a .c,.z, .a, .c,16,[9,10,176]⟩,⟨.d .z .a .g,.d .z .a .c,.z, .a, .c,4,[10,176]⟩,⟨.d .z .a .c,.a .a .c .b,.z, .a, .c,88,[10,178]⟩,
  ⟨.d .z .a .c,.a .z .z .g,.z, .a, .c,5,[12,178]⟩,⟨.a .a .c .c,.a .a .a .g,.z, .a, .g,77,[130,156,179,180]⟩,⟨.d .z .a .g,.d .z .c .f,.z, .a, .g,78,[130,179,180]⟩,⟨.d .z .a .g,.d .z .d .e,.z, .a, .g,65,[106,179,180]⟩,⟨.d .z .a .g,.d .z .d .c,.z, .a, .g,53,[82,179,180]⟩,⟨.d .z .a .g,.d .z .d .z,.z, .a, .g,41,[58,179,180]⟩,
  ⟨.d .z .a .g,.d .z .b .a,.z, .a, .g,29,[34,179,180]⟩,⟨.a .z .b .c,.a .z .z .g,.z, .b, .a,5,[12,35,36]⟩,⟨.d .z .b .a,.d .z .b .d,.z, .b, .a,18,[12,35,180]⟩,⟨.d .z .a .g,.d .z .b .a,.z, .a, .g,17,[12,179,180]⟩,⟨.d .z .a .c,.d .z .a .g,.z, .a, .c,89,[12,180]⟩,⟨.a .z .a .z,.d .z .a .f,.z, .a, .f,18,[13,14,182]⟩,
  ⟨.d .z .a .f,.a .b .g .d,.z, .a, .f,91,[13,14,180]⟩,⟨.d .z .a .c,.d .z .a .f,.z, .a, .c,6,[14,180]⟩,⟨.d .z .a .c,.a .a .c .d,.z, .a, .c,90,[14,182]⟩,⟨.d .z .a .c,.a .a .f .e,.z, .a, .c,7,[38,41,182]⟩,⟨.d .z .z .c,.d .z .a .c,.z, .z, .c,20,[38,182]⟩,⟨.d .z .z .c,.d .z .z .z,.z, .z, .c,19,[62,182]⟩,
  ⟨.d .z .a .d,.d .z .z .g,.z, .z, .g,79,[135,182]⟩,⟨.d .z .z .e,.d .z .z .g,.z, .z, .g,67,[111,182]⟩,⟨.d .z .z .b,.d .z .z .g,.z, .z, .g,55,[87,182]⟩,⟨.d .z .b .g,.d .z .z .g,.z, .z, .g,43,[63,182]⟩,⟨.d .z .z .c,.d .z .z .g,.z, .z, .c,31,[182]⟩,⟨.d .z .z .c,.a .b .g .d,.z, .z, .c,91,[180]⟩,
  ⟨.d .z .z .c,.a .b .g .c,.z, .z, .c,90,[155,178]⟩,⟨.d .z .z .c,.d .b .z .z,.z, .z, .c,89,[152,155]⟩,⟨.d .z .b .z,.d .z .z .c,.z, .z, .c,77,[131,152]⟩,⟨.d .z .z .c,.a .b .d .b,.z, .z, .g,76,[128,131]⟩,⟨.d .z .b .e,.a .b .d .d,.z, .a, .c,78,[132,135]⟩,⟨.d .z .z .e,.d .z .a .c,.z, .z, .e,67,[111,132]⟩,
  ⟨.d .z .z .b,.d .z .z .e,.z, .a, .c,55,[87,132]⟩,⟨.d .z .b .g,.d .z .a .c,.z, .a, .c,43,[63,132]⟩,⟨.d .z .z .z,.d .z .a .c,.z, .a, .c,31,[39,132]⟩,⟨.d .z .a .b,.d .z .a .c,.z, .a, .c,19,[132]⟩,⟨.d .z .a .c,.a .b .d .c,.z, .a, .c,66,[107,130]⟩,⟨.d .z .a .c,.d .z .z .g,.z, .z, .g,65,[107,128]⟩,
  ⟨.d .z .z .e,.a .b .c .z,.z, .z, .e,66,[108,111]⟩,⟨.d .z .z .b,.d .z .z .e,.z, .z, .b,55,[87,108]⟩,⟨.d .z .b .g,.d .z .z .b,.z, .z, .e,43,[63,108]⟩,⟨.d .z .z .z,.d .z .z .e,.z, .z, .e,31,[39,108]⟩,⟨.d .z .a .b,.d .z .z .e,.z, .z, .e,19,[108]⟩,⟨.d .z .z .e,.a .b .b .g,.z, .z, .e,54,[83,106]⟩,
  ⟨.d .z .z .e,.d .z .z .g,.z, .a, .d,53,[83,128]⟩,⟨.d .z .z .b,.a .b .a .d,.z, .z, .b,54,[84,87]⟩,⟨.d .z .b .g,.d .z .z .b,.z, .z, .b,43,[63,84]⟩,⟨.d .z .z .z,.d .z .z .b,.z, .a, .f,31,[39,84]⟩,⟨.d .z .a .b,.d .z .a .f,.z, .a, .f,19,[84]⟩,⟨.d .z .a .f,.a .b .a .c,.z, .a, .f,42,[59,82]⟩,
  ⟨.d .z .a .f,.d .z .a .d,.z, .a, .d,41,[59,128]⟩,⟨.d .z .z .b,.a .b .z .z,.z, .z, .b,42,[60,63]⟩,⟨.d .z .z .z,.d .z .z .b,.z, .z, .z,31,[39,60]⟩,⟨.d .z .a .b,.d .z .z .z,.z, .z, .b,19,[60]⟩,⟨.d .z .z .b,.a .a .g .g,.z, .z, .b,30,[35,58]⟩,⟨.d .z .z .b,.d .z .a .d,.z, .a, .d,29,[35,128]⟩,
  ⟨.d .z .z .z,.a .a .f .d,.z, .z, .z,30,[36,39]⟩,⟨.d .z .a .b,.d .z .z .z,.z, .z, .z,19,[36]⟩,⟨.d .z .z .z,.a .a .f .c,.z, .a, .b,18,[11,34]⟩,⟨.d .z .a .b,.d .z .a .d,.z, .a, .d,17,[11,128]⟩,⟨.a .z .z .f,.d .z .c .b,.z, .a, .g,16,[9,10,128]⟩,⟨.d .z .a .g,.d .z .a .d,.z, .a, .d,5,[9,128]⟩,
  ⟨.d .z .c .z,.d .z .c .g,.z, .a, .g,16,[8,31,128]⟩,⟨.d .z .e .f,.d .z .a .g,.z, .a, .g,15,[8,103,128]⟩,⟨.d .z .a .g,.d .z .a .d,.z, .a, .d,4,[103,128]⟩,⟨.d .z .a .d,.a .b .d .a,.z, .a, .d,64,[103,126]⟩,⟨.d .z .a .c,.d .z .z .c,.z, .z, .c,65,[107,152]⟩,⟨.d .z .z .e,.d .z .z .c,.z, .z, .c,53,[83,152]⟩,
  ⟨.d .z .a .f,.d .z .z .c,.z, .z, .c,41,[59,152]⟩,⟨.d .z .z .b,.d .z .z .c,.z, .z, .c,29,[35,152]⟩,⟨.d .z .a .b,.d .z .z .c,.z, .z, .c,17,[11,152]⟩,⟨.a .z .z .f,.d .z .a .a,.z, .a, .a,16,[9,10,152]⟩,⟨.d .z .a .a,.d .z .z .c,.z, .z, .c,5,[9,152]⟩,⟨.d .z .c .z,.d .z .c .e,.z, .a, .a,16,[8,31,152]⟩,
  ⟨.d .z .a .z,.d .z .a .a,.z, .a, .z,15,[8,127,152]⟩,⟨.d .z .a .z,.d .z .z .c,.z, .z, .c,4,[127,152]⟩,⟨.d .z .z .c,.a .b .e .e,.z, .z, .c,76,[127,150]⟩,⟨.d .z .f .a,.d .z .f .c,.z, .a, .z,14,[151,172]⟩,⟨.a .b .e .d,.a .b .d .z,.z, .a, .a,74,[124,127,151,173]⟩,⟨.d .z .a .z,.d .z .a .a,.z, .a, .z,86,[124,127,151]⟩,
  ⟨.d .z .z .c,.d .z .a .z,.z, .z, .c,75,[124,127]⟩,⟨.d .z .a .d,.d .z .z .c,.z, .z, .c,63,[103,124]⟩,⟨.d .z .z .c,.a .b .b .d,.z, .z, .c,62,[100,103]⟩,⟨.d .z .z .g,.a .b .b .f,.z, .z, .g,64,[104,107]⟩,⟨.d .z .z .e,.d .z .z .g,.z, .z, .e,53,[83,104]⟩,⟨.d .z .a .f,.d .z .z .e,.z, .z, .g,41,[59,104]⟩,
  ⟨.d .z .z .b,.d .z .z .g,.z, .z, .g,29,[35,104]⟩,⟨.d .z .a .b,.d .z .z .g,.z, .z, .g,17,[11,104]⟩,⟨.a .z .z .f,.d .z .c .c,.z, .a, .z,16,[9,10,104]⟩,⟨.d .z .a .z,.d .z .z .g,.z, .z, .g,5,[9,104]⟩,⟨.d .z .c .z,.d .z .d .d,.z, .a, .z,16,[8,31,104]⟩,⟨.d .z .e .d,.d .z .a .z,.z, .a, .z,15,[8,79,104]⟩,
  ⟨.d .z .a .z,.d .z .z .g,.z, .z, .g,4,[79,104]⟩,⟨.d .z .z .g,.a .b .b .e,.z, .z, .g,52,[79,102]⟩,⟨.d .z .z .g,.d .z .z .c,.z, .z, .c,51,[79,100]⟩,⟨.d .z .z .c,.a .b .a .z,.z, .z, .c,50,[76,79]⟩,⟨.d .z .z .e,.a .b .a .b,.z, .z, .e,52,[80,83]⟩,⟨.d .z .a .f,.d .z .z .e,.z, .z, .e,41,[59,80]⟩,
  ⟨.d .z .z .b,.d .z .z .e,.z, .z, .g,29,[35,80]⟩,⟨.d .z .a .b,.d .z .z .g,.z, .z, .g,17,[11,80]⟩,⟨.a .z .z .f,.d .z .a .e,.z, .a, .z,16,[9,10,80]⟩,⟨.d .z .a .z,.d .z .z .g,.z, .z, .g,5,[9,80]⟩,⟨.d .z .c .z,.d .z .b .b,.z, .a, .z,16,[8,31,80]⟩,⟨.d .z .b .c,.d .z .a .z,.z, .a, .z,15,[8,55,80]⟩,
  ⟨.d .z .a .z,.d .z .z .g,.z, .z, .g,4,[55,80]⟩,⟨.d .z .z .g,.a .b .a .a,.z, .z, .g,40,[55,78]⟩,⟨.d .z .z .g,.d .z .z .c,.z, .z, .c,39,[55,76]⟩,⟨.d .z .z .c,.a .a .g .d,.z, .z, .c,38,[52,55]⟩,⟨.d .z .z .e,.a .a .g .f,.z, .z, .e,40,[56,59]⟩,⟨.d .z .z .b,.d .z .z .e,.z, .z, .b,29,[35,56]⟩,
  ⟨.d .z .a .b,.d .z .z .b,.z, .z, .e,17,[11,56]⟩,⟨.a .z .z .f,.a .z .b .b,.z, .z, .g,16,[9,10,34,56]⟩,⟨.d .z .z .g,.d .z .z .d,.z, .z, .d,17,[9,10,56]⟩,⟨.d .z .z .d,.d .z .z .e,.z, .z, .d,5,[9,56]⟩,⟨.d .z .c .z,.d .z .z .f,.z, .z, .e,16,[8,31,56]⟩,⟨.d .z .z .e,.d .z .z .d,.z, .z, .d,4,[31,56]⟩,
  ⟨.d .z .z .d,.a .a .g .e,.z, .z, .d,28,[31,54]⟩,⟨.d .z .z .d,.d .z .z .c,.z, .z, .c,27,[31,52]⟩,⟨.a .a .f .z,.d .z .c .d,.z, .z, .d,14,[7,31,53]⟩,⟨.d .z .z .c,.d .z .z .d,.z, .z, .c,26,[7,31]⟩,⟨.a .a .f .a,.d .z .z .c,.z, .z, .c,15,[7,33]⟩,⟨.d .z .z .b,.a .a .f .b,.z, .z, .b,28,[32,35]⟩,
  ⟨.d .z .a .b,.d .z .z .b,.z, .z, .b,17,[11,32]⟩,⟨.a .z .z .f,.d .z .z .b,.z, .z, .d,5,[9,32]⟩,⟨.a .z .z .e,.d .z .z .d,.z, .z, .d,4,[7,32]⟩,⟨.d .z .z .d,.d .z .z .c,.z, .z, .c,16,[7]⟩,⟨.a .a .d .e,.d .z .z .c,.z, .z, .c,3,[9]⟩,⟨.d .z .z .b,.a .a .d .f,.z, .z, .b,16,[8,11]⟩,
  ⟨.d .z .z .b,.d .z .z .c,.z, .z, .b,4,[11]⟩,⟨.a .a .d .g,.d .z .z .b,.z, .z, .b,5,[13]⟩,⟨.d .z .z .a,.a .a .e .a,.z, .z, .a,8,[14]⟩,⟨.d .z .z .a,.a .a .e .z,.z, .z, .a,7,[12,37]⟩,⟨.d .z .z .a,.d .z .z .b,.z, .z, .a,6,[37]⟩,⟨.d .z .z .z,.d .z .z .a,.z, .z, .z,18,[]⟩
]
theorem ok6 : chkFinal 6 fl0 .z .z .z axBx db6 steps6 = true := by decide +kernel

theorem main_der {R : Finset (Nat × Bool) → Prop}
    (hF : ∀ D ∈ (clsN (ringN 8 12) 0 1).map fin, R D)
    (hRes : ∀ (C1 C2 : Finset (Nat × Bool)) (x : Nat), R C1 → R C2 → (x, true) ∈ C1 → (x, false) ∈ C2 →
      (¬ ∃ y : Nat, (y, true) ∈ C1.erase (x, true) ∪ C2.erase (x, false) ∧
        (y, false) ∈ C1.erase (x, true) ∪ C2.erase (x, false)) →
      (C1.erase (x, true) ∪ C2.erase (x, false)).card ≤ 6 →
      R (C1.erase (x, true) ∪ C2.erase (x, false))) : R ∅ := by
  have hax : Bx8Leaf R 3 axBx := chkAx8_sound 8 12 0 1 hF 3 axBx 0 64 ax_ok
  have hs : R (fin [0]) := axAt_sound 8 12 0 1 hF 0
  have hdb0 : Bx8Leaf R 3 db0 := mk8_inv 3 [0] hs
  have hdb1 : Bx8Leaf R 3 db1 := runSteps_inv hRes hax steps0 db0 db1 hdb0 (eqOptBx_eq _ _ ok0)
  have hdb2 : Bx8Leaf R 3 db2 := runSteps_inv hRes hax steps1 db1 db2 hdb1 (eqOptBx_eq _ _ ok1)
  have hdb3 : Bx8Leaf R 3 db3 := runSteps_inv hRes hax steps2 db2 db3 hdb2 (eqOptBx_eq _ _ ok2)
  have hdb4 : Bx8Leaf R 3 db4 := runSteps_inv hRes hax steps3 db3 db4 hdb3 (eqOptBx_eq _ _ ok3)
  have hdb5 : Bx8Leaf R 3 db5 := runSteps_inv hRes hax steps4 db4 db5 hdb4 (eqOptBx_eq _ _ ok4)
  have hdb6 : Bx8Leaf R 3 db6 := runSteps_inv hRes hax steps5 db5 db6 hdb5 (eqOptBx_eq _ _ ok5)
  exact chkFinal_sound hRes hax hdb6 ok6

end PEqualNP.Outside.L_lib_28590

theorem PEqualNP.Outside.L_lib_28590 : (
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
¬ Der (Cls (Ring 8 12) 0 1) 6 ∅)
) := by
  intro hNot
  apply hNot
  intro R hF hRes
  have hF' : ∀ D ∈ (PEqualNP.Outside.L_lib_28590.clsN (PEqualNP.Outside.L_lib_28590.ringN 8 12) 0 1).map PEqualNP.Outside.L_lib_28590.fin, R D := by
    rw [PEqualNP.Outside.L_lib_28590.clsN_eq]; exact hF
  exact PEqualNP.Outside.L_lib_28590.main_der hF' hRes
