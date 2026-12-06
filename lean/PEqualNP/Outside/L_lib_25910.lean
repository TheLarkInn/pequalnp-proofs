import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25910

abbrev Row := Fin 29
abbrev Col := Fin 3
abbrev Slot := Row × Col
abbrev Link := Slot × Slot × ℕ

def target : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [2, 8, 12], [0, 14, 16], [4, 12, 18], [2, 20, 22],
   [2, 24, 26], [4, 28, 30], [10, 22, 32], [10, 26, 18], [6, 14, 34], [6, 36, 38],
   [10, 40, 30], [42, 30, 34], [42, 14, 38], [42, 36, 24], [18, 44, 34], [18, 30, 38],
   [18, 14, 24], [16, 24, 10], [44, 30, 24], [22, 12, 30], [38, 20, 12], [38, 34, 10],
   [22, 40, 6], [30, 32, 8], [26, 40, 36], [12, 28, 32], [34, 24, 22]]

def litAt (F : List (List ℕ)) (c p : ℕ) := (F.getD c []).getD p 0
def varAt (F : List (List ℕ)) (c p : ℕ) := litAt F c p / 2
def tag (s : Slot) := varAt target s.1 s.2
def value (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)
def good (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p < (F.getD c []).length ∧ ∃ q, q < (F.getD c []).length ∧
    value A (litAt F c p) ≠ value A (litAt F c q)

def img (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
def adjusted (f : ℕ → ℕ) (B : ℕ → Bool) (v : ℕ) := B v != (f v % 2 == 1)

theorem widths : ∀ r : Row, (target.getD r []).length = 3 := by decide +kernel
theorem evenLits : ∀ (r : Row) (p : Col), litAt target r p % 2 = 0 := by decide +kernel

section
variable {C : List ℕ} {f : ℕ → ℕ} {r : Row}

theorem width (hm : C.map (img f) = target.getD r []) : C.length = 3 := by
  simpa only [List.length_map, widths] using congrArg List.length hm

theorem mapped (hm : C.map (img f) = target.getD r []) (p : Col) :
    f (C.getD p 0 / 2) / 2 = tag (r,p) ∧ f (C.getD p 0 / 2) % 2 = C.getD p 0 % 2 := by
  have hp : (p : ℕ) < C.length := by rw [width hm]; exact p.isLt
  have hpm : (p : ℕ) < (C.map (img f)).length := by simpa only [List.length_map] using hp
  have h : img f (C.getD p 0) = litAt target r p := by
    calc
      img f (C.getD p 0) = (C.map (img f)).getD p 0 := by
        rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hpm, List.getElem_map]
      _ = _ := congrArg (fun D : List ℕ => D.getD p 0) hm
  have he := evenLits r p
  change f (C.getD p 0 / 2) / 2 = litAt target r p / 2 ∧ _
  unfold img at h
  omega

theorem evalAdjusted (hm : C.map (img f) = target.getD r []) (B : ℕ → Bool) (p : Col) :
    value (adjusted f B) (C.getD p 0) = B (C.getD p 0 / 2) := by
  simp only [value, adjusted, (mapped hm p).2]
  cases B (C.getD p 0 / 2) <;> cases (C.getD p 0 % 2 == 1) <;> rfl

theorem liftRow {F : List (List ℕ)} {c : ℕ} (hm : (F.getD c []).map (img f) = target.getD r [])
    (B : ℕ → Bool) (h : ∃ p q : Col, B (varAt F c p) ≠ B (varAt F c q)) :
    good F (adjusted f B) c := by
  obtain ⟨p,q,hpq⟩ := h
  refine ⟨p, by rw [width hm]; exact p.isLt, q, by rw [width hm]; exact q.isLt, ?_⟩
  simpa only [varAt, litAt, evalAdjusted hm] using hpq

end

def repairs : List ℕ :=
  [454544, 1026438, 6572786, 7934062, 1774414, 1781972, 6573748, 1774410,
   1492882, 1806666, 446698, 5089678, 1495266, 5837038, 7934182, 4827534,
   315626, 1511654, 316138, 7934318, 4509930, 1774350, 445090, 1773798,
   446690, 6572778, 6187414, 1790794, 312042]

theorem deletionCert : ∀ c r : Row, r ≠ c → ∃ p q : Col,
    (repairs.getD c 0).testBit (tag (r,p)) ≠ (repairs.getD c 0).testBit (tag (r,q)) := by
  decide +kernel

def roots : List Slot :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,2),(3,1),(3,2),(4,2),(5,1),(5,2),
   (6,1),(6,2),(7,1),(7,2),(8,2),(10,2),(11,1),(11,2),(12,1),(13,0),(14,2),(16,1),(19,1)]

def links : List Link :=
  [((3, 0), (0, 0), 454545), ((5, 0), (0, 1), 454546), ((6, 0), (5, 0), 766027),
   ((2, 0), (6, 0), 767244), ((7, 0), (0, 2), 454548), ((4, 0), (7, 0), 453809),
   ((10, 0), (1, 0), 1541066), ((11, 0), (1, 0), 5089678), ((24, 2), (10, 0), 3693145),
   ((25, 2), (1, 1), 1542038), ((2, 1), (25, 2), 766989), ((8, 0), (1, 2), 5089702),
   ((12, 0), (1, 2), 1541090), ((23, 2), (12, 0), 5122548), ((9, 0), (23, 2), 6179222),
   ((19, 2), (9, 0), 7934318), ((22, 2), (2, 2), 767053), ((21, 1), (22, 2), 1782933),
   ((4, 1), (21, 1), 453809), ((27, 0), (21, 1), 3364459), ((14, 1), (3, 1), 7934190),
   ((10, 1), (14, 1), 6830197), ((18, 1), (14, 1), 1464049), ((19, 0), (3, 2), 7934318),
   ((9, 2), (4, 2), 454321), ((17, 0), (4, 2), 5032611), ((16, 0), (9, 2), 6179734),
   ((18, 0), (16, 0), 316138), ((22, 1), (5, 1), 6894701), ((8, 1), (5, 2), 6895725),
   ((24, 0), (5, 2), 7944269), ((28, 2), (5, 2), 1784021), ((21, 0), (24, 0), 3756571),
   ((18, 2), (6, 1), 319153), ((28, 1), (18, 2), 8026452), ((15, 2), (28, 1), 5925332),
   ((20, 2), (28, 1), 1985302), ((9, 1), (6, 2), 454321), ((26, 0), (9, 1), 6187414),
   ((27, 1), (7, 1), 3756651), ((12, 2), (7, 2), 3248747), ((13, 1), (7, 2), 3379787),
   ((17, 1), (7, 2), 1806923), ((20, 1), (17, 1), 6403308), ((21, 2), (12, 2), 5155284),
   ((25, 0), (12, 2), 5220758), ((25, 1), (8, 2), 1558418), ((27, 2), (8, 2), 3364441),
   ((16, 2), (10, 2), 8022865), ((28, 0), (10, 2), 3824147), ((13, 2), (16, 2), 6048658),
   ((23, 1), (13, 2), 5968102), ((15, 1), (11, 1), 3561073), ((26, 2), (15, 1), 6187476),
   ((24, 1), (12, 1), 7944269), ((26, 1), (12, 1), 6187476), ((14, 0), (13, 0), 7934182),
   ((15, 0), (14, 0), 3561073), ((17, 2), (14, 2), 978705), ((22, 0), (14, 2), 767049),
   ((23, 0), (17, 2), 2035942), ((20, 0), (16, 1), 4493550)]

def fixedColor (l : Link) (s : Slot) : Option Bool :=
  if s = l.1 then some (!(l.2.2.testBit (tag s)))
  else if s = l.2.1 ∨ tag s ≠ tag l.1 then some (l.2.2.testBit (tag s))
  else none

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem linkCert : ∀ l ∈ links, ∀ r : Row,
    (∃ p : Col, fixedColor l (r,p) = some false) ∧
    (∃ q : Col, fixedColor l (r,q) = some true) := by decide +kernel

def flipped (U : Slot → ℕ) (label : ℕ → ℕ) (l : Link) (v : ℕ) : Bool :=
  if v = U l.1 then !(l.2.2.testBit (label v)) else l.2.2.testBit (label v)

theorem fixed_sound (U : Slot → ℕ) (label : ℕ → ℕ) (hlab : ∀ s, label (U s) = tag s)
    (l : Link) (hne : U l.1 ≠ U l.2.1) (s : Slot) (k : Bool) (h : fixedColor l s = some k) :
    flipped U label l (U s) = k := by
  simp only [flipped, hlab]
  by_cases hsa : s = l.1
  · subst s
    simpa [fixedColor] using h
  · by_cases hu : U s = U l.1
    · have ht : tag s = tag l.1 := (hlab s).symm.trans ((congrArg label hu).trans (hlab l.1))
      have hb : s ≠ l.2.1 := fun e => hne (hu.symm.trans (congrArg U e))
      simp [fixedColor, hsa, hb, ht] at h
    · simp only [ite_eq_right hu]
      by_cases hc : s = l.2.1 ∨ tag s ≠ tag l.1
      · simpa [fixedColor, hsa, hc] using h
      · simp [fixedColor, hsa, hc] at h

def grow (known : List Slot) : List Link → List Slot
  | [] => known
  | l :: ls => grow (if l.2.1 ∈ known then l.1 :: known else known) ls

theorem grow_sound (U : Slot → ℕ) (S : List ℕ) (ls : List Link)
    (he : ∀ l ∈ ls, U l.1 = U l.2.1) (known : List Slot) (hk : ∀ s ∈ known, U s ∈ S) :
    ∀ s ∈ grow known ls, U s ∈ S := by
  induction ls generalizing known with
  | nil => exact hk
  | cons l ls ih =>
    apply ih (fun a ha => he a (List.mem_cons_of_mem _ ha))
    by_cases h : l.2.1 ∈ known
    · simp only [ite_eq_left h, List.mem_cons]
      intro s hs
      rcases hs with rfl | hs
      · rw [he l (by simp)]
        exact hk _ h
      · exact hk _ hs
    · simpa only [ite_eq_right h] using hk

set_option maxRecDepth 4096 in
theorem forestCert : ∀ (r : Row) (p : Col), (r,p) ∈ grow roots links := by decide +kernel

theorem cover (U : Slot → ℕ) (label : ℕ → ℕ) (hlab : ∀ s, label (U s) = tag s)
    (bad : ∀ B : ℕ → Bool, (∀ r : Row, ∃ p q : Col, B (U (r,p)) ≠ B (U (r,q))) → False) :
    ∀ s, U s ∈ roots.map U := by
  have he (l : Link) (hl : l ∈ links) : U l.1 = U l.2.1 := by
    by_contra hn
    apply bad (flipped U label l)
    intro r
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := linkCert l hl r
    refine ⟨p,q,?_⟩
    rw [fixed_sound U label hlab l hn _ false hp, fixed_sound U label hlab l hn _ true hq]
    decide
  intro s
  exact grow_sound U (roots.map U) links he roots
    (fun _ hs => List.mem_map_of_mem hs) s (forestCert s.1 s.2)

theorem noFold (F : List (List ℕ)) (f : ℕ → ℕ)
    (used : ∀ v, v < F.length → ∃ c, c < F.length ∧ ∃ p, p < (F.getD c []).length ∧ varAt F c p = v)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c, c < F.length → good F A c)
    (hm : ∀ c, c < F.length → ∃ d, d < target.length ∧ (F.getD c []).map (img f) = target.getD d [])
    (hsize : F.length ≤ 29) : False := by
  classical
  have matchRow (k : Fin F.length) : ∃ r : Row, (F.getD k []).map (img f) = target.getD r [] := by
    obtain ⟨r,hr,he⟩ := hm k k.isLt
    exact ⟨⟨r,hr⟩,he⟩
  choose g hg using matchRow
  have onto : Function.Surjective g := by
    intro r
    by_contra hn
    let B (x : ℕ) := (repairs.getD r 0).testBit (f x / 2)
    apply bad
    refine ⟨adjusted f B, fun c hc => ?_⟩
    let k : Fin F.length := ⟨c,hc⟩
    apply liftRow (hg k) B
    obtain ⟨p,q,hpq⟩ := deletionCert r (g k) (fun e => hn ⟨k,e⟩)
    refine ⟨p,q,?_⟩
    simpa only [B, varAt, litAt, (mapped (hg k) p).1, (mapped (hg k) q).1] using hpq
  have hcard : 29 ≤ F.length := by simpa using Fintype.card_le_of_surjective g onto
  have heq := Nat.le_antisymm hsize hcard
  let e : Fin F.length ≃ Row := Equiv.ofBijective g
    ((Fintype.bijective_iff_surjective_and_card g).2 ⟨onto, by simpa using heq⟩)
  have hem (k : Fin F.length) : (F.getD k []).map (img f) = target.getD (e k) [] := hg k
  let U (s : Slot) := varAt F (e.symm s.1) s.2
  have hlab (s : Slot) : f (U s) / 2 = tag s := by
    obtain ⟨r,p⟩ := s
    simpa only [U, varAt, litAt, Equiv.apply_symm_apply] using (mapped (hem (e.symm r)) p).1
  have hub (B : ℕ → Bool) (h : ∀ r : Row, ∃ p q : Col, B (U (r,p)) ≠ B (U (r,q))) : False := by
    apply bad
    refine ⟨adjusted f B, fun c hc => ?_⟩
    let k : Fin F.length := ⟨c,hc⟩
    apply liftRow (hem k)
    simpa only [U, Equiv.symm_apply_apply] using h (e k)
  have hcvr := cover U (fun v => f v / 2) hlab hub
  have sub : Finset.range F.length ⊆ (roots.map U).toFinset := by
    intro v hv
    obtain ⟨c,hc,p,hp,he⟩ := used v (Finset.mem_range.mp hv)
    let k : Fin F.length := ⟨c,hc⟩
    let j : Col := ⟨p, by simpa only [width (hem k)] using (show p < (F.getD k []).length from hp)⟩
    have huv : U (e k,j) = v := by simpa only [U, Equiv.symm_apply_apply] using he
    exact List.mem_toFinset.mpr (huv ▸ hcvr (e k,j))
  have hle := (Finset.card_le_card sub).trans (roots.map U).toFinset_card_le
  rw [Finset.card_range, List.length_map] at hle
  change F.length ≤ 25 at hle
  omega

end PEqualNP.Outside.L_lib_25910

theorem PEqualNP.Outside.L_lib_25910 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [2, 8, 12], [0, 14, 16], [4, 12, 18], [2, 20, 22], [2, 24, 26], [4, 28, 30], [10, 22, 32], [10, 26, 18], [6, 14, 34], [6, 36, 38], [10, 40, 30], [42, 30, 34], [42, 14, 38], [42, 36, 24], [18, 44, 34], [18, 30, 38], [18, 14, 24], [16, 24, 10], [44, 30, 24], [22, 12, 30], [38, 20, 12], [38, 34, 10], [22, 40, 6], [30, 32, 8], [26, 40, 36], [12, 28, 32], [34, 24, 22]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 29) := by
  intro h
  obtain ⟨F, f, ⟨⟨_, hu⟩, hb, _, hm⟩, hn⟩ := h PEqualNP.Outside.L_lib_25910.target rfl
  exact PEqualNP.Outside.L_lib_25910.noFold F f hu hb hm hn
