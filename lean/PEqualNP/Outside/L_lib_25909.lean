import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25909

private def target : List (List ℕ) :=
  [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [0, 24, 20], [2, 26, 22],
   [4, 28, 12], [0, 18, 26], [4, 22, 24], [8, 14, 22], [10, 16, 18], [6, 30, 32],
   [10, 34, 24], [10, 22, 36], [10, 38, 30], [10, 40, 0], [16, 34, 36], [14, 20, 28],
   [16, 22, 30], [26, 20, 4], [24, 36, 8], [28, 34, 0], [28, 38, 6], [30, 36, 20],
   [28, 40, 18], [34, 22, 6], [20, 32, 16]]

private abbrev Port := Fin 27 × Fin 3

private def lit (F : List (List ℕ)) (c p : ℕ) := (F.getD c []).getD p 0

private def var (z : Port) := lit target z.1 z.2 / 2

private def repair (k : Fin 27) : ℕ :=
  ([1780848, 2077378, 181814, 1372556, 2073236, 1780850, 181878, 181558, 189554,
    29994, 291754, 1553098, 258722, 1815250, 689846, 324490, 1979276, 30122,
    2044618, 189748, 2077394, 1848204, 165558, 1480394, 1373068, 62770, 1487562]
    : List ℕ).getD k.val 0

private theorem repairs : ∀ k c : Fin 27, c ≠ k → ∃ p q : Fin 3,
    (repair k).testBit (var (c,p)) ≠ (repair k).testBit (var (c,q)) := by decide +kernel

private def port (i : ℕ) : Port :=
  (⟨i / 3 % 27, Nat.mod_lt _ (by decide)⟩, ⟨i % 3, Nat.mod_lt _ (by decide)⟩)

private def edge (z : Port) : ℕ × ℕ :=
  ([(0,0), (1,0), (59,1780848), (3,0), (4,0), (39,1111354), (6,0), (51,181814),
    (31,181814), (9,0), (52,61866), (11,0), (0,2065046), (38,246454), (52,246454),
    (1,32042), (23,32042), (25,191602), (24,181878), (66,181878), (6,181878), (12,23850),
    (9,183410), (23,0), (59,189746), (11,181874), (38,181874), (4,29994), (51,29994),
    (17,29994), (30,0), (31,0), (9,62378), (3,2069134), (56,381614), (35,0), (39,1218222),
    (37,0), (38,0), (39,0), (11,1738326), (41,0), (39,1738358), (43,0), (56,755318),
    (30,316302), (46,0), (0,316302), (54,1967966), (49,0), (41,1479566), (51,0), (52,0),
    (66,181942), (31,348846), (11,722550), (56,0), (23,189750), (58,0), (59,0),
    (38,165550), (41,2069142), (4,165550), (63,0), (49,1348494), (0,1348494), (66,0),
    (43,165494), (3,165494), (56,427694), (41,1476190), (14,2066070), (63,1364878),
    (46,1364878), (9,1373066), (37,62770), (76,0), (3,62770), (71,1479310), (35,316078),
    (31,316078)] : List (ℕ × ℕ)).getD (3 * z.1.val + z.2.val) (0,0)

private def parent (s : Port) := port (edge s).1

private def certain (s z : Port) : Option Bool :=
  let b := (edge s).2.testBit (var z)
  if z = s then some (!b)
  else if z = parent s ∨ var z ≠ var s then some b else none

set_option maxRecDepth 8192 in
private theorem forced : ∀ s : Port, s ≠ parent s → ∀ c : Fin 27,
    (∃ p : Fin 3, certain s (c,p) = some false) ∧
    (∃ q : Fin 3, certain s (c,q) = some true) := by decide +kernel

private def root (i : Fin 26) : Port :=
  port (([0,1,59,3,4,39,6,51,31,9,52,11,38,23,66,30,56,35,37,41,43,46,49,58,63,76] :
    List ℕ).getD i.val 0)

private theorem reaches : ∀ s : Port, ∃ i : Fin 26,
    root i = parent (parent (parent s)) := by decide +kernel

private theorem copyBound {n : ℕ} (x : Port → Fin n) (π : Fin n → ℕ)
    (proj : ∀ z, π (x z) = var z) (uses : Function.Surjective x)
    (bad : ¬ ∃ B : Fin n → Bool, ∀ c : Fin 27, ∃ p q : Fin 3, B (x (c,p)) ≠ B (x (c,q))) :
    n ≤ 26 := by
  have same (s : Port) : x s = x (parent s) := by
    by_contra hn
    have ne : s ≠ parent s := fun e => hn (congrArg x e)
    let B (v : Fin n) := if v = x s then !((edge s).2.testBit (π v)) else (edge s).2.testBit (π v)
    have sound (z : Port) (b : Bool) (hz : certain s z = some b) : B (x z) = b := by
      by_cases hs : z = s
      · subst z
        simpa [certain, B, proj] using hz
      · by_cases ht : z = parent s ∨ var z ≠ var s
        · have dif : x z ≠ x s := by
            intro e
            rcases ht with he | hv
            · exact hn (by simpa only [he] using e.symm)
            · exact hv ((proj z).symm.trans ((congrArg π e).trans (proj s)))
          simpa only [certain, ite_eq_right hs, ite_eq_left ht, Option.some.injEq, B,
            ite_eq_right dif, proj] using hz
        · simp only [certain, ite_eq_right hs, ite_eq_right ht, reduceCtorEq] at hz
    apply bad
    refine ⟨B, fun c => ?_⟩
    obtain ⟨⟨p,hp⟩, ⟨q,hq⟩⟩ := forced s ne c
    exact ⟨p, q, by rw [sound _ _ hp, sound _ _ hq]; decide⟩
  have sur : Function.Surjective (fun i : Fin 26 => x (root i)) := by
    intro v
    obtain ⟨s, rfl⟩ := uses v
    obtain ⟨i, hi⟩ := reaches s
    refine ⟨i, ?_⟩
    change x (root i) = x s
    rw [hi, ← same (parent (parent s)), ← same (parent s), ← same s]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ sur

private theorem obstruction {n : ℕ} (g : Fin n → Fin 27) (x : Fin n → Fin 3 → Fin n)
    (π : Fin n → ℕ) (proj : ∀ c p, π (x c p) = var (g c,p))
    (uses : ∀ v, ∃ c p, x c p = v)
    (bad : ¬ ∃ B : Fin n → Bool, ∀ c, ∃ p q, B (x c p) ≠ B (x c q))
    (small : n ≤ 27) : False := by
  classical
  have sur : Function.Surjective g := by
    intro k
    by_contra hk
    apply bad
    refine ⟨fun v => (repair k).testBit (π v), fun c => ?_⟩
    obtain ⟨p,q,h⟩ := repairs k (g c) (fun e => hk ⟨c,e⟩)
    exact ⟨p,q, by simpa only [proj] using h⟩
  have lower : 27 ≤ n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective g sur
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2
    ⟨sur, by simpa only [Fintype.card_fin] using Nat.le_antisymm small lower⟩)
  let y (z : Port) := x (e.symm z.1) z.2
  have proj' (z : Port) : π (y z) = var z := by
    rw [show y z = x (e.symm z.1) z.2 from rfl, proj]
    change var (e (e.symm z.1), z.2) = var z
    rw [e.apply_symm_apply]
  have uses' : Function.Surjective y := by
    intro v
    obtain ⟨c,p,h⟩ := uses v
    exact ⟨(e c,p), by simpa only [y, Equiv.symm_apply_apply] using h⟩
  have upper := copyBound y π proj' uses' (by
    rintro ⟨B,h⟩
    apply bad
    exact ⟨B, fun c => by simpa only [y, Equiv.symm_apply_apply] using h (e c)⟩)
  omega

private def image (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private def good (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) :=
  ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
    (A (lit F c p / 2) != (lit F c p % 2 == 1)) ≠ (A (lit F c q / 2) != (lit F c q % 2 == 1))

private theorem splitLit {u l t : ℕ} (h : 2 * (u / 2) + (u % 2 + l % 2) % 2 = t)
    (he : t % 2 = 0) : u / 2 = t / 2 ∧ u % 2 = l % 2 := by omega

private theorem cancel (a b : Bool) : ((a != b) != b) = a := by cases a <;> cases b <;> rfl

private theorem noFold (F : List (List ℕ)) (f : ℕ → ℕ)
    (bounds : ∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → lit F c p / 2 < F.length)
    (uses : ∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧
      ∃ p : ℕ, p < (F.getD c []).length ∧ lit F c p / 2 = v)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → good F A c)
    (maps : ∀ c : ℕ, c < F.length → ∃ d : ℕ, d < target.length ∧
      (F.getD c []).map (image f) = target.getD d [])
    (small : F.length ≤ 27) : False := by
  classical
  have liftRow (c : Fin F.length) : ∃ d : Fin 27, (F.getD c.val []).map (image f) = target.getD d.val [] := by
    obtain ⟨d,hd,h⟩ := maps c.val c.isLt
    exact ⟨⟨d,hd⟩,h⟩
  choose g hg using liftRow
  have triples : ∀ d : Fin 27, (target.getD d.val []).length = 3 := by decide +kernel
  have even : ∀ z : Port, lit target z.1 z.2 % 2 = 0 := by decide +kernel
  have len (c : Fin F.length) : (F.getD c.val []).length = 3 := by
    simpa only [List.length_map, triples] using congrArg List.length (hg c)
  have valid (c : Fin F.length) (p : Fin 3) : p.val < (F.getD c.val []).length := by
    rw [len c]; exact p.isLt
  let x (c : Fin F.length) (p : Fin 3) : Fin F.length :=
    ⟨lit F c p / 2, bounds c c.isLt p (valid c p)⟩
  have mapLit (c : Fin F.length) (p : Fin 3) : image f (lit F c p) = lit target (g c) p := by
    unfold lit
    rw [← hg c]
    have hp : p.val < ((F.getD c.val []).map (image f)).length := by simpa using valid c p
    simp only [List.getD_eq_getElem ((F.getD c.val []).map (image f)) 0 hp, List.getElem_map,
      List.getD_eq_getElem (F.getD c.val []) 0 (valid c p)]
  have spec (c : Fin F.length) (p : Fin 3) :
      f (x c p).val / 2 = var (g c,p) ∧ f (x c p).val % 2 = lit F c p % 2 :=
    splitLit (mapLit c p) (even (g c,p))
  apply obstruction g x (fun v => f v.val / 2) (fun c p => (spec c p).1) _ _ small
  · intro v
    obtain ⟨d,hd,i,hi,h⟩ := uses v.val v.isLt
    let c : Fin F.length := ⟨d,hd⟩
    have hi' : i < 3 := (len c) ▸ hi
    exact ⟨c, ⟨i,hi'⟩, Fin.ext h⟩
  · rintro ⟨B,hB⟩
    let A (v : ℕ) := if h : v < F.length then B ⟨v,h⟩ != (f v % 2 == 1) else false
    apply bad
    refine ⟨A, fun d hd => ?_⟩
    let c : Fin F.length := ⟨d,hd⟩
    obtain ⟨p,q,hpq⟩ := hB c
    have val (i : Fin 3) : (A (lit F c i / 2) != (lit F c i % 2 == 1)) = B (x c i) := by
      change (A (x c i).val != (lit F c i % 2 == 1)) = _
      rw [← (spec c i).2]
      simp only [A, dite_eq_left (x c i).isLt, cancel]
    exact ⟨p, valid c p, q, valid c q, by rwa [val p, val q]⟩

end PEqualNP.Outside.L_lib_25909

theorem PEqualNP.Outside.L_lib_25909 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [0, 24, 20], [2, 26, 22], [4, 28, 12], [0, 18, 26], [4, 22, 24], [8, 14, 22], [10, 16, 18], [6, 30, 32], [10, 34, 24], [10, 22, 36], [10, 38, 30], [10, 40, 0], [16, 34, 36], [14, 20, 28], [16, 22, 30], [26, 20, 4], [24, 36, 8], [28, 34, 0], [28, 38, 6], [30, 36, 20], [28, 40, 18], [34, 22, 6], [20, 32, 16]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 27) := by
  intro h
  obtain ⟨F, f, ⟨sq, bad, _, maps⟩, small⟩ := h PEqualNP.Outside.L_lib_25909.target rfl
  exact PEqualNP.Outside.L_lib_25909.noFold F f sq.1 sq.2 bad maps small
