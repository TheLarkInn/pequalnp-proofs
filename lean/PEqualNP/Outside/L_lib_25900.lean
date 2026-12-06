import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_lib_25900

private def C : List (List ℕ) :=
  [[0,3,4], [6,9,11], [13,14,6], [17,19,20], [2,23,13], [25,27,29],
   [30,32,17], [11,35,37], [38,3,40], [29,41,17], [25,15,42], [14,20,45],
   [27,47,28], [38,2,31], [9,13,28], [34,26,48], [30,27,51], [23,6,25],
   [53,36,51], [55,29,20], [56,21,1], [11,21,49], [12,50,44], [16,57,25],
   [25,5,51], [32,39,19], [34,38,56], [8,2,1], [30,19,29], [40,13,15],
   [38,50,46], [43,3,54], [53,11,36], [27,42,31], [41,16,57], [26,20,35],
   [38,24,52], [55,48,13], [37,31,41]]

private abbrev Pos := Fin 39 × Fin 3

private def lit (i : Pos) : ℕ := (C.getD i.1 []).getD i.2 0
private def vr (i : Pos) : ℕ := lit i / 2
private def sign (l : ℕ) : Bool := l % 2 == 1
private def Mixed (s : Fin 3 → Bool) : Prop := ∃ p q, s p ≠ s q

private theorem triple : ∀ d : Fin 39, (C.getD d []).length = 3 := by decide +kernel

private def repair (d : Fin 39) : ℕ :=
  [43177578,72114356,72116412,80102420,93079660,9597032,348538132,76964068,
   5775524,225190020,36235320,72116284,217196164,438474496,72114340,93479108,
   36843680,93077612,25972840,348591872,493691268,80896148,67921980,142323590,
   43177582,348603668,26218600,217247382,80102932,93077700,208807556,499455744,
   76701924,150083200,141276928,9572456,9593060,97271956,25710696].getD d 0

private theorem repair_good : ∀ d e : Fin 39, e ≠ d →
    Mixed (fun p => (repair d).testBit (vr (e,p)) != sign (lit (e,p))) := by
  unfold Mixed
  decide +kernel

private def entry (i : Pos) : ℕ × ℕ :=
  [(0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
   (0,0), (0,0), (1,160568902), (0,0), (0,0), (0,0),
   (4,93079660), (0,0), (2,142325638), (0,0), (0,0), (0,0),
   (0,0), (0,0), (1,188322531), (3,455710464), (0,0), (0,0),
   (0,0), (5,5775524), (0,0), (4,72097956), (1,51122280), (0,0),
   (1,36235320), (1,36235320), (0,0), (2,72116284), (3,72116284), (0,0),
   (1,53006440), (0,0), (1,9580648), (1,175347584), (1,43177576), (1,142158502),
   (1,72114340), (3,217247366), (2,319623545), (3,302846265), (5,302846265), (0,0),
   (2,36844192), (2,27840616), (0,0), (1,394543193), (2,171096739), (3,93077596),
   (0,0), (0,0), (4,25972840), (0,0), (5,348591872), (4,523034769),
   (0,0), (5,319623528), (1,493691284), (1,7004308), (1,80896148), (1,76703839),
   (4,67921980), (1,67921980), (1,67921980), (2,327438457), (3,142323590), (4,142323590),
   (5,493691281), (1,493691281), (2,493691281), (1,188256995), (2,294719851), (1,294719851),
   (1,76832996), (3,93601988), (2,93601988), (2,319623529), (2,319623529), (2,217247382),
   (3,82994836), (2,456167907), (3,51941483), (2,93077700), (5,147988014), (3,147988014),
   (4,208807556), (3,476526336), (1,208807556), (2,453841209), (3,499993876), (1,20504806),
   (2,455972608), (2,455972608), (1,76701924), (3,150083200), (1,34138168), (4,150083200),
   (3,51188072), (3,362037447), (1,51188072), (4,9572456), (2,97665220), (2,476915076),
   (5,9593060), (2,9594990), (1,175287942), (2,319623481), (2,171094755), (1,365774100),
   (2,25710696), (5,25710696), (4,25710696)].getD (3 * (i.1 : ℕ) + i.2) (0,0)

private def reps : Finset Pos := Finset.univ.filter fun i => (entry i).1 = 0

private theorem count_reps : reps.card = 31 := by decide +kernel

private def Stable (k i : Pos) : Prop :=
  i = k ∨ vr i ≠ vr k ∨ (entry i).1 < (entry k).1

private def color (k i : Pos) : Bool :=
  ((entry k).2.testBit (vr i) != (i == k)) != sign (lit i)

set_option maxHeartbeats 4000000 in
private theorem anchors : ∀ k : Pos, (entry k).1 ≠ 0 → ∀ d : Fin 39, ∀ b : Bool,
    ∃ p : Fin 3, Stable k (d,p) ∧ color k (d,p) = b := by
  unfold Stable
  decide +kernel

private theorem covered (y : Pos → ℕ) (base : ℕ → ℕ) (hy : ∀ i, base (y i) = vr i)
    (bad : ∀ B : ℕ → Bool, ¬ ∀ d : Fin 39, Mixed (fun p => B (y (d,p)) != sign (lit (d,p)))) :
    ∀ k, y k ∈ reps.image y := by
  have step (n : ℕ) : ∀ k : Pos, (entry k).1 = n → y k ∈ reps.image y := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hk
      by_cases hz : (entry k).1 = 0
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      by_contra outside
      let B (v : ℕ) := (entry k).2.testBit (base v) != (v == y k)
      apply bad B
      intro d
      have fixed (i : Pos) (hi : Stable k i) :
          (B (y i) != sign (lit i)) = color k i := by
        have eq : (y i == y k) = (i == k) := by
          by_cases e : i = k
          · simp [e]
          · have ne : y i ≠ y k := by
              intro he
              rcases hi with hi | hv | hr
              · exact e hi
              · exact hv (by rw [← hy i, ← hy k, he])
              · exact outside (he ▸ ih (entry i).1 (by omega) i rfl)
            simp [ne, e]
        simp only [B, color, hy i, eq]
      obtain ⟨p, hp, h₁⟩ := anchors k hz d true
      obtain ⟨q, hq, h₀⟩ := anchors k hz d false
      refine ⟨p, q, ?_⟩
      beta_reduce
      rw [fixed _ hp, fixed _ hq, h₁, h₀]
      decide
  exact fun k => step _ k rfl

private def nae (r : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p : ℕ, p < r.length ∧ ∃ q : ℕ, q < r.length ∧
    (A (r.getD p 0 / 2) != sign (r.getD p 0)) ≠
    (A (r.getD q 0 / 2) != sign (r.getD q 0))

private def img (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem img_var (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

private theorem img_sign (f : ℕ → ℕ) (l : ℕ) (b : Bool) :
    ((b != sign (f (l / 2))) != sign l) = (b != sign (img f l)) := by
  have e : img f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold img; omega
  unfold sign
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one (f (l / 2)) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one l with h' | h' <;> rw [h, h'] <;> cases b <;> rfl

private theorem nofold (F : List (List ℕ)) (f : ℕ → ℕ)
    (occ : ∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ,
      p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → nae (F.getD c []) A)
    (mapped : ∀ c : ℕ, c < F.length → ∃ d : ℕ, d < 39 ∧
      (F.getD c []).map (img f) = C.getD d [])
    (hlen : F.length ≤ 39) : False := by
  classical
  have maps (i : Fin F.length) : ∃ d : Fin 39, (F.getD i []).map (img f) = C.getD d [] := by
    obtain ⟨d, hd, he⟩ := mapped i i.isLt
    exact ⟨⟨d, hd⟩, he⟩
  choose g hg using maps
  have rowlen (i : Fin F.length) : (F.getD i []).length = 3 := by
    simpa only [List.length_map, triple] using congrArg List.length (hg i)
  let raw (i : Fin F.length) (p : Fin 3) := (F.getD i []).getD p 0
  let u (i : Fin F.length) (p : Fin 3) := raw i p / 2
  have hl (i : Fin F.length) (p : Fin 3) : lit (g i,p) = img f (raw i p) := by
    change (C.getD (g i) []).getD p 0 = _
    rw [← hg i]
    have hp : (p : ℕ) < (F.getD i []).length := by rw [rowlen]; exact p.isLt
    have hmp : (p : ℕ) < ((F.getD i []).map (img f)).length := by
      simpa only [List.length_map] using hp
    simp only [raw, List.getD_eq_getElem _ _ hmp, List.getD_eq_getElem _ _ hp, List.getElem_map]
  have huv (i : Fin F.length) (p : Fin 3) : f (u i p) / 2 = vr (g i,p) := by
    rw [vr, hl, img_var]
  have reject (B : ℕ → Bool)
      (h : ∀ i : Fin F.length, Mixed (fun p => B (u i p) != sign (lit (g i,p)))) : False := by
    apply bad
    refine ⟨fun v => B v != sign (f v), ?_⟩
    intro c hc
    let i : Fin F.length := ⟨c,hc⟩
    obtain ⟨p, q, hpq⟩ := h i
    have he (j : Fin 3) : ((B (u i j) != sign (f (u i j))) != sign (raw i j)) =
        (B (u i j) != sign (lit (g i,j))) := by
      rw [hl]
      exact img_sign f (raw i j) (B (u i j))
    refine ⟨p, lt_of_lt_of_eq p.isLt (rowlen i).symm, q,
      lt_of_lt_of_eq q.isLt (rowlen i).symm, ?_⟩
    exact fun eq => hpq ((he p).symm.trans (eq.trans (he q)))
  have surj : Function.Surjective g := by
    intro d
    by_contra miss
    apply reject (fun v => (repair d).testBit (f v / 2))
    intro i
    simpa only [huv] using repair_good d (g i) (fun e => miss ⟨i,e⟩)
  have lower := Fintype.card_le_of_surjective g surj
  simp only [Fintype.card_fin] at lower
  have same : Fintype.card (Fin F.length) = Fintype.card (Fin 39) := by
    simpa only [Fintype.card_fin] using Nat.le_antisymm hlen lower
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2 ⟨surj,same⟩)
  let y (i : Pos) : ℕ := u (e.symm i.1) i.2
  have toY (i : Fin F.length) (p : Fin 3) : y (g i,p) = u i p := by
    change u (e.symm (e i)) p = u i p
    rw [e.symm_apply_apply]
  have hy (k : Pos) : f (y k) / 2 = vr k := by
    obtain ⟨d,p⟩ := k
    change f (u (e.symm d) p) / 2 = _
    rw [huv]
    change vr (e (e.symm d),p) = vr (d,p)
    rw [e.apply_symm_apply]
  have cover := covered y (fun v => f v / 2) hy (fun B h =>
    reject B (fun i => by simpa only [toY] using h (g i)))
  have sub : Finset.range F.length ⊆ reps.image y := by
    intro v hv
    obtain ⟨c, hc, p, hp, he⟩ := occ v (Finset.mem_range.mp hv)
    let i : Fin F.length := ⟨c,hc⟩
    let j : Fin 3 := ⟨p, lt_of_lt_of_eq hp (rowlen i)⟩
    have eq : u i j = v := he
    simpa only [toY, eq] using cover (g i,j)
  have card := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_range, count_reps] at card
  omega

end PEqualNP.Outside.L_lib_25900

open PEqualNP.Outside.L_lib_25900 in
theorem PEqualNP.Outside.L_lib_25900 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29], [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45], [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25], [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25], [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15], [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35], [38, 24, 52], [55, 48, 13], [37, 31, 41]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 39) := by
  intro claim
  obtain ⟨F, f, ⟨⟨_, occ⟩, bad, _, mapped⟩, hlen⟩ := claim C rfl
  exact nofold F f occ bad mapped hlen
