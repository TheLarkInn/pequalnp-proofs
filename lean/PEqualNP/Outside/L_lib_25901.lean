import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_lib_25901

def rows : List (List ℕ) :=
  [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25],
   [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24],
   [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34],
   [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32],
   [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28],
   [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]]

private def code (k : ℕ) := (rows.getD (k / 3) []).getD (k % 3) 0
private def varOf (k : ℕ) := code k / 2
private def sign (l : ℕ) := l % 2 == 1
private def image (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private abbrev Mixed (a : ℕ → Bool) (c : ℕ) : Prop :=
  ∀ b : Bool, ∃ p : ℕ, p < 3 ∧ (a (3*c+p) != sign (code (3*c+p))) = b

private def nae (R : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p : ℕ, p < R.length ∧ ∃ q : ℕ, q < R.length ∧
    (A (R.getD p 0 / 2) != sign (R.getD p 0)) ≠ (A (R.getD q 0 / 2) != sign (R.getD q 0))

private theorem imageVar (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image; omega

private theorem imageSign (f : ℕ → ℕ) (l : ℕ) (b : Bool) :
    ((b != sign (f (l / 2))) != sign l) = (b != sign (image f l)) := by
  have h : image f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold image; omega
  rcases Nat.mod_two_eq_zero_or_one (f (l / 2)) with hf | hf <;>
    rcases Nat.mod_two_eq_zero_or_one l with hl | hl <;> cases b <;> simp [sign, h, hf, hl]

private theorem widths : ∀ d : ℕ, d < 34 → (rows.getD d []).length = 3 := by decide +kernel

private theorem rowLength {R : List ℕ} {d : ℕ} {f : ℕ → ℕ} (hd : d < 34)
    (hm : R.map (image f) = rows.getD d []) : R.length = 3 := by
  simpa only [List.length_map, widths d hd] using congrArg List.length hm

private theorem imageAt {R : List ℕ} {d : ℕ} {f : ℕ → ℕ} (hd : d < 34)
    (hm : R.map (image f) = rows.getD d []) (p : ℕ) (hp : p < 3) :
    code (3*d+p) = image f (R.getD p 0) := by
  have hlen := rowLength hd hm
  unfold code
  rw [show (3*d+p)/3 = d by omega, show (3*d+p)%3 = p by omega, ← hm]
  simp [List.getD_eq_getElem?_getD, show p < R.length by omega]

private theorem liftRow {R : List ℕ} {d : ℕ} {f : ℕ → ℕ} (hd : d < 34)
    (hm : R.map (image f) = rows.getD d []) (B a : ℕ → Bool)
    (ha : ∀ p : ℕ, p < 3 → B (R.getD p 0 / 2) = a (3*d+p))
    (h : Mixed a d) : nae R (fun u => B u != sign (f u)) := by
  have hlen := rowLength hd hm
  have value (p : ℕ) (hp : p < 3) :
      (((B (R.getD p 0 / 2) != sign (f (R.getD p 0 / 2))) != sign (R.getD p 0))) =
        (a (3*d+p) != sign (code (3*d+p))) := by
    rw [imageSign, ha p hp, imageAt hd hm p hp]
  obtain ⟨p, hp, ep⟩ := h true
  obtain ⟨q, hq, eq⟩ := h false
  refine ⟨p, by omega, q, by omega, ?_⟩
  simp only [value p hp, value q hq, ep, eq, ne_eq, Bool.true_eq_false, not_false_eq_true]

private def repair (c : ℕ) : ℕ :=
  [101623692, 27433040, 102163720, 102163848, 23103582, 172493600, 172491552, 157292658,
   139076384, 172493568, 90343496, 101623112, 188745728, 224462914, 180885792, 172497184,
   189270656, 157288512, 258214984, 190842944, 42473760, 101623688, 173031712, 157358194,
   60824688, 94541888, 195042416, 172499744, 90605640, 59791360, 59250976, 60823552,
   189794304, 27433024].getD c 0

private theorem repairs : ∀ d : ℕ, d < 34 → ∀ c : ℕ, c < 34 → c ≠ d →
    Mixed (fun k => (repair d).testBit (varOf k)) c := by decide +kernel

private def forest : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0),
   (6, 0), (7, 0), (8, 0), (8, 102163848), (10, 0), (11, 0),
   (99, 110187554), (3, 21531486), (14, 0), (5, 21531506), (16, 0), (17, 0),
   (18, 0), (16, 172491552), (20, 0), (21, 0), (41, 43009330), (23, 0),
   (21, 43042098), (25, 0), (67, 139076384), (21, 157325426), (91, 27964528), (5, 27302002),
   (2, 90343496), (31, 0), (32, 0), (33, 0), (63, 101623112), (35, 0),
   (33, 101098824), (37, 0), (38, 0), (39, 0), (12, 90212430), (1, 67807054),
   (42, 0), (43, 0), (44, 0), (43, 172497184), (88, 59418416), (17, 172497696),
   (33, 103195976), (38, 103195976), (28, 189270656), (51, 0), (1, 102164366), (25, 157288512),
   (42, 124030024), (14, 23104606), (61, 124169288), (55, 258213960), (93, 190842944), (51, 190842944),
   (88, 21668720), (16, 21668720), (42, 176691488), (11, 102164360), (2, 101623688), (65, 0),
   (3, 61119576), (20, 172507936), (43, 128228424), (69, 0), (0, 157358194), (23, 157358194),
   (93, 60824688), (73, 0), (27, 60824688), (32, 90343488), (24, 206218080), (100, 94541888),
   (73, 195042416), (54, 195042416), (93, 195042416), (67, 172499744), (18, 172499744), (25, 172499744),
   (59, 90605640), (2, 90605640), (31, 90605640), (40, 67807070), (44, 34252592), (39, 42644784),
   (17, 189274912), (10, 102163592), (44, 197663008), (7, 102163784), (39, 61872176), (38, 60823552),
   (39, 59775024), (37, 189794304), (49, 102147400), (4, 27433024), (69, 224467058), (24, 139109216)]

private def up (k : ℕ) := (forest.getD k (0, 0)).1
private def mask (k : ℕ) := (forest.getD k (0, 0)).2
private def roots : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 16, 17, 18, 20, 21, 23, 25, 31, 32, 33,
   35, 37, 38, 39, 42, 43, 44, 51, 65, 69, 73]

private theorem upBound : ∀ k : ℕ, k < 102 → up k < 102 := by decide +kernel
private theorem reaches : ∀ k : ℕ, k < 102 → up (up (up (up k))) ∈ roots := by decide +kernel

private abbrev FixedAt (x k : ℕ) := k = x ∨ k = up x ∨ varOf k ≠ varOf x
private def marked (x k : ℕ) := (mask x).testBit (varOf k) != (k == x)

private theorem edges : ∀ x : ℕ, x < 102 → up x = x ∨
    ∀ c : ℕ, c < 34 → ∀ b : Bool, ∃ p : ℕ, p < 3 ∧
      FixedAt x (3*c+p) ∧ (marked x (3*c+p) != sign (code (3*c+p))) = b := by
  decide +kernel

private theorem tied (y g : ℕ → ℕ) (hy : ∀ k, k < 102 → g (y k) = varOf k)
    (bad : ∀ B : ℕ → Bool, (∀ c, c < 34 → Mixed (fun k => B (y k)) c) → False)
    (x : ℕ) (hx : x < 102) : y x = y (up x) := by
  rcases edges x hx with root | cert
  · rw [root]
  by_contra apart
  let B (u : ℕ) := (mask x).testBit (g u) != (u == y x)
  apply bad B
  intro c hc b
  obtain ⟨p, hp, fixed, good⟩ := cert c hc b
  let j := 3*c+p
  have hj : j < 102 := by dsimp [j]; omega
  have cmp : (y j == y x) = (j == x) := by
    by_cases he : j = x
    · simp [he]
    · have hn : y j ≠ y x := by
        intro h
        rcases fixed with e | e | e
        · exact he e
        · exact apart (h.symm.trans (congrArg y e))
        · exact e (by rw [← hy j hj, ← hy x hx, h])
      simp [hn, he]
  have matchVal : B (y j) = marked x j := by simp only [B, marked, hy j hj, cmp]
  exact ⟨p, hp, (congrArg (fun b => b != sign (code j)) matchVal).trans good⟩

private theorem countRoots (y : ℕ → ℕ) (equal : ∀ k, k < 102 → y k = y (up k))
    (allVars : ∀ u, u < 34 → ∃ k, k < 102 ∧ y k = u) : False := by
  have incl : Finset.range 34 ⊆ (roots.map y).toFinset := by
    intro u hu
    obtain ⟨k, hk, rfl⟩ := allVars u (Finset.mem_range.mp hu)
    have h₁ := upBound k hk
    have h₂ := upBound _ h₁
    have h₃ := upBound _ h₂
    have eq := (equal k hk).trans ((equal _ h₁).trans ((equal _ h₂).trans (equal _ h₃)))
    rw [eq]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (reaches k hk))
  have lo := Finset.card_le_card incl
  have hi := (roots.map y).toFinset_card_le
  rw [Finset.card_range] at lo
  rw [List.length_map, show roots.length = 33 from rfl] at hi
  omega

theorem noFold (F : List (List ℕ)) (f : ℕ → ℕ)
    (used : ∀ u, u < F.length → ∃ c, c < F.length ∧ ∃ p, p < (F.getD c []).length ∧
      (F.getD c []).getD p 0 / 2 = u)
    (bad : ¬ ∃ A : ℕ → Bool, ∀ c, c < F.length → nae (F.getD c []) A)
    (maps : ∀ c, c < F.length → ∃ d, d < rows.length ∧
      (F.getD c []).map (image f) = rows.getD d [])
    (small : F.length ≤ 34) : False := by
  classical
  have mapped (i : Fin F.length) : ∃ d : Fin 34,
      (F.getD i.val []).map (image f) = rows.getD d.val [] := by
    obtain ⟨d, hd, hm⟩ := maps i.val i.isLt
    exact ⟨⟨d, hd⟩, hm⟩
  choose g hg using mapped
  have surj : Function.Surjective g := by
    intro d
    by_contra missing
    let B (u : ℕ) := (repair d.val).testBit (f u / 2)
    apply bad
    refine ⟨fun u => B u != sign (f u), ?_⟩
    intro c hc
    let i : Fin F.length := ⟨c, hc⟩
    apply liftRow (g i).isLt (hg i) B (fun k => (repair d.val).testBit (varOf k))
    · intro p hp
      simp only [B, varOf, imageAt (g i).isLt (hg i) p hp, imageVar]
    · apply repairs d.val d.isLt (g i).val (g i).isLt
      exact fun h => missing ⟨i, Fin.ext h⟩
  have size : F.length = 34 := by
    apply Nat.le_antisymm small
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective g surj
  let e : Fin F.length ≃ Fin 34 := Equiv.ofBijective g
    ((Fintype.bijective_iff_surjective_and_card g).2 ⟨surj, by simpa only [Fintype.card_fin]⟩)
  have mappedAt (i : Fin F.length) : (F.getD i.val []).map (image f) = rows.getD (e i).val [] := hg i
  let back (d : ℕ) := if hd : d < 34 then (e.symm ⟨d, hd⟩).val else 0
  let y (k : ℕ) := (F.getD (back (k/3)) []).getD (k%3) 0 / 2
  have aligned (i : Fin F.length) (p : ℕ) (hp : p < 3) :
      y (3*(e i).val+p) = (F.getD i.val []).getD p 0 / 2 := by
    simp only [y, show (3*(e i).val+p)/3 = (e i).val by omega,
      show (3*(e i).val+p)%3 = p by omega, back, dite_eq_left (e i).isLt, Fin.eta, Equiv.symm_apply_apply]
  have hy (k : ℕ) (hk : k < 102) : f (y k) / 2 = varOf k := by
    obtain ⟨i, hi⟩ := e.surjective (⟨k/3, by omega⟩ : Fin 34)
    have hdiv : (e i).val = k/3 := congrArg Fin.val hi
    have hpos : 3*(e i).val+k%3 = k := by omega
    have hp : k%3 < 3 := by omega
    have lhs := aligned i (k%3) hp
    have rhs := imageAt (e i).isLt (mappedAt i) (k%3) hp
    rw [hpos] at lhs rhs
    rw [lhs, varOf, rhs, imageVar]
  have blocked (B : ℕ → Bool) (h : ∀ d, d < 34 → Mixed (fun k => B (y k)) d) : False := by
    apply bad
    refine ⟨fun u => B u != sign (f u), ?_⟩
    intro c hc
    let i : Fin F.length := ⟨c, hc⟩
    exact liftRow (e i).isLt (mappedAt i) B (fun k => B (y k))
      (fun p hp => congrArg B (aligned i p hp).symm) (h _ (e i).isLt)
  apply countRoots y (tied y (fun u => f u / 2) hy blocked)
  intro u hu
  obtain ⟨c, hc, p, hp, he⟩ := used u (size.symm ▸ hu)
  let i : Fin F.length := ⟨c, hc⟩
  have hp' : p < 3 := (rowLength (e i).isLt (mappedAt i)) ▸ hp
  exact ⟨3*(e i).val+p, by have := (e i).isLt; omega, (aligned i p hp').trans he⟩

end PEqualNP.Outside.L_lib_25901

open PEqualNP.Outside.L_lib_25901 in
theorem PEqualNP.Outside.L_lib_25901 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 5], [6, 9, 10], [7, 12, 14], [14, 16, 19], [8, 6, 21], [10, 22, 25], [27, 23, 29], [30, 3, 32], [31, 34, 29], [31, 16, 11], [4, 36, 7], [39, 18, 24], [39, 41, 43], [28, 8, 3], [44, 46, 49], [46, 48, 25], [39, 42, 16], [50, 2, 34], [45, 21, 23], [20, 13, 51], [48, 23, 44], [19, 4, 7], [6, 29, 46], [53, 1, 32], [13, 54, 30], [6, 31, 53], [54, 45, 12], [28, 27, 34], [51, 5, 36], [9, 48, 28], [24, 16, 48], [12, 28, 43], [29, 40, 43], [9, 53, 30]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 34) := by
  intro h
  obtain ⟨F, f, ⟨⟨_, used⟩, bad, _, maps⟩, small⟩ := h rows rfl
  exact noFold F f used bad maps small
