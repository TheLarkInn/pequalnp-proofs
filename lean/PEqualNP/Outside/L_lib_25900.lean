import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25900

def original : List (List ℕ) :=
  [[0, 3, 4], [6, 9, 11], [13, 14, 6], [17, 19, 20], [2, 23, 13], [25, 27, 29],
   [30, 32, 17], [11, 35, 37], [38, 3, 40], [29, 41, 17], [25, 15, 42], [14, 20, 45],
   [27, 47, 28], [38, 2, 31], [9, 13, 28], [34, 26, 48], [30, 27, 51], [23, 6, 25],
   [53, 36, 51], [55, 29, 20], [56, 21, 1], [11, 21, 49], [12, 50, 44], [16, 57, 25],
   [25, 5, 51], [32, 39, 19], [34, 38, 56], [8, 2, 1], [30, 19, 29], [40, 13, 15],
   [38, 50, 46], [43, 3, 54], [53, 11, 36], [27, 42, 31], [41, 16, 57], [26, 20, 35],
   [38, 24, 52], [55, 48, 13], [37, 31, 41]]

def word (data width i : ℕ) : ℕ := (data >>> (width * i)) % (2 ^ width)

def lit (r : Fin 39) (p : Fin 3) : ℕ :=
  word 0x297e5370df46268d46b94297ea6e42f5d83aeeca63cda1d4de0422389a24e783315967942cc8cc552c157851ddf39356465f36dec1a89c3497c299cbdbb543aa3d94697680e69632d181e75b64d5c251344638d2c91840c0
    6 (3 * r.val + p.val)

theorem rowLength : ∀ r : Fin 39, (original.getD r []).length = 3 := by decide +kernel

theorem literalTable : ∀ (r : Fin 39) (p : Fin 3),
    (original.getD r []).getD p 0 = lit r p := by decide +kernel

def varAt (r : Fin 39) (p : Fin 3) := lit r p / 2
def sign (l : ℕ) : Bool := l % 2 == 1

theorem separate : ∀ (r : Fin 39) (p q : Fin 3), varAt r p = varAt r q → p = q := by
  decide +kernel

def Good (r : Fin 39) (b : Fin 3 → Bool) : Prop :=
  let a := fun p => b p != sign (lit r p)
  a 0 ≠ a 1 ∨ a 0 ≠ a 2

instance (r : Fin 39) (b : Fin 3 → Bool) : Decidable (Good r b) := by
  unfold Good
  infer_instance

def deletion (r : Fin 39) : ℕ :=
  word 0x62141a0b98812809260e4049083421aedc011e42d0049260e4ee28b8031c89a10b1881884c64614679774b064041a298e8a28292d66e43dd7c31031a0f09a4c129d6d2184a638b80063141a0b1880d823230a02c93062113182934452e00cf22684226341e08a3a0e1ad8410805820a424b307253191450124e0d058c486c263220a1131a2f0898c168292d66a
    29 r.val

theorem deletionOK : ∀ d r : Fin 39, r ≠ d →
    Good r (fun p => (deletion d).testBit (varAt r p)) := by decide +kernel

def row (i : Fin 117) : Fin 39 := ⟨i.val / 3, by have := i.isLt; omega⟩
def col (i : Fin 117) : Fin 3 := ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
def slot (r : Fin 39) (p : Fin 3) : Fin 117 :=
  ⟨3 * r.val + p.val, by have := r.isLt; have := p.isLt; omega⟩

theorem coordinates : ∀ (r : Fin 39) (p : Fin 3), row (slot r p) = r ∧ col (slot r p) = p := by
  decide +kernel

def parent (i : Fin 117) : Fin 117 :=
  ⟨word 0x1a60dc32f72d87989c2c83c3a694a0485dfee72a322564603f134445127ca1568305852726c816d6b40a23643978b0a0353cd559cdb6edb6881ac88295ec6726e210901304529046883a00e3ce9a4c694182e59f8926488901fc46a816284830e182840608080
    7 i.val % 117, Nat.mod_lt _ (by decide)⟩

def rootAt (g : Fin 32) : Fin 117 :=
  ⟨word 0x78e5bb664bd2a34480e9a305cb13244480f1a2c5090e182840608080
    7 g.val % 117, Nat.mod_lt _ (by decide)⟩

theorem forest : ∀ i : Fin 117, ∃ g : Fin 32, parent (parent (parent i)) = rootAt g := by
  decide +kernel

def edgeMask (i : Fin 117) : ℕ :=
  word 0x19850680c46834063141a2b9a8aa94cd45146b6304a063141a0164e1c809a60e40c8083406495160124e0d130d1168186883421eede014e52d00228e838e739b8012598390924c18809260e4a638b8013cb9b13bca2e00cf22684139185001e8c280b1880885cc40942ce206237481b1898c882846fe694679774bb3cbba519e5dd0c86bb7000cc0834125983900d5c9284e2e694a63228a024b59b8525acd4292ce6e43ddfc361eebe190f75d0c44c683c306341e1031a1f0b24c1884d26494226305a75b48657ada4b0800000000490934531d5c40000000038c5068000000000000000b18a0d858c40542c6242e00000000351e0d0232b2a0000000037cb1b18b28c188cf2ae866797763113182d2d0c8a20292d66a53dcbc00249c1a00000000328f068000000000000000898d1780000000114745c08a3e0e0000000031c10681862834000000000b0514c000000000000000000000092cc189686441000000000000000000000000000000000000057353470000000058c486e000000000000000000000044c68b40000000000000000000000000000000000000000000000000000000000
    29 i.val

def toggle (A : ℕ → Bool) (t v : ℕ) : Bool := if v = t then !A v else A v
def origin (i : Fin 117) := varAt (row i) (col i)

theorem edgeData : ∀ i : Fin 117, i ≠ parent i →
    origin i = origin (parent i) ∧
    (∀ r : Fin 39, r ≠ row (parent i) → Good r (fun p => (edgeMask i).testBit (varAt r p))) ∧
    (∀ r : Fin 39, r ≠ row i →
      Good r (fun p => toggle (edgeMask i).testBit (origin i) (varAt r p))) := by
  decide +kernel

def copyAt {n : ℕ} (w : Fin 39 → Fin 3 → Fin n) (i : Fin 117) := w (row i) (col i)

theorem forced {n : ℕ} (w : Fin 39 → Fin 3 → Fin n) (back : Fin n → ℕ)
    (proj : ∀ r p, back (w r p) = varAt r p)
    (bad : ∀ B : Fin n → Bool, ¬ ∀ r, Good r (fun p => B (w r p))) (i : Fin 117) :
    copyAt w i = copyAt w (parent i) := by
  by_cases hh : i = parent i
  · exact congrArg (copyAt w) hh
  obtain ⟨same, baseOK, flipOK⟩ := edgeData i hh
  by_contra different
  let s := copyAt w (parent i)
  let A := (edgeMask i).testBit
  let B (x : Fin n) := if x = s then !A (back x) else A (back x)
  have hs : back s = origin i := (proj _ _).trans same.symm
  apply bad B
  intro r
  by_cases hit : ∃ p, w r p = s
  · obtain ⟨p, hp⟩ := hit
    have hpv : varAt r p = origin i := (proj r p).symm.trans ((congrArg back hp).trans hs)
    have matchVar (q : Fin 3) : w r q = s ↔ varAt r q = origin i := by
      constructor
      · intro h
        rw [← proj, h, hs]
      · intro h
        rw [separate r q p (h.trans hpv.symm)]
        exact hp
    have hn : r ≠ row i := by
      rintro rfl
      have hpos : p = col i := separate _ _ _ hpv
      exact different (by simpa only [hpos, copyAt, s] using hp)
    have ev (q : Fin 3) : B (w r q) = toggle A (origin i) (varAt r q) := by
      simp only [B, toggle, proj, matchVar]
    rw [funext ev]
    exact flipOK r hn
  · have hn : r ≠ row (parent i) := by
      rintro rfl
      exact hit ⟨col (parent i), rfl⟩
    have ev (q : Fin 3) : B (w r q) = A (varAt r q) := by
      have hq : w r q ≠ s := fun h => hit ⟨q, h⟩
      simp [B, hq, proj]
    rw [funext ev]
    exact baseOK r hn

theorem noWiring {n : ℕ} (le : n ≤ 39) (k : Fin n → Fin 39)
    (w : Fin n → Fin 3 → Fin n) (back : Fin n → ℕ)
    (proj : ∀ c p, back (w c p) = varAt (k c) p)
    (used : ∀ x, ∃ c p, w c p = x)
    (bad : ∀ B : Fin n → Bool, ¬ ∀ c, Good (k c) (fun p => B (w c p))) : False := by
  classical
  have onto : Function.Surjective k := by
    intro r
    by_contra miss
    apply bad (fun x => (deletion r).testBit (back x))
    intro c
    simp only [proj]
    exact deletionOK r (k c) (fun h => miss ⟨c, h⟩)
  have lo : 39 ≤ n := by simpa using Fintype.card_le_of_surjective k onto
  obtain rfl : n = 39 := by omega
  let e := Equiv.ofBijective k (Finite.surjective_iff_bijective.mp onto)
  let z (r : Fin 39) (p : Fin 3) := w (e.symm r) p
  have he (r : Fin 39) : k (e.symm r) = r := e.apply_symm_apply r
  have hei (c : Fin 39) : e.symm (k c) = c := e.symm_apply_apply c
  have hz (r p) : back (z r p) = varAt r p :=
    (proj _ _).trans (congrArg (fun t => varAt t p) (he r))
  have hzbad : ∀ B : Fin 39 → Bool, ¬ ∀ r, Good r (fun p => B (z r p)) := by
    intro B h
    apply bad B
    intro c
    simpa only [z, hei] using h (k c)
  have eqp := forced z back hz hzbad
  have cover : Function.Surjective (fun g : Fin 32 => copyAt z (rootAt g)) := by
    intro x
    obtain ⟨c, p, hx⟩ := used x
    let i := slot (k c) p
    obtain ⟨g, hg⟩ := forest i
    refine ⟨g, ?_⟩
    calc
      copyAt z (rootAt g) = copyAt z (parent (parent (parent i))) := congrArg _ hg.symm
      _ = copyAt z (parent (parent i)) := (eqp _).symm
      _ = copyAt z (parent i) := (eqp _).symm
      _ = copyAt z i := (eqp _).symm
      _ = x := by simpa only [copyAt, i, (coordinates (k c) p).1, (coordinates (k c) p).2,
                    z, hei] using hx
  have small : 39 ≤ 32 := by simpa using Fintype.card_le_of_surjective _ cover
  omega

def image (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

theorem imageVar (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

theorem imageSign (b : Bool) (f : ℕ → ℕ) (l : ℕ) :
    ((b != sign (f (l / 2))) != sign l) = (b != sign (image f l)) := by
  have he : image f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold image; omega
  have h₁ : f (l / 2) % 2 = 0 ∨ f (l / 2) % 2 = 1 := by omega
  have h₂ : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> cases b <;>
    simp only [sign, he, h₁, h₂] <;> decide

theorem mapAt {xs ys : List ℕ} {g : ℕ → ℕ} (h : xs.map g = ys) {j : ℕ} (hj : j < xs.length) :
    g (xs.getD j 0) = ys.getD j 0 := by
  subst ys
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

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
  obtain ⟨C, f, ⟨⟨bounded, covered⟩, bad, _, mapped⟩, le⟩ := claim original rfl
  have rows (c : Fin C.length) :
      ∃ r : Fin 39, (C.getD c []).map (image f) = original.getD r [] := by
    obtain ⟨r, hr, he⟩ := mapped c c.isLt
    exact ⟨⟨r, hr⟩, he⟩
  choose k hk using rows
  have len (c : Fin C.length) : (C.getD c []).length = 3 := by
    simpa only [List.length_map, rowLength] using congrArg List.length (hk c)
  have valid (c : Fin C.length) (p : Fin 3) : p.val < (C.getD c []).length := by
    rw [len]
    exact p.isLt
  let l (c : Fin C.length) (p : Fin 3) := (C.getD c []).getD p 0
  have entry (c : Fin C.length) (p : Fin 3) : image f (l c p) = lit (k c) p :=
    (mapAt (hk c) (valid c p)).trans (literalTable (k c) p)
  let w (c : Fin C.length) (p : Fin 3) : Fin C.length :=
    ⟨l c p / 2, bounded c c.isLt p (valid c p)⟩
  let back (x : Fin C.length) := f x / 2
  apply noWiring le k w back
  · intro c p
    exact (imageVar f (l c p)).symm.trans (congrArg (· / 2) (entry c p))
  · intro x
    obtain ⟨c, hc, p, hp, eq⟩ := covered x x.isLt
    let ci : Fin C.length := ⟨c, hc⟩
    have hp' : p < 3 := hp.trans_le (len ci).le
    exact ⟨ci, ⟨p, hp'⟩, Fin.ext eq⟩
  · intro B hg
    let A (x : ℕ) := (if h : x < C.length then B ⟨x, h⟩ else false) != sign (f x)
    apply bad
    refine ⟨A, ?_⟩
    intro c hc
    let ci : Fin C.length := ⟨c, hc⟩
    have hv (p : Fin 3) : (A (l ci p / 2) != sign (l ci p)) =
        (B (w ci p) != sign (lit (k ci) p)) := by
      have hl : l ci p / 2 < C.length := (w ci p).isLt
      simp only [A, hl, ↓reduceDIte]
      exact (imageSign (B (w ci p)) f (l ci p)).trans (congrArg (fun t => B (w ci p) != sign t) (entry ci p))
    obtain h | h := hg ci
    · exact ⟨0, valid ci 0, 1, valid ci 1, fun eq => h ((hv 0).symm.trans (eq.trans (hv 1)))⟩
    · exact ⟨0, valid ci 0, 2, valid ci 2, fun eq => h ((hv 0).symm.trans (eq.trans (hv 2)))⟩
