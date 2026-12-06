import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25898

private abbrev Row := Fin 68
private abbrev Pos := Fin 3
private abbrev Slot := Row × Pos
private abbrev Group := Fin 66
private abbrev Word := ℕ → Bool
private abbrev Formula := List (List ℕ)

private def target : Formula :=
  [[0, 3, 4], [7, 8, 10], [13, 15, 17], [18, 21, 12], [23, 25, 27], [28, 31, 32],
   [35, 36, 39], [41, 42, 44], [47, 3, 8], [49, 50, 53], [54, 57, 36], [52, 15, 10],
   [1, 39, 3], [41, 24, 32], [59, 61, 31], [62, 65, 50], [61, 66, 39], [69, 70, 64],
   [72, 75, 77], [1, 50, 38], [24, 33, 4], [74, 32, 36], [36, 53, 78], [8, 70, 81],
   [82, 14, 65], [13, 34, 50], [46, 54, 84], [30, 52, 86], [84, 11, 43], [62, 41, 0],
   [46, 51, 19], [29, 1, 75], [46, 49, 88], [56, 52, 21], [2, 54, 17], [80, 57, 2],
   [58, 65, 52], [21, 22, 2], [15, 47, 90], [0, 29, 12], [10, 47, 49], [44, 49, 18],
   [69, 18, 4], [9, 50, 30], [7, 65, 72], [87, 82, 12], [48, 46, 16], [63, 92, 46],
   [92, 29, 30], [80, 11, 93], [25, 67, 57], [28, 61, 67], [37, 43, 31], [72, 3, 13],
   [43, 95, 65], [88, 91, 77], [57, 38, 83], [0, 78, 77], [44, 10, 72], [15, 12, 65],
   [58, 30, 68], [73, 70, 48], [49, 57, 11], [41, 7, 49], [19, 5, 67], [8, 26, 37],
   [7, 13, 35], [80, 94, 49]]

private def field (data width i : ℕ) := (data >>> (width * i)) % (2 ^ width)
private def number (s : Slot) := 3 * s.1.val + s.2.val

private def literalBytes : ℕ :=
  0x315e50230d07251a084305133107290b3931304649441e3a410c0f480a2c4d4e005326394d5b58415f2b0d03481f2b25433d1c3943195d0b501e1d5c2e5c3f102e300c52574841071e320904124512312c312f0a0c1d005a2f0f02161534413a02395011360215343858312e4b011d13332e00293e2b0b5456341e54362e32220d410e525146084e352424204a0421182632014d4b4840464527423d32413e1f3d3b2018290327010a0f3424393635323108032f2c2a29272423201f1c1b19170c1512110f0d0a0807040300

private def lit (s : Slot) := field literalBytes 8 (number s)

private theorem readLit : ∀ (r : Row) (p : Pos),
    (target.getD r.val []).getD p.val 0 = lit (r, p) := by decide +kernel

private theorem rowSize : ∀ r : Row, (target.getD r.val []).length = 3 := by decide +kernel

private def groupBytes : ℕ :=
  0x4133151c240f062a10190e080b0f130a310b40220c2005250d04160c0a26282c002307182832300d331704010c05173f191e09181914270a153e09273d271f1a3c2b04232f0c0d0f0502100e0820080b260b030a2409003203163b291b2e3a250118151a1d011b1231300b0321000908020300131f17392d2f2e052d1d03021c240d16231522102c12060611210e111407020028210c38222007191e020d1f371e2511141301070036351206181d12022b34010326171307061c1105092a1429041b081a16040a100f0e0100

private def repBytes : ℕ :=
  0xcbb99c928f8b716d55352c23221aa3746362535250441b0e0ca78e7b6c4b484637332d2b1e120a08976a56494728271d11040302b39f7a78765c1413100b793a2624

private def group (s : Slot) : Group := Fin.ofNat 66 (field groupBytes 8 (number s))

private def representative (g : Group) : Slot :=
  let k := field repBytes 8 g.val
  (Fin.ofNat 68 (k / 3), Fin.ofNat 3 k)

private def repairs : ℕ :=
  0x8b28388c23284b28b87921042d28b0be1ee04b28b87e31004b2db84e21047d3db10e2ee07f2fa14e20e44b0fb85fe1442e21a0be32a04b28b83e33005b7db94e2044b4220149a0ac9e22292823280b28388c23284b3db83e33008a2028881328252e54ac2ea84b2ab87e3100fe23a14e20e0c02098539106be23a14e20e0410f9c5fecc42d2830ac22a80b2db88c23284b3db0be1e5090f019018f1e4b28b87e33000e202828132892c20949e12cbe22292823282d28b0be36e0252834ac2ea88a20388c23280e2020a813287f3fa10e2ee08e22292823284b08b87f210482220889a12c80201853a1060a2028a81328252830ac22a80e2028a813284b3db83921442e2020a812a87f23a14e20e05bfdb94e20444b28b87f21044b28b87e31044badbe790d449ee2292823284b0bb85fe144252c54ac2ea8be23214e20e0252c14ac2ea84b28b87e21045ffda1731044793db94e20c48a20288c33287f3fa52e2ec04b03b85fe1540b2db89e33204b28b87b21048220088893282d28b0be3ee02d28b0be32e00e2020a812284b28b879210c9efc4120132a

private def separators : ℕ :=
  0x8b28388c2328812c18818f3e253c56a624fe253c56a626fea00246d6d0f94b3db83e1f4090424b41e11f80201841a11e822e0889a32c9efe2128232e822e0889a32c9e4029391329a00243d1d0f990400b51911f4b3db18e2e607f3fb10e2ee09efc3928232e000000000000db48394e2301a0b24680ccfe4b0fb85fe1444b0fb85fe1444b0fb85fe14400000000000041bc5e200d5e40bddc33278694d24741ccfe8a5323cce0797f3fa14e20e45b7db94e204424ac46a012a924ac46a012a94a3db8332146a002468ce0b95bfdb973110600000000000024cc46b112a99e222928232821bc9c818fbe000000000000de43a17e704194c24741ccffa0a24680ccfe00000000000055d5d777e4d655d1d777e4d6000000000000b4224143a0a6252e54ac2ea84b5db6bc5e515553777654d30000000000004b2ab87e3100fe23a14e20e0ca03e3d67061013c18218f1e0000000000002a0326dc70e1c0209853a106000000000000000000000000be23a14e20e08e2023a0133b0000000000008e2023a0133b92d34f41cd5f430f9c5fed444820b87321060b2db88c232840bcdc3327866b03a6dc50f975ddc7b1dee1b0024b53d0e14a20b879111e042080b1933e042080b1933e610fe6d670e1822288d993289efa2128212e0000000000000000000000000000000000000000000000009a512b539157000000000000613dd6b61ed10000000000007b3db90e2e40415dd6b65ed100000000000090424b41c91f4b3db83e3740252834ac2ea8000000000000000000000000252c80b192be000000000000052c80b1933e9e40217e330161bddcb3ced661bdbea00cde7f3fa10e2ee080c01e51911f000000000000000000000000715dd6b65ed14b3db90e2e40613dd6b65ed1a02243c0c8f992c20949a12c00000000000041dc5e21cf1f7535d72626d671dfc7866ee1b420015390a65b5fb90e6e41000000000000000000000000de43a15e70410000000000000000000000004b0fdc5fed44000000000000052c98b1933eda43e3567041a00c468632a9252c56a626be0000000000002e20a0be32a0000000000000000000000000000000000000000000000000803c18018f1e000000000000a00246d1d0b95bfdb92e23064b28b87f210480201847a11e613dd6d7e4d64e3db03e330682220889a328ca20b85e3106613db68c24de000000000000b4024146e0e1611dd6b65ed10000000000009ee22928232800000000000090f419018f1e000000000000250c56ac2ea94b5dd6bc5e51252c54ac2ea8be23214e20e061bcdea00f9e000000000000000000000000000000000000252c14ac2ea882200889932800000000000000000000000000000000000090401b4da11f00000000000000000000000000000000000080c24ed1d1399a40297f33018a20288c33280000000000000000000000005bfdbd4e2c44000000000000000000000000db423b4c21199a432b59d051822088999328822088999328753db76624c600000000000000000000000000000000000000000000000000000000000082220888a32800000000000080201841811e00000000000000000000000000000000000041bc5e200d1e0000000000002e2020a812280e21a0be32204f28b879210c00000000000000000000000000000000000092420949a12d4e3db03e3302

private def repair (r : Row) : Word := (field repairs 48 r.val).testBit
private def separate (s : Slot) : Word := (field separators 48 (number s)).testBit
private def value (A : Word) (l : ℕ) := A (l / 2) != (l % 2 == 1)

set_option maxHeartbeats 4000000 in
private theorem deletionOK : ∀ (d r : Row), d ≠ r → ∃ p q : Pos,
    value (repair d) (lit (r, p)) ≠ value (repair d) (lit (r, q)) := by decide +kernel

private def required (s t u : Slot) : Option Bool :=
  let b := value (separate s) (lit u)
  if u = s then some (!b)
  else if u = t ∨ lit u / 2 ≠ lit s / 2 then some b else none

set_option maxHeartbeats 8000000 in
private theorem separationOK : ∀ (i : Row) (j : Pos),
    let s := (i, j)
    let t := representative (group s)
    s ≠ t → ∀ r : Row, (∃ p : Pos, required s t (r, p) = some true) ∧
      (∃ q : Pos, required s t (r, q) = some false) := by decide +kernel

private def image (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem imageVar (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

private def pull (f : ℕ → ℕ) (A : Word) : Word := fun x => value A (f x)

private theorem pullValue (f : ℕ → ℕ) (A : Word) (l : ℕ) :
    value (pull f A) l = value A (image f l) := by
  let k := f (l / 2)
  have hm : image f l % 2 = (k % 2 + l % 2) % 2 := by unfold image; dsimp [k]; omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hl : l % 2 = 0 ∨ l % 2 = 1 := by omega
  change ((A (k / 2) != (k % 2 == 1)) != (l % 2 == 1)) =
    (A (image f l / 2) != (image f l % 2 == 1))
  rw [imageVar, hm]
  change _ = (A (k / 2) != ((k % 2 + l % 2) % 2 == 1))
  rcases hk with hk | hk <;> rcases hl with hl | hl <;> rw [hk, hl] <;>
    cases A (k / 2) <;> decide

private def mixed (L : Slot → ℕ) (A : Word) (r : Row) :=
  ∃ p q : Pos, value A (L (r, p)) ≠ value A (L (r, q))

private def toggle (A : Word) (x : ℕ) : Word := fun v => if v = x then !(A v) else A v

private theorem toggleValue (A : Word) (x l : ℕ) :
    value (toggle A x) l = if l / 2 = x then !(value A l) else value A l := by
  by_cases e : l / 2 = x
  · simp only [toggle, value, e, ite_eq_left]
    cases A x <;> cases (l % 2 == 1) <;> rfl
  · simp [toggle, value, e]

private theorem sameCopy (L : Slot → ℕ) (f : ℕ → ℕ) (maps : ∀ u, image f (L u) = lit u)
    (bad : ∀ A : Word, ¬ ∀ r, mixed L A r) (s : Slot) :
    L s / 2 = L (representative (group s)) / 2 := by
  let t := representative (group s)
  change L s / 2 = L t / 2
  by_contra hne
  have hst : s ≠ t := fun h => hne (congrArg (fun u => L u / 2) h)
  let A := toggle (pull f (separate s)) (L s / 2)
  have agrees (u : Slot) (b : Bool) (h : required s t u = some b) :
      value A (L u) = b := by
    change value (toggle _ _) _ = b
    rw [toggleValue, pullValue, maps]
    unfold required at h
    dsimp only at h
    by_cases e : u = s
    · subst u
      simpa using h
    · rw [ite_eq_right e] at h
      split at h
      next he =>
        have hd : L u / 2 ≠ L s / 2 := by
          rcases he with he | he
          · simpa [he] using Ne.symm hne
          · intro hv
            apply he
            rw [← maps u, ← maps s, imageVar, imageVar, hv]
        rw [ite_eq_right hd]
        exact Option.some.inj h
      next => contradiction
  apply bad A
  intro r
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := separationOK s.1 s.2 hst r
  exact ⟨p, q, by rw [agrees _ _ hp, agrees _ _ hq]; decide⟩

private def entry (C : Formula) (i p : ℕ) := (C.getD i []).getD p 0

private def good (C : Formula) (A : Word) (i : ℕ) :=
  ∃ p < (C.getD i []).length, ∃ q < (C.getD i []).length,
    value A (entry C i p) ≠ value A (entry C i q)

private theorem noFold (C : Formula) (f : ℕ → ℕ)
    (covers : ∀ v < C.length, ∃ i < C.length, ∃ p < (C.getD i []).length, entry C i p / 2 = v)
    (unsat : ¬ ∃ A : Word, ∀ i < C.length, good C A i)
    (onto : ∀ i < C.length, ∃ d < target.length, (C.getD i []).map (image f) = target.getD d [])
    (small : C.length ≤ 68) : False := by
  classical
  have chooseRow (i : Fin C.length) : ∃ r : Row,
      (C.getD i.val []).map (image f) = target.getD r.val [] := by
    obtain ⟨d, hd, h⟩ := onto i i.isLt
    exact ⟨⟨d, hd⟩, h⟩
  choose g hg using chooseRow
  have len (i : Fin C.length) : (C.getD i.val []).length = 3 := by
    simpa only [List.length_map, rowSize] using congrArg List.length (hg i)
  have project (i : Fin C.length) (p : Pos) : image f (entry C i p) = lit (g i, p) := by
    have hp : p.val < (C.getD i.val []).length := (len i).symm ▸ p.isLt
    rw [← readLit, ← hg]
    unfold entry
    rw [List.getD_eq_getElem ((C.getD i.val []).map (image f)) 0
        (by simpa only [List.length_map] using hp),
      List.getD_eq_getElem (C.getD i.val []) 0 hp, List.getElem_map]
  have reject (A : Word) (mixedRows : ∀ i : Fin C.length, ∃ p q : Pos,
      value A (entry C i p) ≠ value A (entry C i q)) : False := by
    apply unsat
    refine ⟨A, fun i hi => ?_⟩
    let j : Fin C.length := ⟨i, hi⟩
    obtain ⟨p, q, h⟩ := mixedRows j
    exact ⟨p.val, (len j).symm ▸ p.isLt, q.val, (len j).symm ▸ q.isLt, h⟩
  have surj : Function.Surjective g := by
    intro d
    by_contra missing
    apply reject (pull f (repair d))
    intro i
    obtain ⟨p, q, h⟩ := deletionOK d (g i) (fun e => missing ⟨i, e.symm⟩)
    exact ⟨p, q, by simpa only [pullValue, project] using h⟩
  have large : 68 ≤ C.length := by simpa using Fintype.card_le_of_surjective g surj
  have size := Nat.le_antisymm small large
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2
    ⟨surj, by simpa using size⟩)
  let L (s : Slot) := entry C (e.symm s.1) s.2
  have maps (s : Slot) : image f (L s) = lit s := by
    change image f (entry C (e.symm s.1) s.2) = lit s
    rw [project]
    change lit (e (e.symm s.1), s.2) = lit s
    rw [e.apply_symm_apply]
  have bad (A : Word) (h : ∀ r, mixed L A r) : False := by
    apply reject A
    intro i
    simpa only [mixed, L, e.symm_apply_apply] using h (e i)
  have occurs (v : Fin C.length) : ∃ s : Slot, L s / 2 = v.val := by
    obtain ⟨i, hi, p, hp, hv⟩ := covers v v.isLt
    let j : Fin C.length := ⟨i, hi⟩
    let k : Pos := ⟨p, (len j) ▸ hp⟩
    refine ⟨(e j, k), ?_⟩
    simpa only [L, e.symm_apply_apply] using hv
  choose occurrence ho using occurs
  have groupValue (v : Fin C.length) : L (representative (group (occurrence v))) / 2 = v.val :=
    (sameCopy L f maps bad (occurrence v)).symm.trans (ho v)
  have injection : Function.Injective (fun v => group (occurrence v)) := by
    intro v w eq
    apply Fin.ext
    rw [← groupValue v, ← groupValue w]
    exact congrArg (fun g => L (representative g) / 2) eq
  have bound : C.length ≤ 66 := by simpa using Fintype.card_le_of_injective _ injection
  omega

end PEqualNP.Outside.L_lib_25898

open PEqualNP.Outside.L_lib_25898

theorem PEqualNP.Outside.L_lib_25898 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 3, 4], [7, 8, 10], [13, 15, 17], [18, 21, 12], [23, 25, 27], [28, 31, 32], [35, 36, 39], [41, 42, 44], [47, 3, 8], [49, 50, 53], [54, 57, 36], [52, 15, 10], [1, 39, 3], [41, 24, 32], [59, 61, 31], [62, 65, 50], [61, 66, 39], [69, 70, 64], [72, 75, 77], [1, 50, 38], [24, 33, 4], [74, 32, 36], [36, 53, 78], [8, 70, 81], [82, 14, 65], [13, 34, 50], [46, 54, 84], [30, 52, 86], [84, 11, 43], [62, 41, 0], [46, 51, 19], [29, 1, 75], [46, 49, 88], [56, 52, 21], [2, 54, 17], [80, 57, 2], [58, 65, 52], [21, 22, 2], [15, 47, 90], [0, 29, 12], [10, 47, 49], [44, 49, 18], [69, 18, 4], [9, 50, 30], [7, 65, 72], [87, 82, 12], [48, 46, 16], [63, 92, 46], [92, 29, 30], [80, 11, 93], [25, 67, 57], [28, 61, 67], [37, 43, 31], [72, 3, 13], [43, 95, 65], [88, 91, 77], [57, 38, 83], [0, 78, 77], [44, 10, 72], [15, 12, 65], [58, 30, 68], [73, 70, 48], [49, 57, 11], [41, 7, 49], [19, 5, 67], [8, 26, 37], [7, 13, 35], [80, 94, 49]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 68) := by
  intro h
  obtain ⟨C, f, ⟨sq, bad, _, maps⟩, size⟩ := h target rfl
  exact noFold C f sq.2 bad maps size
