import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

namespace PEqualNP.Outside.L_lib_25905

abbrev Row := Fin 60
abbrev Pos := Fin 3
abbrev Occ := Row × Pos

def base : List (List ℕ) :=
  [[0, 2, 4], [7, 9, 11], [0, 10, 13], [10, 15, 16], [9, 19, 20], [22, 24, 27],
   [29, 31, 10], [9, 6, 18], [13, 2, 32], [35, 23, 36], [0, 39, 20], [3, 40, 12],
   [42, 44, 46], [18, 23, 48], [49, 51, 52], [54, 57, 33], [43, 59, 14], [61, 22, 31],
   [62, 23, 24], [64, 40, 30], [15, 17, 36], [13, 15, 67], [68, 70, 2], [36, 49, 67],
   [49, 73, 4], [45, 61, 41], [74, 64, 19], [19, 53, 2], [51, 27, 36], [75, 55, 23],
   [77, 29, 15], [7, 23, 79], [69, 37, 81], [11, 34, 31], [60, 14, 20], [26, 29, 30],
   [11, 35, 82], [5, 81, 71], [37, 7, 67], [33, 26, 84], [4, 21, 19], [87, 5, 21],
   [70, 31, 15], [20, 76, 51], [5, 34, 54], [23, 29, 27], [85, 81, 55], [15, 35, 47],
   [39, 63, 89], [88, 80, 63], [57, 41, 15], [27, 57, 79], [63, 8, 43], [72, 1, 82],
   [44, 66, 54], [33, 87, 15], [54, 63, 80], [42, 19, 85], [26, 53, 45], [59, 60, 75]]

def litData : ℕ := 0x96f1dad6a6aa935541fb61f5d0b684b290190ac43f9ee4d8f52e5fd0b165fa75e8c7b7a354d9d2ed91056730a0f3f18a85ae4ca84a8690c30e963d10b4918b3c74d141cf0fa217452c59e5c38f3b34bb79690db304d499381294bd5a124b186c52028d1218f1a9088f3ca20182ef8f967a39dab42e5b3466c581724b962a18a01944e01217468010d241848a3e74d982c50989203c50d14005890e10100
def parData : ℕ := 0x4e3331252c697727306236a4677b1a2d474b6e0049240c365f966940222e9c6292929c1f26640a8c947769120fa41b78545a0ea77f710e787b0d0e027755a541034543aa786e64141312110e4033131b05621d425f87165c885a28a84e3e692b19af1717394e22332502492941293e014342410a081d0b403522391028366b873367319e2f2e2d2c2b46290f0d262524082201791f061d871b1a44080d030405131211100f0e0d040b0a05080500050403020100
def grpData : ℕ := 0x99f79668db0956a81b1ed41b896ac0955120a5c34751c82ac308135d11efaac34e2db442667287ba4282b49282b0d4220d292a0ab4453ce34a1df3d116a4a3a4b0e83a72db99235905a24986651f5829588984819238871922073d484c2e03cb7c779575c6da65860b25759519404a4c048b4500462431053ce34c2ca2442071461401440c2040
def repData : ℕ := 0x928c7f7b776e625f5c5a4e49434241393633312f2e2d2c2b29262524221f1d1b1a131211100f0e0d0b0a08050403020100
def dropData : ℕ := 0xa2ded13c78a3d835dba356e8b7f50f1e294fa82778f1482dfd43478a516e699e3c51289ff311ab60557fcd3d5d5d1a83539318edd01add994c91ff1f1abb648ff8f8d5d29b003cba8c9553fe2635748ec34770e3ab40ff9e8d5b0aafc6497aee075e305c5270b7f50d1e29648ff87894d82dfd43c78a592bfe5e3470bf504ff1e2be48ff95894b23d013fdf8aa4d80365c425683ee9c5ab65f6827f8f15591a83539318457e324bd768f5346f1e28155fac92f5d823ffc2978a516a68de3c528b7344f1e28950ff9c8d5ba234fd8c68e17ca09fe3c56c91ff2f1a38b41ff868a66a2dcd1bc78a13e809fe3c568af356a1e2945bfa278f143db4935e33a94c812e5d56e8ad35631a3853600f9751921a0edcbaaed923fe1e3574bed04f71e2a5f2827f8f16b254f9bc68a00d061afdd749f404ff3e2b85bfa868b155a1ffc345b359227cde357b0b7f50d160a5f2827f8f57
def edgeData : ℕ := 0xa0aaed4baaed35f6ad43c529bfb54f1e28db600b975196db205cba8cada25f7a356e9bff50f1e2945ffa818f1ca6ffd43c78a53da09de3c529fd04ef1e28b647d98706b7d402bdf875c37fea1a3c52be504ed1e2d6ff1a6bd6757f222ddb835d37e699e3c5389bf38312b27b6007bf676e26fce0c4acc0d56325dd768aaff9a7abadb600d975195fba8353931afdd41a9c98d7eea0d4e4c76bf006bf6753db0035fb3a9fde09af19d48abff9a7aba055ffcd3d5d32effc7c6ae8000000000028abff9a7abb65dff8f8d5d6db003cba8cd0d561a5dd7682a3ad2e8ba000000000002aaffc4c6ae9557fe263576dfc04ff2e2b4fe9ab78714b7f013fcb8aad23fe7a356cbed85731e2be4dff8789590aafc649fae8557e724fd742abf3927ebbe0d7dc97069000000000007175e325c5271bff50d1e28df2927e8f16000000000006157e714e575fd58f7f1ea67f2827f8f53000000000000557eb243d761bff50f1e2964eff978d1cca57fca4485517bfe563470ff504ff1e2b5fa82778f143fd413fc78a8000000000029ed3d678cec5b6007bf634a7b0d5cab8edbf809fedc56dfc04ff7e2adb600d971095dd003d7931bfe81aef498ec6a30d6eebbbfaf690ca634edff444531800000000000fed04ff1e2a7f6827f8f15000000000002dddc321c98d6eea0d4e4c60000000000008afce49fae8000000000012aee19062134fecab78f14a7f4d5bc78a3fcd1aedc98dbec8d72eab6db646b9755b82bffca9f8a415ffa54fc520afff2a7e2897770c87109a6f4d5bc78a00000000000282a3b52eabb6ff1aabd675a0a8ed4baae8547fe74f56c00000000000958ff988d5b4a57fcc468d517a7ec63471fc48b76e0c6151ffcd3d5d00000000000000000000000000000000014b40db9741db26ffc3c68e6fefcb1b298f787ff0d94cd4b40db9759da2bcd58c78e50d176a5d574000000000016fe027f8f154aafc6498ac800000000002deeb557aceb4579ab10f1c000000000002ca0552bc3ac000000000014557fad3d5d0000000000000000000000000000000000000000000000000000000050d972e5d47400000000000955f8c929594adff4444ad80000000000000000000000000000000003db003dfb3a800000000002868bb72eabb65dff878d5d000000000005937fe1e3574000000000007f6827b8f1500000000000000000000002be504ef1e2d5f282778f167f563dfc4a9e56ffa022d2ffd5cf2f12a6977f0c83a630000000000000000000000000000000000000000000000000000000000000000000000000000001adffa868b15000000000000000000000017f7e59d16c600000000000a1a2edcba2f17ca09fe3d580000000000000000000000000000000000000000000000000000000000000000000

def field (data width i : ℕ) : ℕ := (data >>> (width * i)) % (2 ^ width)
def idx (o : Occ) : ℕ := 3 * o.1.val + o.2.val
def coord (i : ℕ) : Occ :=
  (⟨i / 3 % 60, Nat.mod_lt _ (by decide)⟩, ⟨i % 3, Nat.mod_lt _ (by decide)⟩)
def lit (o : Occ) : ℕ := field litData 7 (idx o)
def parent (o : Occ) : Occ := coord (field parData 8 (idx o))
def grp (o : Occ) : Fin 49 := ⟨field grpData 6 (idx o) % 49, Nat.mod_lt _ (by decide)⟩
def rep (k : Fin 49) : Occ := coord (field repData 8 k)
def edgeModel (o : Occ) : ℕ → Bool := (field edgeData 45 (idx o)).testBit
def dropModel (r : Row) : ℕ → Bool := (field dropData 45 r).testBit

theorem widths : ∀ r : Row, (base.getD r []).length = 3 := by decide +kernel
theorem lits : ∀ (r : Row) (p : Pos), (base.getD r []).getD p 0 = lit (r,p) := by decide +kernel
theorem roots : ∀ (r : Row) (p : Pos), parent (parent (parent (parent (r,p)))) =
    rep (grp (r,p)) := by decide +kernel

def ev (a : ℕ → Bool) (l : ℕ) : Bool := a (l / 2) != (l % 2 == 1)
def image (f : ℕ → ℕ) (l : ℕ) : ℕ := 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

theorem image_var (f : ℕ → ℕ) (l : ℕ) : image f l / 2 = f (l / 2) / 2 := by
  unfold image
  omega

theorem ev_pull (a : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    ev (fun v => ev a (f v)) l = ev a (image f l) := by
  have hs : image f l % 2 = (f (l / 2) % 2 + l % 2) % 2 := by unfold image; omega
  simp only [ev, image_var, hs]
  rcases Nat.mod_two_eq_zero_or_one (f (l / 2)) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one l with k | k <;>
    rw [h,k] <;> cases a (f (l / 2) / 2) <;> rfl

theorem ev_flip (a : ℕ → Bool) (u l : ℕ) :
    ev (fun v => a v != (v == u)) l = (ev a l != (l / 2 == u)) := by
  simp only [ev]
  cases a (l / 2) <;> cases (l / 2 == u) <;> cases (l % 2 == 1) <;> rfl

def hasPos (g : Pos → Bool) := g 0 || g 1 || g 2
def both (g : Pos → Bool → Bool) := hasPos (fun p => g p true) && hasPos (fun p => g p false)
def Mixed (v : Pos → Bool) : Prop := ∃ p q, v p ≠ v q

theorem hasPos_sound {g : Pos → Bool} (h : hasPos g = true) : ∃ p, g p = true := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem both_sound {g : Pos → Bool → Bool} {v : Pos → Bool} (h : both g = true)
    (ok : ∀ p b, g p b = true → v p = b) : Mixed v := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p,hp⟩ := hasPos_sound a
  obtain ⟨q,hq⟩ := hasPos_sound b
  exact ⟨p,q,by rw [ok p true hp, ok q false hq]; decide⟩

def stable (x y z : Occ) : Bool := z == x || z == y || lit z / 2 != lit x / 2
def mark (x z : Occ) (b : Bool) : Bool := stable x (parent x) z &&
  ((ev (edgeModel x) (lit z) != (z == x)) == b)

set_option maxHeartbeats 2000000 in
theorem deletions : ∀ r d : Row, d ≠ r →
    both (fun p b => ev (dropModel r) (lit (d,p)) == b) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem edges : ∀ (r : Row) (p : Pos), (r,p) ≠ parent (r,p) →
    ∀ d : Row, both (fun q b => mark (r,p) (d,q) b) = true := by decide +kernel

theorem mark_sound (slot : Occ → ℕ)
    (compat : ∀ z t, slot z = slot t → lit z / 2 = lit t / 2) {x z : Occ} {b : Bool}
    (different : slot x ≠ slot (parent x)) (h : mark x z b = true) :
    (ev (edgeModel x) (lit z) != (slot z == slot x)) = b := by
  obtain ⟨safe,hval⟩ := Bool.and_eq_true_iff.mp h
  have sw : (slot z == slot x) = (z == x) := by
    by_cases e : z = x
    · simp [e]
    · have hn : slot z ≠ slot x := by
        intro he
        have ht := compat z x he
        by_cases ep : z = parent x
        · exact different (ep ▸ he.symm)
        · simp [stable,e,ep,ht] at safe
      simp [e,hn]
  rw [sw]
  exact beq_iff_eq.mp hval

def Good (F : List (List ℕ)) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p, p < (F.getD c []).length ∧ ∃ q, q < (F.getD c []).length ∧
    ev A ((F.getD c []).getD p 0) ≠ ev A ((F.getD c []).getD q 0)

def src (F : List (List ℕ)) (i : Fin F.length) (p : Pos) := (F.getD i []).getD p 0

theorem read_map {s t : List ℕ} {h : ℕ → ℕ} (eqn : s.map h = t) {p : ℕ} (hp : p < s.length) :
    h (s.getD p 0) = t.getD p 0 := by
  subst t
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ (by simpa using hp)]
  simp

theorem impossible (F : List (List ℕ)) (f : ℕ → ℕ)
    (bad : ¬ ∃ A, ∀ c, c < F.length → Good F A c)
    (maps : ∀ c, c < F.length → ∃ d, d < base.length ∧ (F.getD c []).map (image f) = base.getD d [])
    (used : ∀ v, v < F.length → ∃ c, c < F.length ∧ ∃ p, p < (F.getD c []).length ∧
      (F.getD c []).getD p 0 / 2 = v) (cap : F.length ≤ 60) : False := by
  classical
  have chooseRow (i : Fin F.length) : ∃ r : Row, (F.getD i []).map (image f) = base.getD r [] := by
    obtain ⟨d,hd,eqn⟩ := maps i i.isLt
    exact ⟨⟨d,hd⟩,eqn⟩
  choose g hg using chooseRow
  have width (i : Fin F.length) : (F.getD i []).length = 3 := by
    simpa only [List.length_map, widths] using congrArg List.length (hg i)
  have mapped (i : Fin F.length) (p : Pos) : image f (src F i p) = lit (g i,p) :=
    (read_map (hg i) (by rw [width]; exact p.isLt)).trans (lits (g i) p)
  have absurdA (A : ℕ → Bool) (ok : ∀ i : Fin F.length, Mixed (fun p => ev A (src F i p))) : False := by
    apply bad
    refine ⟨A, fun c hc => ?_⟩
    let i : Fin F.length := ⟨c,hc⟩
    obtain ⟨p,q,hn⟩ := ok i
    have bound (j : Pos) : j.val < (F.getD i []).length := by rw [width]; exact j.isLt
    exact ⟨p,bound p,q,bound q,hn⟩
  have surj : Function.Surjective g := by
    intro r
    by_contra miss
    apply absurdA (fun v => ev (dropModel r) (f v))
    intro i
    have ok := deletions r (g i) (fun e => miss ⟨i,e⟩)
    apply both_sound ok
    intro p b hb
    rw [ev_pull, mapped]
    exact beq_iff_eq.mp hb
  have lower := Fintype.card_le_of_surjective g surj
  simp only [Fintype.card_fin] at lower
  have bij := (Fintype.bijective_iff_surjective_and_card g).2
    ⟨surj, by simpa only [Fintype.card_fin] using Nat.le_antisymm cap lower⟩
  let e := Equiv.ofBijective g bij
  let slot (z : Occ) := src F (e.symm z.1) z.2 / 2
  have atImage (z : Occ) : image f (src F (e.symm z.1) z.2) = lit z := by
    have h := mapped (e.symm z.1) z.2
    change _ = lit (e (e.symm z.1), z.2) at h
    simpa only [Equiv.apply_symm_apply] using h
  have compat (z t : Occ) (h : slot z = slot t) : lit z / 2 = lit t / 2 := by
    rw [← atImage z, ← atImage t, image_var, image_var]
    exact congrArg (fun u => f u / 2) h
  have same (x : Occ) : slot x = slot (parent x) := by
    by_cases h : x = parent x
    · exact congrArg slot h
    by_contra different
    let A := fun v => ev (edgeModel x) (f v) != (v == slot x)
    have mix (r : Row) : Mixed (fun p => ev A (src F (e.symm r) p)) := by
      apply both_sound (edges x.1 x.2 h r)
      intro p b hb
      change ev (fun v => ev (edgeModel x) (f v) != (v == slot x)) (src F (e.symm r) p) = b
      rw [ev_flip, ev_pull, atImage (r,p)]
      exact mark_sound slot compat different hb
    exact absurdA A (fun i => by simpa only [Equiv.symm_apply_apply] using mix (e i))
  have toRep (z : Occ) : slot z = slot (rep (grp z)) := by
    rw [← roots z.1 z.2]
    exact (same z).trans ((same (parent z)).trans
      ((same (parent (parent z))).trans (same (parent (parent (parent z))))))
  have hit (v : Fin F.length) : ∃ k : Fin 49, slot (rep k) = v.val := by
    obtain ⟨c,hc,p,hp,hv⟩ := used v v.isLt
    let i : Fin F.length := ⟨c,hc⟩
    have hp' : p < 3 := by rw [← width i]; exact hp
    let z : Occ := (e i, ⟨p,hp'⟩)
    refine ⟨grp z,(toRep z).symm.trans ?_⟩
    change src F (e.symm (e i)) _ / 2 = v.val
    rw [Equiv.symm_apply_apply]
    exact hv
  choose k hk using hit
  have kinj : Function.Injective k := by
    intro u v h
    exact Fin.ext ((hk u).symm.trans ((congrArg (fun j => slot (rep j)) h).trans (hk v)))
  have upper := Fintype.card_le_of_injective k kinj
  simp only [Fintype.card_fin] at upper
  omega

end PEqualNP.Outside.L_lib_25905

open PEqualNP.Outside.L_lib_25905 in
theorem PEqualNP.Outside.L_lib_25905 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[0, 2, 4], [7, 9, 11], [0, 10, 13], [10, 15, 16], [9, 19, 20], [22, 24, 27], [29, 31, 10], [9, 6, 18], [13, 2, 32], [35, 23, 36], [0, 39, 20], [3, 40, 12], [42, 44, 46], [18, 23, 48], [49, 51, 52], [54, 57, 33], [43, 59, 14], [61, 22, 31], [62, 23, 24], [64, 40, 30], [15, 17, 36], [13, 15, 67], [68, 70, 2], [36, 49, 67], [49, 73, 4], [45, 61, 41], [74, 64, 19], [19, 53, 2], [51, 27, 36], [75, 55, 23], [77, 29, 15], [7, 23, 79], [69, 37, 81], [11, 34, 31], [60, 14, 20], [26, 29, 30], [11, 35, 82], [5, 81, 71], [37, 7, 67], [33, 26, 84], [4, 21, 19], [87, 5, 21], [70, 31, 15], [20, 76, 51], [5, 34, 54], [23, 29, 27], [85, 81, 55], [15, 35, 47], [39, 63, 89], [88, 80, 63], [57, 41, 15], [27, 57, 79], [63, 8, 43], [72, 1, 82], [44, 66, 54], [33, 87, 15], [54, 63, 80], [42, 19, 85], [26, 53, 45], [59, 60, 75]] →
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
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 60) := by
  intro claimed
  obtain ⟨F,f,⟨⟨_,used⟩,bad,_,maps⟩,cap⟩ := claimed base rfl
  exact impossible F f bad maps used cap
