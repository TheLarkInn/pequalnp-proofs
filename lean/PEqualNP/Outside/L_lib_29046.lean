import PEqualNP.Defs
import Mathlib.Combinatorics.Colex

namespace PEqualNP.Outside.L_lib_29046

abbrev GThree (n : Finset ℕ) (e : ℕ → Finset ℕ) :=
  ∀ x ∈ n, (e x).card = 3 ∧ x ∉ e x ∧ e x ⊆ n

abbrev GRank (n F : Finset ℕ) (e : ℕ → Finset ℕ) (rk : ℕ → ℕ) :=
  ∀ x ∈ n, ∀ y ∈ e x, x ∉ F → y ∉ F → rk x < rk y

abbrev GReduced (n F : Finset ℕ) (e : ℕ → Finset ℕ) :=
  ∀ x ∈ n, ∀ y ∈ e x, (x ∉ F ∨ y ∉ F) → x ∈ e y ∨ ∃ w ∈ n, x ∈ e w ∧ y ∈ e w

abbrev GColor (n : Finset ℕ) (e : ℕ → Finset ℕ) (s t : ℕ) :=
  ∃ k : ℕ → Bool, k s ≠ k t ∧ ∀ x ∈ n, ∃ y ∈ e x, k y = k x

theorem rootPred {n F e rk x} (g : GThree n e) (h : GRank n F e rk)
    (rd : GReduced n F e) (xn : x ∈ n) (xf : x ∉ F) :
    ∃ w ∈ F, w ∈ n ∧ x ∈ e w := by
  classical
  let pre := n.filter (fun w => x ∈ e w)
  have non : pre.Nonempty := by
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (e x).card by rw [(g x xn).1]; decide)
    rcases rd x xn y hy (.inl xf) with rev | ⟨w,wn,wx,-⟩
    · exact ⟨y,Finset.mem_filter.mpr ⟨(g x xn).2.2 hy,rev⟩⟩
    · exact ⟨w,Finset.mem_filter.mpr ⟨wn,wx⟩⟩
  obtain ⟨w,wp,wh⟩ := Finset.exists_min_image pre rk non
  obtain ⟨wn,wx⟩ := Finset.mem_filter.mp wp
  by_contra! no
  have off (u) (un : u ∈ n) (ux : x ∈ e u) : u ∉ F := fun uf => no u uf un ux
  have wf := off w wn wx
  rcases rd w wn x wx (.inr xf) with rev | ⟨u,un,uw,ux⟩
  · have a := h w wn x wx wf xf
    have b := h x xn w rev xf wf
    omega
  · have a := h u un w uw (off u un ux) wf
    have b := wh u (Finset.mem_filter.mpr ⟨un,ux⟩)
    omega

theorem coreSizeBound {n F e rk} (g : GThree n e) (h : GRank n F e rk)
    (rd : GReduced n F e) (fn : F ⊆ n) : n.card ≤ 4 * F.card := by
  classical
  have sub : n ⊆ F ∪ F.biUnion e := by
    intro x xn
    by_cases xf : x ∈ F
    · exact Finset.mem_union_left _ xf
    · obtain ⟨w,wf,-,wx⟩ := rootPred g h rd xn xf
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,wf,wx⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have su : ∑ w ∈ F, (e w).card = F.card * 3 := by
    calc ∑ w ∈ F, (e w).card = ∑ _w ∈ F, 3 := Finset.sum_congr rfl fun w hw => (g w (fn hw)).1
      _ = _ := by simp
  have le' := Finset.card_biUnion_le (s := F) (t := e)
  omega

theorem singletonPrune {n F e rk s t x w} (g : GThree n e) (h : GRank n F e rk)
    (rd : GReduced n F e) (fn : F ⊆ n) (fc : F.card = 4) (sf : s ∈ F) (tf : t ∈ F)
    (xn : x ∈ n) (xf : x ∉ F) (wn : w ∈ n) (wx : x ∈ e w)
    (uni : ∀ v ∈ n, x ∈ e v → v = w) :
    ∃ d : ℕ → Finset ℕ, GThree (n.erase x) d ∧ GRank (n.erase x) F d rk ∧
      (GColor (n.erase x) d s t → GColor n e s t) := by
  classical
  have rev : w ∈ e x := by
    rcases rd w wn x wx (.inr xf) with rev | ⟨u,un,uw,ux⟩
    · exact rev
    · exact False.elim ((g w wn).2.1 (uni u un ux ▸ uw))
  have wf : w ∈ F := by
    by_contra nw
    have a := h w wn x wx nw xf
    have b := h x xn w rev xf nw
    omega
  have wnx : w ≠ x := fun he => xf (he ▸ wf)
  let d (u : ℕ) := if u = w then F.erase w else e u
  refine ⟨d, ?_, ?_, ?_⟩
  · intro u hum
    obtain ⟨ux,un⟩ := Finset.mem_erase.mp hum
    by_cases uw : u = w
    · subst u
      simp only [d, ite_true]
      refine ⟨by rw [Finset.card_erase_of_mem wf,fc], Finset.notMem_erase _ _, ?_⟩
      intro z hz
      have zf := Finset.mem_of_mem_erase hz
      exact Finset.mem_erase.mpr ⟨fun zx => xf (zx ▸ zf),fn zf⟩
    · simp only [d, ite_eq_right uw]
      refine ⟨(g u un).1,(g u un).2.1,?_⟩
      intro z hz
      exact Finset.mem_erase.mpr ⟨fun zx => uw (uni u un (zx ▸ hz)),(g u un).2.2 hz⟩
  · intro u hum v uv uf vf
    exact h u (Finset.mem_of_mem_erase hum) v (by simpa [d,ne_of_mem_of_not_mem wf uf |>.symm] using uv) uf vf
  · rintro ⟨k, sep, step⟩
    let b (u : ℕ) := if u = x then k w else k u
    have bfix (u : ℕ) (ux : u ≠ x) : b u = k u := ite_eq_right ux
    have bx : b x = k w := ite_eq_left rfl
    refine ⟨b,by simpa only [bfix s (ne_of_mem_of_not_mem sf xf), bfix t (ne_of_mem_of_not_mem tf xf)] using sep,?_⟩
    intro u un
    by_cases ux : u = x
    · subst u
      exact ⟨w,rev,(bfix w wnx).trans bx.symm⟩
    by_cases uw : u = w
    · subst u
      exact ⟨x,wx,bx.trans (bfix w wnx).symm⟩
    obtain ⟨v,hv,eq⟩ := step u (Finset.mem_erase.mpr ⟨ux,un⟩)
    have uv : v ∈ e u := by simpa [d,uw] using hv
    have vx : v ≠ x := fun he => uw (uni u un (he ▸ uv))
    exact ⟨v,uv,by simpa only [bfix v vx,bfix u ux] using eq⟩

theorem colorClip {n F V X e s t} (g : GThree n e)
    (xv : X ⊆ V) (roots : (X ∩ F).card ≤ 2)
    (past : ∀ y ∈ V, y ∉ F → ∀ w ∈ n, y ∈ e w → w ∈ V)
    (sep : ¬ (s ∈ X ↔ t ∈ X))
    (yes : ∀ w ∈ X, ∃ y ∈ e w, y ∈ X)
    (no : ∀ w ∈ V, w ∉ X → e w ⊆ V → ∃ y ∈ e w, y ∉ X) :
    GColor n e s t := by
  classical
  refine ⟨fun w => decide (w ∈ X),?_,?_⟩
  · intro eq
    by_cases hs : s ∈ X <;> by_cases ht : t ∈ X <;> simp_all
  intro w wn
  by_cases wx : w ∈ X
  · obtain ⟨y,wy,yx⟩ := yes w wx
    exact ⟨y,wy,by simp [yx,wx]⟩
  suffices hh : ¬ e w ⊆ X by
    obtain ⟨y,wy,yx⟩ := Finset.not_subset.mp hh
    exact ⟨y,wy,by simp [yx,wx]⟩
  intro sub
  by_cases wv : w ∈ V
  · obtain ⟨y,wy,out⟩ := no w wv wx (sub.trans xv)
    exact out (sub wy)
  have eb : e w ⊆ X ∩ F := by
    intro y ye
    have yx := sub ye
    refine Finset.mem_inter.mpr ⟨yx,?_⟩
    by_contra yf
    exact wv (past y (xv yx) yf w wn ye)
  have le := Finset.card_le_card eb
  rw [(g w wn).1] at le
  omega

theorem colorIndices {n e k r} {a : ℕ → Finset ℕ} {f : ℕ → ℕ} {m : Finset ℕ}
    (g : GThree n e) (rk : r ≤ k) (sk : 0 < k) (tk : 1 < k)
    (inj : Set.InjOn f (Finset.range k)) (inside : ∀ i < k, f i ∈ n)
    (row : ∀ i < k, a i ⊆ Finset.range k ∧ ∀ j < k, j ∈ a i ↔ f j ∈ e (f i))
    (past : ∀ i < k, r ≤ i → ∀ w ∈ n, f i ∈ e w → ∃ j < k, f j = w)
    (mk : m ⊆ Finset.range k) (cap : (m ∩ Finset.range r).card ≤ 2)
    (sep : ¬ (0 ∈ m ↔ 1 ∈ m))
    (yes : ∀ i ∈ m, ∃ j ∈ a i, j ∈ m)
    (no : ∀ i < k, i ∉ m → (a i).card = 3 → ∃ j ∈ a i, j ∉ m) :
    GColor n e (f 0) (f 1) := by
  classical
  let V := (Finset.range k).image f
  let F := (Finset.range r).image f
  let X := m.image f
  have inX (i) (ik : i < k) : f i ∈ X ↔ i ∈ m := by
    refine ⟨?_,fun h => Finset.mem_image_of_mem f h⟩
    rintro h
    obtain ⟨j,jm,eq⟩ := Finset.mem_image.mp h
    exact inj (mk jm) (Finset.mem_range.mpr ik) eq ▸ jm
  have xv : X ⊆ V := Finset.image_subset_image mk
  have cp : X ∩ F ⊆ (m ∩ Finset.range r).image f := by
    intro x h
    obtain ⟨xm,xf⟩ := Finset.mem_inter.mp h
    obtain ⟨i,ir,rfl⟩ := Finset.mem_image.mp xf
    have im := (inX i (lt_of_lt_of_le (Finset.mem_range.mp ir) rk)).mp xm
    exact Finset.mem_image_of_mem f (Finset.mem_inter.mpr ⟨im,ir⟩)
  apply colorClip (F := F) (V := V) (X := X) g xv
    (((Finset.card_le_card cp).trans Finset.card_image_le).trans cap)
  · intro y yv yf w wn wy
    obtain ⟨i,ik,rfl⟩ := Finset.mem_image.mp yv
    have ir : r ≤ i := by
      by_contra! h
      exact yf (Finset.mem_image_of_mem f (Finset.mem_range.mpr h))
    obtain ⟨j,jk,rfl⟩ := past i (Finset.mem_range.mp ik) ir w wn wy
    exact Finset.mem_image_of_mem f (Finset.mem_range.mpr jk)
  · simpa only [inX 0 sk,inX 1 tk] using sep
  · intro w wx
    obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp wx
    obtain ⟨j,ij,jm⟩ := yes i im
    exact ⟨f j,((row i (Finset.mem_range.mp (mk im))).2 j (Finset.mem_range.mp (mk jm))).mp ij,
      Finset.mem_image_of_mem f jm⟩
  · intro w wv wx sub
    obtain ⟨i,ik,rfl⟩ := Finset.mem_image.mp wv
    have il := Finset.mem_range.mp ik
    have eq : (a i).image f = e (f i) := by
      ext y
      constructor
      · intro h
        obtain ⟨j,ji,rfl⟩ := Finset.mem_image.mp h
        exact ((row i il).2 j (Finset.mem_range.mp ((row i il).1 ji))).mp ji
      · intro h
        obtain ⟨j,jk,rfl⟩ := Finset.mem_image.mp (sub h)
        exact Finset.mem_image_of_mem f (((row i il).2 j (Finset.mem_range.mp jk)).mpr h)
    have three : (a i).card = 3 := by
      rw [← Finset.card_image_of_injOn (inj.mono (by exact (row i il).1)),eq,(g (f i) (inside i il)).1]
    obtain ⟨j,ij,out⟩ := no i il (fun h => wx ((inX i il).mpr h)) three
    have jl := Finset.mem_range.mp ((row i il).1 ij)
    exact ⟨f j,((row i il).2 j jl).mp ij,fun h => out ((inX j jl).mp h)⟩

theorem capIndex {n e k r} {a : ℕ → Finset ℕ} {f : ℕ → ℕ}
    (g : GThree n e) (inj : Set.InjOn f (Finset.range k)) (inside : ∀ i < k, f i ∈ n)
    (row : ∀ i < k, a i ⊆ Finset.range k ∧ ∀ j < k, j ∈ a i ↔ f j ∈ e (f i))
    (past : ∀ i < k, r ≤ i → ∀ w ∈ n, f i ∈ e w → ∃ j < k, f j = w)
    (i : ℕ) (ik : i < k) (ri : r ≤ i)
    (rd : ∀ y ∈ e (f i), f i ∈ e y ∨ ∃ w ∈ n, f i ∈ e w ∧ y ∈ e w) :
    3 - (a i).card ≤ ∑ j ∈ (Finset.range k).filter (fun j => i ∈ a j), (3 - (a j).card) := by
  classical
  let V := (Finset.range k).image f
  let P := (Finset.range k).filter (fun j => i ∈ a j)
  have seen (y) : y ∈ V ↔ ∃ z < k, f z = y := by simp [V]
  have img (j) (jk : j < k) : (a j).image f = e (f j) ∩ V := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have zk := Finset.mem_range.mp ((row j jk).1 hz)
      exact Finset.mem_inter.mpr ⟨((row j jk).2 z zk).mp hz,(seen _).mpr ⟨z,zk,rfl⟩⟩
    · intro hy
      obtain ⟨ye,yv⟩ := Finset.mem_inter.mp hy
      obtain ⟨z,zk,rfl⟩ := (seen _).mp yv
      exact Finset.mem_image_of_mem f (((row j jk).2 z zk).mpr ye)
  have calcCard (j) (jk : j < k) : (e (f j) \ V).card = 3 - (a j).card := by
    have eq := Finset.card_sdiff_add_card_inter (e (f j)) V
    rw [← img j jk,Finset.card_image_of_injOn (inj.mono (by exact (row j jk).1)),(g (f j) (inside j jk)).1] at eq
    omega
  have su : e (f i) \ V ⊆ P.biUnion (fun j => e (f j) \ V) := by
    intro y hy
    obtain ⟨ye,yv⟩ := Finset.mem_sdiff.mp hy
    rcases rd y ye with rev | ⟨w,wn,wi,wy⟩
    · exact False.elim (yv ((seen _).mpr (past i ik ri y ((g (f i) (inside i ik)).2.2 ye) rev)))
    · obtain ⟨j,jk,rfl⟩ := past i ik ri w wn wi
      have jp : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jk,((row j jk).2 i ik).mpr wi⟩
      exact Finset.mem_biUnion.mpr ⟨j,jp,Finset.mem_sdiff.mpr ⟨wy,yv⟩⟩
  have le := (Finset.card_le_card su).trans Finset.card_biUnion_le
  rw [calcCard i ik,Finset.sum_congr rfl (fun j hj => calcCard j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))] at le
  exact le

structure Prefix4 (n F : Finset ℕ) (e : ℕ → Finset ℕ) (s t k : ℕ)
    (a : ℕ → Finset ℕ) (f : ℕ → ℕ) : Prop where
  size : 4 ≤ k
  roots : (Finset.range 4).image f = F
  src : f 0 = s
  dst : f 1 = t
  inj : Set.InjOn f (Finset.range k)
  inside : ∀ i < k, f i ∈ n
  row : ∀ i < k, a i ⊆ Finset.range k ∧ ∀ j < k, j ∈ a i ↔ f j ∈ e (f i)
  past : ∀ i < k, 4 ≤ i → ∀ w ∈ n, f i ∈ e w → ∃ j < k, f j = w

structure Fits4 (k : ℕ) (a : ℕ → Finset ℕ) (p q : Finset ℕ) : Prop where
  inP : p ⊆ Finset.range k
  inQ : q ⊆ Finset.range 4
  psize : 2 ≤ p.card
  low : ∀ j ∈ p, (a j).card < 3
  domP : ∀ j ∈ p, j ∈ q ∨ ∃ l ∈ p, j ∈ a l
  domQ : ∀ j ∈ q, (j ∈ p ∧ 2 ≤ j) ∨ (j ∉ p ∧ ∃ l ∈ p, j ∈ a l)
  cap : 3 ≤ q.card + ∑ j ∈ p, (2 - (a j).card)

def newRows4 (k : ℕ) (a : ℕ → Finset ℕ) (p q : Finset ℕ) (i : ℕ) :=
  if i = k then q else if i ∈ p then insert k (a i) else a i

theorem extendPrefix {n F e r s t k a f}
    (g : GThree n e) (rk : GRank n F e r) (rd : GReduced n F e)
    (two : ∀ u ∈ n, ∀ v ∈ e u, u ∈ e v → u = s → v = t)
    (two' : ∀ u ∈ n, ∀ v ∈ e u, u ∈ e v → u = t → v = s)
    (multi : ∀ x ∈ n, x ∉ F → ∃ w ∈ n, ∃ v ∈ n, x ∈ e w ∧ x ∈ e v ∧ w ≠ v)
    (state : Prefix4 n F e s t k a f) (missing : ∃ i < k, (a i).card < 3) :
    ∃ p q f', Fits4 k a p q ∧ Prefix4 n F e s t (k + 1) (newRows4 k a p q) f' := by
  classical
  obtain ⟨hk,roots,src,dst,inj,inside,row,past⟩ := state
  obtain ⟨i,hi,low⟩ := missing
  let V := (Finset.range k).image f
  have seen (z : ℕ) : z ∈ V ↔ ∃ j < k, f j = z := by simp [V]
  have rootSeen : F ⊆ V := by
    rw [← roots]
    exact Finset.image_subset_image (Finset.range_mono hk)
  have sf : s ∈ F := by rw [← src,← roots]; exact Finset.mem_image_of_mem f (by decide)
  have tf : t ∈ F := by rw [← dst,← roots]; exact Finset.mem_image_of_mem f (by decide)
  have img (j) (hj : j < k) : (a j).image f = e (f j) ∩ V := by
    ext z
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨l,hl,rfl⟩
      have lt := Finset.mem_range.mp ((row j hj).1 hl)
      exact ⟨((row j hj).2 l lt).1 hl, (seen _).2 ⟨l,lt,rfl⟩⟩
    · rintro ⟨he,hv⟩
      obtain ⟨l,lt,rfl⟩ := (seen _).1 hv
      exact ⟨l,((row j hj).2 l lt).2 he,rfl⟩
  have cards (j) (hj : j < k) : (a j).card = (e (f j) ∩ V).card := by
    rw [← img j hj, Finset.card_image_of_injOn (inj.mono (by exact (row j hj).1))]
  have rem : (n \ V).Nonempty := by
    by_contra! h
    have sub : n ⊆ V := by simpa using h
    have eq := Finset.inter_eq_left.mpr ((g (f i) (inside i hi)).2.2.trans sub)
    rw [cards i hi,eq,(g _ (inside i hi)).1] at low
    omega
  obtain ⟨x,hx,minr⟩ := Finset.exists_min_image _ r rem
  obtain ⟨xn,xv⟩ := Finset.mem_sdiff.mp hx
  have xo : x ∉ F := fun h => xv (rootSeen h)
  have pred (w) (wn : w ∈ n) (wx : x ∈ e w) : w ∈ V := by
    by_contra out
    have m := minr w (Finset.mem_sdiff.mpr ⟨wn,out⟩)
    have lt := rk w wn x wx (fun h => out (rootSeen h)) xo
    omega
  let p := (Finset.range k).filter (fun j => x ∈ e (f j))
  let q := (Finset.range 4).filter (fun j => f j ∈ e x)
  have pre (w) (wn : w ∈ n) (wx : x ∈ e w) : ∃ j ∈ p, f j = w := by
    obtain ⟨j,jk,rfl⟩ := (seen _).1 (pred w wn wx)
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jk,wx⟩,rfl⟩
  have ix (j) (jk : j < k) (edge : f j ∈ e x) : j < 4 := by
    by_contra! hn
    exact xv ((seen x).2 (past j jk hn x xn edge))
  have pi (j) (hj : j ∈ p) := Finset.mem_filter.mp hj
  have qi (j) (hj : j ∈ q) := Finset.mem_filter.mp hj
  have bound (j) (hj : j ∈ p) : (a j).card < 3 := by
    have jk := Finset.mem_range.mp (pi j hj).1
    rw [cards j jk, ← (g _ (inside j jk)).1]
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,fun h =>
      xv (Finset.mem_inter.mp (h.symm ▸ (pi j hj).2)).2⟩
  have domP (v) (h : ∃ w ∈ n, x ∈ e w ∧ v ∈ e w) : ∃ j ∈ p, v ∈ e (f j) := by
    obtain ⟨w,wn,wx,wv⟩ := h
    obtain ⟨j,hj,rfl⟩ := pre w wn wx
    exact ⟨j,hj,wv⟩
  have noPair (j) (pj : j ∈ p) (qj : j ∈ q) : 2 ≤ j := by
    have jn := inside j (Finset.mem_range.mp (pi j pj).1)
    by_contra! lt
    rcases (show j = 0 ∨ j = 1 by omega) with hj | hj
    · exact xo (two _ jn _ (pi j pj).2 (qi j qj).2 (hj ▸ src) ▸ tf)
    · exact xo (two' _ jn _ (pi j pj).2 (qi j qj).2 (hj ▸ dst) ▸ sf)
  have fits : Fits4 k a p q := by
    refine ⟨Finset.filter_subset _ _,Finset.filter_subset _ _,?_,bound,?_,?_,?_⟩
    · obtain ⟨w,wn,v,vn,wx,vx,wv⟩ := multi x xn xo
      obtain ⟨j,jp,rfl⟩ := pre w wn wx
      obtain ⟨l,lp,rfl⟩ := pre v vn vx
      exact Finset.one_lt_card.mpr ⟨j,jp,l,lp,fun he => wv (congrArg f he)⟩
    · intro j hj
      have jk := Finset.mem_range.mp (pi j hj).1
      rcases rd _ (inside j jk) x (pi j hj).2 (.inr xo) with rev | ⟨w,wn,wj,wx⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ix j jk rev),rev⟩)
      · obtain ⟨l,hl,rfl⟩ := pre w wn wx
        exact Or.inr ⟨l,hl,((row l (Finset.mem_range.mp (pi l hl).1)).2 j jk).2 wj⟩
    · intro j hj
      by_cases h : j ∈ p
      · exact Or.inl ⟨h,noPair j h hj⟩
      refine Or.inr ⟨h,?_⟩
      have jk := Finset.mem_range.mp (qi j hj).1
      rcases rd x xn _ (qi j hj).2 (.inl xo) with rev | dom
      · exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rev⟩))
      · obtain ⟨l,hl,le⟩ := domP _ dom
        exact ⟨l,hl,((row l (Finset.mem_range.mp (pi l hl).1)).2 j (by omega)).2 le⟩
    · have qiImg : q.image f = e x ∩ V := by
        ext z
        constructor
        · intro hz
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_inter.mpr ⟨(qi j hj).2,(seen _).2 ⟨j,lt_of_lt_of_le (Finset.mem_range.mp (qi j hj).1) hk,rfl⟩⟩
        · intro h
          obtain ⟨hz,hv⟩ := Finset.mem_inter.mp h
          obtain ⟨j,jk,rfl⟩ := (seen _).1 hv
          exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ix j jk hz),hz⟩,rfl⟩
      have subQ : q ⊆ Finset.range k := fun j hj =>
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (qi j hj).1) hk)
      have cq : (e x ∩ V).card = q.card := qiImg ▸ Finset.card_image_of_injOn (inj.mono (by exact subQ))
      let extra (j : ℕ) := (e (f j) \ V).erase x
      have cap (j) (hj : j ∈ p) : (extra j).card = 2 - (a j).card := by
        have jk := Finset.mem_range.mp (pi j hj).1
        have xm := Finset.mem_sdiff.mpr ⟨(pi j hj).2,xv⟩
        have h := Finset.card_sdiff_add_card_inter (e (f j)) V
        rw [← cards j jk,(g _ (inside j jk)).1] at h
        dsimp [extra]
        rw [Finset.card_erase_of_mem xm]
        omega
      have sub : e x \ V ⊆ p.biUnion extra := by
        intro y hy
        obtain ⟨xy,yv⟩ := Finset.mem_sdiff.mp hy
        rcases rd x xn y xy (.inl xo) with rev | dom
        · exact False.elim (yv (pred y ((g x xn).2.2 xy) rev))
        obtain ⟨j,hj,jy⟩ := domP y dom
        have ne : y ≠ x := by intro h; exact (g x xn).2.1 (h ▸ xy)
        exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_erase.mpr ⟨ne,Finset.mem_sdiff.mpr ⟨jy,yv⟩⟩⟩
      have le := (Finset.card_le_card sub).trans Finset.card_biUnion_le
      rw [Finset.sum_congr rfl cap] at le
      have h := Finset.card_sdiff_add_card_inter (e x) V
      rw [cq,(g x xn).1] at h
      omega
  let f' (j : ℕ) := if j = k then x else f j
  have old (j) (hj : j < k) : f' j = f j := ite_eq_right (by omega)
  have fresh : f' k = x := ite_eq_left rfl
  have diff (j) (hj : j < k) : f j ≠ x := fun he => xv ((seen x).2 ⟨j,hj,he⟩)
  refine ⟨p,q,f',fits,⟨by omega,?_,(old 0 (by omega)).trans src,(old 1 (by omega)).trans dst,?_,?_,?_,?_⟩⟩
  · rw [← roots]
    exact Finset.image_congr (fun j hj => old j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk))
  · intro j hj l hl he
    change j ∈ Finset.range (k+1) at hj
    change l ∈ Finset.range (k+1) at hl
    simp only [Finset.mem_range] at hj hl
    by_cases jl : j < k
    · by_cases ll : l < k
      · exact inj (Finset.mem_range.mpr jl) (Finset.mem_range.mpr ll) (by simpa [old _ jl,old _ ll] using he)
      · have eq : l = k := by omega
        subst l
        exact False.elim (diff j jl (by simpa [old _ jl,fresh] using he))
    · have eq : j = k := by omega
      subst j
      by_cases ll : l < k
      · exact False.elim (diff l ll (by simpa [old _ ll,fresh] using he.symm))
      · omega
  · intro j hj
    rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with jl | heq
    · rw [old j jl]; exact inside j jl
    · subst j; rwa [fresh]
  · intro j hj
    have subQ : q ⊆ Finset.range (k+1) := fits.inQ.trans (Finset.range_mono (by omega))
    rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with jl | heq
    · have subA : a j ⊆ Finset.range (k+1) := (row j jl).1.trans (Finset.range_mono (by omega))
      constructor
      · simp only [newRows4,ite_eq_right (Nat.ne_of_lt jl)]
        split
        · exact Finset.insert_subset (Finset.mem_range.mpr (by omega)) subA
        · exact subA
      · intro l hl
        rw [old j jl]
        rcases Nat.lt_or_eq_of_le (by omega : l ≤ k) with ll | heq
        · by_cases b : j ∈ p <;> simpa [newRows4,Nat.ne_of_lt jl,b,Nat.ne_of_lt ll,old l ll] using (row j jl).2 l ll
        · subst l
          have nk : k ∉ a j := fun h => (Nat.lt_irrefl k) (Finset.mem_range.mp ((row j jl).1 h))
          by_cases h : x ∈ e (f j) <;> simp [newRows4,Nat.ne_of_lt jl,fresh,p,jl,nk,h]
    · subst j
      simp only [newRows4,fresh]
      refine ⟨subQ,?_⟩
      intro l hl
      rcases Nat.lt_or_eq_of_le (by omega : l ≤ k) with ll | heq
      · simpa [q,old l ll] using ix l ll
      · subst l
        simp [q,Nat.not_lt.mpr hk,fresh,(g x xn).2.1]
  · intro j hj h4 w wn edge
    rcases Nat.lt_or_eq_of_le (by omega : j ≤ k) with jl | heq
    · rw [old j jl] at edge
      obtain ⟨l,ll,eq⟩ := past j jl h4 w wn edge
      exact ⟨l,by omega,(old l ll).trans eq⟩
    · subst j
      rw [fresh] at edge
      obtain ⟨l,ll,eq⟩ := (seen w).1 (pred w wn edge)
      exact ⟨l,by omega,(old l ll).trans eq⟩

structure BadWorld4 where
  n : Finset ℕ
  F : Finset ℕ
  e : ℕ → Finset ℕ
  r : ℕ → ℕ
  s : ℕ
  t : ℕ
  graph : GThree n e
  ranked : GRank n F e r
  reduced : GReduced n F e
  two : ∀ u ∈ n, ∀ v ∈ e u, u ∈ e v → u = s → v = t
  two' : ∀ u ∈ n, ∀ v ∈ e u, u ∈ e v → u = t → v = s
  multi : ∀ x ∈ n, x ∉ F → ∃ w ∈ n, ∃ v ∈ n, x ∈ e w ∧ x ∈ e v ∧ w ≠ v
  bad : ¬ GColor n e s t

def Real4 (k : ℕ) (a : ℕ → Finset ℕ) : Prop :=
  ∃ (w : BadWorld4) (f : ℕ → ℕ), Prefix4 w.n w.F w.e w.s w.t k a f

theorem realExtRows {k a b} (re : Real4 k a) (eq : ∀ i < k, a i = b i) : Real4 k b := by
  obtain ⟨w,f,st⟩ := re
  exact ⟨w,f,{ st with row := fun i hi => eq i hi ▸ st.row i hi }⟩

theorem realNext {k a} (re : Real4 k a) (low : ∃ i < k, (a i).card < 3) :
    ∃ p q, Fits4 k a p q ∧ Real4 (k + 1) (newRows4 k a p q) := by
  obtain ⟨w,f,st⟩ := re
  obtain ⟨p,q,f',fit,st'⟩ := extendPrefix w.graph w.ranked w.reduced w.two w.two' w.multi st low
  exact ⟨p,q,fit,w,f',st'⟩

theorem realMask {k a m} (re : Real4 k a)
    (mk : m ⊆ Finset.range k) (cap : (m ∩ Finset.range 4).card ≤ 2)
    (sep : ¬ (0 ∈ m ↔ 1 ∈ m)) (yes : ∀ i ∈ m, ∃ j ∈ a i, j ∈ m)
    (no : ∀ i < k, i ∉ m → (a i).card = 3 → ∃ j ∈ a i, j ∉ m) : False := by
  obtain ⟨w,f,st⟩ := re
  have sz := st.size
  have col := colorIndices w.graph sz (by omega) (by omega) st.inj st.inside st.row st.past mk cap sep yes no
  exact w.bad (by simpa only [st.src,st.dst] using col)

theorem realCap {k a} (re : Real4 k a) (i : ℕ) (ik : i < k) (ri : 4 ≤ i) :
    3 - (a i).card ≤ ∑ j ∈ (Finset.range k).filter (fun j => i ∈ a j), (3 - (a j).card) := by
  obtain ⟨w,f,st⟩ := re
  have off : f i ∉ w.F := by
    rw [← st.roots]
    rintro h
    obtain ⟨j,jr,eq⟩ := Finset.mem_image.mp h
    have jl := Finset.mem_range.mp jr
    have jk := jl.trans_le st.size
    have ji := st.inj (Finset.mem_range.mpr jk) (Finset.mem_range.mpr ik) eq
    omega
  exact capIndex w.graph st.inj st.inside st.row st.past i ik ri
    (fun y hy => w.reduced (f i) (st.inside i ik) y hy (.inl off))

theorem realRow {k a} (re : Real4 k a) (i : ℕ) (ik : i < k) :
    a i ⊆ Finset.range k ∧ i ∉ a i ∧ (a i).card ≤ 3 := by
  obtain ⟨w,f,st⟩ := re
  have r := st.row i ik
  have g := w.graph (f i) (st.inside i ik)
  have sub : (a i).image f ⊆ w.e (f i) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    exact (r.2 j (Finset.mem_range.mp (r.1 hj))).mp hj
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (st.inj.mono (by exact r.1)),g.1] at le
  exact ⟨r.1,fun self => g.2.1 ((r.2 i ik).mp self),le⟩

theorem realNoPair {k a} (re : Real4 k a) (i j : ℕ) (ii : i < 2) (jl : 2 ≤ j) (jk : j < k) :
    ¬ (j ∈ a i ∧ i ∈ a j) := by
  obtain ⟨w,f,st⟩ := re
  have sz := st.size
  have ik : i < k := by omega
  rintro ⟨ij,ji⟩
  have h := ((st.row i ik).2 j jk).mp ij
  have h' := ((st.row j jk).2 i ik).mp ji
  rcases (show i = 0 ∨ i = 1 by omega) with he | he
  · have eq := w.two _ (st.inside i ik) _ h h' (he ▸ st.src)
    have u := st.inj (Finset.mem_range.mpr jk) (Finset.mem_range.mpr (by omega : 1 < k)) (eq.trans st.dst.symm)
    omega
  · have eq := w.two' _ (st.inside i ik) _ h h' (he ▸ st.dst)
    have u := st.inj (Finset.mem_range.mpr jk) (Finset.mem_range.mpr (by omega : 0 < k)) (eq.trans st.src.symm)
    omega

abbrev Full4 (n : Finset ℕ) :=
  ∀ (F : Finset ℕ) (e : ℕ → Finset ℕ) (r : ℕ → ℕ) (s t : ℕ),
    GThree n e → GRank n F e r → F ⊆ n → F.card = 4 → s ∈ F → t ∈ F → s ≠ t → GColor n e s t

theorem contract4 {n F e r s t x y} (g : GThree n e) (rk : GRank n F e r)
    (fn : F ⊆ n) (fc : F.card = 4) (sf : s ∈ F) (tf : t ∈ F) (st : s ≠ t)
    (hx : x ∈ n) (xy : y ∈ e x) (outside : x ∉ F ∨ y ∉ F)
    (back : x ∉ e y) (dom : ¬ ∃ w ∈ n, x ∈ e w ∧ y ∈ e w)
    (ih : ∀ m ⊂ n, Full4 m) : GColor n e s t := by
  classical
  let f (a : ℕ) := if a = x then y else a
  let m := n.erase x
  let d (a : ℕ) := (e a).image f
  let H := F.image f
  have hy := (g x hx).2.2 xy
  have ne : y ≠ x := fun h => (g x hx).2.1 (h ▸ xy)
  have mem (a) (ha : a ∈ n) : f a ∈ m := by by_cases h : a = x <;> simp [f,m,h,ne,hy,ha]
  have injF : Set.InjOn f F := by
    intro u hu v hv he
    change u ∈ F at hu
    change v ∈ F at hv
    simp only [f] at he
    split_ifs at he <;> grind only
  have dg : GThree m d := by
    intro a ham
    obtain ⟨ax,han⟩ := Finset.mem_erase.mp ham
    have nd := not_exists.mp dom a
    have inj : Set.InjOn f (e a) := by
      intro i hi j hj h
      change i ∈ e a at hi
      change j ∈ e a at hj
      simp only [f] at h
      split_ifs at h <;> grind only
    refine ⟨(Finset.card_image_of_injOn inj).trans (g a han).1,?_,?_⟩
    · rintro h
      obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
      by_cases zx : z = x
      · have ya : y = a := by simpa [f,zx] using eq
        exact back (ya ▸ (zx ▸ hz))
      · have za : z = a := by simpa [f,zx] using eq
        exact (g a han).2.1 (za ▸ hz)
    · intro b h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact mem z ((g a han).2.2 hz)
  have dr : GRank m H d r := by
    intro a ham b hab ao bo
    obtain ⟨ax,han⟩ := Finset.mem_erase.mp ham
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hab
    have fa : f a = a := ite_eq_right ax
    have an : a ∉ F := fun h => ao (fa ▸ (show f a ∈ H from Finset.mem_image_of_mem f h))
    have zn : z ∉ F := fun h => bo (Finset.mem_image_of_mem f h)
    have lt := rk a han z hz an zn
    by_cases zx : z = x
    · subst z
      have fy : f x = y := by simp [f]
      rw [fy] at bo ⊢
      have fy' : f y = y := ite_eq_right ne
      have yn : y ∉ F := fun h => bo (fy' ▸ (show f y ∈ H from Finset.mem_image_of_mem f h))
      exact lt_trans lt (rk x hx y xy zn yn)
    · simpa [f,zx] using lt
  have hm : H ⊆ m := by
    rintro a ha
    obtain ⟨b,bf,rfl⟩ := Finset.mem_image.mp ha
    exact mem b (fn bf)
  obtain ⟨col,diff,step⟩ := ih m (Finset.erase_ssubset hx) H d r (f s) (f t) dg dr hm
    ((Finset.card_image_of_injOn injF).trans fc) (Finset.mem_image_of_mem f sf) (Finset.mem_image_of_mem f tf)
    (fun eq => st (injF sf tf eq))
  refine ⟨fun a => col (f a),diff,?_⟩
  intro a ha
  by_cases ax : a = x
  · subst a
    exact ⟨y,xy,by simp [f]⟩
  obtain ⟨b,hb,eq⟩ := step a (Finset.mem_erase.mpr ⟨ax,ha⟩)
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hb
  exact ⟨z,hz,by simpa [f,ax] using eq⟩

theorem startTwin {n e s t a b} (g : GThree n e)
    (ab : b ∈ e a) (ba : a ∈ e b) (h : (s = a ∨ s = b) ∧ t ≠ a ∧ t ≠ b) :
    GColor n e s t := by
  classical
  let f := fun x : ℕ => decide (x = a ∨ x = b)
  refine ⟨f,by rcases h.1 with h1 | h1 <;> simp [f,h1,h.2.1,h.2.2],?_⟩
  intro x hx
  by_cases ha : x = a
  · subst x
    exact ⟨b,ab,by simp [f]⟩
  by_cases hb : x = b
  · subst x
    exact ⟨a,ba,by simp [f]⟩
  have exc : ¬ e x ⊆ {a,b} := by
    intro sub
    have le := Finset.card_le_card sub
    have hi := Finset.card_insert_le a {b}
    simp only [Finset.card_singleton] at hi
    rw [(g x hx).1] at le
    omega
  obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp exc
  exact ⟨y,hy,by simpa [f,ha,hb] using hn⟩

theorem startReal (w : BadWorld4) (fn : w.F ⊆ w.n) (fc : w.F.card = 4)
    (sf : w.s ∈ w.F) (tf : w.t ∈ w.F) (st : w.s ≠ w.t) : ∃ a, Real4 4 a := by
  classical
  let L := (w.F.erase w.s).erase w.t
  have ct : L.card = 2 := by
    dsimp [L]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨st.symm,tf⟩),Finset.card_erase_of_mem sf,fc]
  obtain ⟨c,d,cd,eq⟩ := Finset.card_eq_two.mp ct
  have cm : c ∈ L := by simp [eq]
  have dm : d ∈ L := by simp [eq]
  obtain ⟨ct',cs,cf⟩ := (show c ≠ w.t ∧ c ≠ w.s ∧ c ∈ w.F by simpa [L] using cm)
  obtain ⟨dt,ds,df⟩ := (show d ≠ w.t ∧ d ≠ w.s ∧ d ∈ w.F by simpa [L] using dm)
  let f (i : ℕ) := if i = 0 then w.s else if i = 1 then w.t else if i = 2 then c else d
  have inj : Set.InjOn f (Finset.range 4) := by
    intro i hi j hj ij
    change i ∈ Finset.range 4 at hi
    change j ∈ Finset.range 4 at hj
    simp only [Finset.mem_range] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [f]
  have rs (i) (hi : i < 4) : f i ∈ w.F := by interval_cases i <;> simp [f,sf,tf,cf,df]
  have fr : (Finset.range 4).image f = w.F := by
    apply Finset.eq_of_subset_of_card_le
    · rintro z hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact rs i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn inj,Finset.card_range,fc]
  let a (i) := (Finset.range 4).filter (fun j => f j ∈ w.e (f i))
  refine ⟨a,w,f,⟨by decide,fr,by simp [f],by simp [f],inj,fun i hi => fn (rs i hi),?_,?_⟩⟩
  · intro i hi
    exact ⟨Finset.filter_subset _ _,fun j hj => by simp [a,hj]⟩
  · intro i hi h
    omega

theorem solveFin4 (reject : ∀ a, ¬ Real4 4 a) (n : Finset ℕ) : Full4 n := by
  classical
  induction n using Finset.strongInductionOn with
  | _ n ih =>
    intro F e r s t g rk fn fc sf tf st
    by_cases rd : GReduced n F e
    swap
    · simp only [GReduced,not_forall,not_or,exists_prop] at rd
      obtain ⟨x,hx,y,xy,out,back,dom⟩ := rd
      exact contract4 g rk fn fc sf tf st hx xy out back dom ih
    by_contra bad
    have noS (u) (_ : u ∈ n) (v) (uv : v ∈ e u) (vu : u ∈ e v) (us : u = s) : v = t := by
      by_contra vt
      exact bad (startTwin g uv vu ⟨Or.inl us.symm,us ▸ st.symm,Ne.symm vt⟩)
    have noT (u) (_ : u ∈ n) (v) (uv : v ∈ e u) (vu : u ∈ e v) (ut : u = t) : v = s := by
      by_contra vs
      obtain ⟨f,h,step⟩ := startTwin g uv vu (s := t) (t := s) ⟨Or.inl ut.symm,ut ▸ st,Ne.symm vs⟩
      exact bad ⟨f,h.symm,step⟩
    have multi (x) (xn : x ∈ n) (xf : x ∉ F) : ∃ w ∈ n, ∃ v ∈ n, x ∈ e w ∧ x ∈ e v ∧ w ≠ v := by
      obtain ⟨w,-,wn,wx⟩ := rootPred g rk rd xn xf
      by_contra no
      have uni (v) (vn : v ∈ n) (vx : x ∈ e v) : v = w := by
        by_contra vw
        exact no ⟨v,vn,w,wn,vx,wx,vw⟩
      obtain ⟨d,dg,dr,lift⟩ := singletonPrune g rk rd fn fc sf tf xn xf wn wx uni
      exact bad (lift (ih _ (Finset.erase_ssubset xn) F d r s t dg dr
        (fun v vf => Finset.mem_erase.mpr ⟨fun e => xf (e ▸ vf),fn vf⟩) fc sf tf st))
    let w : BadWorld4 := ⟨n,F,e,r,s,t,g,rk,rd,noS,noT,multi,bad⟩
    obtain ⟨a,re⟩ := startReal w fn fc sf tf st
    exact reject a re

theorem colorWalk4 (N : List (List ℕ)) (A : ℕ → Bool)
    (bound : ∀ w, w < N.length → ∀ y ∈ N.getD w [], y < N.length)
    (step : ∀ w, w < N.length → ∃ y ∈ N.getD w [], A y = A w)
    (u : ℕ) (hu : u < N.length) :
    ∃ p : ℕ → ℕ, p 0 = u ∧ (∀ i, p (i + 1) ∈ N.getD (p i) []) ∧
      ∀ i, A (p i) = A u := by
  choose f hf using step
  let next (w : Fin N.length) : Fin N.length :=
    ⟨f w w.isLt,bound w w.isLt _ (hf w w.isLt).1⟩
  let p : ℕ → Fin N.length := Nat.rec ⟨u,hu⟩ (fun _ w => next w)
  have hedge (i : ℕ) : (p (i + 1)).val ∈ N.getD (p i).val [] := by
    change f (p i).val (p i).isLt ∈ N.getD (p i).val []
    exact (hf (p i).val (p i).isLt).1
  refine ⟨fun i => (p i).val,rfl,hedge,?_⟩
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    change A (f (p i).val (p i).isLt) = A u
    exact ((hf (p i).val (p i).isLt).2).trans ih

theorem finish4 (reject : ∀ a, ¬ Real4 4 a) : ∀ (N : List (List ℕ)) (s t c1 c2 : ℕ) (rk : ℕ → ℕ),
  (∀ w : ℕ, w < N.length → ∀ y : ℕ, y ∈ N.getD w [] → y < N.length) →
  s < N.length → t < N.length → s ≠ t →
  (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
     x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
  (∀ w y : ℕ, y ∈ N.getD w [] → w ≠ s → w ≠ t → w ≠ c1 → w ≠ c2 →
     y ≠ s → y ≠ t → y ≠ c1 → y ≠ c2 → rk w < rk y) →
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  classical
  intro N s t c1 c2 rk bound hs ht st three inc
  let n := Finset.range N.length
  choose a b d ha hb hd ab ad bd aw bw dw using three
  let e (x : ℕ) : Finset ℕ := if h : x < N.length then {a x h,b x h,d x h} else ∅
  have subset (x) (hx : x < N.length) (y) (hy : y ∈ e x) : y ∈ N.getD x [] := by
    simp only [e,dite_eq_left hx,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ha x hx
    · exact hb x hx
    · exact hd x hx
  have g : GThree n e := by
    intro x hx
    have h := Finset.mem_range.mp hx
    refine ⟨?_,?_,fun y hy => Finset.mem_range.mpr (bound x h y (subset x h y hy))⟩
    · simp [e,h,ab x h,ad x h,bd x h]
    · simp [e,h,(aw x h).symm,(bw x h).symm,(dw x h).symm]
  let K : Finset ℕ := {s,t,c1,c2}
  have small : (K ∩ n).card ≤ 4 := by
    have le := Finset.card_le_card (Finset.inter_subset_left (s₁ := K) (s₂ := n))
    have l1 := Finset.card_insert_le s {t,c1,c2}
    have l2 := Finset.card_insert_le t {c1,c2}
    have l3 := Finset.card_insert_le c1 {c2}
    dsimp [K] at le ⊢
    simp only [Finset.card_singleton] at l3
    omega
  have sn : s ∈ n := Finset.mem_range.mpr hs
  have tn : t ∈ n := Finset.mem_range.mpr ht
  have enough := Finset.card_le_card (Finset.insert_subset sn (g s sn).2.2)
  rw [Finset.card_insert_of_notMem (g s sn).2.1,(g s sn).1] at enough
  obtain ⟨F,KF,fn,fc⟩ := Finset.exists_subsuperset_card_eq (Finset.inter_subset_right (s₁ := K) (s₂ := n)) small enough
  have cover (w) (wn : w ∈ n) (wo : w ∉ F) : w ≠ s ∧ w ≠ t ∧ w ≠ c1 ∧ w ≠ c2 := by
    have kw : w ∉ K := fun h => wo (KF (Finset.mem_inter.mpr ⟨h,wn⟩))
    simpa [K] using kw
  have hr : GRank n F e rk := by
    intro w wn y hy wo yo
    obtain ⟨ws,wt,wc,wd⟩ := cover w wn wo
    obtain ⟨ys,yt,yc,yd⟩ := cover y ((g w wn).2.2 hy) yo
    exact inc w y (subset w (Finset.mem_range.mp wn) y hy) ws wt wc wd ys yt yc yd
  obtain ⟨f,hsplit,step⟩ := solveFin4 reject n F e rk s t g hr fn fc (KF (Finset.mem_inter.mpr ⟨by simp [K],sn⟩))
    (KF (Finset.mem_inter.mpr ⟨by simp [K],tn⟩)) st
  have hstep (w) (hw : w < N.length) : ∃ u ∈ N.getD w [], f u = f w := by
    obtain ⟨u,hu,eq⟩ := step w (Finset.mem_range.mpr hw)
    exact ⟨u,subset w hw u hu,eq⟩
  obtain ⟨p,hp,ep,cp⟩ := colorWalk4 N f bound hstep s hs
  obtain ⟨q,hq,eq,cq⟩ := colorWalk4 N f bound hstep t ht
  exact ⟨p,q,hp,hq,fun i => ⟨ep i,eq i⟩,fun i j he =>
    hsplit ((cp i).symm.trans ((congrArg f he).trans (cq j)))⟩

def decode4 (m : ℕ) : Finset ℕ := m.bitIndices.toFinset

def encode4 (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ i

theorem decodeEncode4 (S : Finset ℕ) : decode4 (encode4 S) = S :=
  Finset.toFinset_bitIndices_sum_two_pow S

theorem encodeDecode4 (m : ℕ) : encode4 (decode4 m) = m :=
  Finset.sum_toFinset_bitIndices_two_pow m

theorem decodeMem4 (m i : ℕ) : i ∈ decode4 m ↔ m.testBit i = true := by
  simp [decode4]

theorem encodeMem4 (S : Finset ℕ) (i : ℕ) : (encode4 S).testBit i = true ↔ i ∈ S := by
  rw [← decodeMem4,decodeEncode4]

theorem decodeInjective4 : Function.Injective decode4 := fun a b eq => by
  simpa only [encodeDecode4] using congrArg encode4 eq

theorem decodeAnd4 (a b : ℕ) : decode4 (a &&& b) = decode4 a ∩ decode4 b := by
  ext i
  simp [decodeMem4]

theorem decodeOr4 (a b : ℕ) : decode4 (a ||| b) = decode4 a ∪ decode4 b := by
  ext i
  simp [decodeMem4]

theorem decodeMinus4 (a b : ℕ) : decode4 (a ^^^ (a &&& b)) = decode4 a \ decode4 b := by
  ext i
  simp only [decodeMem4,Nat.testBit_xor,Nat.testBit_land,Finset.mem_sdiff]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem decodeZero4 : decode4 0 = ∅ := by decide

theorem decodeBit4 (i : ℕ) : decode4 (2 ^ i) = {i} := by
  rw [← decodeEncode4 {i}]
  simp [encode4]

theorem sumPow4 (k : ℕ) : (∑ i ∈ Finset.range k, 2 ^ i) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

theorem encodeBound4 {S : Finset ℕ} {k} (sub : S ⊆ Finset.range k) : encode4 S < 2 ^ k := by
  have lt := sumPow4 k
  have le : encode4 S ≤ ∑ i ∈ Finset.range k, 2 ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  omega

theorem setAndEq4 (a b : ℕ) : a &&& b = a ↔ decode4 a ⊆ decode4 b := by
  rw [← decodeInjective4.eq_iff,decodeAnd4,Finset.inter_eq_left]

theorem setAndNeZero4 (a b : ℕ) : a &&& b ≠ 0 ↔ ∃ j ∈ decode4 a, j ∈ decode4 b := by
  rw [← decodeInjective4.ne_iff,decodeAnd4,decodeZero4,← Finset.nonempty_iff_ne_empty]
  simp [Finset.Nonempty]

def flipBad4 (w : BadWorld4) : BadWorld4 :=
  {w with s := w.t, t := w.s, two := w.two', two' := w.two,
          bad := fun ⟨f,hs,step⟩ => w.bad ⟨f,hs.symm,step⟩}

theorem permuteStart4 {a} (h : Real4 4 a) (u : ℕ → ℕ) (inv : Function.Involutive u)
    (within : ∀ i < 4, u i < 4) (order : (u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 0)) :
    Real4 4 (fun i => (a (u i)).image u) := by
  classical
  obtain ⟨w,f,st⟩ := h
  let g (i) := f (u i)
  have heq : (Finset.range 4).image g = (Finset.range 4).image f := by
    ext z
    constructor
    · rintro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image_of_mem f (Finset.mem_range.mpr (within i (Finset.mem_range.mp hi)))
    · rintro hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨u i,Finset.mem_range.mpr (within i (Finset.mem_range.mp hi)),by simp [g,inv i]⟩
  have pf : Prefix4 w.n w.F w.e (g 0) (g 1) 4 (fun i => (a (u i)).image u) g := by
    refine ⟨by decide,heq.trans st.roots,rfl,rfl,?_,fun i hi => st.inside _ (within i hi),?_,?_⟩
    · intro i hi j hj eq
      exact inv.injective (st.inj (Finset.mem_range.mpr (within i (Finset.mem_range.mp hi)))
        (Finset.mem_range.mpr (within j (Finset.mem_range.mp hj))) eq)
    · intro i hi
      have ui := within i hi
      refine ⟨?_,?_⟩
      · intro z hz
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_range.mpr (within j (Finset.mem_range.mp ((st.row _ ui).1 hj)))
      · intro j hj
        rw [← (st.row (u i) ui).2 (u j) (within j hj)]
        constructor
        · intro hmem
          obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hmem
          rwa [inv]
        · exact fun hmem => Finset.mem_image.mpr ⟨u j,hmem,inv j⟩
    · intro i hi h4
      omega
  rcases order with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact ⟨w,g,by simpa only [g,h0,h1,st.src,st.dst] using pf⟩
  · exact ⟨flipBad4 w,g,by simpa only [g,h0,h1,st.src,st.dst,flipBad4] using pf⟩

def ind01 (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i
def ind23 (i : ℕ) : ℕ := if i = 2 then 3 else if i = 3 then 2 else i
def mask01 (x : ℕ) := (x &&& 12) ||| ((x &&& 1) * 2) ||| ((x &&& 2) / 2)
def mask23 (x : ℕ) := (x &&& 3) ||| ((x &&& 4) * 2) ||| ((x &&& 8) / 2)

theorem encode01Finite : ∀ x : Fin 16, encode4 ((decode4 x).image ind01) = mask01 x := by decide +kernel
theorem encode23Finite : ∀ x : Fin 16, encode4 ((decode4 x).image ind23) = mask23 x := by decide +kernel

theorem encode01map {S : Finset ℕ} (h : S ⊆ Finset.range 4) :
    encode4 (S.image ind01) = mask01 (encode4 S) := by
  simpa only [decodeEncode4] using encode01Finite ⟨encode4 S,encodeBound4 h⟩

theorem encode23map {S : Finset ℕ} (h : S ⊆ Finset.range 4) :
    encode4 (S.image ind23) = mask23 (encode4 S) := by
  simpa only [decodeEncode4] using encode23Finite ⟨encode4 S,encodeBound4 h⟩

theorem swap01Rows {a} (ra : Real4 4 a) : ∃ b, Real4 4 b ∧ ∀ i < 4,
    encode4 (b i) = mask01 (encode4 (a (ind01 i))) := by
  have prof : ∀ i < 4, ind01 i < 4 := by intro i hi; unfold ind01; split_ifs <;> omega
  apply Exists.intro (fun i => (a (ind01 i)).image ind01)
  refine ⟨permuteStart4 ra ind01 ?_ prof (Or.inr ⟨rfl,rfl⟩),?_⟩
  · intro i
    by_cases h : i = 0 <;> by_cases j : i = 1 <;> simp [ind01,h,j]
  · exact fun i hi => encode01map (realRow ra _ (prof i hi)).1

theorem swap23Rows {a} (ra : Real4 4 a) : ∃ b, Real4 4 b ∧ ∀ i < 4,
    encode4 (b i) = mask23 (encode4 (a (ind23 i))) := by
  have prof : ∀ i < 4, ind23 i < 4 := by intro i hi; unfold ind23; split_ifs <;> omega
  apply Exists.intro (fun i => (a (ind23 i)).image ind23)
  refine ⟨permuteStart4 ra ind23 ?_ prof (Or.inl ⟨rfl,rfl⟩),?_⟩
  · intro i
    by_cases h : i = 2 <;> by_cases j : i = 3 <;> simp [ind23,h,j]
  · exact fun i hi => encode23map (realRow ra _ (prof i hi)).1

def rowMeasure4 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (a : ℕ → Finset ℕ) : ℕ :=
  C (encode4 (a 0)) (encode4 (a 1)) (encode4 (a 2)) (encode4 (a 3))

theorem canonical4 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (ex : ∃ a, Real4 4 a) :
    ∃ a, Real4 4 a ∧
      let a0 := encode4 (a 0); let a1 := encode4 (a 1); let a2 := encode4 (a 2); let a3 := encode4 (a 3)
      C a0 a1 a2 a3 ≤ C (mask01 a1) (mask01 a0) (mask01 a2) (mask01 a3) ∧
      C a0 a1 a2 a3 ≤ C (mask23 a0) (mask23 a1) (mask23 a3) (mask23 a2) ∧
      C a0 a1 a2 a3 ≤ C (mask01 (mask23 a1)) (mask01 (mask23 a0)) (mask01 (mask23 a3)) (mask01 (mask23 a2)) := by
  classical
  let P (v : ℕ) := ∃ a, Real4 4 a ∧ rowMeasure4 C a = v
  have hp : ∃ v, P v := by
    obtain ⟨a,ra⟩ := ex
    exact ⟨_,a,ra,rfl⟩
  obtain ⟨a,ra,amin⟩ := Nat.find_spec hp
  have le (b) (rb : Real4 4 b) : rowMeasure4 C a ≤ rowMeasure4 C b :=
    amin ▸ Nat.find_min' hp ⟨b,rb,rfl⟩
  obtain ⟨b,rb,wb⟩ := swap01Rows ra
  obtain ⟨c,rc,wc⟩ := swap23Rows ra
  obtain ⟨d,rd,wd⟩ := swap01Rows rc
  have ub := le b rb
  have uc := le c rc
  have ud := le d rd
  dsimp only [rowMeasure4] at ub uc ud
  simp only [wb 0 (by decide),wb 1 (by decide),wb 2 (by decide),wb 3 (by decide)] at ub
  simp only [wc 0 (by decide),wc 1 (by decide),wc 2 (by decide),wc 3 (by decide)] at uc
  simp only [wd 0 (by decide),wd 1 (by decide),wd 2 (by decide),wd 3 (by decide)] at ud
  change _ ≤ C (mask01 (encode4 (c 1))) (mask01 (encode4 (c 0))) (mask01 (encode4 (c 2))) (mask01 (encode4 (c 3))) at ud
  simp only [wc 0 (by decide),wc 1 (by decide),wc 2 (by decide),wc 3 (by decide)] at ud
  exact ⟨a,ra,ub,uc,ud⟩

def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (m+1)) n

def pc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, x => (x.testBit f).toNat + pc f x

def child (k p : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | r :: rs, i => force (bif p.testBit i then r ||| 2 ^ k else r) (fun r' => r' :: child k p rs (i+1))

def forQ (rec : List ℕ → ℕ → Option ℕ) (kids : ℕ → List ℕ) (qmin qmax need : ℕ) : ℕ → ℕ → Option ℕ
  | 0, c => some c
  | q+1, c =>
    bif (q &&& qmax == q) && (q &&& qmin == qmin) && Nat.ble need (pc 4 q) then
      (rec (kids q) c).bind (fun c' => forQ rec kids qmin qmax need q c')
    else forQ rec kids qmin qmax need q c

def body (rec : List ℕ → ℕ → Option ℕ) (k : ℕ) (rows : List ℕ) (p D S cnt c : ℕ) : Option ℕ :=
  bif Nat.blt cnt 2 then some c
  else bif p &&& (12 ||| D) != p then some c
  else force (p ^^^ (p &&& D)) fun qmin => force (((p &&& 12) ||| (D ^^^ (D &&& p))) &&& 15) fun qmax =>
    forQ rec (fun q => child k p rows 0 ++ [q]) qmin qmax (3 - S) 16 c

def forP (k : ℕ) (bd : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | [], _, p, D, S, cnt, c => bd p D S cnt c
  | r :: rs, i, p, D, S, cnt, c =>
    force (pc k r) fun pr =>
    bif Nat.blt pr 3 then
      force (p ||| 2 ^ i) fun p' => force (D ||| r) fun D' => force (S + (2 - pr)) fun S' =>
      (forP k bd rs (i+1) p' D' S' (cnt+1) c).bind
        (fun c' => forP k bd rs (i+1) p D S cnt c')
    else forP k bd rs (i+1) p D S cnt c

def hasLow (k : ℕ) : List ℕ → Bool
  | [] => false
  | r :: rs => Nat.blt (pc k r) 3 || hasLow k rs

def xrows (k m : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | r :: rs, i => (bif m.testBit i then r &&& m != 0 else (Nat.blt (pc k r) 3 || r &&& m != r)) && xrows k m rs (i+1)

def xok (k : ℕ) (rows : List ℕ) (m : ℕ) : Bool :=
  (m.testBit 0 != m.testBit 1) && Nat.ble (pc 4 m) 2 && xrows k m rows 0

def insum (k i : ℕ) : List ℕ → ℕ
  | [] => 0
  | r :: rs => (bif r.testBit i then 3 - pc k r else 0) + insum k i rs

def capok (k : ℕ) (rows : List ℕ) (i : ℕ) : Bool :=
  Nat.ble 4 i && Nat.blt i k && Nat.blt (insum k i rows + pc k (rows.getD i 0)) 3

def step (rec : List ℕ → ℕ → Option ℕ) (k : ℕ) (rows : List ℕ) (d c : ℕ) : Option ℕ :=
  bif d == 0 then (bif hasLow k rows then forP k (body rec k rows) rows 0 0 0 0 0 c else none)
  else bif Nat.blt d 256 then (bif xok k rows d then some c else none)
  else (bif capok k rows (d - 256) then some c else none)

def run : ℕ → List ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f+1, rows, cert => force rows.length fun k => force (cert % 512) fun d => force (cert / 512) fun c =>
      step (run f) k rows d c

def bad01 (a0 a1 a2 a3 : ℕ) : Bool :=
  (a0.testBit 2 && a2.testBit 0) || (a0.testBit 3 && a3.testBit 0) ||
  (a1.testBit 2 && a2.testBit 1) || (a1.testBit 3 && a3.testBit 1)

def sw01 (x : ℕ) : ℕ := (x &&& 12) ||| ((x &&& 1) * 2) ||| ((x &&& 2) / 2)
def sw23 (x : ℕ) : ℕ := (x &&& 3) ||| ((x &&& 4) * 2) ||| ((x &&& 8) / 2)

def code (a0 a1 a2 a3 : ℕ) : ℕ := a0 + 16 * a1 + 256 * a2 + 4096 * a3

def canon (a0 a1 a2 a3 : ℕ) : Bool :=
  Nat.ble (code a0 a1 a2 a3) (code (sw01 a1) (sw01 a0) (sw01 a2) (sw01 a3)) &&
  Nat.ble (code a0 a1 a2 a3) (code (sw23 a0) (sw23 a1) (sw23 a3) (sw23 a2)) &&
  Nat.ble (code a0 a1 a2 a3) (code (sw01 (sw23 a1)) (sw01 (sw23 a0)) (sw01 (sw23 a3)) (sw01 (sw23 a2)))

def forS (g : ℕ → ℕ → Option ℕ) (msk : ℕ) : ℕ → ℕ → Option ℕ
  | 0, c => some c
  | x+1, c => bif x &&& msk == x then (g x c).bind (fun c' => forS g msk x c') else forS g msk x c

def leaf (a0 a1 a2 a3 c : ℕ) : Option ℕ :=
  bif bad01 a0 a1 a2 a3 then some c
  else bif canon a0 a1 a2 a3 then run 5 [a0, a1, a2, a3] c
  else bif canon (sw01 a1) (sw01 a0) (sw01 a2) (sw01 a3) || canon (sw23 a0) (sw23 a1) (sw23 a3) (sw23 a2) ||
    canon (sw01 (sw23 a1)) (sw01 (sw23 a0)) (sw01 (sw23 a3)) (sw01 (sw23 a2)) then some c else none

def starts (cert : ℕ) : Option ℕ :=
  forS (fun a0 c0 => forS (fun a1 c1 => forS (fun a2 c2 => forS (fun a3 c3 =>
    leaf a0 a1 a2 a3 c3) 7 16 c2) 11 16 c1) 13 16 c0) 14 16 cert

abbrev wordRows4 (rows : List ℕ) (i : ℕ) := decode4 (rows.getD i 0)
abbrev WordReal4 (rows : List ℕ) := Real4 rows.length (wordRows4 rows)

theorem selectStart4 (g : ℕ → ℕ → Option ℕ) (msk : ℕ) :
    ∀ n c d, forS g msk n c = some d → ∀ u < n, u &&& msk = u → ∃ x y, g u x = some y := by
  intro n
  induction n with
  | zero => intro c d h u un; omega
  | succ n ih =>
    intro c d hd u un ok
    rw [forS] at hd
    by_cases h : n &&& msk = n
    · rw [beq_iff_eq.mpr h,Bool.cond_true] at hd
      cases hg : g n c with
      | none => rw [hg] at hd; contradiction
      | some z =>
        rw [hg] at hd
        rcases Nat.lt_succ_iff_lt_or_eq.mp un with ul | he
        · exact ih z d hd u ul ok
        · exact ⟨c,z,he ▸ hg⟩
    · simp only [beq_eq_false_iff_ne.mpr h,Bool.cond_false] at hd
      have ul : u < n := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp un with ul | he
        · exact ul
        · exact False.elim (h (he ▸ ok))
      exact ih c d hd u ul ok

theorem noStart4 (cert : ℕ) (hc : (starts cert).isSome = true)
    (sound : ∀ (rows : List ℕ) (c d : ℕ), WordReal4 rows → run 5 rows c = some d → False) :
    ∀ a, ¬ Real4 4 a := by
  intro start re
  obtain ⟨a,ra,hmin⟩ := canonical4 code ⟨start,re⟩
  let m (i : ℕ) := encode4 (a i)
  have lt16 (i) (hi : i < 4) : m i < 16 := encodeBound4 (realRow ra i hi).1
  have cap (i mask : ℕ) (hi : i < 4) (hm : decode4 mask = (Finset.range 4).erase i) :
      m i &&& mask = m i := by
    apply (setAndEq4 _ _).mpr
    rw [show decode4 (m i) = a i from decodeEncode4 _,hm]
    intro j hj
    have rr := realRow ra i hi
    exact Finset.mem_erase.mpr ⟨fun eq => rr.2.1 (eq ▸ hj),rr.1 hj⟩
  obtain ⟨d,hd⟩ : ∃ d, starts cert = some d := by
    cases h : starts cert with
    | none => simp [h] at hc
    | some d => exact ⟨d,rfl⟩
  rw [starts] at hd
  obtain ⟨c0,d0,h0⟩ := selectStart4 _ _ _ _ _ hd (m 0) (lt16 _ (by decide)) (cap 0 14 (by decide) (by decide))
  obtain ⟨c1,d1,h1⟩ := selectStart4 _ _ _ _ _ h0 (m 1) (lt16 _ (by decide)) (cap 1 13 (by decide) (by decide))
  obtain ⟨c2,d2,h2⟩ := selectStart4 _ _ _ _ _ h1 (m 2) (lt16 _ (by decide)) (cap 2 11 (by decide) (by decide))
  obtain ⟨c3,d3,h3⟩ := selectStart4 _ _ _ _ _ h2 (m 3) (lt16 _ (by decide)) (cap 3 7 (by decide) (by decide))
  have no (i j : ℕ) (ii : i < 2) (jl : 2 ≤ j) (jk : j < 4) :
      ((m i).testBit j && (m j).testBit i) = false := by
    cases hi : (m i).testBit j <;> cases hj : (m j).testBit i <;> try rfl
    exact False.elim (realNoPair ra i j ii jl jk ⟨(encodeMem4 _ _).mp hi,(encodeMem4 _ _).mp hj⟩)
  have good : bad01 (m 0) (m 1) (m 2) (m 3) = false := by
    simp only [bad01,no 0 2 (by decide) (by decide) (by decide),no 0 3 (by decide) (by decide) (by decide),
      no 1 2 (by decide) (by decide) (by decide),no 1 3 (by decide) (by decide) (by decide)]
    rfl
  have can : canon (m 0) (m 1) (m 2) (m 3) = true := by
    simp only [canon,Bool.and_eq_true,Nat.ble_eq]
    exact ⟨⟨hmin.1,hmin.2.1⟩,hmin.2.2⟩
  change leaf (m 0) (m 1) (m 2) (m 3) c3 = some d3 at h3
  rw [leaf,good,Bool.cond_false,can,Bool.cond_true] at h3
  apply sound _ _ _ ?_ h3
  apply realExtRows ra
  intro i hi
  interval_cases i <;> simp [wordRows4,List.getD,m,decodeEncode4]

theorem forceVal4 {α : Type} (n : ℕ) (g : ℕ → α) : force n g = g n := by cases n <;> rfl

theorem pcFilter4 (x : ℕ) : ∀ k, pc k x = ((Finset.range k).filter (fun j => x.testBit j = true)).card
  | 0 => rfl
  | k + 1 => by
    rw [pc,pcFilter4 x k,Finset.range_add_one,Finset.filter_insert]
    cases h : x.testBit k
    · simp
    · rw [ite_eq_left rfl,Finset.card_insert_of_notMem (by simp)]
      simp [Nat.add_comm]

theorem pcInter4 (k x : ℕ) : pc k x = (decode4 x ∩ Finset.range k).card := by
  rw [pcFilter4]
  congr 1
  ext i
  simp [decodeMem4,and_comm]

theorem wordCard4 {k x} (h : decode4 x ⊆ Finset.range k) : pc k x = (decode4 x).card := by
  rw [pcInter4,Finset.inter_eq_left.mpr h]

theorem wordCount4 {rows : List ℕ} (h : WordReal4 rows) (i : ℕ) (hi : i < rows.length) :
    pc rows.length (rows.getD i 0) = (wordRows4 rows i).card := wordCard4 (realRow h i hi).1

theorem lowIndex4 (k : ℕ) (rows : List ℕ) (h : hasLow k rows = true) :
    ∃ i < rows.length, pc k (rows.getD i 0) < 3 := by
  induction rows with
  | nil => contradiction
  | cons r rs ih =>
    simp only [hasLow,Bool.or_eq_true,Nat.blt_eq] at h
    rcases h with hr | hs
    · exact ⟨0,by simp,hr⟩
    · obtain ⟨i,hi,hx⟩ := ih hs
      exact ⟨i+1,by simpa using hi,hx⟩

theorem realLow4 {rows : List ℕ} (h : WordReal4 rows) (low : hasLow rows.length rows = true) :
    ∃ i < rows.length, (wordRows4 rows i).card < 3 := by
  obtain ⟨i,hi,lt⟩ := lowIndex4 _ _ low
  exact ⟨i,hi,wordCount4 h i hi ▸ lt⟩

theorem xrowIndex4 (k m : ℕ) (rows : List ℕ) (off i : ℕ)
    (h : xrows k m rows off = true) (hi : i < rows.length) :
    (bif m.testBit (off + i) then (rows.getD i 0 &&& m != 0)
      else (Nat.blt (pc k (rows.getD i 0)) 3 || rows.getD i 0 &&& m != rows.getD i 0)) = true := by
  induction rows generalizing off i with
  | nil => simp at hi
  | cons v vs ih =>
    rw [xrows,Bool.and_eq_true] at h
    cases i with
    | zero => simpa only [Nat.add_zero,List.getD_cons_zero] using h.1
    | succ i =>
      have h' := ih (off+1) i h.2 (by simpa using hi)
      simpa only [show off + 1 + i = off + (i + 1) by omega,List.getD_cons_succ] using h'

theorem realNotX4 {rows : List ℕ} {m : ℕ} (h : WordReal4 rows) (ok : xok rows.length rows m = true) : False := by
  obtain ⟨⟨sep,cap⟩,xr⟩ := (show ((m.testBit 0 ≠ m.testBit 1) ∧ pc 4 m ≤ 2) ∧ xrows rows.length m rows 0 = true by
    simpa only [xok,Bool.and_eq_true,bne_iff_ne,Nat.ble_eq] using ok)
  let S := decode4 m ∩ Finset.range rows.length
  have size : 4 ≤ rows.length := by obtain ⟨w,f,st⟩ := h; exact st.size
  have member (i) (hi : i < rows.length) : i ∈ S ↔ m.testBit i = true := by simp [S,decodeMem4,hi]
  apply realMask h (m := S) Finset.inter_subset_right
  · rw [pcInter4] at cap
    apply (Finset.card_le_card ?_).trans cap
    exact Finset.inter_subset_inter Finset.inter_subset_left (Finset.Subset.refl _)
  · intro equiv
    have same := (member 0 (by omega)).symm.trans (equiv.trans (member 1 (by omega)))
    cases h0 : m.testBit 0 <;> cases h1 : m.testBit 1 <;> simp_all
  · intro i im
    have hi := Finset.mem_range.mp (Finset.mem_inter.mp im).2
    have bit := (member i hi).mp im
    have test := xrowIndex4 rows.length m rows 0 i xr hi
    simp only [Nat.zero_add,bit,Bool.cond_true,bne_iff_ne] at test
    obtain ⟨j,jr,jm⟩ := (setAndNeZero4 _ _).mp test
    exact ⟨j,jr,Finset.mem_inter.mpr ⟨jm,(realRow h i hi).1 jr⟩⟩
  · intro i hi im three
    have bit : m.testBit i = false := Bool.eq_false_iff.mpr (fun z => im ((member i hi).mpr z))
    have test := xrowIndex4 rows.length m rows 0 i xr hi
    rw [Nat.zero_add,bit,Bool.cond_false,wordCount4 h i hi,three] at test
    have neq : rows.getD i 0 &&& m ≠ rows.getD i 0 := by simpa using test
    obtain ⟨j,jr,jm⟩ := Finset.not_subset.mp (fun su => neq ((setAndEq4 _ _).mpr su))
    exact ⟨j,jr,fun js => jm (Finset.mem_inter.mp js).1⟩

theorem insumRows4 (k i : ℕ) (xs : List ℕ) :
    insum k i xs = ∑ j ∈ Finset.range xs.length, (bif (xs.getD j 0).testBit i then 3 - pc k (xs.getD j 0) else 0) := by
  induction xs with
  | nil => simp [insum]
  | cons x xs ih =>
    simp [insum,Finset.sum_range_succ',List.getD,ih,Nat.add_comm]

theorem realNotCap4 {rows : List ℕ} {i : ℕ} (h : WordReal4 rows) (hc : capok rows.length rows i = true) : False := by
  obtain ⟨⟨ri,ik⟩,lt⟩ := (show (4 ≤ i ∧ i < rows.length) ∧ insum rows.length i rows + pc rows.length (rows.getD i 0) < 3 by
    simpa only [capok,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] using hc)
  have bound := realCap h i ik ri
  rw [Finset.sum_filter] at bound
  have sumEq : insum rows.length i rows =
      ∑ j ∈ Finset.range rows.length, if i ∈ wordRows4 rows j then 3 - (wordRows4 rows j).card else 0 := by
    rw [insumRows4]
    apply Finset.sum_congr rfl
    intro j hj
    rw [wordCount4 h _ (Finset.mem_range.mp hj)]
    by_cases im : i ∈ wordRows4 rows j
    · simp only [(decodeMem4 _ _).mp im,Bool.cond_true,ite_eq_left im]
    · have bit := Bool.eq_false_iff.mpr (fun hb => im ((decodeMem4 _ _).mpr hb))
      simp only [bit,Bool.cond_false,ite_eq_right im]
  rw [sumEq,wordCount4 h _ ik] at lt
  omega

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by
  cases n <;> rfl

theorem pc_eq (x : ℕ) : ∀ f, pc f x = ((Finset.range f).filter (fun j => x.testBit j = true)).card
  | 0 => rfl
  | f+1 => by
    rw [pc, pc_eq x f, Finset.range_add_one, Finset.filter_insert]
    cases h : x.testBit f
    · simp
    · rw [if_pos rfl, Finset.card_insert_of_notMem (by simp)]
      simp [Nat.add_comm]

theorem forQ_spec (rec : List ℕ → ℕ → Option ℕ) (kids : ℕ → List ℕ) (qmin qmax need : ℕ) :
    ∀ N c c', forQ rec kids qmin qmax need N c = some c' → ∀ q < N, q &&& qmax = q → q &&& qmin = qmin →
      need ≤ pc 4 q → ∃ c1 c2, rec (kids q) c1 = some c2 := by
  intro N
  induction N with
  | zero => intro c c' _ q hq; omega
  | succ N ih =>
    intro c c' h q hq h1 h2 h3
    simp only [forQ] at h
    by_cases hc : ((N &&& qmax == N) && (N &&& qmin == qmin) && Nat.ble need (pc 4 N)) = true
    · rw [hc, Bool.cond_true] at h
      cases hr : rec (kids N) c with
      | none => rw [hr] at h; simp at h
      | some c1 =>
        rw [hr] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with lt | rfl
        · exact ih c1 c' h q lt h1 h2 h3
        · exact ⟨c, c1, hr⟩
    · rw [Bool.not_eq_true] at hc
      rw [hc, Bool.cond_false] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with lt | rfl
      · exact ih c c' h q lt h1 h2 h3
      · exfalso
        have h4 : Nat.ble need (pc 4 q) = true := Nat.ble_eq.mpr h3
        simp [h1, h2, h4] at hc

theorem forS_spec (g : ℕ → ℕ → Option ℕ) (msk : ℕ) :
    ∀ N c c', forS g msk N c = some c' → ∀ x < N, x &&& msk = x → ∃ c1 c2, g x c1 = some c2 := by
  intro N
  induction N with
  | zero => intro c c' _ q hq; omega
  | succ N ih =>
    intro c c' h x hx hm
    simp only [forS] at h
    by_cases hc : (N &&& msk == N) = true
    · rw [hc, Bool.cond_true] at h
      cases hr : g N c with
      | none => rw [hr] at h; simp at h
      | some c1 =>
        rw [hr] at h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with lt | rfl
        · exact ih c1 c' h x lt hm
        · exact ⟨c, c1, hr⟩
    · rw [Bool.not_eq_true] at hc
      rw [hc, Bool.cond_false] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with lt | rfl
      · exact ih c c' h x lt hm
      · exfalso
        simp [hm] at hc

def selP (b : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ
  | [], _, p => p
  | _ :: rs, i, p => selP b rs (i+1) (bif b i then p ||| 2 ^ i else p)

def selD (b : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ
  | [], _, D => D
  | r :: rs, i, D => selD b rs (i+1) (bif b i then D ||| r else D)

def selS (k : ℕ) (b : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ
  | [], _, S => S
  | r :: rs, i, S => selS k b rs (i+1) (bif b i then S + (2 - pc k r) else S)

def selC (b : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ
  | [], _, c => c
  | _ :: rs, i, c => selC b rs (i+1) (bif b i then c + 1 else c)

theorem forP_spec (k : ℕ) (bd : ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ) (b : ℕ → Bool) :
    ∀ (rs : List ℕ) (i p D S cnt c c' : ℕ), forP k bd rs i p D S cnt c = some c' →
    (∀ l < rs.length, b (i+l) = true → pc k (rs.getD l 0) < 3) →
    ∃ c1 c2, bd (selP b rs i p) (selD b rs i D) (selS k b rs i S) (selC b rs i cnt) c1 = some c2 := by
  intro rs
  induction rs with
  | nil => intro i p D S cnt c c' h _; exact ⟨c, c', h⟩
  | cons r rs ih =>
    intro i p D S cnt c c' h hb
    simp only [forP, force_eq] at h
    have hb' : ∀ l < rs.length, b (i + 1 + l) = true → pc k (rs.getD l 0) < 3 := by
      intro l hl hbl
      have := hb (l+1) (by simp; omega) (by rw [← hbl]; congr 1; omega)
      simpa using this
    cases hbi : b i
    · have e1 : selP b (r :: rs) i p = selP b rs (i+1) p := by simp [selP, hbi]
      have e2 : selD b (r :: rs) i D = selD b rs (i+1) D := by simp [selD, hbi]
      have e3 : selS k b (r :: rs) i S = selS k b rs (i+1) S := by simp [selS, hbi]
      have e4 : selC b (r :: rs) i cnt = selC b rs (i+1) cnt := by simp [selC, hbi]
      rw [e1, e2, e3, e4]
      cases hl : Nat.blt (pc k r) 3
      · rw [hl, Bool.cond_false] at h
        exact ih (i+1) p D S cnt c c' h hb'
      · rw [hl, Bool.cond_true] at h
        obtain ⟨c'', _, h2⟩ := Option.bind_eq_some_iff.mp h
        exact ih (i+1) p D S cnt c'' c' h2 hb'
    · have low : pc k r < 3 := by simpa using hb 0 (by simp) (by simpa using hbi)
      have e1 : selP b (r :: rs) i p = selP b rs (i+1) (p ||| 2 ^ i) := by simp [selP, hbi]
      have e2 : selD b (r :: rs) i D = selD b rs (i+1) (D ||| r) := by simp [selD, hbi]
      have e3 : selS k b (r :: rs) i S = selS k b rs (i+1) (S + (2 - pc k r)) := by simp [selS, hbi]
      have e4 : selC b (r :: rs) i cnt = selC b rs (i+1) (cnt + 1) := by simp [selC, hbi]
      rw [e1, e2, e3, e4]
      have hl : Nat.blt (pc k r) 3 = true := Nat.blt_eq.mpr low
      rw [hl, Bool.cond_true] at h
      obtain ⟨c'', h1, _⟩ := Option.bind_eq_some_iff.mp h
      exact ih (i+1) _ _ _ _ c c'' h1 hb'

theorem selP_bit (b : ℕ → Bool) : ∀ (rs : List ℕ) (i p j : ℕ),
    (selP b rs i p).testBit j = true ↔ p.testBit j = true ∨ (i ≤ j ∧ j < i + rs.length ∧ b j = true) := by
  intro rs
  induction rs with
  | nil => intro i p j; simp [selP]; omega
  | cons r rs ih =>
    intro i p j
    rw [selP, ih]
    cases hbi : b i
    · simp only [Bool.cond_false, List.length_cons]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, by omega, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · rcases Nat.lt_or_eq_of_le h1 with h1 | h1
          · exact Or.inr ⟨by omega, by omega, h3⟩
          · subst h1; rw [hbi] at h3; exact absurd h3 (by simp)
    · simp only [Bool.cond_true, List.length_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · subst h; exact Or.inr ⟨le_refl _, by omega, hbi⟩
        · exact Or.inr ⟨by omega, by omega, h3⟩
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_or_eq_of_le h1 with h1 | h1
          · exact Or.inr ⟨by omega, by omega, h3⟩
          · exact Or.inl (Or.inr h1)

theorem selD_bit (b : ℕ → Bool) : ∀ (rs : List ℕ) (i D j : ℕ),
    (selD b rs i D).testBit j = true ↔ D.testBit j = true ∨
      ∃ l < rs.length, b (i+l) = true ∧ (rs.getD l 0).testBit j = true := by
  intro rs
  induction rs with
  | nil => intro i D j; simp [selD]
  | cons r rs ih =>
    intro i D j
    rw [selD, ih, List.length_cons, Nat.exists_lt_succ_left]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    have sh : ∀ l, i + 1 + l = i + (l + 1) := fun l => by omega
    simp only [sh]
    cases hbi : b i
    · simp
    · simp only [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, true_and]
      tauto

theorem selS_eq (k : ℕ) (b : ℕ → Bool) : ∀ (rs : List ℕ) (i S : ℕ),
    selS k b rs i S = S + ∑ l ∈ Finset.range rs.length, (bif b (i+l) then 2 - pc k (rs.getD l 0) else 0) := by
  intro rs
  induction rs with
  | nil => intro i S; simp [selS]
  | cons r rs ih =>
    intro i S
    rw [selS, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    have sh : ∀ l, i + 1 + l = i + (l + 1) := fun l => by omega
    simp only [sh]
    cases b i <;> simp <;> omega

theorem selC_eq (b : ℕ → Bool) : ∀ (rs : List ℕ) (i c : ℕ),
    selC b rs i c = c + ∑ l ∈ Finset.range rs.length, (bif b (i+l) then 1 else 0) := by
  intro rs
  induction rs with
  | nil => intro i c; simp [selC]
  | cons r rs ih =>
    intro i c
    rw [selC, ih, List.length_cons, Finset.sum_range_succ']
    have sh : ∀ l, i + 1 + l = i + (l + 1) := fun l => by omega
    simp only [sh, Nat.add_zero]
    cases b i <;> simp <;> omega

theorem child_length (k p : ℕ) : ∀ (rs : List ℕ) (i : ℕ), (child k p rs i).length = rs.length := by
  intro rs
  induction rs with
  | nil => intro i; rfl
  | cons r rs ih => intro i; simp [child, force_eq, ih]

theorem child_getD (k p : ℕ) : ∀ (rs : List ℕ) (i l : ℕ), l < rs.length →
    (child k p rs i).getD l 0 = bif p.testBit (i+l) then rs.getD l 0 ||| 2 ^ k else rs.getD l 0 := by
  intro rs
  induction rs with
  | nil => intro i l hl; simp at hl
  | cons r rs ih =>
    intro i l hl
    simp only [child, force_eq]
    cases l with
    | zero => simp
    | succ l =>
      simp only [List.getD_cons_succ]
      rw [ih (i+1) l (by simp at hl; omega)]
      rw [show i + 1 + l = i + (l + 1) by omega]

theorem hasLow_spec (k : ℕ) : ∀ (rs : List ℕ), hasLow k rs = true → ∃ l < rs.length, pc k (rs.getD l 0) < 3 := by
  intro rs
  induction rs with
  | nil => intro h; simp [hasLow] at h
  | cons r rs ih =>
    intro h
    simp only [hasLow, Bool.or_eq_true, Nat.blt_eq] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simpa using h⟩
    · obtain ⟨l, hl, h⟩ := ih h
      exact ⟨l+1, by simp; omega, by simpa using h⟩

theorem xrows_spec (k m : ℕ) : ∀ (rs : List ℕ) (i : ℕ), xrows k m rs i = true → ∀ l < rs.length,
    (bif m.testBit (i+l) then rs.getD l 0 &&& m != 0
      else (Nat.blt (pc k (rs.getD l 0)) 3 || rs.getD l 0 &&& m != rs.getD l 0)) = true := by
  intro rs
  induction rs with
  | nil => intro i _ l hl; simp at hl
  | cons r rs ih =>
    intro i h l hl
    simp only [xrows, Bool.and_eq_true] at h
    cases l with
    | zero => simpa using h.1
    | succ l =>
      have := ih (i+1) h.2 l (by simp at hl; omega)
      rw [show i + 1 + l = i + (l + 1) by omega] at this
      simpa using this

theorem insum_eq (k i : ℕ) : ∀ (rs : List ℕ), insum k i rs =
    ∑ l ∈ Finset.range rs.length, (bif (rs.getD l 0).testBit i then 3 - pc k (rs.getD l 0) else 0) := by
  intro rs
  induction rs with
  | nil => simp [insum]
  | cons r rs ih =>
    rw [insum, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega

theorem selectFields4 {rows : List ℕ} (st : WordReal4 rows) {p q : Finset ℕ}
    (fit : Fits4 rows.length (wordRows4 rows) p q) :
    let b := fun i => decide (i ∈ p)
    selP b rows 0 0 = encode4 p ∧ selD b rows 0 0 = encode4 (p.biUnion (wordRows4 rows)) ∧
      selS rows.length b rows 0 0 = ∑ j ∈ p, (2 - (wordRows4 rows j).card) ∧ selC b rows 0 0 = p.card := by
  classical
  let k := rows.length
  let b := fun i => decide (i ∈ p)
  have fpe : (Finset.range k).filter (fun j => j ∈ p) = p := by
    ext j
    exact ⟨fun h => (Finset.mem_filter.mp h).2,fun jp => Finset.mem_filter.mpr ⟨fit.inP jp,jp⟩⟩
  refine ⟨?_,?_,?_,?_⟩
  · apply decodeInjective4
    rw [decodeEncode4]
    ext j
    rw [decodeMem4,selP_bit]
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,Nat.zero_le,true_and,Nat.zero_add,decide_eq_true_eq]
    exact ⟨And.right,fun jp => ⟨Finset.mem_range.mp (fit.inP jp),jp⟩⟩
  · apply decodeInjective4
    rw [decodeEncode4]
    ext j
    rw [decodeMem4,selD_bit,Finset.mem_biUnion]
    simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,Nat.zero_add,decide_eq_true_eq]
    constructor
    · rintro ⟨l,-,lp,he⟩
      exact ⟨l,lp,(decodeMem4 _ _).mpr he⟩
    · rintro ⟨l,lp,he⟩
      exact ⟨l,Finset.mem_range.mp (fit.inP lp),lp,(decodeMem4 _ _).mp he⟩
  · rw [selS_eq,Nat.zero_add]
    calc
      _ = ∑ j ∈ Finset.range k, (if j ∈ p then 2 - (wordRows4 rows j).card else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [wordCount4 st j (Finset.mem_range.mp hj)]
        by_cases jp : j ∈ p <;> simp [jp]
      _ = _ := by rw [← Finset.sum_filter,fpe]
  · rw [selC_eq,Nat.zero_add]
    calc
      _ = ∑ j ∈ Finset.range k, (if j ∈ p then 1 else 0) := by simp [k]
      _ = _ := by rw [← Finset.sum_filter,fpe]; simp

theorem fitsWords4 {k a p q} (fit : Fits4 k a p q) :
    let P := encode4 p; let Q := encode4 q; let D := encode4 (p.biUnion a)
    P &&& (12 ||| D) = P ∧
      Q &&& (((P &&& 12) ||| (D ^^^ (D &&& P))) &&& 15) = Q ∧
      Q &&& (P ^^^ (P &&& D)) = P ^^^ (P &&& D) := by
  have a12 : decode4 12 = {2,3} := by decide
  have a15 : decode4 15 = Finset.range 4 := by decide
  have pair (j) (jq : j ∈ q) (jp : j ∈ p) : j ∈ ({2,3} : Finset ℕ) := by
    have jl := Finset.mem_range.mp (fit.inQ jq)
    rcases fit.domQ j jq with ⟨-,lo⟩ | ⟨np,-⟩
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    · exact False.elim (np jp)
  refine ⟨?_,?_,?_⟩
  · rw [setAndEq4,decodeOr4,decodeEncode4,decodeEncode4,a12]
    intro j jp
    rcases fit.domP j jp with jq | dom
    · exact Finset.mem_union_left _ (pair j jq jp)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr dom)
  · rw [setAndEq4,decodeAnd4,decodeOr4,decodeAnd4,decodeMinus4,decodeEncode4,decodeEncode4,decodeEncode4,a12,a15]
    intro j jq
    refine Finset.mem_inter.mpr ⟨?_,fit.inQ jq⟩
    rcases fit.domQ j jq with ⟨jp,-⟩ | ⟨np,dom⟩
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨jp,pair j jq jp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr dom,np⟩)
  · apply decodeInjective4
    rw [decodeAnd4,decodeMinus4,decodeEncode4,decodeEncode4,decodeEncode4,Finset.inter_eq_right]
    intro j hj
    obtain ⟨jp,nd⟩ := Finset.mem_sdiff.mp hj
    exact (fit.domP j jp).resolve_right (fun dom => nd (Finset.mem_biUnion.mpr dom))

theorem realChild4 {rows : List ℕ} {p q : Finset ℕ}
    (new : Real4 (rows.length+1) (newRows4 rows.length (wordRows4 rows) p q)) :
    WordReal4 (child rows.length (encode4 p) rows 0 ++ [encode4 q]) := by
  let k := rows.length
  let L := child k (encode4 p) rows 0
  have len : L.length = k := child_length _ _ _ _
  change Real4 (L ++ [encode4 q]).length (wordRows4 (L ++ [encode4 q]))
  rw [List.length_append,List.length_singleton,len]
  apply realExtRows new
  intro i hi
  by_cases ik : i < k
  · have il : i < L.length := len ▸ ik
    have get : (L ++ [encode4 q]).getD i 0 = L.getD i 0 := by
      simp only [List.getD,List.getElem?_append_left il]
    change newRows4 k (wordRows4 rows) p q i = decode4 ((L ++ [encode4 q]).getD i 0)
    rw [newRows4,ite_eq_right (Nat.ne_of_lt ik),get,child_getD k (encode4 p) rows 0 i ik,Nat.zero_add]
    by_cases jp : i ∈ p
    · rw [ite_eq_left jp,(encodeMem4 p i).mpr jp,Bool.cond_true,decodeOr4,decodeBit4]
      ext v
      simp [wordRows4]
    · have he := Bool.eq_false_iff.mpr (fun z => jp ((encodeMem4 p i).mp z))
      rw [ite_eq_right jp,he,Bool.cond_false]
  · have eq : i = k := by omega
    subst i
    change newRows4 k (wordRows4 rows) p q k = decode4 ((L ++ [encode4 q]).getD k 0)
    simp [newRows4,List.getD,len,decodeEncode4]

theorem branchChild4 {rows : List ℕ} {rec : List ℕ → ℕ → Option ℕ} {c d : ℕ}
    (st : WordReal4 rows) (low : hasLow rows.length rows = true)
    (go : forP rows.length (body rec rows.length rows) rows 0 0 0 0 0 c = some d) :
    ∃ ys u v, WordReal4 ys ∧ rec ys u = some v := by
  classical
  obtain ⟨p,q,fit,new⟩ := realNext st (realLow4 st low)
  let b := fun i => decide (i ∈ p)
  have lowP (l) (hl : l < rows.length) (bh : b (0 + l) = true) : pc rows.length (rows.getD l 0) < 3 := by
    have lp : l ∈ p := by simpa [b] using bh
    rw [wordCount4 st l hl]
    exact fit.low l lp
  obtain ⟨u,v,bv⟩ := forP_spec rows.length (body rec rows.length rows) b rows 0 0 0 0 0 c d go lowP
  obtain ⟨eP,eD,eS,eC⟩ := selectFields4 st fit
  change body rec rows.length rows (selP b rows 0 0) (selD b rows 0 0) (selS rows.length b rows 0 0) (selC b rows 0 0) u = some v at bv
  change selP b rows 0 0 = _ at eP
  change selD b rows 0 0 = _ at eD
  change selS rows.length b rows 0 0 = _ at eS
  change selC b rows 0 0 = _ at eC
  rw [eP,eD,eS,eC] at bv
  obtain ⟨dp,qu,ql⟩ := fitsWords4 fit
  have lo : Nat.blt p.card 2 = false := Bool.eq_false_iff.mpr (fun h => Nat.not_lt_of_ge fit.psize (Nat.blt_eq.mp h))
  have self : (encode4 p != encode4 p) = false := by simp
  simp only [body,lo,Bool.cond_false,dp,self,forceVal4] at bv
  have qs : (3 - ∑ j ∈ p, (2 - (wordRows4 rows j).card)) ≤ pc 4 (encode4 q) := by
    rw [pcInter4,decodeEncode4,Finset.inter_eq_left.mpr fit.inQ]
    have cap := fit.cap
    omega
  obtain ⟨s,t,hr⟩ := forQ_spec _ _ _ _ _ _ _ _ bv (encode4 q) (encodeBound4 fit.inQ) qu ql qs
  exact ⟨_,s,t,realChild4 new,hr⟩

theorem runImpossible4 (fuel : ℕ) : ∀ (rows : List ℕ) (c d : ℕ), WordReal4 rows → run fuel rows c = some d → False := by
  induction fuel with
  | zero => intro rows c d st h; contradiction
  | succ fuel ih =>
    intro rows c d st h
    rw [run,forceVal4,forceVal4,forceVal4,step] at h
    cases hz : c % 512 == 0
    · rw [hz,Bool.cond_false] at h
      cases ht : Nat.blt (c % 512) 256
      · rw [ht,Bool.cond_false] at h
        cases hc : capok rows.length rows (c % 512 - 256)
        · rw [hc,Bool.cond_false] at h; contradiction
        · exact realNotCap4 st hc
      · rw [ht,Bool.cond_true] at h
        cases hc : xok rows.length rows (c % 512)
        · rw [hc,Bool.cond_false] at h; contradiction
        · exact realNotX4 st hc
    · rw [hz,Bool.cond_true] at h
      cases hl : hasLow rows.length rows
      · rw [hl,Bool.cond_false] at h; contradiction
      · rw [hl,Bool.cond_true] at h
        obtain ⟨ys,u,v,sy,hy⟩ := branchChild4 st hl h
        exact ih ys u v sy hy

def certN : ℕ := 6704731195702890184420455926522988732030704360868173043729940462478262152992661451278182243998423689303512629706913258252003370349690481960081585435336728466832964956726335899578939517082475791381153266571287269425648908707613414606061427285052927135324217074697286762002272234255455519265268976105335630035141693490134726129919586698893175196092456563669978449380487006994961310095643348886833945640073634742721865020839736517433266445399043513452813564155291906193568322184569132772281758236556482751615753932887400146209850918358501831657257570631875782081664264335628173956109426464582125475990065549104633360369426155029412557204118744986313031539302221455286492621952958797833400355836579302763664307220372753623466826322592683700872685989277734787095083129559214516903661307384134149636639071323802013490332479306652789779864572942657357419239985920245619197017225349566607699833944651338915553739802775160574049851675769334583983913747589811506991187655154642828552497059463160285114395951340434665179826359879188032016067924014221690777261796695947934853103884519387810804569371045313626565096229501135212224850930765302560444653986389135834534981581579659194576768028614595547901590946095562632590436580193762972045300489132951577842862155520759966947120139115757024426867297110240594862470746499963174198424665586909715520571897890846978027234435736347043099698491619764017889236866602382124534193482482069098349419768100353846421421861850073829178004735449172117033867372622519680955642537154030822085128955986229094191074850853433107528405015412908820360645375485394613898099248774081803805538135082182603757915056876096435400440319647556586270888206849038331266507121962567931025037773264336775744786734677473643761079417629924762874746840259745850587349117650964651340905113385814343886095576032109942400077140278219199603132398247551690278646959014822734921283314578973977164901962133521872069184511855016167967456401340508104664272110951010825550469589921305352934708860237632501435316195906999114598397537260666513706741691670166555745432265005123404368090420637475270414204120905448198728939011044350937484368448002913954914029407023273870493746574841288139089011542057038299410212627095903027303025413677845114373790811053792802837087237313263642806573575698715935081262205544606357548559024006835646311847413715327529103801243081015536110866313764643298350214831328427512500826170431158841457079648461933665627431964417601603203555694593380365441087580385311932124564534865797131521328974174204610556878276801613588637702642102427599837387203734307308817577288966811570080718214588550662247207384571350861092703384592828566626373139849214603050183169548987379476903282829931998732587856384924325539019753694924872839359403970509784285332693134805641020228534319237367134054984529568302118936897426832942330704279846424748754773821787119621157068357338379623371776773669397832699689625443200581200711278132533586290089304085416081306699631530687281129465386731996558365476027914131798515656216992291211788321465414184910178137853905069203635384511544283835100792529378143259534763041450165455204827560543543463983752928747502162354577175100249739532596131536793001456185478368022744459362088362776959910551916606842591585308291820247846137184767153366292783853656415211151517931001067764532830157438783900937223413598602101501470570752971762884763787001154065559318302381842780817928892203455818754468837967413671925532130826566223166482675573441611737893614312206663966714205872115334903355460404864485509878726019113323203130645018054325049244968448731081859466457979991689524728628028702106329075526053697211260843100303484173770367914968486519135968486096231832106416248782696314168362792036493926164130162319887257418257191166450002303190064971479784951041366057652884313905916363629013154101573477712160035224256082274786366613369887709092052019288216393767468079555905620140505909065212155183499126874260232049555970087605982011630625197006392507463813481670527610413889657749803043722897196059612838442835648656049775303029080059546417947753773330958652868419650601793923952520012230406516007304709688657150534106276565861846922183554535187741116412960630355062139874109969365711604800940084473206403674316785349051064089785994552085775310005563135974385810687422662931395256605050018694859979493406227666911419401224811088100549029924103321169339449274105029688365370929439719168148961678527049252529397157465200920976560535571654160619777021349651063754879339601090113738150130570995653078096348974242620699452275131346146133280739370790075935498560529183389603511050883610473037763833414897025430235241608360672637299998710896676527526614078663445336153695448806105187516969903348270923612175364886528817291008843779926945483279862782560572508444135796987322859790158316343767865715472638008933226750561335772108061070226716640307774024013086330314345836205591699190160836150886137748045871180758738793329908109507131264877848813041854184123185880251338491575309037731875796952667943153802668244777806103801567158398280787403540479368824912222133170396508531879929524169170893879820656030618627332550071006260478276922777899232298622303152673025022348267605851144494398748447704942387262544219665656981344882406726904228018071762892356088096153203277202437325669965556666737602571401505099492838655864860901096589283639792919365069318922212433001781485497371473086276056929123299342736494122739852225373380980795246737604004178503972637411527878664212219927911406455842793973496299075809811091182949355547553578525524923113329696823738099388187379615541300892249804639914967204693196591091611418522602877684269596487004385670962896181480433014605457418529115306903692888384238733689044465942174230686986069670648684077175988129361957155020625525060888345266991938817994383220166905416951972150080393567941516387146244452643105451571086445736431000054000559730990104529276303109102018497124806246807212019662669909085613178167940295341107909219713548295212726799792782017182387859529724771218925538757772543595199543175151706892466636455127778081253757122165892791014047277641524097985465822921913730952910629723076201269993575762074907400958212344998030740917985085063723583263466767164971803761608106274279279122638959653147487964163827368759715078597694458469298798641631121654896846263453514033978808911285471433016996026218360343271801967316162930394663121065843746479328918295217704859883008606511982422161686751462989799638936887315829331041019277208697808621962931094540417243177639359844509450438749862909006894952641639876334215312894173880596670294891161991488612807807535692237186018474487093496237412954875570620114924990756758709201828682269528985674023488630086944459278768320131684007006063116922852781412924309177277482543207910662725138193732883196033059062365337475868818932350390097634035746910442256492637659171483398089289145503175473363372030081593566666781435719816073443648800379572389803734797178322357219467771979472911181155183028956236128258512424255807912481926662011810555848252031957329622479196595245731599588179803362635088435673450441653566308437365278455856326578434858400218320640770332453711965383307253329687670735719779961913575147486267833241106731439244609676714726162155496147111118702136518609310005216507557742812234606492083686691969572885212779887177683361125059181077783704719157332553689632675693985439698931092910366549534529061030071849942841782969977170283547951013392592866811262913178363800200004458089688536116182682341751204163616808052304761995140504265261437957365775160104555139179925482084703102102198846818543222701652018708094271276219114468231062125839069102301079673287864997911099685170667190889897535391378538886827141009786784675173686444328657125872539437785243138679712089747410747444019044193816494035488860113152129218639880861544787578828630924967919391599868481121336867572752522491876241783186475485453129366802703619265593708813656958791536803889866298456384146948608812406516591434501475287036172318756267748796111777161419063324276914641196865559355754691391440519044924391835730934774768392544732309530682756678688893625162194596170003269200010526106809171160174288905852453616380883343259605024129016381325363063834856772282445545585102588474515248508113284891121771962203201789235882558570599078517766126688244661853940038650134009036288664918173025202548794927143956304977633209555543428817947116210011154437974012229264153477404726715919226025511325111907150926771237483923543218592868645489000219896321713061960215110688557526484196163605221473554524377448787119847133177969735396052305419115204701422693741182392073403620062141997896876904705487587273918758644187903051528271518253721069794268874418507422025329523165307410218345461050023298493356858177255514079754156123019948718012611058823297976748851032707371582999809415227836050553396086897435494137500543117528813020909482636039739189383255243567898102826549294299074667203344341640253595172978971025188898481780430579995613876237801379903839762016162853702443282970471882828556154069748516263994852127233514015770974515752373994949265523314212144416870570632360760843074603763341872386419142232143585667556049798703262266555673570033375293958104499504453486515849431585517520152644543306523055030033603542271893377446100261407230742038920397732324621340037181187803770113036213917174233868111695786329304192042393391898362462822995716717543937033681107663524561357888116641351465993192452286657686171507304558831360391475351350694126811836050759567105536845070071529173583666470195684593539526925260891500990371348809292371512546191771048331348333397603280781576630070396379012048510245585236555783769223298984486380371947865144658321989693867814073811079908227055269168057870703380151401552955998937420035389791983207873810789953960074078020103651379483241754900977180829806969987218481054999240581304057241399416043138884792888820547918968700975785996325933496013540830258637897495980180377574155247778510295883208938364832147965138363015669239140120632018769081165032475829073947898532857711256344532367961522028020219497777413046133566978745572556254433735449340125559806752934682894602372612509369725418738800216167072519276164025029797870701063000347265538771253542527694647571446629592663244430941995519425710898151844741571042947219541532905607234166494466568981805820131955711131773983672358286369881701177075896141038721972709777378874371108895326547893435253534469015849760848992824552383459993249514411047021882427589984774098964242032413532772251727695989536984306819371642239197503562395517816212740049250546651149176845571203153642778438406731966216905824610246222419320193696176329107065783978372538445304448016594755481775010394273488561382137049944847038148106637889819563672694481162318066515714804012915324535619948468594289571374541509418170209691120184078567252795938568159450583159580501258823941971023226896340541970385883975091307907523293169579215663882573880076508977134742593393200167940008297006774122976399015146038684722959275916824814678896327239272337614574756487612645869490792867619351650214010741855579513600990876965981011785442874007083291632985903326414616032869589571280348382667897357603987236608658770301599472300174834962820636967997558723877451182738844888488880696290563718531203578875257560194356414739774175249500043934865769815216640181488469044618605697705279189422432695615368053509419822042130133334728958732419978400327960883682350679078948670611745545429393556915024226697771712645301924215946989149142309421148864536185792244524554748954007235728870636504573881207930578386401136875606755623721947130162551481100970572807579571085653084748219461255673317851804529549409067533849949163458986442425736575320637214588552274160218604513832174634407777582996394400601310481173351695569141031535847535005047038792449724323294766581203806961312770248442925610120043808113565770544937587668402839022735277055453352045434800160050618159351541418604832774603977574044297554194131407838661008012406137579059121009257262280784117059759677927764990952378073253515897492896655841951742533219841942104061771909642672511837207681050518440799519348795510016561070039334064814697061702760528234008850969211582933875875946513316246159935164711472195231330010416817103730106506180772317760590901913757385565678444442279577116035162466729488620602851245950381374713216773477417724250613753393836100630463950005690429689779429876001044112119932166673259478462157063731116618453584343730157671941573347148829037707541133392753124925128561548673442045867960164843095336134447091350902295686759370307390880858485666741183232841038080836767764216398810502236896563300776683856146610875467056153448334929213706158472535083498307466860020315920333945632814565932041512267763944723468265476345266634163934319247636421520204214532978448204352734741418406107559416778916013151074302596652846104120314985509922627759443048844250086698906358422102716739122873640541831864617514712573057584872574330841670368347194371082092322209421166328009012257901634323030086432459393267421096643012288279058096595831797638975915246285154444548829207663502785253806032394407265748896441293693989804805815718277753701254679930827496606377364042228593311234238604818809257382165174056829093090372871256564406800559312930143488382001114261091096646038802198734363390301167518156535131492855926994911826000690170173146328719969110062363864415191396810427919251938531251448393263841041195410054527305799383666043466406283731820349135418831650351356308231274467475990706782498523961819415539822935081509297693793333571776951220510024444162307380584135809887441488141886833826979830381079992706207011222466731070493674691034820360592286600565715602411298822305680780779858040704666087669479168419063180129987983438181996575905481917087597478760861801870295409609544625341213115295711155168651011470702797413596862125023273133563354219141407011925151909078516294550684933194991863032394853763327279016919091688798458810935957554956247065621801156871095083009026442927954326791028375171540290508855255615541207575233596856466301335690368707189713643218834025029422578519718399084527062497534608814864149956081498613906807367184150854914493943184528387804328193337818338601877892740025508476005293835926411754824780601814233018893164431791757729573914651086253424451779342667287169300014292330164361544713516029840361896031811006169513821834842799268414020833526251616930990525387669987335974177701880208264093005674833890009208230748842690252353478361246841612188402085763009955643025914413398478758082746055504882202716408706707307575239697828478568240580255014027944058512471205339083644507105402512918129382524309266533416240690303150216831862239115430359745365119505842637291849012649860476406731891752831547806525507492079022748923946385564023656220353421696076237062570835684603698322155524980303334462036027853757721037380352306692726955383236045643781667241231424797939647084905225708899487351269150015174509892015308671879249888926467048132645320554783058394157338790711365579305177440619751665648456585472659406325143586410483043871462817863719035367051625449185971368479660162422926555946562105736504501083563126598414159942543579256661791742790264251350564128734278539657360494135088870562686972676673990653563790492184369411452247122114170860931985317351307217524398222709451746840409168697938927317265621408837010660579062454432668722942783620747467893648544464002403763238296052495431331676430962665811393318320742929397630455035418490773302655443251526810308573930310498839903673844209794242043765072135155018944695921512869155311042276282252607188689499137487614929887974693596883370154887549075190107142967278375021710376493139377371513275540580673507345924474750860223518418468937585931004084942993521954936274865910346740042790914695795457377110989204481962910213055243419304245091517918994848774854151967545040779011131389721018426550975186111930962757915608920916758930579998733160459587637777577701916869763153820816546824596853429170971146460098755995888536162187150057917414940264543496567882883798281822027867108331496795129477565569981483369101892956460466164540127338728641940380828614569694719843938232374052834546115049297766143054674406893891536779969114380266667379274391728776109333863457991224785966420785234600190237180811270579801571509353417375734416122774132031676055005641639708185299053527962515905002432190838671935478985184495170353196609453542289934962012539701849454435329945160638410855337744057144806046768704590114102761591595393996952091640182181321866685070947781910621528129550748410664862355056760828836671624187438437993379703020426228832591598643871499992509493475896331008513674271026338589302793547294107462530511280684100234654899660238529414591943026400076484506655931531048822875521891529153361328924456895793248290648604560737613685885763875009613006843873503304812836259288863693895456439276875177773886680650812902911766470057469733478251471799907237221349825786230422333388063512719921184048822345129270075606824864274384373489722489291804456489387035980804192780702293477944055170440698318317315640767871663118022230202766648752959759071184890778639758004667638542379476027644770610278108151238354005381189172779505213879817052593725197638627449495647153441963376082987654473815037560488554085327302193479235152749121096722968317257014582972634226837577216651250635645935571001445333715688495728003362431581692966662638755589414432092544312862083282032611717784563237249283202791630357161019628918372347487002397616170288889172688445126991209059001583405775303460476286247151329548538525177263039982678686311598358859177399017746343372736902124042482810323782402346056147138600835821025839825873435442825627138112872921142968114282157321436940921761644056320422127874137957863713878187241817222641395310635139863467221317979935277628167066545366544387456876302445303804957667036726510400807670770193985506450115762113457005519237157134816182491376205310094089648355769601884195299603562003112949478690837830023592963920167463227990073650555386939412485675330428818977102443924217921234028095918757355940292385966835340082621689522660325283016421975522275726692838130365071273636544743648864590218943621248745011190280894775503623036307055435937020749173340221989534587128186236172300700505126058260368854470405227884159153470418667577511977437052646532462707125447222144992663021075372905098894780139320944063695982119617607757416556510457394316243934269663529431291407380457914531406351991862085614715935453799741708162686359502716299709061306410994018637142831250460438023216265597556566518506683192794746015917632328223810146578413032064117273413066136198166216796993445977974445881362366472716239391166651211598915426542009266836681401333531683080504598897820805967145585463172495036945458825974206975605727115211908604394155446140266917743607717692845016746731993896155369697570576224469134967782345825496056008498772328391615536814279193009045732486352095504366908987483261498677999806620493738126124038392715658782876906349192093911100436729728546768974002743961458905285252781582619426972178697242250675481261756266879639545346425770721633287308533679907651872079677325460007972662656646059649020895187868645372682913651621442055466382695653089522195117015449925651541940072916504318180445959700840427441331804287565061772018561753800718662465168975916014646349189867724449133747863842537989166312246183226010155521152371407917347774843643807890055695434467399589004360996149180680969461200197766400549526836875734610160643976219813199757200879269170196620852016588396445517546548464773277770534023460881640713204073247536985119175230031234044585683926553219116437927706644239006316698858454137631121431239561881859654095184400956980636674624896226054323482000856183416807285876869231030709889975118241991140657778908821381386637084633093734054555676338673772859337086009458666286676739869698231103832433228075974627970457127729876387934453919513279730737063533179703324625914070449804795306222545263107310676724422041963630669300129948951261070169287391593422336095712059705416552561242204973650008572629138354247105223515186990529292439848074924522062702933292519417092474691271060174954097672695220758608354743438577626048160563164327184130530970932495545230940323892159241980571240859215059572697567295255405509794493866361734733357821777191195728256908621890784619060108631161029061952867671331456035825508212308007116781204144224944936055385368954904033811278449478460303338643184436769347261826524685639269802418049387967720309741646181184422912891630342042622724901889670007006363914045768701942725389195102200546412004016354038306104030133522539875392265408404163482260962141623128837883598497068085457032311267178800572317274255476596188738534563381408620781763987512250648118498930700758935110442564992619142887644519735121620962315480102054505493584691214056700817762937398760723035557962195011792941450610011810862339595880503766260771010170084278511955249871654948636652028973456528673931334720289877152077206884184119169669189910769902938402002123552898329032596035826236557422159520935527878712521685570651295119803891275055894946921597511866811286286891325444832017970235542389688699004320964192773656897245184253410253400237151029913179761282821796966695188714242301519808042158063357696166017553776810058843542615200669989159232910054922797336094627848139877498767791323328750508174849595097115157096082376990194678577438698035267484365187021271928406893904792643458174501231614866156427961301372950245703237067834416776781115923783593292384563879030292370344108835619678890626269307187293051793905278756312464535745262844903524092065790475846204245901397664064353066964691132969044550140080724329355883741272908386706669108252263248945132743723181582071594780191899647541446866364693555549021270607601690610513094443021125457856330501863491216157474512229996366590280857763620472194207556472981677330044489873496793378773552603731028295211083085330511763057383058415689593306616328755159640552610883802481218918178747076878499781481843514035639695421712644419576640515490618413080130541350734277120

theorem ok : (starts certN).isSome = true := by decide +kernel

end PEqualNP.Outside.L_lib_29046

theorem PEqualNP.Outside.L_lib_29046 : ∀ (N : List (List ℕ)) (s t c1 c2 : ℕ) (rk : ℕ → ℕ),
  (∀ w : ℕ, w < N.length → ∀ y : ℕ, y ∈ N.getD w [] → y < N.length) →
  s < N.length → t < N.length → s ≠ t →
  (∀ w : ℕ, w < N.length → ∃ x y z : ℕ, x ∈ N.getD w [] ∧ y ∈ N.getD w [] ∧ z ∈ N.getD w [] ∧
     x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ w ∧ y ≠ w ∧ z ≠ w) →
  (∀ w y : ℕ, y ∈ N.getD w [] → w ≠ s → w ≠ t → w ≠ c1 → w ≠ c2 →
     y ≠ s → y ≠ t → y ≠ c1 → y ≠ c2 → rk w < rk y) →
  ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
    (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  exact PEqualNP.Outside.L_lib_29046.finish4
    (PEqualNP.Outside.L_lib_29046.noStart4 PEqualNP.Outside.L_lib_29046.certN PEqualNP.Outside.L_lib_29046.ok (PEqualNP.Outside.L_lib_29046.runImpossible4 5))
