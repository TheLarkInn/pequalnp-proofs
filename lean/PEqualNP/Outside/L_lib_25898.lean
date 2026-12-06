import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_lib_25898

private def rows : List (List ℕ) :=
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

private def val (A : ℕ → Bool) (l : ℕ) := A (l / 2) != (l % 2 == 1)

private def good (r : List ℕ) (A : ℕ → Bool) : Prop :=
  ∃ p < r.length, ∃ q < r.length, val A (r.getD p 0) ≠ val A (r.getD q 0)

private def img (f : ℕ → ℕ) (l : ℕ) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

private theorem img_var (f : ℕ → ℕ) (l : ℕ) : img f l / 2 = f (l / 2) / 2 := by
  unfold img
  omega

private theorem signed (B : ℕ → Bool) (f : ℕ → ℕ) (l : ℕ) :
    val (fun u => B u != (f u % 2 == 1)) l = (B (l / 2) != (img f l % 2 == 1)) := by
  rcases Nat.mod_two_eq_zero_or_one (f (l / 2)) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one l with k | k <;>
    cases b : B (l / 2) <;> simp [val, img, h, k, b]

private theorem mapped_at {r s : List ℕ} {f : ℕ → ℕ} (h : r.map (img f) = s)
    (p : ℕ) (hp : p < r.length) : img f (r.getD p 0) = s.getD p 0 := by
  subst s
  rw [List.getD_eq_getElem r 0 hp, List.getD_eq_getElem _ _ (by simpa using hp),
    List.getElem_map]

private theorem pull_good {r s : List ℕ} {f : ℕ → ℕ} (hm : r.map (img f) = s)
    (A : ℕ → Bool) (h : good s A) : good r (fun u => val A (f u)) := by
  have hl : r.length = s.length := by simpa using congrArg List.length hm
  obtain ⟨p, hp, q, hq, hn⟩ := h
  have atPos (k : ℕ) (hk : k < r.length) :
      val (fun u => val A (f u)) (r.getD k 0) = val A (s.getD k 0) := by
    rw [← mapped_at hm k hk]
    unfold val
    rw [img_var]
    exact signed (fun u => A (f u / 2)) f _
  exact ⟨p, by omega, q, by omega, by rwa [atPos p (by omega), atPos q (by omega)]⟩

private def repairs : List ℕ :=
  [4537644585786, 808999522062, 7836716864056, 825144479135, 16688913202784, 58411616082617,
   54835047358201, 12290998809376, 6788207588134, 443650335, 7887988036414, 4112909963070,
   410620191, 16688913198688, 40871289167545, 40272946892990, 40872362909369, 4555898196798,
   40816526290681, 410095903, 54835181375225, 16688913264228, 40872093687481, 807925813150,
   69407269722809, 16757631495784, 6736802583352, 65829090414329, 2184405686078, 189388787974,
   140004921630, 16551474310756, 57999350666171, 825144480159, 6734520881977, 7887719076670,
   3563087040318, 16688913200736, 2058875621113, 65829627375329, 6743638253870, 825152870171,
   4537644585790, 16757631627070, 16506159941753, 61432117649145, 72429730786500, 191536271622,
   65830700609249, 1907437440926, 106669790354641, 40880952839865, 40691974327993, 12359717106472,
   1838657670956, 41506676252345, 59181017915129, 41421849501369, 825148675867, 51873285288608,
   3563623911230, 893868152603, 825949802911, 16688912150116, 106661200420049, 16688913194592,
   16757631626856, 22897669426391]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem repair_ok : ∀ c < 68, ∀ d < 68, d ≠ c →
    good (rows.getD d []) (repairs.getD c 0).testBit := by
  unfold good
  decide +kernel

private structure Link where
  a : ℕ
  b : ℕ
  mask : ℕ

private def links : List Link := [
  ⟨171, 36, 241152638840151⟩, ⟨89, 36, 156269037588767⟩, ⟨117, 0, 174556753553709⟩, ⟨94, 0, 174556753537325⟩,
  ⟨57, 0, 106720791620821⟩, ⟨36, 0, 195448119872765⟩, ⟨107, 38, 240601908800835⟩, ⟨25, 38, 241077509169433⟩,
  ⟨160, 1, 174814449382186⟩, ⟨113, 1, 105543389558594⟩, ⟨102, 1, 192013504451386⟩, ⟨38, 1, 120662655393490⟩,
  ⟨193, 2, 106660661550293⟩, ⟨128, 2, 276937332124869⟩, ⟨62, 2, 195448119872765⟩, ⟨198, 3, 105543337848590⟩,
  ⟨190, 3, 105543388507918⟩, ⟨132, 3, 163811548180238⟩, ⟨26, 69, 4589184193326⟩, ⟨195, 4, 140599642447601⟩,
  ⟨129, 4, 199970582359793⟩, ⟨69, 4, 140479387562225⟩, ⟨35, 188, 193651909304710⟩, ⟨85, 175, 198677792607454⟩,
  ⟨148, 120, 59356920516542⟩, ⟨188, 5, 106668848831729⟩, ⟨175, 5, 119906741149425⟩, ⟨120, 5, 140599642447601⟩,
  ⟨119, 161, 81379838648582⟩, ⟨199, 137, 231824338047319⟩, ⟨75, 137, 161436266647827⟩, ⟨161, 11, 117912836649792⟩,
  ⟨137, 11, 120038711243488⟩, ⟨178, 6, 37099365568510⟩, ⟨11, 6, 265937383181791⟩, ⟨34, 177, 39297282051902⟩,
  ⟨114, 73, 209603686670766⟩, ⟨177, 7, 230753011092959⟩, ⟨73, 7, 107468117106142⟩, ⟨140, 8, 125206288920004⟩,
  ⟨104, 8, 107476699696638⟩, ⟨192, 92, 138340753366739⟩, ⟨127, 9, 122114086433505⟩, ⟨125, 9, 210363799624441⟩,
  ⟨92, 9, 209197687894753⟩, ⟨111, 10, 230752943983903⟩, ⟨101, 10, 141563714983199⟩, ⟨112, 12, 122860571868896⟩,
  ⟨150, 40, 198828120727295⟩, ⟨60, 40, 198815237922555⟩, ⟨40, 13, 140599642455777⟩, ⟨196, 14, 122860571868896⟩,
  ⟨153, 118, 198609106887086⟩, ⟨145, 118, 107463784521630⟩, ⟨118, 15, 138392293043415⟩, ⟨93, 15, 138392293043414⟩,
  ⟨44, 158, 40733851328185⟩, ⟨146, 81, 210913622548217⟩, ⟨181, 16, 198944086859451⟩, ⟨158, 16, 187098045389609⟩,
  ⟨131, 16, 151879578198302⟩, ⟨81, 16, 198943482876603⟩, ⟨64, 17, 140599642119905⟩, ⟨61, 17, 138392293045463⟩,
  ⟨41, 17, 138400882978007⟩, ⟨200, 18, 240533894847233⟩, ⟨76, 18, 122868893163232⟩, ⟨156, 32, 240758406139222⟩,
  ⟨197, 19, 198746520805567⟩, ⟨66, 19, 180329685307839⟩, ⟨65, 19, 198836710858491⟩, ⟨32, 19, 111874612186366⟩,
  ⟨169, 20, 105543343218502⟩, ⟨59, 20, 244928185359105⟩, ⟨50, 20, 240740053274966⟩, ⟨37, 20, 116263636115140⟩,
  ⟨88, 39, 140599642451681⟩, ⟨189, 21, 117844115075872⟩, ⟨39, 21, 152618585938729⟩, ⟨162, 86, 37092925214654⟩,
  ⟨157, 86, 187115227323177⟩, ⟨86, 22, 138398734380247⟩, ⟨174, 123, 141563714985755⟩, ⟨123, 23, 138398734380247⟩,
  ⟨115, 121, 135505027935808⟩, ⟨96, 121, 82728469802560⟩, ⟨78, 121, 239985111756865⟩, ⟨143, 90, 209197687894241⟩,
  ⟨139, 90, 107270513880260⟩, ⟨121, 24, 176729793081262⟩, ⟨90, 24, 198995626434219⟩, ⟨185, 124, 181109233143038⟩,
  ⟨203, 186, 177031565078265⟩, ⟨124, 122, 106677858197201⟩, ⟨186, 191, 159154548347167⟩, ⟨122, 191, 174006984053033⟩,
  ⟨97, 191, 59108530180281⟩, ⟨191, 27, 122869982850784⟩, ⟨138, 27, 125206305696964⟩, ⟨130, 58, 118462693121744⟩,
  ⟨77, 58, 111874612719352⟩, ⟨47, 58, 209058091901152⟩, ⟨91, 28, 152567084079417⟩, ⟨58, 28, 180329615840187⟩,
  ⟨82, 100, 71111109976326⟩, ⟨110, 33, 4387787870014⟩, ⟨100, 29, 139912413081312⟩, ⟨67, 29, 105543405285190⟩,
  ⟨33, 29, 137705059413702⟩, ⟨103, 30, 152068829408041⟩, ⟨79, 30, 240618819710295⟩, ⟨99, 187, 139911261728480⟩,
  ⟨187, 168, 104444988693830⟩, ⟨152, 106, 187658270255916⟩, ⟨168, 31, 41423159795388⟩, ⟨106, 31, 129604252847319⟩,
  ⟨180, 108, 198944623697595⟩, ⟨108, 42, 240603721093463⟩, ⟨154, 43, 240595131158871⟩, ⟨48, 43, 240603721093463⟩,
  ⟨141, 45, 72416884809503⟩, ⟨87, 45, 181010439442878⟩, ⟨109, 164, 268291162927297⟩, ⟨164, 179, 37093963304894⟩,
  ⟨133, 74, 94548809424646⟩, ⟨179, 46, 174011159933025⟩, ⟨74, 46, 209195532021985⟩, ⟨194, 151, 106669251484881⟩,
  ⟨155, 49, 240602647351639⟩, ⟨151, 49, 198608569999790⟩, ⟨182, 51, 198961266695867⟩, ⟨126, 51, 174771231362846⟩,
  ⟨184, 70, 40406090898686⟩, ⟨70, 52, 140582458388673⟩, ⟨183, 159, 104856148718337⟩, ⟨176, 54, 115577548332753⟩,
  ⟨159, 54, 106780786416855⟩, ⟨134, 54, 36418613997305⟩, ⟨95, 55, 159293244678406⟩, ⟨63, 55, 174694190291753⟩,
  ⟨173, 167, 181154316672955⟩, ⟨167, 56, 174144434477865⟩, ⟨172, 68, 241702394654038⟩, ⟨201, 71, 140548098650305⟩,
  ⟨147, 71, 281216873820385⟩, ⟨105, 71, 276885792517313⟩, ⟨170, 72, 210290789374201⟩, ⟨136, 72, 51875431722665⟩,
  ⟨84, 80, 41492013490110⟩, ⟨135, 83, 210965699026681⟩, ⟨165, 98, 125197606182103⟩, ⟨166, 116, 276199570861398⟩,
  ⟨149, 142, 72414737325855⟩, ⟨144, 142, 140597493788409⟩, ⟨202, 163, 269207601405143⟩]

private def roots : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
   24, 27, 28, 29, 30, 31, 42, 43, 45, 46, 49, 51, 52, 53, 54, 55, 56, 68, 71, 72,
   80, 83, 98, 116, 142, 163]

private def orig (t : ℕ) := (rows.getD (t / 3) []).getD (t % 3) 0

private def fixed (e : Link) (t : ℕ) : Option Bool :=
  let l := orig t
  let sign := l % 2 == 1
  if l / 2 = orig e.a / 2 then
    if t = e.a then some (true != sign) else if t = e.b then some (false != sign) else none
  else some (e.mask.testBit (l / 2) != sign)

private def covers (e : Link) : Bool :=
  (List.range 68).all fun c =>
    (List.range 3).any (fun p => fixed e (3*c+p) == some true) &&
    (List.range 3).any (fun p => fixed e (3*c+p) == some false)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem links_ok : links.all covers = true := by decide +kernel

private def collapse : List Link → ℕ → ℕ
  | [], t => t
  | e :: es, t => collapse es (if t = e.a then e.b else t)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem roots_ok :
    (List.range 204).all (fun t => roots.contains (collapse links t)) = true := by decide +kernel

private theorem fixed_sound (e : Link) (g : ℕ → ℕ) (hn : g e.a ≠ g e.b) (t : ℕ) (b : Bool)
    (h : fixed e t = some b) :
    ((if orig t / 2 = orig e.a / 2 then decide (g t = g e.a) else e.mask.testBit (orig t / 2))
      != (orig t % 2 == 1)) = b := by
  by_cases hv : orig t / 2 = orig e.a / 2
  · by_cases ha : t = e.a
    · subst t
      simpa [fixed] using h
    · by_cases hb : t = e.b
      · subst t
        simpa [fixed, hv, ha, Ne.symm hn] using h
      · simp [fixed, hv, ha, hb] at h
  · simpa [fixed, hv] using h

private theorem collapse_eq (g : ℕ → ℕ) (es : List Link)
    (h : ∀ e ∈ es, g e.a = g e.b) (t : ℕ) : g (collapse es t) = g t := by
  induction es generalizing t with
  | nil => rfl
  | cons e es ih =>
    rw [collapse, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    split
    · next ht => exact (h e List.mem_cons_self).symm.trans (congrArg g ht.symm)
    · rfl

private def mixed3 (lit : ℕ → ℕ) (A : ℕ → Bool) (c : ℕ) : Prop :=
  ∃ p < 3, ∃ q < 3, val A (lit (3*c+p)) ≠ val A (lit (3*c+q))

private theorem no_cut (lit f : ℕ → ℕ) (hm : ∀ t < 204, img f (lit t) = orig t)
    (hu : ∀ u < 68, ∃ t < 204, lit t / 2 = u)
    (bad : ¬ ∃ A, ∀ c < 68, mixed3 lit A c) : False := by
  let g (t : ℕ) := lit t / 2
  have lock (e : Link) (he : e ∈ links) : g e.a = g e.b := by
    by_contra hn
    apply bad
    let B (u : ℕ) := if f u / 2 = orig e.a / 2 then decide (u = g e.a)
      else e.mask.testBit (f u / 2)
    let A (u : ℕ) := B u != (f u % 2 == 1)
    have agree (t : ℕ) (ht : t < 204) (b : Bool) (h : fixed e t = some b) :
        val A (lit t) = b := by
      have hv := (img_var f (lit t)).symm.trans (congrArg (fun l => l / 2) (hm t ht))
      change f (lit t / 2) / 2 = orig t / 2 at hv
      change val (fun u => B u != (f u % 2 == 1)) (lit t) = b
      rw [signed, hm t ht]
      dsimp only [B]
      rw [hv]
      exact fixed_sound e g hn t b h
    refine ⟨A, fun c hc => ?_⟩
    have h := List.all_eq_true.mp links_ok e he
    simp only [covers, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      beq_iff_eq] at h
    obtain ⟨⟨p, hp, hpt⟩, ⟨q, hq, hqf⟩⟩ := h c hc
    exact ⟨p, hp, q, hq, by rw [agree _ (by omega) true hpt, agree _ (by omega) false hqf]; decide⟩
  let r (i : Fin roots.length) : Fin 68 := ⟨g (roots.getD i.val 0) % 68, Nat.mod_lt _ (by decide)⟩
  have sur : Function.Surjective r := by
    intro u
    obtain ⟨t, ht, hv⟩ := hu u.val u.isLt
    have mem : collapse links t ∈ roots := by
      simpa using List.all_eq_true.mp roots_ok t (List.mem_range.mpr ht)
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
    refine ⟨⟨i, hi⟩, Fin.ext ?_⟩
    change g (roots.getD i 0) % 68 = u.val
    rw [List.getD_eq_getElem _ _ hi, eq, collapse_eq g links lock]
    exact (congrArg (fun k => k % 68) hv).trans (Nat.mod_eq_of_lt u.isLt)
  have n := Fintype.card_le_of_surjective r sur
  simp only [Fintype.card_fin] at n
  exact (by decide : ¬ 68 ≤ roots.length) n

private theorem triples : ∀ d < 68, (rows.getD d []).length = 3 := by decide +kernel

private theorem impossible (cp : List (List ℕ)) (f : ℕ → ℕ) (hlen : cp.length ≤ 68)
    (used : ∀ v < cp.length, ∃ c < cp.length, ∃ p < (cp.getD c []).length,
      (cp.getD c []).getD p 0 / 2 = v)
    (bad : ¬ ∃ A, ∀ c < cp.length, good (cp.getD c []) A)
    (maps : ∀ c < cp.length, ∃ d < rows.length,
      (cp.getD c []).map (img f) = rows.getD d []) : False := by
  classical
  let R (i : Fin cp.length) := cp.getD i.val []
  have total (i : Fin cp.length) : ∃ d : Fin 68, (R i).map (img f) = rows.getD d.val [] := by
    obtain ⟨d, hd, hm⟩ := maps i.val i.isLt
    exact ⟨⟨d, hd⟩, hm⟩
  choose g hg using total
  have sur : Function.Surjective g := by
    intro d
    by_contra hn
    apply bad
    refine ⟨fun u => val (repairs.getD d.val 0).testBit (f u), fun c hc => ?_⟩
    let i : Fin cp.length := ⟨c, hc⟩
    exact pull_good (hg i) _ (repair_ok d.val d.isLt (g i).val (g i).isLt
      (fun h => hn ⟨i, Fin.ext h⟩))
  have hlower := Fintype.card_le_of_surjective g sur
  simp only [Fintype.card_fin] at hlower
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).2
    ⟨sur, by simpa only [Fintype.card_fin] using Nat.le_antisymm hlen hlower⟩)
  let row (d : ℕ) := R (e.symm ⟨d % 68, Nat.mod_lt _ (by decide)⟩)
  have row_fin (j : Fin 68) : row j.val = R (e.symm j) := by
    dsimp only [row]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have row_src (i : Fin cp.length) : row (e i).val = R i := by
    rw [row_fin, e.symm_apply_apply]
  have mapped (d : ℕ) (hd : d < 68) : (row d).map (img f) = rows.getD d [] := by
    let j : Fin 68 := ⟨d, hd⟩
    have h := hg (e.symm j)
    change (R (e.symm j)).map (img f) = rows.getD (e (e.symm j)).val [] at h
    rw [e.apply_symm_apply] at h
    rw [show row d = R (e.symm j) from row_fin j]
    exact h
  have size (d : ℕ) (hd : d < 68) : (row d).length = 3 := by
    have h := congrArg List.length (mapped d hd)
    simpa only [List.length_map, triples d hd] using h
  let lit (t : ℕ) := (row (t / 3)).getD (t % 3) 0
  have pos (d p : ℕ) (hp : p < 3) : lit (3*d+p) = (row d).getD p 0 := by
    simp only [lit, show (3*d+p)/3 = d by omega, show (3*d+p)%3 = p by omega]
  apply no_cut lit f
  · intro t ht
    exact mapped_at (mapped (t/3) (by omega)) (t%3) (by rw [size _ (by omega)]; omega)
  · intro u hu
    obtain ⟨c, hc, p, hp, hv⟩ := used u (by omega)
    let i : Fin cp.length := ⟨c, hc⟩
    have hr : row (e i).val = cp.getD c [] := row_src i
    have hd := (e i).isLt
    rw [← hr, size _ hd] at hp
    exact ⟨3*(e i).val+p, by omega, by rw [pos _ p hp, hr]; exact hv⟩
  · rintro ⟨A, hA⟩
    apply bad
    refine ⟨A, fun c hc => ?_⟩
    let i : Fin cp.length := ⟨c, hc⟩
    have hr : row (e i).val = cp.getD c [] := row_src i
    have hd := (e i).isLt
    obtain ⟨p, hp, q, hq, hn⟩ := hA (e i).val hd
    rw [pos _ p hp, pos _ q hq, hr] at hn
    rw [← hr] at hn ⊢
    exact ⟨p, by rwa [size _ hd], q, by rwa [size _ hd], hn⟩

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
  obtain ⟨cp, f, ⟨⟨_, used⟩, bad, _, maps⟩, len⟩ := h rows rfl
  exact impossible cp f len used bad maps
