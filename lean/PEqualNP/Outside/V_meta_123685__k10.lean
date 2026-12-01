import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123685__k10

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))

theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩

theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩

theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩

theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m

def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)

def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem promiseWord {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := promiseWord raw goal A hRaw hGoal C hfan hrep
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega

theorem promiseLowerStock {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : Lower mask stock goal min) : Lower mask raw goal min := by
  have hs : ∀ w ∈ raw, AvailableWord mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (buildsWeaken hs built) (availableWeaken (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)

def ubCirc : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩,
  ⟨.or, [2, 8]⟩,
  ⟨.or, [3, 6]⟩,
  ⟨.or, [4, 5]⟩,
  ⟨.or, [7, 13]⟩,
  ⟨.or, [10, 11]⟩,
  ⟨.or, [11, 13]⟩,
  ⟨.and, [12, 16]⟩,
  ⟨.and, [14, 15]⟩,
  ⟨.or, [17, 18]⟩], 19⟩

def fanInTwoB (C : PEqualNP.CircuitLowerBounds.Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | PEqualNP.CircuitLowerBounds.GateOp.and => true | PEqualNP.CircuitLowerBounds.GateOp.or => true | PEqualNP.CircuitLowerBounds.GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : PEqualNP.CircuitLowerBounds.Circuit) (h : fanInTwoB C = true) : PEqualNP.MetaComplexity.FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

def readsBackB (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) : Bool :=
  (List.range C.gates.length).all fun j =>
    (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.all fun i => Nat.blt i (n + j)

theorem readsBackB_sound (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) (h : readsBackB n C = true) : PEqualNP.MetaComplexity.NestedCover.ReadsBack n C := by
  intro j hj i hi
  have h1 := List.all_eq_true.1 h j (List.mem_range.2 hj)
  have h2 := List.all_eq_true.1 h1 i hi
  simpa [Nat.blt_eq] using h2

theorem ubFan : PEqualNP.MetaComplexity.FanInTwo ubCirc := fanInTwoB_sound ubCirc (by decide +kernel)

theorem ubReads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 ubCirc := readsBackB_sound 10 ubCirc (by decide +kernel)

theorem ubRep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788005 (5 * i.val + j.val)) ubCirc := by decide +kernel

structure Certified where
  mask : Nat
  stock : List Nat
  goal : Nat
  minimum : Nat
  lower : Lower mask stock goal minimum

def cutOK (m g fuel : Nat) (ws : List Nat) (f : Certified) : Bool :=
  m &&& f.mask == f.mask && g &&& f.mask == f.goal && f.goal != 0 && f.goal != f.mask &&
    Nat.blt fuel (f.minimum + flatCount f.mask ws) &&
    ws.all (fun w => availableB f.mask f.stock (w &&& f.mask))

theorem cutImpossible {m g fuel : Nat} {ws : List Nat} {f : Certified}
    (h : cutOK m g fuel ws f = true) : ¬ WordViable m g (fuel,ws,[]) := by
  rintro ⟨nd,k,t,cap,live⟩
  simp only [cutOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨sub,eq⟩,nz⟩,nf⟩,lt⟩,all⟩ := h
  have proper : ¬ maskedFlat f.mask g := by simpa [maskedFlat,eq] using And.intro nz nf
  obtain ⟨n,cost,build⟩ := maskedBuild live f.mask sub proper
  change n + (flatSet f.mask ws.toFinset).card ≤ k at cost
  rw [← flatCountCard f.mask nd] at cost
  change n + flatCount f.mask ws ≤ k at cost
  have supply : ∀ w ∈ projectedStock f.mask ws.toFinset, AvailableWord f.mask f.stock w := by
    intro w hw
    simp only [projectedStock,visibleWords,Finset.mem_insert,Finset.mem_image,List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v,hv,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp all v hv)
  obtain ⟨vs,budget,built,hit⟩ := buildableWords build supply
  rw [eq] at hit
  have lb := f.lower vs built hit
  change k ≤ fuel at cap
  omega

def rejected (m g fuel : Nat) (ws : List Nat) : Bool :=
  Nat.blt (fuel+1) ws.length ||
    !dagPartition (Nat.beq ws.length (fuel+1)) ws g (m ^^^ g)

theorem notRejected {m g fuel : Nat} {ws : List Nat} (mg : Masked m g)
    (v : WordViable m g (fuel,ws,[])) : rejected m g fuel ws = false := by
  obtain ⟨nd,k,t,cap,live⟩ := v
  change k ≤ fuel at cap
  change LiveWord m g k t ws.toFinset at live
  have count := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at count
  change ws.length + t ≤ k+1 at count
  have width : Nat.blt (fuel+1) ws.length = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    rw [Nat.blt_eq] at bad
    omega
  have ok := dagPartitionLive (directed := Nat.beq ws.length (fuel+1)) mg live (by
    intro tight
    rw [Nat.beq_eq] at tight
    omega)
  simp [rejected,width,ok]

def scanGates (n : Nat) (test : Nat → Bool) : Bool :=
  treeBlock 0 n fun a =>
    treeBlock 0 2 (fun keep => test (gateToken a a 2 keep)) &&
    treeBlock (a+1) (n-(a+1)) (fun b =>
      treeBlock 0 2 (fun op => treeBlock 0 4 (fun keep => test (gateToken a b op keep))))

theorem scanAt {n a b op keep : Nat} {test : Nat → Bool}
    (h : scanGates n test = true) (ha : a < n)
    (legal : (a=b ∧ op=2 ∧ keep<2) ∨ (a<b ∧ b<n ∧ op<2 ∧ keep<4)) :
    test (gateToken a b op keep) = true := by
  have atA := treeBlock_at h (Nat.zero_le a) (by omega)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,ho,hk⟩
  · have atKeep := treeBlock_at unary (i:=keep) (Nat.zero_le _) (by simpa using hk)
    exact atKeep
  · have atB := treeBlock_at binary (i:=b) (by omega) (by omega)
    have atO := treeBlock_at atB (i:=op) (Nat.zero_le _) (by simpa using ho)
    have atKeep := treeBlock_at atO (i:=keep) (Nat.zero_le _) (by simpa using hk)
    exact atKeep

theorem childBudget {m token k : Nat} {ws : List Nat} {c : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : childState m token (k+1,ws,[]) = some c) : c.1 = k := by
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4*3*64)
  let b := token / (4*3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let out := if op == 0 then x &&& y else if op == 1 then x ||| y else m ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := k+1 == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale := out == 0 || out == m || ws.contains out
  change (if bad then none else if stale then none else
    some (k+1-1,insertWord out rest,[(out,x,y)])) = some c at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact (congrArg Prod.fst (Option.some.inj h)).symm

structure Dead (m g k : Nat) where
  words : List Nat
  proof : ¬ WordViable m g (k,words,[])

def covered (m g k : Nat) (ws : List Nat) (refs : List (Dead m g k)) : Bool :=
  rejected m g k ws || refs.any (fun d => d.words == ws)

theorem coveredSound {m g k : Nat} {ws : List Nat} {refs : List (Dead m g k)}
    (mg : Masked m g) (h : covered m g k ws refs = true) : ¬ WordViable m g (k,ws,[]) := by
  intro v
  simp only [covered, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  rcases h with bad | ⟨d,_,eq⟩
  · rw [notRejected mg v] at bad
    contradiction
  · rw [← eq] at v
    exact d.proof v

def childrenOK (m g k : Nat) (ws : List Nat) (refs : List (Dead m g k)) : Bool :=
  !ws.contains g && decide (ws.length ≤ 64) &&
    (scanGates ws.length fun token =>
      dagTooWide ws.length (k+1) token ||
        (match childState m token (k+1,ws,[]) with
         | none => true
         | some c => dagForceWords c.2.1 (fun words => covered m g k words refs)))

def byChildren {m g : Nat} (k : Nat) (ws : List Nat) (refs : List (Dead m g k))
    (mg : Masked m g) (checked : childrenOK m g k ws refs = true) : Dead m g (k+1) := by
  refine ⟨ws,?_⟩
  intro v
  rcases Bool.and_eq_true_iff.mp checked with ⟨base,scan⟩
  rcases Bool.and_eq_true_iff.mp base with ⟨absent,width⟩
  obtain hit | ⟨c,⟨a,b,op,keep,ha,legal,eq⟩,cv⟩ := wordProgress (of_decide_eq_true width) v
  · change g ∈ ws at hit
    simp [List.contains_iff_mem,hit] at absent
  · have h := scanAt scan ha legal
    change (dagTooWide ws.length (k+1) (gateToken a b op keep) || _) = true at h
    simp only [eq, dagForceWordsEq, Bool.or_eq_true] at h
    obtain ⟨nd,j,t,cap,live⟩ := cv
    rcases h with wide | cov
    · have lt := dagWideChild eq wide
      have size := (liveWordSize live).2
      rw [List.toFinset_card_of_nodup nd] at size
      omega
    · rw [childBudget eq] at cap
      exact coveredSound mg cov ⟨nd,j,t,cap,live⟩

def byCut {m g : Nat} (k : Nat) (ws : List Nat) (f : Certified)
    (ok : cutOK m g k ws f = true) : Dead m g k := ⟨ws,cutImpossible ok⟩

def finish {m g : Nat} (fuel : Nat) (stock : List Nat) (refs : List (Dead m g fuel))
    (proper : properWord m g) (mg : Masked m g)
    (masked : stock.all (fun w => w &&& m == w) = true) (nd : stock.Nodup)
    (ok : treeBlock 0 (2 ^ stock.length) (fun tok => covered m g fuel (rootWords stock tok) refs) = true) :
    Certified := by
  refine ⟨m,stock,g,fuel+1,?_⟩
  intro vs builds hit
  by_contra! small
  obtain ⟨k,t,S,cap,live,sub⟩ := extractWordLive (stockMaskedOfCheck masked) builds hit proper
  have hsub : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨tok,htok,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr hsub] at eq
  have tested := treeBlock_at ok (Nat.zero_le tok) (by simpa using htok)
  apply coveredSound mg tested
  exact ⟨(rootWordSublist stock tok).nodup nd,k,t,by change k ≤ fuel; omega,by simpa only [eq] using live⟩


theorem mask0 : Masked 0x1bdec00 0xa48c00 := by unfold Masked; decide +kernel
def n0 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x842000, 0x1bd8000] [] mask0 (by decide +kernel)
def n1 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xdec00, 0x108400, 0x210800, 0x842000] [] mask0 (by decide +kernel)
def n2 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0xdec00, 0x108400, 0x210800, 0x842000] [] mask0 (by decide +kernel)
def n3 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x216c00, 0x318c00, 0x842000] [] mask0 (by decide +kernel)
def n4 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x216c00, 0x842000] [n3] mask0 (by decide +kernel)
def n5 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x846c00] [] mask0 (by decide +kernel)
def n6 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x842000, 0x1b06c00] [] mask0 (by decide +kernel)
def n7 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x2d8800, 0x842000] [] mask0 (by decide +kernel)
def n8 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x210800, 0x8da000, 0x94a400] [] mask0 (by decide +kernel)
def n9 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x842000, 0x8da000] [n8] mask0 (by decide +kernel)
def n10 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x210800, 0x842000, 0x1ad6800] [] mask0 (by decide +kernel)
def n11 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0xd8000, 0x318c00, 0x94a400] [] mask0 (by decide +kernel)
def n12 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x318c00, 0x842000] [n11] mask0 (by decide +kernel)
def n13 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0xd8000, 0x318c00, 0xa52800] [] mask0 (by decide +kernel)
def n14 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x210800, 0x318c00, 0x842000] [n3,n13] mask0 (by decide +kernel)
def n15 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x94a400] [n11] mask0 (by decide +kernel)
def n16 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0xd8000, 0x94a400, 0xa52800] [] mask0 (by decide +kernel)
def n17 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x210800, 0x842000, 0x94a400] [n8,n16] mask0 (by decide +kernel)
def n18 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x842000, 0x19ce400] [] mask0 (by decide +kernel)
def n19 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0xa52800] [n13] mask0 (by decide +kernel)
def n20 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x842000, 0xa52800] [n16] mask0 (by decide +kernel)
def n21 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x139cc00] [] mask0 (by decide +kernel)
def n22 : Dead 0x1bdec00 0xa48c00 6 := byChildren 5 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x842000] [n0,n1,n2,n4,n5,n6,n7,n9,n10,n12,n14,n15,n17,n18,n19,n20,n21] mask0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert0 : Certified :=
  finish 6 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x842000] [n22] (by unfold properWord; decide +kernel) mask0
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask1 : Masked 0x900009 0x800001 := by unfold Masked; decide +kernel
def n23 : Dead 0x900009 0x800001 2 := byChildren 1 [0x100001, 0x900000] [] mask1 (by decide +kernel)
def n24 : Dead 0x900009 0x800001 2 := byChildren 1 [0x9, 0x800008] [] mask1 (by decide +kernel)
def n25 : Dead 0x900009 0x800001 3 := byChildren 2 [0x9, 0x100001] [n23,n24] mask1 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert1 : Certified :=
  finish 3 [0x9, 0x100001] [n25] (by unfold properWord; decide +kernel) mask1
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask2 : Masked 0x600006 0x200004 := by unfold Masked; decide +kernel
def n26 : Dead 0x600006 0x200004 2 := byChildren 1 [0x200002, 0x600000] [] mask2 (by decide +kernel)
def n27 : Dead 0x600006 0x200004 2 := byChildren 1 [0x6, 0x400004] [] mask2 (by decide +kernel)
def n28 : Dead 0x600006 0x200004 3 := byChildren 2 [0x6, 0x200002] [n26,n27] mask2 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert2 : Certified :=
  finish 3 [0x6, 0x200002] [n28] (by unfold properWord; decide +kernel) mask2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask3 : Masked 0x300003 0x200001 := by unfold Masked; decide +kernel
def n29 : Dead 0x300003 0x200001 2 := byChildren 1 [0x100001, 0x300000] [] mask3 (by decide +kernel)
def n30 : Dead 0x300003 0x200001 2 := byChildren 1 [0x3, 0x200002] [] mask3 (by decide +kernel)
def n31 : Dead 0x300003 0x200001 3 := byChildren 2 [0x3, 0x100001] [n29,n30] mask3 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert3 : Certified :=
  finish 3 [0x3, 0x100001] [n31] (by unfold properWord; decide +kernel) mask3
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask4 : Masked 0x300003 0x200001 := by unfold Masked; decide +kernel
def n32 : Dead 0x300003 0x200001 2 := byChildren 1 [0x200002, 0x300000] [] mask4 (by decide +kernel)
def n33 : Dead 0x300003 0x200001 2 := byChildren 1 [0x3, 0x100001] [] mask4 (by decide +kernel)
def n34 : Dead 0x300003 0x200001 3 := byChildren 2 [0x3, 0x200002] [n32,n33] mask4 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert4 : Certified :=
  finish 3 [0x3, 0x200002] [n34] (by unfold properWord; decide +kernel) mask4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask5 : Masked 0x300003 0x200001 := by unfold Masked; decide +kernel
def n35 : Dead 0x300003 0x200001 2 := byChildren 1 [0x100001, 0x300000] [] mask5 (by decide +kernel)
def n36 : Dead 0x300003 0x200001 2 := byChildren 1 [0x3, 0x200002] [] mask5 (by decide +kernel)
def n37 : Dead 0x300003 0x200001 3 := byChildren 2 [0x3, 0x100001] [n35,n36] mask5 (by decide +kernel)
def n38 : Dead 0x300003 0x200001 2 := byChildren 1 [0x200002, 0x300000] [] mask5 (by decide +kernel)
def n39 : Dead 0x300003 0x200001 2 := byChildren 1 [0x3, 0x100001] [] mask5 (by decide +kernel)
def n40 : Dead 0x300003 0x200001 3 := byChildren 2 [0x3, 0x200002] [n38,n39] mask5 (by decide +kernel)
def n41 : Dead 0x300003 0x200001 3 := byChildren 2 [0x3, 0x100001, 0x200002] [] mask5 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert5 : Certified :=
  finish 3 [0x3, 0x100001, 0x200002] [n37,n40,n41] (by unfold properWord; decide +kernel) mask5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask6 : Masked 0x1bdec00 0xa48c00 := by unfold Masked; decide +kernel
def n42 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x210800, 0x842000, 0x1b00000, 0x1bd8000] [] mask6 (by decide +kernel)
def n43 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x10ec00, 0x318c00, 0x842000, 0x1b00000] [] mask6 (by decide +kernel)
def n44 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x10ec00, 0x210800, 0x842000, 0x1b00000] [n43] mask6 (by decide +kernel)
def n45 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x846c00, 0x1b00000] [] mask6 (by decide +kernel)
def n46 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x842000, 0x1b06c00] [] mask6 (by decide +kernel)
def n47 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x210800, 0x842000, 0x1b00000, 0x1b06c00] [] mask6 (by decide +kernel)
def n48 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x210800, 0x842000, 0x1ad6800, 0x1b00000] [] mask6 (by decide +kernel)
def n49 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x318c00, 0x94a400, 0x1b00000] [] mask6 (by decide +kernel)
def n50 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x318c00, 0x842000, 0x1b00000] [n43,n49] mask6 (by decide +kernel)
def n51 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x318c00, 0xa52800, 0x1b00000] [] mask6 (by decide +kernel)
def n52 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x210800, 0x318c00, 0x842000, 0x1b00000] [n51] mask6 (by decide +kernel)
def n53 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x94a400, 0x1b00000] [n49] mask6 (by decide +kernel)
def n54 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x94a400, 0xa52800, 0x1b00000] [] mask6 (by decide +kernel)
def n55 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x210800, 0x842000, 0x94a400, 0x1b00000] [n54] mask6 (by decide +kernel)
def n56 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x210800, 0x842000, 0x1b00000, 0x1b08400] [] mask6 (by decide +kernel)
def n57 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x842000, 0x19ce400, 0x1b00000] [] mask6 (by decide +kernel)
def n58 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0xa52800, 0x1b00000] [n51] mask6 (by decide +kernel)
def n59 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x108400, 0xa52800, 0x1b42000] [] mask6 (by decide +kernel)
def n60 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x842000, 0xa52800, 0x1b00000] [n54,n59] mask6 (by decide +kernel)
def n61 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x139cc00, 0x1b00000] [] mask6 (by decide +kernel)
def n62 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x842000, 0x1b42000] [n59] mask6 (by decide +kernel)
def n63 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xdec00, 0x108400, 0x210800, 0x842000] [] mask6 (by decide +kernel)
def n64 : Dead 0x1bdec00 0xa48c00 6 := byChildren 5 [0x6c00, 0x108400, 0x210800, 0x842000, 0x1b00000] [n42,n44,n45,n46,n47,n48,n50,n52,n53,n55,n56,n57,n58,n60,n61,n62,n63] mask6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert6 : Certified :=
  finish 6 [0x6c00, 0x108400, 0x210800, 0x842000, 0x1b00000] [n64] (by unfold properWord; decide +kernel) mask6
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask7 : Masked 0x1bdec00 0xa48c00 := by unfold Masked; decide +kernel
def n65 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x210800, 0x842000, 0x1b00000, 0x1b06c00] [] mask7 (by decide +kernel)
def n66 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x1d8400, 0x210800, 0x94a400, 0x1b00000] [] mask7 (by decide +kernel)
def n67 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x1d8400, 0x210800, 0x842000, 0x1b00000] [n66] mask7 (by decide +kernel)
def n68 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x2d8800, 0x842000, 0x1b00000] [] mask7 (by decide +kernel)
def n69 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x842000, 0x1bd8000] [] mask7 (by decide +kernel)
def n70 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x210800, 0x842000, 0x1b00000, 0x1bd8000] [] mask7 (by decide +kernel)
def n71 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x210800, 0x842000, 0x1ad6800, 0x1b00000] [] mask7 (by decide +kernel)
def n72 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x318c00, 0x94a400, 0x1b00000] [] mask7 (by decide +kernel)
def n73 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x318c00, 0x842000, 0x1b00000] [n72] mask7 (by decide +kernel)
def n74 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x318c00, 0xa52800, 0x1b00000] [] mask7 (by decide +kernel)
def n75 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x210800, 0x318c00, 0x842000, 0x1b00000] [n74] mask7 (by decide +kernel)
def n76 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x94a400, 0x1b00000] [n66,n72] mask7 (by decide +kernel)
def n77 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x94a400, 0xa52800, 0x1b00000] [] mask7 (by decide +kernel)
def n78 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x210800, 0x842000, 0x94a400, 0x1b00000] [n77] mask7 (by decide +kernel)
def n79 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x210800, 0x842000, 0x1b00000, 0x1b08400] [] mask7 (by decide +kernel)
def n80 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x842000, 0x19ce400, 0x1b00000] [] mask7 (by decide +kernel)
def n81 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x108400, 0xa52800, 0x1b10800] [] mask7 (by decide +kernel)
def n82 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0xa52800, 0x1b00000] [n74,n81] mask7 (by decide +kernel)
def n83 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x842000, 0xa52800, 0x1b00000] [n77] mask7 (by decide +kernel)
def n84 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x842000, 0x1b10800] [n81] mask7 (by decide +kernel)
def n85 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x139cc00, 0x1b00000] [] mask7 (by decide +kernel)
def n86 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0xdec00, 0x108400, 0x210800, 0x842000] [] mask7 (by decide +kernel)
def n87 : Dead 0x1bdec00 0xa48c00 6 := byChildren 5 [0xd8000, 0x108400, 0x210800, 0x842000, 0x1b00000] [n65,n67,n68,n69,n70,n71,n73,n75,n76,n78,n79,n80,n82,n83,n84,n85,n86] mask7 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert7 : Certified :=
  finish 6 [0xd8000, 0x108400, 0x210800, 0x842000, 0x1b00000] [n87] (by unfold properWord; decide +kernel) mask7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask8 : Masked 0x1ce039c 0x840084 := by unfold Masked; decide +kernel
def n88 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0x840108, 0x18c0318, 0x1c00000, 0x1c0039c] [] mask8 (by decide +kernel)
def n89 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0x420084, 0xc6018c, 0x1c00000, 0x1c0039c] [] mask8 (by decide +kernel)
def n90 : Dead 0x1ce039c 0x840084 3 := byChildren 2 [0x840108, 0xc0018c, 0x1c00000] [] mask8 (by decide +kernel)
def n91 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0x840108, 0xc6018c, 0x1c00000, 0x1c0039c] [n90] mask8 (by decide +kernel)
def n92 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0x840108, 0x1c00000, 0x1c0039c, 0x1c20084] [] mask8 (by decide +kernel)
def n93 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0x400084, 0x840108, 0x1c00000, 0x1c0039c] [] mask8 (by decide +kernel)
def n94 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0x420084, 0x14a0294, 0x1c00000, 0x1c0039c] [] mask8 (by decide +kernel)
def n95 : Dead 0x1ce039c 0x840084 3 := byChildren 2 [0x39c, 0x420084, 0x840108] [] mask8 (by decide +kernel)
def n96 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe039c, 0x420084, 0x840108, 0x1c0039c] [n95] mask8 (by decide +kernel)
def n97 : Dead 0x1ce039c 0x840084 3 := byChildren 2 [0x420084, 0x840108, 0x1ce0000] [] mask8 (by decide +kernel)
def n98 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe0000, 0x420084, 0x840108, 0x1c00000] [n97] mask8 (by decide +kernel)
def n99 : Dead 0x1ce039c 0x840084 5 := byChildren 4 [0x420084, 0x840108, 0x1c00000, 0x1c0039c] [n88,n89,n91,n92,n93,n94,n96,n98] mask8 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert8 : Certified :=
  finish 5 [0x420084, 0x840108, 0x1c00000, 0x1c0039c] [n99] (by unfold properWord; decide +kernel) mask8
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask9 : Masked 0x1900339 0x800021 := by unfold Masked; decide +kernel
def n100 : Dead 0x1900339 0x800021 3 := byChildren 2 [0x100021, 0x800108, 0x1900000] [] mask9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert9 : Certified :=
  finish 3 [0x100021, 0x800108, 0x1900000] [n100] (by unfold properWord; decide +kernel) mask9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask10 : Masked 0xe039c 0x40084 := by unfold Masked; decide +kernel
def n101 : Dead 0xe039c 0x40084 3 := byChildren 2 [0x20084, 0x40108, 0xe0000] [] mask10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert10 : Certified :=
  finish 3 [0x20084, 0x40108, 0xe0000] [n101] (by unfold properWord; decide +kernel) mask10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask11 : Masked 0x948129 0x848021 := by unfold Masked; decide +kernel
def n102 : Dead 0x948129 0x848021 2 := byChildren 1 [0x800108, 0x900000] [] mask11 (by decide +kernel)
def n103 : Dead 0x948129 0x848021 2 := byChildren 1 [0x48129, 0x148021] [] mask11 (by decide +kernel)
def n104 : Dead 0x948129 0x848021 3 := byChildren 2 [0x148021, 0x900000] [n102,n103] mask11 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert11 : Certified :=
  finish 3 [0x148021, 0x900000] [n104] (by unfold properWord; decide +kernel) mask11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask12 : Masked 0x1c0039c 0x800084 := by unfold Masked; decide +kernel
def n105 : Dead 0x1c0039c 0x800084 3 := byChildren 2 [0x400084, 0x800108, 0x1c00000] [] mask12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert12 : Certified :=
  finish 3 [0x400084, 0x800108, 0x1c00000] [n105] (by unfold properWord; decide +kernel) mask12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask13 : Masked 0x15a82b5 0x80a5 := by unfold Masked; decide +kernel
def n106 : Dead 0x15a82b5 0x80a5 3 := byChildren 2 [0x4a8084, 0x14a0294, 0x15a8000] [] mask13 (by decide +kernel)
def n107 : Dead 0x15a82b5 0x80a5 3 := byChildren 2 [0x108021, 0x1100231, 0x15a8000] [] mask13 (by decide +kernel)
def n108 : Dead 0x15a82b5 0x80a5 3 := byChildren 2 [0x2b5, 0x108021, 0x4a8084] [] mask13 (by decide +kernel)
def n109 : Dead 0x15a82b5 0x80a5 3 := byChildren 2 [0x2b5, 0x108021, 0x4a8084, 0x15a8000] [] mask13 (by decide +kernel)
def n110 : Dead 0x15a82b5 0x80a5 4 := byChildren 3 [0x108021, 0x4a8084, 0x15a8000] [n106,n107,n108,n109] mask13 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert13 : Certified :=
  finish 4 [0x108021, 0x4a8084, 0x15a8000] [n110] (by unfold properWord; decide +kernel) mask13
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask14 : Masked 0x900129 0x800021 := by unfold Masked; decide +kernel
def n111 : Dead 0x900129 0x800021 2 := byChildren 1 [0x800108, 0x900000] [] mask14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert14 : Certified :=
  finish 2 [0x800108, 0x900000] [n111] (by unfold properWord; decide +kernel) mask14
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask15 : Masked 0xe018c 0x40084 := by unfold Masked; decide +kernel
def n112 : Dead 0xe018c 0x40084 2 := byChildren 1 [0x40108, 0xe0000] [] mask15 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert15 : Certified :=
  finish 2 [0x40108, 0xe0000] [n112] (by unfold properWord; decide +kernel) mask15
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask16 : Masked 0x19c8339 0x848021 := by unfold Masked; decide +kernel
def n113 : Dead 0x19c8339 0x848021 3 := byChildren 2 [0x8c8108, 0x948129, 0x19c8000] [] mask16 (by decide +kernel)
def n114 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0x108021, 0x840108, 0x8c8108, 0x19c8000] [n113] mask16 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert16 : Certified :=
  finish 4 [0x108021, 0x840108, 0x8c8108, 0x19c8000] [n114] (by unfold properWord; decide +kernel) mask16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask17 : Masked 0x19c0339 0x840021 := by unfold Masked; decide +kernel
def n115 : Dead 0x19c0339 0x840021 3 := byChildren 2 [0x100021, 0x840108, 0x19c0000] [] mask17 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert17 : Certified :=
  finish 3 [0x100021, 0x840108, 0x19c0000] [n115] (by unfold properWord; decide +kernel) mask17
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask18 : Masked 0xc0018c 0x800084 := by unfold Masked; decide +kernel
def n116 : Dead 0xc0018c 0x800084 2 := byChildren 1 [0x800108, 0xc00000] [] mask18 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert18 : Certified :=
  finish 2 [0x800108, 0xc00000] [n116] (by unfold properWord; decide +kernel) mask18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask19 : Masked 0x6018c 0x40084 := by unfold Masked; decide +kernel
def n117 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x20084, 0x60000] [] mask19 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert19 : Certified :=
  finish 2 [0x20084, 0x60000] [n117] (by unfold properWord; decide +kernel) mask19
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask20 : Masked 0x19c8339 0x848021 := by unfold Masked; decide +kernel
def n118 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0x339, 0xc8000, 0x108021, 0x840108] [] mask20 (by decide +kernel)
def n119 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0x339, 0x108021, 0x840108, 0x1900000] [] mask20 (by decide +kernel)
def n120 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0xc8000, 0x108021, 0x840108, 0x1900000] [] mask20 (by decide +kernel)
def n121 : Dead 0x19c8339 0x848021 2 := byChildren 1 [0xc8000, 0x840339, 0x1908021] [] mask20 (by decide +kernel)
def n122 : Dead 0x19c8339 0x848021 3 := byChildren 2 [0xc8000, 0x108021, 0x840339, 0x1900000] [n121] mask20 (by decide +kernel)
def n123 : Dead 0x19c8339 0x848021 3 := byChildren 2 [0x339, 0xc8000, 0x840108, 0x1908021] [n121] mask20 (by decide +kernel)
def n124 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0x339, 0xc8000, 0x108021, 0x840108, 0x1900000] [n122,n123] mask20 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert20 : Certified :=
  finish 4 [0x339, 0xc8000, 0x108021, 0x840108, 0x1900000] [n118,n119,n120,n124] (by unfold properWord; decide +kernel) mask20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask21 : Masked 0xe83bd 0x480a5 := by unfold Masked; decide +kernel
def n125 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x40108, 0xc8339, 0xe039c, 0xe8000] [] mask21 (by decide +kernel)
def n126 : Dead 0xe83bd 0x480a5 3 := byChildren 2 [0x20084, 0x60000, 0xe039c] [] mask21 (by decide +kernel)
def n127 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x20084, 0x6018c, 0xe039c, 0xe8000] [n126] mask21 (by decide +kernel)
def n128 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x40108, 0x6018c, 0xe039c, 0xe8000] [] mask21 (by decide +kernel)
def n129 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x40108, 0xe039c, 0xe8000, 0xe8084] [] mask21 (by decide +kernel)
def n130 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x20084, 0xa82b5, 0xe039c, 0xe8000] [] mask21 (by decide +kernel)
def n131 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x20084, 0x40000, 0xe039c, 0xe8000] [] mask21 (by decide +kernel)
def n132 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x8021, 0x20084, 0x40108, 0xe8000] [] mask21 (by decide +kernel)
def n133 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x20084, 0x40108, 0xe0000, 0xe039c] [] mask21 (by decide +kernel)
def n134 : Dead 0xe83bd 0x480a5 4 := byChildren 3 [0x3bd, 0x20084, 0x40108, 0xe039c] [] mask21 (by decide +kernel)
def n135 : Dead 0xe83bd 0x480a5 5 := byChildren 4 [0x20084, 0x40108, 0xe039c, 0xe8000] [n125,n127,n128,n129,n130,n131,n132,n133,n134] mask21 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert21 : Certified :=
  finish 5 [0x20084, 0x40108, 0xe039c, 0xe8000] [n135] (by unfold properWord; decide +kernel) mask21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask22 : Masked 0xe03bd 0x400a5 := by unfold Masked; decide +kernel
def n136 : Dead 0xe03bd 0x400a5 3 := byChildren 2 [0x200a5, 0x40108, 0xe0000] [] mask22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert22 : Certified :=
  finish 3 [0x200a5, 0x40108, 0xe0000] [n136] (by unfold properWord; decide +kernel) mask22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask23 : Masked 0x900129 0x800021 := by unfold Masked; decide +kernel
def n137 : Dead 0x900129 0x800021 2 := byChildren 1 [0x800108, 0x900000] [] mask23 (by decide +kernel)
def n138 : Dead 0x900129 0x800021 2 := byChildren 1 [0x129, 0x100021] [] mask23 (by decide +kernel)
def n139 : Dead 0x900129 0x800021 3 := byChildren 2 [0x100021, 0x900000] [n137,n138] mask23 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert23 : Certified :=
  finish 3 [0x100021, 0x900000] [n139] (by unfold properWord; decide +kernel) mask23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask24 : Masked 0x6018c 0x40084 := by unfold Masked; decide +kernel
def n140 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x40108, 0x60000] [] mask24 (by decide +kernel)
def n141 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x18c, 0x20084] [] mask24 (by decide +kernel)
def n142 : Dead 0x6018c 0x40084 3 := byChildren 2 [0x20084, 0x60000] [n140,n141] mask24 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert24 : Certified :=
  finish 3 [0x20084, 0x60000] [n142] (by unfold properWord; decide +kernel) mask24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask25 : Masked 0x900129 0x800021 := by unfold Masked; decide +kernel
def n143 : Dead 0x900129 0x800021 2 := byChildren 1 [0x100021, 0x900000] [] mask25 (by decide +kernel)
def n144 : Dead 0x900129 0x800021 2 := byChildren 1 [0x129, 0x800108] [] mask25 (by decide +kernel)
def n145 : Dead 0x900129 0x800021 3 := byChildren 2 [0x800108, 0x900000] [n143,n144] mask25 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert25 : Certified :=
  finish 3 [0x800108, 0x900000] [n145] (by unfold properWord; decide +kernel) mask25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask26 : Masked 0x15002b5 0xa5 := by unfold Masked; decide +kernel
def n146 : Dead 0x15002b5 0xa5 2 := byChildren 1 [0x294, 0x1500084] [] mask26 (by decide +kernel)
def n147 : Dead 0x15002b5 0xa5 2 := byChildren 1 [0x231, 0x1500021] [] mask26 (by decide +kernel)
def n148 : Dead 0x15002b5 0xa5 3 := byChildren 2 [0x1500021, 0x1500084] [n146,n147] mask26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert26 : Certified :=
  finish 3 [0x1500021, 0x1500084] [n148] (by unfold properWord; decide +kernel) mask26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask27 : Masked 0x1d003bd 0x8000a5 := by unfold Masked; decide +kernel
def n149 : Dead 0x1d003bd 0x8000a5 3 := byChildren 2 [0x800108, 0x1800318, 0x1d00000] [] mask27 (by decide +kernel)
def n150 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x800108, 0x1900339, 0x1c0039c, 0x1d00000] [n149] mask27 (by decide +kernel)
def n151 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x100021, 0x900129, 0x1900339, 0x1d00000] [] mask27 (by decide +kernel)
def n152 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x800108, 0x900129, 0x1900339, 0x1d00000] [] mask27 (by decide +kernel)
def n153 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x800108, 0x1900339, 0x1d00000, 0x1d00021] [] mask27 (by decide +kernel)
def n154 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x100021, 0x15002b5, 0x1900339, 0x1d00000] [] mask27 (by decide +kernel)
def n155 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x100021, 0x800000, 0x1900339, 0x1d00000] [] mask27 (by decide +kernel)
def n156 : Dead 0x1d003bd 0x8000a5 3 := byChildren 2 [0x5000a5, 0x800108, 0x1d00000] [] mask27 (by decide +kernel)
def n157 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x100021, 0x400084, 0x800108, 0x1d00000] [n156] mask27 (by decide +kernel)
def n158 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x100021, 0x800108, 0x1d00000, 0x1d00339] [] mask27 (by decide +kernel)
def n159 : Dead 0x1d003bd 0x8000a5 4 := byChildren 3 [0x3bd, 0x100021, 0x800108, 0x1900339] [] mask27 (by decide +kernel)
def n160 : Dead 0x1d003bd 0x8000a5 5 := byChildren 4 [0x100021, 0x800108, 0x1900339, 0x1d00000] [n150,n151,n152,n153,n154,n155,n157,n158,n159] mask27 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert27 : Certified :=
  finish 5 [0x100021, 0x800108, 0x1900339, 0x1d00000] [n160] (by unfold properWord; decide +kernel) mask27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask28 : Masked 0x6018c 0x40084 := by unfold Masked; decide +kernel
def n161 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x20084, 0x60000] [] mask28 (by decide +kernel)
def n162 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x18c, 0x40108] [] mask28 (by decide +kernel)
def n163 : Dead 0x6018c 0x40084 3 := byChildren 2 [0x40108, 0x60000] [n161,n162] mask28 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert28 : Certified :=
  finish 3 [0x40108, 0x60000] [n163] (by unfold properWord; decide +kernel) mask28
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask29 : Masked 0x6018c 0x40084 := by unfold Masked; decide +kernel
def n164 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x40108, 0x60000] [] mask29 (by decide +kernel)
def n165 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x18c, 0x20084] [] mask29 (by decide +kernel)
def n166 : Dead 0x6018c 0x40084 3 := byChildren 2 [0x20084, 0x60000] [n164,n165] mask29 (by decide +kernel)
def n167 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x20084, 0x60000] [] mask29 (by decide +kernel)
def n168 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x18c, 0x40108] [] mask29 (by decide +kernel)
def n169 : Dead 0x6018c 0x40084 3 := byChildren 2 [0x40108, 0x60000] [n167,n168] mask29 (by decide +kernel)
def n170 : Dead 0x6018c 0x40084 3 := byChildren 2 [0x20084, 0x40108, 0x60000] [] mask29 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert29 : Certified :=
  finish 3 [0x20084, 0x40108, 0x60000] [n166,n169,n170] (by unfold properWord; decide +kernel) mask29
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask30 : Masked 0x19c8339 0x848021 := by unfold Masked; decide +kernel
def n171 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0x108021, 0x1188231, 0x1900000, 0x1900339] [] mask30 (by decide +kernel)
def n172 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0x108021, 0x1c8021, 0x1188231, 0x1900000] [] mask30 (by decide +kernel)
def n173 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0x108021, 0x1188231, 0x11c8231, 0x1900000] [] mask30 (by decide +kernel)
def n174 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0xc8000, 0x108021, 0x1188231, 0x19c8000] [] mask30 (by decide +kernel)
def n175 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0x108021, 0x1188231, 0x1900000, 0x19c8000] [] mask30 (by decide +kernel)
def n176 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0xc8000, 0x1188231, 0x18c0318, 0x1900000] [] mask30 (by decide +kernel)
def n177 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0xc8000, 0x1188231, 0x1900000, 0x1908021] [] mask30 (by decide +kernel)
def n178 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0xc8000, 0x108021, 0x840108, 0x1900000] [] mask30 (by decide +kernel)
def n179 : Dead 0x19c8339 0x848021 4 := byChildren 3 [0xc8000, 0xc8339, 0x108021, 0x1188231] [] mask30 (by decide +kernel)
def n180 : Dead 0x19c8339 0x848021 5 := byChildren 4 [0xc8000, 0x108021, 0x1188231, 0x1900000] [n171,n172,n173,n174,n175,n176,n177,n178,n179] mask30 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert30 : Certified :=
  finish 5 [0xc8000, 0x108021, 0x1188231, 0x1900000] [n180] (by unfold properWord; decide +kernel) mask30
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask31 : Masked 0x1ce039c 0x840084 := by unfold Masked; decide +kernel
def n181 : Dead 0x1ce039c 0x840084 3 := byChildren 2 [0x39c, 0x420084, 0x840108] [] mask31 (by decide +kernel)
def n182 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe039c, 0x420084, 0x840108, 0x1c0039c] [n181] mask31 (by decide +kernel)
def n183 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe0000, 0xe039c, 0x4e0084, 0x840108] [] mask31 (by decide +kernel)
def n184 : Dead 0x1ce039c 0x840084 3 := byChildren 2 [0x420084, 0x840108, 0x1ce0000] [] mask31 (by decide +kernel)
def n185 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe0000, 0x420084, 0x840108, 0x1c00000] [n184] mask31 (by decide +kernel)
def n186 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0x20084, 0xe0000, 0xe039c, 0x840108] [] mask31 (by decide +kernel)
def n187 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe0000, 0xe039c, 0x840108, 0x18c0318] [] mask31 (by decide +kernel)
def n188 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe0000, 0xe039c, 0x420084, 0xc6018c] [] mask31 (by decide +kernel)
def n189 : Dead 0x1ce039c 0x840084 3 := byChildren 2 [0x6018c, 0xe0000, 0x840108] [] mask31 (by decide +kernel)
def n190 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe0000, 0xe039c, 0x840108, 0xc6018c] [n189] mask31 (by decide +kernel)
def n191 : Dead 0x1ce039c 0x840084 4 := byChildren 3 [0xe0000, 0xe039c, 0x420084, 0x14a0294] [] mask31 (by decide +kernel)
def n192 : Dead 0x1ce039c 0x840084 5 := byChildren 4 [0xe0000, 0xe039c, 0x420084, 0x840108] [n182,n183,n185,n186,n187,n188,n190,n191] mask31 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert31 : Certified :=
  finish 5 [0xe0000, 0xe039c, 0x420084, 0x840108] [n192] (by unfold properWord; decide +kernel) mask31
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask32 : Masked 0x1de83bd 0x8480a5 := by unfold Masked; decide +kernel
def n193 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0x108021, 0x420084, 0x840108, 0x1d00000, 0x1d003bd] cert8 (by decide +kernel)
def n194 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000, 0x1d003bd] cert9 (by decide +kernel)
def n195 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0x8000, 0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000] cert10 (by decide +kernel)
def n196 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x1e8021, 0x420084, 0x840108, 0x1ce039c, 0x1d00000] [] mask32 (by decide +kernel)
def n197 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x5280a5, 0x948129, 0x1d00000] [] mask32 (by decide +kernel)
def n198 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x5280a5, 0x840108, 0x1d00000] [n197] mask32 (by decide +kernel)
def n199 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x5280a5, 0xc6018c, 0x1d00000] [] mask32 (by decide +kernel)
def n200 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x420084, 0xd681ad, 0x1d00000] [] mask32 (by decide +kernel)
def n201 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x1e8021, 0x420084, 0x5280a5, 0x840108, 0x1d00000] [n199,n200] mask32 (by decide +kernel)
def n202 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0x1e8021, 0x420084, 0x948129, 0x1d00000] cert11 (by decide +kernel)
def n203 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x420084, 0x948129, 0x1d00000] [n197] mask32 (by decide +kernel)
def n204 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x948129, 0xc6018c, 0x1d00000] [] mask32 (by decide +kernel)
def n205 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x1e8021, 0x420084, 0x840108, 0x948129, 0x1d00000] [n204] mask32 (by decide +kernel)
def n206 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x840108, 0x1d08021, 0x1d20084] [] mask32 (by decide +kernel)
def n207 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x1e8021, 0x420084, 0x840108, 0x1d00000, 0x1d08021] [n206] mask32 (by decide +kernel)
def n208 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x420084, 0x948129, 0x1c0039c, 0x1d00000] [] mask32 (by decide +kernel)
def n209 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x840108, 0x1c0039c, 0x1d00000] [n208] mask32 (by decide +kernel)
def n210 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x5e80a5, 0x948129, 0x1d00000] [] mask32 (by decide +kernel)
def n211 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x5e80a5, 0x840108, 0x1d00000] [n210] mask32 (by decide +kernel)
def n212 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x840108, 0x1d20084, 0x1de8021] [] mask32 (by decide +kernel)
def n213 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x840108, 0x1d00000, 0x1de8021] [n212] mask32 (by decide +kernel)
def n214 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x948129, 0x19c8339, 0x1d00000] [] mask32 (by decide +kernel)
def n215 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x840108, 0x19c8339, 0x1d00000] [n214] mask32 (by decide +kernel)
def n216 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x420084, 0xc6018c, 0x1d00000] [n199,n200] mask32 (by decide +kernel)
def n217 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x840108, 0xc6018c, 0x1d00000] [n204] mask32 (by decide +kernel)
def n218 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x948129, 0x1d00000, 0x1d20084] [] mask32 (by decide +kernel)
def n219 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x840108, 0x1d00000, 0x1d20084] [n206,n212,n218] mask32 (by decide +kernel)
def n220 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x420084, 0x15a82b5, 0x1d00000] [] mask32 (by decide +kernel)
def n221 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe83bd, 0x1e8021, 0x420084, 0x948129] [] mask32 (by decide +kernel)
def n222 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe83bd, 0x108021, 0x1e8021, 0x420084, 0x840108] [n221] mask32 (by decide +kernel)
def n223 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0x108021, 0x1e8021, 0x420084, 0x840108, 0x1d00000] [n196,n198,n201,n202,n203,n205,n207,n209,n211,n213,n215,n216,n217,n219,n220,n222] mask32 (by decide +kernel)
def n224 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x1e8021, 0x420084, 0x840108, 0x1d00000] cert12 (by decide +kernel)
def n225 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0x20000, 0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000] cert9 (by decide +kernel)
def n226 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x4e8084, 0x840108, 0x1d00000, 0x1d003bd] [] mask32 (by decide +kernel)
def n227 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x1e8021, 0x4e8084, 0x948129, 0x1d00000] [] mask32 (by decide +kernel)
def n228 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x1e8021, 0x4e8084, 0x840108, 0x1d00000] [n227] mask32 (by decide +kernel)
def n229 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x4e8084, 0x8e8108, 0x948129, 0x1d00000] [] mask32 (by decide +kernel)
def n230 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x4e8084, 0x840108, 0x8e8108, 0x1d00000] [n229] mask32 (by decide +kernel)
def n231 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0x108021, 0x4e8084, 0x840108, 0x1de8000] cert13 (by decide +kernel)
def n232 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x4e8084, 0x840108, 0x1de8000] [] mask32 (by decide +kernel)
def n233 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0x108021, 0x4e8084, 0x8403bd, 0x1d00000] [] mask32 (by decide +kernel)
def n234 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x3bd, 0x108021, 0x4e8084, 0x840108, 0x1d00000] [n233] mask32 (by decide +kernel)
def n235 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x4e8084, 0x840108, 0x1d00000, 0x1de8000] [n234] mask32 (by decide +kernel)
def n236 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x4e8084, 0x840108, 0x1ce039c, 0x1de8000] [] mask32 (by decide +kernel)
def n237 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x4e8084, 0x840108, 0x1ce039c, 0x1d00000] [n236] mask32 (by decide +kernel)
def n238 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x5e80a5, 0x948129, 0x1d00000] [] mask32 (by decide +kernel)
def n239 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x5e80a5, 0x840108, 0x1d00000] [n238] mask32 (by decide +kernel)
def n240 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x4e8084, 0x948129, 0x1de8000] [] mask32 (by decide +kernel)
def n241 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x4e8084, 0x948129, 0x1d00000] [n227,n238,n240] mask32 (by decide +kernel)
def n242 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0xe8000, 0x4e8084, 0x840108, 0x948129, 0x1d00000] cert14 (by decide +kernel)
def n243 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x840108, 0x1d08021, 0x1de8084] [] mask32 (by decide +kernel)
def n244 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x4e8084, 0x840108, 0x1d00000, 0x1d08021] [n243] mask32 (by decide +kernel)
def n245 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x840108, 0x1900339, 0x1de8000] [] mask32 (by decide +kernel)
def n246 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x1900339, 0x1d00000] [n245] mask32 (by decide +kernel)
def n247 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0xe8000, 0x108021, 0x840108, 0xce818c, 0x1d00000] cert15 (by decide +kernel)
def n248 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x1d00000, 0x1de8084] [n243] mask32 (by decide +kernel)
def n249 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x4e8084, 0x15a82b5, 0x1de8000] [] mask32 (by decide +kernel)
def n250 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x4e8084, 0x15a82b5, 0x1d00000] [n249] mask32 (by decide +kernel)
def n251 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0xe83bd, 0x108021, 0x4e8084, 0x840108] [] mask32 (by decide +kernel)
def n252 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x4e8084, 0x840108, 0x1d00000] [n226,n228,n230,n231,n232,n235,n237,n239,n241,n242,n244,n246,n247,n248,n250,n251] mask32 (by decide +kernel)
def n253 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x4e8084, 0x840108, 0x1de8000] [] mask32 (by decide +kernel)
def n254 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x4e8084, 0x840108, 0x1d00000] [n253] mask32 (by decide +kernel)
def n255 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0x40000, 0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000] cert9 (by decide +kernel)
def n256 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x148021, 0x420084, 0x8e8108, 0x1d00000] [] mask32 (by decide +kernel)
def n257 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x420084, 0x8e8108, 0x1d40000] [] mask32 (by decide +kernel)
def n258 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x40000, 0x108021, 0x420084, 0x8e8108, 0x1d00000] [n256,n257] mask32 (by decide +kernel)
def n259 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0x108021, 0x420084, 0x840108, 0x8e8108, 0x1de8000] cert16 (by decide +kernel)
def n260 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0xe8000, 0x420084, 0x8e8108, 0x948129, 0x1d00000] cert14 (by decide +kernel)
def n261 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x840108, 0x8e8108, 0x1d00000] [n230,n247,n258,n259,n260] mask32 (by decide +kernel)
def n262 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x840108, 0x1d003bd, 0x1de8000] [] mask32 (by decide +kernel)
def n263 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0x8000, 0x108021, 0x420084, 0x840108, 0x1de8000] cert17 (by decide +kernel)
def n264 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x840108, 0x1ce039c, 0x1de8000] [n236] mask32 (by decide +kernel)
def n265 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0x5280a5, 0x848108, 0x1de8000] [] mask32 (by decide +kernel)
def n266 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x8000, 0x5280a5, 0x840108, 0x1de8000] [n265] mask32 (by decide +kernel)
def n267 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x5280a5, 0x948129, 0x1de8000] [] mask32 (by decide +kernel)
def n268 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x5280a5, 0x840108, 0x1de8000] [n266,n267] mask32 (by decide +kernel)
def n269 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x5280a5, 0xc6018c, 0x1de8000] [] mask32 (by decide +kernel)
def n270 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x5280a5, 0x840108, 0x1de8000] [n269] mask32 (by decide +kernel)
def n271 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x420084, 0x948129, 0x1de8000] [n240,n267] mask32 (by decide +kernel)
def n272 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0xe8000, 0x420084, 0x840108, 0x948129, 0x1de8000] cert14 (by decide +kernel)
def n273 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x19c8339, 0x1de8000] [] mask32 (by decide +kernel)
def n274 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x420084, 0xc6018c, 0x1de8000] [n269] mask32 (by decide +kernel)
def n275 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0xe8000, 0x108021, 0x840108, 0xc6018c, 0x1de8000] cert18 (by decide +kernel)
def n276 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0xe8000, 0x108021, 0x8403bd, 0x1de8084] [] mask32 (by decide +kernel)
def n277 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x3bd, 0xe8000, 0x108021, 0x840108, 0x1de8084] [n276] mask32 (by decide +kernel)
def n278 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x1de8000, 0x1de8084] [n277] mask32 (by decide +kernel)
def n279 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x420084, 0x15a82b5, 0x1de8000] [n249] mask32 (by decide +kernel)
def n280 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0x3bd, 0x108021, 0x4e8084, 0x840000] [] mask32 (by decide +kernel)
def n281 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x4e8084, 0x840000, 0x1de8000] [n280] mask32 (by decide +kernel)
def n282 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x3bd, 0xe8000, 0x108021, 0x420084, 0x840000] [n280] mask32 (by decide +kernel)
def n283 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x420084, 0x840000, 0x1de8000] [n281,n282] mask32 (by decide +kernel)
def n284 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x3bd, 0x108021, 0x4e8084, 0x840108] [] mask32 (by decide +kernel)
def n285 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x3bd, 0xe8000, 0x108021, 0x420084, 0x840108] [n284] mask32 (by decide +kernel)
def n286 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0x108021, 0x4e8084, 0x8403bd, 0x1de8000] [] mask32 (by decide +kernel)
def n287 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x108021, 0x420084, 0x8403bd, 0x1de8000] [n276,n286] mask32 (by decide +kernel)
def n288 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x3bd, 0x108021, 0x4e8084, 0x840108, 0x1de8000] [n280,n286] mask32 (by decide +kernel)
def n289 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x3bd, 0xe8000, 0x108021, 0x420084, 0x840108, 0x1de8000] [n277,n282,n287,n288] mask32 (by decide +kernel)
def n290 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1de8000] [n231,n232,n253,n259,n262,n263,n264,n268,n270,n271,n272,n273,n274,n275,n278,n279,n283,n285,n289] mask32 (by decide +kernel)
def n291 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x840108, 0x1ce039c, 0x1d20084, 0x1de8000] [] mask32 (by decide +kernel)
def n292 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x420084, 0x840108, 0x1de039c, 0x1de8000] [] mask32 (by decide +kernel)
def n293 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x420084, 0x840108, 0x1ce039c, 0x1d00000, 0x1de8000] [n291,n292] mask32 (by decide +kernel)
def n294 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x5280a5, 0x948129, 0x1d00000, 0x1de8000] [] mask32 (by decide +kernel)
def n295 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x5280a5, 0x840108, 0x1d00000, 0x1de8000] [n294] mask32 (by decide +kernel)
def n296 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0x5280a5, 0xc60000, 0x1d00000] [] mask32 (by decide +kernel)
def n297 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x5280a5, 0xc6018c, 0x1d00000, 0x1de8000] [n296] mask32 (by decide +kernel)
def n298 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x5280a5, 0x840108, 0x1d20084, 0x1de8000] [] mask32 (by decide +kernel)
def n299 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x420084, 0x5280a5, 0x840108, 0x1d00000, 0x1de8000] [n297,n298] mask32 (by decide +kernel)
def n300 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x948129, 0x1d20084, 0x1de8000] [] mask32 (by decide +kernel)
def n301 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x948129, 0x1d00000, 0x1de8000] [n294,n300] mask32 (by decide +kernel)
def n302 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x948129, 0xc6018c, 0x1d00000, 0x1de8000] [] mask32 (by decide +kernel)
def n303 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x840108, 0x948129, 0x1d20084, 0x1de8000] [] mask32 (by decide +kernel)
def n304 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x420084, 0x840108, 0x948129, 0x1d00000, 0x1de8000] [n302,n303] mask32 (by decide +kernel)
def n305 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x520084, 0x840108, 0x1de8000] [] mask32 (by decide +kernel)
def n306 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x420084, 0x940108, 0x1de8000] [] mask32 (by decide +kernel)
def n307 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x100000, 0x108021, 0x420084, 0x840108, 0x1de8000] [n305,n306] mask32 (by decide +kernel)
def n308 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x840108, 0x1d08021, 0x1d20084, 0x1de8000] [] mask32 (by decide +kernel)
def n309 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x420084, 0x840108, 0x1d00000, 0x1d08021, 0x1de8000] [n308] mask32 (by decide +kernel)
def n310 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x840108, 0x19c8339, 0x1d00000, 0x1de8000] [] mask32 (by decide +kernel)
def n311 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0x108021, 0x420084, 0xc6018c, 0x1d00000, 0x1de8000] cert19 (by decide +kernel)
def n312 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x840108, 0x1d6018c, 0x1de8000] [] mask32 (by decide +kernel)
def n313 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x840108, 0xc6018c, 0x1d00000, 0x1de8000] [n302,n312] mask32 (by decide +kernel)
def n314 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x840108, 0x1d20084, 0x1d280a5, 0x1de8000] [] mask32 (by decide +kernel)
def n315 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x15a82b5, 0x1d20084, 0x1de8000] [] mask32 (by decide +kernel)
def n316 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x840000, 0x1d20084, 0x1de8000] [] mask32 (by decide +kernel)
def n317 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xc8339, 0x108021, 0x840108, 0x1de8000] [] mask32 (by decide +kernel)
def n318 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x3bd, 0x108021, 0x840108, 0x1d20084] [] mask32 (by decide +kernel)
def n319 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x840108, 0x1d20084, 0x1de8000] [n212,n291,n300,n303,n312,n314,n315,n316,n317,n318] mask32 (by decide +kernel)
def n320 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x840108, 0x1d20084, 0x1de8000] [n298] mask32 (by decide +kernel)
def n321 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x840108, 0x1d00000, 0x1d20084, 0x1de8000] [n308] mask32 (by decide +kernel)
def n322 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x840108, 0x1d00000, 0x1de8000, 0x1de8084] [] mask32 (by decide +kernel)
def n323 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x15a82b5, 0x1d00000, 0x1de8000] [n315] mask32 (by decide +kernel)
def n324 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x840108, 0x1d40108, 0x1de8000] [n312] mask32 (by decide +kernel)
def n325 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x840000, 0x1d00000, 0x1de8000] [n316] mask32 (by decide +kernel)
def n326 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x8021, 0x420084, 0x840108, 0x1de8000] [] mask32 (by decide +kernel)
def n327 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe83bd, 0x108021, 0x420084, 0x840108, 0x1de8000] [n326] mask32 (by decide +kernel)
def n328 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x3bd, 0x108021, 0x420084, 0x840108, 0x1d00000] [n318] mask32 (by decide +kernel)
def n329 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0x108021, 0x420084, 0x840108, 0x1d00000, 0x1de8000] [n213,n293,n295,n299,n301,n304,n307,n309,n310,n311,n313,n319,n320,n321,n322,n323,n324,n325,n327,n328] mask32 (by decide +kernel)
def n330 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0xe8000, 0x420084, 0x8403bd, 0x1d08021] [] mask32 (by decide +kernel)
def n331 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x3bd, 0xe8000, 0x420084, 0x840108, 0x1d08021] [n330] mask32 (by decide +kernel)
def n332 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x840108, 0x1d08021, 0x1de8000] [n243,n331] mask32 (by decide +kernel)
def n333 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0xe8000, 0x108021, 0x8403bd, 0x1d20084] [] mask32 (by decide +kernel)
def n334 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x3bd, 0xe8000, 0x108021, 0x840108, 0x1d20084] [n333] mask32 (by decide +kernel)
def n335 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x1d20084, 0x1de8000] [n334] mask32 (by decide +kernel)
def n336 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x420084, 0x840000, 0x1d00000] [] mask32 (by decide +kernel)
def n337 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0x3bd, 0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000] cert20 (by decide +kernel)
def n338 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000, 0x1de8000] [n235,n248,n332,n335,n336,n337] mask32 (by decide +kernel)
def n339 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x420084, 0x840108, 0x1ce039c, 0x1d00000] cert21 (by decide +kernel)
def n340 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1ce039c, 0x1d00000] cert10 (by decide +kernel)
def n341 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x5280a5, 0x948129, 0x1d00000, 0x1d003bd] [] mask32 (by decide +kernel)
def n342 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x5280a5, 0x840108, 0x1d00000, 0x1d083bd] [] mask32 (by decide +kernel)
def n343 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x5280a5, 0x840108, 0x1d00000, 0x1d003bd] [n341,n342] mask32 (by decide +kernel)
def n344 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0x8000, 0xe8000, 0x5280a5, 0x840108, 0x1d00000] cert22 (by decide +kernel)
def n345 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0x5280a5, 0x840108, 0x1de0000] [] mask32 (by decide +kernel)
def n346 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe0000, 0x5280a5, 0x840108, 0x1d00000] [n345] mask32 (by decide +kernel)
def n347 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x5280a5, 0x840108, 0x1ce039c, 0x1d00000] [n346] mask32 (by decide +kernel)
def n348 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0xe8000, 0x5280a5, 0x948129, 0x1d00000] cert23 (by decide +kernel)
def n349 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x5280a5, 0x948129, 0x1d00000] [n197] mask32 (by decide +kernel)
def n350 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x5280a5, 0x840108, 0x948129, 0x1d00000] [] mask32 (by decide +kernel)
def n351 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x5280a5, 0x840108, 0x1d00000, 0x1d08021] [] mask32 (by decide +kernel)
def n352 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x948129, 0x18c0318, 0x1d00000] [] mask32 (by decide +kernel)
def n353 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x18c0318, 0x1d00000] [n352] mask32 (by decide +kernel)
def n354 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x5280a5, 0xd681ad, 0x1d00000] [] mask32 (by decide +kernel)
def n355 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0xd681ad, 0x1d00000] [] mask32 (by decide +kernel)
def n356 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x1d00000, 0x1d280a5] [] mask32 (by decide +kernel)
def n357 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x5280a5, 0x15a82b5, 0x1d00000] [] mask32 (by decide +kernel)
def n358 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0xe83bd, 0x5280a5, 0x948129] [] mask32 (by decide +kernel)
def n359 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0xe83bd, 0x108021, 0x5280a5, 0x840108] [n358] mask32 (by decide +kernel)
def n360 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x5280a5, 0x840108, 0x1d00000] [n198,n239,n268,n295,n343,n344,n347,n348,n349,n350,n351,n353,n354,n355,n356,n357,n359] mask32 (by decide +kernel)
def n361 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x5280a5, 0xc6018c, 0x1d00000, 0x1d003bd] [] mask32 (by decide +kernel)
def n362 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x420084, 0x5280a5, 0x840108, 0x1d00000, 0x1d003bd] [n361] mask32 (by decide +kernel)
def n363 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x5280a5, 0x860108, 0x1d00000] [] mask32 (by decide +kernel)
def n364 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x5280a5, 0x840108, 0x1d20000] [] mask32 (by decide +kernel)
def n365 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x20000, 0xe8000, 0x5280a5, 0x840108, 0x1d00000] [n363,n364] mask32 (by decide +kernel)
def n366 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x5280a5, 0x840108, 0x19c8339, 0x1d00000] [] mask32 (by decide +kernel)
def n367 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0xe8000, 0x5280a5, 0xc6018c, 0x1d00000] cert24 (by decide +kernel)
def n368 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x5280a5, 0xc6018c, 0x1d00000] [] mask32 (by decide +kernel)
def n369 : Dead 0x1de83bd 0x8480a5 3 := byChildren 2 [0x5280a5, 0x840108, 0x1d60000] [] mask32 (by decide +kernel)
def n370 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x60000, 0x5280a5, 0x840108, 0x1d00000] [n369] mask32 (by decide +kernel)
def n371 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x5280a5, 0x840108, 0xc6018c, 0x1d00000] [n370] mask32 (by decide +kernel)
def n372 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x5280a5, 0x840108, 0x1d00000, 0x1d20084] [n298] mask32 (by decide +kernel)
def n373 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0xc6018c, 0x18c0318, 0x1d00000] [] mask32 (by decide +kernel)
def n374 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x840108, 0x18c0318, 0x1d00000] [n373] mask32 (by decide +kernel)
def n375 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x5280a5, 0xd681ad, 0x1d00000] [] mask32 (by decide +kernel)
def n376 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x840108, 0xd681ad, 0x1d00000] [] mask32 (by decide +kernel)
def n377 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x840108, 0x1d00000, 0x1d280a5] [] mask32 (by decide +kernel)
def n378 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x5280a5, 0x15a82b5, 0x1d00000] [] mask32 (by decide +kernel)
def n379 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0xe83bd, 0x5280a5, 0xc6018c] [] mask32 (by decide +kernel)
def n380 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0xe83bd, 0x420084, 0x5280a5, 0x840108] [n379] mask32 (by decide +kernel)
def n381 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x420084, 0x5280a5, 0x840108, 0x1d00000] [n270,n299,n362,n365,n366,n367,n368,n371,n372,n374,n375,n376,n377,n378,n380] mask32 (by decide +kernel)
def n382 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x5280a5, 0x948129, 0x1d00000] [] mask32 (by decide +kernel)
def n383 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x5280a5, 0xc6018c, 0x1d00000] [n199] mask32 (by decide +kernel)
def n384 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x420084, 0xd681ad, 0x1d00000] [n200] mask32 (by decide +kernel)
def n385 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x5280a5, 0x840108, 0x1d00000] [n201,n382,n383,n384] mask32 (by decide +kernel)
def n386 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x420084, 0x948129, 0x1d00000] cert23 (by decide +kernel)
def n387 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x420084, 0x840108, 0x948129, 0x1d00000] cert25 (by decide +kernel)
def n388 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x948129, 0xc6018c, 0x1d00000] [n204] mask32 (by decide +kernel)
def n389 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x840108, 0x948129, 0x1d00000] [n205,n350,n355,n388] mask32 (by decide +kernel)
def n390 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x100000, 0x108021, 0x420084, 0x840108, 0x1d00000] cert10 (by decide +kernel)
def n391 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x840108, 0x1d003bd, 0x1d08021, 0x1d20084] [] mask32 (by decide +kernel)
def n392 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x420084, 0x840108, 0x1d00000, 0x1d003bd, 0x1d08021] [n391] mask32 (by decide +kernel)
def n393 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x840108, 0x1d08021, 0x1d20084, 0x1de8021] [] mask32 (by decide +kernel)
def n394 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x420084, 0x840108, 0x1d00000, 0x1d08021, 0x1de8021] [n393] mask32 (by decide +kernel)
def n395 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x840108, 0x19c8339, 0x1d00000, 0x1d08021] [] mask32 (by decide +kernel)
def n396 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0xc6018c, 0x1d00000, 0x1d08021] [] mask32 (by decide +kernel)
def n397 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x840108, 0x1d08021, 0x1d6018c] [] mask32 (by decide +kernel)
def n398 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x840108, 0xc6018c, 0x1d00000, 0x1d08021] [n397] mask32 (by decide +kernel)
def n399 : Dead 0x1de83bd 0x8480a5 5 := byCut 5 [0xe8000, 0x840108, 0x1d08021, 0x1d20084] cert26 (by decide +kernel)
def n400 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x840108, 0x1d08021, 0x1d20084] [] mask32 (by decide +kernel)
def n401 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x840108, 0x1d00000, 0x1d08021, 0x1d20084] [n308] mask32 (by decide +kernel)
def n402 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x840108, 0x1d00000, 0x1d08021, 0x1d280a5] [] mask32 (by decide +kernel)
def n403 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x15a82b5, 0x1d08021, 0x1d20084] [] mask32 (by decide +kernel)
def n404 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x15a82b5, 0x1d00000, 0x1d08021] [n403] mask32 (by decide +kernel)
def n405 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x840108, 0x1d08021, 0x1d40108] [n397] mask32 (by decide +kernel)
def n406 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe8000, 0x840108, 0x1d20084, 0x1d48129] [] mask32 (by decide +kernel)
def n407 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x840108, 0x1d00000, 0x1d48129] [n406] mask32 (by decide +kernel)
def n408 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0xe83bd, 0x420084, 0x840108, 0x1d08021] [] mask32 (by decide +kernel)
def n409 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xe039c, 0xe8000, 0x840108, 0x1d20084] [] mask32 (by decide +kernel)
def n410 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe039c, 0xe8000, 0x420084, 0x840108, 0x1d00000] [n409] mask32 (by decide +kernel)
def n411 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x420084, 0x840108, 0x1d00000, 0x1d08021] [n244,n309,n332,n377,n392,n394,n395,n396,n398,n399,n400,n401,n402,n404,n405,n407,n408,n410] mask32 (by decide +kernel)
def n412 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000, 0x1d08021] cert10 (by decide +kernel)
def n413 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x840108, 0x19c8339, 0x1d00000] cert27 (by decide +kernel)
def n414 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0xc6018c, 0x19c8339, 0x1d00000] [] mask32 (by decide +kernel)
def n415 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x840108, 0x19c8339, 0x1d00000] [n366,n414] mask32 (by decide +kernel)
def n416 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x420084, 0xc6018c, 0x1d00000] cert24 (by decide +kernel)
def n417 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x840108, 0xc6018c, 0x1d00000] cert28 (by decide +kernel)
def n418 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x420084, 0x840108, 0xc6018c, 0x1d00000] cert29 (by decide +kernel)
def n419 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x4e8000, 0x840108, 0x1d00000] [] mask32 (by decide +kernel)
def n420 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x508021, 0x840108, 0x1d00000] [] mask32 (by decide +kernel)
def n421 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x420084, 0xc40108, 0x1d00000] [] mask32 (by decide +kernel)
def n422 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x400000, 0x420084, 0x840108, 0x1d00000] [n419,n420,n421] mask32 (by decide +kernel)
def n423 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0x108021, 0x840108, 0x1d00000, 0x1d003bd, 0x1d20084] [n391] mask32 (by decide +kernel)
def n424 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x840108, 0x1ce039c, 0x1d00000, 0x1d20084] [n291] mask32 (by decide +kernel)
def n425 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x948129, 0x1d00000, 0x1d20084] [n218,n300] mask32 (by decide +kernel)
def n426 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x840108, 0x948129, 0x1d00000, 0x1d20084] [n303,n406] mask32 (by decide +kernel)
def n427 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x1d08021, 0x1d20084] [n206,n212] mask32 (by decide +kernel)
def n428 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x840108, 0x1d00000, 0x1d20084, 0x1d280a5] [n314] mask32 (by decide +kernel)
def n429 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x15a82b5, 0x1d00000, 0x1d20084] [n315,n403] mask32 (by decide +kernel)
def n430 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x1d20084, 0x1d40108] [n406] mask32 (by decide +kernel)
def n431 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x840108, 0x1d00000, 0x1d6018c] [n312,n397] mask32 (by decide +kernel)
def n432 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0xe83bd, 0x108021, 0x840108, 0x1d20084] [] mask32 (by decide +kernel)
def n433 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0xc8339, 0xe8000, 0x840108, 0x1d08021] [] mask32 (by decide +kernel)
def n434 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xc8339, 0xe8000, 0x108021, 0x840108, 0x1d00000] [n317,n433] mask32 (by decide +kernel)
def n435 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x840108, 0x1d00000, 0x1d20084] [n219,n248,n319,n321,n335,n356,n399,n401,n423,n424,n425,n426,n427,n428,n429,n430,n431,n432,n434] mask32 (by decide +kernel)
def n436 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000, 0x1d20084] [n320,n372,n377,n400] mask32 (by decide +kernel)
def n437 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x420084, 0x15a82b5, 0x1d00000] cert30 (by decide +kernel)
def n438 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x420084, 0x948129, 0x15a82b5, 0x1d00000] [] mask32 (by decide +kernel)
def n439 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0xc6018c, 0x15a82b5, 0x1d00000] [] mask32 (by decide +kernel)
def n440 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x840108, 0x15a82b5, 0x1d00000] [n438,n439] mask32 (by decide +kernel)
def n441 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0x108021, 0x420084, 0x800000, 0x840108, 0x1d00000] cert10 (by decide +kernel)
def n442 : Dead 0x1de83bd 0x8480a5 4 := byChildren 3 [0x108021, 0x420084, 0x8e8000, 0x1d40108] [] mask32 (by decide +kernel)
def n443 : Dead 0x1de83bd 0x8480a5 5 := byChildren 4 [0xe8000, 0x108021, 0x420084, 0x800000, 0x1d40108] [n442] mask32 (by decide +kernel)
def n444 : Dead 0x1de83bd 0x8480a5 6 := byChildren 5 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000, 0x1d40108] [n324,n405,n407,n430,n431,n443] mask32 (by decide +kernel)
def n445 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0xe83bd, 0x108021, 0x420084, 0x840108] cert31 (by decide +kernel)
def n446 : Dead 0x1de83bd 0x8480a5 6 := byCut 6 [0xe8000, 0xe83bd, 0x108021, 0x420084, 0x840108, 0x1d00000] cert10 (by decide +kernel)
def n447 : Dead 0x1de83bd 0x8480a5 7 := byChildren 6 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000] [n193,n194,n195,n223,n224,n225,n252,n254,n255,n261,n290,n329,n338,n339,n340,n360,n381,n385,n386,n387,n389,n390,n411,n412,n413,n415,n416,n417,n418,n422,n435,n436,n437,n440,n441,n444,n445,n446] mask32 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert32 : Certified :=
  finish 7 [0xe8000, 0x108021, 0x420084, 0x840108, 0x1d00000] [n447] (by unfold properWord; decide +kernel) mask32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask33 : Masked 0x1de83a0 0x8480a0 := by unfold Masked; decide +kernel
def n448 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0x108020, 0x420080, 0x840100, 0x1d00000, 0x1d003a0] [] mask33 (by decide +kernel)
def n449 : Dead 0x1de83a0 0x8480a0 4 := byChildren 3 [0x1e8020, 0x420080, 0x948120, 0x1d00000] [] mask33 (by decide +kernel)
def n450 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0x108020, 0x1e8020, 0x420080, 0x840100, 0x1d00000] [n449] mask33 (by decide +kernel)
def n451 : Dead 0x1de83a0 0x8480a0 4 := byChildren 3 [0x108020, 0x4e8080, 0x840100, 0x1de8000] [] mask33 (by decide +kernel)
def n452 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x4e8080, 0x840100, 0x1d00000] [n451] mask33 (by decide +kernel)
def n453 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x420080, 0x840100, 0x1de8000] [n451] mask33 (by decide +kernel)
def n454 : Dead 0x1de83a0 0x8480a0 4 := byChildren 3 [0x108020, 0x840100, 0x1d20080, 0x1de8000] [] mask33 (by decide +kernel)
def n455 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0x108020, 0x420080, 0x840100, 0x1d00000, 0x1de8000] [n454] mask33 (by decide +kernel)
def n456 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x420080, 0x840100, 0x1ce0380, 0x1d00000] [] mask33 (by decide +kernel)
def n457 : Dead 0x1de83a0 0x8480a0 4 := byChildren 3 [0xe8000, 0x5280a0, 0x948120, 0x1d00000] [] mask33 (by decide +kernel)
def n458 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x5280a0, 0x840100, 0x1d00000] [n457] mask33 (by decide +kernel)
def n459 : Dead 0x1de83a0 0x8480a0 4 := byChildren 3 [0xe8000, 0x5280a0, 0xc60180, 0x1d00000] [] mask33 (by decide +kernel)
def n460 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x420080, 0x5280a0, 0x840100, 0x1d00000] [n459] mask33 (by decide +kernel)
def n461 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x420080, 0x948120, 0x1d00000] [n449,n457] mask33 (by decide +kernel)
def n462 : Dead 0x1de83a0 0x8480a0 4 := byChildren 3 [0xe8000, 0x948120, 0xc60180, 0x1d00000] [] mask33 (by decide +kernel)
def n463 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x420080, 0x840100, 0x948120, 0x1d00000] [n462] mask33 (by decide +kernel)
def n464 : Dead 0x1de83a0 0x8480a0 4 := byChildren 3 [0xe8000, 0x840100, 0x1d08020, 0x1d20080] [] mask33 (by decide +kernel)
def n465 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x420080, 0x840100, 0x1d00000, 0x1d08020] [n464] mask33 (by decide +kernel)
def n466 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x840100, 0x19c8320, 0x1d00000] [] mask33 (by decide +kernel)
def n467 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x420080, 0xc60180, 0x1d00000] [n459] mask33 (by decide +kernel)
def n468 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x840100, 0xc60180, 0x1d00000] [n462] mask33 (by decide +kernel)
def n469 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x840100, 0x1d00000, 0x1d20080] [n454,n464] mask33 (by decide +kernel)
def n470 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0x108020, 0x420080, 0x15a82a0, 0x1d00000] [] mask33 (by decide +kernel)
def n471 : Dead 0x1de83a0 0x8480a0 5 := byChildren 4 [0xe8000, 0xe83a0, 0x108020, 0x420080, 0x840100] [] mask33 (by decide +kernel)
def n472 : Dead 0x1de83a0 0x8480a0 6 := byChildren 5 [0xe8000, 0x108020, 0x420080, 0x840100, 0x1d00000] [n448,n450,n452,n453,n455,n456,n458,n460,n461,n463,n465,n466,n467,n468,n469,n470,n471] mask33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert33 : Certified :=
  finish 6 [0xe8000, 0x108020, 0x420080, 0x840100, 0x1d00000] [n472] (by unfold properWord; decide +kernel) mask33
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask34 : Masked 0x1de801d 0x848005 := by unfold Masked; decide +kernel
def n473 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0x108001, 0x420004, 0x840008, 0x1d00000, 0x1d0001d] [] mask34 (by decide +kernel)
def n474 : Dead 0x1de801d 0x848005 4 := byChildren 3 [0x1e8001, 0x420004, 0x948009, 0x1d00000] [] mask34 (by decide +kernel)
def n475 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0x108001, 0x1e8001, 0x420004, 0x840008, 0x1d00000] [n474] mask34 (by decide +kernel)
def n476 : Dead 0x1de801d 0x848005 4 := byChildren 3 [0x108001, 0x4e8004, 0x840008, 0x1de8000] [] mask34 (by decide +kernel)
def n477 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x4e8004, 0x840008, 0x1d00000] [n476] mask34 (by decide +kernel)
def n478 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x420004, 0x840008, 0x1de8000] [n476] mask34 (by decide +kernel)
def n479 : Dead 0x1de801d 0x848005 4 := byChildren 3 [0x108001, 0x840008, 0x1d20004, 0x1de8000] [] mask34 (by decide +kernel)
def n480 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0x108001, 0x420004, 0x840008, 0x1d00000, 0x1de8000] [n479] mask34 (by decide +kernel)
def n481 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x420004, 0x840008, 0x1ce001c, 0x1d00000] [] mask34 (by decide +kernel)
def n482 : Dead 0x1de801d 0x848005 4 := byChildren 3 [0xe8000, 0x528005, 0x948009, 0x1d00000] [] mask34 (by decide +kernel)
def n483 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x528005, 0x840008, 0x1d00000] [n482] mask34 (by decide +kernel)
def n484 : Dead 0x1de801d 0x848005 4 := byChildren 3 [0xe8000, 0x528005, 0xc6000c, 0x1d00000] [] mask34 (by decide +kernel)
def n485 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x420004, 0x528005, 0x840008, 0x1d00000] [n484] mask34 (by decide +kernel)
def n486 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x420004, 0x948009, 0x1d00000] [n474,n482] mask34 (by decide +kernel)
def n487 : Dead 0x1de801d 0x848005 4 := byChildren 3 [0xe8000, 0x948009, 0xc6000c, 0x1d00000] [] mask34 (by decide +kernel)
def n488 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x420004, 0x840008, 0x948009, 0x1d00000] [n487] mask34 (by decide +kernel)
def n489 : Dead 0x1de801d 0x848005 4 := byChildren 3 [0xe8000, 0x840008, 0x1d08001, 0x1d20004] [] mask34 (by decide +kernel)
def n490 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x420004, 0x840008, 0x1d00000, 0x1d08001] [n489] mask34 (by decide +kernel)
def n491 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x840008, 0x19c8019, 0x1d00000] [] mask34 (by decide +kernel)
def n492 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x420004, 0xc6000c, 0x1d00000] [n484] mask34 (by decide +kernel)
def n493 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x840008, 0xc6000c, 0x1d00000] [n487] mask34 (by decide +kernel)
def n494 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x840008, 0x1d00000, 0x1d20004] [n479,n489] mask34 (by decide +kernel)
def n495 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0x108001, 0x420004, 0x15a8015, 0x1d00000] [] mask34 (by decide +kernel)
def n496 : Dead 0x1de801d 0x848005 5 := byChildren 4 [0xe8000, 0xe801d, 0x108001, 0x420004, 0x840008] [] mask34 (by decide +kernel)
def n497 : Dead 0x1de801d 0x848005 6 := byChildren 5 [0xe8000, 0x108001, 0x420004, 0x840008, 0x1d00000] [n473,n475,n477,n478,n480,n481,n483,n485,n486,n488,n490,n491,n492,n493,n494,n495,n496] mask34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert34 : Certified :=
  finish 6 [0xe8000, 0x108001, 0x420004, 0x840008, 0x1d00000] [n497] (by unfold properWord; decide +kernel) mask34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask35 : Masked 0x19ce400 0x848400 := by unfold Masked; decide +kernel
def n498 : Dead 0x19ce400 0x848400 3 := byChildren 2 [0xc8000, 0x108400, 0x846400, 0x19c8000] [] mask35 (by decide +kernel)
def n499 : Dead 0x19ce400 0x848400 3 := byChildren 2 [0xc8000, 0x846400, 0x1908400] [] mask35 (by decide +kernel)
def n500 : Dead 0x19ce400 0x848400 3 := byChildren 2 [0xc8000, 0x108400, 0x846400, 0x1908400] [] mask35 (by decide +kernel)
def n501 : Dead 0x19ce400 0x848400 3 := byChildren 2 [0xc8000, 0x846400, 0x1900000, 0x1908400] [] mask35 (by decide +kernel)
def n502 : Dead 0x19ce400 0x848400 2 := byChildren 1 [0x108400, 0x846400, 0x8c8000] [] mask35 (by decide +kernel)
def n503 : Dead 0x19ce400 0x848400 2 := byChildren 1 [0xc8000, 0x846400, 0x908400] [] mask35 (by decide +kernel)
def n504 : Dead 0x19ce400 0x848400 3 := byChildren 2 [0xc8000, 0x108400, 0x800000, 0x846400] [n502,n503] mask35 (by decide +kernel)
def n505 : Dead 0x19ce400 0x848400 4 := byChildren 3 [0xc8000, 0x108400, 0x846400, 0x1900000] [n498,n499,n500,n501,n504] mask35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert35 : Certified :=
  finish 4 [0xc8000, 0x108400, 0x846400, 0x1900000] [n505] (by unfold properWord; decide +kernel) mask35
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask36 : Masked 0x139cc00 0x208c00 := by unfold Masked; decide +kernel
def n506 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x108400, 0x298800, 0x1304c00] [] mask36 (by decide +kernel)
def n507 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x298800, 0x1308400] [] mask36 (by decide +kernel)
def n508 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x108400, 0x298800, 0x1308400] [] mask36 (by decide +kernel)
def n509 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x298800, 0x1300000, 0x1308400] [] mask36 (by decide +kernel)
def n510 : Dead 0x139cc00 0x208c00 2 := byChildren 1 [0x108400, 0x204c00, 0x298800] [] mask36 (by decide +kernel)
def n511 : Dead 0x139cc00 0x208c00 2 := byChildren 1 [0x4c00, 0x298800, 0x308400] [] mask36 (by decide +kernel)
def n512 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x108400, 0x200000, 0x298800] [n510,n511] mask36 (by decide +kernel)
def n513 : Dead 0x139cc00 0x208c00 4 := byChildren 3 [0x4c00, 0x108400, 0x298800, 0x1300000] [n506,n507,n508,n509,n512] mask36 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert36 : Certified :=
  finish 4 [0x4c00, 0x108400, 0x298800, 0x1300000] [n513] (by unfold properWord; decide +kernel) mask36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask37 : Masked 0x139cc00 0x208c00 := by unfold Masked; decide +kernel
def n514 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x9cc00, 0x210800, 0x1308400] [] mask37 (by decide +kernel)
def n515 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x298800, 0x1308400] [] mask37 (by decide +kernel)
def n516 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x98000, 0x298800, 0x1308400] [] mask37 (by decide +kernel)
def n517 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x210800, 0x298800, 0x1308400] [] mask37 (by decide +kernel)
def n518 : Dead 0x139cc00 0x208c00 2 := byChildren 1 [0xcc00, 0x210800, 0x1308400] [] mask37 (by decide +kernel)
def n519 : Dead 0x139cc00 0x208c00 2 := byChildren 1 [0x4c00, 0x218800, 0x1308400] [] mask37 (by decide +kernel)
def n520 : Dead 0x139cc00 0x208c00 3 := byChildren 2 [0x4c00, 0x8000, 0x210800, 0x1308400] [n518,n519] mask37 (by decide +kernel)
def n521 : Dead 0x139cc00 0x208c00 4 := byChildren 3 [0x4c00, 0x98000, 0x210800, 0x1308400] [n514,n515,n516,n517,n520] mask37 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert37 : Certified :=
  finish 4 [0x4c00, 0x98000, 0x210800, 0x1308400] [n521] (by unfold properWord; decide +kernel) mask37
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask38 : Masked 0x1bdec00 0xa48c00 := by unfold Masked; decide +kernel
def n522 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x842000, 0x1bd8000] [] mask38 (by decide +kernel)
def n523 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xdec00, 0x108400, 0x210800, 0x842000] [] mask38 (by decide +kernel)
def n524 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0xdec00, 0x108400, 0x210800, 0x842000] [] mask38 (by decide +kernel)
def n525 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x216c00, 0x318c00, 0x842000] [] mask38 (by decide +kernel)
def n526 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x216c00, 0x842000] [n525] mask38 (by decide +kernel)
def n527 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x846c00] [] mask38 (by decide +kernel)
def n528 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x842000, 0x1b06c00] [] mask38 (by decide +kernel)
def n529 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x2d8800, 0x842000] [] mask38 (by decide +kernel)
def n530 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x210800, 0x8da000, 0x94a400] [] mask38 (by decide +kernel)
def n531 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x842000, 0x8da000] [n530] mask38 (by decide +kernel)
def n532 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x210800, 0x842000, 0x1ad6800] [] mask38 (by decide +kernel)
def n533 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0xd8000, 0x318c00, 0x94a400] [] mask38 (by decide +kernel)
def n534 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x318c00, 0x842000] [n533] mask38 (by decide +kernel)
def n535 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0xd8000, 0x318c00, 0xa52800] [] mask38 (by decide +kernel)
def n536 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x210800, 0x318c00, 0x842000] [n525,n535] mask38 (by decide +kernel)
def n537 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x94a400] [n533] mask38 (by decide +kernel)
def n538 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0xd8000, 0x94a400, 0xa52800] [] mask38 (by decide +kernel)
def n539 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x210800, 0x842000, 0x94a400] [n530,n538] mask38 (by decide +kernel)
def n540 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x842000, 0x19ce400] [] mask38 (by decide +kernel)
def n541 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0xa52800] [n535] mask38 (by decide +kernel)
def n542 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x842000, 0xa52800] [n538] mask38 (by decide +kernel)
def n543 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x139cc00] [] mask38 (by decide +kernel)
def n544 : Dead 0x1bdec00 0xa48c00 6 := byChildren 5 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x842000] [n522,n523,n524,n526,n527,n528,n529,n531,n532,n534,n536,n537,n539,n540,n541,n542,n543] mask38 (by decide +kernel)
def n545 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x210800, 0x842000, 0x1b00000, 0x1bd8000] [] mask38 (by decide +kernel)
def n546 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x10ec00, 0x318c00, 0x842000, 0x1b00000] [] mask38 (by decide +kernel)
def n547 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x10ec00, 0x210800, 0x842000, 0x1b00000] [n546] mask38 (by decide +kernel)
def n548 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x846c00, 0x1b00000] [] mask38 (by decide +kernel)
def n549 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x210800, 0x842000, 0x1b00000, 0x1b06c00] [] mask38 (by decide +kernel)
def n550 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x210800, 0x842000, 0x1ad6800, 0x1b00000] [] mask38 (by decide +kernel)
def n551 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x318c00, 0x94a400, 0x1b00000] [] mask38 (by decide +kernel)
def n552 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x318c00, 0x842000, 0x1b00000] [n546,n551] mask38 (by decide +kernel)
def n553 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x318c00, 0xa52800, 0x1b00000] [] mask38 (by decide +kernel)
def n554 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x210800, 0x318c00, 0x842000, 0x1b00000] [n553] mask38 (by decide +kernel)
def n555 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x94a400, 0x1b00000] [n551] mask38 (by decide +kernel)
def n556 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x94a400, 0xa52800, 0x1b00000] [] mask38 (by decide +kernel)
def n557 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x210800, 0x842000, 0x94a400, 0x1b00000] [n556] mask38 (by decide +kernel)
def n558 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x210800, 0x842000, 0x1b00000, 0x1b08400] [] mask38 (by decide +kernel)
def n559 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x842000, 0x19ce400, 0x1b00000] [] mask38 (by decide +kernel)
def n560 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0xa52800, 0x1b00000] [n553] mask38 (by decide +kernel)
def n561 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x108400, 0xa52800, 0x1b42000] [] mask38 (by decide +kernel)
def n562 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x842000, 0xa52800, 0x1b00000] [n556,n561] mask38 (by decide +kernel)
def n563 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x139cc00, 0x1b00000] [] mask38 (by decide +kernel)
def n564 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x842000, 0x1b42000] [n561] mask38 (by decide +kernel)
def n565 : Dead 0x1bdec00 0xa48c00 6 := byChildren 5 [0x6c00, 0x108400, 0x210800, 0x842000, 0x1b00000] [n523,n528,n545,n547,n548,n549,n550,n552,n554,n555,n557,n558,n559,n560,n562,n563,n564] mask38 (by decide +kernel)
def n566 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x1d8400, 0x210800, 0x94a400, 0x1b00000] [] mask38 (by decide +kernel)
def n567 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x108400, 0x1d8400, 0x210800, 0x842000, 0x1b00000] [n566] mask38 (by decide +kernel)
def n568 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x2d8800, 0x842000, 0x1b00000] [] mask38 (by decide +kernel)
def n569 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x210800, 0x842000, 0x1ad6800, 0x1b00000] [] mask38 (by decide +kernel)
def n570 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x318c00, 0x94a400, 0x1b00000] [] mask38 (by decide +kernel)
def n571 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x318c00, 0x842000, 0x1b00000] [n570] mask38 (by decide +kernel)
def n572 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x318c00, 0xa52800, 0x1b00000] [] mask38 (by decide +kernel)
def n573 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x210800, 0x318c00, 0x842000, 0x1b00000] [n572] mask38 (by decide +kernel)
def n574 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x94a400, 0x1b00000] [n566,n570] mask38 (by decide +kernel)
def n575 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x94a400, 0xa52800, 0x1b00000] [] mask38 (by decide +kernel)
def n576 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x210800, 0x842000, 0x94a400, 0x1b00000] [n575] mask38 (by decide +kernel)
def n577 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x210800, 0x842000, 0x1b00000, 0x1b08400] [] mask38 (by decide +kernel)
def n578 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x842000, 0x19ce400, 0x1b00000] [] mask38 (by decide +kernel)
def n579 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x108400, 0xa52800, 0x1b10800] [] mask38 (by decide +kernel)
def n580 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0xa52800, 0x1b00000] [n572,n579] mask38 (by decide +kernel)
def n581 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x842000, 0xa52800, 0x1b00000] [n575] mask38 (by decide +kernel)
def n582 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x842000, 0x1b10800] [n579] mask38 (by decide +kernel)
def n583 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x139cc00, 0x1b00000] [] mask38 (by decide +kernel)
def n584 : Dead 0x1bdec00 0xa48c00 6 := byChildren 5 [0xd8000, 0x108400, 0x210800, 0x842000, 0x1b00000] [n522,n524,n545,n549,n567,n568,n569,n571,n573,n574,n576,n577,n578,n580,n581,n582,n583] mask38 (by decide +kernel)
def n585 : Dead 0x1bdec00 0xa48c00 5 := byCut 5 [0xd8000, 0x108400, 0x210800, 0x846c00, 0x1b00000] cert35 (by decide +kernel)
def n586 : Dead 0x1bdec00 0xa48c00 3 := byChildren 2 [0x6c00, 0x2d8800, 0x846c00, 0x1b08400] [] mask38 (by decide +kernel)
def n587 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x108400, 0x2d8800, 0x846c00, 0x1b00000] [n586] mask38 (by decide +kernel)
def n588 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0xd8000, 0x210800, 0x846c00, 0x1b08400] [n586] mask38 (by decide +kernel)
def n589 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x846c00, 0x1b00000] [n587,n588] mask38 (by decide +kernel)
def n590 : Dead 0x1bdec00 0xa48c00 3 := byChildren 2 [0x2d8800, 0x842000, 0x846c00, 0x1b08400] [] mask38 (by decide +kernel)
def n591 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x108400, 0x2d8800, 0x842000, 0x846c00, 0x1b00000] [n590] mask38 (by decide +kernel)
def n592 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x210800, 0x842000, 0x846c00, 0x1b08400] [n590] mask38 (by decide +kernel)
def n593 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0xd8000, 0x108400, 0x210800, 0x842000, 0x846c00, 0x1b00000] [n591,n592] mask38 (by decide +kernel)
def n594 : Dead 0x1bdec00 0xa48c00 5 := byCut 5 [0x6c00, 0x108400, 0x2d8800, 0x842000, 0x1b00000] cert36 (by decide +kernel)
def n595 : Dead 0x1bdec00 0xa48c00 3 := byChildren 2 [0xd8000, 0x2d8800, 0x846c00, 0x1b08400] [] mask38 (by decide +kernel)
def n596 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x108400, 0x2d8800, 0x846c00, 0x1b00000] [n595] mask38 (by decide +kernel)
def n597 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0xd8000, 0x2d8800, 0x842000, 0x1b08400] [n595] mask38 (by decide +kernel)
def n598 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x2d8800, 0x842000, 0x1b00000] [n596,n597] mask38 (by decide +kernel)
def n599 : Dead 0x1bdec00 0xa48c00 3 := byChildren 2 [0x210800, 0x2d8800, 0x846c00, 0x1b08400] [] mask38 (by decide +kernel)
def n600 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x108400, 0x210800, 0x2d8800, 0x846c00, 0x1b00000] [n599] mask38 (by decide +kernel)
def n601 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x210800, 0x2d8800, 0x842000, 0x1b08400] [n599] mask38 (by decide +kernel)
def n602 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0x108400, 0x210800, 0x2d8800, 0x842000, 0x1b00000] [n600,n601] mask38 (by decide +kernel)
def n603 : Dead 0x1bdec00 0xa48c00 5 := byCut 5 [0x6c00, 0xd8000, 0x210800, 0x842000, 0x1b08400] cert37 (by decide +kernel)
def n604 : Dead 0x1bdec00 0xa48c00 3 := byChildren 2 [0x108400, 0x2d8800, 0x846c00, 0x1b08400] [] mask38 (by decide +kernel)
def n605 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x108400, 0x210800, 0x846c00, 0x1b08400] [n604] mask38 (by decide +kernel)
def n606 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x108400, 0x2d8800, 0x842000, 0x1b08400] [n604] mask38 (by decide +kernel)
def n607 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x842000, 0x1b08400] [n605,n606] mask38 (by decide +kernel)
def n608 : Dead 0x1bdec00 0xa48c00 3 := byChildren 2 [0x2d8800, 0x846c00, 0x1b00000, 0x1b08400] [] mask38 (by decide +kernel)
def n609 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0xd8000, 0x210800, 0x846c00, 0x1b00000, 0x1b08400] [n608] mask38 (by decide +kernel)
def n610 : Dead 0x1bdec00 0xa48c00 4 := byChildren 3 [0x6c00, 0x2d8800, 0x842000, 0x1b00000, 0x1b08400] [n608] mask38 (by decide +kernel)
def n611 : Dead 0x1bdec00 0xa48c00 5 := byChildren 4 [0x6c00, 0xd8000, 0x210800, 0x842000, 0x1b00000, 0x1b08400] [n609,n610] mask38 (by decide +kernel)
def n612 : Dead 0x1bdec00 0xa48c00 6 := byChildren 5 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x842000, 0x1b00000] [n585,n589,n593,n594,n598,n602,n603,n607,n611] mask38 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert38 : Certified :=
  finish 6 [0x6c00, 0xd8000, 0x108400, 0x210800, 0x842000, 0x1b00000] [n544,n565,n584,n612] (by unfold properWord; decide +kernel) mask38
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask39 : Masked 0x52800 0x40800 := by unfold Masked; decide +kernel
def n613 : Dead 0x52800 0x40800 2 := byChildren 1 [0x10800, 0x50000] [] mask39 (by decide +kernel)
def n614 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x42000] [] mask39 (by decide +kernel)
def n615 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x10800] [n613,n614] mask39 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert39 : Certified :=
  finish 3 [0x2800, 0x10800] [n615] (by unfold properWord; decide +kernel) mask39
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask40 : Masked 0x52800 0x40800 := by unfold Masked; decide +kernel
def n616 : Dead 0x52800 0x40800 2 := byChildren 1 [0x42000, 0x50000] [] mask40 (by decide +kernel)
def n617 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x10800] [] mask40 (by decide +kernel)
def n618 : Dead 0x52800 0x40800 3 := byChildren 2 [0x10800, 0x50000] [n616,n617] mask40 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert40 : Certified :=
  finish 3 [0x10800, 0x50000] [n618] (by unfold properWord; decide +kernel) mask40
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask41 : Masked 0x6018c 0x40084 := by unfold Masked; decide +kernel
def n619 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x20084, 0x60000] [] mask41 (by decide +kernel)
def n620 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x18c, 0x40108] [] mask41 (by decide +kernel)
def n621 : Dead 0x6018c 0x40084 3 := byChildren 2 [0x18c, 0x20084] [n619,n620] mask41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert41 : Certified :=
  finish 3 [0x18c, 0x20084] [n621] (by unfold properWord; decide +kernel) mask41
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask42 : Masked 0x900129 0x800021 := by unfold Masked; decide +kernel
def n622 : Dead 0x900129 0x800021 2 := byChildren 1 [0x100021, 0x900000] [] mask42 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert42 : Certified :=
  finish 2 [0x100021, 0x900000] [n622] (by unfold properWord; decide +kernel) mask42
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask43 : Masked 0x948129 0x848021 := by unfold Masked; decide +kernel
def n623 : Dead 0x948129 0x848021 2 := byChildren 1 [0x148021, 0x900000] [] mask43 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert43 : Certified :=
  finish 2 [0x148021, 0x900000] [n623] (by unfold properWord; decide +kernel) mask43
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask44 : Masked 0x681ad 0x480a5 := by unfold Masked; decide +kernel
def n624 : Dead 0x681ad 0x480a5 2 := byChildren 1 [0x20084, 0x68021] [] mask44 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert44 : Certified :=
  finish 2 [0x20084, 0x68021] [n624] (by unfold properWord; decide +kernel) mask44
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask45 : Masked 0xd681ad 0x8480a5 := by unfold Masked; decide +kernel
def n625 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x420084, 0xd00000, 0xd001ad] cert41 (by decide +kernel)
def n626 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd001ad] cert42 (by decide +kernel)
def n627 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x8000, 0x68000, 0x108021, 0x420084, 0xd00000] cert19 (by decide +kernel)
def n628 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x948129, 0xc0018c, 0xd00000] [] mask45 (by decide +kernel)
def n629 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x168021, 0x420084, 0xd00000] [] mask45 (by decide +kernel)
def n630 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x681ad, 0x420084, 0xc0018c] [] mask45 (by decide +kernel)
def n631 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x420084, 0xc0018c, 0xd00000] [n628,n629,n630] mask45 (by decide +kernel)
def n632 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xc0018c, 0xd00000] [] mask45 (by decide +kernel)
def n633 : Dead 0xd681ad 0x8480a5 4 := byCut 4 [0x20000, 0x168021, 0x420084, 0xd00000] cert43 (by decide +kernel)
def n634 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x5680a5, 0xd20000] [] mask45 (by decide +kernel)
def n635 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x20000, 0x5680a5, 0xd00000] [n634] mask45 (by decide +kernel)
def n636 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x5680a5, 0xd00000] [n635] mask45 (by decide +kernel)
def n637 : Dead 0xd681ad 0x8480a5 4 := byCut 4 [0x100000, 0x168021, 0x420084, 0xd00000] cert44 (by decide +kernel)
def n638 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x520084, 0xd68021] [] mask45 (by decide +kernel)
def n639 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x100000, 0x420084, 0xd68021] [n638] mask45 (by decide +kernel)
def n640 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xd00000, 0xd68021] [n639] mask45 (by decide +kernel)
def n641 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x681ad, 0x168021, 0x948129] [] mask45 (by decide +kernel)
def n642 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x948129, 0xd00000] [n628,n629,n641] mask45 (by decide +kernel)
def n643 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x948129, 0xd00000] [] mask45 (by decide +kernel)
def n644 : Dead 0xd681ad 0x8480a5 4 := byCut 4 [0x168021, 0x400000, 0x420084, 0xd00000] cert44 (by decide +kernel)
def n645 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x568021, 0xd20084] [] mask45 (by decide +kernel)
def n646 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x168021, 0x400000, 0xd20084] [n645] mask45 (by decide +kernel)
def n647 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xd00000, 0xd20084] [n646] mask45 (by decide +kernel)
def n648 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x681ad, 0x168021, 0x420084] [n629,n630,n641] mask45 (by decide +kernel)
def n649 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x681ad, 0x168021, 0x420084, 0xd00000] [] mask45 (by decide +kernel)
def n650 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x168021, 0x420084, 0xd00000] [n631,n632,n633,n636,n637,n640,n642,n643,n644,n647,n648,n649] mask45 (by decide +kernel)
def n651 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x168021, 0x420084, 0xd00000] cert23 (by decide +kernel)
def n652 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x168021, 0x420084, 0xd00000] cert24 (by decide +kernel)
def n653 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x8000, 0x168021, 0x420084, 0xd00000] [] mask45 (by decide +kernel)
def n654 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x168021, 0x420084, 0xd00000] [n653] mask45 (by decide +kernel)
def n655 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x20000, 0x68000, 0x108021, 0x420084, 0xd00000] cert42 (by decide +kernel)
def n656 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0x468084, 0xd00000] cert42 (by decide +kernel)
def n657 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xd68000] cert23 (by decide +kernel)
def n658 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x420084, 0xd00000, 0xd68000] cert24 (by decide +kernel)
def n659 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xd00000, 0xd68000] [] mask45 (by decide +kernel)
def n660 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd68000] [n659] mask45 (by decide +kernel)
def n661 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0xc6018c, 0xd00000] cert24 (by decide +kernel)
def n662 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xc6018c, 0xd00000] cert19 (by decide +kernel)
def n663 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x5280a5, 0xd00000] cert24 (by decide +kernel)
def n664 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x5280a5, 0xd00000] cert23 (by decide +kernel)
def n665 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x5280a5, 0xd00000] [] mask45 (by decide +kernel)
def n666 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0x5280a5, 0xd00000] [n665] mask45 (by decide +kernel)
def n667 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x100000, 0x108021, 0x420084, 0xd00000] cert19 (by decide +kernel)
def n668 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd08021] cert19 (by decide +kernel)
def n669 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x948129, 0xd00000] cert28 (by decide +kernel)
def n670 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x5280a5, 0x948129, 0xd00000] [] mask45 (by decide +kernel)
def n671 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0x948129, 0xd00000] [n643,n670] mask45 (by decide +kernel)
def n672 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x400000, 0x420084, 0xd00000] cert19 (by decide +kernel)
def n673 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd20084] cert24 (by decide +kernel)
def n674 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x681ad, 0x108021, 0x420084] cert24 (by decide +kernel)
def n675 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x681ad, 0x108021, 0x420084, 0xd68000] [] mask45 (by decide +kernel)
def n676 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x681ad, 0x108021, 0x420084, 0xd00000] [n649,n675] mask45 (by decide +kernel)
def n677 : Dead 0xd681ad 0x8480a5 6 := byChildren 5 [0x68000, 0x108021, 0x420084, 0xd00000] [n625,n626,n627,n650,n651,n652,n654,n655,n656,n657,n658,n660,n661,n662,n663,n664,n666,n667,n668,n669,n671,n672,n673,n674,n676] mask45 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert45 : Certified :=
  finish 6 [0x68000, 0x108021, 0x420084, 0xd00000] [n677] (by unfold properWord; decide +kernel) mask45
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask46 : Masked 0x60180 0x40080 := by unfold Masked; decide +kernel
def n678 : Dead 0x60180 0x40080 2 := byChildren 1 [0x40100, 0x60000] [] mask46 (by decide +kernel)
def n679 : Dead 0x60180 0x40080 2 := byChildren 1 [0x180, 0x20080] [] mask46 (by decide +kernel)
def n680 : Dead 0x60180 0x40080 3 := byChildren 2 [0x20080, 0x60000] [n678,n679] mask46 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert46 : Certified :=
  finish 3 [0x20080, 0x60000] [n680] (by unfold properWord; decide +kernel) mask46
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask47 : Masked 0x6000c 0x40004 := by unfold Masked; decide +kernel
def n681 : Dead 0x6000c 0x40004 2 := byChildren 1 [0x40008, 0x60000] [] mask47 (by decide +kernel)
def n682 : Dead 0x6000c 0x40004 2 := byChildren 1 [0xc, 0x20004] [] mask47 (by decide +kernel)
def n683 : Dead 0x6000c 0x40004 3 := byChildren 2 [0x20004, 0x60000] [n681,n682] mask47 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert47 : Certified :=
  finish 3 [0x20004, 0x60000] [n683] (by unfold properWord; decide +kernel) mask47
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask48 : Masked 0x52800 0x40800 := by unfold Masked; decide +kernel
def n684 : Dead 0x52800 0x40800 2 := byChildren 1 [0x10800, 0x50000] [] mask48 (by decide +kernel)
def n685 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x42000] [] mask48 (by decide +kernel)
def n686 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x10800] [n684,n685] mask48 (by decide +kernel)
def n687 : Dead 0x52800 0x40800 2 := byChildren 1 [0x42000, 0x50000] [] mask48 (by decide +kernel)
def n688 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x10800] [] mask48 (by decide +kernel)
def n689 : Dead 0x52800 0x40800 3 := byChildren 2 [0x10800, 0x50000] [n687,n688] mask48 (by decide +kernel)
def n690 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x10800, 0x50000] [] mask48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert48 : Certified :=
  finish 3 [0x2800, 0x10800, 0x50000] [n686,n689,n690] (by unfold properWord; decide +kernel) mask48
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask49 : Masked 0x6000c 0x40004 := by unfold Masked; decide +kernel
def n691 : Dead 0x6000c 0x40004 2 := byChildren 1 [0x40008, 0x60000] [] mask49 (by decide +kernel)
def n692 : Dead 0x6000c 0x40004 2 := byChildren 1 [0xc, 0x20004] [] mask49 (by decide +kernel)
def n693 : Dead 0x6000c 0x40004 3 := byChildren 2 [0xc, 0x40008] [n691,n692] mask49 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert49 : Certified :=
  finish 3 [0xc, 0x40008] [n693] (by unfold properWord; decide +kernel) mask49
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask50 : Masked 0x63000 0x41000 := by unfold Masked; decide +kernel
def n694 : Dead 0x63000 0x41000 2 := byChildren 1 [0x21000, 0x60000] [] mask50 (by decide +kernel)
def n695 : Dead 0x63000 0x41000 2 := byChildren 1 [0x3000, 0x42000] [] mask50 (by decide +kernel)
def n696 : Dead 0x63000 0x41000 3 := byChildren 2 [0x42000, 0x60000] [n694,n695] mask50 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert50 : Certified :=
  finish 3 [0x42000, 0x60000] [n696] (by unfold properWord; decide +kernel) mask50
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask51 : Masked 0x6018c 0x40084 := by unfold Masked; decide +kernel
def n697 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x40108, 0x60000] [] mask51 (by decide +kernel)
def n698 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x18c, 0x20084] [] mask51 (by decide +kernel)
def n699 : Dead 0x6018c 0x40084 3 := byChildren 2 [0x18c, 0x40108] [n697,n698] mask51 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert51 : Certified :=
  finish 3 [0x18c, 0x40108] [n699] (by unfold properWord; decide +kernel) mask51
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask52 : Masked 0x6000c6 0x200084 := by unfold Masked; decide +kernel
def n700 : Dead 0x6000c6 0x200084 2 := byChildren 1 [0x200042, 0x600000] [] mask52 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert52 : Certified :=
  finish 2 [0x200042, 0x600000] [n700] (by unfold properWord; decide +kernel) mask52
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask53 : Masked 0x6018c 0x40084 := by unfold Masked; decide +kernel
def n701 : Dead 0x6018c 0x40084 2 := byChildren 1 [0x40108, 0x60000] [] mask53 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert53 : Certified :=
  finish 2 [0x40108, 0x60000] [n701] (by unfold properWord; decide +kernel) mask53
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask54 : Masked 0x6300c6 0x200084 := by unfold Masked; decide +kernel
def n702 : Dead 0x6300c6 0x200084 2 := byChildren 1 [0x230042, 0x600000] [] mask54 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert54 : Certified :=
  finish 2 [0x230042, 0x600000] [n702] (by unfold properWord; decide +kernel) mask54
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask55 : Masked 0x701ce 0x40084 := by unfold Masked; decide +kernel
def n703 : Dead 0x701ce 0x40084 2 := byChildren 1 [0x40108, 0x70042] [] mask55 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert55 : Certified :=
  finish 2 [0x40108, 0x70042] [n703] (by unfold properWord; decide +kernel) mask55
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask56 : Masked 0x6000c6 0x200084 := by unfold Masked; decide +kernel
def n704 : Dead 0x6000c6 0x200084 2 := byChildren 1 [0x400084, 0x600000] [] mask56 (by decide +kernel)
def n705 : Dead 0x6000c6 0x200084 2 := byChildren 1 [0xc6, 0x200042] [] mask56 (by decide +kernel)
def n706 : Dead 0x6000c6 0x200084 3 := byChildren 2 [0x200042, 0x600000] [n704,n705] mask56 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert56 : Certified :=
  finish 3 [0x200042, 0x600000] [n706] (by unfold properWord; decide +kernel) mask56
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask57 : Masked 0xe701ce 0xa40084 := by unfold Masked; decide +kernel
def n707 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x210042, 0x840108, 0xe00000, 0xe001ce] cert51 (by decide +kernel)
def n708 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0x840108, 0xe00000, 0xe001ce] cert52 (by decide +kernel)
def n709 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x10000, 0x70000, 0x210042, 0x840108, 0xe00000] cert53 (by decide +kernel)
def n710 : Dead 0xe701ce 0xa40084 3 := byChildren 2 [0x6300c6, 0xc0018c, 0xe00000] [] mask57 (by decide +kernel)
def n711 : Dead 0xe701ce 0xa40084 3 := byChildren 2 [0x270042, 0x840108, 0xe00000] [] mask57 (by decide +kernel)
def n712 : Dead 0xe701ce 0xa40084 3 := byChildren 2 [0x701ce, 0x840108, 0xc0018c] [] mask57 (by decide +kernel)
def n713 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x840108, 0xc0018c, 0xe00000] [n710,n711,n712] mask57 (by decide +kernel)
def n714 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x270042, 0x840108, 0xc0018c, 0xe00000] [] mask57 (by decide +kernel)
def n715 : Dead 0xe701ce 0xa40084 4 := byCut 4 [0x40000, 0x270042, 0x840108, 0xe00000] cert54 (by decide +kernel)
def n716 : Dead 0xe701ce 0xa40084 2 := byChildren 1 [0xa7014a, 0xe40000] [] mask57 (by decide +kernel)
def n717 : Dead 0xe701ce 0xa40084 3 := byChildren 2 [0x40000, 0xa7014a, 0xe00000] [n716] mask57 (by decide +kernel)
def n718 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x270042, 0x840108, 0xa7014a, 0xe00000] [n717] mask57 (by decide +kernel)
def n719 : Dead 0xe701ce 0xa40084 4 := byCut 4 [0x200000, 0x270042, 0x840108, 0xe00000] cert55 (by decide +kernel)
def n720 : Dead 0xe701ce 0xa40084 2 := byChildren 1 [0xa40108, 0xe70042] [] mask57 (by decide +kernel)
def n721 : Dead 0xe701ce 0xa40084 3 := byChildren 2 [0x200000, 0x840108, 0xe70042] [n720] mask57 (by decide +kernel)
def n722 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x270042, 0x840108, 0xe00000, 0xe70042] [n721] mask57 (by decide +kernel)
def n723 : Dead 0xe701ce 0xa40084 3 := byChildren 2 [0x701ce, 0x270042, 0x6300c6] [] mask57 (by decide +kernel)
def n724 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x270042, 0x6300c6, 0xe00000] [n710,n711,n723] mask57 (by decide +kernel)
def n725 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x270042, 0x6300c6, 0x840108, 0xe00000] [] mask57 (by decide +kernel)
def n726 : Dead 0xe701ce 0xa40084 4 := byCut 4 [0x270042, 0x800000, 0x840108, 0xe00000] cert55 (by decide +kernel)
def n727 : Dead 0xe701ce 0xa40084 2 := byChildren 1 [0xa70042, 0xe40108] [] mask57 (by decide +kernel)
def n728 : Dead 0xe701ce 0xa40084 3 := byChildren 2 [0x270042, 0x800000, 0xe40108] [n727] mask57 (by decide +kernel)
def n729 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x270042, 0x840108, 0xe00000, 0xe40108] [n728] mask57 (by decide +kernel)
def n730 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x701ce, 0x270042, 0x840108] [n711,n712,n723] mask57 (by decide +kernel)
def n731 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x701ce, 0x270042, 0x840108, 0xe00000] [] mask57 (by decide +kernel)
def n732 : Dead 0xe701ce 0xa40084 5 := byChildren 4 [0x270042, 0x840108, 0xe00000] [n713,n714,n715,n718,n719,n722,n724,n725,n726,n729,n730,n731] mask57 (by decide +kernel)
def n733 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x270042, 0x840108, 0xe00000] cert56 (by decide +kernel)
def n734 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x210042, 0x270042, 0x840108, 0xe00000] cert28 (by decide +kernel)
def n735 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x10000, 0x270042, 0x840108, 0xe00000] [] mask57 (by decide +kernel)
def n736 : Dead 0xe701ce 0xa40084 5 := byChildren 4 [0x70000, 0x210042, 0x270042, 0x840108, 0xe00000] [n735] mask57 (by decide +kernel)
def n737 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x40000, 0x70000, 0x210042, 0x840108, 0xe00000] cert52 (by decide +kernel)
def n738 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0x840108, 0x870108, 0xe00000] cert52 (by decide +kernel)
def n739 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0x840108, 0xe70000] cert56 (by decide +kernel)
def n740 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x210042, 0x840108, 0xe00000, 0xe70000] cert28 (by decide +kernel)
def n741 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x270042, 0x840108, 0xe00000, 0xe70000] [] mask57 (by decide +kernel)
def n742 : Dead 0xe701ce 0xa40084 5 := byChildren 4 [0x70000, 0x210042, 0x840108, 0xe00000, 0xe70000] [n741] mask57 (by decide +kernel)
def n743 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x840108, 0xc6018c, 0xe00000] cert28 (by decide +kernel)
def n744 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0x840108, 0xc6018c, 0xe00000] cert53 (by decide +kernel)
def n745 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0xa5014a, 0xe00000] cert28 (by decide +kernel)
def n746 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x840108, 0xa5014a, 0xe00000] cert56 (by decide +kernel)
def n747 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x270042, 0x840108, 0xa5014a, 0xe00000] [] mask57 (by decide +kernel)
def n748 : Dead 0xe701ce 0xa40084 5 := byChildren 4 [0x70000, 0x210042, 0x840108, 0xa5014a, 0xe00000] [n747] mask57 (by decide +kernel)
def n749 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x200000, 0x210042, 0x840108, 0xe00000] cert53 (by decide +kernel)
def n750 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0x840108, 0xe00000, 0xe10042] cert53 (by decide +kernel)
def n751 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0x6300c6, 0xe00000] cert24 (by decide +kernel)
def n752 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x70000, 0x6300c6, 0xa5014a, 0xe00000] [] mask57 (by decide +kernel)
def n753 : Dead 0xe701ce 0xa40084 5 := byChildren 4 [0x70000, 0x210042, 0x6300c6, 0x840108, 0xe00000] [n725,n752] mask57 (by decide +kernel)
def n754 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0x800000, 0x840108, 0xe00000] cert53 (by decide +kernel)
def n755 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x210042, 0x840108, 0xe00000, 0xe40108] cert28 (by decide +kernel)
def n756 : Dead 0xe701ce 0xa40084 5 := byCut 5 [0x70000, 0x701ce, 0x210042, 0x840108] cert28 (by decide +kernel)
def n757 : Dead 0xe701ce 0xa40084 4 := byChildren 3 [0x701ce, 0x210042, 0x840108, 0xe70000] [] mask57 (by decide +kernel)
def n758 : Dead 0xe701ce 0xa40084 5 := byChildren 4 [0x70000, 0x701ce, 0x210042, 0x840108, 0xe00000] [n731,n757] mask57 (by decide +kernel)
def n759 : Dead 0xe701ce 0xa40084 6 := byChildren 5 [0x70000, 0x210042, 0x840108, 0xe00000] [n707,n708,n709,n732,n733,n734,n736,n737,n738,n739,n740,n742,n743,n744,n745,n746,n748,n749,n750,n751,n753,n754,n755,n756,n758] mask57 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert57 : Certified :=
  finish 6 [0x70000, 0x210042, 0x840108, 0xe00000] [n759] (by unfold properWord; decide +kernel) mask57
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask58 : Masked 0x60180 0x40080 := by unfold Masked; decide +kernel
def n760 : Dead 0x60180 0x40080 2 := byChildren 1 [0x20080, 0x60000] [] mask58 (by decide +kernel)
def n761 : Dead 0x60180 0x40080 2 := byChildren 1 [0x180, 0x40100] [] mask58 (by decide +kernel)
def n762 : Dead 0x60180 0x40080 3 := byChildren 2 [0x40100, 0x60000] [n760,n761] mask58 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert58 : Certified :=
  finish 3 [0x40100, 0x60000] [n762] (by unfold properWord; decide +kernel) mask58
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask59 : Masked 0x6000c 0x40004 := by unfold Masked; decide +kernel
def n763 : Dead 0x6000c 0x40004 2 := byChildren 1 [0x20004, 0x60000] [] mask59 (by decide +kernel)
def n764 : Dead 0x6000c 0x40004 2 := byChildren 1 [0xc, 0x40008] [] mask59 (by decide +kernel)
def n765 : Dead 0x6000c 0x40004 3 := byChildren 2 [0x40008, 0x60000] [n763,n764] mask59 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert59 : Certified :=
  finish 3 [0x40008, 0x60000] [n765] (by unfold properWord; decide +kernel) mask59
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask60 : Masked 0x6000c 0x40004 := by unfold Masked; decide +kernel
def n766 : Dead 0x6000c 0x40004 2 := byChildren 1 [0x40008, 0x60000] [] mask60 (by decide +kernel)
def n767 : Dead 0x6000c 0x40004 2 := byChildren 1 [0xc, 0x20004] [] mask60 (by decide +kernel)
def n768 : Dead 0x6000c 0x40004 3 := byChildren 2 [0xc, 0x40008] [n766,n767] mask60 (by decide +kernel)
def n769 : Dead 0x6000c 0x40004 2 := byChildren 1 [0x20004, 0x60000] [] mask60 (by decide +kernel)
def n770 : Dead 0x6000c 0x40004 2 := byChildren 1 [0xc, 0x40008] [] mask60 (by decide +kernel)
def n771 : Dead 0x6000c 0x40004 3 := byChildren 2 [0x40008, 0x60000] [n769,n770] mask60 (by decide +kernel)
def n772 : Dead 0x6000c 0x40004 3 := byChildren 2 [0xc, 0x40008, 0x60000] [] mask60 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert60 : Certified :=
  finish 3 [0xc, 0x40008, 0x60000] [n768,n771,n772] (by unfold properWord; decide +kernel) mask60
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask61 : Masked 0x52800 0x40800 := by unfold Masked; decide +kernel
def n773 : Dead 0x52800 0x40800 2 := byChildren 1 [0x42000, 0x50000] [] mask61 (by decide +kernel)
def n774 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x10800] [] mask61 (by decide +kernel)
def n775 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x42000] [n773,n774] mask61 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert61 : Certified :=
  finish 3 [0x2800, 0x42000] [n775] (by unfold properWord; decide +kernel) mask61
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask62 : Masked 0x52800 0x40800 := by unfold Masked; decide +kernel
def n776 : Dead 0x52800 0x40800 2 := byChildren 1 [0x10800, 0x50000] [] mask62 (by decide +kernel)
def n777 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x42000] [] mask62 (by decide +kernel)
def n778 : Dead 0x52800 0x40800 3 := byChildren 2 [0x42000, 0x50000] [n776,n777] mask62 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert62 : Certified :=
  finish 3 [0x42000, 0x50000] [n778] (by unfold properWord; decide +kernel) mask62
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask63 : Masked 0x300063 0x200021 := by unfold Masked; decide +kernel
def n779 : Dead 0x300063 0x200021 2 := byChildren 1 [0x200042, 0x300000] [] mask63 (by decide +kernel)
def n780 : Dead 0x300063 0x200021 2 := byChildren 1 [0x63, 0x100021] [] mask63 (by decide +kernel)
def n781 : Dead 0x300063 0x200021 3 := byChildren 2 [0x100021, 0x300000] [n779,n780] mask63 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert63 : Certified :=
  finish 3 [0x100021, 0x300000] [n781] (by unfold properWord; decide +kernel) mask63
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask64 : Masked 0x300063 0x200021 := by unfold Masked; decide +kernel
def n782 : Dead 0x300063 0x200021 2 := byChildren 1 [0x100021, 0x300000] [] mask64 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert64 : Certified :=
  finish 2 [0x100021, 0x300000] [n782] (by unfold properWord; decide +kernel) mask64
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask65 : Masked 0x6000c6 0x200084 := by unfold Masked; decide +kernel
def n783 : Dead 0x6000c6 0x200084 2 := byChildren 1 [0x200042, 0x600000] [] mask65 (by decide +kernel)
def n784 : Dead 0x6000c6 0x200084 2 := byChildren 1 [0xc6, 0x400084] [] mask65 (by decide +kernel)
def n785 : Dead 0x6000c6 0x200084 3 := byChildren 2 [0x400084, 0x600000] [n783,n784] mask65 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert65 : Certified :=
  finish 3 [0x400084, 0x600000] [n785] (by unfold properWord; decide +kernel) mask65
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask66 : Masked 0x318063 0x208021 := by unfold Masked; decide +kernel
def n786 : Dead 0x318063 0x208021 2 := byChildren 1 [0x210042, 0x300000] [] mask66 (by decide +kernel)
def n787 : Dead 0x318063 0x208021 2 := byChildren 1 [0x18063, 0x108021] [] mask66 (by decide +kernel)
def n788 : Dead 0x318063 0x208021 3 := byChildren 2 [0x108021, 0x300000] [n786,n787] mask66 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert66 : Certified :=
  finish 3 [0x108021, 0x300000] [n788] (by unfold properWord; decide +kernel) mask66
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask67 : Masked 0x318000 0x208000 := by unfold Masked; decide +kernel
def n789 : Dead 0x318000 0x208000 2 := byChildren 1 [0x210000, 0x300000] [] mask67 (by decide +kernel)
def n790 : Dead 0x318000 0x208000 2 := byChildren 1 [0x18000, 0x108000] [] mask67 (by decide +kernel)
def n791 : Dead 0x318000 0x208000 3 := byChildren 2 [0x108000, 0x300000] [n789,n790] mask67 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert67 : Certified :=
  finish 3 [0x108000, 0x300000] [n791] (by unfold properWord; decide +kernel) mask67
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask68 : Masked 0x300063 0x200021 := by unfold Masked; decide +kernel
def n792 : Dead 0x300063 0x200021 2 := byChildren 1 [0x100021, 0x300000] [] mask68 (by decide +kernel)
def n793 : Dead 0x300063 0x200021 2 := byChildren 1 [0x63, 0x200042] [] mask68 (by decide +kernel)
def n794 : Dead 0x300063 0x200021 3 := byChildren 2 [0x200042, 0x300000] [n792,n793] mask68 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert68 : Certified :=
  finish 3 [0x200042, 0x300000] [n794] (by unfold properWord; decide +kernel) mask68
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask69 : Masked 0x6000c6 0x200084 := by unfold Masked; decide +kernel
def n795 : Dead 0x6000c6 0x200084 2 := byChildren 1 [0x400084, 0x600000] [] mask69 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert69 : Certified :=
  finish 2 [0x400084, 0x600000] [n795] (by unfold properWord; decide +kernel) mask69
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask70 : Masked 0x300063 0x200021 := by unfold Masked; decide +kernel
def n796 : Dead 0x300063 0x200021 2 := byChildren 1 [0x100021, 0x300000] [] mask70 (by decide +kernel)
def n797 : Dead 0x300063 0x200021 2 := byChildren 1 [0x63, 0x200042] [] mask70 (by decide +kernel)
def n798 : Dead 0x300063 0x200021 3 := byChildren 2 [0x63, 0x100021] [n796,n797] mask70 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert70 : Certified :=
  finish 3 [0x63, 0x100021] [n798] (by unfold properWord; decide +kernel) mask70
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask71 : Masked 0x7380e7 0x2080a5 := by unfold Masked; decide +kernel
def n799 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x108021, 0x420084, 0x700000, 0x7000e7] cert63 (by decide +kernel)
def n800 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x420084, 0x700000, 0x7000e7] cert64 (by decide +kernel)
def n801 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x8000, 0x38000, 0x108021, 0x420084, 0x700000] cert64 (by decide +kernel)
def n802 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x108021, 0x138021, 0x420084, 0x700000] cert65 (by decide +kernel)
def n803 : Dead 0x7380e7 0x2080a5 4 := byChildren 3 [0x108021, 0x138021, 0x438084, 0x700000] [] mask71 (by decide +kernel)
def n804 : Dead 0x7380e7 0x2080a5 4 := byChildren 3 [0x38000, 0x108021, 0x5380a5, 0x700000] [] mask71 (by decide +kernel)
def n805 : Dead 0x7380e7 0x2080a5 5 := byChildren 4 [0x38000, 0x108021, 0x138021, 0x420084, 0x700000] [n803,n804] mask71 (by decide +kernel)
def n806 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x20000, 0x108021, 0x420084, 0x700000] cert66 (by decide +kernel)
def n807 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x20000, 0x38000, 0x108021, 0x420084, 0x700000] cert64 (by decide +kernel)
def n808 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x438084, 0x700000] cert63 (by decide +kernel)
def n809 : Dead 0x7380e7 0x2080a5 4 := byChildren 3 [0x108021, 0x420084, 0x438084, 0x738000] [] mask71 (by decide +kernel)
def n810 : Dead 0x7380e7 0x2080a5 5 := byChildren 4 [0x38000, 0x108021, 0x420084, 0x438084, 0x700000] [n809] mask71 (by decide +kernel)
def n811 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x420084, 0x738000] cert63 (by decide +kernel)
def n812 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x108021, 0x420084, 0x700000, 0x738000] cert67 (by decide +kernel)
def n813 : Dead 0x7380e7 0x2080a5 4 := byChildren 3 [0x108021, 0x438084, 0x700000, 0x738000] [] mask71 (by decide +kernel)
def n814 : Dead 0x7380e7 0x2080a5 5 := byChildren 4 [0x38000, 0x108021, 0x420084, 0x700000, 0x738000] [n813] mask71 (by decide +kernel)
def n815 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x420084, 0x6300c6, 0x700000] cert68 (by decide +kernel)
def n816 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x420084, 0x6300c6, 0x700000] cert69 (by decide +kernel)
def n817 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x5280a5, 0x700000] cert65 (by decide +kernel)
def n818 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x420084, 0x5280a5, 0x700000] cert63 (by decide +kernel)
def n819 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x420084, 0x5280a5, 0x700000] cert63 (by decide +kernel)
def n820 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x100000, 0x108021, 0x420084, 0x700000] cert69 (by decide +kernel)
def n821 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x420084, 0x700000, 0x708021] cert65 (by decide +kernel)
def n822 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x318063, 0x700000] cert63 (by decide +kernel)
def n823 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x318063, 0x420084, 0x700000] cert64 (by decide +kernel)
def n824 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x400000, 0x420084, 0x700000] cert64 (by decide +kernel)
def n825 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x108021, 0x420084, 0x700000, 0x720084] cert63 (by decide +kernel)
def n826 : Dead 0x7380e7 0x2080a5 5 := byCut 5 [0x38000, 0x380e7, 0x108021, 0x420084] cert70 (by decide +kernel)
def n827 : Dead 0x7380e7 0x2080a5 4 := byChildren 3 [0x380e7, 0x108021, 0x420084, 0x738000] [] mask71 (by decide +kernel)
def n828 : Dead 0x7380e7 0x2080a5 5 := byChildren 4 [0x38000, 0x380e7, 0x108021, 0x420084, 0x700000] [n827] mask71 (by decide +kernel)
def n829 : Dead 0x7380e7 0x2080a5 6 := byChildren 5 [0x38000, 0x108021, 0x420084, 0x700000] [n799,n800,n801,n802,n805,n806,n807,n808,n810,n811,n812,n814,n815,n816,n817,n818,n819,n820,n821,n822,n823,n824,n825,n826,n828] mask71 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert71 : Certified :=
  finish 6 [0x38000, 0x108021, 0x420084, 0x700000] [n829] (by unfold properWord; decide +kernel) mask71
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask72 : Masked 0x300060 0x200020 := by unfold Masked; decide +kernel
def n830 : Dead 0x300060 0x200020 2 := byChildren 1 [0x200040, 0x300000] [] mask72 (by decide +kernel)
def n831 : Dead 0x300060 0x200020 2 := byChildren 1 [0x60, 0x100020] [] mask72 (by decide +kernel)
def n832 : Dead 0x300060 0x200020 3 := byChildren 2 [0x100020, 0x300000] [n830,n831] mask72 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert72 : Certified :=
  finish 3 [0x100020, 0x300000] [n832] (by unfold properWord; decide +kernel) mask72
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask73 : Masked 0x300003 0x200001 := by unfold Masked; decide +kernel
def n833 : Dead 0x300003 0x200001 2 := byChildren 1 [0x200002, 0x300000] [] mask73 (by decide +kernel)
def n834 : Dead 0x300003 0x200001 2 := byChildren 1 [0x3, 0x100001] [] mask73 (by decide +kernel)
def n835 : Dead 0x300003 0x200001 3 := byChildren 2 [0x100001, 0x300000] [n833,n834] mask73 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert73 : Certified :=
  finish 3 [0x100001, 0x300000] [n835] (by unfold properWord; decide +kernel) mask73
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask74 : Masked 0x52800 0x40800 := by unfold Masked; decide +kernel
def n836 : Dead 0x52800 0x40800 2 := byChildren 1 [0x42000, 0x50000] [] mask74 (by decide +kernel)
def n837 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x10800] [] mask74 (by decide +kernel)
def n838 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x42000] [n836,n837] mask74 (by decide +kernel)
def n839 : Dead 0x52800 0x40800 2 := byChildren 1 [0x10800, 0x50000] [] mask74 (by decide +kernel)
def n840 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x42000] [] mask74 (by decide +kernel)
def n841 : Dead 0x52800 0x40800 3 := byChildren 2 [0x42000, 0x50000] [n839,n840] mask74 (by decide +kernel)
def n842 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x42000, 0x50000] [] mask74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert74 : Certified :=
  finish 3 [0x2800, 0x42000, 0x50000] [n838,n841,n842] (by unfold properWord; decide +kernel) mask74
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask75 : Masked 0x318000 0x208000 := by unfold Masked; decide +kernel
def n843 : Dead 0x318000 0x208000 2 := byChildren 1 [0x108000, 0x300000] [] mask75 (by decide +kernel)
def n844 : Dead 0x318000 0x208000 2 := byChildren 1 [0x18000, 0x210000] [] mask75 (by decide +kernel)
def n845 : Dead 0x318000 0x208000 3 := byChildren 2 [0x210000, 0x300000] [n843,n844] mask75 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert75 : Certified :=
  finish 3 [0x210000, 0x300000] [n845] (by unfold properWord; decide +kernel) mask75
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask76 : Masked 0x902400 0x800400 := by unfold Masked; decide +kernel
def n846 : Dead 0x902400 0x800400 2 := byChildren 1 [0x100400, 0x900000] [] mask76 (by decide +kernel)
def n847 : Dead 0x902400 0x800400 2 := byChildren 1 [0x2400, 0x802000] [] mask76 (by decide +kernel)
def n848 : Dead 0x902400 0x800400 3 := byChildren 2 [0x802000, 0x900000] [n846,n847] mask76 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert76 : Certified :=
  finish 3 [0x802000, 0x900000] [n848] (by unfold properWord; decide +kernel) mask76
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask77 : Masked 0x300063 0x200021 := by unfold Masked; decide +kernel
def n849 : Dead 0x300063 0x200021 2 := byChildren 1 [0x200042, 0x300000] [] mask77 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert77 : Certified :=
  finish 2 [0x200042, 0x300000] [n849] (by unfold properWord; decide +kernel) mask77
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask78 : Masked 0x300463 0x200421 := by unfold Masked; decide +kernel
def n850 : Dead 0x300463 0x200421 2 := byChildren 1 [0x100421, 0x300000] [] mask78 (by decide +kernel)
def n851 : Dead 0x300463 0x200421 2 := byChildren 1 [0x463, 0x200042] [] mask78 (by decide +kernel)
def n852 : Dead 0x300463 0x200421 3 := byChildren 2 [0x200042, 0x300000] [n850,n851] mask78 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert78 : Certified :=
  finish 3 [0x200042, 0x300000] [n852] (by unfold properWord; decide +kernel) mask78
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask79 : Masked 0x300063 0x200021 := by unfold Masked; decide +kernel
def n853 : Dead 0x300063 0x200021 2 := byChildren 1 [0x200042, 0x300000] [] mask79 (by decide +kernel)
def n854 : Dead 0x300063 0x200021 2 := byChildren 1 [0x63, 0x100021] [] mask79 (by decide +kernel)
def n855 : Dead 0x300063 0x200021 3 := byChildren 2 [0x63, 0x200042] [n853,n854] mask79 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert79 : Certified :=
  finish 3 [0x63, 0x200042] [n855] (by unfold properWord; decide +kernel) mask79
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask80 : Masked 0xb02d6b 0xa00c21 := by unfold Masked; decide +kernel
def n856 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x200842, 0x802108, 0xb00000, 0xb0016b] cert68 (by decide +kernel)
def n857 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x802108, 0xb00000, 0xb0016b] cert77 (by decide +kernel)
def n858 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x800, 0x200842, 0x802108, 0xb00000] cert78 (by decide +kernel)
def n859 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x800, 0x2c00, 0x200842, 0x802108, 0xb00000] cert77 (by decide +kernel)
def n860 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x202c42, 0x802108, 0xb00000] cert68 (by decide +kernel)
def n861 : Dead 0xb02d6b 0xa00c21 4 := byChildren 3 [0x200842, 0x202c42, 0x802108, 0xb02c00] [] mask80 (by decide +kernel)
def n862 : Dead 0xb02d6b 0xa00c21 5 := byChildren 4 [0x2c00, 0x200842, 0x202c42, 0x802108, 0xb00000] [n861] mask80 (by decide +kernel)
def n863 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2000, 0x2c00, 0x200842, 0x802108, 0xb00000] cert77 (by decide +kernel)
def n864 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x200842, 0x802108, 0x802d08, 0xb00000] cert68 (by decide +kernel)
def n865 : Dead 0xb02d6b 0xa00c21 4 := byChildren 3 [0x202c42, 0x802108, 0x802d08, 0xb00000] [] mask80 (by decide +kernel)
def n866 : Dead 0xb02d6b 0xa00c21 4 := byChildren 3 [0x2c00, 0x802108, 0xa02d4a, 0xb00000] [] mask80 (by decide +kernel)
def n867 : Dead 0xb02d6b 0xa00c21 5 := byChildren 4 [0x2c00, 0x200842, 0x802108, 0x802d08, 0xb00000] [n865,n866] mask80 (by decide +kernel)
def n868 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x802108, 0xb02c00] cert68 (by decide +kernel)
def n869 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x200842, 0x802108, 0xb00000, 0xb02c00] cert76 (by decide +kernel)
def n870 : Dead 0xb02d6b 0xa00c21 4 := byChildren 3 [0x202c42, 0x802108, 0xb00000, 0xb02c00] [] mask80 (by decide +kernel)
def n871 : Dead 0xb02d6b 0xa00c21 5 := byChildren 4 [0x2c00, 0x200842, 0x802108, 0xb00000, 0xb02c00] [n870] mask80 (by decide +kernel)
def n872 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x802108, 0x902529, 0xb00000] cert63 (by decide +kernel)
def n873 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x802108, 0x902529, 0xb00000] cert14 (by decide +kernel)
def n874 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0xa0294a, 0xb00000] cert25 (by decide +kernel)
def n875 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x802108, 0xa0294a, 0xb00000] cert68 (by decide +kernel)
def n876 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x802108, 0xa0294a, 0xb00000] cert68 (by decide +kernel)
def n877 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200000, 0x200842, 0x802108, 0xb00000] cert14 (by decide +kernel)
def n878 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x802108, 0xb00000, 0xb00842] cert25 (by decide +kernel)
def n879 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x300c63, 0xb00000] cert68 (by decide +kernel)
def n880 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x300c63, 0x802108, 0xb00000] cert77 (by decide +kernel)
def n881 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x800000, 0x802108, 0xb00000] cert77 (by decide +kernel)
def n882 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x200842, 0x802108, 0xb00000, 0xb02108] cert68 (by decide +kernel)
def n883 : Dead 0xb02d6b 0xa00c21 5 := byCut 5 [0x2c00, 0x2d6b, 0x200842, 0x802108] cert79 (by decide +kernel)
def n884 : Dead 0xb02d6b 0xa00c21 4 := byChildren 3 [0x2d6b, 0x200842, 0x802108, 0xb02c00] [] mask80 (by decide +kernel)
def n885 : Dead 0xb02d6b 0xa00c21 5 := byChildren 4 [0x2c00, 0x2d6b, 0x200842, 0x802108, 0xb00000] [n884] mask80 (by decide +kernel)
def n886 : Dead 0xb02d6b 0xa00c21 6 := byChildren 5 [0x2c00, 0x200842, 0x802108, 0xb00000] [n856,n857,n858,n859,n860,n862,n863,n864,n867,n868,n869,n871,n872,n873,n874,n875,n876,n877,n878,n879,n880,n881,n882,n883,n885] mask80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert80 : Certified :=
  finish 6 [0x2c00, 0x200842, 0x802108, 0xb00000] [n886] (by unfold properWord; decide +kernel) mask80
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask81 : Masked 0x300060 0x200020 := by unfold Masked; decide +kernel
def n887 : Dead 0x300060 0x200020 2 := byChildren 1 [0x100020, 0x300000] [] mask81 (by decide +kernel)
def n888 : Dead 0x300060 0x200020 2 := byChildren 1 [0x60, 0x200040] [] mask81 (by decide +kernel)
def n889 : Dead 0x300060 0x200020 3 := byChildren 2 [0x200040, 0x300000] [n887,n888] mask81 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert81 : Certified :=
  finish 3 [0x200040, 0x300000] [n889] (by unfold properWord; decide +kernel) mask81
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask82 : Masked 0x300003 0x200001 := by unfold Masked; decide +kernel
def n890 : Dead 0x300003 0x200001 2 := byChildren 1 [0x100001, 0x300000] [] mask82 (by decide +kernel)
def n891 : Dead 0x300003 0x200001 2 := byChildren 1 [0x3, 0x200002] [] mask82 (by decide +kernel)
def n892 : Dead 0x300003 0x200001 3 := byChildren 2 [0x200002, 0x300000] [n890,n891] mask82 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert82 : Certified :=
  finish 3 [0x200002, 0x300000] [n892] (by unfold properWord; decide +kernel) mask82
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask83 : Masked 0x300003 0x200001 := by unfold Masked; decide +kernel
def n893 : Dead 0x300003 0x200001 2 := byChildren 1 [0x200002, 0x300000] [] mask83 (by decide +kernel)
def n894 : Dead 0x300003 0x200001 2 := byChildren 1 [0x3, 0x100001] [] mask83 (by decide +kernel)
def n895 : Dead 0x300003 0x200001 3 := byChildren 2 [0x3, 0x200002] [n893,n894] mask83 (by decide +kernel)
def n896 : Dead 0x300003 0x200001 2 := byChildren 1 [0x100001, 0x300000] [] mask83 (by decide +kernel)
def n897 : Dead 0x300003 0x200001 2 := byChildren 1 [0x3, 0x200002] [] mask83 (by decide +kernel)
def n898 : Dead 0x300003 0x200001 3 := byChildren 2 [0x200002, 0x300000] [n896,n897] mask83 (by decide +kernel)
def n899 : Dead 0x300003 0x200001 3 := byChildren 2 [0x3, 0x200002, 0x300000] [] mask83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert83 : Certified :=
  finish 3 [0x3, 0x200002, 0x300000] [n895,n898,n899] (by unfold properWord; decide +kernel) mask83
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask84 : Masked 0x52800 0x40800 := by unfold Masked; decide +kernel
def n900 : Dead 0x52800 0x40800 2 := byChildren 1 [0x10800, 0x50000] [] mask84 (by decide +kernel)
def n901 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x42000] [] mask84 (by decide +kernel)
def n902 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x10800] [n900,n901] mask84 (by decide +kernel)
def n903 : Dead 0x52800 0x40800 2 := byChildren 1 [0x42000, 0x50000] [] mask84 (by decide +kernel)
def n904 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x10800] [] mask84 (by decide +kernel)
def n905 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x42000] [n903,n904] mask84 (by decide +kernel)
def n906 : Dead 0x52800 0x40800 3 := byChildren 2 [0x2800, 0x10800, 0x42000] [] mask84 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert84 : Certified :=
  finish 3 [0x2800, 0x10800, 0x42000] [n902,n905,n906] (by unfold properWord; decide +kernel) mask84
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask85 : Masked 0x52800 0x40800 := by unfold Masked; decide +kernel
def n907 : Dead 0x52800 0x40800 2 := byChildren 1 [0x42000, 0x50000] [] mask85 (by decide +kernel)
def n908 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x10800] [] mask85 (by decide +kernel)
def n909 : Dead 0x52800 0x40800 3 := byChildren 2 [0x10800, 0x50000] [n907,n908] mask85 (by decide +kernel)
def n910 : Dead 0x52800 0x40800 2 := byChildren 1 [0x10800, 0x50000] [] mask85 (by decide +kernel)
def n911 : Dead 0x52800 0x40800 2 := byChildren 1 [0x2800, 0x42000] [] mask85 (by decide +kernel)
def n912 : Dead 0x52800 0x40800 3 := byChildren 2 [0x42000, 0x50000] [n910,n911] mask85 (by decide +kernel)
def n913 : Dead 0x52800 0x40800 3 := byChildren 2 [0x10800, 0x42000, 0x50000] [] mask85 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert85 : Certified :=
  finish 3 [0x10800, 0x42000, 0x50000] [n909,n912,n913] (by unfold properWord; decide +kernel) mask85
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask86 : Masked 0x601ad 0x400a5 := by unfold Masked; decide +kernel
def n914 : Dead 0x601ad 0x400a5 2 := byChildren 1 [0x200a5, 0x60000] [] mask86 (by decide +kernel)
def n915 : Dead 0x601ad 0x400a5 2 := byChildren 1 [0x1ad, 0x40108] [] mask86 (by decide +kernel)
def n916 : Dead 0x601ad 0x400a5 3 := byChildren 2 [0x40108, 0x60000] [n914,n915] mask86 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert86 : Certified :=
  finish 3 [0x40108, 0x60000] [n916] (by unfold properWord; decide +kernel) mask86
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask87 : Masked 0xc0018c 0x800084 := by unfold Masked; decide +kernel
def n917 : Dead 0xc0018c 0x800084 2 := byChildren 1 [0x400084, 0xc00000] [] mask87 (by decide +kernel)
def n918 : Dead 0xc0018c 0x800084 2 := byChildren 1 [0x18c, 0x800108] [] mask87 (by decide +kernel)
def n919 : Dead 0xc0018c 0x800084 3 := byChildren 2 [0x800108, 0xc00000] [n917,n918] mask87 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert87 : Certified :=
  finish 3 [0x800108, 0xc00000] [n919] (by unfold properWord; decide +kernel) mask87
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask88 : Masked 0xd001ad 0x8000a5 := by unfold Masked; decide +kernel
def n920 : Dead 0xd001ad 0x8000a5 2 := byChildren 1 [0x5000a5, 0xd00000] [] mask88 (by decide +kernel)
def n921 : Dead 0xd001ad 0x8000a5 2 := byChildren 1 [0x1ad, 0x800108] [] mask88 (by decide +kernel)
def n922 : Dead 0xd001ad 0x8000a5 3 := byChildren 2 [0x800108, 0xd00000] [n920,n921] mask88 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert88 : Certified :=
  finish 3 [0x800108, 0xd00000] [n922] (by unfold properWord; decide +kernel) mask88
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask89 : Masked 0x681ad 0x480a5 := by unfold Masked; decide +kernel
def n923 : Dead 0x681ad 0x480a5 3 := byChildren 2 [0x40108, 0x48129, 0x68000] [] mask89 (by decide +kernel)
def n924 : Dead 0x681ad 0x480a5 3 := byChildren 2 [0x20084, 0x6018c, 0x68000] [] mask89 (by decide +kernel)
def n925 : Dead 0x681ad 0x480a5 2 := byChildren 1 [0x40108, 0x60000] [] mask89 (by decide +kernel)
def n926 : Dead 0x681ad 0x480a5 3 := byChildren 2 [0x40108, 0x6018c, 0x68000] [n925] mask89 (by decide +kernel)
def n927 : Dead 0x681ad 0x480a5 3 := byChildren 2 [0x20000, 0x40108, 0x68000] [] mask89 (by decide +kernel)
def n928 : Dead 0x681ad 0x480a5 3 := byChildren 2 [0x20084, 0x280a5, 0x68000] [] mask89 (by decide +kernel)
def n929 : Dead 0x681ad 0x480a5 3 := byChildren 2 [0x20084, 0x68000, 0x68108] [] mask89 (by decide +kernel)
def n930 : Dead 0x681ad 0x480a5 3 := byChildren 2 [0x1ad, 0x20084, 0x40108] [] mask89 (by decide +kernel)
def n931 : Dead 0x681ad 0x480a5 4 := byChildren 3 [0x20084, 0x40108, 0x68000] [n923,n924,n926,n927,n928,n929,n930] mask89 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert89 : Certified :=
  finish 4 [0x20084, 0x40108, 0x68000] [n931] (by unfold properWord; decide +kernel) mask89
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask90 : Masked 0x681ad 0x480a5 := by unfold Masked; decide +kernel
def n932 : Dead 0x681ad 0x480a5 3 := byChildren 2 [0x20084, 0x40108, 0x68000] [] mask90 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert90 : Certified :=
  finish 3 [0x20084, 0x40108, 0x68000] [n932] (by unfold properWord; decide +kernel) mask90
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask91 : Masked 0x900129 0x800021 := by unfold Masked; decide +kernel
def n933 : Dead 0x900129 0x800021 2 := byChildren 1 [0x800108, 0x900000] [] mask91 (by decide +kernel)
def n934 : Dead 0x900129 0x800021 2 := byChildren 1 [0x129, 0x100021] [] mask91 (by decide +kernel)
def n935 : Dead 0x900129 0x800021 3 := byChildren 2 [0x129, 0x800108] [n933,n934] mask91 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert91 : Certified :=
  finish 3 [0x129, 0x800108] [n935] (by unfold properWord; decide +kernel) mask91
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask92 : Masked 0x900129 0x800021 := by unfold Masked; decide +kernel
def n936 : Dead 0x900129 0x800021 2 := byChildren 1 [0x800108, 0x900000] [] mask92 (by decide +kernel)
def n937 : Dead 0x900129 0x800021 2 := byChildren 1 [0x129, 0x100021] [] mask92 (by decide +kernel)
def n938 : Dead 0x900129 0x800021 3 := byChildren 2 [0x100021, 0x900000] [n936,n937] mask92 (by decide +kernel)
def n939 : Dead 0x900129 0x800021 2 := byChildren 1 [0x100021, 0x900000] [] mask92 (by decide +kernel)
def n940 : Dead 0x900129 0x800021 2 := byChildren 1 [0x129, 0x800108] [] mask92 (by decide +kernel)
def n941 : Dead 0x900129 0x800021 3 := byChildren 2 [0x800108, 0x900000] [n939,n940] mask92 (by decide +kernel)
def n942 : Dead 0x900129 0x800021 3 := byChildren 2 [0x100021, 0x800108, 0x900000] [] mask92 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert92 : Certified :=
  finish 3 [0x100021, 0x800108, 0x900000] [n938,n941,n942] (by unfold properWord; decide +kernel) mask92
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask93 : Masked 0xd681ad 0x8480a5 := by unfold Masked; decide +kernel
def n943 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x420084, 0xd00000, 0xd001ad] cert41 (by decide +kernel)
def n944 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd001ad] cert42 (by decide +kernel)
def n945 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x8000, 0x68000, 0x108021, 0x420084, 0xd00000] cert19 (by decide +kernel)
def n946 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x948129, 0xc0018c, 0xd00000] [] mask93 (by decide +kernel)
def n947 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x168021, 0x420084, 0xd00000] [] mask93 (by decide +kernel)
def n948 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x681ad, 0x420084, 0xc0018c] [] mask93 (by decide +kernel)
def n949 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x420084, 0xc0018c, 0xd00000] [n946,n947,n948] mask93 (by decide +kernel)
def n950 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xc0018c, 0xd00000] [] mask93 (by decide +kernel)
def n951 : Dead 0xd681ad 0x8480a5 4 := byCut 4 [0x20000, 0x168021, 0x420084, 0xd00000] cert43 (by decide +kernel)
def n952 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x5680a5, 0xd20000] [] mask93 (by decide +kernel)
def n953 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x20000, 0x5680a5, 0xd00000] [n952] mask93 (by decide +kernel)
def n954 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x5680a5, 0xd00000] [n953] mask93 (by decide +kernel)
def n955 : Dead 0xd681ad 0x8480a5 4 := byCut 4 [0x100000, 0x168021, 0x420084, 0xd00000] cert44 (by decide +kernel)
def n956 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x520084, 0xd68021] [] mask93 (by decide +kernel)
def n957 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x100000, 0x420084, 0xd68021] [n956] mask93 (by decide +kernel)
def n958 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xd00000, 0xd68021] [n957] mask93 (by decide +kernel)
def n959 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x681ad, 0x168021, 0x948129] [] mask93 (by decide +kernel)
def n960 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x948129, 0xd00000] [n946,n947,n959] mask93 (by decide +kernel)
def n961 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x948129, 0xd00000] [] mask93 (by decide +kernel)
def n962 : Dead 0xd681ad 0x8480a5 4 := byCut 4 [0x168021, 0x400000, 0x420084, 0xd00000] cert44 (by decide +kernel)
def n963 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x568021, 0xd20084] [] mask93 (by decide +kernel)
def n964 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x168021, 0x400000, 0xd20084] [n963] mask93 (by decide +kernel)
def n965 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xd00000, 0xd20084] [n964] mask93 (by decide +kernel)
def n966 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x681ad, 0x168021, 0x420084] [n947,n948,n959] mask93 (by decide +kernel)
def n967 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x681ad, 0x168021, 0x420084, 0xd00000] [] mask93 (by decide +kernel)
def n968 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x168021, 0x420084, 0xd00000] [n949,n950,n951,n954,n955,n958,n960,n961,n962,n965,n966,n967] mask93 (by decide +kernel)
def n969 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x168021, 0x420084, 0xd00000] cert23 (by decide +kernel)
def n970 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x168021, 0x420084, 0xd00000] cert24 (by decide +kernel)
def n971 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x8000, 0x168021, 0x420084, 0xd00000] [] mask93 (by decide +kernel)
def n972 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x168021, 0x420084, 0xd00000] [n971] mask93 (by decide +kernel)
def n973 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x20000, 0x68000, 0x108021, 0x420084, 0xd00000] cert42 (by decide +kernel)
def n974 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0x468084, 0xd00000] cert42 (by decide +kernel)
def n975 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xd68000] cert23 (by decide +kernel)
def n976 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x420084, 0xd00000, 0xd68000] cert24 (by decide +kernel)
def n977 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xd00000, 0xd68000] [] mask93 (by decide +kernel)
def n978 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd68000] [n977] mask93 (by decide +kernel)
def n979 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0xc6018c, 0xd00000] cert24 (by decide +kernel)
def n980 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xc6018c, 0xd00000] cert19 (by decide +kernel)
def n981 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x5280a5, 0xd00000] cert24 (by decide +kernel)
def n982 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x5280a5, 0xd00000] cert23 (by decide +kernel)
def n983 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x5280a5, 0xd00000] [] mask93 (by decide +kernel)
def n984 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0x5280a5, 0xd00000] [n983] mask93 (by decide +kernel)
def n985 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x100000, 0x108021, 0x420084, 0xd00000] cert19 (by decide +kernel)
def n986 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd08021] cert19 (by decide +kernel)
def n987 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x948129, 0xd00000] cert28 (by decide +kernel)
def n988 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x5280a5, 0x948129, 0xd00000] [] mask93 (by decide +kernel)
def n989 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0x948129, 0xd00000] [n961,n988] mask93 (by decide +kernel)
def n990 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x400000, 0x420084, 0xd00000] cert19 (by decide +kernel)
def n991 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd20084] cert24 (by decide +kernel)
def n992 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x681ad, 0x108021, 0x420084] cert24 (by decide +kernel)
def n993 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x681ad, 0x108021, 0x420084, 0xd68000] [] mask93 (by decide +kernel)
def n994 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x681ad, 0x108021, 0x420084, 0xd00000] [n967,n993] mask93 (by decide +kernel)
def n995 : Dead 0xd681ad 0x8480a5 6 := byChildren 5 [0x68000, 0x108021, 0x420084, 0xd00000] [n943,n944,n945,n968,n969,n970,n972,n973,n974,n975,n976,n978,n979,n980,n981,n982,n984,n985,n986,n987,n989,n990,n991,n992,n994] mask93 (by decide +kernel)
def n996 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x840108, 0xd00000, 0xd001ad] cert51 (by decide +kernel)
def n997 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x840108, 0xd00000, 0xd001ad] cert18 (by decide +kernel)
def n998 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x8000, 0x68000, 0x840108, 0xd00000] cert86 (by decide +kernel)
def n999 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x8000, 0x68000, 0x108021, 0x840108, 0xd00000] cert53 (by decide +kernel)
def n1000 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x168021, 0x840108, 0xd00000] cert28 (by decide +kernel)
def n1001 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x168021, 0x948129, 0xd00000] [] mask93 (by decide +kernel)
def n1002 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x168021, 0x840108, 0xd00000] [n1001] mask93 (by decide +kernel)
def n1003 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x40000, 0x68000, 0x108021, 0x840108, 0xd00000] cert18 (by decide +kernel)
def n1004 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x840108, 0x868108, 0xd00000] cert87 (by decide +kernel)
def n1005 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x840108, 0xd68000] cert87 (by decide +kernel)
def n1006 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x108021, 0x840108, 0xd00000, 0xd68000] cert28 (by decide +kernel)
def n1007 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x840108, 0xd00000, 0xd68000] cert28 (by decide +kernel)
def n1008 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x840108, 0xc6018c, 0xd00000] cert28 (by decide +kernel)
def n1009 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x840108, 0xc6018c, 0xd00000] cert53 (by decide +kernel)
def n1010 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x840108, 0x948129, 0xd00000] cert25 (by decide +kernel)
def n1011 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x840108, 0x948129, 0xd00000] [] mask93 (by decide +kernel)
def n1012 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x840108, 0x948129, 0xd00000] [n1011] mask93 (by decide +kernel)
def n1013 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x100000, 0x108021, 0x840108, 0xd00000] cert53 (by decide +kernel)
def n1014 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x840108, 0xd00000, 0xd08021] cert28 (by decide +kernel)
def n1015 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x840108, 0xd00000, 0xd08021] [] mask93 (by decide +kernel)
def n1016 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x108021, 0x840108, 0xd00000, 0xd68021] [] mask93 (by decide +kernel)
def n1017 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x840108, 0xd00000, 0xd08021] [n1015,n1016] mask93 (by decide +kernel)
def n1018 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x5280a5, 0x840108, 0xd00000] [n988] mask93 (by decide +kernel)
def n1019 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x800000, 0x840108, 0xd00000] cert53 (by decide +kernel)
def n1020 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x840108, 0xd00000, 0xd40108] cert28 (by decide +kernel)
def n1021 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x681ad, 0x108021, 0x840108] cert28 (by decide +kernel)
def n1022 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x681ad, 0x108021, 0x840108, 0xd00000] cert53 (by decide +kernel)
def n1023 : Dead 0xd681ad 0x8480a5 6 := byChildren 5 [0x68000, 0x108021, 0x840108, 0xd00000] [n981,n987,n996,n997,n998,n999,n1000,n1002,n1003,n1004,n1005,n1006,n1007,n1008,n1009,n1010,n1012,n1013,n1014,n1017,n1018,n1019,n1020,n1021,n1022] mask93 (by decide +kernel)
def n1024 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x420084, 0x840108, 0xd00000, 0xd001ad] cert25 (by decide +kernel)
def n1025 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x840108, 0xd00000, 0xd001ad] cert14 (by decide +kernel)
def n1026 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x20000, 0x68000, 0x840108, 0xd00000] cert88 (by decide +kernel)
def n1027 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x20000, 0x68000, 0x420084, 0x840108, 0xd00000] cert14 (by decide +kernel)
def n1028 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x468084, 0x840108, 0xd00000] cert14 (by decide +kernel)
def n1029 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x40000, 0x68000, 0x420084, 0x840108, 0xd00000] cert14 (by decide +kernel)
def n1030 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x868108, 0xd00000] cert25 (by decide +kernel)
def n1031 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x420084, 0x840108, 0x868108, 0xd68000] [] mask93 (by decide +kernel)
def n1032 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x68000, 0x840108, 0xd20000] [] mask93 (by decide +kernel)
def n1033 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x20000, 0x68000, 0x840108, 0xd00000] [n1032] mask93 (by decide +kernel)
def n1034 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x420084, 0x840108, 0x868108, 0xd00000] [n1031,n1033] mask93 (by decide +kernel)
def n1035 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x840108, 0xd68000] cert25 (by decide +kernel)
def n1036 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x420084, 0x840108, 0xd00000, 0xd68000] cert89 (by decide +kernel)
def n1037 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x840108, 0xd00000, 0xd68000] cert25 (by decide +kernel)
def n1038 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x948129, 0xc6018c, 0xd00000] [] mask93 (by decide +kernel)
def n1039 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x420084, 0x840108, 0x948129, 0xd00000] [n1038] mask93 (by decide +kernel)
def n1040 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x420084, 0x840108, 0xd60000] [] mask93 (by decide +kernel)
def n1041 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x60000, 0x420084, 0x840108, 0xd00000] [n1040] mask93 (by decide +kernel)
def n1042 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x420084, 0x840108, 0xc6018c, 0xd00000] [n1041] mask93 (by decide +kernel)
def n1043 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x420084, 0x468000, 0x840108, 0xd00000] [] mask93 (by decide +kernel)
def n1044 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x420084, 0xc40108, 0xd00000] [] mask93 (by decide +kernel)
def n1045 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x400000, 0x420084, 0x840108, 0xd00000] [n1043,n1044] mask93 (by decide +kernel)
def n1046 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x840108, 0xd00000, 0xd20084] cert89 (by decide +kernel)
def n1047 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x420084, 0x840108, 0xd20084, 0xd68000] [] mask93 (by decide +kernel)
def n1048 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x420084, 0x840108, 0xd00000, 0xd20084] [n1047] mask93 (by decide +kernel)
def n1049 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x5280a5, 0xd60000] [] mask93 (by decide +kernel)
def n1050 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x60000, 0x5280a5, 0xd00000] [n1049] mask93 (by decide +kernel)
def n1051 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x5280a5, 0xc6018c, 0xd00000] [n1050] mask93 (by decide +kernel)
def n1052 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x420084, 0x5280a5, 0x840108, 0xd00000] [n1051] mask93 (by decide +kernel)
def n1053 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x800000, 0x840108, 0xd00000] cert90 (by decide +kernel)
def n1054 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x420084, 0x840108, 0xd00000, 0xd40108] cert89 (by decide +kernel)
def n1055 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x681ad, 0x420084, 0x840108] cert91 (by decide +kernel)
def n1056 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x681ad, 0x420084, 0x840108, 0xd68000] [] mask93 (by decide +kernel)
def n1057 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x20084, 0x68000, 0x840108, 0xd00000] [] mask93 (by decide +kernel)
def n1058 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x681ad, 0x840108, 0xd20084] [] mask93 (by decide +kernel)
def n1059 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x681ad, 0x420084, 0x840108, 0xd00000] [n1056,n1057,n1058] mask93 (by decide +kernel)
def n1060 : Dead 0xd681ad 0x8480a5 6 := byChildren 5 [0x68000, 0x420084, 0x840108, 0xd00000] [n979,n982,n1008,n1010,n1024,n1025,n1026,n1027,n1028,n1029,n1030,n1034,n1035,n1036,n1037,n1039,n1042,n1045,n1046,n1048,n1052,n1053,n1054,n1055,n1059] mask93 (by decide +kernel)
def n1061 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x420084, 0x840108, 0xd00000, 0xd081ad] [] mask93 (by decide +kernel)
def n1062 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x840108, 0xd00000, 0xd001ad] [n1061] mask93 (by decide +kernel)
def n1063 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x8000, 0x68000, 0x420084, 0x840108, 0xd00000] cert14 (by decide +kernel)
def n1064 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x420084, 0x840108, 0xc0018c, 0xd00000] [] mask93 (by decide +kernel)
def n1065 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x168021, 0x840108, 0xd20000] [] mask93 (by decide +kernel)
def n1066 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x20000, 0x168021, 0x840108, 0xd00000] [n1065] mask93 (by decide +kernel)
def n1067 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x40000, 0x168021, 0x420084, 0xd00000] [] mask93 (by decide +kernel)
def n1068 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x968129, 0xd00000] [] mask93 (by decide +kernel)
def n1069 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x840108, 0xd20084, 0xd68021] [] mask93 (by decide +kernel)
def n1070 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x420084, 0x840108, 0xd00000, 0xd68021] [n1069] mask93 (by decide +kernel)
def n1071 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xc6018c, 0xd00000] [] mask93 (by decide +kernel)
def n1072 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x840108, 0xd60000] [] mask93 (by decide +kernel)
def n1073 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x60000, 0x840108, 0xd00000] [n1072] mask93 (by decide +kernel)
def n1074 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x840108, 0xc6018c, 0xd00000] [n1073] mask93 (by decide +kernel)
def n1075 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x840108, 0xd00000, 0xd20084] [n1069] mask93 (by decide +kernel)
def n1076 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x800000, 0xd00000] [] mask93 (by decide +kernel)
def n1077 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0xd00000, 0xd40108] [] mask93 (by decide +kernel)
def n1078 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x681ad, 0x168021, 0x420084, 0x840108] [] mask93 (by decide +kernel)
def n1079 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x168021, 0x420084, 0x840108, 0xd00000] [n983,n1011,n1064,n1066,n1067,n1068,n1070,n1071,n1074,n1075,n1076,n1077,n1078] mask93 (by decide +kernel)
def n1080 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x168021, 0x420084, 0x868108, 0xd00000] [] mask93 (by decide +kernel)
def n1081 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x168021, 0x420084, 0x840108, 0xd00000] [n1033,n1066,n1067,n1080] mask93 (by decide +kernel)
def n1082 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x108021, 0x168021, 0x420084, 0x840108, 0xd00000] [n961] mask93 (by decide +kernel)
def n1083 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x20000, 0x68000, 0x108021, 0x840108, 0xd00000] cert18 (by decide +kernel)
def n1084 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x108021, 0x468084, 0x840108, 0xd00000] cert92 (by decide +kernel)
def n1085 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x40000, 0x68000, 0x108021, 0x420084, 0xd00000] cert42 (by decide +kernel)
def n1086 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x108021, 0x420084, 0x868108, 0xd68000] [] mask93 (by decide +kernel)
def n1087 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0x868108, 0xd00000] [n1080,n1086] mask93 (by decide +kernel)
def n1088 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x420084, 0x848108, 0xd68000] [] mask93 (by decide +kernel)
def n1089 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x8000, 0x420084, 0x840108, 0xd68000] [n1088] mask93 (by decide +kernel)
def n1090 : Dead 0xd681ad 0x8480a5 2 := byChildren 1 [0x848108, 0xd68000] [] mask93 (by decide +kernel)
def n1091 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x8000, 0x840108, 0xd68000] [n1090] mask93 (by decide +kernel)
def n1092 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x108021, 0x468084, 0x840108, 0xd68000] [n1091] mask93 (by decide +kernel)
def n1093 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0x840108, 0xd68000] [n1086,n1089,n1092] mask93 (by decide +kernel)
def n1094 : Dead 0xd681ad 0x8480a5 3 := byChildren 2 [0x520084, 0x840108, 0xd68000] [] mask93 (by decide +kernel)
def n1095 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x100000, 0x420084, 0x840108, 0xd68000] [n1094] mask93 (by decide +kernel)
def n1096 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x108021, 0x840108, 0xd20084, 0xd68000] [n1069] mask93 (by decide +kernel)
def n1097 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x108021, 0x420084, 0xd40108, 0xd68000] [] mask93 (by decide +kernel)
def n1098 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x108021, 0x420084, 0x840108, 0xd00000, 0xd68000] [n1070,n1095,n1096,n1097] mask93 (by decide +kernel)
def n1099 : Dead 0xd681ad 0x8480a5 5 := byCut 5 [0x68000, 0x100000, 0x420084, 0x840108, 0xd00000] cert90 (by decide +kernel)
def n1100 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x840108, 0xd08021, 0xd20084] [n1069] mask93 (by decide +kernel)
def n1101 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x420084, 0x840108, 0xd00000, 0xd08021] [n1070,n1100] mask93 (by decide +kernel)
def n1102 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x108021, 0x468000, 0x840108, 0xd00000] [] mask93 (by decide +kernel)
def n1103 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x68000, 0x508021, 0x840108, 0xd00000] [] mask93 (by decide +kernel)
def n1104 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x400000, 0x840108, 0xd00000] [n1102,n1103] mask93 (by decide +kernel)
def n1105 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x840108, 0xd00000, 0xd20084] [n1075,n1096,n1100] mask93 (by decide +kernel)
def n1106 : Dead 0xd681ad 0x8480a5 4 := byChildren 3 [0x108021, 0x420084, 0x868000, 0xd00000] [] mask93 (by decide +kernel)
def n1107 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0x800000, 0xd00000] [n1076,n1106] mask93 (by decide +kernel)
def n1108 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x108021, 0x420084, 0xd00000, 0xd40108] [n1077,n1097] mask93 (by decide +kernel)
def n1109 : Dead 0xd681ad 0x8480a5 5 := byChildren 4 [0x68000, 0x681ad, 0x108021, 0x420084, 0x840108] [n1078] mask93 (by decide +kernel)
def n1110 : Dead 0xd681ad 0x8480a5 6 := byChildren 5 [0x68000, 0x108021, 0x420084, 0x840108, 0xd00000] [n980,n984,n989,n1009,n1012,n1018,n1039,n1042,n1052,n1062,n1063,n1079,n1081,n1082,n1083,n1084,n1085,n1087,n1093,n1098,n1099,n1101,n1104,n1105,n1107,n1108,n1109] mask93 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert93 : Certified :=
  finish 6 [0x68000, 0x108021, 0x420084, 0x840108, 0xd00000] [n995,n1023,n1060,n1110] (by unfold properWord; decide +kernel) mask93
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask94 : Masked 0x60180 0x40080 := by unfold Masked; decide +kernel
def n1111 : Dead 0x60180 0x40080 2 := byChildren 1 [0x40100, 0x60000] [] mask94 (by decide +kernel)
def n1112 : Dead 0x60180 0x40080 2 := byChildren 1 [0x180, 0x20080] [] mask94 (by decide +kernel)
def n1113 : Dead 0x60180 0x40080 3 := byChildren 2 [0x20080, 0x60000] [n1111,n1112] mask94 (by decide +kernel)
def n1114 : Dead 0x60180 0x40080 2 := byChildren 1 [0x20080, 0x60000] [] mask94 (by decide +kernel)
def n1115 : Dead 0x60180 0x40080 2 := byChildren 1 [0x180, 0x40100] [] mask94 (by decide +kernel)
def n1116 : Dead 0x60180 0x40080 3 := byChildren 2 [0x40100, 0x60000] [n1114,n1115] mask94 (by decide +kernel)
def n1117 : Dead 0x60180 0x40080 3 := byChildren 2 [0x20080, 0x40100, 0x60000] [] mask94 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert94 : Certified :=
  finish 3 [0x20080, 0x40100, 0x60000] [n1113,n1116,n1117] (by unfold properWord; decide +kernel) mask94
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask95 : Masked 0x6000c 0x40004 := by unfold Masked; decide +kernel
def n1118 : Dead 0x6000c 0x40004 2 := byChildren 1 [0x40008, 0x60000] [] mask95 (by decide +kernel)
def n1119 : Dead 0x6000c 0x40004 2 := byChildren 1 [0xc, 0x20004] [] mask95 (by decide +kernel)
def n1120 : Dead 0x6000c 0x40004 3 := byChildren 2 [0x20004, 0x60000] [n1118,n1119] mask95 (by decide +kernel)
def n1121 : Dead 0x6000c 0x40004 2 := byChildren 1 [0x20004, 0x60000] [] mask95 (by decide +kernel)
def n1122 : Dead 0x6000c 0x40004 2 := byChildren 1 [0xc, 0x40008] [] mask95 (by decide +kernel)
def n1123 : Dead 0x6000c 0x40004 3 := byChildren 2 [0x40008, 0x60000] [n1121,n1122] mask95 (by decide +kernel)
def n1124 : Dead 0x6000c 0x40004 3 := byChildren 2 [0x20004, 0x40008, 0x60000] [] mask95 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert95 : Certified :=
  finish 3 [0x20004, 0x40008, 0x60000] [n1120,n1123,n1124] (by unfold properWord; decide +kernel) mask95
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask96 : Masked 0x902400 0x800400 := by unfold Masked; decide +kernel
def n1125 : Dead 0x902400 0x800400 2 := byChildren 1 [0x100400, 0x900000] [] mask96 (by decide +kernel)
def n1126 : Dead 0x902400 0x800400 2 := byChildren 1 [0x2400, 0x802000] [] mask96 (by decide +kernel)
def n1127 : Dead 0x902400 0x800400 3 := byChildren 2 [0x2400, 0x100400] [n1125,n1126] mask96 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert96 : Certified :=
  finish 3 [0x2400, 0x100400] [n1127] (by unfold properWord; decide +kernel) mask96
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask97 : Masked 0x318000 0x208000 := by unfold Masked; decide +kernel
def n1128 : Dead 0x318000 0x208000 2 := byChildren 1 [0x108000, 0x300000] [] mask97 (by decide +kernel)
def n1129 : Dead 0x318000 0x208000 2 := byChildren 1 [0x18000, 0x210000] [] mask97 (by decide +kernel)
def n1130 : Dead 0x318000 0x208000 3 := byChildren 2 [0x18000, 0x108000] [n1128,n1129] mask97 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert97 : Certified :=
  finish 3 [0x18000, 0x108000] [n1130] (by unfold properWord; decide +kernel) mask97
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask98 : Masked 0x318000 0x208000 := by unfold Masked; decide +kernel
def n1131 : Dead 0x318000 0x208000 2 := byChildren 1 [0x210000, 0x300000] [] mask98 (by decide +kernel)
def n1132 : Dead 0x318000 0x208000 2 := byChildren 1 [0x18000, 0x108000] [] mask98 (by decide +kernel)
def n1133 : Dead 0x318000 0x208000 3 := byChildren 2 [0x18000, 0x210000] [n1131,n1132] mask98 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert98 : Certified :=
  finish 3 [0x18000, 0x210000] [n1133] (by unfold properWord; decide +kernel) mask98
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask99 : Masked 0xb5ac00 0xa48c00 := by unfold Masked; decide +kernel
def n1134 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x2c00, 0x58000, 0x108400, 0x210800] cert96 (by decide +kernel)
def n1135 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x2c00, 0x58000, 0x108400, 0x842000] cert97 (by decide +kernel)
def n1136 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x2c00, 0x58000, 0x210800, 0x842000] cert98 (by decide +kernel)
def n1137 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x108400, 0x212c00, 0x85a000] [] mask99 (by decide +kernel)
def n1138 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x58000, 0x108400, 0x212c00, 0x842000] [n1137] mask99 (by decide +kernel)
def n1139 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x2c00, 0x108400, 0x210800, 0x85a000] [n1137] mask99 (by decide +kernel)
def n1140 : Dead 0xb5ac00 0xa48c00 5 := byChildren 4 [0x2c00, 0x58000, 0x108400, 0x210800, 0x842000] [n1138,n1139] mask99 (by decide +kernel)
def n1141 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x2c00, 0x108400, 0x210800, 0xb00000] cert39 (by decide +kernel)
def n1142 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x58000, 0x108400, 0x210800, 0xb00000] cert40 (by decide +kernel)
def n1143 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x2c00, 0x158400, 0xb10800] [] mask99 (by decide +kernel)
def n1144 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x2c00, 0x158400, 0x210800, 0xb00000] [n1143] mask99 (by decide +kernel)
def n1145 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x2c00, 0x58000, 0x108400, 0xb10800] [n1143] mask99 (by decide +kernel)
def n1146 : Dead 0xb5ac00 0xa48c00 5 := byChildren 4 [0x2c00, 0x58000, 0x108400, 0x210800, 0xb00000] [n1144,n1145] mask99 (by decide +kernel)
def n1147 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x2c00, 0x108400, 0x842000, 0xb00000] cert61 (by decide +kernel)
def n1148 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x58000, 0x108400, 0x842000, 0xb00000] cert62 (by decide +kernel)
def n1149 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x58000, 0x10ac00, 0xb42000] [] mask99 (by decide +kernel)
def n1150 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x58000, 0x10ac00, 0x842000, 0xb00000] [n1149] mask99 (by decide +kernel)
def n1151 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x2c00, 0x58000, 0x108400, 0xb42000] [n1149] mask99 (by decide +kernel)
def n1152 : Dead 0xb5ac00 0xa48c00 5 := byChildren 4 [0x2c00, 0x58000, 0x108400, 0x842000, 0xb00000] [n1150,n1151] mask99 (by decide +kernel)
def n1153 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x2c00, 0x210800, 0x842000, 0xb00000] cert75 (by decide +kernel)
def n1154 : Dead 0xb5ac00 0xa48c00 5 := byCut 5 [0x58000, 0x210800, 0x842000, 0xb00000] cert76 (by decide +kernel)
def n1155 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x212c00, 0x85a000, 0xb00000] [] mask99 (by decide +kernel)
def n1156 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x58000, 0x212c00, 0x842000, 0xb00000] [n1155] mask99 (by decide +kernel)
def n1157 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x2c00, 0x210800, 0x85a000, 0xb00000] [n1155] mask99 (by decide +kernel)
def n1158 : Dead 0xb5ac00 0xa48c00 5 := byChildren 4 [0x2c00, 0x58000, 0x210800, 0x842000, 0xb00000] [n1156,n1157] mask99 (by decide +kernel)
def n1159 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x10ac00, 0x210800, 0xb42000] [] mask99 (by decide +kernel)
def n1160 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x10ac00, 0x210800, 0x842000, 0xb00000] [n1159] mask99 (by decide +kernel)
def n1161 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x2c00, 0x108400, 0x210800, 0xb42000] [n1159] mask99 (by decide +kernel)
def n1162 : Dead 0xb5ac00 0xa48c00 5 := byChildren 4 [0x2c00, 0x108400, 0x210800, 0x842000, 0xb00000] [n1160,n1161] mask99 (by decide +kernel)
def n1163 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x158400, 0x842000, 0xb10800] [] mask99 (by decide +kernel)
def n1164 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x158400, 0x210800, 0x842000, 0xb00000] [n1163] mask99 (by decide +kernel)
def n1165 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x58000, 0x108400, 0x842000, 0xb10800] [n1163] mask99 (by decide +kernel)
def n1166 : Dead 0xb5ac00 0xa48c00 5 := byChildren 4 [0x58000, 0x108400, 0x210800, 0x842000, 0xb00000] [n1164,n1165] mask99 (by decide +kernel)
def n1167 : Dead 0xb5ac00 0xa48c00 2 := byChildren 1 [0x258800, 0x842c00, 0xb08400] [] mask99 (by decide +kernel)
def n1168 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x108400, 0x258800, 0x842c00, 0xb00000] [n1167] mask99 (by decide +kernel)
def n1169 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x58000, 0x210800, 0x842c00, 0xb08400] [n1167] mask99 (by decide +kernel)
def n1170 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x58000, 0x108400, 0x210800, 0x842c00, 0xb00000] [n1168,n1169] mask99 (by decide +kernel)
def n1171 : Dead 0xb5ac00 0xa48c00 3 := byChildren 2 [0x2c00, 0x258800, 0x842000, 0xb08400] [n1167] mask99 (by decide +kernel)
def n1172 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x2c00, 0x108400, 0x258800, 0x842000, 0xb00000] [n1168,n1171] mask99 (by decide +kernel)
def n1173 : Dead 0xb5ac00 0xa48c00 4 := byChildren 3 [0x2c00, 0x58000, 0x210800, 0x842000, 0xb08400] [n1169,n1171] mask99 (by decide +kernel)
def n1174 : Dead 0xb5ac00 0xa48c00 5 := byChildren 4 [0x2c00, 0x58000, 0x108400, 0x210800, 0x842000, 0xb00000] [n1170,n1172,n1173] mask99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert99 : Certified :=
  finish 5 [0x2c00, 0x58000, 0x108400, 0x210800, 0x842000, 0xb00000] [n1134,n1135,n1136,n1140,n1141,n1142,n1146,n1147,n1148,n1152,n1153,n1154,n1158,n1162,n1166,n1174] (by unfold properWord; decide +kernel) mask99
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem mask100 : Masked 0x1ffffff 0xa49ca5 := by unfold Masked; decide +kernel
def n1175 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108] cert0 (by decide +kernel)
def n1176 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x1084210] cert1 (by decide +kernel)
def n1177 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x842108, 0x1084210] cert2 (by decide +kernel)
def n1178 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x421084, 0x842108, 0x1084210] cert3 (by decide +kernel)
def n1179 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x210842, 0x421084, 0x842108, 0x1084210] cert4 (by decide +kernel)
def n1180 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210] cert5 (by decide +kernel)
def n1181 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0x108421, 0x210842, 0x421084, 0x842108, 0x1f00000] cert6 (by decide +kernel)
def n1182 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1f00000] cert7 (by decide +kernel)
def n1183 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1f00000] cert32 (by decide +kernel)
def n1184 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1f00000] cert33 (by decide +kernel)
def n1185 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1f00000] cert34 (by decide +kernel)
def n1186 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1f00000] cert38 (by decide +kernel)
def n1187 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0x108421, 0x210842, 0x421084, 0x1084210, 0x1f00000] cert39 (by decide +kernel)
def n1188 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0xf8000, 0x108421, 0x210842, 0x421084, 0x1084210, 0x1f00000] cert40 (by decide +kernel)
def n1189 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x1084210, 0x1f00000] cert45 (by decide +kernel)
def n1190 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x1084210, 0x1f00000] cert46 (by decide +kernel)
def n1191 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x1084210, 0x1f00000] cert47 (by decide +kernel)
def n1192 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x1084210, 0x1f00000] cert48 (by decide +kernel)
def n1193 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0x108421, 0x210842, 0x842108, 0x1084210, 0x1f00000] cert49 (by decide +kernel)
def n1194 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0xf8000, 0x108421, 0x210842, 0x842108, 0x1084210, 0x1f00000] cert50 (by decide +kernel)
def n1195 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x7c00, 0xf8000, 0x108421, 0x210842, 0x842108, 0x1084210, 0x1f00000] cert57 (by decide +kernel)
def n1196 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x842108, 0x1084210, 0x1f00000] cert58 (by decide +kernel)
def n1197 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x842108, 0x1084210, 0x1f00000] cert59 (by decide +kernel)
def n1198 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x842108, 0x1084210, 0x1f00000] cert60 (by decide +kernel)
def n1199 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0x108421, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert61 (by decide +kernel)
def n1200 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0xf8000, 0x108421, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert62 (by decide +kernel)
def n1201 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x7c00, 0xf8000, 0x108421, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert71 (by decide +kernel)
def n1202 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x7c00, 0xf8000, 0x108421, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert72 (by decide +kernel)
def n1203 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x3e0, 0x7c00, 0xf8000, 0x108421, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert73 (by decide +kernel)
def n1204 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert74 (by decide +kernel)
def n1205 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert75 (by decide +kernel)
def n1206 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0xf8000, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert76 (by decide +kernel)
def n1207 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x7c00, 0xf8000, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert80 (by decide +kernel)
def n1208 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x7c00, 0xf8000, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert81 (by decide +kernel)
def n1209 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x3e0, 0x7c00, 0xf8000, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert82 (by decide +kernel)
def n1210 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert83 (by decide +kernel)
def n1211 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert84 (by decide +kernel)
def n1212 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert85 (by decide +kernel)
def n1213 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert93 (by decide +kernel)
def n1214 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert94 (by decide +kernel)
def n1215 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert95 (by decide +kernel)
def n1216 : Dead 0x1ffffff 0xa49ca5 9 := byCut 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] cert99 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert100 : Certified :=
  finish 9 [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] [n1175,n1176,n1177,n1178,n1179,n1180,n1181,n1182,n1183,n1184,n1185,n1186,n1187,n1188,n1189,n1190,n1191,n1192,n1193,n1194,n1195,n1196,n1197,n1198,n1199,n1200,n1201,n1202,n1203,n1204,n1205,n1206,n1207,n1208,n1209,n1210,n1211,n1212,n1213,n1214,n1215,n1216] (by unfold properWord; decide +kernel) mask100
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PEqualNP.Outside.V_meta_123685__k10

open PEqualNP.Outside.V_meta_123685__k10 in
theorem PEqualNP.Outside.V_meta_123685__k10 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788005 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788005 (5 * i.val + j.val)) C →
  10 ≤ C.size)) := by
  refine ⟨⟨ubCirc, ubFan, ubReads, by decide +kernel, ubRep⟩, fun C hF _ hrep => ?_⟩
  by_contra h
  have size : C.size ≤ 9 := by omega
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 10788005
  have lower : Lower (fullMask (5 * 5)) [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000] target.toNat 10 := cert100.lower
  have bound := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) lower
  exact promiseLower raw target _ (by decide +kernel) (by decide +kernel) bound (by decide +kernel) ⟨C,hF,size,hrep⟩
