import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_113380__k11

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

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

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

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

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

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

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

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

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

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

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

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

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

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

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

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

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

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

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

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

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

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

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

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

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

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) 
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

abbrev State := Nat × List Nat × List (Nat × Nat × Nat)
abbrev Bound := Nat × List Nat × Nat × Nat

structure Record where
  state : State
  codes : Nat

def allGates (n : Nat) (test : Nat → Nat → Nat → Nat → Bool) : Bool :=
  treeBlock 0 n fun a =>
    treeBlock 0 2 (test a a 2) &&
      treeBlock (a+1) (n-(a+1)) (fun b => treeBlock 0 2 (fun op => treeBlock 0 4 (test a b op)))

theorem allGates_at {n test a b op keep}
    (h : allGates n test = true) (ha : a < n)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < n ∧ op < 2 ∧ keep < 4)) :
    test a b op keep = true := by
  have block := treeBlock_at h (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp block with ⟨single,pair⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,ho,hk⟩
  · exact treeBlock_at single (Nat.zero_le _) (by simpa using hk)
  · have found := treeBlock_at pair (i := b) (by omega) (by omega)
    have mode := treeBlock_at found (i := op) (Nat.zero_le _) (by simpa using ho)
    exact treeBlock_at mode (Nat.zero_le _) (by simpa using hk)

def follow (m g : Nat) (bounds : List Bound) (nodes : Nat → Record)
    (i code : Nat) (child : State) : Bool :=
  if 32768 ≤ code then
    let j := code-32768
    j < i && (nodes j).state.1 == child.1 && (nodes j).state.2.1 == child.2.1
  else if 16385 ≤ code then
    match bounds[code-16385]? with
    | none => false
    | some bound => m &&& bound.1 == bound.1 && dagBoundCloses g child bound
  else false

theorem followSound {m g : Nat} {bounds : List Bound} {nodes : Nat → Record}
    {i code : Nat} {child : State} (known : Known bounds)
    (prev : ∀ j < i, ¬WordViable m g (nodes j).state)
    (ok : follow m g bounds nodes i code child = true) : ¬WordViable m g child := by
  intro v
  unfold follow at ok
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    apply prev _ ok.1.1
    unfold WordViable at *
    rwa [ok.1.2,ok.2]
  · split at ok
    · cases h : bounds[code-16385]? with
      | none => simp [h] at ok
      | some b =>
        simp only [h, Bool.and_eq_true, beq_iff_eq, dagBoundClosesEq] at ok
        have no := boundClosesSound (known _ (List.mem_of_getElem? h)) ok.1 v
        exact Bool.noConfusion (ok.2.symm.trans no)
    · contradiction

def entrySlot (a b op keep : Nat) : Nat :=
  b * (4*b-2) + (if op == 2 then keep else 2+8*a+4*op+keep)

def checkGate (m g : Nat) (bounds : List Bound) (nodes : Nat → Record) (i : Nat)
    (state : State) (codes packed marks a b op keep : Nat) : Bool :=
  let (fuel, ws, _) := state
  if dagTooWide ws.length fuel (gateToken a b op keep) then true
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let out := dagGateWord m op x y
    dagForceWord ((codes >>> (16 * entrySlot a b op keep)) &&& 65535) (fun code =>
      if 0 < code && code < 16385 then
        let pair := ((code-1) >>> 7) ||| (((code-1) &&& 127) <<< 9)
        dagPackedPair m g packed marks (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1))
          out (dagSizeFloor ws.length op keep == (fuel-1)+1) [pair]
      else
        match dagDirectChild m state a b op keep x y out with
        | none => true
        | some child => follow m g bounds nodes i code child)

theorem checkGateSound {m g : Nat} {bounds : List Bound} {nodes : Nat → Record} {i : Nat}
    {s child : State} {codes a b op keep : Nat}
    (masked : Masked m g) (known : Known bounds)
    (prev : ∀ j < i, ¬WordViable m g (nodes j).state)
    (ok : checkGate m g bounds nodes i s codes (dagPackWords s.2.1) (dagLaneMarks s.2.1.length) a b op keep = true)
    (nd : s.2.1.Nodup) (hb : b < 64) (ho : op < 3) (hk : keep < 4)
    (eval : childState m (gateToken a b op keep) s = some child) : ¬WordViable m g child := by
  intro live
  have narrow : dagTooWide s.2.1.length s.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro wide
    have big := dagWideChild eval wide
    obtain ⟨nodup,k,t,cap,run⟩ := live
    have sz := (liveWordSize run).2
    rw [List.toFinset_card_of_nodup nodup] at sz
    omega
  have direct := (dagDirectChildEq (mask := m) (state := s) (a := a) hb ho hk).trans eval
  obtain ⟨fuel,ws,path⟩ := s
  simp only [checkGate, narrow, Bool.false_eq_true, ite_false, dagForceWordEq] at ok
  split at ok
  · have no := dagEarlyOpen masked live nd direct
    exact Bool.noConfusion (ok.symm.trans (no _))
  · rw [direct] at ok
    exact followSound known prev ok live

def recordOK (m g : Nat) (bounds : List Bound) (nodes : Nat → Record) (i : Nat) : Bool :=
  let r := nodes i
  let ws := r.state.2.1
  ws.length ≤ 64 && !ws.contains g &&
    dagForceWord (dagPackWords ws) (fun packed =>
      dagForceWord (dagLaneMarks ws.length) (fun marks =>
        allGates ws.length (checkGate m g bounds nodes i r.state r.codes packed marks)))

theorem recordSound {m g : Nat} {bounds : List Bound} {nodes : Nat → Record} {count : Nat}
    (masked : Masked m g) (known : Known bounds)
    (all : treeBlock 0 count (recordOK m g bounds nodes) = true) :
    ∀ i < count, ¬WordViable m g (nodes i).state := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi live
    have ok := treeBlock_at all (i := i) (Nat.zero_le _) (by simpa using hi)
    simp only [recordOK, Bool.and_eq_true, decide_eq_true_eq, dagForceWordEq,
      Bool.not_eq_true, List.contains_eq_mem] at ok
    rcases wordProgress ok.1.1 live with hit | ⟨child,⟨a,b,op,keep,ha,legal,ev⟩,next⟩
    · simpa [hit] using ok.1.2
    · have hgate := allGates_at ok.2 ha legal
      have hb : b < 64 := by rcases legal with ⟨rfl,_,_⟩ | ⟨_,_,_,_⟩ <;> omega
      have ho : op < 3 := by rcases legal with ⟨_,rfl,_⟩ | ⟨_,_,_,_⟩ <;> omega
      have hk : keep < 4 := by rcases legal with ⟨_,_,_⟩ | ⟨_,_,_,_⟩ <;> omega
      exact checkGateSound masked known (fun j hj => ih j hj (by omega)) hgate live.1 hb ho hk ev next

theorem rootLower {m g cap : Nat} {stock : List Nat} {witnesses : List (Nat × Nat × Nat)}
    (prop : properWord m g) (masked : ∀ w ∈ stock, Masked m w)
    (nd : stock.Nodup) (ok : witnesses.all (essentialB m g stock) = true)
    (covers : witnesses.map witnessWord = stock)
    (no : ¬ WordViable m g (cap, stock, [])) : Lower m stock g (cap+1) := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit prop
  have inside := essentialWordsIn ok sub live
  rw [covers] at inside
  have eq : S = stock.toFinset :=
    Finset.Subset.antisymm (fun a ha => List.mem_toFinset.mpr (sub a ha)) inside
  by_contra! small
  exact no ⟨nd,k,t,by change k ≤ cap; omega,eq ▸ live⟩

def w0 : Nat := 0x5555000000000000000000000000

def w1 : Nat := 0x5440000000000000000000000000

def w2 : Nat := 0x4444000000000000000000000000

def w3 : Nat := 0x5050000000000000000000000000

def w4 : Nat := 0x5500000000000000000000000000

def w5 : Nat := 0x330033000000000000000000000000

def w6 : Nat := 0x320020000000000000000000000000

def w7 : Nat := 0x220022000000000000000000000000

def w8 : Nat := 0x300030000000000000000000000000

def w9 : Nat := 0x330000000000000000000000000000

def w10 : Nat := 0xffff000000000000000000000000

def w11 : Nat := 0xfce0000000000000000000000000

def w12 : Nat := 0xaaaa000000000000000000000000

def w13 : Nat := 0xcccc000000000000000000000000

def w14 : Nat := 0xf0f0000000000000000000000000

def w15 : Nat := 0xff00000000000000000000000000

def w16 : Nat := 0xff00ff000000000000000000000000

def w17 : Nat := 0xfa00e0000000000000000000000000

def w18 : Nat := 0xaa00aa000000000000000000000000

def w19 : Nat := 0xcc00cc000000000000000000000000

def w20 : Nat := 0xf000f0000000000000000000000000

def w21 : Nat := 0xff0000000000000000000000000000

def w22 : Nat := 0x33333333000000000000000000000000

def w23 : Nat := 0x32323020000000000000000000000000

def w24 : Nat := 0x22222222000000000000000000000000

def w25 : Nat := 0x30303030000000000000000000000000

def w26 : Nat := 0x33003300000000000000000000000000

def w27 : Nat := 0x33330000000000000000000000000000

def w28 : Nat := 0x55555555000000000000000000000000

def w29 : Nat := 0x54505440000000000000000000000000

def w30 : Nat := 0x44444444000000000000000000000000

def w31 : Nat := 0x50505050000000000000000000000000

def w32 : Nat := 0x55005500000000000000000000000000

def w33 : Nat := 0x55550000000000000000000000000000

def w34 : Nat := 0xf000f000f000f000000000000000000

def w35 : Nat := 0xe000c000e0000000000000000000000

def w36 : Nat := 0xa000a000a000a000000000000000000

def w37 : Nat := 0xc000c000c000c000000000000000000

def w38 : Nat := 0xf0000000f0000000000000000000000

def w39 : Nat := 0xf000f00000000000000000000000000

def w40 : Nat := 0xcc00cc00cc00cc0000000000000000

def w41 : Nat := 0xc800c000c800000000000000000000

def w42 : Nat := 0x880088008800880000000000000000

def w43 : Nat := 0xc000c000c000c00000000000000000

def w44 : Nat := 0xcc000000cc00000000000000000000

def w45 : Nat := 0xc0c0c0c0c0c0c0c0000000000000000

def w46 : Nat := 0xc080c000c0800000000000000000000

def w47 : Nat := 0x8080808080808080000000000000000

def w48 : Nat := 0xc0c00000c0c00000000000000000000

def w49 : Nat := 0xc0c0c0c000000000000000000000000

def w50 : Nat := 0x33330000000000003333000000000000

def w51 : Nat := 0x32320000000000003000000000000000

def w52 : Nat := 0x22220000000000002222000000000000

def w53 : Nat := 0x30300000000000003030000000000000

def w54 : Nat := 0x33000000000000003300000000000000

def w55 : Nat := 0xaaaa000000000000aaaa00000000

def w56 : Nat := 0xa8a0000000000000a80000000000

def w57 : Nat := 0x8888000000000000888800000000

def w58 : Nat := 0xa0a0000000000000a0a000000000

def w59 : Nat := 0xaa00000000000000aa0000000000

def w60 : Nat := 0x55550000000000005555000000000000

def w61 : Nat := 0x54500000000000005400000000000000

def w62 : Nat := 0x44440000000000004444000000000000

def w63 : Nat := 0x50500000000000005050000000000000

def w64 : Nat := 0x55000000000000005500000000000000

def w65 : Nat := 0x330033000000000033003300000000

def w66 : Nat := 0x220022000000000022002200000000

def w67 : Nat := 0x300030000000000030003000000000

def w68 : Nat := 0x330000000000000033000000000000

def w69 : Nat := 0x22222222000000002222222200000000

def w70 : Nat := 0x22222020000000002000200000000000

def w71 : Nat := 0x20202020000000002020202000000000

def w72 : Nat := 0x22002200000000002200220000000000

def w73 : Nat := 0xf0000000f0000000f0000000f000000

def w74 : Nat := 0xe0000000e0000000c00000000000000

def w75 : Nat := 0xa0000000a0000000a0000000a000000

def w76 : Nat := 0xc0000000c0000000c0000000c000000

def w77 : Nat := 0xf000000000000000f00000000000000

def w78 : Nat := 0xc0c00000c0c00000c0c00000c0c0000

def w79 : Nat := 0xc0800000c0800000c00000000000000

def w80 : Nat := 0x8080000080800000808000008080000

def w81 : Nat := 0xc0c0000000000000c0c000000000000

def w82 : Nat := 0x44440000444400004444000044440000

def w83 : Nat := 0x44400000444000004400000000000000

def w84 : Nat := 0x40400000404000004040000040400000

def w85 : Nat := 0x44000000440000004400000044000000

def w86 : Nat := 0x44440000444400000000000000000000

def w87 : Nat := 0x20202020202020202020202020202020

def w88 : Nat := 0x20202020202000002000200000000000

def w89 : Nat := 0x20002000200020002000200020002000

def w90 : Nat := 0x20200000202000002020000020200000

def w91 : Nat := 0x20202020202020200000000000000000

def w92 : Nat := 0x40404040404040404040404040404040

def w93 : Nat := 0x40404040404000004000400000000000

def w94 : Nat := 0x40004000400040004000400040004000

def w95 : Nat := 0x40404040000000004040404000000000

def w96 : Nat := 0x40404040404040400000000000000000

def w97 : Nat := 0x80808080808080808080808080808080

def w98 : Nat := 0x80808080808000008000800000000000

def w99 : Nat := 0x80008000800080008000800080008000

def w100 : Nat := 0x80800000808000008080000080800000

def w101 : Nat := 0x80808080000000008080808000000000

def w102 : Nat := 0x80808080808080800000000000000000

def w103 : Nat := 0xffffffff000000000000000000000000

def w104 : Nat := 0xfefafce0000000000000000000000000

def w105 : Nat := 0xaaaaaaaa000000000000000000000000

def w106 : Nat := 0xcccccccc000000000000000000000000

def w107 : Nat := 0xf0f0f0f0000000000000000000000000

def w108 : Nat := 0xff00ff00000000000000000000000000

def w109 : Nat := 0xffff0000000000000000000000000000

def w110 : Nat := 0xf0f0f0f000000000000000000000000

def w111 : Nat := 0xeeeeeeee000000000000000000000000

def w112 : Nat := 0xfafafafa000000000000000000000000

def w113 : Nat := 0xfcfcfcfc000000000000000000000000

def w114 : Nat := 0x11111111000000000000000000000000

def w115 : Nat := 0xffe0ffe0000000000000000000000000

def w116 : Nat := 0xe0e0e0e0000000000000000000000000

def w117 : Nat := 0xffffe0e0000000000000000000000000

def w118 : Nat := 0xfefefefe000000000000000000000000

def w119 : Nat := 0xffaaffaa000000000000000000000000

def w120 : Nat := 0xffff0505000000000000000000000000

def w121 : Nat := 0x5050505000000000000000000000000

def w122 : Nat := 0xfffafffa000000000000000000000000

def w123 : Nat := 0xfff0fff0000000000000000000000000

def w124 : Nat := 0xfcecfcec000000000000000000000000

def w125 : Nat := 0xf0a0f0a0000000000000000000000000

def w126 : Nat := 0xfffff0a0000000000000000000000000

def w127 : Nat := 0x550055000000000000000000000000

def w128 : Nat := 0xffffcccc000000000000000000000000

def w129 : Nat := 0xff03ff03000000000000000000000000

def w130 : Nat := 0x3030303000000000000000000000000

def w131 : Nat := 0xfffffcfc000000000000000000000000

def w132 : Nat := 0xfffff0f0000000000000000000000000

def w133 : Nat := 0xfafaeaea000000000000000000000000

def w134 : Nat := 0xf0f0c0c0000000000000000000000000

def w135 : Nat := 0xfff0ffc0000000000000000000000000

def w136 : Nat := 0x3333000000000000000000000000

def w137 : Nat := 0xafafafaf000000000000000000000000

def w138 : Nat := 0xcfcfcfcf000000000000000000000000

def w139 : Nat := 0xff0fff0f000000000000000000000000

def w140 : Nat := 0xffff0f0f000000000000000000000000

def w141 : Nat := 0xffffff00000000000000000000000000

def w142 : Nat := 0xcccfcccf000000000000000000000000

def w143 : Nat := 0xf000f000000000000000000000000

def w144 : Nat := 0xfffffff0000000000000000000000000

def w145 : Nat := 0xaaaaafaf000000000000000000000000

def w146 : Nat := 0xf0f000000000000000000000000

def w147 : Nat := 0xfafafaaa000000000000000000000000

def w148 : Nat := 0xf0f0f000000000000000000000000000

def w149 : Nat := 0xfcfcfccc000000000000000000000000

def w150 : Nat := 0xff000000000000000000000000

def w151 : Nat := 0xcccccccccccccccc0000000000000000

def w152 : Nat := 0xccc8ccc0ccc800000000000000000000

def w153 : Nat := 0x88888888888888880000000000000000

def w154 : Nat := 0xc0c0c0c0c0c0c0c00000000000000000

def w155 : Nat := 0xcc00cc00cc00cc000000000000000000

def w156 : Nat := 0xcccc0000cccc00000000000000000000

def w157 : Nat := 0x55555555555555550000000000000000

def w158 : Nat := 0x54505440545000000000000000000000

def w159 : Nat := 0x44444444444444440000000000000000

def w160 : Nat := 0x50505050505050500000000000000000

def w161 : Nat := 0x55005500550055000000000000000000

def w162 : Nat := 0x55550000555500000000000000000000

def w163 : Nat := 0xffff000000000000ffff000000000000

def w164 : Nat := 0xfefa000000000000fc00000000000000

def w165 : Nat := 0xaaaa000000000000aaaa000000000000

def w166 : Nat := 0xcccc000000000000cccc000000000000

def w167 : Nat := 0xf0f0000000000000f0f0000000000000

def w168 : Nat := 0xff00000000000000ff00000000000000

def w169 : Nat := 0x33333333000000003333333300000000

def w170 : Nat := 0x32323020000000003000300000000000

def w171 : Nat := 0x30303030000000003030303000000000

def w172 : Nat := 0x33003300000000003300330000000000

def w173 : Nat := 0x11111111000000001111111100000000

def w174 : Nat := 0x3030303000000000303030300000000

def w175 : Nat := 0x33033303000000003303330300000000

def w176 : Nat := 0x3333000000000000333300000000

def w177 : Nat := 0x55555555000000005555555500000000

def w178 : Nat := 0x54505440000000005400540000000000

def w179 : Nat := 0x44444444000000004444444400000000

def w180 : Nat := 0x50505050000000005050505000000000

def w181 : Nat := 0x55005500000000005500550000000000

def w182 : Nat := 0xaaaaaaaa00000000aaaaaaaa00000000

def w183 : Nat := 0xaaaaa8a000000000a800a80000000000

def w184 : Nat := 0x88888888000000008888888800000000

def w185 : Nat := 0xa0a0a0a000000000a0a0a0a000000000

def w186 : Nat := 0xaa00aa0000000000aa00aa0000000000

def w187 : Nat := 0xff000000ff000000ff000000ff000000

def w188 : Nat := 0xfe000000fe000000fc00000000000000

def w189 : Nat := 0xaa000000aa000000aa000000aa000000

def w190 : Nat := 0xcc000000cc000000cc000000cc000000

def w191 : Nat := 0xf0000000f0000000f0000000f0000000

def w192 : Nat := 0xff000000ff0000000000000000000000

def w193 : Nat := 0xf0f00000f0f00000f0f00000f0f0000

def w194 : Nat := 0xe0a00000e0a00000c00000000000000

def w195 : Nat := 0xa0a00000a0a00000a0a00000a0a0000

def w196 : Nat := 0xf0f0000000000000f0f000000000000

def w197 : Nat := 0xf0f00000f0f00000000000000000000

def w198 : Nat := 0xcccc0000cccc0000cccc0000cccc0000

def w199 : Nat := 0xccc80000ccc80000cc00000000000000

def w200 : Nat := 0x88880000888800008888000088880000

def w201 : Nat := 0xc0c00000c0c00000c0c00000c0c00000

def w202 : Nat := 0x5555000055550000555500005555

def w203 : Nat := 0x5440000000000000540000000000

def w204 : Nat := 0x4444000044440000444400004444

def w205 : Nat := 0x5050000050500000505000005050

def w206 : Nat := 0x5500000055000000550000005500

def w207 : Nat := 0x5555000000000000555500000000

def w208 : Nat := 0x5555000055550000000000000000

def w209 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa

def w210 : Nat := 0x8888000088880000888800008888

def w211 : Nat := 0xa0a00000a0a00000a0a00000a0a0

def w212 : Nat := 0xaa000000aa000000aa000000aa00

def w213 : Nat := 0xaaaa0000aaaa0000000000000000

def w214 : Nat := 0x55550000555500005555000055550000

def w215 : Nat := 0x54500000545000005400000000000000

def w216 : Nat := 0x50500000505000005050000050500000

def w217 : Nat := 0x55000000550000005500000055000000

def w218 : Nat := 0xf000f000f000f000f000f000f000f00

def w219 : Nat := 0xe000c000e0000000c000c0000000000

def w220 : Nat := 0xa000a000a000a000a000a000a000a00

def w221 : Nat := 0xc000c000c000c000c000c000c000c00

def w222 : Nat := 0xf000f00000000000f000f0000000000

def w223 : Nat := 0x330033003300330033003300330033

def w224 : Nat := 0x320020003200000000000000000000

def w225 : Nat := 0x220022002200220022002200220022

def w226 : Nat := 0x300030003000300030003000300030

def w227 : Nat := 0x330000003300000033000000330000

def w228 : Nat := 0x330033003300330000000000000000

def w229 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc

def w230 : Nat := 0x880088008800880088008800880088

def w231 : Nat := 0xc000c000c000c000c000c000c000c0

def w232 : Nat := 0xcc000000cc000000cc000000cc0000

def w233 : Nat := 0xcc00cc0000000000cc00cc00000000

def w234 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c

def w235 : Nat := 0xc080c000c0800000c000c0000000000

def w236 : Nat := 0x8080808080808080808080808080808

def w237 : Nat := 0xc0c0c0c000000000c0c0c0c00000000

def w238 : Nat := 0x50505050505050505050505050505050

def w239 : Nat := 0x50505040505000005000500000000000

def w240 : Nat := 0x50005000500050005000500050005000

def w241 : Nat := 0x22222222222222222222222222222222

def w242 : Nat := 0x22222020222200002000200000000000

def w243 : Nat := 0x22002200220022002200220022002200

def w244 : Nat := 0x22220000222200002222000022220000

def w245 : Nat := 0x22222222222222220000000000000000

def w246 : Nat := 0x44444444444444444444444444444444

def w247 : Nat := 0x44404440444000004400440000000000

def w248 : Nat := 0x44004400440044004400440044004400

def w249 : Nat := 0x88888888888888888888888888888888

def w250 : Nat := 0x88888880888800008800880000000000

def w251 : Nat := 0x88008800880088008800880088008800

def w252 : Nat := 0xffffffffffffffff0000000000000000

def w253 : Nat := 0xfefafce0fefa00000000000000000000

def w254 : Nat := 0xaaaaaaaaaaaaaaaa0000000000000000

def w255 : Nat := 0xf0f0f0f0f0f0f0f00000000000000000

def w256 : Nat := 0xff00ff00ff00ff000000000000000000

def w257 : Nat := 0xffff0000ffff00000000000000000000

def w258 : Nat := 0xffffffff00000000ffffffff00000000

def w259 : Nat := 0xfefafce000000000fc00fc0000000000

def w260 : Nat := 0xcccccccc00000000cccccccc00000000

def w261 : Nat := 0xf0f0f0f000000000f0f0f0f000000000

def w262 : Nat := 0xff00ff0000000000ff00ff0000000000

def w263 : Nat := 0xffff0000ffff0000ffff0000ffff

def w264 : Nat := 0xfce0000000000000fc0000000000

def w265 : Nat := 0xcccc0000cccc0000cccc0000cccc

def w266 : Nat := 0xf0f00000f0f00000f0f00000f0f0

def w267 : Nat := 0xff000000ff000000ff000000ff00

def w268 : Nat := 0xffff000000000000ffff00000000

def w269 : Nat := 0xffff0000ffff0000000000000000

def w270 : Nat := 0xffff0000ffff0000ffff0000ffff0000

def w271 : Nat := 0xfefa0000fefa0000fc00000000000000

def w272 : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa0000

def w273 : Nat := 0xf0f00000f0f00000f0f00000f0f00000

def w274 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff

def w275 : Nat := 0xfa00e000fa00000000000000000000

def w276 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa

def w277 : Nat := 0xf000f000f000f000f000f000f000f0

def w278 : Nat := 0xff000000ff000000ff000000ff0000

def w279 : Nat := 0xff00ff0000000000ff00ff00000000

def w280 : Nat := 0xff00ff00ff00ff0000000000000000

def w281 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00

def w282 : Nat := 0xfe00fc00fe000000fc00fc0000000000

def w283 : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa00

def w284 : Nat := 0xcc00cc00cc00cc00cc00cc00cc00cc00

def w285 : Nat := 0xf000f000f000f000f000f000f000f000

def w286 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f

def w287 : Nat := 0xe0a0c000e0a00000c000c0000000000

def w288 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a

def w289 : Nat := 0xf0f0f0f000000000f0f0f0f00000000

def w290 : Nat := 0xf0f0f0f0f0f0f0f0000000000000000

def w291 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0

def w292 : Nat := 0xf0f0f0e0f0f00000f000f00000000000

def w293 : Nat := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0

def w294 : Nat := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0

def w295 : Nat := 0x33333333333333333333333333333333

def w296 : Nat := 0x32323020323200003000300000000000

def w297 : Nat := 0x30303030303030303030303030303030

def w298 : Nat := 0x33003300330033003300330033003300

def w299 : Nat := 0x33330000333300003333000033330000

def w300 : Nat := 0x33333333333333330000000000000000

def w301 : Nat := 0xcccccccccccccccccccccccccccccccc

def w302 : Nat := 0xccc8ccc0ccc80000cc00cc0000000000

def w303 : Nat := 0x55555555555555555555555555555555

def w304 : Nat := 0x54505440545000005400540000000000

def w305 : Nat := 0x55005500550055005500550055005500

def w306 : Nat := 0x11111111111111111111111111111111

def w307 : Nat := 0x5050505050505050505050505050505

def w308 : Nat := 0x550055005500550055005500550055

def w309 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

def w310 : Nat := 0xaaaaa8a0aaaa0000a800a80000000000

def w311 : Nat := 0xffffffffffffffffffffffffffffffff

def w312 : Nat := 0xfefafce0fefa0000fc00fc0000000000

def w313 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc00

def w314 : Nat := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc

def w315 : Nat := 0xfcfcfcfc00000000fcfcfcfc00000000

def w316 : Nat := 0xffccffccffccffccffccffccffccffcc

def w317 : Nat := 0xffffccccffffccccffffccccffffcccc

def w318 : Nat := 0xfcccfcccfcccfcccfcccfcccfcccfccc

def w319 : Nat := 0xfff0fff000000000fff0fff000000000

def w320 : Nat := 0xfff0fff0fff0fff0fff0fff0fff0fff0

def w321 : Nat := 0xfffff0f0fffff0f00000000000000000

def w322 : Nat := 0xfffff0f0fffff0f0fffff0f0fffff0f0

def w323 : Nat := 0xffffff00ffffff00ffffff00ffffff00

def w324 : Nat := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0

def w325 : Nat := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee

def w326 : Nat := 0xfafafafafafafafafafafafafafafafa

def w327 : Nat := 0xfafafa00fafafa00fafafa00fafafa00

def w328 : Nat := 0xffaaffaaffaaffaaffaaffaaffaaffaa

def w329 : Nat := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0

def w330 : Nat := 0xffffaaaaffffaaaaffffaaaaffffaaaa

def w331 : Nat := 0xfafaaaaafafaaaaafafaaaaafafaaaaa

def w332 : Nat := 0x3030303ffffffff03030303ffffffff

def w333 : Nat := 0xfffcfffcff00ff00fffcfffcff00ff00

def w334 : Nat := 0xfcfc000000000000fcfc000000000000

def w335 : Nat := 0xfc00fc00fc00fc00fc00fc00fc00fc

def w336 : Nat := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0

def w337 : Nat := 0xafafafafafafafafafafafafafafafaf

def w338 : Nat := 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf

def w339 : Nat := 0xff0fff0fff0fff0fff0fff0fff0fff0f

def w340 : Nat := 0xffff0f0fffff0f0fffff0f0fffff0f0f

def w341 : Nat := 0xfaaafaaafaaafaaafaaafaaafaaafaaa

def w342 : Nat := 0xfcfcccccfcfcccccfcfcccccfcfccccc

def w343 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0

def w344 : Nat := 0xf000f000f000f000f000f000f000f

def w345 : Nat := 0xf000fffffffff000f000fffffffff

def w346 : Nat := 0xfff0000000000000fff0000000000000

def w347 : Nat := 0xfff0ff00fff0ff00fff0ff00fff0ff00

def w348 : Nat := 0xaaaaa0a0aaaaa0a00000000000000000

def w349 : Nat := 0xff00f000ff00f0000000000000000000

def w350 : Nat := 0xf0f00000f0fffffffffffffffff

def w351 : Nat := 0xccffccccccffccccccffccccccffcccc

def w352 : Nat := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0

def w353 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000

def base278 : List Nat := [w2, w3, w4]

def evidence278 : List (Nat × Nat × Nat) := [(w2, 102, 100), (w3, 102, 98), (w4, 106, 98)]

def cuts278 : List Bound := []

theorem known278 : Known cuts278 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n278x0 : Record := ⟨(3, [w2, w3, w4], []), 0x36693665366500003363356333630000356935633563000033653665336500003563000033653363336300003569366935690000336300003365⟩

def nodes278 (_ : Nat) : Record := n278x0

def test278 := recordOK w0 w1 cuts278 nodes278

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert278x0 : treeBlock 0 1 test278 = true := by decide +kernel

theorem lower278 : Lower w0 base278 w1 4 := by
  apply rootLower (cap := 3) (witnesses := evidence278) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes278) (by unfold Masked; decide +kernel) known278 cert278x0 0 (by decide)

def fact278 : Bound := (w0, base278, 4, w1)

def base287 : List Nat := [w7, w8, w9]

def evidence287 : List (Nat × Nat × Nat) := [(w7, 101, 100), (w8, 101, 97), (w9, 113, 97)]

def cuts287 : List Bound := []

theorem known287 : Known cuts287 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n287x0 : Record := ⟨(3, [w7, w8, w9], []), 0x3a713a653a65000032e238e232e2000038f138e238e2000032e53a6532e5000038e2000032e532e232e2000038f13a7138f1000032e2000032e5⟩

def nodes287 (_ : Nat) : Record := n287x0

def test287 := recordOK w5 w6 cuts287 nodes287

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert287x0 : treeBlock 0 1 test287 = true := by decide +kernel

theorem lower287 : Lower w5 base287 w6 4 := by
  apply rootLower (cap := 3) (witnesses := evidence287) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes287) (by unfold Masked; decide +kernel) known287 cert287x0 0 (by decide)

def fact287 : Bound := (w5, base287, 4, w6)

def base412 : List Nat := [w12, w13, w14, w15]

def evidence412 : List (Nat × Nat × Nat) := [(w12, 101, 100), (w13, 102, 100), (w14, 101, 97), (w15, 106, 98)]

theorem lower412 : Lower w10 base412 w11 5 := by
  exact essentialLift (cut := w0) (witnesses := evidence412) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower278 (by decide +kernel)

def fact412 : Bound := (w10, base412, 5, w11)

def base415 : List Nat := [w18, w19, w20, w21]

def evidence415 : List (Nat × Nat × Nat) := [(w18, 101, 100), (w19, 102, 100), (w20, 101, 97), (w21, 113, 97)]

theorem lower415 : Lower w16 base415 w17 5 := by
  exact essentialLift (cut := w5) (witnesses := evidence415) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower287 (by decide +kernel)

def fact415 : Bound := (w16, base415, 5, w17)

def base421 : List Nat := [w24, w25, w26, w27]

def evidence421 : List (Nat × Nat × Nat) := [(w24, 101, 100), (w25, 101, 97), (w26, 108, 100), (w27, 113, 97)]

theorem lower421 : Lower w22 base421 w23 5 := by
  exact essentialLift (cut := w5) (witnesses := evidence421) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower287 (by decide +kernel)

def fact421 : Bound := (w22, base421, 5, w23)

def base424 : List Nat := [w30, w31, w32, w33]

def evidence424 : List (Nat × Nat × Nat) := [(w30, 102, 100), (w31, 102, 98), (w32, 106, 98), (w33, 116, 100)]

theorem lower424 : Lower w28 base424 w29 5 := by
  exact essentialLift (cut := w0) (witnesses := evidence424) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower278 (by decide +kernel)

def fact424 : Bound := (w28, base424, 5, w29)

def base436 : List Nat := [w36, w37, w38, w39]

def evidence436 : List (Nat × Nat × Nat) := [(w36, 89, 88), (w37, 90, 88), (w38, 89, 73), (w39, 106, 74)]

def cuts436 : List Bound := []

theorem known436 : Known cuts436 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n436x0 : Record := ⟨(3, [w36, w37, w38, w39], []), 0x2cea0000000000002cca0000000000002d790000000000002d590000000000002cf90000000000002cd9000000000000000000002ccc0000000000002cca0000000000002cca0000000000002d4b00000000000000000000356a0000000000002cd90000000000000000⟩

def nodes436 (_ : Nat) : Record := n436x0

def test436 := recordOK w34 w35 cuts436 nodes436

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert436x0 : treeBlock 0 1 test436 = true := by decide +kernel

theorem lower436 : Lower w34 base436 w35 4 := by
  apply rootLower (cap := 3) (witnesses := evidence436) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes436) (by unfold Masked; decide +kernel) known436 cert436x0 0 (by decide)

def fact436 : Bound := (w34, base436, 4, w35)

def base438 : List Nat := [w42, w43, w44, w19]

def evidence438 : List (Nat × Nat × Nat) := [(w42, 83, 82), (w43, 86, 82), (w44, 83, 67), (w19, 102, 70)]

def cuts438 : List Bound := []

theorem known438 : Known cuts438 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n438x0 : Record := ⟨(3, [w42, w43, w44, w19], []), 0x29e400000000000029c40000000000002b730000000000002b5300000000000029f300000000000029d30000000000000000000029c800000000000029c400000000000029c40000000000002b4700000000000000000000336400000000000029d30000000000000000⟩

def nodes438 (_ : Nat) : Record := n438x0

def test438 := recordOK w40 w41 cuts438 nodes438

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert438x0 : treeBlock 0 1 test438 = true := by decide +kernel

theorem lower438 : Lower w40 base438 w41 4 := by
  apply rootLower (cap := 3) (witnesses := evidence438) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes438) (by unfold Masked; decide +kernel) known438 cert438x0 0 (by decide)

def fact438 : Bound := (w40, base438, 4, w41)

def base443 : List Nat := [w47, w37, w48, w49]

def evidence443 : List (Nat × Nat × Nat) := [(w47, 83, 82), (w37, 90, 82), (w48, 83, 67), (w49, 106, 74)]

def cuts443 : List Bound := []

theorem known443 : Known cuts443 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n443x0 : Record := ⟨(3, [w47, w37, w48, w49], []), 0x29e400000000000029c40000000000002d730000000000002d5300000000000029f300000000000029d30000000000000000000029cc00000000000029c400000000000029c40000000000002d4b00000000000000000000356400000000000029d30000000000000000⟩

def nodes443 (_ : Nat) : Record := n443x0

def test443 := recordOK w45 w46 cuts443 nodes443

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert443x0 : treeBlock 0 1 test443 = true := by decide +kernel

theorem lower443 : Lower w45 base443 w46 4 := by
  apply rootLower (cap := 3) (witnesses := evidence443) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes443) (by unfold Masked; decide +kernel) known443 cert443x0 0 (by decide)

def fact443 : Bound := (w45, base443, 4, w46)

def base459 : List Nat := [w52, w53, w54, w27]

def evidence459 : List (Nat × Nat × Nat) := [(w52, 113, 112), (w53, 60, 56), (w54, 60, 52), (w27, 113, 49)]

def cuts459 : List Bound := []

theorem known459 : Known cuts459 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n459x0 : Record := ⟨(3, [w52, w53, w54, w27], []), 0x38ba0000000000001e350000000000001e790000000000001e3900000000000038b20000000000003a35000000000000000000001e350000000000003a710000000000001e360000000000001e35000000000000000000001e3a0000000000001e390000000000000000⟩

def nodes459 (_ : Nat) : Record := n459x0

def test459 := recordOK w50 w51 cuts459 nodes459

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert459x0 : treeBlock 0 1 test459 = true := by decide +kernel

theorem lower459 : Lower w50 base459 w51 4 := by
  apply rootLower (cap := 3) (witnesses := evidence459) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes459) (by unfold Masked; decide +kernel) known459 cert459x0 0 (by decide)

def fact459 : Bound := (w50, base459, 4, w51)

def base463 : List Nat := [w57, w58, w59, w12]

def evidence463 : List (Nat × Nat × Nat) := [(w57, 43, 41), (w58, 45, 41), (w59, 43, 35), (w12, 101, 37)]

def cuts463 : List Bound := []

theorem known463 : Known cuts463 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n463x0 : Record := ⟨(3, [w57, w58, w59, w12], []), 0x15e400000000000015a400000000000016ea00000000000016aa00000000000015ea00000000000015aa0000000000000000000015a800000000000015a400000000000015a400000000000016a60000000000000000000032e400000000000015aa0000000000000000⟩

def nodes463 (_ : Nat) : Record := n463x0

def test463 := recordOK w55 w56 cuts463 nodes463

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert463x0 : treeBlock 0 1 test463 = true := by decide +kernel

theorem lower463 : Lower w55 base463 w56 4 := by
  apply rootLower (cap := 3) (witnesses := evidence463) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes463) (by unfold Masked; decide +kernel) known463 cert463x0 0 (by decide)

def fact463 : Bound := (w55, base463, 4, w56)

def base464 : List Nat := [w62, w63, w64, w33]

def evidence464 : List (Nat × Nat × Nat) := [(w62, 58, 56), (w63, 60, 56), (w64, 58, 50), (w33, 116, 52)]

def cuts464 : List Bound := []

theorem known464 : Known cuts464 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n464x0 : Record := ⟨(3, [w62, w63, w64, w33], []), 0x1d730000000000001d330000000000001e790000000000001e390000000000001d790000000000001d39000000000000000000001d370000000000001d330000000000001d330000000000001e35000000000000000000003a730000000000001d390000000000000000⟩

def nodes464 (_ : Nat) : Record := n464x0

def test464 := recordOK w60 w61 cuts464 nodes464

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert464x0 : treeBlock 0 1 test464 = true := by decide +kernel

theorem lower464 : Lower w60 base464 w61 4 := by
  apply rootLower (cap := 3) (witnesses := evidence464) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes464) (by unfold Masked; decide +kernel) known464 cert464x0 0 (by decide)

def fact464 : Bound := (w60, base464, 4, w61)

def base472 : List Nat := [w66, w67, w68, w5]

def evidence472 : List (Nat × Nat × Nat) := [(w66, 101, 100), (w67, 101, 97), (w68, 113, 97), (w5, 101, 37)]

theorem lower472 : Lower w65 base472 w6 5 := by
  exact essentialLift (cut := w5) (witnesses := evidence472) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower287 (by decide +kernel)

def fact472 : Bound := (w65, base472, 5, w6)

def base486 : List Nat := [w71, w72, w52, w24]

def evidence486 : List (Nat × Nat × Nat) := [(w71, 45, 41), (w72, 45, 37), (w52, 113, 97), (w24, 101, 37)]

def cuts486 : List Bound := []

theorem known486 : Known cuts486 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n486x0 : Record := ⟨(3, [w71, w72, w52, w24], []), 0x32b600000000000032a600000000000038ba00000000000016a600000000000016ea00000000000016aa0000000000000000000016b600000000000016a600000000000016ba00000000000016aa0000000000000000000016a600000000000032e20000000000000000⟩

def nodes486 (_ : Nat) : Record := n486x0

def test486 := recordOK w69 w70 cuts486 nodes486

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert486x0 : treeBlock 0 1 test486 = true := by decide +kernel

theorem lower486 : Lower w69 base486 w70 4 := by
  apply rootLower (cap := 3) (witnesses := evidence486) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes486) (by unfold Masked; decide +kernel) known486 cert486x0 0 (by decide)

def fact486 : Bound := (w69, base486, 4, w70)

def base489 : List Nat := [w75, w76, w77, w38]

def evidence489 : List (Nat × Nat × Nat) := [(w75, 89, 88), (w76, 58, 56), (w77, 58, 26), (w38, 89, 25)]

def cuts489 : List Bound := []

theorem known489 : Known cuts489 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n489x0 : Record := ⟨(3, [w75, w76, w77, w38], []), 0x2cba0000000000001d1b0000000000001d790000000000001d390000000000002c9a0000000000002d1b000000000000000000001d1b0000000000002d590000000000001d1c0000000000001d1b000000000000000000001d3a0000000000001d390000000000000000⟩

def nodes489 (_ : Nat) : Record := n489x0

def test489 := recordOK w73 w74 cuts489 nodes489

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert489x0 : treeBlock 0 1 test489 = true := by decide +kernel

theorem lower489 : Lower w73 base489 w74 4 := by
  apply rootLower (cap := 3) (witnesses := evidence489) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes489) (by unfold Masked; decide +kernel) known489 cert489x0 0 (by decide)

def fact489 : Bound := (w73, base489, 4, w74)

def base496 : List Nat := [w80, w76, w81, w48]

def evidence496 : List (Nat × Nat × Nat) := [(w80, 83, 82), (w76, 58, 50), (w81, 58, 26), (w48, 83, 19)]

def cuts496 : List Bound := []

theorem known496 : Known cuts496 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n496x0 : Record := ⟨(3, [w80, w76, w81, w48], []), 0x29b40000000000001d1b0000000000001d730000000000001d3300000000000029940000000000002d1b000000000000000000001d1b0000000000002d530000000000001d1c0000000000001d1b000000000000000000001d340000000000001d330000000000000000⟩

def nodes496 (_ : Nat) : Record := n496x0

def test496 := recordOK w78 w79 cuts496 nodes496

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert496x0 : treeBlock 0 1 test496 = true := by decide +kernel

theorem lower496 : Lower w78 base496 w79 4 := by
  apply rootLower (cap := 3) (witnesses := evidence496) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes496) (by unfold Masked; decide +kernel) known496 cert496x0 0 (by decide)

def fact496 : Bound := (w78, base496, 4, w79)

def base505 : List Nat := [w84, w85, w62, w86]

def evidence505 : List (Nat × Nat × Nat) := [(w84, 86, 82), (w85, 58, 50), (w62, 58, 26), (w86, 86, 22)]

def cuts505 : List Bound := []

theorem known505 : Known cuts505 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n505x0 : Record := ⟨(3, [w84, w85, w62, w86], []), 0x2b370000000000001d1b0000000000001d730000000000001d330000000000002b170000000000002d1b000000000000000000001d1b0000000000002d530000000000001d1f0000000000001d1b000000000000000000001d370000000000001d330000000000000000⟩

def nodes505 (_ : Nat) : Record := n505x0

def test505 := recordOK w82 w83 cuts505 nodes505

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert505x0 : treeBlock 0 1 test505 = true := by decide +kernel

theorem lower505 : Lower w82 base505 w83 4 := by
  apply rootLower (cap := 3) (witnesses := evidence505) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes505) (by unfold Masked; decide +kernel) known505 cert505x0 0 (by decide)

def fact505 : Bound := (w82, base505, 4, w83)

def base518 : List Nat := [w89, w90, w71, w91]

def evidence518 : List (Nat × Nat × Nat) := [(w89, 45, 37), (w90, 85, 69), (w71, 45, 13), (w91, 85, 21)]

def cuts518 : List Bound := []

theorem known518 : Known cuts518 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n518x0 : Record := ⟨(3, [w89, w90, w71, w91], []), 0x16ce000000000000168e0000000000002a9600000000000032a60000000000002a9e00000000000016a600000000000000000000169e000000000000168e000000000000168e00000000000032c60000000000000000000016b600000000000016a60000000000000000⟩

def nodes518 (_ : Nat) : Record := n518x0

def test518 := recordOK w87 w88 cuts518 nodes518

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert518x0 : treeBlock 0 1 test518 = true := by decide +kernel

theorem lower518 : Lower w87 base518 w88 4 := by
  apply rootLower (cap := 3) (witnesses := evidence518) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes518) (by unfold Masked; decide +kernel) known518 cert518x0 0 (by decide)

def fact518 : Bound := (w87, base518, 4, w88)

def base519 : List Nat := [w94, w84, w95, w96]

def evidence519 : List (Nat × Nat × Nat) := [(w94, 46, 38), (w84, 86, 70), (w95, 46, 14), (w96, 86, 22)]

def cuts519 : List Bound := []

theorem known519 : Known cuts519 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n519x0 : Record := ⟨(3, [w94, w84, w95, w96], []), 0x174f000000000000170f0000000000002b1700000000000033270000000000002b1f000000000000172700000000000000000000171f000000000000170f000000000000170f000000000000334700000000000000000000173700000000000017270000000000000000⟩

def nodes519 (_ : Nat) : Record := n519x0

def test519 := recordOK w92 w93 cuts519 nodes519

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert519x0 : treeBlock 0 1 test519 = true := by decide +kernel

theorem lower519 : Lower w92 base519 w93 4 := by
  apply rootLower (cap := 3) (witnesses := evidence519) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes519) (by unfold Masked; decide +kernel) known519 cert519x0 0 (by decide)

def fact519 : Bound := (w92, base519, 4, w93)

def base520 : List Nat := [w99, w100, w101, w102]

def evidence520 : List (Nat × Nat × Nat) := [(w99, 47, 39), (w100, 87, 71), (w101, 47, 15), (w102, 87, 23)]

def cuts520 : List Bound := []

theorem known520 : Known cuts520 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def n520x0 : Record := ⟨(3, [w99, w100, w101, w102], []), 0x17d000000000000017900000000000002b9800000000000033a80000000000002ba000000000000017a80000000000000000000017a00000000000001790000000000000179000000000000033c80000000000000000000017b800000000000017a80000000000000000⟩

def nodes520 (_ : Nat) : Record := n520x0

def test520 := recordOK w97 w98 cuts520 nodes520

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert520x0 : treeBlock 0 1 test520 = true := by decide +kernel

theorem lower520 : Lower w97 base520 w98 4 := by
  apply rootLower (cap := 3) (witnesses := evidence520) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes520) (by unfold Masked; decide +kernel) known520 cert520x0 0 (by decide)

def fact520 : Bound := (w97, base520, 4, w98)

def base522 : List Nat := [w105, w106, w107, w108, w109]

def evidence522 : List (Nat × Nat × Nat) := [(w105, 101, 100), (w106, 102, 100), (w107, 101, 97), (w108, 106, 98), (w109, 113, 97)]

def cuts522 : List Bound := [fact278, fact287, fact412, fact415, fact421, fact424]

theorem known522 : Known cuts522 := (extendKnown (bound := fact278) (extendKnown (bound := fact287) (extendKnown (bound := fact412) (extendKnown (bound := fact415) (extendKnown (bound := fact421) (extendKnown (bound := fact424) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) lower424) lower421) lower415) lower412) lower287) lower278)

def n522x0 : Record := ⟨(5, [w22, w28, w107, w108, w109], [(w22, w106, w106), (w28, w105, w105)]), 0x32e532e53573000032e532e53563000032e532e53373000032e132e532e2000032e532e538e1000032e532e532e5000032e532e538e2000032e532e53365000032e5000032e532e532ea000032e132e532e2000032e532e53563000032e532e532e5000032e532e53561000032e532e53365000032e5000032e532e132e1000032e532e132e1000032e532e132e2000032e532e53361000032e1000032e532e532e5000032e532e5356a00003365000032e5⟩

def n522x1 : Record := ⟨(5, [w110, w28, w106, w108, w109], [(w110, w107, w107), (w28, w105, w105)]), 0x32e132e13573000032e132e13563000032e132e13579000032e132e13365000032e132e138e1000032e132e132e5000032e132e138e2000032e132e132e2000032e1000032e132e13563000032e132e13365000032e132e13563000032e132e132e5000032e132e13563000032e132e132e2000032e1000032e132e13365000032e132e132e5000032e132e13361000032e132e132e2000032e1000032e132e13363000032e132e132e2000032e2000032e5⟩

def n522x2 : Record := ⟨(5, [w16, w28, w106, w107, w109], [(w16, w108, w108), (w28, w105, w105)]), 0x32e532e53373000032e132e532e2000032e532e53579000032e532e53365000032e532e538e1000032e532e532e5000032e532e538e2000032e532e53563000032e5000032e532e332e4000032e532e132e2000032e532e132e1000032e532e132e1000032e532e132e2000032e532e53563000032e1000032e532e53365000032e532e532e5000032e532e53365000032e532e53561000032e5000032e532e532e5000032e532e5356400003563000032e5⟩

def n522x3 : Record := ⟨(6, [w28, w106, w107, w108, w109], [(w28, w105, w105)]), 0x32e53d733cea357332e5356338e2356332e53a713a65337332e532e238e232e232e53d7939e4357932e5336538e2336532e538f13a6538e132e532e538e232e532e5400132e53669366532ea32e532e2356332e232e535693563356332e533653665336532e53cf93563356332e532e535e432e532e5800232e53365336332e432e5356932e232e232e532e5336332e132e538f132e232e132e5800132e539f33365336532e532e535ea32e532e5800040064003⟩

def n522x4 : Record := ⟨(5, [w106, w111, w107, w112, w108, w109], [(w112, w105, w107), (w111, w105, w106)]), 0x3573000000000000356300000000000038e200000000000040030000000000003a6500000000000032e200000000000038e200000000000032e500000000000038e4000000000000356a000000000000000000003564000000000000356300000000000032ea00000000000032e2000000000000356300000000000032e500000000000035630000000000003665000000000000000000000000000000000000000000000000000032e50000000000004005000000000000356a000000000000356a0000000000000000000032e2000000000000366a00000000000032e400000000000032e200000000000000000000000000000000000000000000000000000000⟩

def n522x5 : Record := ⟨(5, [w105, w111, w107, w113, w108, w109], [(w113, w106, w107), (w111, w105, w106)]), 0x3573000000000000356300000000000038e4000000000000356a000000000000337300000000000032e400000000000038e2000000000000336500000000000038e20000000000003a650000000000000000000035630000000000004004000000000000366500000000000032e40000000000003563000000000000336500000000000035640000000000003563000000000000000000000000000000000000000000000000000033650000000000004006000000000000356a000000000000356a0000000000000000000032e40000000000003a7300000000000032e4000000000000336300000000000000000000000000000000000000000000000000000000⟩

def n522x6 : Record := ⟨(5, [w114, w105, w106, w107, w108, w109], [(w114, w111, w111), (w111, w105, w106)]), 0x35730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e50000000000003a6500000000000038e20000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e5000000000000366500000000000035630000000000000000000032e400000000000032e200000000000032e20000000000003363000000000000366900000000000032e200000000000000000000356a00000000000032e5000000000000336500000000000000000000000000000000000032e500000000000000000000000000000000⟩

def n522x7 : Record := ⟨(4, [w105, w106, w107, w115, w109], [(w115, w116, w108), (w116, w111, w107), (w111, w105, w106)]), 0x35730000000000003563000000000000367900000000000032ea0000000000003579000000000000356900000000000038e20000000000003a650000000000000000000032ea00000000000035630000000000003563000000000000366500000000000035640000000000003563000000000000000000003a7300000000000032ea00000000000032ea000000000000366900000000000000000000356a00000000000035690000000000000000⟩

def n522x8 : Record := ⟨(4, [w105, w106, w107, w108, w117], [(w117, w116, w109), (w116, w111, w107), (w111, w105, w106)]), 0x35730000000000003563000000000000337300000000000036690000000000003579000000000000356900000000000038e20000000000003a65000000000000000000003665000000000000337300000000000035630000000000003665000000000000356400000000000035630000000000000000000033730000000000003569000000000000366a000000000000337300000000000000000000356a00000000000035690000000000000000⟩

def n522x9 : Record := ⟨(5, [w105, w106, w116, w107, w108, w109], [(w116, w111, w107), (w111, w105, w106)]), 0x3573000000000000356300000000000036790000000000003669000000000000800800000000000038e20000000000003579000000000000356900000000000038e20000000000003a65000000000000000000003665000000000000356300000000000080070000000000003563000000000000356300000000000036650000000000003564000000000000356300000000000000000000000000000000000000000000000000003a730000000000003569000000000000366a00000000000036690000000000000000000040060000000000003569000000000000400500000000000038f100000000000000000000356a00000000000035690000000000000000⟩

def n522x10 : Record := ⟨(5, [w105, w106, w107, w118, w108, w109], [(w118, w111, w107), (w111, w105, w106)]), 0x3573000000000000356300000000000038e20000000000004003000000000000337300000000000032e200000000000038e4000000000000336500000000000038e200000000000032e5000000000000000000003563000000000000400400000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000000000000356a00000000000032e50000000000000000⟩

def n522x11 : Record := ⟨(6, [w105, w106, w111, w107, w108, w109], [(w111, w105, w106)]), 0x357338ea35730000356338e23563000033733a653373000032e238e232e20000400138e238e2000040033a653a650000400138e438e40000356a38e235ea000038f338e238e2000040033a653a65000038e2000032ea366532ea000032e2356332e2000040023563356300004004366536650000356a3563356300004004366536650000400235643564000038f335633563000035630000800a32e232e200008009366936690000800532e432e40000356a32e232e20000800432e232e2000038f333633363000032e20000000000000000000000000000000000000000000000000000000000000000000080060000000000000000000038f3356a356a0000356a000038f3⟩

def n522x12 : Record := ⟨(5, [w106, w107, w112, w108, w119, w109], [(w119, w105, w108), (w112, w105, w107)]), 0x38e200000000000032e500000000000038ea000000000000356400000000000038e200000000000040030000000000003a6500000000000032e200000000000035790000000000003365000000000000000000000000000000000000000000000000000032e5000000000000400400000000000032e20000000000003364000000000000356900000000000032e5000000000000000000003564000000000000356400000000000032ea00000000000032e2000000000000356400000000000033650000000000000000000000000000000000000000000000000000336500000000000035690000000000000000000032e400000000000032e20000000000000000⟩

def n522x13 : Record := ⟨(4, [w105, w106, w107, w108, w120], [(w120, w121, w109), (w121, w112, w112), (w112, w105, w107)]), 0x356300000000000035e4000000000000336300000000000032e20000000000003569000000000000336500000000000038e100000000000032e50000000000000000000032ea00000000000032e20000000000003563000000000000336500000000000035e400000000000032e50000000000000000000032e400000000000032e200000000000032e200000000000033630000000000000000000035ea00000000000032e50000000000000000⟩

def n522x14 : Record := ⟨(5, [w121, w105, w106, w107, w108, w109], [(w121, w112, w112), (w112, w105, w107)]), 0x35730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e5000000000000800d00000000000038e20000000000000000000032ea00000000000032e20000000000003563000000000000336500000000000035e400000000000032e5000000000000356300000000000035e40000000000000000000032e400000000000032e200000000000032e20000000000003363000000000000336300000000000000000000000000000000000035ea00000000000032e5000000000000356900000000000033650000000000000000000038f100000000000000000000000000000000⟩

def n522x15 : Record := ⟨(5, [w105, w106, w107, w108, w122, w109], [(w122, w112, w108), (w112, w105, w107)]), 0x38e2000000000000400300000000000038ea0000000000003564000000000000367900000000000032e20000000000003579000000000000336500000000000038e200000000000032e500000000000000000000000000000000000000000000000000000000000000000000000000000000000033650000000000004005000000000000000000000000000000000000000000000000000032ea00000000000032e200000000000035640000000000003365000000000000356400000000000032e50000000000000000000032e400000000000032e200000000000032e2000000000000336400000000000000000000356a00000000000032e50000000000000000⟩

def n522x16 : Record := ⟨(6, [w105, w106, w107, w112, w108, w109], [(w112, w105, w107)]), 0x357338ea35730000356338e235630000400138e238e20000400340014003000040013a653a65000032e238e232e20000357938e435790000336538e233650000400138e238e2000032e53a6532e5000038e20000800f356435e40000400435633563000032ea366532ea000032e2356332e2000035693563356300003365366533650000800c356435e4000032e5356332e5000035630000000000000000000000000000000000003365800a33650000356940053569000000000000000000000000000000000000800e0000336532e432e40000356932e232e200000000000000000000400633643364000032e200008004356a35ea000032e5336532e500003365000032e5⟩

def n522x17 : Record := ⟨(5, [w105, w106, w107, w119, w123, w109], [(w123, w107, w108), (w119, w105, w108)]), 0x38ea000000000000356400000000000038e20000000000003665000000000000367900000000000032ea0000000000003579000000000000336500000000000038e20000000000003a6500000000000000000000356400000000000040060000000000000000000000000000000000000000000033650000000000004005000000000000356400000000000035640000000000000000000032ea0000000000003a79000000000000356900000000000033650000000000000000000000000000000000000000000000000000336500000000000032ea00000000000032ea000000000000366900000000000000000000356a00000000000033650000000000000000⟩

def n522x18 : Record := ⟨(4, [w105, w107, w124, w108, w109], [(w124, w106, w125), (w125, w107, w119), (w119, w105, w108)]), 0x3573000000000000356300000000000035790000000000003365000000000000337300000000000032e400000000000038e20000000000003a6500000000000000000000356300000000000033650000000000003a7900000000000032e4000000000000356400000000000035630000000000000000000032e40000000000003569000000000000356a00000000000033650000000000000000000032e400000000000033630000000000000000⟩

def n522x19 : Record := ⟨(4, [w105, w106, w107, w108, w126], [(w126, w125, w109), (w125, w107, w119), (w119, w105, w108)]), 0x35730000000000003563000000000000337300000000000033630000000000003579000000000000336500000000000038e20000000000003a650000000000000000000036790000000000003363000000000000356300000000000033650000000000003564000000000000356300000000000000000000336300000000000035690000000000003364000000000000336300000000000000000000356a00000000000033650000000000000000⟩

def n522x20 : Record := ⟨(5, [w105, w106, w125, w107, w108, w109], [(w125, w107, w119), (w119, w105, w108)]), 0x3573000000000000356300000000000033730000000000003363000000000000801300000000000038e20000000000003579000000000000336500000000000038e20000000000003a65000000000000000000003a790000000000003363000000000000400600000000000035630000000000003563000000000000336500000000000035640000000000003563000000000000000000000000000000000000000000000000000033630000000000003569000000000000336400000000000033630000000000000000000080120000000000003365000000000000400400000000000038f100000000000000000000356a00000000000033650000000000000000⟩

def n522x21 : Record := ⟨(5, [w127, w105, w106, w107, w108, w109], [(w127, w119, w119), (w119, w105, w108)]), 0x35730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e50000000000003a6500000000000038e20000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e5000000000000356300000000000000000000000000000000000032e400000000000032e200000000000032e20000000000003363000000000000336300000000000032e200000000000000000000356a00000000000032e5000000000000336500000000000035690000000000000000000032e500000000000000000000000000000000⟩

def n522x22 : Record := ⟨(6, [w105, w106, w107, w108, w119, w109], [(w119, w105, w108)]), 0x400138e238e2000040033a653a650000400138ea38ea0000356438e235e4000033733a653373000032e238e232e20000357938e435790000336538e23365000038f938e238e2000040033a653a65000038e200000000000000000000000000000000000032e2800f32e20000336380143363000035694002356900003365400533650000000000000000000000000000000000008015000032ea801132ea000032e2356432e2000035693564356900003365400433650000000000000000000038f935643564000035640000336532e432e40000356932e232e20000800c32e232e2000038f933633363000032e200004002356a356a000038f93365336500003365000038f9⟩

def n522x23 : Record := ⟨(5, [w110, w22, w105, w108, w109], [(w110, w107, w107), (w22, w106, w106)]), 0x32e232e23573000032e232e23563000032e232e238e2000032e132e232e5000032e232e238e2000032e232e23365000032e232e238e2000032e232e232e2000032e2000032e232e23564000032e132e232e5000032e232e23561000032e232e23365000032e232e23563000032e232e232e2000032e2000032e232e132e5000032e232e23365000032e232e132e1000032e232e132e1000032e1000032e232e232e2000032e232e232e4000032e200003365⟩

def n522x24 : Record := ⟨(5, [w10, w22, w105, w107, w108], [(w10, w109, w109), (w22, w106, w106)]), 0x32ea336532ea000032e2336532e20000336533653564000032e5336532e500003365336535610000336533653365000033653365356300003365336538e200003365000032e532e232e200003365336133630000336532e232e200003365336133610000336532e232e200003365336538e2000032e20000336532e532e500003365336533650000336532e532e500003365336538e1000032e500003365336533650000336533653579000038e200003365⟩

def n522x25 : Record := ⟨(6, [w22, w105, w107, w108, w109], [(w22, w106, w106)]), 0x33653d733cea35733365356338e2356333653a713a653373336532e238e232e2336538f138e238e2336532e53a6532e533653d7938e238e23365336539e433653365801833653669366532ea336532e2356332e233653cf935e43564336532e5356332e53365356936653561336533653563336533654002336532e532e232e2336538f1336333633365336532e232e2336535693363336133658017336535ea32e532e53365336539f333653365800040054003⟩

def n522x26 : Record := ⟨(5, [w105, w107, w113, w108, w109, w128], [(w128, w106, w109), (w113, w106, w107)]), 0x356300000000000033650000000000003365000000000000400300000000000032e400000000000032e400000000000038f100000000000032e5000000000000000000003573000000000000356300000000000035790000000000003579000000000000337300000000000032e400000000000038e400000000000032e50000000000000000000035630000000000004004000000000000366500000000000032e4000000000000356400000000000032e5000000000000000000000000000000000000000000000000000032e500000000000035790000000000000000000032e400000000000033630000000000000000⟩

def n522x27 : Record := ⟨(4, [w105, w106, w107, w129, w109], [(w129, w130, w108), (w130, w113, w113), (w113, w106, w107)]), 0x35730000000000003563000000000000337300000000000032e20000000000003571000000000000336500000000000038e200000000000032e50000000000000000000032e200000000000032e200000000000035610000000000003365000000000000356400000000000032e50000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000000000000356200000000000032e50000000000000000⟩

def n522x28 : Record := ⟨(5, [w130, w105, w106, w107, w108, w109], [(w130, w113, w113), (w113, w106, w107)]), 0x35730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e500000000000038e200000000000039e40000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e5000000000000801b00000000000035630000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000032e2000000000000000000000000000000000000356a00000000000032e5000000000000356900000000000000000000000000000000000038f100000000000032e50000000000000000⟩

def n522x29 : Record := ⟨(5, [w105, w106, w107, w108, w109, w131], [(w131, w113, w109), (w113, w106, w107)]), 0x35630000000000004004000000000000000000000000000000000000000000000000000000000000000000000000000032e500000000000040060000000000000000000035730000000000003563000000000000337300000000000032e40000000000003579000000000000336500000000000038e400000000000032e500000000000000000000366500000000000032e400000000000035630000000000003365000000000000356400000000000032e50000000000000000000032e400000000000032e400000000000032e400000000000033630000000000000000000038f300000000000032e50000000000000000⟩

def n522x30 : Record := ⟨(6, [w105, w106, w107, w113, w108, w109], [(w113, w106, w107)]), 0x357338ea35730000356338e235630000801d38e439e40000400338e238e2000033733a653373000032e438e233630000801a38e439e40000336538e23365000038f138e238e2000032e53a6532e5000038e2000040023563356300004004400240040000400236653665000032e43563336300004002356335630000336536653365000038f935643564000032e5356332e5000035630000000000000000000000000000000000000000000000000000000000000000000032e5800a32e5000038f1400638f10000801c00000000000000000000400532e432e4000032e532e432e5000038f133633363000032e4000038f3800539f3000032e5336532e500003365000032e5⟩

def n522x31 : Record := ⟨(5, [w105, w106, w107, w108, w128, w132], [(w132, w107, w109), (w128, w106, w109)]), 0x38e4000000000000400500000000000035730000000000003563000000000000000000000000000000000000000000003579000000000000357900000000000032e500000000000040060000000000000000000035630000000000003665000000000000337300000000000036790000000000000000000000000000000000000000000038f100000000000032e5000000000000000000003665000000000000337300000000000035630000000000003665000000000000356400000000000032e5000000000000000000003373000000000000357900000000000032e500000000000033730000000000000000000038f300000000000032e50000000000000000⟩

def n522x32 : Record := ⟨(4, [w106, w107, w133, w108, w109], [(w133, w105, w134), (w134, w107, w128), (w128, w106, w109)]), 0x3573000000000000356300000000000038e200000000000032e5000000000000367900000000000032e20000000000003579000000000000356900000000000000000000356400000000000032e500000000000032ea00000000000032e2000000000000356300000000000036650000000000000000000032e20000000000003669000000000000356a00000000000032e50000000000000000000032e400000000000032e20000000000000000⟩

def n522x33 : Record := ⟨(4, [w105, w106, w107, w135, w109], [(w135, w134, w108), (w134, w107, w128), (w128, w106, w109)]), 0x35730000000000003563000000000000367900000000000032e20000000000003579000000000000356900000000000038e200000000000032e50000000000000000000032ea00000000000032e200000000000035630000000000003665000000000000356400000000000032e50000000000000000000032e400000000000032e200000000000032e2000000000000366900000000000000000000356a00000000000032e50000000000000000⟩

def n522x34 : Record := ⟨(5, [w105, w106, w134, w107, w108, w109], [(w134, w107, w128), (w128, w106, w109)]), 0x35730000000000003563000000000000367900000000000032e2000000000000400500000000000038e20000000000003579000000000000356900000000000038e200000000000032e50000000000000000000032ea00000000000032e20000000000008021000000000000356300000000000035630000000000003665000000000000356400000000000032e5000000000000000000000000000000000000000000000000000032e400000000000032e200000000000032e200000000000036690000000000000000000040030000000000003569000000000000802000000000000032e500000000000000000000356a00000000000032e50000000000000000⟩

def n522x35 : Record := ⟨(5, [w136, w105, w106, w107, w108, w109], [(w136, w128, w128), (w128, w106, w109)]), 0x35730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e500000000000038e200000000000000000000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e50000000000003665000000000000356300000000000000000000336300000000000032e200000000000032e2000000000000336300000000000032e2000000000000336300000000000000000000356a00000000000032e5000000000000336500000000000000000000000000000000000032e500000000000038f10000000000000000⟩

def n522x36 : Record := ⟨(6, [w105, w106, w107, w108, w109, w128], [(w128, w106, w109)]), 0x3563400235630000366540043665000032e4801d3363000032e2802232e200000000000000000000000000000000000038f1400138f1000032e5400632e50000802300003573400235730000356338e4356300003373801f3373000032e238e432e200000000000000000000357938e43579000038f138e438f1000032e5400332e5000038e4000032ea366532ea000032e2356332e200003579356335630000400436653665000038f935643564000032e5356332e5000035630000801a32e433630000357932e232e2000032e532e232e2000038f133633363000032e2000038f3400138f3000032e5357932e500003579000032e5⟩

def n522x37 : Record := ⟨(5, [w110, w105, w106, w107, w108, w109], [(w107, w110, w110), (w110, w107, w107)]), 0x35730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e500000000000038e20000000000003a650000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e5000000000000356300000000000036650000000000000000000032e400000000000032e200000000000032e200000000000033630000000000000000000000000000000000000000000000000000356a00000000000032e5000000000000356900000000000033650000000000000000000038f100000000000032e50000000000000000⟩

def n522x38 : Record := ⟨(5, [w16, w110, w105, w106, w109], [(w16, w108, w108), (w110, w107, w107)]), 0x32e232e23579000032e232e23365000032e232e238e2000032e132e232e5000032e232e238e2000032e232e232e2000032e232e238e2000032e232e23563000032e2000032e232e2356a000032e132e232e5000032e232e23361000032e232e232e2000032e232e23365000032e232e23561000032e2000032e232e132e1000032e232e132e1000032e232e132e5000032e232e23563000032e1000032e232e232e2000032e232e232ea00003563000032e2⟩

def n522x39 : Record := ⟨(5, [w10, w110, w105, w106, w108], [(w10, w109, w109), (w110, w107, w107)]), 0x32e232e23563000032e232e23365000032e232e23564000032e132e232e5000032e232e23563000032e232e232e2000032e232e23563000032e232e238e2000032e2000032e232e2356a000032e132e232e5000032e232e23361000032e232e232e2000032e232e23365000032e232e238e2000032e2000032e232e132e1000032e232e132e1000032e232e132e5000032e232e238e1000032e1000032e232e232e2000032e232e23373000038e2000032e2⟩

def n522x40 : Record := ⟨(6, [w110, w105, w106, w108, w109], [(w110, w107, w107)]), 0x32e23d733cea357332e2356338e2356332e23d7939e4357932e2336538e2336532e238f138e238e232e232e53a6532e532e23a7138e238e232e232e23a6532e232e2802732e235693563356332e233653665336532e23cf935e4356432e232e5356332e532e236693563356332e232e2366532e232e2802632e239f335ea356a32e232e5336532e532e233633569336132e232e2336532e232e2801732e232e238f132e132e2336332e532e132e2800180254003⟩

def n522x41 : Record := ⟨(5, [w105, w137, w106, w107, w108, w109], [(w137, w110, w105), (w110, w107, w107)]), 0x35730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e20000000000003a6500000000000038e20000000000003a650000000000000000000032ea00000000000032e20000000000003563000000000000336500000000000035630000000000003665000000000000356400000000000035630000000000000000000032e400000000000032e20000000000000000000000000000336300000000000032e200000000000033630000000000000000000035690000000000003365000000000000356a000000000000336500000000000000000000000000000000000000000000000000000000⟩

def n522x42 : Record := ⟨(5, [w105, w106, w138, w107, w108, w109], [(w138, w110, w106), (w110, w107, w107)]), 0x35730000000000003563000000000000337300000000000032e200000000000038e20000000000003a650000000000003579000000000000356900000000000038e200000000000032e50000000000000000000032ea00000000000032e20000000000003563000000000000366500000000000035630000000000003665000000000000356400000000000032e500000000000000000000000000000000000032e200000000000032e400000000000032e200000000000032e20000000000003363000000000000000000000000000000000000000000000000000038f100000000000032e500000000000000000000356a00000000000032e50000000000000000⟩

def n522x43 : Record := ⟨(5, [w105, w106, w107, w108, w139, w109], [(w139, w110, w108), (w110, w107, w107)]), 0x38e20000000000003a6500000000000035730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e50000000000000000000000000000000000000000000000000000000000000000000032e20000000000003569000000000000336500000000000038f100000000000032e50000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e50000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000000000000356a00000000000032e50000000000000000⟩

def n522x44 : Record := ⟨(5, [w105, w106, w107, w108, w109, w140], [(w140, w110, w109), (w110, w107, w107)]), 0x35630000000000003665000000000000000000000000000032e20000000000003569000000000000336500000000000038f100000000000032e50000000000000000000035730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e50000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e50000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000000000000356a00000000000032e50000000000000000⟩

def n522x45 : Record := ⟨(6, [w110, w105, w106, w107, w108, w109], [(w110, w107, w107)]), 0x357338ea35730000356338e23563000033733a653a65000032e238e238e20000357938e435790000336538e23365000038f138e238e2000032e53a6532e50000802c38e238e2000040033a653a65000038e2000032ea36653665000032e23563356300003569356335630000336536653365000038f935643564000032e5356332e50000802b356335630000400436653665000035630000336532e433650000356932e23569000032e532e232e5000038f1336338f10000000000000000000000000000000000000000000038f3356a356a000032e5336532e50000802a356935690000400533653365000033650000802938f138f10000400632e532e5000032e500000000⟩

def n522x46 : Record := ⟨(5, [w105, w106, w107, w123, w109, w141], [(w141, w108, w109), (w123, w107, w108)]), 0x3573000000000000400300000000000032ea00000000000032ea0000000000003569000000000000336500000000000038f100000000000032e50000000000000000000035730000000000003573000000000000367900000000000032ea0000000000003579000000000000336500000000000038ea00000000000032e500000000000000000000000000000000000000000000000000003365000000000000400500000000000032e5000000000000357300000000000000000000336500000000000032ea00000000000032e5000000000000366900000000000000000000356a00000000000032e50000000000000000⟩

def n522x47 : Record := ⟨(4, [w105, w142, w107, w108, w109], [(w142, w143, w106), (w143, w123, w123), (w123, w107, w108)]), 0x35710000000000003561000000000000337100000000000032e20000000000003579000000000000336500000000000038e200000000000032e50000000000000000000032ea00000000000032e200000000000035610000000000003365000000000000356200000000000032e50000000000000000000032e200000000000032e200000000000032e2000000000000336100000000000000000000356a00000000000032e50000000000000000⟩

def n522x48 : Record := ⟨(5, [w143, w105, w106, w107, w108, w109], [(w143, w123, w123), (w123, w107, w108)]), 0x35730000000000003563000000000000337300000000000032e20000000000003579000000000000336500000000000038e200000000000032e500000000000038e20000000000003a650000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e5000000000000356300000000000000000000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000032e2000000000000000000000000000000000000356a00000000000032e5000000000000802f00000000000033650000000000000000000038f100000000000032e50000000000000000⟩

def n522x49 : Record := ⟨(5, [w105, w106, w107, w108, w109, w144], [(w144, w123, w109), (w123, w107, w108)]), 0x3365000000000000400500000000000032e500000000000040060000000000000000000035730000000000003573000000000000337300000000000032ea0000000000003579000000000000336500000000000038ea00000000000032e50000000000000000000032ea00000000000032ea0000000000003569000000000000336500000000000038f900000000000032e500000000000000000000336500000000000032ea00000000000032e5000000000000337300000000000000000000356a00000000000032e50000000000000000⟩

def n522x50 : Record := ⟨(6, [w105, w106, w107, w108, w123, w109], [(w123, w107, w108)]), 0x803138ea3a650000400338e238e20000802e38ea3cea0000366538e23665000036793a653679000032ea38e236690000357938e435790000336538e23365000038f138e238e2000032e53a6532e5000038e2000000000000000000000000000000000000000000000000000000000000000000003365400233650000400240054005000032e5800f32e5000038f1400638f1000080300000000000000000000032ea400432ea00003569400235690000336536653365000038f980113cf9000032e5366532e50000366500003365400233650000356932ea3569000032e532ea32e5000038f136693669000032ea000038f3356a356a000032e5336532e500003365000032e5⟩

def n522x51 : Record := ⟨(5, [w105, w106, w107, w108, w132, w141], [(w141, w108, w109), (w132, w107, w109)]), 0x38ea000000000000400400000000000000000000000000000000000000000000337300000000000033730000000000003569000000000000336500000000000038f100000000000032e50000000000000000000035730000000000003573000000000000000000000000000000000000000000003365000000000000356900000000000032e5000000000000400600000000000000000000367900000000000033730000000000003569000000000000336500000000000038f900000000000032e5000000000000000000003365000000000000356900000000000032e5000000000000337300000000000000000000356a00000000000032e50000000000000000⟩

def n522x52 : Record := ⟨(4, [w145, w106, w107, w108, w109], [(w145, w146, w105), (w146, w132, w132), (w132, w107, w109)]), 0x38e90000000000003563000000000000337300000000000032e100000000000038e3000000000000336500000000000038e100000000000032e50000000000000000000032e900000000000032e100000000000035630000000000003365000000000000356300000000000032e50000000000000000000032e300000000000032e100000000000032e1000000000000336300000000000000000000356900000000000032e50000000000000000⟩

def n522x53 : Record := ⟨(5, [w146, w105, w106, w107, w108, w109], [(w146, w132, w132), (w132, w107, w109)]), 0x38ea0000000000003563000000000000337300000000000032e200000000000038e4000000000000336500000000000038e200000000000032e500000000000038e200000000000000000000000000000000000032ea00000000000032e200000000000035630000000000003365000000000000356400000000000032e5000000000000356300000000000036650000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000032e2000000000000000000000000000000000000356a00000000000032e50000000000003569000000000000336500000000000000000000803400000000000032e50000000000000000⟩

def n522x54 : Record := ⟨(6, [w105, w106, w107, w108, w109, w132], [(w132, w107, w109)]), 0x35738031366500003563400435630000000000000000000000000000000000003365801d33650000356940053569000032e5400132e50000400140064006000080350000357380333d73000035633a6535630000000000000000000033734003337300003579801f3d79000033653a653365000038f1400138f1000032e53a6532e500003a650000367936653665000033733563356300003569356335630000336536653365000038f935643564000032e5356332e50000356300003365337333650000356936793569000032e5400132e5000038f1337338f100003373000038f3356a356a000032e5336532e500003365000032e5⟩

def n522x55 : Record := ⟨(5, [w10, w16, w105, w106, w107], [(w10, w109, w109), (w16, w108, w108)]), 0x336532e432e40000356132e232e2000032e532e232e200003563336333630000356332e232e200003563356335630000356332e232e200003563356338e2000032e2000035633562356a000032e5336532e500003563336533650000356335613561000035633365336500003563356338e2000033650000356332e532e500003563356335630000356332e532e500003563356338e1000032e500003563356335630000356335633573000038e200003563⟩

def n522x56 : Record := ⟨(6, [w16, w105, w106, w107, w109], [(w16, w108, w108)]), 0x35633a713a653373356332e238e232e235633d7939e435793563336538e23365356338f138e238e2356332e53a6532e535633d7338e238e2356335633cea35633563803735633365336332e43563356932e232e2356332e532e232e2356338f1336333633563366532e232e2356335633669356335638026356339f335ea356a356332e5336532e53563356333653365356336653569356135634002356335e432e532e5356335633cf935633563800240044003⟩

def n522x57 : Record := ⟨(4, [w106, w107, w147, w108, w109], [(w147, w105, w148), (w148, w107, w141), (w141, w108, w109)]), 0x3573000000000000356300000000000038e200000000000032e5000000000000337300000000000032e20000000000003579000000000000336500000000000000000000356400000000000032e500000000000032ea00000000000032e2000000000000356300000000000033650000000000000000000032e20000000000003363000000000000356a00000000000032e50000000000000000000032e400000000000032e20000000000000000⟩

def n522x58 : Record := ⟨(4, [w105, w107, w149, w108, w109], [(w149, w106, w148), (w148, w107, w141), (w141, w108, w109)]), 0x3573000000000000356300000000000035790000000000003365000000000000337300000000000032e200000000000038e200000000000032e5000000000000000000003563000000000000336500000000000032ea00000000000032e2000000000000356400000000000032e50000000000000000000032e400000000000032e2000000000000356a00000000000032e50000000000000000000032e200000000000033630000000000000000⟩

def n522x59 : Record := ⟨(5, [w105, w106, w148, w107, w108, w109], [(w148, w107, w141), (w141, w108, w109)]), 0x35730000000000003563000000000000337300000000000032e2000000000000400400000000000038e20000000000003579000000000000336500000000000038e200000000000032e50000000000000000000032ea00000000000032e20000000000004003000000000000356300000000000035630000000000003365000000000000356400000000000032e5000000000000000000000000000000000000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000000000000803a0000000000003365000000000000803900000000000032e500000000000000000000356a00000000000032e50000000000000000⟩

def n522x60 : Record := ⟨(5, [w150, w105, w106, w107, w108, w109], [(w150, w141, w141), (w141, w108, w109)]), 0x35730000000000003563000000000000367900000000000032e20000000000003579000000000000336500000000000038e200000000000032e500000000000038e2000000000000000000000000000000000000366500000000000032e200000000000035630000000000003365000000000000356400000000000032e5000000000000356300000000000000000000000000000000000032e400000000000032e200000000000032e2000000000000336300000000000032e2000000000000366900000000000000000000356a00000000000032e5000000000000336500000000000035690000000000000000000032e500000000000038f10000000000000000⟩

def n522x61 : Record := ⟨(6, [w105, w106, w107, w108, w109, w141], [(w141, w108, w109)]), 0x32ea80313669000032e2803b32e200003569400235690000336540053365000038f1400138f1000032e5400632e50000803c00000000000000000000357338ea35730000337380333679000032e238ea32e200003579400235790000336538ea3365000038f138ea38f1000032e5400332e5000038ea000032ea802e3669000032e2357332e200003569357335690000336540043365000038f9400138f9000032e5357332e5000035730000336532e432e40000356932e232e2000032e532e232e2000038f133633363000032e2000038f3356a356a000032e5336532e500003365000032e5⟩

def n522x62 : Record := ⟨(6, [w10, w105, w106, w107, w108], [(w10, w109, w109)]), 0x38e23669366532ea38e232e2356332e238e235693563356338e233653665336538e23cf935e4356438e232e5356332e538e23cea3563356338e238e23d7338e238e2803738e23365336332e438e2356932e232e238e232e532e232e238e238f13363336338e23a6532e232e238e238e23a7138e238e2802738e239f335ea356a38e232e5336532e538e239e43365336538e238e23d7938e238e2801838e238e232e532e538e23a6538f138e138e2400140034003⟩

def n522x63 : Record := ⟨(7, [w105, w106, w107, w108, w109], []), 0x803d3d733cea35734003356338e2356380363a713a653373400332e238e232e280243d7939e435794003336538e23365400138f138e238e2400332e53a6532e54003803e80323669366532ea400432e2356332e24002356935633563400433653665336580163cf935e43564400432e5356332e540048038801e3365336332e44005356932e232e2801032e532e232e2400638f133633363802d8028800b39f335ea356a400532e5336532e54005801940068003⟩

def nodes522 (j : Nat) : Record := (if Nat.blt j 32 then (if Nat.blt j 16 then (if Nat.blt j 8 then (if Nat.blt j 4 then (if Nat.blt j 2 then (if Nat.blt j 1 then n522x0 else n522x1) else (if Nat.blt j 3 then n522x2 else n522x3)) else (if Nat.blt j 6 then (if Nat.blt j 5 then n522x4 else n522x5) else (if Nat.blt j 7 then n522x6 else n522x7))) else (if Nat.blt j 12 then (if Nat.blt j 10 then (if Nat.blt j 9 then n522x8 else n522x9) else (if Nat.blt j 11 then n522x10 else n522x11)) else (if Nat.blt j 14 then (if Nat.blt j 13 then n522x12 else n522x13) else (if Nat.blt j 15 then n522x14 else n522x15)))) else (if Nat.blt j 24 then (if Nat.blt j 20 then (if Nat.blt j 18 then (if Nat.blt j 17 then n522x16 else n522x17) else (if Nat.blt j 19 then n522x18 else n522x19)) else (if Nat.blt j 22 then (if Nat.blt j 21 then n522x20 else n522x21) else (if Nat.blt j 23 then n522x22 else n522x23))) else (if Nat.blt j 28 then (if Nat.blt j 26 then (if Nat.blt j 25 then n522x24 else n522x25) else (if Nat.blt j 27 then n522x26 else n522x27)) else (if Nat.blt j 30 then (if Nat.blt j 29 then n522x28 else n522x29) else (if Nat.blt j 31 then n522x30 else n522x31))))) else (if Nat.blt j 48 then (if Nat.blt j 40 then (if Nat.blt j 36 then (if Nat.blt j 34 then (if Nat.blt j 33 then n522x32 else n522x33) else (if Nat.blt j 35 then n522x34 else n522x35)) else (if Nat.blt j 38 then (if Nat.blt j 37 then n522x36 else n522x37) else (if Nat.blt j 39 then n522x38 else n522x39))) else (if Nat.blt j 44 then (if Nat.blt j 42 then (if Nat.blt j 41 then n522x40 else n522x41) else (if Nat.blt j 43 then n522x42 else n522x43)) else (if Nat.blt j 46 then (if Nat.blt j 45 then n522x44 else n522x45) else (if Nat.blt j 47 then n522x46 else n522x47)))) else (if Nat.blt j 56 then (if Nat.blt j 52 then (if Nat.blt j 50 then (if Nat.blt j 49 then n522x48 else n522x49) else (if Nat.blt j 51 then n522x50 else n522x51)) else (if Nat.blt j 54 then (if Nat.blt j 53 then n522x52 else n522x53) else (if Nat.blt j 55 then n522x54 else n522x55))) else (if Nat.blt j 60 then (if Nat.blt j 58 then (if Nat.blt j 57 then n522x56 else n522x57) else (if Nat.blt j 59 then n522x58 else n522x59)) else (if Nat.blt j 62 then (if Nat.blt j 61 then n522x60 else n522x61) else (if Nat.blt j 63 then n522x62 else n522x63))))))

def test522 := recordOK w103 w104 cuts522 nodes522

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert522x0 : treeBlock 0 8 test522 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert522x8 : treeBlock 8 8 test522 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert522x16 : treeBlock 16 8 test522 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert522x24 : treeBlock 24 8 test522 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert522x32 : treeBlock 32 8 test522 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert522x40 : treeBlock 40 8 test522 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert522x48 : treeBlock 48 8 test522 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert522x56 : treeBlock 56 8 test522 = true := by decide +kernel

theorem lower522 : Lower w103 base522 w104 8 := by
  apply rootLower (cap := 7) (witnesses := evidence522) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes522) (by unfold Masked; decide +kernel) known522 (@treeBlock_merge 0 32 32 _ (@treeBlock_merge 0 16 16 _ (@treeBlock_merge 0 8 8 _ cert522x0 cert522x8) (@treeBlock_merge 16 8 8 _ cert522x16 cert522x24)) (@treeBlock_merge 32 16 16 _ (@treeBlock_merge 32 8 8 _ cert522x32 cert522x40) (@treeBlock_merge 48 8 8 _ cert522x48 cert522x56))) 63 (by decide)

def fact522 : Bound := (w103, base522, 8, w104)

def base529 : List Nat := [w153, w154, w155, w156, w106]

def evidence529 : List (Nat × Nat × Nat) := [(w153, 83, 82), (w154, 86, 82), (w155, 90, 82), (w156, 83, 67), (w106, 102, 70)]

theorem lower529 : Lower w151 base529 w152 5 := by
  exact essentialLift (cut := w40) (witnesses := evidence529) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower438 (by decide +kernel)

def fact529 : Bound := (w151, base529, 5, w152)

def base530 : List Nat := [w159, w160, w161, w162, w28]

def evidence530 : List (Nat × Nat × Nat) := [(w159, 90, 88), (w160, 84, 80), (w161, 90, 82), (w162, 84, 68), (w28, 102, 70)]

theorem lower530 : Lower w157 base530 w158 6 := by
  exact essentialLift (cut := w0) (witnesses := evidence530) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower278 (by decide +kernel)

def fact530 : Bound := (w157, base530, 6, w158)

def base534 : List Nat := [w165, w166, w167, w168, w109]

def evidence534 : List (Nat × Nat × Nat) := [(w165, 113, 112), (w166, 58, 56), (w167, 60, 56), (w168, 58, 50), (w109, 113, 49)]

theorem lower534 : Lower w163 base534 w164 5 := by
  exact essentialLift (cut := w50) (witnesses := evidence534) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower459 (by decide +kernel)

def fact534 : Bound := (w163, base534, 5, w164)

def base542 : List Nat := [w69, w171, w172, w50, w22]

def evidence542 : List (Nat × Nat × Nat) := [(w69, 101, 100), (w171, 44, 40), (w172, 44, 36), (w50, 113, 97), (w22, 101, 37)]

def cuts542 : List Bound := [fact421, fact459, fact472, fact486]

theorem known542 : Known cuts542 := (extendKnown (bound := fact421) (extendKnown (bound := fact459) (extendKnown (bound := fact472) (extendKnown (bound := fact486) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) lower486) lower472) lower459) lower421)

def n542x0 : Record := ⟨(5, [w173, w171, w172, w50, w22], [(w173, w69, w69)]), 0x32e532b532b6000032e532a532a60000166532e516650000162532a516250000166932a516690000162932e51629000032e532a532a5000032e532a532a5000032a50000163532e516350000162532e516250000163932e516390000162932e51629000032e532e538e1000032e532e532e5000032e50000162916251625000032e132e532e2000032e516251625000032e516a516a500001625000032e516291629000032e516a916a90000162900004001⟩

def n542x1 : Record := ⟨(5, [w71, w69, w171, w172, w50, w22], [(w71, w69, w171)]), 0x32b600000000000032a6000000000000166500000000000016250000000000001669000000000000162900000000000032a60000000000003a3500000000000032a600000000000038b200000000000000000000163500000000000016250000000000001639000000000000162900000000000038e20000000000003a65000000000000400200000000000038e20000000000000000000016250000000000003a71000000000000162600000000000016250000000000001626000000000000162500000000000000000000162a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

def n542x2 : Record := ⟨(5, [w52, w69, w171, w172, w50, w22], [(w52, w69, w50)]), 0x32b600000000000032a6000000000000166500000000000016250000000000001669000000000000162900000000000032a60000000000003a3500000000000032b600000000000032a6000000000000000000001635000000000000162500000000000016390000000000001629000000000000400200000000000000000000000000000000000000000000000000000000000000000000162500000000000032e2000000000000162600000000000016250000000000001636000000000000162500000000000000000000162a0000000000001629000000000000163a000000000000162900000000000000000000000000000000000000000000000000000000⟩

def n542x3 : Record := ⟨(5, [w174, w69, w172, w50, w22], [(w174, w171, w171)]), 0x1629162932b600001629162932a60000162916291665000016211629162500001629162932a60000162916293a3500001629162932a20000162916291629000016290000162916291635000016211629162500001629162938e200001629162932e50000162916291e2900001629162916290000162900001629162216260000162916211625000016291621162100001629162116210000162100001629162916a900001629162916290000162900004001⟩

def n542x4 : Record := ⟨(4, [w69, w171, w175, w50, w22], [(w175, w174, w172), (w174, w171, w171)]), 0x32b600000000000032a6000000000000166500000000000016250000000000001661000000000000162100000000000032a60000000000003a3500000000000000000000163500000000000016250000000000001631000000000000162100000000000038e200000000000032e500000000000000000000000000000000000032e20000000000001626000000000000162500000000000000000000162200000000000016210000000000000000⟩

def n542x5 : Record := ⟨(5, [w174, w69, w171, w172, w50, w22], [(w174, w171, w171)]), 0x32b600000000000032a6000000000000166500000000000016250000000000001669000000000000162900000000000032a60000000000003a3500000000000038b200000000000032a600000000000000000000163500000000000016250000000000001639000000000000162900000000000038e200000000000032e500000000000038e20000000000003a6500000000000000000000162500000000000032e2000000000000162600000000000016250000000000008004000000000000162500000000000000000000162a0000000000001629000000000000000000000000000000000000000000000000000038f100000000000032e50000000000000000⟩

def n542x6 : Record := ⟨(5, [w69, w53, w171, w172, w50, w22], [(w53, w171, w50)]), 0x32b600000000000032a6000000000000166500000000000016250000000000001669000000000000162900000000000032b600000000000032a600000000000032a60000000000003a350000000000000000000016350000000000001625000000000000163900000000000000000000000000000000000000000000000000000000000038e200000000000032e500000000000000000000162500000000000032e200000000000016350000000000001625000000000000162600000000000016250000000000000000000000000000000000000000000000000000162a000000000000162900000000000000000000400400000000000032e50000000000000000⟩

def n542x7 : Record := ⟨(5, [w176, w69, w171, w172, w22], [(w176, w50, w50)]), 0x166538aa16650000162532a616250000166932a616690000162938a21629000032e532a632a6000038e238e23a35000038e232a632a6000038e238a238a2000032a60000162916251625000032e238e232e2000038e216261626000032e516251625000038e216251625000038e21e251e2500001625000032e5162a162a000038e116291629000038e216291629000038e21e291e2900001629000038e232e532e5000038e238e138e1000032e500004001⟩

def n542x8 : Record := ⟨(6, [w69, w171, w172, w50, w22], []), 0x400138e238b232b64001400132a632a6400136653cba16654001162532a61625400132e232a616694001162938b21629400132e532a632a6400140013a353a354001400140031e353cea16354003162538e2162540021e393a6516398006162938e21629400238f138e238e2800232e53a6532e5400280074003162916251625400332e2400332e240033cf916a61626400332e51625162540034003400432e516aa162a800138f1162916298005800340048000⟩

def nodes542 (j : Nat) : Record := (if Nat.blt j 4 then (if Nat.blt j 2 then (if Nat.blt j 1 then n542x0 else n542x1) else (if Nat.blt j 3 then n542x2 else n542x3)) else (if Nat.blt j 6 then (if Nat.blt j 5 then n542x4 else n542x5) else (if Nat.blt j 7 then n542x6 else (if Nat.blt j 8 then n542x7 else n542x8))))

def test542 := recordOK w169 w170 cuts542 nodes542

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert542x0 : treeBlock 0 8 test542 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert542x8 : treeBlock 8 1 test542 = true := by decide +kernel

theorem lower542 : Lower w169 base542 w170 7 := by
  apply rootLower (cap := 6) (witnesses := evidence542) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes542) (by unfold Masked; decide +kernel) known542 (@treeBlock_merge 0 8 1 _ cert542x0 cert542x8) 8 (by decide)

def fact542 : Bound := (w169, base542, 7, w170)

def base545 : List Nat := [w179, w180, w181, w60, w28]

def evidence545 : List (Nat × Nat × Nat) := [(w179, 42, 40), (w180, 44, 40), (w181, 42, 34), (w60, 116, 100), (w28, 102, 38)]

theorem lower545 : Lower w177 base545 w178 6 := by
  exact essentialLift (cut := w0) (witnesses := evidence545) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower278 (by decide +kernel)

def fact545 : Bound := (w177, base545, 6, w178)

def base546 : List Nat := [w184, w185, w186, w165, w105]

def evidence546 : List (Nat × Nat × Nat) := [(w184, 43, 41), (w185, 45, 41), (w186, 43, 35), (w165, 113, 97), (w105, 101, 37)]

theorem lower546 : Lower w182 base546 w183 5 := by
  exact essentialLift (cut := w55) (witnesses := evidence546) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower463 (by decide +kernel)

def fact546 : Bound := (w182, base546, 5, w183)

def base548 : List Nat := [w189, w190, w191, w168, w192]

def evidence548 : List (Nat × Nat × Nat) := [(w189, 89, 88), (w190, 58, 56), (w191, 60, 56), (w168, 58, 26), (w192, 89, 25)]

theorem lower548 : Lower w187 base548 w188 5 := by
  exact essentialLift (cut := w73) (witnesses := evidence548) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower489 (by decide +kernel)

def fact548 : Bound := (w187, base548, 5, w188)

def base550 : List Nat := [w195, w78, w73, w196, w197]

def evidence550 : List (Nat × Nat × Nat) := [(w195, 81, 80), (w78, 58, 56), (w73, 58, 50), (w196, 58, 26), (w197, 81, 17)]

theorem lower550 : Lower w193 base550 w194 5 := by
  exact essentialLift (cut := w73) (witnesses := evidence550) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower489 (by decide +kernel)

def fact550 : Bound := (w193, base550, 5, w194)

def base553 : List Nat := [w200, w201, w190, w166, w156]

def evidence553 : List (Nat × Nat × Nat) := [(w200, 83, 82), (w201, 86, 82), (w190, 58, 50), (w166, 58, 26), (w156, 83, 19)]

theorem lower553 : Lower w198 base553 w199 5 := by
  exact essentialLift (cut := w78) (witnesses := evidence553) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower496 (by decide +kernel)

def fact553 : Bound := (w198, base553, 5, w199)

def base554 : List Nat := [w204, w205, w206, w207, w208]

def evidence554 : List (Nat × Nat × Nat) := [(w204, 42, 40), (w205, 44, 40), (w206, 42, 34), (w207, 42, 10), (w208, 102, 38)]

theorem lower554 : Lower w202 base554 w203 6 := by
  exact essentialLift (cut := w0) (witnesses := evidence554) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower278 (by decide +kernel)

def fact554 : Bound := (w202, base554, 6, w203)

def base555 : List Nat := [w210, w211, w212, w55, w213]

def evidence555 : List (Nat × Nat × Nat) := [(w210, 43, 41), (w211, 45, 41), (w212, 43, 35), (w55, 43, 11), (w213, 101, 37)]

theorem lower555 : Lower w209 base555 w56 5 := by
  exact essentialLift (cut := w55) (witnesses := evidence555) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower463 (by decide +kernel)

def fact555 : Bound := (w209, base555, 5, w56)

def base556 : List Nat := [w82, w216, w217, w60, w162]

def evidence556 : List (Nat × Nat × Nat) := [(w82, 58, 56), (w216, 60, 56), (w217, 58, 50), (w60, 58, 26), (w162, 84, 20)]

theorem lower556 : Lower w214 base556 w215 5 := by
  exact essentialLift (cut := w60) (witnesses := evidence556) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower464 (by decide +kernel)

def fact556 : Bound := (w214, base556, 5, w215)

def base559 : List Nat := [w220, w221, w73, w222, w34]

def evidence559 : List (Nat × Nat × Nat) := [(w220, 89, 88), (w221, 42, 40), (w73, 89, 73), (w222, 42, 10), (w34, 89, 25)]

theorem lower559 : Lower w218 base559 w219 5 := by
  exact essentialLift (cut := w34) (witnesses := evidence559) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower436 (by decide +kernel)

def fact559 : Bound := (w218, base559, 5, w219)

def base560 : List Nat := [w225, w226, w227, w65, w228]

def evidence560 : List (Nat × Nat × Nat) := [(w225, 81, 80), (w226, 84, 80), (w227, 81, 65), (w65, 101, 69), (w228, 81, 17)]

theorem lower560 : Lower w223 base560 w224 6 := by
  exact essentialLift (cut := w5) (witnesses := evidence560) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower287 (by decide +kernel)

def fact560 : Bound := (w223, base560, 6, w224)

def base561 : List Nat := [w230, w231, w232, w233, w40]

def evidence561 : List (Nat × Nat × Nat) := [(w230, 83, 82), (w231, 86, 82), (w232, 83, 67), (w233, 102, 70), (w40, 83, 19)]

theorem lower561 : Lower w229 base561 w41 5 := by
  exact essentialLift (cut := w40) (witnesses := evidence561) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower438 (by decide +kernel)

def fact561 : Bound := (w229, base561, 5, w41)

def base566 : List Nat := [w236, w221, w78, w237, w45]

def evidence566 : List (Nat × Nat × Nat) := [(w236, 83, 82), (w221, 42, 34), (w78, 83, 67), (w237, 42, 10), (w45, 83, 19)]

theorem lower566 : Lower w234 base566 w235 5 := by
  exact essentialLift (cut := w45) (witnesses := evidence566) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower443 (by decide +kernel)

def fact566 : Bound := (w234, base566, 5, w235)

def base570 : List Nat := [w92, w240, w216, w180, w160]

def evidence570 : List (Nat × Nat × Nat) := [(w92, 102, 100), (w240, 44, 36), (w216, 84, 68), (w180, 44, 12), (w160, 84, 20)]

theorem lower570 : Lower w238 base570 w239 5 := by
  exact essentialLift (cut := w92) (witnesses := evidence570) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower519 (by decide +kernel)

def fact570 : Bound := (w238, base570, 5, w239)

def base572 : List Nat := [w87, w243, w244, w69, w245]

def evidence572 : List (Nat × Nat × Nat) := [(w87, 45, 41), (w243, 45, 37), (w244, 81, 65), (w69, 45, 13), (w245, 81, 17)]

theorem lower572 : Lower w241 base572 w242 5 := by
  exact essentialLift (cut := w69) (witnesses := evidence572) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower486 (by decide +kernel)

def fact572 : Bound := (w241, base572, 5, w242)

def base573 : List Nat := [w92, w248, w82, w179, w159]

def evidence573 : List (Nat × Nat × Nat) := [(w92, 86, 82), (w248, 42, 34), (w82, 86, 70), (w179, 42, 10), (w159, 86, 22)]

theorem lower573 : Lower w246 base573 w247 5 := by
  exact essentialLift (cut := w82) (witnesses := evidence573) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower505 (by decide +kernel)

def fact573 : Bound := (w246, base573, 5, w247)

def base574 : List Nat := [w97, w251, w200, w184, w153]

def evidence574 : List (Nat × Nat × Nat) := [(w97, 103, 99), (w251, 43, 35), (w200, 83, 67), (w184, 43, 11), (w153, 83, 19)]

theorem lower574 : Lower w249 base574 w250 5 := by
  exact essentialLift (cut := w97) (witnesses := evidence574) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower520 (by decide +kernel)

def fact574 : Bound := (w249, base574, 5, w250)

def base575 : List Nat := [w254, w151, w255, w256, w257, w103]

def evidence575 : List (Nat × Nat × Nat) := [(w254, 81, 80), (w151, 90, 88), (w255, 84, 80), (w256, 90, 82), (w257, 81, 65), (w103, 101, 69)]

theorem lower575 : Lower w252 base575 w253 9 := by
  exact essentialLift (cut := w103) (witnesses := evidence575) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower522 (by decide +kernel)

def fact575 : Bound := (w252, base575, 9, w253)

def base577 : List Nat := [w182, w260, w261, w262, w163, w103]

def evidence577 : List (Nat × Nat × Nat) := [(w182, 101, 100), (w260, 42, 40), (w261, 44, 40), (w262, 42, 34), (w163, 113, 97), (w103, 101, 37)]

theorem lower577 : Lower w258 base577 w259 9 := by
  exact essentialLift (cut := w103) (witnesses := evidence577) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower522 (by decide +kernel)

def fact577 : Bound := (w258, base577, 9, w259)

def base578 : List Nat := [w209, w265, w266, w267, w268, w269]

def evidence578 : List (Nat × Nat × Nat) := [(w209, 101, 100), (w265, 42, 40), (w266, 44, 40), (w267, 42, 34), (w268, 42, 10), (w269, 101, 37)]

theorem lower578 : Lower w263 base578 w264 7 := by
  exact essentialLift (cut := w0) (witnesses := evidence578) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower278 (by decide +kernel)

def fact578 : Bound := (w263, base578, 7, w264)

def base579 : List Nat := [w272, w198, w273, w187, w163, w257]

def evidence579 : List (Nat × Nat × Nat) := [(w272, 81, 80), (w198, 58, 56), (w273, 60, 56), (w187, 58, 50), (w163, 58, 26), (w257, 81, 17)]

def cuts579 : List Bound := [fact534, fact548, fact550, fact556]

theorem known579 : Known cuts579 := (extendKnown (bound := fact534) (extendKnown (bound := fact548) (extendKnown (bound := fact550) (extendKnown (bound := fact556) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) lower556) lower550) lower548) lower534)

def n579x0 : Record := ⟨(6, [w272, w198, w273, w187, w163, w257], []), 0x400128b228b200001d1b28921d1b00001d73289a1d7300001d3328921d3300001e7928961e7900001e3928921e3900001d7928941d7900001d3928921d39000028d128922892000040042a152a150000289200001d331d1b1d1b00002d5340022d5300001e391d1f1d1f00002a511d1b1d1b00001d391d1b1d1b00002d591e1d1e1d000028f11d1c1d1c000028d11d1b1d1b00001d1b00001e391d371d3700002a511d331d3300001d391d331d33000040021e351e35000028d91d341d34000028d11d331d3300001d33000040032a532a5300001d391e391d39000040031e3a1e3a000028d11e391e3900001e39000028d31d3a1d3a000028d11d391d3900001d39000028d1⟩

def nodes579 (_ : Nat) : Record := n579x0

def test579 := recordOK w270 w271 cuts579 nodes579

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert579x0 : treeBlock 0 1 test579 = true := by decide +kernel

theorem lower579 : Lower w270 base579 w271 7 := by
  apply rootLower (cap := 6) (witnesses := evidence579) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes579) (by unfold Masked; decide +kernel) known579 cert579x0 0 (by decide)

def fact579 : Bound := (w270, base579, 7, w271)

def base580 : List Nat := [w276, w229, w277, w278, w279, w280]

def evidence580 : List (Nat × Nat × Nat) := [(w276, 81, 80), (w229, 102, 100), (w277, 84, 80), (w278, 81, 65), (w279, 101, 69), (w280, 81, 17)]

theorem lower580 : Lower w274 base580 w275 7 := by
  exact essentialLift (cut := w5) (witnesses := evidence580) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower287 (by decide +kernel)

def fact580 : Bound := (w274, base580, 7, w275)

def base581 : List Nat := [w283, w284, w285, w187, w262, w256]

def evidence581 : List (Nat × Nat × Nat) := [(w283, 89, 88), (w284, 42, 40), (w285, 44, 40), (w187, 89, 73), (w262, 42, 10), (w256, 89, 25)]

theorem lower581 : Lower w281 base581 w282 6 := by
  exact essentialLift (cut := w34) (witnesses := evidence581) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower436 (by decide +kernel)

def fact581 : Bound := (w281, base581, 6, w282)

def base582 : List Nat := [w288, w234, w218, w193, w289, w290]

def evidence582 : List (Nat × Nat × Nat) := [(w288, 81, 80), (w234, 42, 40), (w218, 42, 34), (w193, 81, 65), (w289, 42, 10), (w290, 81, 17)]

theorem lower582 : Lower w286 base582 w287 6 := by
  exact essentialLift (cut := w34) (witnesses := evidence582) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower436 (by decide +kernel)

def fact582 : Bound := (w286, base582, 6, w287)

def base583 : List Nat := [w293, w294, w285, w273, w261, w255]

def evidence583 : List (Nat × Nat × Nat) := [(w293, 101, 100), (w294, 102, 100), (w285, 44, 36), (w273, 84, 68), (w261, 44, 12), (w255, 84, 20)]

theorem lower583 : Lower w291 base583 w292 6 := by
  exact essentialLift (cut := w87) (witnesses := evidence583) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower518 (by decide +kernel)

def fact583 : Bound := (w291, base583, 6, w292)

def base584 : List Nat := [w241, w297, w298, w299, w169, w300]

def evidence584 : List (Nat × Nat × Nat) := [(w241, 81, 80), (w297, 44, 40), (w298, 44, 36), (w299, 81, 65), (w169, 44, 12), (w300, 81, 17)]

theorem lower584 : Lower w295 base584 w296 8 := by
  exact essentialLift (cut := w169) (witnesses := evidence584) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by unfold properWord; decide +kernel) (suppliesOfCheck (by decide +kernel)) lower542 (by decide +kernel)

def fact584 : Bound := (w295, base584, 8, w296)

def base585 : List Nat := [w249, w294, w284, w198, w260, w151]

def evidence585 : List (Nat × Nat × Nat) := [(w249, 83, 82), (w294, 86, 82), (w284, 42, 34), (w198, 83, 67), (w260, 42, 10), (w151, 83, 19)]

def cuts585 : List Bound := [fact529, fact553, fact561, fact566]

theorem known585 : Known cuts585 := (extendKnown (bound := fact529) (extendKnown (bound := fact553) (extendKnown (bound := fact561) (extendKnown (bound := fact566) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) lower566) lower561) lower553) lower529)

def n585x0 : Record := ⟨(6, [w249, w294, w284, w198, w260, w151], []), 0x154b29b4154b0000150b2994150b000029c429942994000040013327332700001563299c1563000015232994152300002b53299829980000400129942994000029d329942994000040012b172b1700002994000029e4151b151b000029c4150b150b00001523150b150b00002d5333472d5300002b73150f150f00002b53150b150b000029f3150c150c000029d3150b150b0000150b0000153329cc15330000152329c4152300002b5329c829c80000336329c429c4000029d329c429c4000040022b472b47000029c4000040031527152700002b53152315230000400315241524000029d315231523000015230000400433643364000029d32b5329d300002b53000029d3⟩

def nodes585 (_ : Nat) : Record := n585x0

def test585 := recordOK w301 w302 cuts585 nodes585

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert585x0 : treeBlock 0 1 test585 = true := by decide +kernel

theorem lower585 : Lower w301 base585 w302 7 := by
  apply rootLower (cap := 6) (witnesses := evidence585) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes585) (by unfold Masked; decide +kernel) known585 cert585x0 0 (by decide)

def fact585 : Bound := (w301, base585, 7, w302)

def base586 : List Nat := [w246, w238, w305, w214, w177, w157]

def evidence586 : List (Nat × Nat × Nat) := [(w246, 42, 40), (w238, 44, 40), (w305, 42, 34), (w214, 84, 68), (w177, 42, 10), (w157, 84, 20)]

def cuts586 : List Bound := [fact519, fact530, fact545, fact554, fact570, fact573]

theorem known586 : Known cuts586 := (extendKnown (bound := fact519) (extendKnown (bound := fact530) (extendKnown (bound := fact545) (extendKnown (bound := fact554) (extendKnown (bound := fact570) (extendKnown (bound := fact573) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) lower573) lower570) lower554) lower545) lower530) lower519)

def n586x0 : Record := ⟨(6, [w306, w238, w305, w214, w177, w157], [(w306, w246, w246)]), 0x15291529154b000015091529150b0000152915292a15000015291529332700001529152915630000152115291523000015291529166900001529152916290000152915292a15000015291529152900001529000015291519151b000015291509150b000015211509150b0000152915292d5300001529150d150f000015291509150b000015291509150900001529150915090000150900001529152915330000152115291523000015291529163900001529152916290000152915291d29000015291529152900001529000015291525152700001529152115230000152915211521000015291521152100001521000015291529162900001529152915290000152900004002⟩

def n586x1 : Record := ⟨(6, [w248, w246, w238, w305, w214, w177, w157], [(w248, w246, w305)]), 0x154b000000000000150b0000000000002a15000000000000332700000000000016650000000000001625000000000000166900000000000016290000000000002a170000000000002a150000000000002a1f0000000000002a1500000000000000000000151b000000000000150b000000000000150b0000000000003347000000000000150f000000000000150b000000000000150b000000000000160d000000000000150b000000000000160d0000000000000000000016350000000000001625000000000000163900000000000016290000000000002a470000000000002a450000000000002a4f0000000000002a450000000000000000000016250000000000002a510000000000001627000000000000000000000000000000000000000000000000000000000000000000002a5300000000000016290000000000004005000000000000162900000000000000000000000000000000000000000000000000000000⟩

def n586x2 : Record := ⟨(6, [w307, w246, w305, w214, w177, w157], [(w307, w238, w238)]), 0x154b1629154b0000150b1629150b0000162916292a15000016291629332700001563162915630000152316291523000015691629156900001529162915290000162916292a1100001629162916290000162900001629151b151b00001629150b150b00001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150b150b00001629160916090000150b00001533162915330000152316291523000015391629153900001529162915290000162916291e29000016291629162900001629000015291523152300001629162116250000162915231523000016291621162100001523000016291529152900001629162916290000152900004002⟩

def n586x3 : Record := ⟨(6, [w246, w240, w238, w305, w214, w177, w157], [(w240, w238, w305)]), 0x154b000000000000150b0000000000002a150000000000003327000000000000156300000000000015230000000000002a150000000000002d1b0000000000002a1d0000000000002a150000000000001569000000000000152900000000000000000000151b000000000000150b000000000000150b0000000000002d53000000000000150f000000000000150b000000000000150f000000000000150b000000000000150b000000000000160d00000000000000000000153300000000000015230000000000002a450000000000002d4b0000000000002a4d0000000000002a45000000000000153900000000000015290000000000000000000015270000000000000000000000000000000000000000000000000000000000001523000000000000336500000000000000000000000000000000000000000000000000002a53000000000000152900000000000000000000400600000000000015290000000000000000⟩

def n586x4 : Record := ⟨(6, [w308, w246, w238, w214, w177, w157], [(w308, w305, w305)]), 0x15231523154b000015031523150b0000152315232a15000015231523332700001523152316690000152315231629000015231523156900001521152315290000152315232a15000015231523152300001523000015231513151b000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231503150300001523150315030000150300001523152316390000152315231629000015231523153900001521152315290000152315231d230000152315231523000015230000152315232a5300001521152315290000152315231621000015231523152300001523000015231521152100001523152115210000152100004002⟩

def n586x5 : Record := ⟨(6, [w308, w246, w238, w305, w214, w177, w157], [(w308, w305, w305)]), 0x154b000000000000150b0000000000002a1500000000000033270000000000001563000000000000152300000000000016690000000000001629000000000000156900000000000015290000000000002a150000000000002d1b00000000000000000000151b000000000000150b000000000000150b0000000000002d53000000000000150f000000000000150b000000000000150b000000000000160d0000000000003347000000000000150b000000000000000000001533000000000000152300000000000016390000000000001629000000000000153900000000000015290000000000002a450000000000002d4b00000000000000000000152700000000000015230000000000001523000000000000162500000000000000000000000000000000000000000000000000002a5300000000000015290000000000002a51000000000000162900000000000000000000336500000000000015290000000000000000⟩

def n586x6 : Record := ⟨(7, [w246, w238, w305, w214, w177, w157], []), 0x400233473327154b4002150b2a15150b40022a452a152a15400240023327332740022d532d1b1563400215232a15152340022a512a151669400216292d1b162940022d592b171569400215292a1515294002400240033a651d1b151b40032a45150b150b40031523150b150b40032d5333472d5340031629160d150f40032a51150b150b40031529150b150b40032d59160d160d4003400340041d332d4b1533400415232a45152340041e392a451639400416292d4b162940041d392b471539400415292a45152940044004400516291625152780032a51152315234006152915231523800133651625162580058004400533652b532a5340011529162915294005800240068000⟩

def nodes586 (j : Nat) : Record := (if Nat.blt j 3 then (if Nat.blt j 1 then n586x0 else (if Nat.blt j 2 then n586x1 else n586x2)) else (if Nat.blt j 5 then (if Nat.blt j 4 then n586x3 else n586x4) else (if Nat.blt j 6 then n586x5 else n586x6)))

def test586 := recordOK w303 w304 cuts586 nodes586

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert586x0 : treeBlock 0 7 test586 = true := by decide +kernel

theorem lower586 : Lower w303 base586 w304 8 := by
  apply rootLower (cap := 7) (witnesses := evidence586) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes586) (by unfold Masked; decide +kernel) known586 cert586x0 6 (by decide)

def fact586 : Bound := (w303, base586, 8, w304)

def base587 : List Nat := [w249, w293, w283, w272, w182, w254]

def evidence587 : List (Nat × Nat × Nat) := [(w249, 43, 41), (w293, 45, 41), (w283, 43, 35), (w272, 81, 65), (w182, 43, 11), (w254, 81, 17)]

def cuts587 : List Bound := [fact546, fact555, fact572, fact574]

theorem known587 : Known cuts587 := (extendKnown (bound := fact546) (extendKnown (bound := fact555) (extendKnown (bound := fact572) (extendKnown (bound := fact574) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) lower574) lower572) lower555) lower546)

def n587x0 : Record := ⟨(6, [w249, w293, w283, w272, w182, w254], []), 0x15cc28b215cc0000158c2892158c000028c2289228920000400232a632a6000015e4289a15e4000015a4289215a4000016ea289616ea000016aa289216aa000015ea289415ea000015aa289215aa00002892000028e2159c159c000028c2158c158c000015a4158c158c0000400132c632c6000016aa1590159000004001158c158c000015aa158c158c00004001168e168e0000158c000015b428ca15b4000015a428c215a4000016ba28c616ba000016aa28c216aa000015ba28c415ba000015aa28c215aa000028c2000016aa15a815a8000032e215a415a4000015aa15a415a40000400316a616a6000015a40000400432e432e4000015aa16aa15aa000016aa000015aa⟩

def nodes587 (_ : Nat) : Record := n587x0

def test587 := recordOK w309 w310 cuts587 nodes587

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert587x0 : treeBlock 0 1 test587 = true := by decide +kernel

theorem lower587 : Lower w309 base587 w310 7 := by
  apply rootLower (cap := 6) (witnesses := evidence587) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes587) (by unfold Masked; decide +kernel) known587 cert587x0 0 (by decide)

def fact587 : Bound := (w309, base587, 7, w310)

def base588 : List Nat := [w309, w301, w291, w281, w270, w258, w252]

def evidence588 : List (Nat × Nat × Nat) := [(w309, 81, 80), (w301, 42, 40), (w291, 44, 40), (w281, 42, 34), (w270, 81, 65), (w258, 42, 10), (w252, 81, 17)]

def cuts588 : List Bound := [fact489, fact520, fact548, fact550, fact553, fact554, fact559, fact560, fact561, fact566, fact574, fact575, fact577, fact578, fact579, fact580, fact581, fact582, fact583, fact584, fact585, fact586, fact587]

theorem known588 : Known cuts588 := (extendKnown (bound := fact489) (extendKnown (bound := fact520) (extendKnown (bound := fact548) (extendKnown (bound := fact550) (extendKnown (bound := fact553) (extendKnown (bound := fact554) (extendKnown (bound := fact559) (extendKnown (bound := fact560) (extendKnown (bound := fact561) (extendKnown (bound := fact566) (extendKnown (bound := fact574) (extendKnown (bound := fact575) (extendKnown (bound := fact577) (extendKnown (bound := fact578) (extendKnown (bound := fact579) (extendKnown (bound := fact580) (extendKnown (bound := fact581) (extendKnown (bound := fact582) (extendKnown (bound := fact583) (extendKnown (bound := fact584) (extendKnown (bound := fact585) (extendKnown (bound := fact586) (extendKnown (bound := fact587) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) lower587) lower586) lower585) lower584) lower583) lower582) lower581) lower580) lower579) lower578) lower577) lower575) lower574) lower566) lower561) lower560) lower559) lower554) lower553) lower550) lower548) lower520) lower489)

def n588x0 : Record := ⟨(7, [w286, w295, w303, w281, w270, w258, w252], [(w286, w291, w291), (w295, w301, w301), (w303, w309, w309)]), 0x15291529154b000015091529150b000015291529289200001529152932a60000152915291563000015211529152300001529152928910000152915292891000015291529289200001529152915290000152915292892000015291529162900001529000015291519151b000015291509150b000015211509150b0000152915292d53000015291509150b000015291529158b00001529150915090000152915091509000015291509150b0000152915291609000015090000152915291533000015211529152300001529152928c100001529152928c10000152915291d2900001529152915290000152915291e29000015291529162900001529000015291521152300001529152915a30000152915211521000015291521152100001529152115230000152915291621000015210000152915291529000015291529152a0000152915291629000015291529162a0000152900001529152915290000152915292a530000162900001529⟩

def n588x1 : Record := ⟨(7, [w274, w295, w303, w291, w270, w258, w252], [(w274, w281, w281), (w295, w301, w301), (w303, w309, w309)]), 0x15211521154b000015011521150b000015211521289200001521152132a60000152115211669000015211521162900001521152128910000152115212891000015211521289200001521152115290000152115212892000015211521152300001521000015211511151b000015211501150b000015211505150f000015211501150b000015211501150b000015211521158b0000152115011509000015211501150900001521150115030000152115011503000015010000152115211639000015211521162900001521152128c100001521152128c10000152115211d2900001521152115290000152115211d23000015211521152300001521000015211521162900001521152116a90000152115211629000015211521152900001521152116210000152115211523000015210000152115211529000015211521152a0000152115211523000015211521152400001521000015211521162500001521152115230000152300001529⟩

def n588x2 : Record := ⟨(7, [w263, w295, w303, w291, w281, w258, w252], [(w263, w270, w270), (w295, w301, w301), (w303, w309, w309)]), 0x15291529154b000015091529150b000015291529156300001521152915230000152915291669000015291529162900001529152928910000152915292891000015291529289200001529152915290000152915292882000015291529288200001529000015211509150b0000152915292d5300001529150d150f000015291509150b000015291509150b000015291529158b00001529150915090000152915091509000015291509150b0000152915291d0b0000150900001529152515270000152915211523000015291521152300001529152915a30000152915211521000015291521152100001529152115230000152915291d2300001521000015291529162900001529152916a90000152915291629000015291529152900001529152916290000152915291e29000015290000152915291529000015291529152a0000152915292a4500001529152928c20000152900001529152915290000152915291539000028c100001529⟩

def n588x3 : Record := ⟨(8, [w295, w303, w291, w281, w270, w258, w252], [(w295, w301, w301), (w303, w309, w309)]), 0x152932c632a6154b1529150b2892150b152928c2289228921529400c32a632a615292d532c9a1563152915232892152315292a512a1516691529162928921629152928d12a1528911529400c2892289115292d592892289215291529299415291529400c152938e21d1b151b152928c2150b150b15291523150b150b15292d5332c62d5315291629160d150f15292a51150b150b152932e5150b150b152928d1158c158b15291529160d150915292d59150b15091529400d15291d332cca15331529152328c2152315291e392a4516391529162928c21629152928d12a4528c1152932e528c228c115291d3928c21d291529152929c4152915298002152916291625152715292a511523152315292cd915231523152928d115a415a31529152916251521152933651523152115298001152932e516291629152928d116aa16a91529336516291629152915292b531529152980001529152928d11529152915aa29d3152a1529400c28d1400c⟩

def n588x4 : Record := ⟨(7, [w303, w301, w291, w313, w270, w258, w252], [(w313, w314, w281), (w314, w301, w291), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028c128912892000028d128d132a600001563289b15630000152328911523000028d128952896000028d128912892000028d128932894000028d128912892000028d128912891000028d12891289100002891000028d1151b151b000028c1150b150b00001523150b150b000028d128d12d53000028d1150f150f000028d1150b150b000028d1150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b0000153328cb15330000152328c11523000028d128c528c6000028d128c128c2000028d128c328c4000028d128c128c2000028d128c128c1000028d128c128c1000028c1000028d115271527000028d115231523000028d115231523000028d116251625000028d115231523000028d115a315a300001523000028d128d12a53000028d128d12a51000028d128d12a51000028d128d128d1000028d1000028d128d129d1000028d128d128d1000028d10000400c⟩

def n588x5 : Record := ⟨(7, [w303, w301, w291, w315, w281, w270, w252], [(w315, w314, w258), (w314, w301, w291), (w303, w309, w309)]), 0x28c128912892000028d128d132a6000015632899156300001523289115230000154b28b3154b0000150b2891150b000028d128952896000028d128912892000028d128932894000028d128912892000028d128912891000028d128912891000028910000153328c915330000152328c115230000151b28d1151b0000150b28c1150b000028d128c528c6000028d128c128c2000028d128c328c4000028d128c128c2000028d128c128c1000028d128c128c1000028c10000150b1523150b000028d128d12d53000028d115271527000028d115231523000028d115231523000028d116251625000028d115231523000028d115a315a300001523000028d1150f150f000028d1150b150b000028d1150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b000028d128d12a53000028d128d12a51000028d128d12a51000028d128d128d1000028d1000028d128d129d1000028d128d128d1000028d10000400c⟩

def n588x6 : Record := ⟨(8, [w303, w301, w291, w314, w281, w270, w258, w252], [(w314, w301, w291), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028c128912892000028d128d132a600001563289915630000152328911523000028d128932994000028d128912892000028d128952998000028d128912892000028d128932994000028d128912892000028d128912891000028d12891289100002891000028d1151b151b000028c1150b150b00001523150b150b000028d128d12d53000028d1150b150b000028d128d18005000028d1150f150f000028d1150b150b000028d1150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b0000153328c915330000152328c11523000028d128c329c4000028d128c128c2000028d128c529c8000028d128c128c2000028d128c329c4000028d128c128c2000028d128c128c1000028d128c128c1000028c1000028d115231523000028d128d18004000028d115271527000028d115231523000028d115231523000028d116251625000028d115231523000028d115a315a3000015230000000000000000000000000000000000000000000000000000000000000000000028d128d129d3000028d128d128d1000028d10000000000000000000028d128d12a53000028d128d12b53000028d128d128d1000028d1000028d128d129d3000028d128d128d1000028d10000400c⟩

def n588x7 : Record := ⟨(8, [w303, w301, w291, w281, w316, w270, w258, w252], [(w316, w301, w281), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028c128912892000028d128d132a6000028d128932994000028d128912892000015632899156300001523289115230000166928951669000016292891162900001569289315690000152928911529000028d128912891000028d12891289100002891000028d1151b151b000028c1150b150b000028d1150b150b000028d128d132c600001523150b150b000028d128d12d5300001629150f150f000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b000028d128c329c4000028d128c128c20000153328c915330000152328c115230000163928c516390000162928c116290000153928c315390000152928c11529000028d128c128c1000028d128c128c1000028c1000000000000000000000000000000000000162928d11629000028d128d12a5100000000000000000000000000000000000028d128d129d3000028d128d128d1000028d10000162915271527000028d1152315230000000000000000000028d116271627000028d115231523000028d115a315a300001523000028d128d12b530000152916291529000028d116291629000028d116a916a900001629000028d115291529000028d115a915a9000015290000400c⟩

def n588x8 : Record := ⟨(8, [w303, w301, w291, w281, w270, w317, w258, w252], [(w317, w301, w270), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028d128912892000028d128d132a6000028c328912892000028d128d132a600001563289915630000152328911523000016692895166900001629289116290000157928931d790000153928911d39000028d128912891000028d12891289100002891000028d1150b150b000028d1160d160d000028d1151b151b000028c3150b150b00001523150b150b000028d128d12d5300001629150f150f000028d1150b150b00001539150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b000000000000000000000000000000000000152328d115230000162528d116250000163928d11e390000162928d1162900000000000000000000000000000000000028d128d128d1000028d128d132e5000028d10000153328cb15330000152328c315230000163928c71e390000162928c3162900000000000000000000153928c31539000028d128c328d1000028d128c329c3000028c30000162915271527000028d1152315230000153915231523000028d116251625000028d115231523000028d115a315a300001523000028d128d12a530000153916291629000028d116291629000028d116a916a900001629000028d115391d39000028d115b91db9000015390000400c⟩

def n588x9 : Record := ⟨(7, [w274, w286, w303, w301, w270, w258, w252], [(w274, w281, w281), (w286, w291, w291), (w303, w309, w309)]), 0x15231523154b000015031523150b000015231523289200001523152332a60000152315231569000015211523152900001523152328910000152315232891000015231523289200001523152316290000152315232892000015231523152300001523000015231513151b000015231503150b000015211503150b000015231523160d000015231503150b000015231523158b000015231503150b000015231523160900001523150315030000152315031503000015030000152315231539000015211523152900001523152328c100001523152328c10000152315231e2900001523152316290000152315231d23000015231523152300001523000015231521152900001523152315a90000152315211529000015231523162900001523152115210000152315211521000015210000152315231629000015231523162a0000152315231523000015231523152400001523000015231523152300001523152315270000152300001629⟩

def n588x10 : Record := ⟨(7, [w263, w286, w303, w301, w281, w258, w252], [(w263, w270, w270), (w286, w291, w291), (w303, w309, w309)]), 0x154b1629154b0000150b1629150b00001563162915630000152316291523000015691629156900001529162915290000162916292891000016291629289100001629162928920000162916291629000016291629288200001629162928820000162900001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150b150b00001629158b158b00001629150b150b000016291609160900001629150b150b0000162916291d0b0000150b0000152915231523000016291621162500001629152315230000162915a315a30000162915231523000016291621162100001629152315230000162916291d230000152300001629152915290000162915a915a90000162915291529000016291629162900001629152915290000162916291d29000015290000162916291629000016291629162a0000162916292a4500001629162928c20000162900001629162916290000162916291639000028c100001629⟩

def n588x11 : Record := ⟨(8, [w286, w303, w301, w281, w270, w258, w252], [(w286, w291, w291), (w303, w309, w309)]), 0x162932c632a6154b1629150b2892150b162928c2289228921629400c32a632a616292d532c9a1563162915232892152316292d59299415691629152928921529162928d12a1528911629400c2892289116292a5128922892162916292a1516291629400c162938e21d1b151b162928c2150b150b16291523150b150b16292d5332c62d5316291529150b150b16292d59160d160d162932e5150b150b162928d1158c158b16291629150b150b16292a51160d16091629400d16291d332cca15331629152328c2152316291d3929c415391629152928c21529162928d12a4528c1162932e528c228c116291e3928c21e29162916292a4516291629800a1629152915231523162933651625162516292cd915231523162928d115a415a3162916291523152316292a511625162116298009162929d315291529162928d115aa15a916292b53152915291629162933651629162980001629162928d11629162916aa32e5162a1629400c28d1400c⟩

def n588x12 : Record := ⟨(8, [w286, w303, w301, w291, w281, w270, w258, w252], [(w286, w291, w291), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028c128912892000028d128d132a6000015632899156300001523289115230000166928d12a15000016292891289200001569289315690000152928911529000028d128912891000028d128912891000028d128912892000028d128d12a1500002891000028d1151b151b000028c1150b150b00001523150b150b000028d128d12d5300001629160d160d000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b000028d1150b150b000028d1160d160d0000150b0000153328c915330000152328c115230000163928d12a450000162928c128c20000153928c315390000152928c11529000028d128c128c1000028d128c128c1000028d128c128c2000028d128d12a45000028c10000162916251625000028d1152315230000152915231523000028d116251625000028d115231523000028d115a315a3000028d115231523000028d11625162500001523000028d128d133650000152916291529000028d1162932e5000028d116a928d10000000000000000000000000000000000000000000028d115291529000028d115a915a9000028d115291529000028d128d1336500001529000028d128d128d1000028d128d132e50000400c00000000⟩

def n588x13 : Record := ⟨(7, [w303, w291, w318, w281, w270, w258, w252], [(w318, w301, w285), (w285, w291, w281), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028c128912892000028d128d132a60000156328991563000015232891152300001569289315690000152928911529000028d128952896000028d128912892000028d128912891000028d12891289100002891000028d1151b151b000028c1150b150b00001523150b150b000028d128d12d5300001529150b150b000028d128d12d59000028d1150d150d000028d1150b150b000028d1150b150b000028d1158b158b0000150b0000153328c915330000152328c115230000153928c315390000152928c11529000028d128c528c6000028d128c128c2000028d128c128c1000028d128c128c1000028c10000152915231523000028d128d13365000028d115271527000028d115231523000028d115231523000028d115a315a300001523000028d128d12a53000028d115291529000028d115291529000028d115a915a900001529000028d128d12a51000028d128d128d1000028d10000400c⟩

def n588x14 : Record := ⟨(8, [w303, w301, w285, w291, w281, w270, w258, w252], [(w285, w291, w281), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028c128912892000028d128d132a600001563289915630000152328911523000028d128952896000028d128912892000028d1289d2e1d000028d12891289200001569289315690000152928911529000028d128912891000028d12891289100002891000028d1151b151b000028c1150b150b00001523150b150b000028d128d12d53000028d1150f160d000028d1150b150b000028d1150f160d000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b0000153328c915330000152328c11523000028d128c528c6000028d128c128c2000028d128cd2e4d000028d128c128c20000153928c315390000152928c11529000028d128c128c1000028d128c128c1000028c1000028d1152715270000000000000000000000000000000000000000000000000000152915231523000028d128d13365000028d115231523000028d115a315a30000152300000000000000000000000000000000000028d128d12a530000152928d11529000028d128d12a51000028d128d128d1000028d1000028d128d1800d0000152928d11529000028d128d14016000028d128d128d1000028d1000028d115291529000028d115a915a9000015290000400c⟩

def n588x15 : Record := ⟨(7, [w303, w301, w291, w281, w319, w270, w252], [(w319, w320, w258), (w320, w291, w281), (w303, w309, w309)]), 0x28c128912892000028d128d132a60000154b28b5154b0000150b2891150b000016652899166500001527289116250000166928951669000016292891162900001569289315690000152928911529000028d128912891000028d128912891000028910000151b28d1151b0000150b28c1150b0000153728c916350000152728c116250000163928c516390000162928c116290000153928c315390000152928c11529000028d128c128c1000028d128c128c1000028c100001527150b150b000028d128d12d5300001629150f150f000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b0000162915271527000028d1152715270000152915271529000028d116251625000028d115271625000028d115a716a500001527000028d128d12a530000152916291529000028d116291629000028d116a916a900001629000028d115291529000028d115a915a9000015290000400c⟩

def n588x16 : Record := ⟨(8, [w303, w301, w291, w281, w320, w270, w258, w252], [(w320, w291, w281), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028c128912892000028d128d132a6000028d128952a15000028d128912892000016652899166500001527289116250000166928951669000016292891162900001569289315690000152928911529000028d128912891000028d12891289100002891000028d1151b151b000028c1150b150b000028d1150b150b000028d128d1800f00001527150b150b000028d128d132c600001629150f150f000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b000028d128c52a45000028d128c128c20000153728c916350000152728c116250000163928c516390000162928c116290000153928c315390000152928c11529000028d128c128c1000028d128c128c1000028c100000000000000000000000000000000000000000000000000000000000000000000152928d11529000028d128d14014000028d128d12cd9000028d128d128d1000028d10000000000000000000028d1152715270000152915271529000028d116251625000028d115271625000028d115a716a500001527000028d128d133650000152916291529000028d116291629000028d116a916a900001629000028d115291529000028d115a915a9000015290000400c⟩

def n588x17 : Record := ⟨(7, [w303, w301, w291, w281, w270, w321, w258], [(w321, w322, w252), (w322, w291, w270), (w303, w309, w309)]), 0x28b1154f164d00002891150b150b000028d1151b151b000028c5150b150b00001523150b150b000028d128d12d5300001629150f150f000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b000028c528912892000028d128d132a6000015732899166500001523289115230000167928951e7900001629289116290000157928931d790000152928911529000028d128912891000028d128912891000028910000153328cd15330000152328c515230000163928c516390000162928c516290000153928c715390000152928c51529000028d128c528d1000028d128c52ac5000028c50000162915271527000028d1152315230000152915231523000028d116251625000028d115231523000028d115a315a300001523000028d128d12a530000152916291529000028d116291629000028d116a916a900001629000028d115291529000028d115a915a9000015290000400c⟩

def n588x18 : Record := ⟨(8, [w303, w301, w291, w281, w270, w322, w258, w252], [(w322, w291, w270), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028d128912892000028d128d18011000028c528912892000028d128d132a6000015632899156300001523289115230000167928951e790000163928911e3900001569289315690000152928911529000028d128912891000028d12891289100002891000028d1150f160d000028d1150b150b000028d1151b161d000028c5150b150b00001523150b150b000028d128d12d5300001639150f160d000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b000000000000000000000000000000000000152728d116250000152328d11523000000000000000000000000000000000000153928d11d390000152928d11529000028d128d128d1000028d128d14017000028d10000153328cd16350000152328c5152300000000000000000000163928c516390000153928c71d390000152928c51529000028d128c528d1000028d128c52ac5000028c50000163915271625000028d1152315230000152915231523000028d116251625000028d115231523000028d115a315a300001523000028d128d12a530000152916391529000028d116391e39000028d116b91eb900001639000028d115291529000028d115a915a9000015290000400c⟩

def n588x19 : Record := ⟨(7, [w263, w274, w303, w301, w291, w258, w252], [(w263, w270, w270), (w274, w281, w281), (w303, w309, w309)]), 0x15231523154b000015031523150b000015231523166900001523152316290000152315231569000015211523152900001523152328910000152315232891000015231523289200001523152315230000152315232882000015231523288200001523000015231507150f000015231503150b000015211503150b000015231523160d000015231503150b000015231523158b00001523150315030000152315031503000015231503150b0000152315231d0b000015030000152315232a530000152115231529000015231523162900001523152316a90000152315231621000015231523152300001523152316290000152315231e2900001523000015231521152900001523152315a90000152315211521000015231521152100001523152115290000152315231d2900001521000015231523152300001523152315240000152315232a4500001523152328c20000152300001523152315230000152315231533000028c100001523⟩

def n588x20 : Record := ⟨(8, [w274, w303, w301, w291, w270, w258, w252], [(w274, w281, w281), (w303, w309, w309)]), 0x152332c632a6154b1523150b2892150b152328c2289228921523400c32a632a615232a512a151669152316292892162915232d59299415691523152928921529152328d12a1528911523400c2892289115232d5328922892152315232c9a15231523400c152338e21d1b151b152328c2150b150b15231629160d150f15232a51150b150b15231529150b150b15232d59160d160d152332e5150b150b152328d1158c158b1523152332c6150315232d53150b15031523400d15231e392a4516391523162928c2162915231d3929c415391523152928c21529152328d12a4528c1152332e528c228c115231d3328c21d23152315232cca152315238013152333652b532a531523152916291529152332e516291629152328d116aa16a9152316252a511621152315231629152315238009152329d315291529152328d115aa15a915231523336515211523162515291521152380011523152328d11523152315a42cd915241523400c28d1400c⟩

def n588x21 : Record := ⟨(8, [w274, w303, w301, w291, w281, w270, w258, w252], [(w274, w281, w281), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028c128912892000028d128d132a60000156328d12c9a00001523289128920000166928951669000016292891162900001569289315690000152928911529000028d128912891000028d128912891000028d128912892000028d128d12c9a00002891000028d1151b151b000028c1150b150b00001523150b150b000028d128d132c600001629150f150f000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b000028d128d132c6000028d1150b150b0000150b0000153328d12cca0000152328c128c20000163928c516390000162928c116290000153928c315390000152928c11529000028d128c128c1000028d128c128c1000028d128c128c2000028d128d12cca000028c10000162915271629000028d115232a510000152915231529000028d116253365000028d115232cd9000028d115a328d10000000000000000000000000000000000000000000028d128d12a530000152916291529000028d116291629000028d116a916a9000028d128d12a51000028d11629162900001629000028d115291529000028d115a915a9000028d128d13365000028d11529152900001529000028d128d128d1000028d128d12cd90000400c00000000⟩

def n588x22 : Record := ⟨(8, [w303, w301, w291, w281, w270, w323, w258, w252], [(w323, w281, w270), (w303, w309, w309)]), 0x154b28b1154b0000150b2891150b000028d128912892000028d128d132a6000028c928912892000028d128d132a60000157328991d730000153328911d330000166928951669000016292891162900001569289315690000152928911529000028d128912891000028d12891289100002891000028d1150b150b000028d128d132c6000028d1151b151b000028c9150b150b00001533150b150b000028d128d12d5300001629150f150f000028d1150b150b00001529150b150b000028d1160d160d000028d1150b150b000028d1158b158b0000150b00000000000000000000000000000000000000000000000000000000000000000000162928d11629000028d128d132e20000152928d11529000028d128d13365000028d128d128d1000028d128d132e5000028d100000000000000000000153328c915330000163928cd16390000162928c916290000153928cb15390000152928c91529000028d128c928d1000028d128c92cc9000028c90000162915371629000028d115331d330000152915331529000028d116351e35000028d115331d33000028d115b31db300001533000028d128d12a530000152916291529000028d116291629000028d116a916a900001629000028d115291529000028d115a915a9000015290000400c⟩

def n588x23 : Record := ⟨(8, [w263, w303, w301, w291, w281, w258, w252], [(w263, w270, w270), (w303, w309, w309)]), 0x28c132c632a6154b28c1150b2892150b28c12d532c9a156328c115232892152328c12a512a15166928c116292892162928c12d592994156928c115292892152928c128d12a15289128c1400c2892289128c128c232a6288228c1400c2892288228c1400c28c11523150b150b28c12d5332c62d5328c11629160d150f28c12a51150b150b28c11529150b150b28c12d59160d160d28c132e5150b150b28c128d1158c158b28c138e2150b150b28c128c21d1b1d0b28c1400d28c116291625152728c12a511523152328c115291523152328c133651625162528c12cd91523152328c128d115a415a328c12cca1523152328c128c21d331d2328c1801328c133652b532a5328c115291629152928c132e51629162928c128d116aa16a928c12a451629162928c128c21e391e2928c1800a28c129d31529152928c128d115aa15a928c129c41529152928c128c21d391d2928c1800228c12a4532e52a4528c128c228d128c228c2400c28d1400c⟩

def n588x24 : Record := ⟨(9, [w303, w301, w291, w281, w270, w258, w252], [(w303, w309, w309)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d12a152891400c400c28922891400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5150b150b400d28d1158c158b400d400d80161d332cca15334006152328c2152380121e392a4516394006162928c2162980081d3929c415394014152928c21529401628d12a4528c1401632e528c228c1400680178010162916251527800e2a51152315238007152915231523401433651625162540162cd915231523401628d115a415a380158014800633652b532a534014152916291529401632e516291629401628d116aa16a9800c800b401629d315291529401628d115aa15a940148003400c400c⟩

def n588x25 : Record := ⟨(8, [w309, w301, w324, w291, w281, w270, w258, w252], [(w324, w325, w291), (w325, w309, w301)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a600001563289a15630000152328921523000016692896166900001629289216290000400c28962a960000400c2892289200001569289415690000152928921529000028d1289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b00001523150b150b00002d5332c62d5300001629150f160d00002a51150b150b0000400d150f168e0000400d150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000150b0000153328ca15330000152328c215230000163928c616390000162928c216290000400f28c62ac60000400e28c228c20000153928c415390000152928c21529000028d128c228c2000040162a452a45000028c2000016291527162500002a511523152300004011152716a6000040101523152300001529152315230000401416251625000028d915241524000028d1152315230000152300000000000000000000000000000000000040152a532a53000015291629152900004017162a162a000028d11629162900001629000040164016401600001529401615290000401440164014000028d1401628d100004012000028d3152a152a000028d11529152900001529000028d1⟩

def n588x26 : Record := ⟨(8, [w286, w309, w301, w325, w281, w270, w258, w252], [(w286, w291, w291), (w325, w309, w301)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a60000156316291563000015231629152300001629162928920000162916292a150000156a162915ea0000152a162915aa00001629162928920000162916292a15000016291629289200001629162916290000162900001629151b151b00001629150b150b00001523150b150b0000162916292d5300001629150b150b000016291609160d0000152a150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b0000153316291533000015231629152300001629162928c20000162916292a450000153a162915ba0000152a162915aa00001629162928c20000162916292a450000162916291e29000016291629162900001629000016291523152300001629162116250000152a152315230000162916211625000016291524152400001629152315230000162915231523000016291621162100001523000000000000000000000000000000000000000000000000000000000000000000001629162916aa000016291629162900001629000000000000000000001629152a152a00001629152a15aa00001629162916290000152a00001629162916aa0000162916291629000016290000400c⟩

def n588x27 : Record := ⟨(8, [w274, w309, w301, w325, w291, w270, w258, w252], [(w274, w281, w281), (w325, w309, w301)]), 0x15231523154b000015031523150b000015231523289200001523152332a60000152315231669000015231523162900001523152328920000152315232a1500001523152315ea00001522152315aa00001523152328920000152315232a150000152315232892000015231523152300001523000015231513151b000015231503150b000015231507150f000015231503150b000015231503150b000015231523160d000015221503150b000015231523160d000015231504150c000015231503150b00001523150315030000152315031503000015030000152315231639000015231523162900001523152328c20000152315232a4500001523152315ba00001522152315aa00001523152328c20000152315232a450000152315231d2300001523152315230000152300001523152316aa00001523152316290000152315232b5300001522152315aa00001523152316aa00001523152316290000152315231621000015231523152300001523000000000000000000000000000000000000000000000000000000000000000000001523152315230000152315231625000015230000000000000000000015231522152a000015231522152300001523152215a20000152200001523152315a30000152315231523000015230000400c⟩

def n588x28 : Record := ⟨(8, [w263, w309, w301, w325, w291, w281, w258, w252], [(w263, w270, w270), (w325, w309, w301)]), 0x154b28a2154b0000150b2882150b00001563288a1563000015232882152300001669288616690000162928821629000028c228822892000028c228c22a150000156a288415ea0000152a288215aa000028c228822892000028c228c22a15000028c228822882000028c2288228820000288200001523150b150b000028c228c22d5300001629150f150f000028c2150b150b000028c2150b150b000028c2160d160d0000152a150b150b000028c2160d160d000028c2150c150c000028c2150b150b000028c2150b150b000028c21d0b1d0b0000150b0000162915271527000028c215231523000028c215231523000028c2162516250000152a15231523000028c216251625000028c215241524000028c215231523000028c215231523000028c21d231d2300001523000028c2162a16aa000028c216291629000028c228c22b530000152a162915aa000028c2162a16aa000028c216291629000028c216291629000028c21e291e29000016290000000000000000000000000000000000000000000000000000000000000000000028c228c228c2000028c228c22a45000028c20000000000000000000028c2152a152a000028c2152a15aa000028c21d2a1daa0000152a000028c228c228c2000028c228c229c3000028c20000400c⟩

def n588x29 : Record := ⟨(9, [w309, w301, w325, w291, w281, w270, w258, w252], [(w325, w309, w301)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c400c28922892400c400c2a152a15400c35ea299415ea400c15aa289215aa400c29d328922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d400d150b150b400d400d160d160d400d15aa150b150b400d400d160d160d400d39f3158c150c400d29d3150b150b400d400d40051d332cca15334006152328c2152340051e392a4516394006162928c216294017401728c228c24017400e2a452a4540141dba29c415ba401415aa28c215aa401629d328c228c2401640162a452a454006801c400216291625152740082a511523152340174017152315234017401016251625401415aa1523152340144014162516254016401715a41524401629d3152315234008801b4017401716aa16aa4017801916291629401440152b532b53401415aa162915aa4016401716aa16aa401629d316291629400a801a0000000000000000000000000000000000000000000000000000000000000000401740170000000000000000401640164016152a4014401440164016⟩

def n588x30 : Record := ⟨(8, [w295, w309, w291, w326, w281, w270, w258, w252], [(w295, w301, w301), (w326, w309, w291)]), 0x15291529154b000015091529150b000015291529289200001529152932a60000152915291563000015211529152300001529152928920000152915292d1b00001529152916ea00001529152916aa00001529152928920000152915292a150000152915292892000015291529152900001529000015291519151b000015291509150b000015211509150b0000152915292d5300001529150a158c000015291509150b00001529150d1590000015291509150b00001529150a158c000015291509150b00001529150915090000152915091509000015090000152915291533000015211529152300001529152928c20000152915292d4b00001529152916ba00001529152916aa00001529152928c20000152915292a450000152915291d2900001529152915290000152900001529152215a4000015291521152300001529152515a8000015291521152300001529152215a400001529152115230000152915211521000015291521152100001521000000000000000000000000000000000000000000000000000000000000000000001529152915aa0000152915291529000015290000000000000000000015291529162a00001529152916aa00001529152915290000152900001529152915aa0000152915291529000015290000400c⟩

def n588x31 : Record := ⟨(8, [w286, w309, w301, w326, w281, w270, w258, w252], [(w286, w291, w291), (w326, w309, w291)]), 0x154b162a154b0000150b162a150b0000162a162a28920000162a162a32a600001563162a156300001523162a15230000162a162a289200001629162a2d1b00001569162a156900001529162a15290000162a162a28920000162a162a2a150000162a162a28920000162a162a16aa0000162a0000162a151b151b0000162a150b150b00001523150b150b0000162a162a2d5300001629150c158c0000162a150b150b00001529150b150b0000162a160a160d0000162a150c158c0000162a150b150b0000162a150b150b0000162a160a160d0000150b00001533162a153300001523162a15230000162a162a28c200001629162a2d4b00001539162a153900001529162a15290000162a162a28c20000162a162a2a450000162a162a1eaa0000162a162a16aa0000162a00001629152415a40000162a1523152300001529152315230000162a162216250000162a152415a40000162a152315230000162a152315230000162a16221625000015230000152a162a15aa00001529162915290000000000000000000000000000000000000000000000000000162a16291629000016290000162a152a15aa0000162a152915290000162a152915290000162a162a16aa000015290000162a162a16aa0000162a162a32e5000016aa0000400c⟩

def n588x32 : Record := ⟨(8, [w309, w301, w285, w291, w326, w281, w270, w258, w252], [(w285, w291, w281), (w326, w309, w291)]), 0x154b000000000000150b000000000000289200000000000032a60000000000001563000000000000152300000000000028920000000000002d1b00000000000028960000000000002892000000000000289e00000000000028920000000000001569000000000000152900000000000028920000000000002a1500000000000000000000151b000000000000150b000000000000150b0000000000002d53000000000000150c000000000000150b000000000000150f000000000000150b000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b000000000000000000001533000000000000152300000000000028c20000000000002d4b00000000000028c600000000000028c200000000000028ce00000000000028c20000000000001539000000000000152900000000000028c20000000000002a45000000000000000000001524000000000000152300000000000015270000000000000000000000000000000000000000000000000000000000001523000000000000336500000000000015240000000000001523000000000000000000000000000000000000000000000000000000000000000000000000000000000000152a000000000000152900000000000000000000000000000000000000000000000000000000000000000000000000000000000032e400000000000015290000000000000000000000000000336400000000000000000000400b0000000000001529000000000000401700000000000032e500000000000000000000152a00000000000015290000000000000000⟩

def n588x33 : Record := ⟨(8, [w274, w309, w301, w291, w326, w270, w258, w252], [(w274, w281, w281), (w326, w309, w291)]), 0x15231523154b000015031523150b000015231523289200001523152332a600001523152328920000152315232d1b00001523152316ea00001523152316aa0000152315231569000015211523152900001523152328920000152315232a150000152315232892000015231523152300001523000015231513151b000015231503150b000015231504158c000015231503150b0000152315071590000015231503150b000015211503150b000015231523160d000015231504158c000015231503150b000015231503150300001523150315030000150300001523152328c20000152315232d4b00001523152316ba00001523152316aa0000152315231539000015211523152900001523152328c20000152315232a450000152315231d230000152315231523000015230000000000000000000000000000000000001522152315aa00001521152315290000000000000000000000000000000000001523152315a400001523152315230000152300001523152332e400001521152315290000000000000000000015231523162a000015231523162500001523152315230000152300001523152215aa0000152315211529000015231521152100001523152115210000152100001523152315a40000152315231523000015230000400c⟩

def n588x34 : Record := ⟨(8, [w274, w309, w301, w291, w326, w281, w270, w258, w252], [(w274, w281, w281), (w326, w309, w291)]), 0x154b000000000000150b000000000000289200000000000032a60000000000001563000000000000152300000000000028920000000000002d1b000000000000166a000000000000162a0000000000001569000000000000152900000000000028920000000000002a1500000000000028920000000000002c9a00000000000000000000151b000000000000150b000000000000150b0000000000002d53000000000000150c000000000000150b000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b00000000000032c6000000000000150b000000000000000000001533000000000000152300000000000028c20000000000002d4b000000000000163a000000000000162a0000000000001539000000000000152900000000000028c20000000000002a4500000000000028c20000000000002cca0000000000000000000015240000000000001523000000000000152700000000000015230000000000001523000000000000162500000000000015240000000000001523000000000000000000000000000000000000000000000000000000000000000000000000000000000000152a000000000000152900000000000000000000000000000000000000000000401700000000000040110000000000000000000032e400000000000015290000000000000000000000000000162a00000000000032e2000000000000162a00000000000000000000152a0000000000001529000000000000336500000000000015290000000000000000000032e500000000000040160000000000000000⟩

def n588x35 : Record := ⟨(7, [w309, w301, w291, w327, w281, w270, w258, w252], [(w327, w326, w323), (w323, w281, w270), (w326, w309, w291)]), 0x154b000000000000150b000000000000289200000000000032a60000000000001563000000000000152300000000000028920000000000002d1b000000000000166a000000000000162a0000000000001569000000000000152900000000000028920000000000002a1500000000000000000000151b000000000000150b000000000000150b0000000000002d53000000000000150c000000000000150b000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b000000000000000000001533000000000000152300000000000028ca0000000000002d4b000000000000163a000000000000162a0000000000001539000000000000152900000000000028ca0000000000002a4d000000000000000000001534000000000000152300000000000015270000000000001523000000000000152300000000000016350000000000001524000000000000152300000000000000000000162a00000000000032e2000000000000152a0000000000001529000000000000401700000000000032e50000000000000000000032e40000000000001529000000000000162a000000000000162a00000000000000000000152a00000000000015290000000000000000⟩

def n588x36 : Record := ⟨(8, [w309, w301, w291, w326, w281, w270, w323, w258, w252], [(w323, w281, w270), (w326, w309, w291)]), 0x154b000000000000150b000000000000289200000000000032a6000000000000289200000000000032a60000000000001573000000000000153300000000000028920000000000002d1b000000000000166a000000000000162a0000000000001569000000000000152900000000000028920000000000002a1500000000000000000000150b00000000000032c6000000000000151b000000000000150b000000000000150b0000000000002d53000000000000150c000000000000150b000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b00000000000000000000000000000000000000000000000000000000000000000000000000000000000040170000000000008023000000000000162a00000000000032e200000000000015290000000000003365000000000000401700000000000032e5000000000000000000000000000000000000153300000000000028ca0000000000002d4b000000000000163a000000000000162a0000000000001539000000000000152900000000000028ca0000000000002a4d00000000000000000000153400000000000015330000000000001537000000000000153300000000000015290000000000001635000000000000153400000000000015330000000000000000000000000000000000000000000000000000152a0000000000001529000000000000000000000000000000000000000000000000000032e400000000000015290000000000000000000000000000162a00000000000000000000152a00000000000015290000000000000000⟩

def n588x37 : Record := ⟨(8, [w263, w309, w301, w291, w326, w281, w258, w252], [(w263, w270, w270), (w326, w309, w291)]), 0x154b28a2154b0000150b2882150b00001563288a15630000152328821523000028c228822892000028c228c22d1b0000166a288616ea0000162a288216aa00001569288415690000152928821529000028c228822892000028c228c22a15000028c228822882000028c2288228820000288200001523150b150b000028c228c22d53000028c2150c158c000028c2150b150b0000162a150f1590000028c2150b150b00001529150b150b000028c2160d160d000028c2150c158c000028c2150b150b000028c2150b150b000028c21d0b1d0b0000150b000028c2152415a4000028c2152315230000162a152715a8000028c2152315230000152915231523000028c216251625000028c2152415a4000028c215231523000028c215231523000028c21d231d2300001523000000000000000000000000000000000000152a28c215aa0000152928c2152900000000000000000000000000000000000028c228c228c2000028c228c22d4b000028c2000028c228c232e400001529162a15290000000000000000000028c2162a162a000028c2162a16aa000028c21e2a1eaa0000162a000028c2152a15aa000028c215291529000028c215291529000028c21d291d2900001529000028c228c228c2000028c228c22a45000028c20000400c⟩

def n588x38 : Record := ⟨(9, [w309, w301, w291, w326, w281, w270, w258, w252], [(w326, w309, w291)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c400c28922892400c400c2d1b2d1b400c32e22a1516ea400c16aa289216aa400c2d5929941569400c152928921529400c32e528922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d400d158c158c400d400d150b150b400d16aa160d1590400d400d150b150b400d1529150b150b400d2d59160d160d400d32e5158c158c400d400d150b150b400d400d80241d332cca15334006152328c215234017401728c228c24017400e2d4b2d4b40131eba2a4516ba400616aa28c216aa400b1d3929c415394014152928c215294016401728c228c2401632e52a452a45400680254017401715a415a44017401015231523401316aa162515a8802032e215231523400b15291523152340143365162516254016401715a415a4401632e5152315238022802100000000000000000000000000000000401715aa401715aa401415294014152900000000000000000000000000000000401740174013336533e432e44014152916aa15290000000000000000401640164016162a4013801f4016401715aa15aa401632e5152915294014801e40164016⟩

def n588x39 : Record := ⟨(8, [w295, w309, w291, w281, w328, w270, w258, w252], [(w295, w301, w301), (w328, w309, w281)]), 0x15291529154b000015091529150b000015291529289200001529152932a600001529152928920000152915292a1500001529152915e400001522152915a40000152915291669000015291529162900001529152928920000152915292a150000152915292892000015291529152900001529000015291519151b000015291509150b000015291509150b0000152915293347000015221509150b00001529152932c600001529150d150f000015291509150b00001529150a150c000015291509150b000015291509150900001529150915090000150900001529152928c20000152915292a4500001529152915b400001522152915a40000152915291639000015291529162900001529152928c20000152915292a450000152915291d290000152915291529000015290000000000000000000000000000000000001529152916290000152915292a5100000000000000000000000000000000000015291529152900001529152933650000152900001529152615a800001529152215a400000000000000000000152915221524000015291522152900001529152215a200001522000015291529162a0000152915291629000015291529162900001529152915290000152900001529152915a90000152915291529000015290000400c⟩

def n588x40 : Record := ⟨(8, [w286, w309, w301, w281, w328, w270, w258, w252], [(w286, w291, w291), (w328, w309, w281)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a600001629162928920000162916292a1500001564162915e400001524162915a40000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629151b151b00001629150b150b00001629150b150b000016291629334700001524150b150b00001629162932c600001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b00001629162928c20000162916292a4500001534162915b400001524162915a40000153916291539000015291629152900001629162928c20000162916292a450000162916291e2900001629162916290000162900000000000000000000000000000000000015291629152900001629162933650000000000000000000000000000000000001629162916290000162916292a5100001629000015291524152900001629162216a60000000000000000000016291524152400001629152415a400001629162216a20000152400001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x41 : Record := ⟨(8, [w309, w301, w329, w291, w281, w270, w258, w252], [(w329, w291, w328), (w328, w309, w281)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a600001563289a1563000015232892152300002a5128962a150000400c289228920000400c28962a960000400c2892289200001569289415690000152928921529000028d1289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b00001523150b150b00002d5332c62d5300002a71150f160d00002a51150b150b0000400d150f160d0000400d150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000150b0000153328ca15330000152328c2152300002a5128c62a450000336328c228c20000400f28c62ac60000400e28c228c20000153928c415390000152928c21529000028d128c228c2000040162a452a45000028c200002a591527152700002a511523152300004016152816a60000401615231523000015291523152300003365162616a6000028d915241524000028d1152315230000152300000000000000000000000000000000000033652a532a53000015292a5115290000401733643364000028d12a5128d100002a51000040124015401500001529401415290000401740164017000028d1401628d100004012000028d3152a152a000028d11529152900001529000028d1⟩

def n588x42 : Record := ⟨(8, [w274, w309, w301, w291, w328, w270, w258, w252], [(w274, w281, w281), (w328, w309, w281)]), 0x15241524154b000015041524150b000015241524289200001524152432a600001524152428920000152315242a15000015241524166900001524152416290000152415241569000015221524152900001524152428920000152415242a15000015241524289200001524152415a400001524000015241514151b000015241504150b000015231504150b0000152415243347000015241508150f000015241504150b000015221504150b000015241524160d000015241504150c000015241504150b0000152415041584000015241504150b0000150400001524152428c20000152315242a45000015241524163900001524152416290000152415241539000015221524152900001524152428c20000152415242a450000152415241da400001524152415a40000152400001524152416290000152415232a51000015221523152900001524152433650000000000000000000000000000000000000000000000000000152415231523000015230000152415242a530000152215241529000015241524162a000015241524162900001524152416a200001524152415a400001524000015241522152a000015241522152900001524152215a200001524152215290000152200001524152415a40000152415242cd9000015a40000400c⟩

def n588x43 : Record := ⟨(8, [w263, w309, w301, w291, w281, w328, w258, w252], [(w263, w270, w270), (w328, w309, w281)]), 0x154b28a2154b0000150b2882150b000028c228822892000028c228c22a1500001564288a15e400001524288215a40000166928861669000016292882162900001569288415690000152928821529000028c228822892000028c228c22a15000028c228822882000028c22882288200002882000028c2150b150b000028c228c2334700001524150b150b000028c228c232c600001629150f150f000028c2150b150b00001529150b150b000028c2160d160d000028c2150c150c000028c2150b150b000028c2150b150b000028c21d0b1d0b0000150b000000000000000000000000000000000000162928c21629000028c228c22a510000152928c21529000028c228c2336500000000000000000000000000000000000028c228c228c2000028c228c22a45000028c200001629152815a8000028c2152415a40000152915241529000028c2162616a60000000000000000000028c215241524000028c2152415a4000028c21d241da400001524000028c228c22a530000152916291529000028c2162a162a000028c216291629000028c216291629000028c21e291e2900001629000028c2152a152a000028c215291529000028c215291529000028c21d291d2900001529000028c228c228c2000028c228c22a45000028c20000400c⟩

def n588x44 : Record := ⟨(9, [w309, w301, w291, w281, w328, w270, w258, w252], [(w328, w309, w281)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c400c28922892400c400c2a152a15400c35e42c9a15e4400c15a4289215a4400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c2cd928922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d400d150b150b400d400d33473347400d15a4150b150b400d400d32c632c6400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d3cf9158c150c400d2cd9150b150b400d400d4017401728c228c24017400e2a452a4540111db42cca15b4401015a428c215a440031e392a4516394006162928c21629400b1d3929c415394014152928c2152940162cd928c228c2401640162a452a454006802b00000000000000000000000000000000401716294017162940172a5180292a514017152940171529401433654014336500000000000000000000000000000000401740174011162916a615a840102a5115a415a44008152915a415294014336516a616a6000000000000000040164016401615244010802a400b33652b532a5340141529162915294016401716aa162a40162cd916291629400780284016401715aa152a40162cd9152915294014802740164016⟩

def n588x45 : Record := ⟨(8, [w295, w309, w291, w281, w270, w330, w258, w252], [(w295, w301, w301), (w330, w309, w270)]), 0x15291529154b000015091529150b00001529152928920000152915293327000015291529289200001529152932a6000015291529156300001521152915230000152915291669000015291529162900001529152928920000152915292a15000015291529289200001529152915290000152900001529150a158c000015291509150b000015291519159c000015291509150b000015211509150b0000152915292d5300001529150d150f000015291509150b00001529150a158c000015291509150b00001529150915090000152915091509000015090000000000000000000000000000000000001522152915a4000015211529152300001529152916aa00001529152916290000000000000000000000000000000000001529152915aa00001529152915290000152900001529152915b4000015211529152300001529152916ba000015291529162900000000000000000000152915292a460000152915291d390000152915291529000015290000152915251527000015291521152300001529152215a40000152915211523000015291521152100001529152115210000152100001529152916aa0000152915291629000015291529162900001529152915290000152900001529152915aa0000152915291529000015290000400c⟩

def n588x46 : Record := ⟨(8, [w286, w309, w301, w281, w270, w330, w258, w252], [(w286, w291, w291), (w330, w309, w270)]), 0x154b1629154b0000150b1629150b00001629162928920000162916293327000016291629289200001629162932a6000015631629156300001523162915230000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629150c158c00001629150b150b00001629151b159c00001629150b150b00001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150c158c00001629150b150b00001629150b150b00001629160916090000150b0000000000000000000000000000000000001524162915a400001523162915230000152a162915aa00001529162915290000000000000000000000000000000000001629162916aa00001629162916290000162900001533162915b4000015231629152300001539162915ba000015291629152900000000000000000000162916292a460000162916291e390000162916291629000016290000152915231523000016291621162500001629152415a40000162915231523000016291523152300001629162116210000152300001629152a15aa0000162915291529000016291529152900001629162916290000152900001629162916aa0000162916291629000016290000400c⟩

def n588x47 : Record := ⟨(8, [w274, w309, w301, w291, w270, w330, w258, w252], [(w274, w281, w281), (w330, w309, w270)]), 0x15231523154b000015031523150b00001523152328920000152315233327000015231523289200001523152332a6000015231523166900001523152316290000152315231569000015211523152900001523152328920000152315232a150000152315232892000015231523152300001523000015231504158c000015231503150b000015231513159c000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231504158c000015231503150b00001523150315030000152315031503000015030000000000000000000000000000000000001523152316aa000015231523162900001522152315aa00001521152315290000000000000000000000000000000000001523152315a400001523152315230000152300001523152316ba000015231523162900001523152315ba000015211523152900000000000000000000152315232a460000152315231d330000152315231523000015230000152315232a53000015211523152900001523152316aa0000152315231629000015231523162100001523152315230000152300001523152215aa0000152315211529000015231521152100001523152115210000152100001523152315a40000152315231523000015230000400c⟩

def n588x48 : Record := ⟨(9, [w309, w301, w291, w281, w270, w330, w258, w252], [(w330, w309, w270)]), 0x400c32c632a6154b400c150b2892150b400c400c28922892400c400c33273327400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d400d158c158c400d400d150b150b400d38e21d1b159c400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d38f1158c158c400d28d1150b150b400d400d00000000000000000000000000000000401715a4401715a44017152340101523401716aa401716aa4017162940061629401715aa401715aa40141529401415290000000000000000000000000000000040174017400f1d332cca15b4400e152328c21523400f1e392ac616ba400e162928c21629400f1d3929c415ba4014152928c2152900000000000000004016401640162a46400e400f400316291625152740042a5115231523400b152915231523401433651625162540162cd915a415a4401628d1152315234003802f400b33652b532a5340141529162915294016401716aa16aa401628d1162916294004802e401629d315aa15aa401628d1152915294014802d40164016⟩

def n588x49 : Record := ⟨(7, [w274, w286, w295, w309, w270, w258, w252], [(w274, w281, w281), (w286, w291, w291), (w295, w301, w301)]), 0x15211521154b000015011521150b000015211521289200001521152132a600001521152128920000152115212a1500001521152128920000152115211529000015211521289200001521152116290000152115212892000015211521152300001521000015211511151b000015211501150b000015211502150c000015211501150b00001521150115090000152115011509000015211501150b0000152115211609000015211501150300001521150115030000150100001521152128c20000152115212a450000152115211d2900001521152115290000152115211e2900001521152116290000152115211d2300001521152115230000152100001521152115a9000015211521152900001521152116a9000015211521162900001521152115a300001521152115230000152100001521152115290000152115212a530000152115211625000015211521152300001523000015211521152300001521152115270000152100001529⟩

def n588x50 : Record := ⟨(7, [w263, w286, w295, w309, w281, w258, w252], [(w263, w270, w270), (w286, w291, w291), (w295, w301, w301)]), 0x15291529154b000015091529150b0000152915291563000015211529152300001529152928920000152915292a1500001529152928920000152915291529000015291529289200001529152916290000152915292882000015291529288200001529000015211509150b0000152915292d5300001529150a150c000015291509150b00001529150915090000152915091509000015291509150b0000152915291609000015291509150b0000152915291d0b0000150900001529152215240000152915211523000015291521152100001529152115210000152915211523000015291529162100001529152115230000152915291d230000152100001529152915a9000015291529152900001529152916a9000015291529162900001529152928c100001529152928c10000152900001529152915290000152915292a530000152915291529000015291529153900001629000015291529162900001529152916390000152900001529⟩

def n588x51 : Record := ⟨(8, [w286, w295, w309, w281, w270, w258, w252], [(w286, w291, w291), (w295, w301, w301)]), 0x152932c632a6154b1529150b2892150b152928c2289228921529400c32a632a615292d532c9a15631529152328921523152928d1289228921529400c2a152a1515292d5928922892152915292994152915292a5128922892152916292a1516291529400c152938e21d1b151b152928c2150b150b15291523150b150b15292d5332c62d53152932e5158c150c152928d1150b150b15291529160d150915292d59150b150915291629150b150b15292a51160d16091529400d15291d332cca15331529152328c21523152928d128c228c2152932e52a452a4515291d3928c21d291529152929c4152915291e3928c21e29152916292a4516291529803215292cd915a41524152928d11523152315291529162515211529336515231521152916291523152315292a511625162115298031152915aa28d115a91529152929d31529152916aa28d116a91529162932e5162915298000152916291529152915292b5333652a531629400c1529400c⟩

def n588x52 : Record := ⟨(8, [w286, w295, w309, w291, w281, w270, w258, w252], [(w286, w291, w291), (w295, w301, w301)]), 0x15291529154b000015091529150b000015291529289200001529152932a6000015291529156300001521152915230000152915292a15000015291529289200001529152928920000152915292a150000152915292892000015291529152900001529152928920000152915292a1500001529000015291519151b000015291509150b000015211509150b0000152915292d53000015291529160d000015291509150b00001529150a150c000015291509150b00001529150915090000152915091509000015291509150b000015291529160d00001509000015291529153300001521152915230000152915292a4500001529152928c200001529152928c20000152915292a450000152915291d29000015291529152900001529152928c20000152915292a4500001529000015291529162500001529152115230000152915221524000015291521152300001529152115210000152915211521000015291521152300001529152916250000152100001529152932e500001529152928d100001529152933650000152915291529000000000000000000000000000000000000000000001529152915a9000015291529152900001529152928d100001529152932e500001529000015291529152900001529152933650000400c00000000⟩

def n588x53 : Record := ⟨(7, [w295, w309, w291, w281, w319, w270, w252], [(w319, w320, w258), (w320, w291, w281), (w295, w301, w301)]), 0x15291529289200001529152932a6000015291529154b000015091529150b000015291529166500001525152916250000152915291669000015291529162900001529152928920000152915292a150000152915292892000015291529152900001529000015191529151b000015091529150b000015291529163500001525152916250000152915291639000015291529162900001529152928c20000152915292a450000152915291d29000015291529152900001529000015251509150b0000152915292d5300001529150d150f000015291509150b00001529150a150c000015291509150b000015291509150900001529150915090000150900001529152515270000152915251527000015291526162600001529152516250000152915251529000015291525172500001525000015291529162a0000152915291629000015291529162900001529152915290000152900001529152915a90000152915291529000015290000400c⟩

def n588x54 : Record := ⟨(8, [w295, w309, w291, w281, w320, w270, w258, w252], [(w320, w291, w281), (w295, w301, w301)]), 0x15291529154b000015091529150b000015291529289200001529152932a60000152915292a150000152915292892000015291529166500001525152916250000152915291669000015291529162900001529152928920000152915292a150000152915292892000015291529152900001529000015291519151b000015291509150b000015291509150b0000152915298035000015251509150b00001529152932c600001529150d150f000015291509150b00001529150a150c000015291509150b00001529150915090000152915091509000015090000152915292a4500001529152928c2000015291529163500001525152916250000152915291639000015291529162900001529152928c20000152915292a450000152915291d2900001529152915290000152900000000000000000000000000000000000000000000000000000000000000000000152915292cd900001529152928d1000015291529152900001529152940150000152900000000000000000000152915251527000015291526162600001529152516250000152915251529000015291525172500001525000015291529162a0000152915291629000015291529162900001529152915290000152900001529152915a90000152915291529000015290000400c⟩

def n588x55 : Record := ⟨(7, [w295, w291, w331, w281, w270, w258, w252], [(w331, w309, w273), (w273, w291, w270), (w295, w301, w301)]), 0x15291529154b000015091529150b000015291529289200001529152932a60000152915291563000015211529152300001529152928920000152915292d1b000015291529166900001529152916290000152915292892000015291529152900001529000015291519151b000015291509150b000015211509150b0000152915292d5300001529150a150c000015291509150b00001529150d150f000015291509150b00001529150915090000152915091509000015090000152915291533000015211529152300001529152928c20000152915292d4b000015291529163900001529152916290000152915291d2900001529152915290000152900001529152215240000152915211523000015291525152700001529152115230000152915211521000015291521152100001521000015291529162a000015291529162900001529152915a900001529152915290000152900001529152916290000152915291529000015290000400c⟩

def n588x56 : Record := ⟨(8, [w295, w309, w273, w291, w281, w270, w258, w252], [(w273, w291, w270), (w295, w301, w301)]), 0x15291529154b000015091529150b000015291529289200001529152932a600001529152915630000152115291523000015291529166900001529152916290000152915292a15000015291529289200001529152928920000152915292a150000152915292892000015291529152900001529000015291519151b000015291509150b000015211509150b0000152915292d5300001529150d150f000015291509150b00001529151d1e1d000015291509150b00001529150a150c000015291509150b000015291509150900001529150915090000150900001529152915330000152115291523000015291529163900000000000000000000000000000000000000000000000000001529152928c20000152915292d4b0000152915291d29000015291529152900001529000015291525152700001529152115230000152915291e35000015291521152300001529152215240000152915211523000015291521152100001529152115210000152100000000000000000000000000000000000015291529162a00001529152916290000152915291629000015291529152900001529000015291529803700001529152928d1000015291529401400001529152915290000152900001529152915a90000152915291529000015290000400c⟩

def n588x57 : Record := ⟨(7, [w295, w309, w291, w281, w270, w321, w258], [(w321, w322, w252), (w322, w291, w270), (w295, w301, w301)]), 0x15291529164d000015291509150b000015291519151b000015291509150b000015211509150b0000152915292d5300001529150d150f000015291509150b00001529150a150c000015291509150b0000152915091509000015291509150900001509000015291529289200001529152932a6000015291529166500001521152915230000152915291e79000015291529162900001529152928920000152915292a150000152915292892000015291529152900001529000015291529153300001521152915230000152915291639000015291529162900001529152928d10000152915292a450000152915291d2900001529152915290000152900001529152515270000152915211523000015291522152400001529152115230000152915211521000015291521152100001521000015291529162a0000152915291629000015291529162900001529152915290000152900001529152915a90000152915291529000015290000400c⟩

def n588x58 : Record := ⟨(8, [w295, w309, w291, w281, w270, w322, w258, w252], [(w322, w291, w270), (w295, w301, w301)]), 0x15291529154b000015091529150b00001529152928920000152915298039000015291529289200001529152932a6000015291529156300001521152915230000152915291e790000152915291e3900001529152928920000152915292a15000015291529289200001529152915290000152900001529150d160d000015291509150b000015291519161d000015291509150b000015211509150b0000152915292d5300001529150d160d000015291509150b00001529150a150c000015291509150b000015291509150900001529150915090000150900000000000000000000000000000000000015251529162500001521152915230000000000000000000000000000000000001529152928d100001529152940160000152915291d39000015291529152900001529000015291529163500001521152915230000000000000000000015291529163900001529152928d10000152915292a450000152915291d39000015291529152900001529000015291525162500001529152115230000152915221524000015291521152300001529152115210000152915211521000015210000152915291e3a0000152915291e390000152915291e3900001529152915290000152900001529152915a90000152915291529000015290000400c⟩

def n588x59 : Record := ⟨(7, [w263, w274, w295, w309, w291, w258, w252], [(w263, w270, w270), (w274, w281, w281), (w295, w301, w301)]), 0x15211521154b000015011521150b0000152115211669000015211521162900001521152128920000152115212a1500001521152128920000152115211529000015211521289200001521152115230000152115212882000015211521288200001521000015211505150f000015211501150b000015211502150c000015211501150b0000152115011509000015211501150900001521150115030000152115011503000015211501150b0000152115211d0b00001501000015211521162a0000152115211629000015211521162900001521152115290000152115211621000015211521152300001521152116290000152115211e290000152100001521152115a9000015211521152900001521152115a3000015211521152300001521152128c100001521152128c100001521000015211521162500001521152115230000152115211529000015211521153900001523000015211521152300001521152115330000152900001521⟩

def n588x60 : Record := ⟨(8, [w274, w295, w309, w291, w270, w258, w252], [(w274, w281, w281), (w295, w301, w301)]), 0x152132c632a6154b1521150b2892150b152128c2289228921521400c32a632a615212a512a1516691521162928921629152128d1289228921521400c2a152a1515212d5928922892152115292994152915212d5328922892152115232c9a15231521400c152138e21d1b151b152128c2150b150b15211629160d150f15212a51150b150b152132e5158c150c152128d1150b150b15211529160d150915212d59150b15091521152332c6150315212d53150b15031521400d15211e392a4516391521162928c21629152128d128c228c2152132e52a452a4515211d3928c21d291521152929c4152915211d3328c21d23152115232cca15231521803b152132e516aa162a152128d1162916291521336516291629152115292b531529152116252a511621152115231629152315218031152115aa28d115a91521152929d31529152115a428d115a3152115232cd9152315218001152116253365162515211523152915231523400c1529400c⟩

def n588x61 : Record := ⟨(8, [w295, w309, w291, w281, w270, w323, w258, w252], [(w323, w281, w270), (w295, w301, w301)]), 0x15291529154b000015091529150b000015291529289200001529152932a6000015291529289200001529152932a60000152915291d730000152915291d330000152915291669000015291529162900001529152928920000152915292a150000152915292892000015291529152900001529000015291509150b00001529152932c6000015291519151b000015291509150b000015291509150b0000152915292d5300001529150d150f000015291509150b00001529150a150c000015291509150b00001529150915090000152915091509000015090000000000000000000000000000000000000000000000000000000000000000000015291529162900001529152932e200001529152928d100001529152932e50000152915291529000015291529336500001529000000000000000000001529152915330000152915291639000015291529162900001529152928d10000152915292d4b0000152915291d2900001529152915290000152900001529152916290000152915291d330000152915291d340000152915291d3300001529152915290000152915291d3100001529000015291529162a0000152915291629000015291529162900001529152915290000152900001529152915a90000152915291529000015290000400c⟩

def n588x62 : Record := ⟨(8, [w263, w295, w309, w291, w281, w258, w252], [(w263, w270, w270), (w295, w301, w301)]), 0x152932c632a6154b1529150b2892150b15292d532c9a1563152915232892152315292a512a1516691529162928921629152928d1289228921529400c2a152a1515292d59289228921529152929941529152928c232a628821529400c289228821529400c15291523150b150b15292d5332c62d5315291629160d150f15292a51150b150b152932e5158c150c152928d1150b150b15291529160d150915292d59150b1509152938e2150b150b152928c21d1b1d0b1529400d152916291625152715292a511523152315292cd915a41524152928d1152315231529152916251521152933651523152115292cca15231523152928c21d331d231529803b152932e516aa162a152928d1162916291529336516291629152915292b53152915292a4516291629152928c21e391e2915298032152915aa28d115a91529152929d31529152928c232e528c115292a4528d128c115298002152928c215291529152929c41d39153928c2400c1529400c⟩

def n588x63 : Record := ⟨(8, [w263, w295, w309, w291, w281, w270, w258, w252], [(w263, w270, w270), (w295, w301, w301)]), 0x15291529154b000015091529150b000015291529289200001529152932a6000015291529156300001521152915230000152915291669000015291529162900001529152928920000152915292a150000152915292892000015291529152900001529152932a60000152915292892000015290000152915291d1b000015291509150b000015211509150b0000152915292d5300001529150d150f000015291509150b00001529150a150c000015291509150b00001529150915090000152915091509000015291509150b0000152915291d1b000015090000152915291d3300001521152915230000152915291e39000015291529162900001529152928d100001529152932e50000152915291d390000152915291529000000000000000000000000000000000000000000001529152515270000152915211523000015291522152400001529152115230000152915211521000015291521152100001529152115230000152915291d3300001521000015291529162a00001529152916290000152915291629000015291529152900001529152916290000152915291e390000152900001529152915a9000015291529152900001529152932e500001529152928d10000152900001529152915290000152915291d390000400c00000000⟩

def n588x64 : Record := ⟨(9, [w295, w309, w291, w281, w270, w258, w252], [(w295, w301, w301)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c28d128922892400c400c2a152a15400c2d5928922892400c152929941529400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d32e5158c150c400d28d1150b150b400d1529160d1509400d2d59150b1509400d400d803d1d332cca15334008152328c21523803a1e392a4516398038162928c21629802d28d128c228c2401632e52a452a4540141d3928c21d294014152929c41529803f803e803616291625152740082a511523152380272cd915a41524401628d115231523401415291625152140143365152315214008803c801e32e516aa162a401628d1162916294014336516291629401415292b53152980348033401415aa28d115a94016152929d3152940168003400c400c⟩

def n588x65 : Record := ⟨(7, [w286, w309, w301, w313, w270, w258, w252], [(w313, w314, w281), (w286, w291, w291), (w314, w301, w291)]), 0x154b28b2154b0000150b2892150b000028c22892289200002a512a5132a600001563289c1563000015232892152300002a512894289400002a5128922892000028d12892289200002a512a112a1500002a512892289200002a512a112a1100002892000028e2151b151b000028c2150b150b00001523150b150b00002a512a512d5300002a51150b150b00002a51160b160d000028f1150c150c000028d1150b150b00002a51150b150b00002a51160b160d0000150b0000153328cc15330000152328c2152300002a5128c428c400002a5128c228c2000028d128c228c200002a512a412a4500002a5128c228c200002a512a412a41000028c200002a511523152300002a511621162500002a5115241524000028d11523152300002a511523152300002a511621162100001523000028d32a5128d3000028d12a5128d100002a512a512b5100002a512a512a5100002a5100002a5128d128d100002a512a512a51000028d10000400c⟩

def n588x66 : Record := ⟨(7, [w286, w309, w301, w315, w281, w270, w252], [(w315, w314, w258), (w286, w291, w291), (w314, w301, w291)]), 0x28c22892289200002a512a5132a600001563289a156300001523289215230000154b28b4154b0000150b2892150b00002a512894289400002a5128922892000028d12892289200002a512a112a1500002a512892289200002a512a112a11000028920000153328ca15330000152328c215230000151b28e4151b0000150b28c2150b00002a5128c428c400002a5128c228c2000028d128c228c200002a512a412a4500002a5128c228c200002a512a412a41000028c20000150b1523150b00002a512a512d5300002a511523152300002a5116231625000028d915241524000028d11523152300002a511523152300002a51162316250000152300002a51150b150b00002a511609160d000028f3150c150c000028d1150b150b00002a51150b150b00002a51160916090000150b000028d32a5128d3000028d12a5128d100002a512a512b5100002a512a512a5100002a5100002a5128d128d100002a512a512a51000028d10000400c⟩

def n588x67 : Record := ⟨(8, [w286, w309, w301, w314, w281, w270, w258, w252], [(w286, w291, w291), (w314, w301, w291)]), 0x154b28b2154b0000150b2892150b000028c22892289200002a532a5332a600001563289a156300001523289215230000166928942994000016292892289200002a532894299400002a5328922892000028d12892289200002a532a132a1500002a532892289200002a532a132a1500002892000028e2151b151b000028c2150b150b00001523150b150b00002a532a532d5300001629150b150b00002a512a53804200002a53150b150b00002a53160b160d000028f1150c150c000028d1150b150b00002a53150b150b00002a53160b160d0000150b0000153328ca15330000152328c215230000163928c429c40000162928c228c200002a5328c429c400002a5328c228c2000028d128c228c200002a532a432a4500002a5328c228c200002a532a432a45000028c2000016291523152300002a512a53804100002a531523152300002a5316231625000028d915241524000028d11523152300002a531523152300002a53162316250000152300000000000000000000000000000000000028d3162a29d3000028d1162928d1000000000000000000002a531629162900001629000028d32a5329d3000028d12a5328d100002a532a532b5300002a532a53336500002b5300002a5328d128d100002a532a532b53000028d10000400c⟩

def n588x68 : Record := ⟨(8, [w309, w301, w314, w281, w320, w270, w258, w252], [(w320, w291, w281), (w314, w301, w291)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a600002a53289629980000400c2892289200001665289a166500001527289215270000166928941669000016292892162900003365289429940000400c28922892000028d1289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b00002a73150b150b00002a5340132b5300001527150b150b0000400d32c632c600001629150b150b00002a5940152e5900003365150b150b0000400d160b160b000028f1150c150c000028d1150b150b0000150b00002a5328c629c8000032e428c228c20000153728ca15370000152728c215270000163928c416390000162928c216290000401528c429c40000336528c228c2000028d128c228c2000032e52a452a45000028c200000000000000000000000000000000000016292a5316290000401440144014000033652a532a53000040142a532a53000028d932e42cd9000028d12a5328d100002a53000016291527152700002a5940152a5900004015152715270000336516251625000028d915281528000028d1152715270000152700000000000000000000000000000000000028d3162a162a000028d11629162900001629000028d3401529d3000028d1336528d100003365000028d1⟩

def n588x69 : Record := ⟨(7, [w263, w309, w301, w291, w313, w258, w252], [(w263, w270, w270), (w313, w314, w281), (w314, w301, w291)]), 0x154b28a2154b0000150b2882150b00001563288c15630000152328821523000028c228862896000028c228822892000028c228842894000028c228822892000028c128822892000028c228c22a15000028c228822882000028c2288228820000288200001523150b150b000028c228c22d53000028c2150f150f000028c2150b150b000028c2150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c2150b150b000028c21d0b1d0b0000150b000028c215271527000028c215231523000028c215231523000028c216251625000028c215241524000028c115231523000028c215231523000028c21d231d2300001523000028c228c22a53000028c228c22a51000028c228c232e2000028c128c228d1000028c228c22a41000028c228c228c2000028c2000028c228c228d3000028c128c228d1000028c228c229c2000028c228c228c2000028c2000028c228c128c1000028c228c128c1000028c10000400c⟩

def n588x70 : Record := ⟨(8, [w309, w301, w291, w313, w270, w258, w252], [(w313, w314, w281), (w314, w301, w291)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532d1b1563400c152328921523400c2a512a152896400c400c28922892400c336529942894400c400c28922892400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d32e2160d150f400d2a51150b150b400d3365150b150b400d400d160d160d400d32e5158c150c400d28d1150b150b400d400d40101d332d4b15334010152328c2152340132a512a4528c6400a32e228c228c24014401529c428c44014336528c228c2400b28d128c228c2401632e52a452a4540058045401440141625152740142a5115231523401440101523152340143365162516254010401015a41524401628d11523152340104010400c33652b532a53401440142a512a51401332e532e232e2401628d12a5128d140138041401429d3401528d3401628d1336528d14014401440168004⟩

def n588x71 : Record := ⟨(7, [w332, w309, w301, w291, w281, w270, w252], [(w332, w315, w315), (w315, w314, w258), (w314, w301, w291)]), 0x150b150b28920000150b150b32a60000150b150b156300001503150b15230000150b150b28960000150b150b28920000150b150b289400001509150b28920000150b150b28920000150b150b2a150000150b150b28920000150b150b150b0000150b0000150b150b153300001503150b15230000150b150b28c60000150b150b28c20000150b150b28c400001509150b28c20000150b150b28c20000150b150b2a450000150b150b1d0b0000150b150b150b0000150b0000150b150715270000150b1503152300001509150315230000150b150b16250000150b150415240000150b150315230000150b150315030000150b15031503000015030000150b150b2a5300001509150b2a510000150b150b32e50000150b150b28d10000150b150b16090000150b150b150b0000150b0000150b150a28d30000150b150928d10000150b150915090000150b15091509000015090000150b150b158b0000150b150b150b0000150b0000400c⟩

def n588x72 : Record := ⟨(7, [w332, w309, w301, w291, w315, w281, w270, w252], [(w332, w315, w315), (w315, w314, w258), (w314, w301, w291)]), 0x289200000000000032a600000000000015630000000000001523000000000000154b000000000000150b000000000000289600000000000028920000000000002894000000000000289200000000000028920000000000002a15000000000000289200000000000032a60000000000000000000015330000000000001523000000000000151b000000000000150b00000000000028c600000000000028c200000000000028c400000000000028c200000000000028c20000000000002a4500000000000028c200000000000039e400000000000000000000150b0000000000002d530000000000001527000000000000152300000000000015230000000000001625000000000000152400000000000015230000000000002d53000000000000152300000000000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b00000000000000000000000000000000000000000000000000002a530000000000002a5100000000000032e400000000000028d10000000000002a5100000000000032e40000000000000000000028d300000000000028d10000000000002d5900000000000033650000000000000000000028d100000000000032e50000000000000000⟩

def n588x73 : Record := ⟨(7, [w309, w301, w291, w315, w281, w333, w270, w252], [(w333, w315, w281), (w315, w314, w258), (w314, w301, w291)]), 0x289200000000000032a6000000000000289a000000000000289200000000000015630000000000001523000000000000154b000000000000150b000000000000289600000000000028920000000000002894000000000000289200000000000028920000000000002a150000000000000000000028ca00000000000028c200000000000015330000000000001523000000000000151b000000000000150b00000000000028c600000000000028c200000000000028c400000000000028c200000000000028c20000000000002a450000000000000000000000000000000000000000000000000000000000000000000000000000000000002a590000000000002a510000000000002d59000000000000400d00000000000028d900000000000028d10000000000000000000000000000000000002d7300000000000015270000000000001523000000000000152300000000000016250000000000001524000000000000152300000000000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b000000000000000000002a530000000000002a5100000000000032e400000000000028d10000000000000000000028d300000000000028d10000000000000000⟩

def n588x74 : Record := ⟨(7, [w309, w301, w291, w334, w315, w281, w270, w252], [(w334, w315, w270), (w315, w314, w258), (w314, w301, w291)]), 0x289200000000000032a600000000000015630000000000001523000000000000154b000000000000150b00000000000028b40000000000002892000000000000289600000000000028920000000000002894000000000000289200000000000028920000000000002a150000000000000000000015330000000000001523000000000000151b00000000000000000000000000000000000000000000000000000000000028c600000000000028c200000000000028c400000000000028c200000000000028c20000000000002a4500000000000000000000150b0000000000002d53000000000000153300000000000015230000000000001527000000000000152300000000000015230000000000001625000000000000152400000000000015230000000000000000000000000000000000000000000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b000000000000000000002a730000000000002a5100000000000040150000000000002d5900000000000028f300000000000028d1000000000000000000002a530000000000002a5100000000000032e400000000000028d10000000000000000000028d300000000000028d10000000000000000⟩

def n588x75 : Record := ⟨(7, [w274, w309, w301, w291, w315, w270, w252], [(w274, w281, w281), (w315, w314, w258), (w314, w301, w291)]), 0x15231523289200001523152332a6000015231523154b000015031523150b000015231523289600001523152328920000152315232894000015231523289200001523152328920000152315232a150000152315232892000015231523152300001523000015131523151b000015031523150b00001523152328c600001523152328c200001523152328c400001523152328c200001523152328c20000152315232a450000152315231d23000015231523152300001523000015231507150f000015231503150b000015231503150b000015231523160d000015231504150c000015231503150b00001523150315030000152315031503000015030000152315232a530000152315232a5100001523152332e500001523152328d1000015231523162500001523152315230000152300001523152328d300001523152328d1000015231523152300001523152316250000152300001523152315a30000152315231523000015230000400c⟩

def n588x76 : Record := ⟨(7, [w263, w309, w301, w291, w315, w281, w252], [(w263, w270, w270), (w315, w314, w258), (w314, w301, w291)]), 0x1563288a156300001523288215230000154b28a4154b0000150b2882150b000028c228862896000028c228822892000028c228842894000028c228822892000028c128822892000028c228c22a15000028c228822882000028c228822882000028820000150b1523150b000028c228c22d53000028c215271527000028c215231523000028c215231523000028c216251625000028c215241524000028c115231523000028c215231523000028c21d231d2300001523000028c2150f150f000028c2150b150b000028c2150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c2150b150b000028c21d0b1d0b0000150b000028c228c22a53000028c228c22a51000028c228c232e5000028c128c228d1000028c228c22a41000028c228c228c2000028c2000028c228c228d3000028c128c228d1000028c228c229c2000028c228c228c2000028c2000028c228c128c1000028c228c128c1000028c10000400c⟩

def n588x77 : Record := ⟨(8, [w309, w301, w291, w315, w281, w270, w252], [(w315, w314, w258), (w314, w301, w291)]), 0x400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c32c632a6154b400c150b2892150b400c2a512a152896400c400c28922892400c2d5929942894400c400c28922892400c28d128922892400c400c2a152a15400c400c40051d332cca15334008152328c2152340051d1b39e4151b804a150b28c2150b40132a512a4528c6400a336328c228c240142d5929c428c44014336528c228c2400b28d128c228c2401632e52a452a454005804c8049150b1523150b400832c62d532d5340132e591625152740082a511523152340142d59152315234014336516251625400b2cd915a41524401628d1152315234008804b400d3363160d150f400d2a51150b150b400d3365150b150b400d2d59160d160d400b32e5158c150c401628d1150b150b80488047400c33652b532a5340142d592a512a51401332e533e432e5401628d12a5128d140138042401429d3401528d3401628d12d5928d14014401440168005⟩

def n588x78 : Record := ⟨(7, [w335, w309, w301, w291, w270, w258, w252], [(w335, w274, w314), (w274, w281, w281), (w314, w301, w291)]), 0x15231523154b000015031523150b000015231523289200001523152332a6000015231523166100001523152316210000152315231561000015211523152100001523152328920000152315232a150000152315232994000015231523152300001523000015231513151b000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b0000152315031503000015231503150300001503000015231523163100001523152316210000152315231531000015211523152100001523152328c20000152315232a450000152315231d230000152315231523000015230000152315232a53000015211523152100001523152316220000152315231621000015231523162500001523152315230000152300001523152215220000152315211521000015231523152300001523152115210000152100001523152315a300001523152315230000152300004015⟩

def n588x79 : Record := ⟨(8, [w274, w309, w301, w291, w314, w270, w258, w252], [(w274, w281, w281), (w314, w301, w291)]), 0x15231523154b000015031523150b000015231523289200001523152332a600001523152329940000152315232892000015231523299800001523152328920000152315232994000015231523289200001523152328920000152315232a150000152315232892000015231523152300001523000015231513151b000015231503150b000015231503150b000015231523804b000015231507150f000015231503150b000015231503150b000015231523160d000015231504150c000015231503150b000015231503150300001523150315030000150300001523152329c400001523152328c200001523152329c800001523152328c200001523152329c400001523152328c200001523152328c20000152315232a450000152315231d23000015231523152300001523000000000000000000000000000000000000000000000000000000000000000000001523152329d300001523152328d10000152315231523000015231523804e0000152300000000000000000000152315232a5300001523152332e500001523152328d1000015231523162500001523152315230000152300001523152329d300001523152328d1000015231523152300001523152316250000152300001523152315a30000152315231523000015230000400c⟩

def n588x80 : Record := ⟨(8, [w263, w309, w301, w291, w314, w281, w258, w252], [(w263, w270, w270), (w314, w301, w291)]), 0x154b28a2154b0000150b2882150b00001563288a15630000152328821523000028c228842994000028c228822892000028c228862998000028c228822892000028c228842994000028c228822892000028c128822892000028c228c22a15000028c228822882000028c2288228820000288200001523150b150b000028c228c22d53000028c2150b150b000028c228c2804c000028c2150f150f000028c2150b150b000028c2150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c2150b150b000028c21d0b1d0b0000150b000028c215231523000028c228c28045000028c215271527000028c215231523000028c215231523000028c216251625000028c215241524000028c115231523000028c215231523000028c21d231d23000015230000000000000000000000000000000000000000000000000000000000000000000028c228c229d3000028c128c228d1000028c228c229c4000028c228c228c2000028c20000000000000000000028c228c22a53000028c228c232e5000028c128c228d1000028c228c22a45000028c228c228c2000028c2000028c228c229d3000028c128c228d1000028c228c229c4000028c228c228c2000028c2000028c228c128c1000028c228c128c1000028c10000400c⟩

def n588x81 : Record := ⟨(9, [w309, w301, w291, w314, w281, w270, w258, w252], [(w314, w301, w291)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c400c29942994400c400c28922892400c2b532a152998400c400c28922892400c336529942994400c400c28922892400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d400d150b150b400d400d4015804d400d3363160d150f400d2b53150b150b400d3365150b150b400d400d160d160d400d32e5158c150c400d28d1150b150b400d400d40051d332cca15334008152328c215234015400f29c429c44015400e28c228c240132b532a4529c8400a336328c228c24014401529c429c44014336528c228c2400b28d128c228c2401632e52a452a454005805040154015152315234015401040158046401380441625152740082b531523152340144015152315234014336516251625400b2cd915a41524401628d1152315234008804f0000000000000000000000000000000000000000000000000000000000000000401529d3401729d3401628d1401628d14015401500000000000000004014401440142a53401332e533e432e5401628d12b5328d140138043401429d3401529d3401628d1336528d14014401440168006⟩

def n588x82 : Record := ⟨(8, [w286, w309, w301, w281, w316, w270, w258, w252], [(w286, w291, w291), (w316, w301, w281)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a600001629162929940000162916292892000015631629156300001523162915230000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629151b151b00001629150b150b00001629150b150b00001629162932c600001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b00001629162929c400001629162928c2000015331629153300001523162915230000153916291539000015291629152900001629162928c20000162916292a450000162916291e29000016291629162900001629000000000000000000000000000000000000000000000000000000000000000000001629162929d300001629162928d100001629162916290000162916292a51000016290000000000000000000016291623162700001629152415240000162915231523000016291523152300001629162317230000152300001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x83 : Record := ⟨(8, [w263, w309, w301, w291, w281, w316, w258, w252], [(w263, w270, w270), (w316, w301, w281)]), 0x154b28a2154b0000150b2882150b000028c228842994000028c22882289200001563288a156300001523288215230000166928861669000016292882162900001569288415690000152928821529000028c128822892000028c228c22a15000028c228822882000028c22882288200002882000028c2150b150b000028c228c232c600001523150b150b000028c228c22d5300001629150f150f000028c2150b150b00001529150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c2150b150b000028c21d0b1d0b0000150b000000000000000000000000000000000000162928c21629000028c228c22a5100000000000000000000000000000000000028c228c229d3000028c128c228d1000028c228c229c4000028c228c228c2000028c20000162915271527000028c2152315230000000000000000000028c216271627000028c215241524000028c115231523000028c215231523000028c21d231d2300001523000028c228c22b530000152916291529000028c2162a162a000028c116291629000028c216291629000028c21e291e2900001629000028c2152a152a000028c115291529000028c215291529000028c21d291d2900001529000028c228c128c1000028c228c128c1000028c10000400c⟩

def n588x84 : Record := ⟨(9, [w309, w301, w291, w281, w316, w270, w258, w252], [(w316, w301, w281)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c400c29942994400c400c28922892400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d400d150b150b400d400d32c632c6400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d4015400f29c429c44015400e28c228c240081d332cca15334010152328c2152340051e392a451639400a162928c2162940141d3929c415394014152928c21529400b28d128c228c2401632e52a452a454005805300000000000000000000000000000000401516294015162940152a5140082a5100000000000000000000000000000000401529d3401729d3401628d1401628d140154015400816291727152740102a51152315230000000000000000401440144014162740082cd915a41524401628d11523152340104008401440152b532b534014152916291529400b32e516aa162a401628d116291629400a8052401429d315aa152a401628d1152915294014401440168007⟩

def n588x85 : Record := ⟨(8, [w286, w309, w301, w281, w270, w317, w258, w252], [(w286, w291, w291), (w317, w301, w270)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000016291629289200001629162932a6000015631629156300001523162915230000157916291d790000153916291d3900001629162928920000162916292a15000016291629289200001629162916290000162900001629150b150b000016291609160d00001629151b151b00001629150b150b00001523150b150b0000162916292d5300001539150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b00000000000000000000000000000000000015231629152300001621162916250000000000000000000000000000000000001629162928d100001629162932e50000162916291e39000016291629162900001629000015331629153300001523162915230000000000000000000015391629153900001629162928d10000162916292b470000162916291e390000162916291629000016290000153915231523000016291621162500001629152415240000162915231523000016291523152300001629162116210000152300001629153a1d3a0000162915391d390000162915391d3900001629162916290000153900001629162916a90000162916291629000016290000400c⟩

def n588x86 : Record := ⟨(8, [w309, w301, w336, w291, w281, w270, w258, w252], [(w336, w291, w317), (w317, w301, w270)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a600001563289a15630000152328921523000016692896166900001629289216290000400c28962a150000400c2892289200001569289415690000152928921529000028d1289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b00001523150b150b00002d5332c62d5300001629150f160d0000400d150b150b0000400d150f170f0000400d150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000150b0000153328ca15330000152328c215230000163928c616390000162928c216290000401428c82b470000401428c228c20000153928c415390000152928c21529000028d128c228c2000032e52a472b47000028c20000162915271625000032e2152315230000401115271727000040101523152300001529152315230000401416251625000028d915241524000028d11523152300001523000000000000000000000000000000000000401532e432e40000152916291529000032e5162a162a000028d11629162900001629000040154014400e00001529401415290000401240174017000028d1401628d100004012000028d3152a152a000028d11529152900001529000028d1⟩

def n588x87 : Record := ⟨(8, [w274, w309, w301, w291, w270, w317, w258, w252], [(w274, w281, w281), (w317, w301, w270)]), 0x15231523154b000015031523150b000015231523289200001523152332a6000015231523289200001523152332a6000015231523166900001523152316290000152315231d790000152315231d3900001523152328920000152315232a150000152315232892000015231523152300001523000015231503150b000015231523160d000015231513151b000015231503150b000015231507150f000015231503150b000015231503150b000015231523160d000015231504150c000015231503150b0000152315031503000015231503150300001503000000000000000000000000000000000000152315231e3900001523152316290000000000000000000000000000000000001523152328d100001523152332e500001523152315230000152315231625000015230000152315231e3900001523152316290000000000000000000015231523153900001523152328d10000152315232b470000152315231d230000152315231523000015230000152315232a530000152315231629000015231523162a000015231523162900001523152316210000152315231523000015230000152315231d3a0000152315231d39000015231523152300001523152316250000152300001523152315a30000152315231523000015230000400c⟩

def n588x88 : Record := ⟨(9, [w309, w301, w291, w281, w270, w317, w258, w252], [(w317, w301, w270)]), 0x400c32c632a6154b400c150b2892150b400c400c28922892400c400c32a632a6400c29c428922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c2d5929941d79400c1d3928921d39400c28d128922892400c400c2a152a15400c400c400d400d150b150b400d400d160d160d400d39e41d1b151b400d29c4150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1d39150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d00000000000000000000000000000000400f1523400f1523400f162540101625400f1e39400f1e39400f16298056162900000000000000000000000000000000400f28d1401728d1401632e5401632e5400f400f400f1d332d4b1533400e152329c41523400f1e392b471e39400e162929c4162900000000000000004014401440141539400f28d129c428d1401632e52b472b47400e400f400316291625152740082a511523152340141d39152315234014401416251625400b2cd915a41524401628d11523152340088057401440152b532a5340141d3916291629400b32e516aa162a401628d116291629400a8055401429d31dba1d3a401628d11d391d394014401440168008⟩

def n588x89 : Record := ⟨(8, [w286, w309, w337, w301, w281, w270, w258, w252], [(w337, w286, w309), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000015631629156300001523162915230000156916291569000015291629152900001629162928920000162916292a1500001629162928920000162916292a15000016291629289200001629162916aa0000162900001629151b151b00001629150b150b00001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b000016291609160d0000150b000015331629153300001523162915230000153916291539000015291629152900001629162928c20000162916292a4500001629162928c20000162916292a450000162916291eaa00001629162916aa0000162900001529152315230000162916211625000016291523152300001629162116250000162915241524000016291523152300001629152315230000162916211625000015230000162915291529000016291629336500001629152a152a0000162915291529000016291529152900001629162916aa000015290000000000000000000000000000000000000000000000000000000000000000000016aa000000000000000000001629162916a9000016290000400c⟩

def n588x90 : Record := ⟨(8, [w286, w309, w301, w338, w281, w270, w258, w252], [(w338, w286, w301), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a60000156316291563000015231629152300001629162928920000162916292a150000156916291569000015291629152900001629162928920000162916292a1500001629162928920000162916292a150000162900001629151b151b00001629150b150b00001523150b150b0000162916292d5300001629150b150b000016291609160d00001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b000016291609160d0000150b0000153316291533000015231629152300001629162928c20000162916292a450000153916291539000015291629152900001629162928c20000162916292a4500001629162928c20000162916292a450000162900001629152315230000162916211625000015291523152300001629162116250000162915241524000016291523152300001629152315230000162916211625000015230000000000000000000000000000000000001629162928d100001629162932e50000000000000000000000000000000000002b5300001629152a152a0000162915291529000000000000000000001629162917290000152900001629162928d10000162916292b53000016290000400c⟩

def n588x91 : Record := ⟨(8, [w218, w286, w309, w301, w281, w270, w258, w252], [(w218, w286, w281), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000016291629166500001621162916250000156916291569000015291629152900001629162928920000162916292a1500001629162928920000162916292a110000162916292c9a00001629162928920000162900001629151b151b00001629150b150b00001621150b150b00001629162932c600001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b000016291609160d00001629150b150b000016291609160d0000150b000016291629163500001621162916250000153916291539000015291629152900001629162928c20000162916292a4500001629162928c20000162916292a410000162916292cca00001629162928c200001629000015291623152900001629162116250000162916221626000016291621162500001629162116210000000000000000000000000000000000000000000000000000162100001629152a152a000016291529152900001629152915290000162916292a51000016291529152900001629162933650000152900001629162928d10000162916292a510000162916292cd900001629162928d100001629000000000000000000000000000000000000400c00002a51⟩

def n588x92 : Record := ⟨(8, [w286, w309, w301, w281, w339, w270, w258, w252], [(w339, w286, w281), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a600001629162928920000162916292a15000015631629156300001523162915230000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629151b151b00001629150b150b00001629150b150b00001629162932c600001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b00001629162928c20000162916292a45000015331629153300001523162915230000153916291539000015291629152900001629162928c20000162916292a450000162916291e29000016291629162900001629000000000000000000000000000000000000152916291529000016291629336500001629162928d100001629162932e500000000000000000000000000000000000016290000152915231523000016291621336500001629152415240000162915231523000000000000000000001629162116210000152300001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x93 : Record := ⟨(8, [w193, w286, w309, w301, w281, w270, w258, w252], [(w193, w286, w270), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000015631629156300001523162915230000156916291569000015291629152900001629162928920000162916292a150000162916292892000016291629162900001629162928920000162916292a150000162900001629151b161d00001629150b150b00001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b000016291609160900001629151b1d1b00001629150b150b0000150b000015331629163500001523162915230000153916291d39000015291629152900001629162928d10000162916292a450000162916291e29000000000000000000000000000000000000000000000000000016290000152915231523000016291621162500001629152415240000162915231523000016291523152300001629162116210000162915331d3300001629152315230000152300001629152a152a0000162915291529000016291529152900001629162916290000162915391d3900001629152915290000152900001629162916a9000016291629162900001629162928d100001629162932e500001629000000000000000000000000000000000000400c00001629⟩

def n588x94 : Record := ⟨(8, [w286, w309, w301, w281, w270, w340, w258, w252], [(w340, w286, w270), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000016291629289200001629162932a6000015631629156300001523162915230000156916291569000015291629152900001629162928920000162916292a1500001629162928920000162916291e390000162900001629150b150b000016291609160d00001629151b151b00001629150b150b00001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b000016291609160d0000150b00000000000000000000000000000000000015231629152300001621162916250000152916291529000016291629336500001629162928d100001629162932e50000000000000000000000000000000000001e39000015331629153300001523162915230000153916291539000015291629152900001629162928c20000162916292d4b00000000000000000000162916291e29000016290000152915231523000016291621162500001629152415240000162915231523000016291523152300001629162116250000152300001629152a152a000016291529152900001629152915290000162916291e39000015290000162916291eb90000162916291e39000016290000400c⟩

def n588x95 : Record := ⟨(7, [w263, w274, w286, w309, w301, w258, w252], [(w263, w270, w270), (w274, w281, w281), (w286, w291, w291)]), 0x15231523154b000015031523150b0000152315231569000015211523152900001523152328920000152315232a1500001523152328920000152315231629000015231523289200001523152315230000152315232882000015231523288200001523000015211503150b000015231523160d000015231504150c000015231503150b000015231503150b000015231523160900001523150315030000152315031503000015231503150b0000152315231d0b00001503000015231522152a0000152315211529000015231521152900001523152316290000152315211521000015231521152100001523152115290000152315231d290000152100001523152316a9000015231523162900001523152315a3000015231523152300001523152328c100001523152328c100001523000015231523152300001523152315270000152315231629000015231523163900001523000015231523152300001523152315330000162900001523⟩

def n588x96 : Record := ⟨(8, [w274, w286, w309, w301, w270, w258, w252], [(w274, w281, w281), (w286, w291, w291)]), 0x152332c632a6154b1523150b2892150b152328c2289228921523400c32a632a615232d59299415691523152928921529152328d1289228921523400c2a152a1515232a5128922892152316292a15162915232d5328922892152315232c9a15231523400c152338e21d1b151b152328c2150b150b15231529150b150b15232d59160d160d152332e5158c150c152328d1150b150b15231629150b150b15232a51160d16091523152332c6150315232d53150b15031523400d15231d3929c415391523152928c21529152328d128c228c2152332e52a452a4515231e3928c21e29152316292a45162915231d3328c21d23152315232cca15231523805f152329d315aa152a152328d11529152915232b531529152915231629336516291523152333651521152316251529152115238031152316aa28d116a91523162932e51629152315a428d115a3152315232cd9152315238009152315232a51152315231625162915271523400c1629400c⟩

def n588x97 : Record := ⟨(8, [w274, w286, w309, w301, w281, w270, w258, w252], [(w274, w281, w281), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a60000156316292c9a00001523162928920000156916291569000015291629152900001629162928920000162916292a150000162916292892000016291629162900001629162928920000162916292c9a0000162900001629151b151b00001629150b150b00001523150b150b00001629162932c600001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b000016291609160900001629162932c600001629150b150b0000150b0000153316292cca00001523162928c20000153916291539000015291629152900001629162928c20000162916292a450000162916291e29000016291629162900001629162928c20000162916292cca00001629000015291523152900001629162133650000162915242cd900001629152328d100001629152316290000162916212a51000000000000000000000000000000000000000000001629152a152a000016291529152900001629152915290000162916291629000016291629336500001629152915290000152900001629162916a9000016291629162900001629162928d10000162916292cd9000016290000162916292a5100001629162916290000400c00000000⟩

def n588x98 : Record := ⟨(8, [w286, w309, w301, w187, w281, w270, w258, w252], [(w187, w281, w270), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000015631629156300001523162915230000162916292c9a00001629162928920000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629151b1d1b00001629150b150b00001523150b150b00001629162932c600001629151b1d1b00001629150b150b00001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b00001533162915330000000000000000000000000000000000000000000000000000153916291d39000015291629152900001629162928c20000162916292a450000162916291e3900001629162916290000162900000000000000000000000000000000000015291523152300001629162116250000162915241524000016291523152300001629152315230000162916211621000015230000153916291d3900001529162915290000162916292cd900001629162928d10000162916291e3900001629162916290000162900001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x99 : Record := ⟨(8, [w286, w309, w301, w281, w270, w323, w258, w252], [(w323, w281, w270), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000016291629289200001629162932a60000157316291d730000153316291d330000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629150b150b00001629162932c600001629151b151b00001629150b150b00001533150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b00000000000000000000000000000000000000000000000000000000000000000000152916291529000016291629336500001629162928d100001629162932e5000016291629162900001629162932e200001629000000000000000000001533162915330000153916291539000015291629152900001629162928d10000162916292d4b0000162916291e2900001629162916290000162900001529153315290000162916291e350000162915341d340000162915331d3300001629153316290000162916291e310000153300001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x100 : Record := ⟨(8, [w263, w286, w309, w301, w281, w258, w252], [(w263, w270, w270), (w286, w291, w291)]), 0x162932c632a6154b1629150b2892150b16292d532c9a1563162915232892152316292d59299415691629152928921529162928d1289228921629400c2a152a1516292a5128922892162916292a151629162928c232a628821629400c289228821629400c16291523150b150b16292d5332c62d5316291529150b150b16292d59160d160d162932e5158c150c162928d1150b150b16291629150b150b16292a51160d1609162938e2150b150b162928c21d1b1d0b1629400d1629152915231523162933651625162516292cd915a41524162928d115231523162916291523152316292a511625162116292cca15231523162928c21d331d231629805f162929d315aa152a162928d11529152916292b53152915291629162933651629162929c415291529162928c21d391d2916298032162916aa28d116a91629162932e51629162928c232e528c116292a4528d128c11629800a162928c21629162916292a451e39163928c2400c1629400c⟩

def n588x101 : Record := ⟨(8, [w263, w286, w309, w301, w281, w270, w258, w252], [(w263, w270, w270), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000015631629156300001523162915230000156916291569000015291629152900001629162928920000162916292a150000162916292892000016291629162900001629162932a60000162916292892000016290000162916291d1b00001629150b150b00001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b000016291609160900001629150b150b0000162916291d1b0000150b0000162916291d3300001523162915230000162916291d39000015291629152900001629162928d100001629162932e50000162916291e390000162916291629000000000000000000000000000000000000000000001529152315230000162916211625000016291524152400001629152315230000162915231523000016291621162100001629152315230000162916291d330000152300001629152a152a00001629152915290000162915291529000016291629162900001629152915290000162916291d390000152900001629162916a9000016291629162900001629162932e500001629162928d10000162900001629162916290000162916291e390000400c00000000⟩

def n588x102 : Record := ⟨(9, [w286, w309, w301, w281, w270, w258, w252], [(w286, w291, w291)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c2a5128922892400c16292a151629400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d1629150b150b400d2a51160d1609400d400d80631d332cca15338062152328c2152380551d3929c415394014152928c21529802e28d128c228c2401632e52a452a45805e1e3928c21e29805d16292a451629806580648052152915231523401433651625162580282cd915a41524401628d115231523805c162915231523805b2a511625162180618060801a29d315aa152a401628d115291529805a2b5315291529401416293365162940148033805916aa28d116a94016162932e516294016800b400c400c⟩

def n588x103 : Record := ⟨(8, [w309, w301, w291, w281, w339, w270, w258, w252], [(w339, w286, w281), (w286, w291, w291)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a60000400c289228920000400c2a152a1500001563289a1563000015232892152300001669289e1669000016292892162900001569289415690000152928921529000028d1289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b0000400d150b150b0000400d32c632c600001523150b150b00002d5332c62d5300001629150f150f00002a51150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000150b0000400f28c228c20000400e2a452a450000153328ca15330000152328c215230000163928ce16390000162928c216290000153928c415390000152928c21529000028d128c228c2000032e52a452a45000028c200000000000000000000000000000000000000000000000000002a5140102a5100001529401515290000336540143365000028d1401728d1000032e5401632e500004010000016294013162900002a511523152300001529152315230000336540143365000028d915241524000028d11523152300001523000033652a5333650000152916291529000032e5162a162a000028d11629162900001629000028d3152a152a000028d11529152900001529000028d1⟩

def n588x104 : Record := ⟨(7, [w286, w301, w341, w281, w270, w258, w252], [(w341, w309, w285), (w285, w291, w281), (w286, w291, w291)]), 0x154b162a154b0000150b162a150b0000162a162a28920000162a162a32a600001563162a156300001523162a15230000162a162a289200001629162a2a1500001569162a156900001529162a15290000162a162a28920000162a162a162a0000162a0000162a151b151b0000162a150b150b00001523150b150b0000162a162a2d5300001629150c150c0000162a150b150b00001529150b150b0000162a160a160d0000162a150b150b0000162a160a160a0000150b00001533162a153300001523162a15230000162a162a28c200001629162a2a4500001539162a153900001529162a15290000162a162a1e2a0000162a162a162a0000162a00001629152415240000162a1523152300001529152315230000162a162216260000162a152315230000162a16221622000015230000152a162a152a00001529162915290000162a162916290000162a16291629000016290000162a152915290000162a162a162a000015290000400c⟩

def n588x105 : Record := ⟨(7, [w286, w309, w318, w281, w270, w258, w252], [(w318, w301, w285), (w285, w291, w281), (w286, w291, w291)]), 0x154b28b2154b0000150b2892150b000028c22892289200002a512a5132a600001563289a1563000015232892152300001569289415690000152928921529000028d12892289200002a512a112a1500002a512892289200002a512a112a1100002892000028e2151b151b000028c2150b150b00001523150b150b00002a512a512d5300001529150b150b00002a512a512d59000028f1150c150c000028d1150b150b00002a51150b150b00002a51160b160b0000150b0000153328ca15330000152328c215230000153928c415390000152928c21529000028d128c228c200002a512a412a4500002a5128c228c200002a512a412a41000028c2000015291523152300002a512a513365000028d915241524000028d11523152300002a511523152300002a511623162300001523000028d3152a152a000028d11529152900002a511529152900002a51162916290000152900002a5128d128d100002a512a512a51000028d10000400c⟩

def n588x106 : Record := ⟨(8, [w286, w309, w301, w285, w281, w270, w258, w252], [(w285, w291, w281), (w286, w291, w291)]), 0x154b28b2154b0000150b2892150b000028c22892289200002a512a5132a600001563289a15630000152328921523000016692a1d2e1d000016292892289200001569289415690000152928921529000028d12892289200002a512a112a1500002a512892289200002a512a112a1100002892000028e2151b151b000028c2150b150b00001523150b150b00002a512a512d5300001629160d160d00002a51150b150b00001529150b150b00002a51160d160d000028f1150c150c000028d1150b150b00002a51150b150b00002a51160d160d0000150b0000153328ca15330000152328c21523000016392a4d2e4d0000162928c228c20000153928c415390000152928c21529000028d128c228c200002a512a412a4500002a5128c228c200002a512a412a41000028c200000000000000000000000000000000000015291523152300002a512a513365000028d915241524000028d11523152300002a511523152300002a512a512a510000152300002a512a518069000015291629152900002a51162a8068000028d1162928d100002a5116291629000000000000000000001629000028d3152a152a000028d11529152900002a511529152900002a512a512a510000152900002a5128d128d100002a512a512a51000028d10000400c⟩

def n588x107 : Record := ⟨(7, [w286, w309, w301, w281, w319, w270, w252], [(w319, w320, w258), (w320, w291, w281), (w286, w291, w291)]), 0x16291629289200001629162932a60000154b1629154b0000150b1629150b000016291629166500001625162916250000156916291569000015291629152900001629162928920000162916292a1500001629162928920000162916291629000016290000151b1629151b0000150b1629150b000016291629163500001625162916250000153916291539000015291629152900001629162928c20000162916292a450000162916291e2900001629162916290000162900001625150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b0000152916271529000016291625162500001629162616260000162916251625000016291629162900001629162516250000162500001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x108 : Record := ⟨(8, [w286, w309, w301, w281, w320, w270, w258, w252], [(w320, w291, w281), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a60000162916292a150000162916292892000016291629166500001625162916250000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629151b151b00001629150b150b00001629150b150b000016291629806b00001625150b150b00001629162932c600001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b0000162916292a4500001629162928c2000016291629163500001625162916250000153916291539000015291629152900001629162928c20000162916292a450000162916291e2900001629162916290000162900000000000000000000000000000000000015291629152900001629162940140000162916292cd900001629162928d100000000000000000000162916292a51000016290000152916271529000016291625162500001629162616260000162916251625000016291629162900001629162516250000162500001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x109 : Record := ⟨(7, [w286, w301, w331, w281, w270, w258, w252], [(w331, w309, w273), (w273, w291, w270), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a60000156316291563000015231629152300001629162928920000162916292d1b00001569162915690000152916291529000016291629289200001629162916290000162900001629151b151b00001629150b150b00001523150b150b0000162916292d5300001629150c150c00001629150b150b00001529150b150b000016291609160d00001629150b150b00001629160916090000150b0000153316291533000015231629152300001629162928c20000162916292d4b000015391629153900001529162915290000162916291e2a000016291629162900001629000016291524152400001629152315230000152915231523000016291621162500001629152315230000162916211621000015230000152a1629152a000015291629152900001629162916a900001629162916290000162900001629152915290000162916291629000015290000400c⟩

def n588x110 : Record := ⟨(7, [w286, w309, w342, w281, w270, w258, w252], [(w342, w301, w273), (w273, w291, w270), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000015631629156300001523162915230000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629151b151b00001629150b150b00001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b000015331629153300001523162915230000153916291539000015291629152900001629162928c20000162916292a4700001629162928c20000162916291629000016290000152915231523000016291621162500001629152415240000162915231523000016291523152300001629162116210000152300001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x111 : Record := ⟨(8, [w286, w309, w301, w273, w281, w270, w258, w252], [(w273, w291, w270), (w286, w291, w291)]), 0x154b1629154b0000150b1629150b000016291629289200001629162932a6000015631629156300001523162915230000162916292a1500001629162928920000156916291569000015291629152900001629162928920000162916292a15000016291629289200001629162916290000162900001629151b151b00001629150b150b00001523150b150b0000162916292d5300001629161d1e1d00001629150b150b00001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b00001533162915330000152316291523000000000000000000000000000000000000153916291539000015291629152900001629162928c20000162916292d4b00001629162928c20000162916291629000016290000162916291e35000016291523152300001529152315230000162916211625000016291524152400001629152315230000162915231523000016291621162100001523000016291629806e0000152916291529000016291629806d00001629162928d10000162916291e3900000000000000000000162900001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x112 : Record := ⟨(7, [w286, w309, w301, w281, w270, w321, w258], [(w321, w322, w252), (w322, w291, w270), (w286, w291, w291)]), 0x16291629164d00001629150b150b00001629151b151b00001629150b150b00001523150b150b0000162916292d5300001529150b150b000016291609160d00001629150c150c00001629150b150b00001629150b150b00001629160916090000150b000016291629289200001629162932a6000015731629166500001523162915230000157916291d79000015291629152900001629162928920000162916292a150000162916292892000016291629162900001629000015331629153300001523162915230000153916291539000015291629152900001629162928d10000162916292a450000162916291e290000162916291629000016290000152915231523000016291621162500001629152415240000162915231523000016291523152300001629162116210000152300001629152a152a0000162915291529000016291529152900001629162916290000152900001629162916a90000162916291629000016290000400c⟩

def n588x113 : Record := ⟨(8, [w286, w309, w301, w281, w270, w322, w258, w252], [(w322, w291, w270), (w286, w291, w291)]), 0x154b1639154b0000150b1639150b00001639163928920000162916398070000016391639289200001639163932a6000015631639156300001523163915230000156916391569000015291639152900001639163928920000163916392a1500001639163928920000163916391e390000163900001629151b160d00001639150b150b00001639151b161d00001639150b150b00001523150b150b0000163916392d5300001529150b150b00001639160d160d00001639150c150c00001639150b150b00001639150b150b00001639160d160d0000150b00000000000000000000000000000000000015331629162500001523163915230000153916391d39000015291629152900001639162a28d100001639162940160000000000000000000016391629162900001629000015331639163500001523163915230000153916391d39000015291639152900001639163928d10000163916392a450000163916391e390000163916392a4500001e390000152915231523000016391625162500001639152415240000163915231523000016391523152300001639162516250000152300001639152a152a000016391529152900001639152915290000163916391e39000015290000163916391eb90000163916391e39000016390000400c⟩

def n588x114 : Record := ⟨(8, [w274, w286, w309, w301, w291, w270, w258, w252], [(w274, w281, w281), (w286, w291, w291)]), 0x15231523154b000015031523150b000015231523289200001523152332a60000152315232a1500001523152328920000152315231569000015211523152900001523152328920000152315232a1500001523152328920000152315232a150000152315232892000015231523152300001523000015231513151b000015231503150b000015231523160d000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b000015231503150b000015231523160d00001523150315030000152315031503000015030000152315232a4500001523152328c20000152315231539000015211523152900001523152328c20000152315232a4500001523152328c20000152315232a450000152315231d230000152315231523000015230000152315233365000015211523152900001523152332e500001523152328d1000000000000000000000000000000000000152315231625000015231523152300000000000015231522152a000015231521152900001523152115290000152315233365000015231521152100001523152115210000152100001523152328d100001523152332e500001523152315a300001523152315230000152300001523152315230000152315231625000000000000400c⟩

def n588x115 : Record := ⟨(8, [w263, w286, w309, w301, w291, w281, w258, w252], [(w263, w270, w270), (w286, w291, w291)]), 0x154b28a2154b0000150b2882150b00001563288a156300001523288215230000166928c22a15000016292882289200001569288415690000152928821529000028c128822892000028c228c22a15000028c228822892000028c228c22a15000028c228822882000028c2288228820000288200001523150b150b000028c228c22d5300001629160d160d000028c2150b150b00001529150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c2150b150b000028c2160d160d000028c2150b150b000028c21d0b1d0b0000150b0000162916251625000028c2152315230000152915231523000028c216251625000028c215241524000028c115231523000028c215231523000028c216251625000028c215231523000028c21d231d2300001523000028c228c233650000152916291529000028c2162a32e5000028c1162928d100000000000000000000000000000000000028c216292a45000028c21e2928c200000000000028c2152a152a000028c115291529000028c215291529000028c228c23365000028c215291529000028c21d291d2900001529000028c228c128d1000028c228c232e5000028c228c128c1000028c228c128c1000028c1000028c228c228c2000028c228c22a45000000000000400c⟩

def n588x116 : Record := ⟨(9, [w286, w309, w301, w291, w281, w270, w258, w252], [(w286, w291, w291)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c400c2a152a15400c400c28922892400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c28922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d400d160d160d400d400d150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d150b150b400d400d160d160d400d400d40071d332cca15334001152328c21523401380712a452a454012806f28c228c2400a1d3929c415394014152928c21529400428d128c228c2401632e52a452a454012400f28c228c24013400e2a452a45400480734013806c162516254012806a15231523400a152915231523401433651625162540072cd915a41524401628d115231523401280671523152340134010162516254007807240133365804333654014152940141529401332e5801f32e5401628d1401628d10000000000000000000000000000000000000000400a29d315aa152a401628d11529152940124015152915294014401433653365401480344012401728d128d14016401632e532e54016800c00000000⟩

def n588x117 : Record := ⟨(7, [w263, w301, w291, w341, w281, w258, w252], [(w263, w270, w270), (w341, w309, w285), (w285, w291, w281)]), 0x154b28a2154b0000150b2882150b00001563288a15630000152328821523000028c128822892000028c228c22a150000166a2886166a0000162a2882162a00001569288415690000152928821529000028c228822882000028c2288228820000288200001523150b150b000028c228c22d53000028c2150c150c000028c1150b150b0000162a150f158f000028c2150b150b00001529150b150b000028c2160d160d000028c2150b150b000028c21d0b1d0b0000150b000028c215241524000028c1152315230000162a15271527000028c2152315230000152915231523000028c216261626000028c215231523000028c21d231d23000015230000162a28c2162a000028c228c128d10000152a28c2152a0000152928c11529000028c228c128c1000028c228c128c1000028c1000028c228c22a5300001529162a1529000028c2162a162a000028c21e2a1e2a0000162a000028c215291529000028c21d291d29000015290000400c⟩

def n588x118 : Record := ⟨(8, [w301, w291, w341, w281, w270, w258, w252], [(w341, w309, w285), (w285, w291, w281)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c28d128922892400c400c2a152a15400c2a512a15166a400c162a2892162a400c2d5929941569400c152928921529400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d32e5158c150c400d28d1150b150b400d162a160d158f400d2a51150b150b400d1529150b150b400d2d59160d160d400d400d40101d332cca15334010152328c21523401728d128c228c2401732e52a452a4540041e3a2a45163a4012162a28c2162a40081d3929c415394014152928c215294004807540172cd915a41524401728d1152315234010162a16261527400c2a511523152340101529152315234014336516261626401040104017162a32e5162a40172a5128d128d1401715aa29d3152a4014152928d1152940174017400833652b532a5340141529162a15294012806840144008⟩

def n588x119 : Record := ⟨(7, [w263, w309, w291, w318, w281, w258, w252], [(w263, w270, w270), (w318, w301, w285), (w285, w291, w281)]), 0x154b28a2154b0000150b2882150b00001563288a1563000015232882152300001569288415690000152928821529000028c228862896000028c228822892000028c128822892000028c228c22a15000028c228822882000028c2288228820000288200001523150b150b000028c228c22d5300001529150b150b000028c228c22d59000028c2150d150d000028c2150b150b000028c2150c150c000028c1150b150b000028c2150b150b000028c21d0b1d0b0000150b0000152915231523000028c228c23365000028c215271527000028c215231523000028c215241524000028c115231523000028c215231523000028c21d231d2300001523000028c228c22a53000028c215291529000028c2152a152a000028c115291529000028c215291529000028c21d291d2900001529000028c228c232e2000028c128c228d1000028c228c22a41000028c228c228c2000028c2000028c228c128c1000028c228c128c1000028c10000400c⟩

def n588x120 : Record := ⟨(8, [w309, w291, w318, w281, w270, w258, w252], [(w318, w301, w285), (w285, w291, w281)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2d5929941569400c152928921529400c2a512a152896400c400c28922892400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1529150b150b400d2d5932c62d59400d32e2160d150d400d2a51150b150b400d32e5158c150c400d28d1150b150b400d400d40101d332cca15334010152328c2152340151d3929c415394015152928c2152940052a512a4528c6401232e228c228c2400b28d128c228c2401632e52a452a4540058077401015291523152340103365401033654010401016271527400c2a511523152340102cd915a41524401628d1152315234010401040152b5333652a5340152a5115291529401529d315aa152a401628d11529152940154015400b32e532e232e2401628d12a5128d1401280694016800d⟩

def n588x121 : Record := ⟨(8, [w309, w301, w285, w291, w320, w270, w258, w252], [(w320, w291, w281), (w285, w291, w281)]), 0x15271527154b000015071527150b000015271527289200001527152732a6000015271527156300001523152715230000152715272a150000152715271527000015271527166500001527152716250000152715271569000015251527152900001527152728920000152715272a1500001527000015271517151b000015271507150b000015231507150b0000152715272d530000152715071507000015271507150700001527150f160d000015271507150b000015251507150b000015271527160d000015271508150c000015271507150b00001507000015271527153300001523152715230000152715271d270000152715271527000015271527163500001527152716250000152715271539000015251527152900001527152728c20000152715272a45000015270000000000000000000000000000000000000000000000000000000000000000000015251523152300001527152740140000152715241524000015271523152300001523000000000000000000000000000000000000152515271525000015251527152500001527152715a7000015271527152700002a59000015271527162700001525152715290000152715271626000015271527162500001527000015271526152a00001527152515290000152500001527⟩

def n588x122 : Record := ⟨(8, [w263, w309, w301, w285, w291, w281, w258, w252], [(w263, w270, w270), (w285, w291, w281)]), 0x154b28a2154b0000150b2882150b00001563288a15630000152328821523000028c228862896000028c228822892000028c2288e2e1d000028c22882289200001569288415690000152928821529000028c128822892000028c228c22a15000028c228822882000028c2288228820000288200001523150b150b000028c228c22d53000028c2150f160d000028c2150b150b000028c2150f160d000028c2150b150b00001529150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c2150b150b000028c21d0b1d0b0000150b000028c2152715270000000000000000000000000000000000000000000000000000152915231523000028c228c23365000028c215241524000028c115231523000028c215231523000028c21d231d230000152300000000000000000000000000000000000028c228c22a530000152928c21529000028c228c232e2000028c128c228d1000028c228c22a41000028c228c228c2000028c2000028c228c280770000152928c21529000028c228c28075000028c128c228d1000028c228c22e4d000028c228c228c2000028c2000028c2152a152a000028c115291529000028c215291529000028c21d291d2900001529000028c228c128c1000028c228c128c1000028c10000400c⟩

def n588x123 : Record := ⟨(9, [w309, w301, w285, w291, w281, w270, w258, w252], [(w285, w291, w281)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a152896400c400c28922892400c400c2e1d2e1d400c400c28922892400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d32e2160d160d400d2a51150b150b400d400d160d160d400d400d150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d40101d332cca15334010152328c2152340042a512a4528c6401232e228c228c24010400f2e4d2e4d4010400e28c228c240081d3929c415394014152928c21529400428d128c228c2401632e52a452a454004807a40104010807915270000000000000000000000000000000000000000000000004010152915231523401433654014336540102cd915a41524401628d1152315234010401000000000000000000000000000000000400833652b532a53401415292a511529802032e532e232e2401628d12a5128d14012806a401040104015807840141529401415294010401040178076401628d1401628d140104010400829d315aa152a401628d115291529401440084016800e⟩

def n588x124 : Record := ⟨(7, [w309, w343, w291, w281, w319, w270, w252], [(w319, w320, w258), (w343, w301, w320), (w320, w291, w281)]), 0x28c2289228920000400c32a632a60000154b28b6154b0000150b2892150b00001665289a166500001527289216250000166928961669000016292892162900001569289815690000152928921529000028d1289228920000400c2a152a15000028920000151b28ea151b0000150b28c2150b0000153728ca16350000152728c216250000163928c616390000162928c216290000153928c815390000152928c21529000028d128c228c2000032e52a452a45000028c200001527150b150b0000400d32c632c600001629150f150f00002a51150b150b00001529150b150b00002d59160d160d000028f9150c150c000028d1150b150b0000150b000016291527152700002a511527152700001529152715290000336516251625000028d915281626000028d1152716250000152700003365401433650000152916291529000032e5162a162a000028d1162916290000162900004014152a152a000028d11529152900001529000028d1⟩

def n588x125 : Record := ⟨(8, [w309, w343, w291, w281, w320, w270, w258, w252], [(w343, w301, w320), (w320, w291, w281)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a60000400c28962a150000400c2892289200001665289a166500001527289216250000166928961669000016292892162900001569289815690000152928921529000028d1289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b0000400d150b150b0000400d4013807c00001527150b150b0000400d32c632c600001629150f150f00002a59150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000150b0000401328c62a450000400328c228c20000153728ca16350000152728c216250000163928c616390000162928c216290000153928c815390000152928c21529000028d128c228c2000032e52a452a45000028c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028d940132cd9000028d1401628d100004013000000000000000000002a591527152700001529152715290000336516251625000028d915281626000028d1152716250000152700003365401433650000152916291529000032e5162a162a000028d1162916290000162900004014152a152a000028d11529152900001529000028d1⟩

def n588x126 : Record := ⟨(7, [w274, w309, w301, w291, w319, w270, w252], [(w319, w320, w258), (w274, w281, w281), (w320, w291, w281)]), 0x15271527289200001527152732a6000015271527154b000015031527150b000015271527166900001527152716290000152715271569000015251527152900001527152728920000152715272a150000152715272892000015271527162500001527000015131527151b000015031527150b000015271527163900001527152716290000152715271539000015251527152900001527152728c20000152715272a450000152715271e25000015271527162500001527000015271507150f000015271503150b000015251503150b000015271527160d000015271504150c000015271503150b00001527150315030000152715031503000015030000152515272a530000152515271529000015271527162a00001527152716290000152715271625000015271527162900001625000015271526152a0000152715251529000015271525172500001527152515290000152500001527152716a50000152715271625000015270000400c⟩

def n588x127 : Record := ⟨(8, [w274, w309, w301, w291, w320, w270, w258, w252], [(w274, w281, w281), (w320, w291, w281)]), 0x15271527154b000015071527150b000015271527289200001527152732a60000152715272a150000152315272892000015271527166900001527152716290000152715271569000015251527152900001527152728920000152715272a150000152715272892000015271527162500001527000015271517151b000015271507150b000015231507150b000015271527807e000015271507150f000015271507150b000015251507150b000015271527160d000015271508150c000015271507150b0000152715071605000015271507150b000015070000152715272a4500001523152728c2000015271527163900001527152716290000152715271539000015251527152900001527152728c20000152715272a450000152715271e2500001527152716250000152700000000000000000000000000000000000015251523152900001527152740140000152715242cd900001527152328d1000000000000000000001527152315230000152300001525152733650000152515271529000015271527162a00001527152716290000152715271625000015271527162900001625000015271526152a0000152715251529000015271525172500001527152515290000152500001527152716a50000152715271625000015270000400c⟩

def n588x128 : Record := ⟨(8, [w344, w309, w301, w291, w281, w270, w258, w252], [(w344, w320, w320), (w320, w291, w281)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a6000015632a1d16650000152328921625000016692a151669000016292892162900001569289415690000152928921529000028d1289228920000400c2a152a150000400c289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b00001523150b150b00002d5332c632c600001629150f150f00002a51150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000400d400d400d0000400d150b150b0000150b000015332a4d16350000152328c21625000016392a4516390000162928c216290000153928c415390000152928c21529000028d128c228c2000032e52a452a450000400f28c228c20000400e2a452a45000028c2000016291527152700002a51152315270000152915231529000033651625162500002cd915241626000028d1152316250000401215231523000000000000000000001523000033652a5333650000152916291529000032e5162a162a000028d116291629000040102a512a51000000000000000000001629000028d3152a152a000028d11529152900004015401340150000401415291529000015290000401728d128d1000040162cd92cd9000028d10000400c⟩

def n588x129 : Record := ⟨(7, [w345, w309, w301, w291, w281, w270, w252], [(w345, w319, w319), (w319, w320, w258), (w320, w291, w281)]), 0x150b150b28920000150b150b32a60000150b150b166500001503150b16250000150b150b16690000150b150b16290000150b150b156900001509150b15290000150b150b28920000150b150b2a150000150b150b28920000150b150b150b0000150b0000150b150b163500001503150b16250000150b150b16390000150b150b16290000150b150b153900001509150b15290000150b150b28c20000150b150b2a450000150b150b1d0b0000150b150b150b0000150b0000150b150715270000150b1503152700001509150315290000150b150b16250000150b150416260000150b150316250000150b150315030000150b15031503000015030000150b150b2a5300001509150b15290000150b150b162a0000150b150b16290000150b150b16090000150b150b150b0000150b0000150b150a152a0000150b150915290000150b150915090000150b15091509000015090000150b150b158b0000150b150b150b0000150b0000400c⟩

def n588x130 : Record := ⟨(7, [w345, w309, w301, w291, w281, w319, w270, w252], [(w345, w319, w319), (w319, w320, w258), (w320, w291, w281)]), 0x289200000000000032a6000000000000154b000000000000150b00000000000016650000000000001527000000000000166900000000000016290000000000001569000000000000152900000000000028920000000000002a15000000000000289200000000000032a600000000000000000000151b000000000000150b00000000000015370000000000001527000000000000163900000000000016290000000000001539000000000000152900000000000028c20000000000002a4500000000000028c20000000000003a6500000000000000000000150b0000000000002d53000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b00000000000000000000000000000000000000000000000000001527000000000000152700000000000015270000000000001625000000000000152800000000000015270000000000002d530000000000001527000000000000000000002a530000000000001529000000000000162a00000000000016290000000000002a51000000000000162900000000000000000000152a00000000000015290000000000002d5900000000000015290000000000000000000028d100000000000032e50000000000000000⟩

def n588x131 : Record := ⟨(7, [w309, w301, w291, w281, w346, w319, w270, w252], [(w346, w319, w270), (w319, w320, w258), (w320, w291, w281)]), 0x289200000000000032a6000000000000154b000000000000150b00000000000028b6000000000000289200000000000016650000000000001527000000000000166900000000000016290000000000001569000000000000152900000000000028920000000000002a1500000000000000000000151b00000000000000000000000000000000000000000000000000000000000015370000000000001527000000000000163900000000000016290000000000001539000000000000152900000000000028c20000000000002a450000000000000000000000000000000000000000000000000000150b0000000000002d53000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b0000000000000000000015370000000000001527000000000000163900000000000016290000000000001539000000000000152900000000000028f900000000000028d100000000000000000000152700000000000015270000000000001527000000000000162500000000000015280000000000001527000000000000000000002a530000000000001529000000000000162a000000000000162900000000000000000000152a00000000000015290000000000000000⟩

def n588x132 : Record := ⟨(7, [w263, w309, w301, w291, w281, w319, w252], [(w263, w270, w270), (w319, w320, w258), (w320, w291, w281)]), 0x154b28a6154b0000150b2882150b00001665288a166500001527288216250000166928861669000016292882162900001569288415690000152928821529000028c128822892000028c228c22a15000028c228822882000028c2288228820000288200001527150b150b000028c228c22d5300001629150f150f000028c2150b150b00001529150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c2150b150b000028c21d0b1d0b0000150b0000162915271527000028c2152715270000152915271529000028c216251625000028c215281626000028c115271625000028c215271625000028c21d271e2500001527000028c228c22a530000152916291529000028c2162a162a000028c116291629000028c216291629000028c21e291e2900001629000028c2152a152a000028c115291529000028c215291529000028c21d291d2900001529000028c228c128c1000028c228c128c1000028c10000400c⟩

def n588x133 : Record := ⟨(8, [w309, w301, w291, w281, w319, w270, w252], [(w319, w320, w258), (w320, w291, w281)]), 0x400c28c228922892400c400c32a632a6400c32c632a6154b400c150b2892150b400c2d532c9a1665400c162528921625400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c40031d1b3a65151b8083150b28c2150b40111e352cca16354010162528c2162540131e392a4516394007162928c2162940031d3929c415394014152928c21529400328d128c228c2401632e52a452a4540038084400d1625150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b40021529150b150b40142d59160d160d400232e5158c150c401628d1150b150b80828081400c16291625152740102a512d5315274008152917271529401433651625162540112cd916a61626401628d1162516254010807e401333652b532a534014152916291529401332e516aa162a401628d1162916294013806b400229d315aa152a401628d115291529401480354016800f⟩

def n588x134 : Record := ⟨(8, [w309, w301, w291, w281, w319, w320, w270, w252], [(w319, w320, w258), (w320, w291, w281)]), 0x28c2289228920000400c32a632a60000400c28962a150000400c289228920000154b28b6154b0000150b2892150b00001665289a166500001527289216250000166928961669000016292892162900001569289415690000152928921529000028d1289228920000400c2a152a15000028920000401328c62a450000400328c228c20000151b28ea151b0000150b28c2150b0000153728ca16350000152728c216250000163928c616390000162928c216290000153928c415390000152928c21529000028d128c228c2000032e52a452a45000028c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000152940131529000040134014807c000028d940132cd9000028d1401628d10000401300001527150b150b0000400d32c632c600001629150f150f00002a59150b150b00001529150b150b00002d59160d160d000028f9150c150c000028d1150b150b0000150b000000000000000000002a591527152700001529152715290000336516251625000028d915281626000028d1152716250000152700003365401333650000152916291529000032e5162a162a000028d11629162900001629000028d3152a152a000028d11529152900001529000028d1⟩

def n588x135 : Record := ⟨(8, [w263, w309, w301, w291, w281, w320, w258, w252], [(w263, w270, w270), (w320, w291, w281)]), 0x154b28a2154b0000150b2882150b000028c228862a15000028c22882289200001665288a166500001527288216250000166928861669000016292882162900001569288415690000152928821529000028c128822892000028c228c22a15000028c228822882000028c22882288200002882000028c2150b150b000028c228c2808400001527150b150b000028c228c232c600001629150f150f000028c2150b150b00001529150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c2150b150b000028c21d0b1d0b0000150b00000000000000000000000000000000000000000000000000000000000000000000152928c21529000028c228c24014000028c228c22cd9000028c128c228d1000028c228c22a45000028c228c228c2000028c20000000000000000000028c2152715270000152915271529000028c216251625000028c215281626000028c115271625000028c215271625000028c21d271e2500001527000028c228c233650000152916291529000028c2162a162a000028c116291629000028c216291629000028c21e291e2900001629000028c2152a152a000028c115291529000028c215291529000028c21d291d2900001529000028c228c128c1000028c228c128c1000028c10000400c⟩

def n588x136 : Record := ⟨(9, [w309, w301, w291, w281, w320, w270, w258, w252], [(w320, w291, w281)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c400c2a152a15400c400c28922892400c36652c9a1665400c162528921625400c2e592a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d400d150b150b400d400d80868085400d1625150b150b400d400d32c632c6400d1629160d150f400d2e59150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d4013400f2a452a454003400e28c228c240111e352cca16354010162528c2162540131e392a4516394007162928c2162940031d3929c415394014152928c21529400328d128c228c2401632e52a452a4540038087000000000000000000000000000000000000000000000000000000000000000040131529401515294014807d4014401440132cd940172cd9401628d1401628d140138080000000000000000040104010807915274008152917271529401433651625162540112cd916a61626401628d1162516254010807f40133365804433654014152916291529401332e516aa162a401628d1162916294013806c400229d315aa152a401628d1152915294014803640168010⟩

def n588x137 : Record := ⟨(7, [w274, w301, w291, w331, w270, w258, w252], [(w274, w281, w281), (w331, w309, w273), (w273, w291, w270)]), 0x15231523154b000015031523150b000015231523289200001523152332a600001523152328920000152315232d1b00001523152316690000152315231629000015231523156900001521152315290000152315232892000015231523152300001523000015231513151b000015231503150b000015231504150c000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231503150300001523150315030000150300001523152328c20000152315232d4b00001523152316390000152315231629000015231523153900001521152315290000152315231d23000015231523152300001523000015231523162a0000152315231629000015221523152a000015211523152900001523152315a300001523152315230000152300001523152332e40000152115231529000015231523162100001523152315230000152300001523152115210000152315211521000015210000400c⟩

def n588x138 : Record := ⟨(8, [w301, w291, w331, w281, w270, w258, w252], [(w331, w309, w273), (w273, w291, w270)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c28d128922892400c400c2d1b2d1b400c32e22a151669400c162928921629400c2d5929941569400c152928921529400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d32e5158c150c400d28d1150b150b400d1629160d150f400d400d150b150b400d1529150b150b400d2d59160d160d400d400d400e1d332cca1533400e152328c21523401728d128c228c2401732e52d4b2d4b400e1e3a2a461639400c162928c21629400e1d3929c415394014152928c21529400e400e40172cd915a41524401728d1152315234007162916251527401232e215231523400b152915231523401433651625162540078089401716aa32e5162a4017162928d11629401715aa29d3152a4014152928d1152940174017400b3365336332e440141529162915294012806d40148037⟩

def n588x139 : Record := ⟨(7, [w274, w309, w291, w342, w270, w258, w252], [(w274, w281, w281), (w342, w301, w273), (w273, w291, w270)]), 0x15231523154b000015031523150b000015231523289200001523152332a6000015231523156900001521152315290000152315231669000015231523162900001523152328920000152315232a150000152315232892000015231523152300001523000015231513151b000015231503150b000015211503150b000015231523160d000015231507150f000015231503150b000015231504150c000015231503150b0000152315031503000015231503150300001503000015231523153900001521152315290000152315231639000015231523162900001523152328c20000152315232a470000152315231d230000152315231523000015230000152315232a530000152315211529000015231522152a00001523152115290000152315211521000015231521152100001521000015231523162a0000152315231629000015231523162100001523152315230000152300001523152315a30000152315231523000015230000400c⟩

def n588x140 : Record := ⟨(8, [w309, w291, w342, w281, w270, w258, w252], [(w342, w301, w273), (w273, w291, w270)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2d5929941569400c152928921529400c2a532a151669400c162928921629400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1529150b150b400d2d59160d160d400d1629160d150f400d2a53150b150b400d32e5158c150c400d28d1150b150b400d400d400e1d332cca1533400e152328c21523400e1d3929c41539400e152928c21529400e2a532a471639400c162928c21629400e28d128c228c2401632e52a472a47400e400e40151529152315234015336516251625400716291625152740122a531523152340062cd915a41524401628d1152315234009808b40152a5333652a534015162915291529401529d315aa152a401628d11529152940154015400632e516aa162a401628d1162916294012806e40164006⟩

def n588x141 : Record := ⟨(8, [w309, w301, w291, w281, w347, w270, w258, w252], [(w347, w273, w281), (w273, w291, w270)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a60000400c28962a150000400c289228920000400c289a2a1d0000153728921e350000166928961669000016292892162900001569289415690000152928921529000028d1289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b0000400d150b150b0000400d32c632c600001537150b150b0000400d32c632c600001629150f150f00002a59150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000150b0000400e28ca2cca0000400e28c228c20000153728ca16350000153728c216350000163928c616390000162928c216290000153928c415390000152928c21529000028d128c228c2000032e52a4d2d4b000028c2000000000000000000000000000000000000162940101629000032e2400f32e200001529401515290000336540143365000028d940172cd9000028d1401628d100004011000016291537162900002a5915371d3700001529153715290000336516351e35000028d915381e36000028d115371e35000015370000336532e432e40000152916291529000032e5162a162a000028d11629162900001629000028d3152a152a000028d11529152900001529000028d1⟩

def n588x142 : Record := ⟨(7, [w309, w301, w273, w291, w281, w321, w258], [(w321, w322, w252), (w322, w291, w270), (w273, w291, w270)]), 0x28a2154f164d00002882150b150b00001523150b150b000028c628c62d5300001629150f150f000028c6150b150b000028c6151f161d000028c6150b150b00001529150b150b000028c6160d160d000028c6150c150c000028c5150b150b0000150b00001573288a1573000015232882152300001679288616790000162928821629000028c628962a15000028c62882288200001579288415790000152928821529000028c528822882000028c628c62a15000028820000162915271527000028c615231523000028c615371635000028c6152315230000152915231523000028c616251625000028c615241524000028c5152315230000152300000000000000000000000000000000000028c628c629c60000152916291529000028c5162a162a000028c51629162900001629000028c628c62a470000152928c61529000028c628c62a46000028c528c628d1000028c6000028c6152a152a000028c51529152900001529000028c5⟩

def n588x143 : Record := ⟨(8, [w309, w301, w273, w291, w281, w322, w258, w252], [(w322, w291, w270), (w273, w291, w270)]), 0x154b28a6154b0000150b2886150b000028c228862892000028c628c6808e00001563288e1563000015232886152300001679288616790000163928861639000028c628962a15000028c62886289200001569288815690000152928861529000028c528862892000028c628c62a1500002886000028c6150f151b000028c2150b150b00001523150b150b000028c628c62d5300001639150f160d000028c6150b150b000028c6151f161d000028c6150b150b00001529150b150b000028c6160d160d000028c6150c150c000028c5150b150b0000150b0000152728c615330000152328c2152300000000000000000000000000000000000000000000000000000000000000000000153928c415390000152928c21529000028c528c228c2000028c628c62d4b000028c20000163915271625000028c615231523000028c615371635000028c6152315230000152915231523000028c616251625000028c615241524000028c5152315230000152300000000000000000000000000000000000028c628c629c60000152916391529000028c5163a163a000028c51639163900001639000028c628c62a470000152928c61529000028c628c62a46000028c528c628d1000028c6000028c6152a152a000028c51529152900001529000028c5⟩

def n588x144 : Record := ⟨(8, [w274, w309, w301, w273, w291, w270, w258, w252], [(w274, w281, w281), (w273, w291, w270)]), 0x15231523154b000015031523150b000015231523289200001523152332a6000015231523166900001523152316290000152315232a1500001523152328920000152315231569000015211523152900001523152328920000152315232a150000152315232892000015231523152300001523000015231513151b000015231503150b000015231507150f000015231503150b0000152315171e1d000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b000015231503150300001523150315030000150300001523152316390000000000000000000000000000000000000000000000000000152315231539000015211523152900001523152328c20000152315232d4b0000152315231d230000152315231523000015230000000000000000000000000000000000001523152332e40000152115231529000015231523162a00001523152316290000152315231621000015231523152300001523000015231523808b0000152115231529000015231523808900001523152328d10000152315231e35000015231523152300001523000015231522152a0000152315211529000015231521152100001523152115210000152100001523152315a30000152315231523000015230000400c⟩

def n588x145 : Record := ⟨(9, [w309, w301, w273, w291, w281, w270, w258, w252], [(w273, w291, w270)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c32e22a151669400c162928921629400c400c2a152a15400c400c28922892400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d400d150b150b400d400d1e1d1e1d400d400d150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d400e1d332cca1533400e152328c21523400e400e808f1639000000000000000000000000000000000000000000000000400e1d3929c415394014152928c21529400e28d128c228c2401632e52d4b2d4b400e400e4007162916251527401232e215231523400e808d1e351e35400e400e15231523400a152915231523401433651625162540062cd915a41524401628d1152315234007809000000000000000000000000000000000400a3365336332e44014152916291529400632e516aa162a401628d1162916294012806f400e400e4015808c4014152940141529400e400e4017808a401628d1401628d1400e400e400629d315aa152a401628d1152915294014803840164006⟩

def n588x146 : Record := ⟨(7, [w274, w309, w301, w291, w270, w321, w258], [(w321, w322, w252), (w274, w281, w281), (w322, w291, w270)]), 0x15231523164d000015231503150b000015231513151b000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b0000152315031503000015231503150300001503000015231523289200001523152332a60000152315231e7900001523152316290000152315231d79000015211523152900001523152328920000152315232a150000152315232892000015231523152300001523000015231523163900001523152316290000152315231539000015211523152900001523152328d10000152315232a450000152315231d230000152315231523000015230000152315232a530000152115231529000015231523162a00001523152316290000152315231621000015231523152300001523000015231522152a0000152315211529000015231521152100001523152115210000152100001523152315a30000152315231523000015230000400c⟩

def n588x147 : Record := ⟨(8, [w274, w309, w301, w291, w270, w322, w258, w252], [(w274, w281, w281), (w322, w291, w270)]), 0x15231523154b000015031523150b00001523152328920000152315238092000015231523289200001523152332a60000152315231e790000152315231e390000152315231569000015211523152900001523152328920000152315232a150000152315232892000015231523152300001523000015231507160d000015231503150b000015231513161d000015231503150b000015231507160d000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b000015231503150300001523150315030000150300000000000000000000000000000000000000000000000000000000000000000000152315231d39000015211523152900001523152328d100001523152340160000152315231625000015231523152300001523000000000000000000001523152316390000152315231d39000015211523152900001523152328d10000152315232a450000152315231d330000152315231523000015230000152315232a5300001521152315290000152315231e3a0000152315231e390000152315231625000015231523152300001523000015231522152a0000152315211529000015231521152100001523152115210000152100001523152315a30000152315231523000015230000400c⟩

def n588x148 : Record := ⟨(7, [w348, w301, w291, w281, w270, w321, w258], [(w348, w309, w321), (w321, w322, w252), (w322, w291, w270)]), 0x2a35154f164d00002a15150b150b00002a65151b151b000028c6150b150b00001523150b150b00002d5332c62d5300001629150f150f00002a51150b150b00001529150b150b00002d59160d160d000028f1155028f1000028d1150b150b0000150b000028c62a152a150000400c33273327000015732a1d1665000015232a151523000016792a151e79000016292d1b1629000015792a171d79000015292a1515290000000000000000000000000000000000002a150000153328ce15330000152328c615230000163928c616390000162928c616290000153928c815390000152928c61529000028d128c628d1000032e52a452a45000028c6000016291527152700002a511523152300001529152315230000336516251625000028d9401628d9000028d11523152300001523000033652a532a530000152916291529000032e5401632e5000028d11629162900001629000028d3401628d3000028d11529152900001529000028d1⟩

def n588x149 : Record := ⟨(7, [w309, w301, w291, w349, w281, w270, w321, w258], [(w349, w281, w321), (w321, w322, w252), (w322, w291, w270)]), 0x154f000000000000150b000000000000151b000000000000150b000000000000150b00000000000032c6000000000000154f000000000000150b000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b00000000000000000000289200000000000032a60000000000001573000000000000000000000000000000000000000000000000000000000000167900000000000016290000000000001579000000000000152900000000000028920000000000002a15000000000000000000001533000000000000152300000000000028ce00000000000028c6000000000000163900000000000016290000000000001539000000000000152900000000000028c60000000000002a45000000000000000000000000000000000000000000000000000015270000000000001523000000000000152300000000000016250000000000001524000000000000152300000000000000000000167900000000000016290000000000001579000000000000152900000000000028d900000000000028d1000000000000000000002a530000000000001529000000000000162a000000000000162900000000000000000000152a00000000000015290000000000000000⟩

def n588x150 : Record := ⟨(7, [w350, w309, w301, w291, w281, w270, w258], [(w350, w321, w321), (w321, w322, w252), (w322, w291, w270)]), 0x2892151b151b00002882150b150b00001523150b150b0000289228922d5300001629150f150f00002892150b150b00001529150b150b00002892160d160d00002892150c150c00002891150b150b00002892150b150b00002892289228920000150b00001533288a15330000152328821523000016392886163900001629288216290000153928841539000015292882152900002891288228d10000289228922a45000028922882288200002892288228820000288200001629152715270000289215231523000015291523152300002892162516250000289215241524000028911523152300002892152315230000289228922892000015230000289228922a53000015291629152900002892162a162a0000289116291629000028921629162900002892289228920000162900002892152a152a0000289115291529000028921529152900002892289228920000152900002892289128910000289228912891000028910000400c⟩

def n588x151 : Record := ⟨(7, [w350, w309, w301, w291, w281, w270, w321, w258], [(w350, w321, w321), (w321, w322, w252), (w322, w291, w270)]), 0x28b2000000000000150b000000000000151b000000000000150b000000000000150b0000000000002d53000000000000150f000000000000150b000000000000150b000000000000160d000000000000150c000000000000150b000000000000150b00000000000032c600000000000000000000289200000000000032a6000000000000289a0000000000001523000000000000289600000000000016290000000000002894000000000000152900000000000028920000000000002a15000000000000000000000000000000000000000000000000000015330000000000001523000000000000163900000000000016290000000000001539000000000000152900000000000028c60000000000002a45000000000000400f00000000000028c60000000000000000000015270000000000001523000000000000152300000000000016250000000000001524000000000000152300000000000015230000000000002d53000000000000000000002a530000000000001529000000000000162a000000000000162900000000000016290000000000002a5100000000000000000000152a000000000000152900000000000015290000000000002d5900000000000000000000400200000000000028d10000000000000000⟩

def n588x152 : Record := ⟨(8, [w309, w301, w291, w281, w270, w321, w258], [(w321, w322, w252), (w322, w291, w270)]), 0x400d32a632c6164d400d2892150b150b400d3a651d1b151b400d2a45150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d400c2a4528922892400c400c32a632a640032d532c9a16658095152328921523400c2a512a151e79400c16292892162940052d5929941d794014152928921529400228d128922892401680942a152a1580978096400f1d332e4d1533400e15232a451523400c1e392a451639400e1629808e1629400f1d392b471539401415292a451529400f28d12ac628d1401632e52a452a45400e400f401316291625152740042a51152315234005152915231523401433651625162540032cd915a41524401628d11523152340038092401333652b532a534014152916291529401332e516aa162a401628d11629162940138070400529d315aa152a401628d1152915294014803940168011⟩

def n588x153 : Record := ⟨(9, [w309, w301, w291, w281, w270, w322, w258, w252], [(w322, w291, w270)]), 0x400c32c632a6154b400c150b2892150b400c400c28922892400c400c400f8098400c2a4528922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a151e79400c1e3928921e39400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d400d160d160d400d400d150b150b400d3a651d1b161d400d2a45150b150b400d1523150b150b400d2d5332c62d53400d1e39160d160d400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d00000000000000000000000000000000400f1625400f1625400f15234010152300000000000000000000000000000000400f1d39400f1d394014152940141529400f28d1401728d14016400f40164016400f400f400f1d332e4d1635400e15232a4515230000000000000000400e400e808f1639400f1d392b471d39401415292a451529400f28d12ac628d1401632e52a452a45400e400f40131e391625162540042a51152315234005152915231523401433651625162540032cd915a41524401628d11523152340038093401333652b532a53401415291e391529401332e51eba1e3a401628d11e391e3940138071400529d315aa152a401628d1152915294014803a40168012⟩

def n588x154 : Record := ⟨(8, [w277, w274, w309, w301, w291, w270, w258, w252], [(w277, w274, w291), (w274, w281, w281)]), 0x15231523154b000015031523150b000015231523289200001523152332a6000015231523166900001523152316290000152315231569000015211523152900001523152328920000152315232a15000015231523289200001523152315230000152315232a15000015231523289200001523000015231513151b000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b0000152315031503000015231503150300001523150732c6000015231503150b00001503000015231523163900001523152316290000152315231539000015211523152900001523152328c20000152315232a450000152315231d2300001523152315230000152315232a4500001523152328c20000152300001523152333650000152115231529000015231523162a0000152315231629000015231523162100000000000000000000000000000000000000000000000000001523000015231522152a000015231521152900001523152115210000152315211521000015231523336500001523152115290000152100001523152315a3000015231523152300001523152332e500001523152328d100001523000000000000000000000000000000000000400c00001523⟩

def n588x155 : Record := ⟨(7, [w274, w309, w351, w291, w270, w258, w252], [(w351, w278, w301), (w278, w274, w270), (w274, w281, w281)]), 0x15231523154b000015031523150b000015231523289200001523152332a6000015231523166900001523152316290000152315231569000015211523152900001523152328920000152315232a150000152315232892000015231523152300001523000015231511151b000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b0000152315031503000015231503150300001503000015231523163900001523152316290000152315231539000015211523152900001523152328c40000152315232a470000152315231d230000152315231523000015230000152315232a510000152115231529000015231523162a00001523152316290000152315231621000015231523152300001523000015231522152a0000152315211529000015231521152100001523152115210000152100001523152315a30000152315231523000015230000400c⟩

def n588x156 : Record := ⟨(8, [w278, w274, w309, w301, w291, w270, w258, w252], [(w278, w274, w270), (w274, w281, w281)]), 0x15231523154b000015031523150b000015231523289200001523152332a6000015231523166900001523152316290000152315231569000015211523152900001523152328920000152315232a150000152315232892000015231523152300001523152328920000152315232c9a00001523000015231513151b000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b00001523150315030000152315031503000015231513400d000015231503150b00001503000015231523163900001523152316290000152315231539000015211523152900001523152328d10000152315232d4b0000152315231d23000000000000000000000000000000000000000000000000000015230000152315232a530000152115231529000015231523162a0000152315231629000015231523162100001523152315230000152315232a51000015231523162900001523000015231522152a000015231521152900001523152115210000152315211521000015231523809b00001523152115290000152100001523152315a3000015231523152300001523152328d10000152315232cd900001523000000000000000000000000000000000000400c00001523⟩

def n588x157 : Record := ⟨(8, [w263, w274, w309, w301, w291, w258, w252], [(w263, w270, w270), (w274, w281, w281)]), 0x152332c632a6154b1523150b2892150b15232a512a151669152316292892162915232d59299415691523152928921529152328d1289228921523400c2a152a1515232d5328922892152315232c9a1523152328c232a628821523400c289228821523400c15231629160d150f15232a51150b150b15231529150b150b15232d59160d160d152332e5158c150c152328d1150b150b1523152332c6150315232d53150b1503152338e2150b150b152328c21d1b1d0b1523400d152333652b532a531523152916291529152332e516aa162a152328d116291629152316252a511621152315231629152315232a4516291629152328c21e391e291523805f152329d315aa152a152328d11529152915231523336515211523162515291521152329c415291529152328c21d391d291523803b152315a428d115a3152315232cd91523152328c232e528c115232a4528d128c115238013152328c21523152315232cca1d33153328c2400c1523400c⟩

def n588x158 : Record := ⟨(8, [w263, w274, w309, w301, w291, w270, w258, w252], [(w263, w270, w270), (w274, w281, w281)]), 0x15231523154b000015031523150b000015231523289200001523152332a6000015231523166900001523152316290000152315231569000015211523152900001523152328920000152315232a150000152315232892000015231523152300001523152332a60000152315232892000015230000152315231d1b000015231503150b000015231507150f000015231503150b000015211503150b000015231523160d000015231504150c000015231503150b00001523150315030000152315031503000015231503150b0000152315231d1b000015030000152315231e3900001523152316290000152315231d39000015211523152900001523152328d100001523152332e50000152315231d33000015231523152300000000000000000000000000000000000000000000152315232a530000152115231529000015231523162a00001523152316290000152315231621000015231523152300001523152316290000152315231e3900001523000015231522152a00001523152115290000152315211521000015231521152100001523152115290000152315231d390000152100001523152315a3000015231523152300001523152332e500001523152328d10000152300001523152315230000152315231d330000400c00000000⟩

def n588x159 : Record := ⟨(9, [w274, w309, w301, w291, w270, w258, w252], [(w274, w281, w281)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c2d5328922892400c15232c9a1523400c400c400d38e21d1b151b400d28c2150b150b400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d152332c61503400d2d53150b1503400d400d80931e392a4516398090162928c2162980571d3929c415394014152928c21529802f28d128c228c2401632e52a452a4540101d3328c21d23809c15232cca1523809e809d804f33652b532a534014152916291529802132e516aa162a401628d116291629401016252a511621809a15231629152380728060801b29d315aa152a401628d115291529401015233365152140141625152915214014803c401015a428d115a3401615232cd9152340168014400c400c⟩

def n588x160 : Record := ⟨(8, [w277, w309, w301, w291, w281, w270, w258, w252], [(w277, w274, w291), (w274, w281, w281)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a600001563289a156300001523289215230000166928961669000016292892162900001569289415690000152928921529000028d1289228920000400c2a152a150000400c28962a150000400c2892289200002892000028e2151b151b000028c2150b150b00001523150b150b00002d5332c62d5300001629150f150f00002e59150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000400d32c632c60000400d150b150b0000150b0000153328ca15330000152328c215230000163928c616390000162928c216290000153928c415390000152928c21529000028d128c228c2000032e52a452a450000400f28c62a450000400e28c228c2000028c20000162915271629000040101523152300001529152315230000336516253365000028d915241524000028d115231523000040101527162500000000000000000000152300003365400833650000152916291529000032e5162a162a000028d1162916290000000000000000000000000000000000001629000028d3152a152a000028d11529152900004015336533650000401415291529000015290000401732e532e50000401628d128d1000028d100004012⟩

def n588x161 : Record := ⟨(8, [w274, w309, w301, w291, w270, w323, w258, w252], [(w323, w281, w270), (w274, w281, w281)]), 0x15331533154b0000150b1533150b000015331533289200001523153332a6000015331533289200001533153332a6000015331533166900001533153316290000153315331569000015291533152900001533153328920000153315332a1500001533153328920000153315331d330000153300001523150b150b00001533153332c6000015331513151b00001533150b150b00001533150f150f00001533150b150b00001529150b150b000015331533160d00001533150c150c00001533150b150b0000153315131d1300001533150b150b0000150b00000000000000000000000000000000000015331527162900001533152332e20000152915231529000015331533336500001533152428d100001533152332e50000000000000000000015331523152300001523000015331533163900001533153316290000153115331539000015291533152900001533153328d10000153315332d4b0000153315331d330000153315332cca00001d330000153315332a530000152915331529000015331533162a00001533153316290000153315331e3100001533153316290000153300001533152a152a00001533152915290000153315311d310000153315291529000015290000153315331db30000153315331d33000015330000400c⟩

def n588x162 : Record := ⟨(8, [w263, w274, w309, w301, w291, w281, w258, w252], [(w263, w270, w270), (w274, w281, w281)]), 0x154b28a2154b0000150b2882150b0000156328c22c9a00001523288228920000166928861669000016292882162900001569288415690000152928821529000028c128822892000028c228c22a15000028c228822892000028c228c22c9a000028c228822882000028c2288228820000288200001523150b150b000028c228c232c600001629150f150f000028c2150b150b00001529150b150b000028c2160d160d000028c2150c150c000028c1150b150b000028c228c232c6000028c2150b150b000028c2150b150b000028c21d0b1d0b0000150b0000162915271629000028c215232a510000152915231529000028c216253365000028c215242cd9000028c1152328d100000000000000000000000000000000000028c215232cca000028c21d2328c200000000000028c228c22a530000152916291529000028c2162a162a000028c116291629000028c228c22a51000028c216291629000028c216291629000028c21e291e2900001629000028c2152a152a000028c115291529000028c228c23365000028c215291529000028c215291529000028c21d291d2900001529000028c228c128d1000028c228c22cd9000028c228c128c1000028c228c128c1000028c1000028c228c228c2000028c228c22cca000000000000400c⟩

def n588x163 : Record := ⟨(9, [w274, w309, w301, w291, w281, w270, w258, w252], [(w274, w281, w281)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c400c2c9a2c9a400c400c28922892400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c28922892400c400c2c9a2c9a400c400c400d38e21d1b151b400d28c2150b150b400d400d150b150b400d400d32c632c6400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d32c632c6400d400d150b150b400d400d401080a12cca2cca4010401028c228c240031e392a4516394007162928c2162940081d3929c415394014152928c21529400328d128c228c2401632e52a452a454010400f28c228c24010400e2cca2cca400380a240101629807f162940102a5140102a514010152940081529401433654014336540102cd9802a2cd9401628d1401628d10000000000000000000000000000000000000000400833652b532a534014152916291529802232e516aa162a401628d116291629401040102a512a51401080a01629162940078061400829d315aa152a401628d11529152940104010336533654014401415291529401440084010401728d128d1401640162cd92cd94016801500000000⟩

def n588x164 : Record := ⟨(8, [w309, w301, w291, w281, w352, w270, w258, w252], [(w352, w291, w187), (w187, w281, w270)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a60000400c28962a150000400c2892289200001563289a156300001523289215230000167928961e790000163928921e3900001569289415690000152928921529000028d1289228920000400c2a152a1500002892000028e2151b161d000028c2150b150b0000400d150f160d0000400d150b150b00001523150b150b0000400d32c632c600001639150f160d00002a59150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000150b0000400e28c62a450000400e28c228c20000153328ca15330000152328c215230000163928c616390000163928c216390000153928c41d390000152928c21529000028d128c228c2000032e52a452a45000028c2000015274010162500001523400f1523000000000000000000000000000000000000153940151d390000152940141529000028d940172cd9000028d1401628d100004013000016391527162500002a591523152300001529152315230000336516251625000028d915241524000028d1152315230000152300003365400833650000152916391529000032e5163a1e3a000028d116391e3900001639000028d3152a152a000028d11529152900001529000028d1⟩

def n588x165 : Record := ⟨(9, [w309, w301, w291, w187, w281, w270, w258, w252], [(w187, w281, w270)]), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c35632c9a1563400c152328921523400c400c2c9a2c9a400c400c28922892400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d38e21d1b1d1b400d28c2150b150b400d1523150b150b400d400d32c632c6400d400d1d1b1d1b400d400d150b150b400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d400e400e40101533000000000000000000000000000000000000000000000000400e1e392a451e39400e162928c21629400e1d3929c41d394014152928c21529400e28d128c228c2401632e52a452a45400e400e00000000000000000000000000000000401016291625152740102a51152315234010152915231523401433651625162540102cd915a41524401628d11523152340104010400e1e3980a41e39400e1629400e1629400e1d3940151d394014152940141529400e2cd940172cd9401628d1401628d1400e400e400833652b532a534014152916291529400632e516aa162a401628d11629162940018062400629d315aa152a401628d1152915294014400840164006⟩

def n588x166 : Record := ⟨(8, [w309, w301, w353, w291, w281, w270, w258, w252], [(w353, w291, w323), (w323, w281, w270)]), 0x154b28b2154b0000150b2892150b000028c2289228920000400c32a632a600001563289a15630000152328921523000032e228962a150000400c289228920000400c28962a150000400c2892289200001569289415690000152928921529000028d1289228920000400c2a152a1500002892000028e2151b151b000028c2150b150b00001523150b150b00002d5332c62d53000032e2150f160d0000400d150b150b0000400d150f160d0000400d150b150b00001529150b150b00002d59160d160d000028f1150c150c000028d1150b150b0000150b0000153328ca15330000152328c215230000337328c628c6000032e228c228c20000400f28ce2e4d0000400e28c228c20000153928c415390000152928c21529000028d128c228c2000032e52a4d2d4b000028c2000032ea15271527000032e2152315230000400e15371e35000040101523152300001529152315230000336516351e35000028d915241524000028d11523152300001523000000000000000000000000000000000000336532e432e40000152932e21529000032e532e232e2000028d1336328d1000032e2000040124015401500001529401415290000401240174017000028d1401628d100004012000028d3152a152a000028d11529152900001529000028d1⟩

def n588x167 : Record := ⟨(9, [w309, w301, w291, w281, w270, w323, w258, w252], [(w323, w281, w270)]), 0x400c32c632a6154b400c150b2892150b400c400c28922892400c400c32a632a6400c2cca28922892400c400c32a632a6400c2d532c9a1d73400c1d3328921d33400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d400d150b150b400d400d32c632c6400d3cea1d1b151b400d2cca150b150b400d1d33150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d0000000000000000000000000000000000000000000000000000000000000000400f1629400f1629400f32e280a632e2400f1529400f15294014336540143365400f28d1401728d1401632e5401632e5400f400f0000000000000000400e400e40101533400f1e392e4d1639400e16292cca1629400f1d392d4b1539401415292cca1529400f28d12cca28d1401632e52d4b2d4b400e400f401116291e35162940102a511d331d33400815291d331529401433651e351e3540112cd91db41d34401628d11d331d33401080a1400533652b532a534014152916291529802432e516aa162a401628d11629162940078063400529d315aa152a401628d1152915294014803d40168016⟩

def n588x168 : Record := ⟨(9, [w263, w309, w301, w291, w281, w258, w252], [(w263, w270, w270)]), 0x400c32c632a6154b400c150b2892150b400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c28c232a62882400c400c28922882400c400c400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d38e2150b150b400d28c21d1b1d0b400d400d8087162916251527807a2a511523152380531529152315234014336516251625802b2cd915a41524401628d115231523400e2cca15231523400f28c21d331d2380a2809d805033652b532a534014152916291529802532e516aa162a401628d116291629400e2a4516291629400f28c21e391e2980738064801c29d315aa152a401628d115291529400e29c415291529401428c21d391d294014803e400e28c232e528c140162a4528d128c140168017400c400c⟩

def n588x169 : Record := ⟨(9, [w263, w309, w301, w291, w281, w270, w258, w252], [(w263, w270, w270)]), 0x400c32c632a6154b400c150b2892150b400c400c28922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c32a632a6400c400c28922892400c400c400d400d1d1b1d1b400d400d150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d150b150b400d400d1d1b1d1b400d400d400e1d33400f1d33400e1523400e1523400e1e39400f1e39400e1629400e1629400e1d39400f1d394014152940141529400e28d1400f28d1401632e5401632e50000000000000000000000000000000000000000400316291625152740042a51152315234005152915231523401433651625162540062cd915a41524401628d115231523400e400e15231523400e400f1d331d334003809e400533652b532a534014152916291529400632e516aa162a401628d116291629400e400e16291629400e400f1e391e3940048065400629d315aa152a401628d115291529400e400e15291529401440141d391d394014803f400e401732e532e54016401628d128d14016400600000000⟩

def n588x170 : Record := ⟨(10, [w309, w301, w291, w281, w270, w258, w252], []), 0x400c32c632a6154b400c150b2892150b400c28c228922892400c400c32a632a6400c2d532c9a1563400c152328921523400c2a512a151669400c162928921629400c2d5929941569400c152928921529400c28d128922892400c400c2a152a15400c400c400d38e21d1b151b400d28c2150b150b400d1523150b150b400d2d5332c62d53400d1629160d150f400d2a51150b150b400d1529150b150b400d2d59160d160d400d32e5158c150c400d28d1150b150b400d400d80a71d332cca153380a5152328c2152380991e392a4516398091162928c2162980581d3929c415394014152928c21529803028d128c228c2401632e52a452a4580a980a88088162916251527807b2a511523152380541529152315234014336516251625802c2cd915a41524401628d11523152380a3809f805133652b532a534014152916291529802632e516aa162a401628d11629162980748066801d29d315aa152a401628d1152915294014804040168018⟩

def nodes588 (j : Nat) : Record := (if Nat.blt j 85 then (if Nat.blt j 42 then (if Nat.blt j 21 then (if Nat.blt j 10 then (if Nat.blt j 5 then (if Nat.blt j 2 then (if Nat.blt j 1 then n588x0 else n588x1) else (if Nat.blt j 3 then n588x2 else (if Nat.blt j 4 then n588x3 else n588x4))) else (if Nat.blt j 7 then (if Nat.blt j 6 then n588x5 else n588x6) else (if Nat.blt j 8 then n588x7 else (if Nat.blt j 9 then n588x8 else n588x9)))) else (if Nat.blt j 15 then (if Nat.blt j 12 then (if Nat.blt j 11 then n588x10 else n588x11) else (if Nat.blt j 13 then n588x12 else (if Nat.blt j 14 then n588x13 else n588x14))) else (if Nat.blt j 18 then (if Nat.blt j 16 then n588x15 else (if Nat.blt j 17 then n588x16 else n588x17)) else (if Nat.blt j 19 then n588x18 else (if Nat.blt j 20 then n588x19 else n588x20))))) else (if Nat.blt j 31 then (if Nat.blt j 26 then (if Nat.blt j 23 then (if Nat.blt j 22 then n588x21 else n588x22) else (if Nat.blt j 24 then n588x23 else (if Nat.blt j 25 then n588x24 else n588x25))) else (if Nat.blt j 28 then (if Nat.blt j 27 then n588x26 else n588x27) else (if Nat.blt j 29 then n588x28 else (if Nat.blt j 30 then n588x29 else n588x30)))) else (if Nat.blt j 36 then (if Nat.blt j 33 then (if Nat.blt j 32 then n588x31 else n588x32) else (if Nat.blt j 34 then n588x33 else (if Nat.blt j 35 then n588x34 else n588x35))) else (if Nat.blt j 39 then (if Nat.blt j 37 then n588x36 else (if Nat.blt j 38 then n588x37 else n588x38)) else (if Nat.blt j 40 then n588x39 else (if Nat.blt j 41 then n588x40 else n588x41)))))) else (if Nat.blt j 63 then (if Nat.blt j 52 then (if Nat.blt j 47 then (if Nat.blt j 44 then (if Nat.blt j 43 then n588x42 else n588x43) else (if Nat.blt j 45 then n588x44 else (if Nat.blt j 46 then n588x45 else n588x46))) else (if Nat.blt j 49 then (if Nat.blt j 48 then n588x47 else n588x48) else (if Nat.blt j 50 then n588x49 else (if Nat.blt j 51 then n588x50 else n588x51)))) else (if Nat.blt j 57 then (if Nat.blt j 54 then (if Nat.blt j 53 then n588x52 else n588x53) else (if Nat.blt j 55 then n588x54 else (if Nat.blt j 56 then n588x55 else n588x56))) else (if Nat.blt j 60 then (if Nat.blt j 58 then n588x57 else (if Nat.blt j 59 then n588x58 else n588x59)) else (if Nat.blt j 61 then n588x60 else (if Nat.blt j 62 then n588x61 else n588x62))))) else (if Nat.blt j 74 then (if Nat.blt j 68 then (if Nat.blt j 65 then (if Nat.blt j 64 then n588x63 else n588x64) else (if Nat.blt j 66 then n588x65 else (if Nat.blt j 67 then n588x66 else n588x67))) else (if Nat.blt j 71 then (if Nat.blt j 69 then n588x68 else (if Nat.blt j 70 then n588x69 else n588x70)) else (if Nat.blt j 72 then n588x71 else (if Nat.blt j 73 then n588x72 else n588x73)))) else (if Nat.blt j 79 then (if Nat.blt j 76 then (if Nat.blt j 75 then n588x74 else n588x75) else (if Nat.blt j 77 then n588x76 else (if Nat.blt j 78 then n588x77 else n588x78))) else (if Nat.blt j 82 then (if Nat.blt j 80 then n588x79 else (if Nat.blt j 81 then n588x80 else n588x81)) else (if Nat.blt j 83 then n588x82 else (if Nat.blt j 84 then n588x83 else n588x84))))))) else (if Nat.blt j 128 then (if Nat.blt j 106 then (if Nat.blt j 95 then (if Nat.blt j 90 then (if Nat.blt j 87 then (if Nat.blt j 86 then n588x85 else n588x86) else (if Nat.blt j 88 then n588x87 else (if Nat.blt j 89 then n588x88 else n588x89))) else (if Nat.blt j 92 then (if Nat.blt j 91 then n588x90 else n588x91) else (if Nat.blt j 93 then n588x92 else (if Nat.blt j 94 then n588x93 else n588x94)))) else (if Nat.blt j 100 then (if Nat.blt j 97 then (if Nat.blt j 96 then n588x95 else n588x96) else (if Nat.blt j 98 then n588x97 else (if Nat.blt j 99 then n588x98 else n588x99))) else (if Nat.blt j 103 then (if Nat.blt j 101 then n588x100 else (if Nat.blt j 102 then n588x101 else n588x102)) else (if Nat.blt j 104 then n588x103 else (if Nat.blt j 105 then n588x104 else n588x105))))) else (if Nat.blt j 117 then (if Nat.blt j 111 then (if Nat.blt j 108 then (if Nat.blt j 107 then n588x106 else n588x107) else (if Nat.blt j 109 then n588x108 else (if Nat.blt j 110 then n588x109 else n588x110))) else (if Nat.blt j 114 then (if Nat.blt j 112 then n588x111 else (if Nat.blt j 113 then n588x112 else n588x113)) else (if Nat.blt j 115 then n588x114 else (if Nat.blt j 116 then n588x115 else n588x116)))) else (if Nat.blt j 122 then (if Nat.blt j 119 then (if Nat.blt j 118 then n588x117 else n588x118) else (if Nat.blt j 120 then n588x119 else (if Nat.blt j 121 then n588x120 else n588x121))) else (if Nat.blt j 125 then (if Nat.blt j 123 then n588x122 else (if Nat.blt j 124 then n588x123 else n588x124)) else (if Nat.blt j 126 then n588x125 else (if Nat.blt j 127 then n588x126 else n588x127)))))) else (if Nat.blt j 149 then (if Nat.blt j 138 then (if Nat.blt j 133 then (if Nat.blt j 130 then (if Nat.blt j 129 then n588x128 else n588x129) else (if Nat.blt j 131 then n588x130 else (if Nat.blt j 132 then n588x131 else n588x132))) else (if Nat.blt j 135 then (if Nat.blt j 134 then n588x133 else n588x134) else (if Nat.blt j 136 then n588x135 else (if Nat.blt j 137 then n588x136 else n588x137)))) else (if Nat.blt j 143 then (if Nat.blt j 140 then (if Nat.blt j 139 then n588x138 else n588x139) else (if Nat.blt j 141 then n588x140 else (if Nat.blt j 142 then n588x141 else n588x142))) else (if Nat.blt j 146 then (if Nat.blt j 144 then n588x143 else (if Nat.blt j 145 then n588x144 else n588x145)) else (if Nat.blt j 147 then n588x146 else (if Nat.blt j 148 then n588x147 else n588x148))))) else (if Nat.blt j 160 then (if Nat.blt j 154 then (if Nat.blt j 151 then (if Nat.blt j 150 then n588x149 else n588x150) else (if Nat.blt j 152 then n588x151 else (if Nat.blt j 153 then n588x152 else n588x153))) else (if Nat.blt j 157 then (if Nat.blt j 155 then n588x154 else (if Nat.blt j 156 then n588x155 else n588x156)) else (if Nat.blt j 158 then n588x157 else (if Nat.blt j 159 then n588x158 else n588x159)))) else (if Nat.blt j 165 then (if Nat.blt j 162 then (if Nat.blt j 161 then n588x160 else n588x161) else (if Nat.blt j 163 then n588x162 else (if Nat.blt j 164 then n588x163 else n588x164))) else (if Nat.blt j 168 then (if Nat.blt j 166 then n588x165 else (if Nat.blt j 167 then n588x166 else n588x167)) else (if Nat.blt j 169 then n588x168 else (if Nat.blt j 170 then n588x169 else n588x170))))))))

def test588 := recordOK w311 w312 cuts588 nodes588

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x0 : treeBlock 0 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x8 : treeBlock 8 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x16 : treeBlock 16 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x24 : treeBlock 24 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x32 : treeBlock 32 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x40 : treeBlock 40 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x48 : treeBlock 48 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x56 : treeBlock 56 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x64 : treeBlock 64 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x72 : treeBlock 72 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x80 : treeBlock 80 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x88 : treeBlock 88 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x96 : treeBlock 96 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x104 : treeBlock 104 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x112 : treeBlock 112 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x120 : treeBlock 120 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x128 : treeBlock 128 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x136 : treeBlock 136 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x144 : treeBlock 144 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x152 : treeBlock 152 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x160 : treeBlock 160 8 test588 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert588x168 : treeBlock 168 3 test588 = true := by decide +kernel

theorem lower588 : Lower w311 base588 w312 11 := by
  apply rootLower (cap := 10) (witnesses := evidence588) (by unfold properWord; decide +kernel) (stockMaskedOfCheck (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact recordSound (nodes := nodes588) (by unfold Masked; decide +kernel) known588 (@treeBlock_merge 0 88 83 _ (@treeBlock_merge 0 40 48 _ (@treeBlock_merge 0 16 24 _ (@treeBlock_merge 0 8 8 _ cert588x0 cert588x8) (@treeBlock_merge 16 8 16 _ cert588x16 (@treeBlock_merge 24 8 8 _ cert588x24 cert588x32))) (@treeBlock_merge 40 24 24 _ (@treeBlock_merge 40 8 16 _ cert588x40 (@treeBlock_merge 48 8 8 _ cert588x48 cert588x56)) (@treeBlock_merge 64 8 16 _ cert588x64 (@treeBlock_merge 72 8 8 _ cert588x72 cert588x80)))) (@treeBlock_merge 88 40 43 _ (@treeBlock_merge 88 16 24 _ (@treeBlock_merge 88 8 8 _ cert588x88 cert588x96) (@treeBlock_merge 104 8 16 _ cert588x104 (@treeBlock_merge 112 8 8 _ cert588x112 cert588x120))) (@treeBlock_merge 128 24 19 _ (@treeBlock_merge 128 8 16 _ cert588x128 (@treeBlock_merge 136 8 8 _ cert588x136 cert588x144)) (@treeBlock_merge 152 8 11 _ cert588x152 (@treeBlock_merge 160 8 3 _ cert588x160 cert588x168))))) 170 (by decide)

def fact588 : Bound := (w311, base588, 11, w312)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def targetFn (x : Fin 7 → Bool) := (338927114137242286008542168578940469248 : ℕ).testBit (tableIndex x)

def net : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [11, 0]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [12, 16]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 targetFn 11 := by
  refine ⟨net, by simp [net, FanInTwo], by decide, ?_⟩
  decide +kernel

def raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) : HasCircuitSize 7 targetFn t → 11 ≤ t := by
  exact hcsLower (n := 7) raw 0xfefafce0fefa0000fc00fc0000000000 11 targetFn (by decide +kernel) (by decide +kernel) lower588 t

end PEqualNP.Outside.V_meta_113380__k11

theorem PEqualNP.Outside.V_meta_113380__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927114137242286008542168578940469248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338927114137242286008542168578940469248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_113380__k11.upper, PEqualNP.Outside.V_meta_113380__k11.lower⟩
