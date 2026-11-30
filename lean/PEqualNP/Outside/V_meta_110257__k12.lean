import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_110257__k12
def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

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

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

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

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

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

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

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

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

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

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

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

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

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

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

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

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2


theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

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

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal


def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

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

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]


def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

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


def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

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

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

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


def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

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

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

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

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w


def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

abbrev Entry110 := Nat × List Nat × Nat × Nat

def chose110 (base : List Entry110) (token : Nat) : List Entry110 :=
  List.rec (motive := fun _ => Nat → List Entry110) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

theorem chose110Sub (base : List Entry110) (token : Nat) : (chose110 base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then chose110 ws (token >>> 1)
      else w :: chose110 ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ i s, WordViable mask goal s → cut i s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (fun i => dagCheckNode mask goal chart (cut i) count
      (dagTrace mask stock fuel forest) moves links sample tags i) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart (cut i) count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound i _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {choose : Nat → Nat} {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (fun i => dagCheckNode mask goal chart (dagKnownCloses goal (chose110 bounds (choose i)))
      count (dagTrace mask stock fuel forest) moves links sample tags i) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have localCutOK (i : Nat) (s) (h : WordViable mask goal s) :
      dagKnownCloses goal (chose110 bounds (choose i)) s = false := by
    rw [dagKnownClosesEq]
    have inside := (chose110Sub bounds (choose i)).subset
    exact knownClosesSound (fun b hb => known b (inside hb)) (fun b hb => submasks b (inside hb)) h
  have finish := dagAllNodes maskBounds goalMask chartOK localCutOK autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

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

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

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
def chunkLinks110 (index data : Nat → Nat) (sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := index parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := data mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)



abbrev Verified110 (e : Entry110) := Lower e.1 e.2.1 e.2.2.2 e.2.2.1

theorem masks110 {m : Nat} {bs : List Entry110}
    (h : bs.all (fun e => m &&& e.1 == e.1) = true) : ∀ b ∈ bs, m &&& b.1 = b.1 := by
  intro b hb
  exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)

theorem noMoves110 (m g : Nat) : DagMovesOK m g 128 #[] := by
  intro i x h
  simp at h

def e693 : Entry110 := (0x1100110011001100,[0x1000100010001000,0x1100000011000000,0x1100110000000000],4,0x1100100010000000)
def w693 := unpackWitnesses e693.2.1 [14360,276492,546828]

def df693 (j : Nat) : Nat := unpack 0xe 4 j
def f693 (j : Nat) : Nat × Nat := (df693 j &&& 1, df693 j >>> 1)
def li693 (j : Nat) : Nat := unpack 0x9 2 j
def ld693 (j : Nat) : Nat := unpack 0x7 4 j
def l693 := chunkLinks110 li693 ld693 1 3 1 0 2
def ct693 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28,44,56,28,44,56,28,44,56,28,44,56,12,24,40,12,24,40,12,24,40,12,24,40],rfl⟩
def b693 : List Entry110 := []
def d693 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa693 : Nat × Nat := (0x140e0502c0c0e0301c060b0181c,6)
def ta693 := dagTraceTags e693.1 6 (dagTagBases e693.2.1 0x3ab57 0x30303 6) 3 f693
def st693 := dagTrace e693.1 e693.2.1 3 f693
def ch693 (j : Nat) := dagCheckNode e693.1 e693.2.2.2 ct693 (dagKnownCloses e693.2.2.2 (chose110 b693 (d693 j))) 1 st693 #[] l693 sa693 ta693 j
def ro693 := dagCheckRoots e693.1 e693.2.2.2 ct693 (dagKnownCloses e693.2.2.2 b693) w693 (dagRef 1 st693 #[] l693 0) e693.2.1 3

def e699 : Entry110 := (0x5500550055005500,[0x4400440044004400,0x5000500050005000,0x5500000055000000,0x5500550000000000],5,0x5500540050000000)
def w699 := unpackWitnesses e699.2.1 [21544,276504,538636,807946]

def e711 : Entry110 := (0x1010101010101010,[0x1000100010001000,0x1010000010100000,0x1010101000000000],4,0x1010100010000000)
def w711 := unpackWitnesses e711.2.1 [14356,276492,546828]

def df711 (j : Nat) : Nat := unpack 0xe 4 j
def f711 (j : Nat) : Nat × Nat := (df711 j &&& 1, df711 j >>> 1)
def li711 (j : Nat) : Nat := unpack 0x9 2 j
def ld711 (j : Nat) : Nat := unpack 0x7 4 j
def l711 := chunkLinks110 li711 ld711 1 3 1 0 2
def ct711 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28,44,52,28,44,52,28,44,52,28,44,52,12,20,36,12,20,36,12,20,36,12,20,36],rfl⟩
def b711 : List Entry110 := []
def d711 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa711 : Nat × Nat := (0x120d0482c0a0d0281c060b0181c,6)
def ta711 := dagTraceTags e711.1 6 (dagTagBases e711.2.1 0x3ab57 0x30303 6) 3 f711
def st711 := dagTrace e711.1 e711.2.1 3 f711
def ch711 (j : Nat) := dagCheckNode e711.1 e711.2.2.2 ct711 (dagKnownCloses e711.2.2.2 (chose110 b711 (d711 j))) 1 st711 #[] l711 sa711 ta711 j
def ro711 := dagCheckRoots e711.1 e711.2.2.2 ct711 (dagKnownCloses e711.2.2.2 b711) w711 (dagRef 1 st711 #[] l711 0) e711.2.1 3

def e712 : Entry110 := (0x2020202020202020,[0x2000200020002000,0x2020000020200000,0x2020202000000000],4,0x2020200020000000)
def w712 := unpackWitnesses e712.2.1 [14869,277005,547341]

def df712 (j : Nat) : Nat := unpack 0xe 4 j
def f712 (j : Nat) : Nat × Nat := (df712 j &&& 1, df712 j >>> 1)
def li712 (j : Nat) : Nat := unpack 0x9 2 j
def ld712 (j : Nat) : Nat := unpack 0x7 4 j
def l712 := chunkLinks110 li712 ld712 1 3 1 0 2
def ct712 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[29,45,53,29,45,53,29,45,53,29,45,53,13,21,37,13,21,37,13,21,37,13,21,37],rfl⟩
def b712 : List Entry110 := []
def d712 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa712 : Nat × Nat := (0x128d44a2d0a8d42a1d068b41a1d,6)
def ta712 := dagTraceTags e712.1 6 (dagTagBases e712.2.1 0x3ab57 0x30303 6) 3 f712
def st712 := dagTrace e712.1 e712.2.1 3 f712
def ch712 (j : Nat) := dagCheckNode e712.1 e712.2.2.2 ct712 (dagKnownCloses e712.2.2.2 (chose110 b712 (d712 j))) 1 st712 #[] l712 sa712 ta712 j
def ro712 := dagCheckRoots e712.1 e712.2.2.2 ct712 (dagKnownCloses e712.2.2.2 b712) w712 (dagRef 1 st712 #[] l712 0) e712.2.1 3

def e694 : Entry110 := (0x2200220022002200,[0x2000200020002000,0x2200000022000000,0x2200220000000000],4,0x2200200020000000)
def w694 := unpackWitnesses e694.2.1 [14873,277005,547341]

def df694 (j : Nat) : Nat := unpack 0xe 4 j
def f694 (j : Nat) : Nat × Nat := (df694 j &&& 1, df694 j >>> 1)
def li694 (j : Nat) : Nat := unpack 0x9 2 j
def ld694 (j : Nat) : Nat := unpack 0x7 4 j
def l694 := chunkLinks110 li694 ld694 1 3 1 0 2
def ct694 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[29,45,57,29,45,57,29,45,57,29,45,57,13,25,41,13,25,41,13,25,41,13,25,41],rfl⟩
def b694 : List Entry110 := []
def d694 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa694 : Nat × Nat := (0x148e4522d0c8e4321d068b41a1d,6)
def ta694 := dagTraceTags e694.1 6 (dagTagBases e694.2.1 0x3ab57 0x30303 6) 3 f694
def st694 := dagTrace e694.1 e694.2.1 3 f694
def ch694 (j : Nat) := dagCheckNode e694.1 e694.2.2.2 ct694 (dagKnownCloses e694.2.2.2 (chose110 b694 (d694 j))) 1 st694 #[] l694 sa694 ta694 j
def ro694 := dagCheckRoots e694.1 e694.2.2.2 ct694 (dagKnownCloses e694.2.2.2 b694) w694 (dagRef 1 st694 #[] l694 0) e694.2.1 3

def e721 : Entry110 := (0x2222222222222222,[0x2020202020202020,0x2200220022002200,0x2222000022220000,0x2222222200000000],5,0x2222200020000000)
def w721 := unpackWitnesses e721.2.1 [14873,277013,539149,809485]

def e714 : Entry110 := (0x4040404040404040,[0x4000400040004000,0x4040000040400000,0x4040404000000000],4,0x4040400040000000)
def w714 := unpackWitnesses e714.2.1 [15382,277518,547854]

def df714 (j : Nat) : Nat := unpack 0xe 4 j
def f714 (j : Nat) : Nat × Nat := (df714 j &&& 1, df714 j >>> 1)
def li714 (j : Nat) : Nat := unpack 0x9 2 j
def ld714 (j : Nat) : Nat := unpack 0x7 4 j
def l714 := chunkLinks110 li714 ld714 1 3 1 0 2
def ct714 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30,46,54,30,46,54,30,46,54,30,46,54,14,22,38,14,22,38,14,22,38,14,22,38],rfl⟩
def b714 : List Entry110 := []
def d714 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa714 : Nat × Nat := (0x130d84c2e0b0d82c1e070b81c1e,6)
def ta714 := dagTraceTags e714.1 6 (dagTagBases e714.2.1 0x3ab57 0x30303 6) 3 f714
def st714 := dagTrace e714.1 e714.2.1 3 f714
def ch714 (j : Nat) := dagCheckNode e714.1 e714.2.2.2 ct714 (dagKnownCloses e714.2.2.2 (chose110 b714 (d714 j))) 1 st714 #[] l714 sa714 ta714 j
def ro714 := dagCheckRoots e714.1 e714.2.2.2 ct714 (dagKnownCloses e714.2.2.2 b714) w714 (dagRef 1 st714 #[] l714 0) e714.2.1 3

def e720 : Entry110 := (0x1111111111111111,[0x1010101010101010,0x1100110011001100,0x1111000011110000,0x1111111100000000],5,0x1111100010000000)
def w720 := unpackWitnesses e720.2.1 [14360,276500,538636,808972]

def e723 : Entry110 := (0x4444444444444444,[0x4040404040404040,0x4400440044004400,0x4444000044440000,0x4444444400000000],5,0x4444440040000000)
def w723 := unpackWitnesses e723.2.1 [15386,277526,539662,807946]

def e726 : Entry110 := (0x5555555555555555,[0x4444444444444444,0x5050505050505050,0x5500550055005500,0x5555000055550000,0x5555555500000000],7,0x5555540050000000)
def w726 := unpackWitnesses e726.2.1 [21544,276504,538644,800780,1070090]

def df726 (j : Nat) : Nat := unpack 0x61c64b203e 13 j
def f726 (j : Nat) : Nat × Nat := (df726 j &&& 1, df726 j >>> 1)
def li726 (j : Nat) : Nat := unpack 0xcc61 4 j
def ld726 (j : Nat) : Nat := unpack 0x2c3864b001f 14 j
def l726 := chunkLinks110 li726 ld726 2 12 2 0 3
def ct726 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28,42,44,48,28,42,44,48,28,42,44,48,14,22,26,38,40,14,22,26,38,40,14,22],rfl⟩
def b726 : List Entry110 := [e723,e699,e720,e714]
def d726 (j : Nat) := unpack 0xf 4 (unpack 0x6 1 j)
def sa726 : Nat × Nat := (0x130b04c2a06078482c0b0701c2c070a81c1c060b8142a110c8343a0d070301c0a070141e110a8502c130d8181c0b0d8182c140a84c2e0d0782c1e070b81c1e,28)
def ta726 := dagTraceTags e726.1 28 (dagTagBases e726.2.1 0xd6f0ef2293f38dffdfd7fbd8f7df62f1abf 0xd020e30081e08c27dd56bff823d7cf79a9f 28) 6 f726
def st726 := dagTrace e726.1 e726.2.1 6 f726
def ch726 (j : Nat) := dagCheckNode e726.1 e726.2.2.2 ct726 (dagKnownCloses e726.2.2.2 (chose110 b726 (d726 j))) 3 st726 #[] l726 sa726 ta726 j
def ro726 := dagCheckRoots e726.1 e726.2.2.2 ct726 (dagKnownCloses e726.2.2.2 b726) w726 (dagRef 3 st726 #[] l726 0) e726.2.1 6

def e700 : Entry110 := (0xaa00aa00aa00aa00,[0x8800880088008800,0xa000a000a000a000,0xaa000000aa000000,0xaa00aa0000000000],5,0xaa00a800a0000000)
def w700 := unpackWitnesses e700.2.1 [22057,277017,539149,808459]

def e715 : Entry110 := (0x8080808080808080,[0x8000800080008000,0x8080000080800000,0x8080808000000000],4,0x8080800080000000)
def w715 := unpackWitnesses e715.2.1 [15895,278031,548367]

def df715 (j : Nat) : Nat := unpack 0xe 4 j
def f715 (j : Nat) : Nat × Nat := (df715 j &&& 1, df715 j >>> 1)
def li715 (j : Nat) : Nat := unpack 0x9 2 j
def ld715 (j : Nat) : Nat := unpack 0x7 4 j
def l715 := chunkLinks110 li715 ld715 1 3 1 0 2
def ct715 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[31,47,55,31,47,55,31,47,55,31,47,55,15,23,39,15,23,39,15,23,39,15,23,39],rfl⟩
def b715 : List Entry110 := []
def d715 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa715 : Nat × Nat := (0x138dc4e2f0b8dc2e1f078bc1e1f,6)
def ta715 := dagTraceTags e715.1 6 (dagTagBases e715.2.1 0x3ab57 0x30303 6) 3 f715
def st715 := dagTrace e715.1 e715.2.1 3 f715
def ch715 (j : Nat) := dagCheckNode e715.1 e715.2.2.2 ct715 (dagKnownCloses e715.2.2.2 (chose110 b715 (d715 j))) 1 st715 #[] l715 sa715 ta715 j
def ro715 := dagCheckRoots e715.1 e715.2.2.2 ct715 (dagKnownCloses e715.2.2.2 b715) w715 (dagRef 1 st715 #[] l715 0) e715.2.1 3

def e724 : Entry110 := (0x8888888888888888,[0x8080808080808080,0x8800880088008800,0x8888000088880000,0x8888888800000000],5,0x8888880080000000)
def w724 := unpackWitnesses e724.2.1 [15899,278039,540175,808459]

def e727 : Entry110 := (0xaaaaaaaaaaaaaaaa,[0x8888888888888888,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xaaaaaaaa00000000],7,0xaaaaa800a0000000)
def w727 := unpackWitnesses e727.2.1 [22057,277017,539157,801293,1070603]

def df727 (j : Nat) : Nat := unpack 0x61c64b203e 13 j
def f727 (j : Nat) : Nat × Nat := (df727 j &&& 1, df727 j >>> 1)
def li727 (j : Nat) : Nat := unpack 0xcc61 4 j
def ld727 (j : Nat) : Nat := unpack 0x2c3864b001f 14 j
def l727 := chunkLinks110 li727 ld727 2 12 2 0 3
def ct727 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[29,43,45,49,29,43,45,49,29,43,45,49,15,23,27,39,41,15,23,27,39,41,15,23],rfl⟩
def b727 : List Entry110 := [e724,e700,e721,e715]
def d727 (j : Nat) := unpack 0xf 4 (unpack 0x6 1 j)
def sa727 : Nat × Nat := (0x138b44e2b0687c4a2d0b8741e2d078ac1e1d068bc162b118cc363b0d874321d0a874161f118ac522d138dc1a1d0b8dc1a2d148ac4e2f0d87c2e1f078bc1e1f,28)
def ta727 := dagTraceTags e727.1 28 (dagTagBases e727.2.1 0xd6f0ef2293f38dffdfd7fbd8f7df62f1abf 0xd020e30081e08c27dd56bff823d7cf79a9f 28) 6 f727
def st727 := dagTrace e727.1 e727.2.1 6 f727
def ch727 (j : Nat) := dagCheckNode e727.1 e727.2.2.2 ct727 (dagKnownCloses e727.2.2.2 (chose110 b727 (d727 j))) 3 st727 #[] l727 sa727 ta727 j
def ro727 := dagCheckRoots e727.1 e727.2.2.2 ct727 (dagKnownCloses e727.2.2.2 b727) w727 (dagRef 3 st727 #[] l727 0) e727.2.1 6

def e1665 : Entry110 := (0x110011000000000011001100,[0x100010000000000010001000,0x110000000000000011000000,0x110011000000000000000000],4,0x110010000000000010000000)
def w1665 := unpackWitnesses e1665.2.1 [14360,276492,563212]

def df1665 (j : Nat) : Nat := unpack 0xe 4 j
def f1665 (j : Nat) : Nat × Nat := (df1665 j &&& 1, df1665 j >>> 1)
def li1665 (j : Nat) : Nat := unpack 0x9 2 j
def ld1665 (j : Nat) : Nat := unpack 0x7 4 j
def l1665 := chunkLinks110 li1665 ld1665 1 3 1 0 2
def ct1665 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28,76,88,28,76,88,28,76,88,28,76,88,12,24,72,12,24,72,12,24,72,12,24,72],rfl⟩
def b1665 : List Entry110 := []
def d1665 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa1665 : Nat × Nat := (0x24160904c0c160301c06130181c,6)
def ta1665 := dagTraceTags e1665.1 6 (dagTagBases e1665.2.1 0x3ab57 0x30303 6) 3 f1665
def st1665 := dagTrace e1665.1 e1665.2.1 3 f1665
def ch1665 (j : Nat) := dagCheckNode e1665.1 e1665.2.2.2 ct1665 (dagKnownCloses e1665.2.2.2 (chose110 b1665 (d1665 j))) 1 st1665 #[] l1665 sa1665 ta1665 j
def ro1665 := dagCheckRoots e1665.1 e1665.2.2.2 ct1665 (dagKnownCloses e1665.2.2.2 b1665) w1665 (dagRef 1 st1665 #[] l1665 0) e1665.2.1 3

def e1673 : Entry110 := (0xff00ff0000000000ff00ff00,[0xaa00aa0000000000aa00aa00,0xcc00cc0000000000cc00cc00,0xf000f00000000000f000f000,0xff00000000000000ff000000,0xff00ff000000000000000000],6,0xff00fe0000000000f0000000)
def w1673 := unpackWitnesses e1673.2.1 [37448,300104,538648,800780,1085961]

def e1694 : Entry110 := (0x333333330000000033333333,[0x222222220000000022222222,0x303030300000000030303030,0x330033000000000033003300,0x333300000000000033330000,0x333333330000000000000000],6,0x333332320000000030000000)
def w1694 := unpackWitnesses e1694.2.1 [33344,276504,538644,800780,1081857]

def e1695 : Entry110 := (0x444444440000000044444444,[0x404040400000000040404040,0x440044000000000044004400,0x444400000000000044440000,0x444444440000000000000000],6,0x444444400000000040000000)
def w1695 := unpackWitnesses e1695.2.1 [15386,277526,539662,822278]

def df1695 (j : Nat) : Nat := unpack 0x125962098a402201e 13 j
def f1695 (j : Nat) : Nat × Nat := (df1695 j &&& 1, df1695 j >>> 1)
def li1695 (j : Nat) : Nat := unpack 0xa28a28301 6 j
def ld1695 (j : Nat) : Nat := unpack 0x492c6c408c50804000f 15 j
def l1695 := chunkLinks110 li1695 ld1695 3 12 3 0 4
def ct1695 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30,70,74,82,30,70,74,82,30,70,74,82,14,22,26,66,14,22,26,66,14,22,26,66],rfl⟩
def b1695 : List Entry110 := []
def d1695 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa1695 : Nat × Nat := (0x34520d1282c520b1181c4a071182452051280c460d168845209078141e030782c5621128341e0713884460b0781c1e,21)
def ta1695 := dagTraceTags e1695.1 21 (dagTagBases e1695.2.1 0xffe36513f4d25776293df 0x21279294b35232790cb 21) 5 f1695
def st1695 := dagTrace e1695.1 e1695.2.1 5 f1695
def ch1695 (j : Nat) := dagCheckNode e1695.1 e1695.2.2.2 ct1695 (dagKnownCloses e1695.2.2.2 (chose110 b1695 (d1695 j))) 5 st1695 #[] l1695 sa1695 ta1695 j
def ro1695 := dagCheckRoots e1695.1 e1695.2.2.2 ct1695 (dagKnownCloses e1695.2.2.2 b1695) w1695 (dagRef 5 st1695 #[] l1695 0) e1695.2.1 5

def e1698 : Entry110 := (0x555555550000000055555555,[0x444444440000000044444444,0x505050500000000050505050,0x550055000000000055005500,0x555500000000000055550000,0x555555550000000000000000],7,0x555554500000000050000000)
def w1698 := unpackWitnesses e1698.2.1 [37960,276504,538644,800780,1083396]

def e1700 : Entry110 := (0xffffffff00000000ffffffff,[0xaaaaaaaa00000000aaaaaaaa,0xcccccccc00000000cccccccc,0xf0f0f0f000000000f0f0f0f0,0xff00ff0000000000ff00ff00,0xffff000000000000ffff0000,0xffffffff0000000000000000],8,0xfffffefa00000000f0000000)
def w1700 := unpackWitnesses e1700.2.1 [33344,300104,538648,800788,1062924,1344001]

def e1977 : Entry110 := (0x500000005000000050000000500,[0x400000004000000040000000400,0x500000000000000050000000000,0x500000005000000000000000000],4,0x500000004000000040000000000)
def w1977 := unpackWitnesses e1977.2.1 [21544,283658,562186]

def df1977 (j : Nat) : Nat := unpack 0xe 4 j
def f1977 (j : Nat) : Nat × Nat := (df1977 j &&& 1, df1977 j >>> 1)
def li1977 (j : Nat) : Nat := unpack 0x9 2 j
def ld1977 (j : Nat) : Nat := unpack 0x7 4 j
def l1977 := chunkLinks110 li1977 ld1977 1 3 1 0 2
def ct1977 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[42,74,104,42,74,104,42,74,104,42,74,104,10,40,72,10,40,72,10,40,72,10,40,72],rfl⟩
def b1977 : List Entry110 := []
def d1977 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa1977 : Nat × Nat := (0x241a0904a141a0502a05128142a,6)
def ta1977 := dagTraceTags e1977.1 6 (dagTagBases e1977.2.1 0x3ab57 0x30303 6) 3 f1977
def st1977 := dagTrace e1977.1 e1977.2.1 3 f1977
def ch1977 (j : Nat) := dagCheckNode e1977.1 e1977.2.2.2 ct1977 (dagKnownCloses e1977.2.2.2 (chose110 b1977 (d1977 j))) 1 st1977 #[] l1977 sa1977 ta1977 j
def ro1977 := dagCheckRoots e1977.1 e1977.2.2.2 ct1977 (dagKnownCloses e1977.2.2.2 b1977) w1977 (dagRef 1 st1977 #[] l1977 0) e1977.2.1 3

def e1979 : Entry110 := (0xf0000000f0000000f0000000f00,[0xa0000000a0000000a0000000a00,0xc0000000c0000000c0000000c00,0xf000000000000000f0000000000,0xf0000000f000000000000000000],5,0xf0000000e0000000c0000000000)
def w1979 := unpackWitnesses e1979.2.1 [37448,283688,545802,823817]

def e1997 : Entry110 := (0xff000000ff000000ff000000ff00,[0xaa000000aa000000aa000000aa00,0xcc000000cc000000cc000000cc00,0xf0000000f0000000f0000000f000,0xff00000000000000ff0000000000,0xff000000ff000000000000000000],6,0xff000000fe000000fc0000000000)
def w1997 := unpackWitnesses e1997.2.1 [37448,283688,546856,807946,1085961]

def e2004 : Entry110 := (0x505000005050000050500000505,[0x404000004040000040400000404,0x500000005000000050000000500,0x505000000000000050500000000,0x505000005050000000000000000],5,0x505000004000000040000000000)
def w2004 := unpackWitnesses e2004.2.1 [21544,283682,545802,824330]

def e2006 : Entry110 := (0xf0f00000f0f00000f0f00000f0f,[0xa0a00000a0a00000a0a00000a0a,0xc0c00000c0c00000c0c00000c0c,0xf0000000f0000000f0000000f00,0xf0f0000000000000f0f00000000,0xf0f00000f0f0000000000000000],6,0xf0f00000e0a00000c0000000000)
def w2006 := unpackWitnesses e2006.2.1 [33344,283688,545826,807946,1081857]

def e1989 : Entry110 := (0x1100000011000000110000001100,[0x1000000010000000100000001000,0x1100000000000000110000000000,0x1100000011000000000000000000],4,0x1100000010000000100000000000)
def w1989 := unpackWitnesses e1989.2.1 [22568,284684,563212]

def df1989 (j : Nat) : Nat := unpack 0xe 4 j
def f1989 (j : Nat) : Nat × Nat := (df1989 j &&& 1, df1989 j >>> 1)
def li1989 (j : Nat) : Nat := unpack 0x9 2 j
def ld1989 (j : Nat) : Nat := unpack 0x7 4 j
def l1989 := chunkLinks110 li1989 ld1989 1 3 1 0 2
def ct1989 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[44,76,104,44,76,104,44,76,104,44,76,104,12,40,72,12,40,72,12,40,72,12,40,72],rfl⟩
def b1989 : List Entry110 := []
def d1989 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa1989 : Nat × Nat := (0x241a0904c141a0502c06130182c,6)
def ta1989 := dagTraceTags e1989.1 6 (dagTagBases e1989.2.1 0x3ab57 0x30303 6) 3 f1989
def st1989 := dagTrace e1989.1 e1989.2.1 3 f1989
def ch1989 (j : Nat) := dagCheckNode e1989.1 e1989.2.2.2 ct1989 (dagKnownCloses e1989.2.2.2 (chose110 b1989 (d1989 j))) 1 st1989 #[] l1989 sa1989 ta1989 j
def ro1989 := dagCheckRoots e1989.1 e1989.2.2.2 ct1989 (dagKnownCloses e1989.2.2.2 b1989) w1989 (dagRef 1 st1989 #[] l1989 0) e1989.2.1 3

def e2016 : Entry110 := (0x1111000011110000111100001111,[0x1010000010100000101000001010,0x1100000011000000110000001100,0x1111000000000000111100000000,0x1111000011110000000000000000],5,0x1111000010100000100000000000)
def w2016 := unpackWitnesses e2016.2.1 [22568,284708,546828,821252]

def e2018 : Entry110 := (0x3333000033330000333300003333,[0x2222000022220000222200002222,0x3030000030300000303000003030,0x3300000033000000330000003300,0x3333000000000000333300000000,0x3333000033330000000000000000],6,0x3333000032320000300000000000)
def w2018 := unpackWitnesses e2018.2.1 [33344,284712,546852,808972,1081857]

def e2001 : Entry110 := (0x404000004040000040400000404,[0x400000004000000040000000400,0x404000000000000040400000000,0x404000004040000000000000000],4,0x404000004000000040000000000)
def w2001 := unpackWitnesses e2001.2.1 [21538,283658,562186]

def df2001 (j : Nat) : Nat := unpack 0xe 4 j
def f2001 (j : Nat) : Nat × Nat := (df2001 j &&& 1, df2001 j >>> 1)
def li2001 (j : Nat) : Nat := unpack 0x9 2 j
def ld2001 (j : Nat) : Nat := unpack 0x7 4 j
def l2001 := chunkLinks110 li2001 ld2001 1 3 1 0 2
def ct2001 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[42,74,98,42,74,98,42,74,98,42,74,98,10,34,66,10,34,66,10,34,66,10,34,66],rfl⟩
def b2001 : List Entry110 := []
def d2001 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa2001 : Nat × Nat := (0x21188844a11188442a05128142a,6)
def ta2001 := dagTraceTags e2001.1 6 (dagTagBases e2001.2.1 0x3ab57 0x30303 6) 3 f2001
def st2001 := dagTrace e2001.1 e2001.2.1 3 f2001
def ch2001 (j : Nat) := dagCheckNode e2001.1 e2001.2.2.2 ct2001 (dagKnownCloses e2001.2.2.2 (chose110 b2001 (d2001 j))) 1 st2001 #[] l2001 sa2001 ta2001 j
def ro2001 := dagCheckRoots e2001.1 e2001.2.2.2 ct2001 (dagKnownCloses e2001.2.2.2 b2001) w2001 (dagRef 1 st2001 #[] l2001 0) e2001.2.1 3

def e2021 : Entry110 := (0xcccc0000cccc0000cccc0000cccc,[0x8888000088880000888800008888,0xc0c00000c0c00000c0c00000c0c0,0xcc000000cc000000cc000000cc00,0xcccc000000000000cccc00000000,0xcccc0000cccc0000000000000000],6,0xcccc0000ccc80000cc0000000000)
def w2021 := unpackWitnesses e2021.2.1 [34370,298050,545826,807946,1082883]

def e1995 : Entry110 := (0x5500000055000000550000005500,[0x4400000044000000440000004400,0x5000000050000000500000005000,0x5500000000000000550000000000,0x5500000055000000000000000000],5,0x5500000054000000540000000000)
def w1995 := unpackWitnesses e1995.2.1 [21544,284712,545802,824330]

def e2019 : Entry110 := (0x4444000044440000444400004444,[0x4040000040400000404000004040,0x4400000044000000440000004400,0x4444000000000000444400000000,0x4444000044440000000000000000],5,0x4444000044400000440000000000)
def w2019 := unpackWitnesses e2019.2.1 [35906,283682,545802,822278]

def e2022 : Entry110 := (0x5555000055550000555500005555,[0x4444000044440000444400004444,0x5050000050500000505000005050,0x5500000055000000550000005500,0x5555000000000000555500000000,0x5555000055550000000000000000],7,0x5555000054500000540000000000)
def w2022 := unpackWitnesses e2022.2.1 [21544,284712,545826,807946,1083396]

def df2022 (j : Nat) : Nat := unpack 0x61c64b203e 13 j
def f2022 (j : Nat) : Nat × Nat := (df2022 j &&& 1, df2022 j >>> 1)
def li2022 (j : Nat) : Nat := unpack 0xcc61 4 j
def ld2022 (j : Nat) : Nat := unpack 0x2c3864b001f 14 j
def l2022 := chunkLinks110 li2022 ld2022 2 12 2 0 3
def ct2022 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[42,44,68,74,96,42,44,68,74,96,42,44,14,38,40,66,72,14,38,40,66,72,14,38],rfl⟩
def b2022 : List Entry110 := [e2019,e1995,e2004,e2016]
def d2022 (j : Nat) := unpack 0xf 4 (unpack 0x6 1 j)
def sa2022 : Nat × Nat := (0x904413118184e060b8144e050b8904c130b04c2a071301c4a071181c2c070a80c46211888444110a8482c030b84c6606130182c05128142a24128502c211288446140a84c2e071381c2e,33)
def ta2022 := dagTraceTags e2022.1 33 (dagTagBases e2022.2.1 0x1d4e71ab2158d7aa69ff63bfbffd6af8aef96eb3bf 0x1040300b0418068265f3e03f2dc7f8f80e9bffb337 33) 6 f2022
def st2022 := dagTrace e2022.1 e2022.2.1 6 f2022
def ch2022 (j : Nat) := dagCheckNode e2022.1 e2022.2.2.2 ct2022 (dagKnownCloses e2022.2.2.2 (chose110 b2022 (d2022 j))) 3 st2022 #[] l2022 sa2022 ta2022 j
def ro2022 := dagCheckRoots e2022.1 e2022.2.2.2 ct2022 (dagKnownCloses e2022.2.2.2 b2022) w2022 (dagRef 3 st2022 #[] l2022 0) e2022.2.1 6

def e2024 : Entry110 := (0xffff0000ffff0000ffff0000ffff,[0xaaaa0000aaaa0000aaaa0000aaaa,0xcccc0000cccc0000cccc0000cccc,0xf0f00000f0f00000f0f00000f0f0,0xff000000ff000000ff000000ff00,0xffff000000000000ffff00000000,0xffff0000ffff0000000000000000],8,0xffff0000fefa0000fc0000000000)
def w2024 := unpackWitnesses e2024.2.1 [33344,283688,546856,807970,1070090,1344001]

def e2106 : Entry110 := (0x10001000100010001000100010001,[0x10000000100000001000000010000,0x10001000000000001000100000000,0x10001000100010000000000000000],4,0x10001000100000001000000000000)
def w2106 := unpackWitnesses e2106.2.1 [24608,286736,565264]

def df2106 (j : Nat) : Nat := unpack 0xe 4 j
def f2106 (j : Nat) : Nat × Nat := (df2106 j &&& 1, df2106 j >>> 1)
def li2106 (j : Nat) : Nat := unpack 0x9 2 j
def ld2106 (j : Nat) : Nat := unpack 0x7 4 j
def l2106 := chunkLinks110 li2106 ld2106 1 3 1 0 2
def ct2106 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[48,80,96,48,80,96,48,80,96,48,80,96,16,32,64,16,32,64,16,32,64,16,32,64],rfl⟩
def b2106 : List Entry110 := []
def d2106 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa2106 : Nat × Nat := (0x201808050101804030081402030,6)
def ta2106 := dagTraceTags e2106.1 6 (dagTagBases e2106.2.1 0x3ab57 0x30303 6) 3 f2106
def st2106 := dagTrace e2106.1 e2106.2.1 3 f2106
def ch2106 (j : Nat) := dagCheckNode e2106.1 e2106.2.2.2 ct2106 (dagKnownCloses e2106.2.2.2 (chose110 b2106 (d2106 j))) 1 st2106 #[] l2106 sa2106 ta2106 j
def ro2106 := dagCheckRoots e2106.1 e2106.2.2.2 ct2106 (dagKnownCloses e2106.2.2.2 b2106) w2106 (dagRef 1 st2106 #[] l2106 0) e2106.2.1 3

def e2108 : Entry110 := (0x30003000300030003000300030003,[0x20002000200020002000200020002,0x30000000300000003000000030000,0x30003000000000003000300000000,0x30003000300030000000000000000],5,0x30003000300020003000000000000)
def w2108 := unpackWitnesses e2108.2.1 [33344,286752,548880,819713]

def e2109 : Entry110 := (0x40004000400040004000400040004,[0x40000000400000004000000040000,0x40004000000000004000400000000,0x40004000400040000000000000000],4,0x40004000400000004000000000000)
def w2109 := unpackWitnesses e2109.2.1 [25634,287762,566290]

def df2109 (j : Nat) : Nat := unpack 0xe 4 j
def f2109 (j : Nat) : Nat × Nat := (df2109 j &&& 1, df2109 j >>> 1)
def li2109 (j : Nat) : Nat := unpack 0x9 2 j
def ld2109 (j : Nat) : Nat := unpack 0x7 4 j
def l2109 := chunkLinks110 li2109 ld2109 1 3 1 0 2
def ct2109 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[50,82,98,50,82,98,50,82,98,50,82,98,18,34,66,18,34,66,18,34,66,18,34,66],rfl⟩
def b2109 : List Entry110 := []
def d2109 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa2109 : Nat × Nat := (0x211888452111884432091482432,6)
def ta2109 := dagTraceTags e2109.1 6 (dagTagBases e2109.2.1 0x3ab57 0x30303 6) 3 f2109
def st2109 := dagTrace e2109.1 e2109.2.1 3 f2109
def ch2109 (j : Nat) := dagCheckNode e2109.1 e2109.2.2.2 ct2109 (dagKnownCloses e2109.2.2.2 (chose110 b2109 (d2109 j))) 1 st2109 #[] l2109 sa2109 ta2109 j
def ro2109 := dagCheckRoots e2109.1 e2109.2.2.2 ct2109 (dagKnownCloses e2109.2.2.2 b2109) w2109 (dagRef 1 st2109 #[] l2109 0) e2109.2.1 3

def e2111 : Entry110 := (0xc000c000c000c000c000c000c000c,[0x80008000800080008000800080008,0xc0000000c0000000c0000000c0000,0xc000c00000000000c000c00000000,0xc000c000c000c0000000000000000],5,0xc000c000c0008000c000000000000)
def w2111 := unpackWitnesses e2111.2.1 [34370,287778,549906,820739]

def e2126 : Entry110 := (0x330033003300330033003300330033,[0x220022002200220022002200220022,0x300030003000300030003000300030,0x330000003300000033000000330000,0x330033000000000033003300000000,0x330033003300330000000000000000],6,0x330033003300320033000000000000)
def w2126 := unpackWitnesses e2126.2.1 [33344,297024,548896,811024,1081857]

def e2139 : Entry110 := (0x5000500050005000500050005000500,[0x4000400040004000400040004000400,0x5000000050000000500000005000000,0x5000500000000000500050000000000,0x5000500050005000000000000000000],5,0x5000500050004000500040000000000)
def w2139 := unpackWitnesses e2139.2.1 [21544,290856,545802,824330]

def e2141 : Entry110 := (0xf000f000f000f000f000f000f000f00,[0xa000a000a000a000a000a000a000a00,0xc000c000c000c000c000c000c000c00,0xf0000000f0000000f0000000f000000,0xf000f00000000000f000f0000000000,0xf000f000f000f000000000000000000],6,0xf000f000f000e000f000c0000000000)
def w2141 := unpackWitnesses e2141.2.1 [37448,283688,553000,807946,1085961]

def e2133 : Entry110 := (0x1000100010001000100010001000100,[0x1000000010000000100000001000000,0x1000100000000000100010000000000,0x1000100010001000000000000000000],4,0x1000100010000000100000000000000)
def w2133 := unpackWitnesses e2133.2.1 [28712,290840,569368]

def df2133 (j : Nat) : Nat := unpack 0xe 4 j
def f2133 (j : Nat) : Nat × Nat := (df2133 j &&& 1, df2133 j >>> 1)
def li2133 (j : Nat) : Nat := unpack 0x9 2 j
def ld2133 (j : Nat) : Nat := unpack 0x7 4 j
def l2133 := chunkLinks110 li2133 ld2133 1 3 1 0 2
def ct2133 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[56,88,104,56,88,104,56,88,104,56,88,104,24,40,72,24,40,72,24,40,72,24,40,72],rfl⟩
def b2133 : List Entry110 := []
def d2133 (j : Nat) := unpack 0x0 1 (unpack 0x0 1 j)
def sa2133 : Nat × Nat := (0x241a09058141a050380c1603038,6)
def ta2133 := dagTraceTags e2133.1 6 (dagTagBases e2133.2.1 0x3ab57 0x30303 6) 3 f2133
def st2133 := dagTrace e2133.1 e2133.2.1 3 f2133
def ch2133 (j : Nat) := dagCheckNode e2133.1 e2133.2.2.2 ct2133 (dagKnownCloses e2133.2.2.2 (chose110 b2133 (d2133 j))) 1 st2133 #[] l2133 sa2133 ta2133 j
def ro2133 := dagCheckRoots e2133.1 e2133.2.2.2 ct2133 (dagKnownCloses e2133.2.2.2 b2133) w2133 (dagRef 1 st2133 #[] l2133 0) e2133.2.1 3

def e2151 : Entry110 := (0x11001100110011001100110011001100,[0x10001000100010001000100010001000,0x11000000110000001100000011000000,0x11001100000000001100110000000000,0x11001100110011000000000000000000],7,0x11001100110010001100100010000000)
def w2151 := unpackWitnesses e2151.2.1 [14360,276492,546828,825356]

def df2151 (j : Nat) : Nat := unpack 0x1258162b0c96798802c53c32b0b1b60ca3266d831f0c9655882a62816299194c80ac2c6cd31d6994380d9a03e13363195180a1206c601c38151804c32582620118a08020201e0 17 j
def f2151 (j : Nat) : Nat × Nat := (df2151 j &&& 31, df2151 j >>> 5)
def li2151 (j : Nat) : Nat := unpack 0xe0f44d0313c06c4ac6b0a8664982608ce21845d4705b16c1a159151505404c530484e4380e0380b306801 10 j
def ld2151 (j : Nat) : Nat := unpack 0x1e92c59880431470ca5a31d4c0a5001d7a4b156200cc51931c718a5831e480a4b01164ca19328698d983363c074a0115a4b1562008c50e01c24041362948ca4d01e20048e0281c040e328418d8f31d340d86012240a0701c240a0701c2ccd8a32a200d8602a124b0362008c52092c7d8add6206ccad731f50c51102b3007c501304020000f 18 j
def l2151 := chunkLinks110 li2151 ld2151 4 12 6 0 5
def ct2151 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28,44,56,76,88,104,28,44,56,76,88,104,12,24,40,72,12,24,40,72,12,24,40,72],rfl⟩
def b2151 : List Entry110 := [e2133,e1989,e693,e1665]
def d2151 (j : Nat) := unpack 0x4201f 4 (unpack 0x188a69269148a49149248a488 3 j)
def sa2151 : Nat × Nat := (0x240e0902c24070501c241a09058141a0904c140e030580c0e0502c06130182c0c070181c,16)
def ta2151 := dagTraceTags e2151.1 16 (dagTagBases e2151.2.1 0xf48cab4b4e3711f 0xed0012900062000d 16) 6 f2151
def st2151 := dagTrace e2151.1 e2151.2.1 6 f2151
def ch2151 (j : Nat) := dagCheckNode e2151.1 e2151.2.2.2 ct2151 (dagKnownCloses e2151.2.2.2 (chose110 b2151 (d2151 j))) 33 st2151 #[] l2151 sa2151 ta2151 j
def ro2151 := dagCheckRoots e2151.1 e2151.2.2.2 ct2151 (dagKnownCloses e2151.2.2.2 b2151) w2151 (dagRef 33 st2151 #[] l2151 0) e2151.2.1 6

def e2153 : Entry110 := (0x33003300330033003300330033003300,[0x22002200220022002200220022002200,0x30003000300030003000300030003000,0x33000000330000003300000033000000,0x33003300000000003300330000000000,0x33003300330033000000000000000000],8,0x33003300330032003300300030000000)
def w2153 := unpackWitnesses e2153.2.1 [37448,276504,538636,808972,1085961]

def e2157 : Entry110 := (0x55005500550055005500550055005500,[0x44004400440044004400440044004400,0x50005000500050005000500050005000,0x55000000550000005500000055000000,0x55005500000000005500550000000000,0x55005500550055000000000000000000],8,0x55005500550054005500540050000000)
def w2157 := unpackWitnesses e2157.2.1 [21544,276504,538636,807946,1086474]

def e2158 : Entry110 := (0xaa00aa00aa00aa00aa00aa00aa00aa00,[0x88008800880088008800880088008800,0xa000a000a000a000a000a000a000a000,0xaa000000aa000000aa000000aa000000,0xaa00aa0000000000aa00aa0000000000,0xaa00aa00aa00aa000000000000000000],6,0xaa00aa00aa00aa00aa00a800a0000000)
def w2158 := unpackWitnesses e2158.2.1 [22057,277017,539149,808459,1085961]

def e2159 : Entry110 := (0xff00ff00ff00ff00ff00ff00ff00ff00,[0xaa00aa00aa00aa00aa00aa00aa00aa00,0xcc00cc00cc00cc00cc00cc00cc00cc00,0xf000f000f000f000f000f000f000f000,0xff000000ff000000ff000000ff000000,0xff00ff0000000000ff00ff0000000000,0xff00ff00ff00ff000000000000000000],9,0xff00ff00ff00fe00ff00fc00f0000000)
def w2159 := unpackWitnesses e2159.2.1 [37448,283688,538648,800780,1070090,1348105]

def e2165 : Entry110 := (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,[0x8080808080808080808080808080808,0xc000c000c000c000c000c000c000c00,0xc0c00000c0c00000c0c00000c0c0000,0xc0c0c0c000000000c0c0c0c00000000,0xc0c0c0c0c0c0c0c0000000000000000],6,0xc0c0c0c0c0c0c080c0c0c0000000000)
def w2165 := unpackWitnesses e2165.2.1 [34370,283682,549922,807946,1082883]

def e2166 : Entry110 := (0x5050505050505050505050505050505,[0x4040404040404040404040404040404,0x5000500050005000500050005000500,0x5050000050500000505000005050000,0x5050505000000000505050500000000,0x5050505050505050000000000000000],6,0x5050505050504000505040000000000)
def w2166 := unpackWitnesses e2166.2.1 [21544,283682,548896,807946,1086474]

def e2168 : Entry110 := (0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,[0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c,0xf000f000f000f000f000f000f000f00,0xf0f00000f0f00000f0f00000f0f0000,0xf0f0f0f000000000f0f0f0f00000000,0xf0f0f0f0f0f0f0f0000000000000000],7,0xf0f0f0f0f0f0e0a0f0f0c0000000000)
def w2168 := unpackWitnesses e2168.2.1 [33344,283688,545826,811040,1070090,1344001]

def e2169 : Entry110 := (0x10101010101010101010101010101010,[0x10001000100010001000100010001000,0x10100000101000001010000010100000,0x10101010000000001010101000000000,0x10101010101010100000000000000000],5,0x10101010101010101010100010000000)
def w2169 := unpackWitnesses e2169.2.1 [14356,276492,546828,821252]

def e2170 : Entry110 := (0x20202020202020202020202020202020,[0x20002000200020002000200020002000,0x20200000202000002020000020200000,0x20202020000000002020202000000000,0x20202020202020200000000000000000],5,0x20202020202020202020200020000000)
def w2170 := unpackWitnesses e2170.2.1 [14869,277005,547341,821765]

def e2178 : Entry110 := (0x11111111111111111111111111111111,[0x10101010101010101010101010101010,0x11001100110011001100110011001100,0x11110000111100001111000011110000,0x11111111000000001111111100000000,0x11111111111111110000000000000000],8,0x11111111111110101111100010000000)
def w2178 := unpackWitnesses e2178.2.1 [14360,276500,538636,808972,1083396]

def e2180 : Entry110 := (0x33333333333333333333333333333333,[0x22222222222222222222222222222222,0x30303030303030303030303030303030,0x33003300330033003300330033003300,0x33330000333300003333000033330000,0x33333333000000003333333300000000,0x33333333333333330000000000000000],9,0x33333333333332323333300030000000)
def w2180 := unpackWitnesses e2180.2.1 [33344,276504,538644,800780,1071116,1344001]

def e1697 : Entry110 := (0xcccccccc00000000cccccccc,[0x888888880000000088888888,0xc0c0c0c000000000c0c0c0c0,0xcc00cc0000000000cc00cc00,0xcccc000000000000cccc0000,0xcccccccc0000000000000000],7,0xccccccc800000000c0000000)
def w1697 := unpackWitnesses e1697.2.1 [34370,277530,539670,801806,1082883]

def e2003 : Entry110 := (0xc0c00000c0c00000c0c00000c0c,[0x808000008080000080800000808,0xc0000000c0000000c0000000c00,0xc0c0000000000000c0c00000000,0xc0c00000c0c0000000000000000],5,0xc0c00000c0800000c0000000000)
def w2003 := unpackWitnesses e2003.2.1 [34370,283682,545802,820739]

def e2127 : Entry110 := (0x440044004400440044004400440044,[0x400040004000400040004000400040,0x440000004400000044000000440000,0x440044000000000044004400000000,0x440044004400440000000000000000],5,0x440044004400400044000000000000)
def w2127 := unpackWitnesses e2127.2.1 [35906,287778,549906,822278]

def e2129 : Entry110 := (0xcc00cc00cc00cc00cc00cc00cc00cc,[0x880088008800880088008800880088,0xc000c000c000c000c000c000c000c0,0xcc000000cc000000cc000000cc0000,0xcc00cc0000000000cc00cc00000000,0xcc00cc00cc00cc0000000000000000],6,0xcc00cc00cc00c800cc000000000000)
def w2129 := unpackWitnesses e2129.2.1 [34370,298050,549922,812050,1082883]

def e2163 : Entry110 := (0x4040404040404040404040404040404,[0x4000400040004000400040004000400,0x4040000040400000404000004040000,0x4040404000000000404040400000000,0x4040404040404040000000000000000],5,0x4040404040404000404040000000000)
def w2163 := unpackWitnesses e2163.2.1 [21538,287778,545802,824330]

def e2172 : Entry110 := (0x40404040404040404040404040404040,[0x40004000400040004000400040004000,0x40400000404000004040000040400000,0x40404040000000004040404000000000,0x40404040404040400000000000000000],5,0x40404040404040404040400040000000)
def w2172 := unpackWitnesses e2172.2.1 [15382,277518,547854,822278]

def e2173 : Entry110 := (0x80808080808080808080808080808080,[0x80008000800080008000800080008000,0x80800000808000008080000080800000,0x80808080000000008080808000000000,0x80808080808080800000000000000000],5,0x80808080808080808080800080000000)
def w2173 := unpackWitnesses e2173.2.1 [15895,278031,548367,822791]

def e2181 : Entry110 := (0x44444444444444444444444444444444,[0x40404040404040404040404040404040,0x44004400440044004400440044004400,0x44440000444400004444000044440000,0x44444444000000004444444400000000,0x44444444444444440000000000000000],8,0x44444444444444404444440040000000)
def w2181 := unpackWitnesses e2181.2.1 [15386,277526,539662,807946,1084422]

def df2181 (j : Nat) : Nat := unpack 0xc3816371c3886201337131f1c38362033141008101f0 16 j
def f2181 (j : Nat) : Nat × Nat := (df2181 j &&& 15, df2181 j >>> 4)
def li2181 (j : Nat) : Nat := unpack 0xc583052a1428508500781 7 j
def ld2181 (j : Nat) : Nat := unpack 0x892c46208c3836204c383620ac38963776206337531f23141008001f 16 j
def l2181 := chunkLinks110 li2181 ld2181 3 12 4 0 4
def ct2181 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30,42,50,70,74,82,98,30,42,50,70,74,14,22,26,38,66,14,22,26,38,66,14,22],rfl⟩
def b2181 : List Entry110 := [e1695,e2163,e2172,e723,e2127,e714,e2001,e2109,e2019]
def d2181 (j : Nat) := unpack 0x10904041000205c31f 9 (unpack 0x1ebd63688 3 j)
def sa2181 : Nat × Nat := (0x131884436110b834320d0a82456051384c32130a834520d1282c520b0c80c46030d84462071284c460b118245207118144a030b82432050a81c2a09078141e0d0e884520d168844a211884c66110c8442a0b1582c36130d88446130b81c2e07138341e0b0781c1e,46)
def ta2181 := dagTraceTags e2181.1 46 (dagTagBases e2181.2.1 0x219d7f01f248f98b03c8f6c1556844f8b872aa086fb10fd9819a8c13ff 0x16040e1814000728071e0c4a83061a608cda0076067ba9013bb 46) 7 f2181
def st2181 := dagTrace e2181.1 e2181.2.1 7 f2181
def ch2181 (j : Nat) := dagCheckNode e2181.1 e2181.2.2.2 ct2181 (dagKnownCloses e2181.2.2.2 (chose110 b2181 (d2181 j))) 11 st2181 #[] l2181 sa2181 ta2181 j
def ro2181 := dagCheckRoots e2181.1 e2181.2.2.2 ct2181 (dagKnownCloses e2181.2.2.2 b2181) w2181 (dagRef 11 st2181 #[] l2181 0) e2181.2.1 7

def e2182 : Entry110 := (0x88888888888888888888888888888888,[0x80808080808080808080808080808080,0x88008800880088008800880088008800,0x88880000888800008888000088880000,0x88888888000000008888888800000000,0x88888888888888880000000000000000],6,0x88888888888888888888880080000000)
def w2182 := unpackWitnesses e2182.2.1 [15899,278039,540175,808459,1082883]

def e2183 : Entry110 := (0xcccccccccccccccccccccccccccccccc,[0x88888888888888888888888888888888,0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00cc00cc00cc00cc00,0xcccc0000cccc0000cccc0000cccc0000,0xcccccccc00000000cccccccc00000000,0xcccccccccccccccc0000000000000000],10,0xccccccccccccccc8cccccc00c0000000)
def w2183 := unpackWitnesses e2183.2.1 [34370,277530,539670,801806,1070090,1345027]

def df2183 (j : Nat) : Nat := unpack ((#[0x61c0092860249b809e883b61c0ed25802321808c6e024a70d1284343270d0c8434315809e883061c0c1258303100098702719b09d2582c19a09d2582a19409d2582818e09c67c0231008c63e2318a08c66c0261c080628201950098701d49607463c0261c06c6280249605cc401718a05c0840231004c63e1318a04c06c027a20318860c61c03066c0c02103006c0c013009e88056218158700519b0140840501b0140340261c00c0100200900407e00,0x1b1f18707d18a1f40107c015005e8844621911e887861c1112864449b91125a447a21c18707000e1c404a7049611187062496188c6c624961a8c406a31a188c5462496198c40663141892586331018c0386231f110c406031b1118705d310174c544461c1692585a310110686447a214d26a5349614cc405301f14c6844419b910656447a212d8704b49612cc6c4b31512c628443101200104801b111870454961140104400f005e8802621809e8840,0x4a12fcc50bb4a02f0638bc1a72ec636b018aac1e88b64a12d8c40b618a2c0036b0007ac0c40b118a2c4010b001b005e887c6219f1e88ac61c1f1870a149b285258a849a284652a1496290c40a4194285258a201428527c7c49b1f18709e4961f0c867c7a226126a9849626007c983211f0c6e7c7a224d8709349b24cc407c1a19f066e7c18f9f062a7c7a220d8708349a2286508a49f20d26c8349620cc848331020c03884012a0c6287c18a20001080,0x3103fc656019283d1e9ef47a23d0c84f4620be469cf46273dc684f461c3d4020f4193805e88f161c3c463e01928399e9ee67a2398c84e6620bac69ce66273a4684e661c39c020e618d805e88e418a805e88d1621b45e88e061c345286d149bb45e88db61c36d258d1321b44c6ed1315b45e88d461c351258d4310345e88d201b344628017a22c1e88ce4a12c1280cb02432cc86b0310ac1e88c74a131cc40b04a0310090c41a1ac189cc218fac189cbb,0x4964f8c413e1a1805e89331a14cd8713a1a04cd8713819a4cd871361944cd871340084cc67e014964bcc572f3104bc66e017a2409871027a24ad285026244a128128321c08c6702310c09e892261c489285223104098911f4a047c68702199c0989d1a31f46867d1a18fc0989d114a145cc51114a0450639141a74446391219a4446370218ac09e890b61c42d2850b31042c62902192c0c62903012c0c661050184140270300440c06d0219b005e88ff,0x9285cde9f737a25cd89d736215cd871734a75cd285734965ccc85763275ccc857301b5ccc560192857de9f5f7a257de896a621da98716a4965a80556a49a57d8836549ad9803d66314594c9d5f627588c516232157d8716000e57cc4e01928561e895861c56129d584a156126d58310804039567a2d0803b547a2509887427a2545871424a1d092814c3145306514c49fd0926f42496d09e894761c51d2594201fd080514300e50c04f423100058713e,0x49f8064a1b87a76e1e89b86276e1281ba4a76e0085b849b8064a1b37a26cd89db36216cd25a0100e6c5e8ba700eebde89a7621e9de89ac61c69c07fa70146a0039a8013e9d2580192866de899b620e6d8719b4a1e6d2599b1a566de899c61c67066d9c1a466cc86017a26298718a32162987195496654c818a31b62987191496644c698a61c6392598e18e6298718b49662c0398a31f8064a1817a7605e8981627605259814a060cc9d81021604c6e01,0x878de8a01019f7c04fdf008f7de8801928771e89dc621804039da7a2f5c03bd87a275d87001928735e89cd620f35871cd1a5735e89ce61c73866dce1a4735286017a2701285c061c725281c0314f01871c5496714c51c061c70c651c061c704051c0] : Array Nat).getD (j / 64) 0) 22 (j % 64)
def f2183 (j : Nat) : Nat × Nat := (df2183 j &&& 511, df2183 j >>> 9)
def li2183 (j : Nat) : Nat := unpack ((#[0x1c4238047000e001a4e34046708ce019c033806700c26184030806100b4716042c005800ae115c02b045600aa1140a28005000a0012ca25804b009221240248047108e01182230046008c010c6218043008601006200040008001000200040007460e801d003a007400e801d0034306800cc20fd001f0001,0x3b407680eb11b1335466a04d40196932c06580ca0994032806500c9097cb2f045d08ba017402e805c08b8017002e005b08b6016c02d04569cad015622ac05580a8195002a005308a6014c029805300a6014c0284a5080a10142028405080a10142026cc4d809b0132226404c8097110931fca3e887d00e4b,0x5244a48149028e25106a185430286050c09e993c0a7614ec09d81391253049869285250238946848d011a0230246008c0118022c245808a090d3a16242c0848909021204240848109020854100820104020803f8c7f00fe01fc03f427e80fd01fa03f407d88fb01f603ec07d80fb01f413bd67780ef01da2,0x6e46dc05b51b6626c82d901b0136006b84d701ad0b48968c2d1059f1b3c166c6cc89980b3006584cb01941328064c2c525890b0e260c8c1818302fc55f80bf017e02fc05e4abc817902f205e40bc817902e855d00b9856572c6258c0ae1d5c02b805684ac855902b2054cca9815302a225402a68d4b12960,0x8a831312231c46088c1110622044218841100620043e1864d0b8a1514262830f050a0814100804f00820103fe27f44fe05fc03f807f00fb19f603ec07d04f909f10be017bc2f515e813d007946f281e503c6278c0f105de23ba17740ee81dd03ba075cceb05d603aa17540ea81d313a60738adf41bd0b781,0xaf075d0aba05740ae435b8ab60d6a1ad41598ab20d621a6ed4d06952d262a4c1480e9005200a3c34326831d060a0c13f927b24f609e833b8e7704ec19b5336066b0cd419a813486680cbca97812e865d04aa894c529824e2c9a1934126824d04943924324064804900908d21024204840900516ce2c0c561,0xd381a7034e069a1d341a6074c067afcf039d873b06741cc1598032f0e5e0c9d1928b2506405c801900320063c2c2e78507090e0a4c0c58107010e001c00180030005f84ba29728ee21dc40b8817102e015c00b8017002de15bc0b7816e0adc05b80b6856922d205a40b4816886d00da00b3c36782c07d7e1,0x7aa3f38fe703ce07963ede9da8bb507434e841d007a007327e0afc087800ef84de85bc877906f20de41ba9361a6bc3d781af035c16b80d701ae035a16b40d605ac0356169c8] : Array Nat).getD (j / 64) 0) 15 (j % 64)
def ld2183 (j : Nat) : Nat := unpack ((#[0x8bd1020c4307b0e01c33606810818036053d1012c430430e00e3360301080a03601b0e084f4420b10c7ec381f250c7a9371d24b0726431c18dc6662b1798804c33e110cd83e32a0e0c78343140b0108240360580980801a010023c4f45ef3d13b6c43eb30e398943dfa4ff6e937d924b74c92ccd190f1263fc018dee462baf189eae621a098827a343990cfe5c337808cd9fc32b798c9de031f728c6dc6315680c515e0363d80a88601e0080480003f,0x50c982002604806880f441db0e06292c1718f8426360f18a8366200c8d081e332040c98063141b98a46c6291e3d1076c381824b04a6360e98a8303420a8cd86a62a1a18a86e94e1b25086a64e1a1908483420a010864f4418b0e06092c1198d84062a0b8d08263361518d0506281624b05492c1424b05cc38168cd856334148ca04e31c1298804831f118c501c01a03803842c38100c503cc380ea4b036c380ca4b0306200b8c502a6200a0c7c26314,0x228c50e002533a4d0c83283524d0c632835a4b0d462033a4b0cc6203224b0c66203730e0da92c3618d8d26343418a8ca628310070c0620260c50bcc382e9880963142db0e0b492c2bbd10ac9352aa4b0a86202980f89ef442730e09a92c2618d89662a240cd8926202400208cc3822a4b0f4f443cb10ceec383b250cea9373a24b4de92c3098f8be6362e18a8b26202c0d0ca4342288cdca032b250c508e0360e007488008203d1078c381924b022332,0x429881023362598d116934450ca10801c46bd1118c3844a4f91093643a4b10c64242988100336100ca4fa31441809502314400020fcc383e8c515cf4456b10d56c385024f93e9364ea4b1386434b99092c63749188122343480cdcb8329478c7d1c315410c50fe0360f80a4f80083c3d10e6c38279880ac3403c3d10e4c383724f8bc9362da4b0aa6422718803c329230c50ba934388070e6f443930e0da93e3024d8b492c2a19089a620248cd83a329,0x5b188046335588c501c340038d0164620588c519ef4466a509946434f98d592621631881863432f8cd58231f5d0c6d723155a8c50440355a006d6600f58002158f444aa4b11a6204d190158f445530f93cc384ca5092892c2f18d518620108cd4fc3145298d1443345424b11631452a4b1486205124b1140085530e15293653a4d14c329518ca1123145080a126620440c513cc3843988136f444d24d53292c430c513003e4abd1128c3849a4d8ba629,0x3f18d88c62a6e3d11b6c386a24b1646362298a9acf446ab0e1a892c5898d8fa62a693d11c4f4470b10dbec386f250dba9376d24b1b26436c18ddae62b699881603363e0ca88831e6880d99092c5c18819cf446618d58e620628cd58431f600c6d6e3146625019604849a50190f4463a508c06355b18804a335590c518a9406201217e3186131397c3181201057e6285e8d017e9425e0d097a9405e0c7180c4e5f18a17634e26190170f445ba50910635,0x3f80788e012108d0040334803d11fe6200f80d0223287c8d31ee3400800701e3287a8c701c0407cb1041a0107bb138180107ab0e1fb2507e3d3df6f447d1909f034e7b0d0968042058071e80100f0cd03a334793d11e2c380e00a014328758d31d234004807010328738c700e04075b1040c01074b1380a01073b0e1df250773d3ddaf44761909d434e740d0966042020071cc0100198a1c8f44010c71c0f446e30e1ac92c690d09c0f446db0e1aa92c,0x9425023632984810102328923d1246c3891250a16620840cd89231e9031223e9408d18aa0e0408b8c620c04082810238c4e8d98fa3433e8b0c62080428b98a22a3408ba50a28342890ca22a9408a0c722431c8c313a2c628898d3a22334240c721cf4486b0e21894285988206336400c7a0c01d828c7a0c3308280c212325840c520e02582004e0600896bd1258c3895250a4e6439318ce4a6219098823c3438e8cce3231f880c6e1e315850c5204036,0xaabd16a6f44a9310ea0c38a7a50e9693fa524de9292da324b27c6439798de146367f98ada66205a8cd90432a178c7a8a03fa1009c3231c0c0c702e31ca030e27e92c9f18802c0109c19026c6349a0c7274c389c30e26cc389a30e278f449d8d0a723409b8cd26a3289980404a3400a8c704804c0a004046340098c726292c9818ae5e6207d0c99d831a110100240109224b21c62091a4b21a62095bd12506359118823e3358e0c7e3031b860c5252c48,0xb3007ad0c41b298a2263365d80da24328b1b13ac4628888cd2c0c38b8c942e0f4fb7bd12d2934b2193ac2642880d0974042af80709e6342718d09a634260d0096334aec942b8f44adb0e2b494eaca50ab093687990972342470cd894328ab0072a2f44a430e21c9426b24b1706424698d86462aaa0076186345b8cd2a2f44a3b0e1aa92c4618d86262a430ca29c940a698a298328440d010a634a43d128ec3885a4d9a892c5b18d86062aa200a28601c,0xb724c2da6248e0d0184040b624c0bc340b5a4c2ec6421b80486c0122e8cd2ec6421a804868012b50c62ff250bf3d3efaf44be313af6c42bd30e2f294ebc250aee92cba993ae8642b49892b0620980d0e323426b8c5182042b980d8b80344780a8a001e19804adcc40b6a4d2d064cb1990230340600102d8c40b00ca2ce6408b8cd17e034b30d0adcf44b6b10ed8c38b5a4b2ca642b118da2c3365f00dad402ab398a22a3345e80d2ce9358a0ca97802a,0xcf3d133ac38ce0cd988036d2c94348f44c3b13746c41d130e2f894dd0a50f4092cc118daea62aad18833e34acd8d223c3366c8c51860364880a8b001e29007072012c925031e628c60ca32a940c718a316328cb30e32a92cc930e32292cc7b0e31c92cc630e31692cccbd1330c38cb990b28640c998db20634c68c731401cc19900c0340c1a50311250c3bd3b0cf44c2b13af6941c224b30464eba18aab26206c0c53020422f81012002a28807870012,0x4b00a8ea01e1e80492a6404a190126340db49436af44da313b66c42bba4d69292c92990992342490cd0e832ad8807358f44a430e2489426e24b1906423998d87862ad7807644634638cd358f44a3b0e1b692c3918d87662ad480a35001cd83d175cf44d6b10f56c38d0250f3093fc224deb692da324b27e6439898de426367898adb4620630cd8de32a1d0c7b5403fd3809cae328cf1923066348f8cd18a0342b00733a6482a8ca2ec6282a0ca0a601c,0xdd24d2503346600d134028e79921323344c00a3a0f44e7b0e39c3366580dbab250ea3d137ac4de9b107a4c38dca4db6892cbe193742643bc98a69e620e88d2b9a348938cd9bc3146500d93802a4b80a0ec01e1f004b8c934e198d382334e4b0e29c620e330e38a92ce1b0e29a314e0b0e298314e5bd1394942e425038e629e218a296620e10ca380028dd250374940df49437af4ede3d1376c4edca53b6692cbd9906f0629a51881ba314dc01093e040,0x77989dc4620678d095c3363d0ca88431ef080cfc0027ef804656640670d03bb250ee3d137a94de9a50776935d6a4b30e64dd199070a635bf18aee0627a91882543347e0c9ddc31b708c519a0345680a8f201e20804bb401cd63d12a2c387024b1586423c18d88062aec0077b2f45ebbd13a4c43e5b0ff6ac39d5b0e344943cca4fefa937b7a4ceb892da824b2806439e18fe006377d98cde462b76989dc86216f9881563363b8ca87e31e4d8cd3a0648,0xed30e36292cab1883b8f4decbd13a8c4dd830e34894daaa4b3c6010ec3d135ec38aa24b3aef44df310f6cc39d730e310943bfa4dee2933aea4b6a692c969909fa633] : Array Nat).getD (j / 64) 0) 22 (j % 64)
def l2183 := chunkLinks110 li2183 ld2183 5 13 9 0 6
def ct2183 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30,42,50,67,70,74,82,98,30,42,50,67,15,23,27,39,66,15,23,27,39,66,15,23],rfl⟩
def b2183 : List Entry110 := [e2181,e724,e1697,e715,e2172,e2182,e2021,e2165,e2173,e2129,e2111,e2003,e2163,e1695,e2019,e2127,e2001,e2109]
def d2183 (j : Nat) := unpack 0x484000f00b74084b0014c01630217c028100108029702b1c0845000c000030320402df00100003a00088060b0084c03230197c00c10080800060035c008501808020402108004403b5c04410020003630195406c700800060500f7c0004000b80c8b0368c0ecf00d7c000d00474000800440010400040001c000740bdf0578c04c501f7c008106e8c0ac503f740009020040019004000500010040c0503274200f080ac000208008002408000200500080210d08498400a10048401b104cc480112104480200180004110000091912598840200880800000060800a20048801b004980122204cc840100028020121804011c0146487260002c101a421041082002800ca0818042008c402b100b000dc0872018cb1033000041253009741460040001a60000001ed9072d80005 18 (unpack 0x85763c3c1784371783030903000079785c090903030377765c74038273030382038103807f3c7e097d3c6c037c090945037b03090309090300090303037a79785c0903450903030377765c7574030372730303720303710303706f3c6e096d033c6c036b3c03036a370969680303676603653c0303030303030364030303634a0303370362610909094103036003090309090300410303035f0309030309090303035e0909095d5c5b035a035a035a0359580303035756550346545446530903030300545446530303035203030303030303034309030303030051035103030303504f03034e3c030343034a033a034d4c03034b3c030343034a033a03494809474646030044430303454443420303034103403f3e033d3c033b390309383c033b033a03030303030337390309033837370303363517340300092503340303033403333221033130031d090917090303032f2e2d2c2b03030303090303090303030903031a03032a291724030028272603030303090909250303240303032403032322032103032003031f1e031d09090917091c03030303031b03031a0303191817160300141303031514130303030312030303110910030f030f030f0e0303030d03030c03030b030a0909090803030307030303030503060303030305030403020100 8 j)
def sa2183 : Nat × Nat := (0x1187826560992c2647091682457090cc164e0591c145a0513c142b039180e4313918441e0b948263a058e80e670395c0e331387c4c33130ac46670d8c834330d0ac263609158243a058b8144e050e80e4f0b97c2e460990c24530910c24360797c1e460590c144b0510c142e119884436110b8364a018cc062b138fc461f110cc442b0d0ec1e4a038d84c62130dc364309948263b098dc241f058ec162f0507c0e2b118d82c370996c165b059288432210a84e32130bc362a030d84e2a118b8345b0d0c846370995c164f030784c671318c462f0d10c2e321191806430d148342a038b84c430d14c344b0b10c0c2e0d07c4c32111184c2a0710c0e371110c344a0b0cc0e1e0387c4e630b14c2c52098c84e660b15c1c2f03118162a070ac3633038bc4e331190c365a0b07c1c1f138ac4647078a8363a0d8ac2e530b11c1c4b0711c4c470b9582c321311836530391c4462071282c46071182432050a8245205128364b09878161e0713c241e050784632079381e4b118a84e470b91c2633070a81e47138d8162b0b8d82e331198c26530592c4e2e0987c161f0d1684c660d0e81e2e110c81e2b110a8363b1399c2e1e078782c56130d8361e21188365b118cc2c36130b84e37118ac2e57071382e37211484e2f21128341e0793c1c2e0b0781e2f070782e1f0d87c84460787c8443,220)
def ta2183 := dagTraceTags e2183.1 220 (dagTagBases e2183.2.1 0x7dee98425fbe9015803804dae78ac768311fbf9c8d90e3024c1aa05021075fda041eeee6dc7fb1d185524d7c2e04460126f91fe2be5140ce41ef3729604baafaf527a122313ba15c50d053704b4ea5f7564baa9716289f82537705f3adc64196458169ee4022fee243edd94a9ffad5ab1a46dc71630a36c0a9f4886918788d0ba983e99a1d43f1dd7fe36b41fd81bae0fe37f7085de47a3ae33ef3f180485d5ec16067525b 0x600000000000000000000000000000802805800303c00000e3c60081991c841c8440630124001308912a22e10007e00c03f0fc01021f060468333a063a11878d15640c34a85551449801f02038e03f10310e1846423322401714e612adac3426d4940876a000e9f801c30021e0141b0390cd73f7ace9feb808dbb1153e1dd3f2f18efe649e389f19edb959c5c8011cc5f3f098071fdffc57967525a 220) 9 f2183
def st2183 := dagTrace e2183.1 e2183.2.1 9 f2183
def ch2183 (j : Nat) := dagCheckNode e2183.1 e2183.2.2.2 ct2183 (dagKnownCloses e2183.2.2.2 (chose110 b2183 (d2183 j))) 484 st2183 #[] l2183 sa2183 ta2183 j
def ro2183 := dagCheckRoots e2183.1 e2183.2.2.2 ct2183 (dagKnownCloses e2183.2.2.2 b2183) w2183 (dagRef 484 st2183 #[] l2183 0) e2183.2.1 9

def e2124 : Entry110 := (0x110011001100110011001100110011,[0x100010001000100010001000100010,0x110000001100000011000000110000,0x110011000000000011001100000000,0x110011001100110000000000000000],5,0x110011001100100011000000000000)
def w2124 := unpackWitnesses e2124.2.1 [34880,286752,548880,821252]

def e2184 : Entry110 := (0x55555555555555555555555555555555,[0x44444444444444444444444444444444,0x50505050505050505050505050505050,0x55005500550055005500550055005500,0x55550000555500005555000055550000,0x55555555000000005555555500000000,0x55555555555555550000000000000000],10,0x55555555555554505555540050000000)
def w2184 := unpackWitnesses e2184.2.1 [21544,276504,538644,800780,1070090,1345540]

def df2184 (j : Nat) : Nat := unpack 0x3d1019284ec4305e892b0e0192842c41858710a50c192834f4e69e88d3139a4a03694e6926e0bd115621aaf4459870aa4b0161c2492c486860a4b1019b82f44386560bd10c18a82f440988613d10861c049430926e13d10361c0692c08628080fc0 19 j
def f2184 (j : Nat) : Nat × Nat := (df2184 j &&& 63, df2184 j >>> 6)
def li2184 (j : Nat) : Nat := unpack 0x22a4507ecf49b3b606a2d417b2f05e0bc170ae05a29d9292504a08c8eb1d03a06c8d81a1340644c81812c4580b0142280500a01402443180d801 11 j
def ld2184 (j : Nat) : Nat := unpack ((#[0x24628b3d1084964af4485886ab0e133219c63730c4239881b49a472507989b13106161c3493618628da501b4a03f25079e9cebd11c6273494e14628b3d1044962cf440d258c3d117621aac3848c86818dc231026c3849258824b0e7a218f4421e88230e087a206c3811e881b0e0a7a212c431d8703250c549b8492ca1e893310e461c409436526ea24b111a19e3373465658c54118a0003f,0x4af447d886c30e0a3104f2507929b12505c49aae92c] : Array Nat).getD (j / 64) 0) 19 (j % 64)
def l2184 := chunkLinks110 li2184 ld2184 4 13 6 0 5
def ct2184 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28,42,44,48,68,74,80,96,28,42,44,48,14,22,26,38,40,66,72,14,22,26,38,40],rfl⟩
def b2184 : List Entry110 := [e2181,e2157,e1698,e2178,e2022,e726,e2172,e711,e2166,e2004,e2124]
def d2184 (j : Nat) := unpack 0x5f9ffa100400217f47e1fc7f8015fe025ff80800002c9f83f 11 (unpack 0x11440401b4701bc6e1b58220c4b18d484a0e62888310c6318820 5 j)
def sa2184 : Nat × Nat := (0x110d8402c040b00c4e011189044130c8305a091689050240e0442e0c0e8243a13188145a030b850301319044300d0e0343206138144e050e8142e130a834580b1502c52031188450211104c34130b0344a0b0d02c32060b88432141a0301e0607848640a1503452070b00c1e241a048340a0d01c2a070701c4c071181c4a241603058091483038090c8904c120b0342a140e0341c0b0702c4613118446209078184c05078182c13198181c0c070281c21188144a050a82c560d1684c36110c88452140b02c360d0e8844a110a84c2e241281c4e211182c1e140a81c2e07078341e,100)
def ta2184 := dagTraceTags e2184.1 100 (dagTagBases e2184.2.1 0x1dc3231f909c87e41d23644e0e23efce06f92f01b84629bb0c83ed5c9d4d6d68f8e29c7d81371bd8bf032e39dd7e3dda2fdffc10a34aea7b6e067bfc531779b9f87e6176513291ea3fdfff 0x4600001810080840002044a0c2127020609040028c201a308018c0c1c1c4c2079720c6181125694fd012e69fd5c1d9a28cf1202a22e6e3b7f023974511569a97bdfffd071f297ea3fdf77 100) 9 f2184
def st2184 := dagTrace e2184.1 e2184.2.1 9 f2184
def ch2184 (j : Nat) := dagCheckNode e2184.1 e2184.2.2.2 ct2184 (dagKnownCloses e2184.2.2.2 (chose110 b2184 (d2184 j))) 41 st2184 #[] l2184 sa2184 ta2184 j
def ro2184 := dagCheckRoots e2184.1 e2184.2.2.2 ct2184 (dagKnownCloses e2184.2.2.2 b2184) w2184 (dagRef 41 st2184 #[] l2184 0) e2184.2.1 9

def e2185 : Entry110 := (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,[0x88888888888888888888888888888888,0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00aa00aa00aa00aa00,0xaaaa0000aaaa0000aaaa0000aaaa0000,0xaaaaaaaa00000000aaaaaaaa00000000,0xaaaaaaaaaaaaaaaa0000000000000000],8,0xaaaaaaaaaaaaaaaaaaaaa800a0000000)
def w2185 := unpackWitnesses e2185.2.1 [22057,277017,539157,801293,1070603,1344001]

def e2186 : Entry110 := (0xffffffffffffffffffffffffffffffff,[0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000],12,0xfffffffffffffefafffffc00f0000000)
def w2186 := unpackWitnesses e2186.2.1 [33344,283688,538648,800788,1062924,1332234,1606145]

def df2186 (j : Nat) : Nat := unpack ((#[0x31401ea4b00f803807a63e02449601d18800e8c6c048c3803831501230e00d8c40048c410341a18123d100b526a05a92c02d31a81698ac0b4c4005a342024627014a5000a869c0523370247a2012b0e0094c6c04a314024192001bd100886280072500067a78033d1001987000c94e00662700da50801868400c64201819b0030d2005809c00cf44007621803b0e001d25800e6420074a100798d801c66c00e33600c195003a4d402066801032a008021003806001806c006f44004009001809800803c00207f000,0x928001bd3c00de8a00725007a00e03d80941e9e88006f4d078627801bd681d18980eac5a074621801c9401c5e880e2c380037a203419081a18700da64006861c03598d01a18700d201c068325001b0e01952580ca6420037a203198d800de880c26250037a202f988000d8700b093705849602c30e01652580b26480581a7001bd1015864a006f4402462181230e4091e8809e01c050012827b0e009188209a943024627024a50012929c0929370247a202330e0119258048c3803d31b01ea4b0108c6807a92c040,0x61c05f98d02f8c9414ac380bb49605d9908295e881726360a57a205b9880295e9a16a34f0a592805731042b987015c9410ae49b85724b02b869c14af5a0aa6260558d682a868614b2500a67a2053190829862814a3260029280518c5400a4a0102f4f0817a2840c94027404a13af44081627840b10c2064a0130f4409861c040c940255e8812a92c0817a2047190823987012264008e61c04798d0238c94102c3808a4960451880228c84102f4408831b040b0e021809c102f44084013040bd1020801a102314002,0x496079992c3cde881f8c380fc32487999303e8c661e664c0f8313879c9403d18701e892c0f43100798d38009e881dec380ef4960778d0c00aab81d665a0eb1ad0758cfc00a4a01d2337002aae06fc96c37e4a01be94e0df32d06fbd343886b41bef5a0e01a706f8ccc00aab81a925b0d492806a2538350cb41a864e0d47a686b8d68351eb41aa34e0d41938014940295e9e14af450a59280670094339e8814af4d0cc627852bd68321898192c5a0c8621852c940315e8818ac380a57a205f19082f98701826400be,0x49689ab0e04e807a27431813c00e09d80344e925826a62713561c09b24b04d8c4026a64200231f8013d144a807a262f4412a4a18953d104b925825463f12a7a209598804a8c6c00525012732709398cc00a4a024a6270027a288cbd10465886232f4412061c08cbd10479258232c3811c02108cbd1046806c2326200027a2089b0e044d258226f441143240898d3c00a4a01e6c4b0f300c087b0e43ce4a021801910c61c079a52c3cdea82129370f34a6083a4cc3cc03020a92d0f392808030e040003220000d100,0x61c00155705ede882f695a17b4a10bda4fc00aab82e725b1739280b9bd345d92b42e6f5a1744a70b9a4cc00a4a02cef4f1677a28b3c9405b40622daf441676278b3b10c59e4a02d0f4416861c0b3a4b0009e8a28af441456218a2bd1058987028af441604960a2bd105698702b493515a4960ad1880568c8428ac3915261c0a924dc5498702aa92c15261c0a99880548c8028af4414e6210a72508538c6c28ac3914661c0a324dc51987029292c14661c0a39880518c6828a64a00261c09a8d2050926e26a048140,0x7a20df19086f8ca837ac4f002aae0d3496869a4a034cf5b1a618c0db80406d80ac36af5a1a67a20d30c606c802036204a1b06260d7b168698c9c34c64c1ac1a50d3494069de9e34ef441a71a70d38d2069988600555c19f62d0cfc94068469c342c5819f19a0cfb0fc00aab832d2501967ad0cb3d3865a4a032ef441970210cb80906598720052501807a78c03d146024a03200311907a20c000fc6024a0316f4418b0210c580946024a0302f441817a20c130e060987030692c18318a0c18c9060803830200d180,0x6208ff30e07f929c3d46481fc4a18f549407e1e883f0c421f84960f53d107d86323d4f441f418a0f549407b5e883da9421ed3270f68cf07b8c843da02a1ea7a20f580487a80343d2036001928001557075d2c03c66601e31b00f1b16c75d8ae3ae6361e032b0eb995075c06c3b03351da19a0ed8ca47686303b20101d802b0ebbd3c00aab83a29541d492d0e8c9407480483a2f450029280e400fc7200663900271c89280e5010872804a39001b1c87a200155706f463038a0101c402b0e1bd346f5e8837a6561bd,0x1ad11f0d388f86363d325023c18a8f4c94085de9e42ef4521792811b00f48d9e8842ef44231621118b0e08c9880462c4a21761c117b10885de8845ac382174a790bc9408a1882450c382284a710ba50c85e4a0446f44223621111a4b085cc7e42f25021d7a210eb10887529c43a6202177a210d010886806242ef4421800690b8c507a64a03d4f4f1ea7a28f5494084003842203d2107a20f53d1081d88440ec3820c620103b0e082866840ec3820801a103b1287a987040ac421ea7a2101b0e07a929e3d52501fe,0x1a013fbd589e1e884f0c5a27861c13c25309e8cb44f063627831f8f4c940971e9e4b8f4525c92813900f49c9e884b8f4426b621135b0e09b98804d6c3826c31a135b1289718704d2c4225c7a2133b0e097129e4b925026262093130e098929c4b894325c92812ebd109758844ba92c25c3100f4bd1095d2584ae65525731012b8d3c7a5e884a20482544961289924944c404a23431e9aae126316893129849a35a24c19f8f4c9409286563d355c23e92d91f49408f9e9c47cf4d24462d11f19388f9e9a48094c240,0x62115a30e4af18705786332bc62015a3d10ae866a568c392b561c15ab0e0ad925856a3342b46250f4b0e0ac98843d2f452af7a2157b0e07a6ab8554f4d2aa7a21551954aa929e3d325129692814b1950a946a854ac4f29662594b4940a79e8853cc3e29e4a514f0128a7988252cf4c29c61c94b4940a64062532c3829632594b0d2ca5929c3d355c28c32a149c968a324a0518f5a28c7a21463130a392b451864928c4a18f4c940a11e9e508f45284928143bd10a1187050ac422844960f4d5709e1e984fe64027f,0x92817c1900bf46805faf4a2f87a217c3138be18705f003d2f849616b8040bd864e5aec382f24961790c50bc86325aec382ef4961778c50b5e4a05b89402ea3201750100ba9e945b8f442dc62716e30e0b712825b892c2dc4a01719938b706785c26362dc31016e0064b7001a5b80082dc01516bb0e0b612585b00262d800916b8068b580840032501e9aae1683158b40caa5a00562d07a78f4d570b324b45980262cc7a28f4c940b164a059002a2c801e962809cb1403658af441e97a295a3d10ad1e88580c382c0,0x1b19f8c54b5a4a062894133a61c19da500ce9e94628f4431462798a4940cd989c62925033461c18a3130cc929e62893731449698a4940ca1e94650f4432862719430e0ca007a65001932849618a189cc524a063e9403247a518fbd10c7d89c63ec3831f49618f9880c5187063692c31b01b18d80f4c5006e62802b31461c18aa4b0c5405462a00d31418a16b4940b5d282618c3830f01b187a500c3068061804030c7a516bbd10b5d89e5af25030862716bc940c198705aec4c3044a796b9920c0926e5ae92d2d7,0x7a51bdbd10ded89c6f6c3837b01e9bda4b0de8c405acc383754961ba9954dd4c406ea34f2d64961b89924dc4c406e23372d67a21b624b0db0c626d862036c19596b5570d7d8986ce64c3671a61b3c958d7e4a06bef5a35f7a21afa4b0d7d8986c235a35f1a11af8c9cb5aab868ec4c35a3261ad0d30d6a4ac68f2503477ad9a3a558d59eb468ef443477ac1a9b16cd1d87068e64234731b1a3b134d3189869894d34c1ad1a38d34d1c68468e33634718a1a38c6cb59e8867ec3833f49619f98c8cfcc4c67e04233f,0x6211de8098ef403477a92d2d69281d09904ee18707726403b87a51d0bd10e8589e7432503b31a51d9b138e864a0762c383a19281d6bd38eb405475a03d3a10139d0806ce864a07446403a87a51d13d10e8989c744c383a23121d18078e8801a74292c2d6aae1cab130e70c9873834c39c92b1cac940e55eb472af443956261cb9968e54c8472a6272d69281bd2504e3587072294038d3209c6b0e0e38c8071af4a37a7a21bd313cdea4a0712c4e37a9281c3b0e0de989870a94f37a49b9bd24b4dea4a06f6940380,0x69ffb0e0ff0c667f83333fc4a01fb0d04fd98707ee6333f71999fb8d00fd9e945acf442d6aae1f81954fc06aa7e00563f062796b4944f924a07c86543eb1aa1f5a53cf912967c864b3e41a59f24940f940547ca04a3e462716b4940f898705ad55c3d57ab1eab134f564a07b2f443d961f1eca528f640947b2c4c3d561c1ea9954f546aa7aa94f2d6aae1e51950f446a87a325a3ca9281e53168f2929879a95a3ca3249e50d24f2926e5ad55c3bd6261e31930f1a4ac77b2503bd7ad1debd10ef5898782c5a3bd,0x31b21f8d390f863285b2504387a221c30e10e129c87094243818a216c9410b9e8885c94e42e3272170cf10c8c8485c642430006a1700210b806c85a3364059282033d3d019e8a80d25042700ca13bd11019e9a84ac4f406621a034941085e88842c384067a220f98d9019e88838c3841c31020330e106525883234e40661c209a4b104d87082892c41431e2098d0901a4a081cf4440e1a72070d0903866480cf4440c192a033d1102862880cf4440761c203807901863c80a32600192816b3d110092827ecc393fc,0x4a023e8d011f40808faf4b42d7a2a16c9411e40628f2f4442d627a16b10d0b64a08e8f4447461c216a53d0b64a08d8f4446c621a3631051b18708d892c46c4a721699211a928685b25045b7a722dbd1116d89c8b6c3845b49622d98f916de888bcc3845e49622f1909178c788b633045c02122da5090b64a08b0f44458496216995115869e85a6484541a1a16a53914866e85b25044d7a22268d3913468489a32542d92821f3d3d0f9e8887cc3843e4a721f313911928487c64243e32122198d90f988287e64043f,0x621a4cc9412f5e8897ac384997a225925092c98709729404b261c25ba4d12c987096a3284b261c25980a12c9294932c384af496257a509265e8895a9364997a6a55993d2664a0948c414a461c252250529126e94892c4a432724cbd6928189894265a4a0321a4cc941271e8893894249c31024cbd1126803c93262540592824abd1125926092a6214059282453d3d229e8a9152504907a2245313d22988691525048b7a2245b0e1228c4080a024487008243c9450b4062906025483008a41c9410b5e9e85ac4047d,0x7a2a7d49413f9e889f404b4fa00e27d80fd3e987080af444f3621a79b0e13cde889e8c384f44aa279993d0164a09d064e4e87a227799313a1e889da6404e87a22758c713a1e889d201c4e8325a02bd113898709c4f444e361c271a521388c8680b55c4dc32d26e49413786389b801c4dc31fa02c941361e889b293c4d831ba02d57133a4a099c65a4ce3272674941345e889a231c4ce7a22678071338c6680b2504997a7a4cbd152664a098c0284c700e26380c5319e88932f4d4c4627a4cbd69301898982c5a4c0,0x1fa9e00a14f4038a7a02753c7a2202d5714da4a0a6cf4f5367a6a9b3d114d989e80b25052b627295bd114c9898a56f4453031a295bd114b8668a56f4452c01a295b12d016ab8a3725a51b92828dbd6946de88a36c4e523626291b16946d294a3725051e7a228f2539479290a3663c51c02728db10d016ab8a24c5a51292828bb161448c68a2525051419a28900d144987e80b55c50c9282863d69431890a1af4e50c61ca0280f1424038a132514fa01ea83007541a4a09f4f4f4fa4a02809901404680a02f4b4fa,0x61c2bd81095ed870af892c57c00e2bd80fd58aab8af125057801bab149415cc09cae6f4457400e2b980cd58a4a0ae20275629282b1bd3d58de8aac725056c7a22b1b13d58d886ac72505677a22b3b0e158e4a0ac8f4456401b2b18065588c4000203055f0082afc945014096ab202855c01faac80c5564022ab325040500e2abd5715564a0aaaf4f405620aa6bd11544684aa2c4054d3202a68d01534080a9af4b405aae2a54969529e8a80a03c54700e2a3c9454f007aa8801d54492829e012d4f0050a8001c540,0x928ad880a56fa4a0b62f4f5b13202ddbd2d6c5e8ab632505b87a22d8812d6c4050b6a03f5b19282d93d116c804ab62c385629282d63d116b129cb589425ac4a5ab15571695e88b4a95a5a54a12d2b0e1698650b4a93f562aae2cf49416792b4b3c94e59e7a22cf8ca1679266ac402859c928ac680a566a4a0b1af4f58d6202cb1901659e96b1af4558d9282c9bd1163589eb1ac4358d9282c73d11639870b1a92c5627a22c5813d58a4a0b0af4458561c2c28139614084b0a04b562aae2c13d11608086ac4f4457b,0x1fafe80cd7f403abfb250562aae2fcc9417e4cacbf2f4f562620af9bd117d9880be63405f30202f9bd2d58aab8be125a5f07a2ab100a17ba4a2bcc0295ec9282f3012d798050bd203f5e6019af3003d799e88ac555c5e19282f0bd35785e88bc2c4f5629282ec3139761e88bbac4c5d87a22ed8cd1761e88bb20345d8625ab1557173e4b4b9f2505cf7ad2e7bd1173d898ba2c5a5cf1a72e7b10d58aab8b8ec5a5c79282e5b16171c668b8f2505c801a2e3b0fd58aab8b852505c27ad2e13d39709872ac40285c0,0x7adb023d3d812ab8c7925063c7a230255718e64a0c72c386047a231ab0e18d5258c6a95a60492831625398b1e88c6294c62c7a2317a5018b1e88c5a32862c4ab3023d118a1870c5092c6284a730255718912b4c483286244a53024941889284c0955c61b92830da56986d29cc36f4461c19430da4f9812ab8c292506144ad30a2539851e88c2a3286144993023d118480b4c0955c60e7a2307196983809cc0955c6099283049969824c9cc1204260492830380c98124a0c0a019604310800807180a4a2ac404b5fd,0x928339bd3d9cde9ace6f44673626b39bd619e9886ce6c38673626b3b31319d8c84ce694c67431b33999699264cccdef58670333337993d926ab8ccb25a665928332bd69995e88ccac4166561c33298d999409ccca64e649aae32ec941975eb4cbaf4e65d62d32eb139974c9ccba642649aae32cc94196529ccb2620649aae328c96d9464a0ca264e6517a6b298d6994469cca201e6497a2b250095939e88c94c4364a7a2325b0e1928038c92627001aae302496d8124a2c0955c64101432180c590401ac83250604,0x7a235ebd11af9258d7a01c6bc3198008041aeaabac920256b7008b5bd5719258c4d689626b492db24bd31abd298d5e64c6af026357c95d9264a2c9355c6a900e35580c5aa404ad5325064992cb53bd6d9264ccd46f586a47b3351bd3d926ab8d412506a07a2324a56d9264a0d2c94e6967a234da531a59e88d329406967a234b80a1a592acc9294f649aae345c941a2deb6d16f5a68b7a2345bd61a398b6d16c3868b027345a539926ab8d0925b6849283423d39a11e9ad0ac5a6844a1324c965a08cb6c9355c673,0x61c3722599bf5280dfa94b6e4aae37c4941be12b4df094e6f849eb725571bca4a0de4f5a6f27a73793169bc9258dc8f446ed4963769955bb4c40dda65a6e47a2373a4b1b9cc92dce6316e73103739939b924a0dca0426e431b8008041b8aabad780116e0aae35e496daf1e98db494c6da32636d0131b6a4aed792516bcaae36bc941af2ab8da92506d461c35e256daf129ed792506d04a0b5e5571b2a4a0d94f4d6ca7a236524b1b28cb4d7955c6c292d3614941b09eb4d84f446c24963610139b08c9cd78f456bd,0x7a239f30e1cf9258e64c3873949639c9955ce4c40e7265a73261c399a4f5ccd258e6663d7333103998139cc8c86002010730aaeb8c8045cbaab8e32f5b719aae395bd11c66ab8e52c387194adb8ca535c66ab8e43250721626b90b0e1c85258e4265a719aae38ebd69c758b4e3a64271961c38d24b1c68038e3263f001aae372496db924a2dc955c712024b890095c4a4a0dc8f447107ad3723d11c39e9cdc925070c7a2372316db92ab8e0cf4d7067a23831959c198b4dc8c4f6e4aae3804941c01eb4e00f4e700,0x7a23bfb0e1df1e88efa92c77c00e3bd992c006ab8e6495477892d3990109dda4a0e646607747adb995571db1ec0ee096077062dbb6315ddb12aeed865676c7ad3995571da18a8ed325a7687a23994981d95eb0ecac5b732625b993d99d84ca8ec2c4373202a3af0091d79872e6555c75162a3ad0151d6a4b4ea32507517ad3a8bd11d44092ea20257513123a980a1d48032ea2c387324a5b995571d2a4a0e94f4474a4ad3a52509d29292e652667457ac3a3a599d15298e8a933732aae39f4969cfa4a0e7cf5a73e,0x9283ddbd11eec0aaf760257bb00cbddb0e1ea52aef5355c7b392dbd9c941ecde88f6694e7b34a13d9a555ea52b0f6293f7a94ac3d7a4cdea6ab8f552507aa7a23d530e1ea9258f5264f001928bbdc941dede9eef72507a47a23bdc941e81e88f420287a061c3bdc941e792b2ef72507987a23cc3105e61870f3092c7983273bdbd15e41e88f20c437907a23c9b0e1e41e88f2292c7903263bdc941e31e9cf18c4e78c3213bdbd15e11e88f08c437847a23c3b0e1e11e88f0a92c7843203bdbd15df1e88ef8c4377c,0x7a23fe3131ff98b4ff834e7fc621bee5571fc98b4fe52507f862c3f94941fd9268fe43347f29283f980d1fc987efb955c7ed9283f6bd69fb5e9cfdac397dc0143f5c945f74052fd32507dd7a7beeb101f90c80fc83407e47a5beebd15f764a0fc2f447dd025bee80a1f7807efbac387dc4960008139f64084fb355c7a99283d4bd5dea4cc0faaf4f7a90303e90091f49e8af5355c7cd9283e68155f3404af9af447a962bbd4bd35f24cc0f92c4f7a99303e3b10dea58b0f8ac3f7a90303e10091f09872f5355c7bb,0x92d41dc9420edeb5076f4483b02741da53a0d64a10726298357a2c1b3d120d805106a93300100e419c945f7009705c03f82e019c1700760ba4a0fb955c82b928415bd3df71883044f448286204112506089e8904a9408221a04110102089e96fb955c81f92d40fbd15f7005103b251815014c0dc94205409702a02881801fc0a80a205806702af447dcaae4084942041e9b020f44810627bee494201589d00af4480c626402bd1202926900af4480819a402bd1201806900ac4b7dcaae3fe4969ff24a0ff8f5a7fc,0x7a243eb1061f58710fa94e87392843bbd3a1dde890eec4e87761c43ba50a1ce4a10e8f44874314c39a52c0040210e355d854008c37d572151eb70a8f588694a043499021a40810d2f578547a2c2a5572199e890a955c861928430b1361858710c295a854aae42d3d6a169e890b4c5a85a61c42d010a1692850a8f44858314c2a30e61558710aa02885449f800804214aabb06a011850aae41ac96e0d5e9909494c84a326425013212a4af06b251835aae423c9420d6ab90852508427a6c213d121092b506b55c83b,0x745fbd1622c05117b2518b5014c5dc9422d409716a03f8b501445b80ce2d401f16af4488b92cc5849422c009d1600368b0025c45d5722aa4b515405a8aa01b45500722a807f11755c8a792845380ce22eab91412508a002d450013a281e8914201c8a0013c4580a227a4a311802989c9284463d3e2312811306408987a5c463d162324a112af4488c928446bd12235e8911cc3888e3104470c7a23926111a02a88c00cc45b0e00064a30e72508737a7c39bd9221528110af4b8737a2c39c942209e890e725087d,0xaaec6d8c623f803b1f800d8fcaae46d81823ea4b71b6f4c8f64a647b0d323da4af1b600c8f4928c6dd5723c401b1e32508db9284763d363b1e891d8c558ec7ad46dd5723918a91d325a8e47ad4723d123918931c834e8e47a746dd5723864a11c20328dbaae46e49423700b51b804e8dc01346db0e400407d1ac00d8d800e46b003a35a4a311604b8cf01fc6780ce33c6331a201d8cf007c67c94222eab91932508c962ac64995a3240ab192f4f88b4a0c623d123192811883408c47a5c45d5722fe4b517e03e8bf,0x18f49f8d2a4f9899278c3893c62d48d00a24e929723555c93692849b256a4d929323464f91a4ac49900724c8c9723555c92d92dc96c9424b4cb525a64991aaae48d8d324aa4ad23725091b7a449299524946a924af5a91b7a248dbd224898b5236c3891b7a448f25324792b523663d91b19ec8d813a469886002010918aaec82004645aab920955c912008489c9424498b5208010910928c85804643a4a121694b90b327c85b162410c6b20925090661c48300da418c6920803490461f800803240803920000c900,0x61c4bf98d25ede8b2f8f4497c01a4bdb12c0040a92f0010978aaec8d01565cc0932e603d973008cb9d5724692c12e066097092dc8d557259a4a12cc9569669284b5a552598cad2cd25096832a4b30d5a59a4b52355649623264b1013258a4af23525191aaae4af016a57a4a1234f5b91aaae4aa4942551e932a8f4495462b4aa189255863d2aa3569547ad48d557253d8a92a095495092d4a7bd1246a4c9298f5894c62dc8d55724f24a1278f4993c7a249e315a4f189d278c4d93c92849f3d124f987127c624940,0xecdf00726f804f37af44001aaecc7813a6e402337355c98f9284c7a5826d4cc136af5b98f4aa4d9c9926c4c81362f5798f7a7cc7d57269a4a134c6409ac7a54d318d26a98ad34c6249a818f4d38d5a699e9b31f2589a30304d1bd1663eab933b25099d02acce812667407b33af4498f4abcc7d5726624a133094e9984aacc7996e63d2c932a65798faae4c8496e6424a132064e99032acc7b13c0064a32f725097b9284c53d1262989d2f6f459867a24c324fe6198992f725098431acbdbd165fde892fef44980,0x3124ff8c7a7f86ad3faf4f0019284fdb1067b9e8b3ea0199f87a24faa4fe7d4c7f3eac409ee320cf73d127c127f3e063f9f03204f701027b9e9600200c9ec00e4f500327aaabb3b63189e800ecf3003679aab93b72509e162acf0a556784cad3c325a9dbaae4ef80ca76eab93b805a9dc0134edbd1400407d3aa0329d5006ceb807275401d3ab2519bd025ce700fe73806739c3199d000ece7003e73a4a137a04e9cb01b4e5812e6f6ab938c05a9c601b4e3007271807f37b55c9c4019cded5726f80b537c04e9be,0x65456026a2b008515c94400409d45204ba2302d51380fe88c067446027a23008d11c940006abb3fa042a1f008d0fd5727f64a13fa960a18330d0c190686403d432660a1862dcfea552859ec9428634a1462bcfea55e7f6ab9420942a104aacfeb1828352c141a65b9fd4b2505190a828caf3fb55ca0832acfed5727fa4a13fcc599fe19b4ff1906800c81402635a00] : Array Nat).getD (j / 64) 0) 25 (j % 64)
def f2186 (j : Nat) : Nat × Nat := (df2186 j &&& 4095, df2186 j >>> 12)
def li2186 (j : Nat) : Nat := unpack ((#[0x56000ab0414c282980053000a210144002841050800a00413e08274204e8009c041380026c104d0209a00126382481049000910411e1023c00478008f00118181f1003e0007b040f4081e0203b82076040ea081d0103886070040de081b420368006c040d8001a820350006a000d2081a4003306066000cc00194103280065000ca00188302c9204f2809e00138101e2401e78002e80001,0x9588129082500849c1092841183422c1044840878610e042181041c50830210504200283f4307e020fb041f2103e0107b040f5041e6103b46076020eb041ce203981072040e4001c6083881070040df041be00378106f000de001b618358506b000d5041a22032c6065020ca00194003241060120bf04176202e4205c800b804168202d0005a000b01015c102b80057000ad0415a002b01,0xd3841a2143420868010ce0819b043321066010cb04194083221864010c78218e0431a0863010c5821841c3041060410bf8417c0c2f6085e810bc82175102ca8059400b2021610c2c20058010b000160002ac5055800ab00156002ac0054c30a980153002a01853c10a78014f0029c0853800a682149102920052400a4801460c28c0051410a280144042880050c10a18014204266784bc4,0x10b802160442a088483109002110442200840110800210004200083430ff1e1fe003fc007f800fd081fa003f4007e800fb861f7003ec087d800fa041f4003e8007d000fa001f3043e6007c810f58e1eb003d2107a010f4001e8003d0007a000f3821e7003cc0877490ec881d3183a21074010e7821c6243881070040df041bd04376106dc40db021b504360286b820d6821ac04354106a41,0x13a80275004ea009d011398226c1c4d8009b00136002690c4bc58978012f0025e004b030960012c00257044ae0095c012b0224d2449a0093401258424a044901091c11210a242004840090411208024004480008fc111f8023e0446a488d0111a0023400468008cc11160e2290c452008a401140222800450008886111002220044010880010f8221f0043c08878010f0021e0043c0085c7,0x17d002fa005f208be401798c2f3005e210bc40178802ef085de00bb811738e2e40c5c800b8c1171802e3005b640b6c016d802db005b600b5c41641e2c60857c40aec315d802b80c56e08acc4159802b30056600acc0159802aa2455400a945152802a50054808a9001518229b2053600a6c014d802980c53000a4c5149802930052408a48014882289204f8689dc513b80276044ec009d41,0x1c400386086f460de411bc80379006f008ddc11ba84373086de20db811b70036d046d808da431b306365046ca00d9011b200364006c800d9001af8a34b5069600d2811a50034a0069010d2001a18a3420468010d0001a0003400068000d00019e083342065a38cb401960232c0065800c84b190803210064200c84018e8831c0463608c68118c823190063200c64018a883111061828be92,0x21d804380c86e090d4221a804350086a010c832188242f0885e010b812170042e0085c010b802170042d04850290a002138241740802b0fc8f1f9003f2007e400fc801f7863ef007de00fb811f6823ed007d808fb001f5823e7107c818f8041e6a63cc0479800f2c11e5803c90877478ed061da003b40076800ed001da003ab2475600e4991c9003910471e10e3421c4883880471000e200,0x24e80493289240924022468648c049160922c0245804812890201204024080480048fa191f4023d0647a008f2091e4023c80479008f2011d4423a80475008ea011d4023906472008e4011c8023900472008dc211b802370046c088d8011ac122da04580c8ae09158122b00456008aa09128b22404448008900111c1223804460488c0111412200a4400087a190f4021e0243b04876010ec0,0x277064ee009da093b40276804ec049d80138c9270064df049bc09378026f004d6209aa09354026a804d4049a80134c1267884cf00998193300265824cb009960132c0265804c71098e0131c0263804c700988192d4f25a804b50096a012d40258884b100962012c01258004b000956292ac0255024aa00952092983253004a50494a0128c2250844a1009420127c224f8049f0093e012742,0x2be005790caf2015cc62b98057204ae4015bc32b78056e04ad031578a2ad0855418aa80154432a58c54b00a940952802a50054124a82014f0529e0053c00a74114e4129c8053900a72014e4029c8052f28a5e014b812970052e00a52294a402948051a3ca3401468028c8251900a3009460028c0051704a2c0942cb2838850700a0c0941802808a501009fa213c4c278804f1009e2013c40,0x3148062900c4e1189c03138062700c4e01874a30e8061a0cc3209860130b8261214c240184803078660f00c1e0183c03078060c0cc180182c13058060b00c160182c03050260a00c120982403048060804c10017e4f2fc805f900bf2017d832f2a25cf58b8a5171012e1825c300b84096d0e2da005b304b6601694e2d00a5a000b400166862cd0059a00b128961c22c10a58200b04015f06,0x349906900cd2001a4003470468a10d1011a2003440068410d08019f8633f0067d04cfa019f0133e0067c00cf8019f0033e0067c00cf8019c4b3388067100ce2019c013380067000ce0019c003341066800cd0019a003328666500cca0199403328066500cc41994123268664b08c960192c03248464708c8a118fc631e8463d00c7a018e4431c8063120c60098b823168262b08c52118a40,0x37d806fb00df601bec0379906e148dc201b840370806e100dba21b74036e806dd00db221b64036c806d900db201b50536a006d400da801b500368866d100da009b400368006d000d9e09b3c0362166c400d8801b100362006c10cd8201b001360006bd0cd7611aec035c846b708d6e01adc035b806b700d6e01ad0335a006b400d6801ac8234f2869d04d3809a6c134d8069b00d3601a6c0,0x3bc0077800ed279d8c63b18076300ebe21d6463aa8875500eaa01d5403a70e74e00e9031d2003a40074800e8431d0803a10074200e8401d0413a08074100e8201d00139f0473620e4891c9003920072400e4801c8433908072004e4001c80038f8271f00e2c49c4c33898071300e2211c4403888070f08e1231c1c23838070700e0621c0c037f0a6fe00dfa09bf4037e026fc00df801bec1,0x408888110102202024840288803090060200c03fd907ef30fce41f9c03f3807e700fce01f6cc3ed027d514faa01f5403e9847d204fa209f4403e8807d100f9a21ef503dc887aa3cf5209ea013d3827a700f4e01e9c03d3807a700f3a51e7403ce8079d00f1e71e3c03c78078f00f1a11e3403c60278c00f1609e2813c48277d30efa01df403be8077b08ef601de813bc8277900ef009de00,0x45e088b031160022c00458008b001160022a47454808a901152022a40454808a60d14a0a28c24518089a25102ca1f8343e8287b090f6021ec04379886f010dc0a1b804370086e010ce3a19c043302866010cc02190243200864010c412184143002860010c002178242d8685b010b60216c042d80856150ac02154142a80854050a8021500429048404904cd2070a40e008151d02a020540,0x499009320125c224b024960092c012406247c148f0291e0123c02458848a829150122a02454048a029140122802420c483829040d2060a40c048180901092000a3fc147f028fe011fc023f8047f008f8191f0023dc14741e8e8011d0023943472028e2091c40237c346e848da0d1b402368046d008da011aa2a3501468868d00519e0a3342466028c71518c0a3141461848c2051820a3001,0x4e2029c30537a326e834dd009ba013720a6e404dc029b80136e0a6dc04db029b01935e0a6b814d48a9a80534c1269024d0869a00533c1267414cd84999093300a64084c70498d053161262034c3829860530a0a60054c00097f052d2b259834b300965052c22257834af0095d052ba0256444ac02957052ae0255c04aa0694a292940252804a3869470128e0251c049c9c9321d264024c80,0x53a80a70154e0029c0053782a603d4ba1a970152c86a58054ae0a94c45260ea481148e0a918152204a430548212900151f04a3d05476128d0751808a2c114560a8a8151308a1f1d43c0a878050f00a1d0543a02864450a88a15014280a83c550606a081140c12810250200a04014021a8040500029f7253e42a7ac74f4069e7053ce0279c04f2849d7393aa1274054e6869cc05394127145,0x58a82b140562022bf1457d04af9055ee12bc0757704add455b41ab68056d00ad9055b202b60156c00ad7055ae02b5815680cace0959a0ab3015638aac40d58802b08255f08abc095760aae8155c82ab1215600aab8254d28a990553202a64054c02a980153002a5c154b80a911951e12a34254680a8d0151612a10754200a840150412a08054100a7a214f20a9e4053c80a79014ec1a9d41,0x5df00bbe0177c02ef025dc08bb80177002ed435da02bb40176802ecc15d806bb00175e0aeb035d600bab0575602e9c45d380ba70174e02e9c05d206ba40174802e8435cb94b7c6d6f21add835b78eb6f016de02db425b506b670d6a89ad5005a904b520168482d0025a000b400167c12cf0259d04b38096623acc0159800b243164802c90059104b220164402c64958c80b190163202c583,0x61000c191d8300b060060b82c160582c03044560880c11018200b040060800c0d0d7f88aff005fe00bfc017f802fe045fc00bf7057ee02fdc05fb80bf6057e032fc005f782bef017de02fbc05f702be8197d002f9c15f380be2157c20af8405f080bdf097bc0af7805ed86bda057b20af6405ec80bd60d7926af2405e402bc80179002f2005e400bc8017862af0c05e180bc00d77e0aef81,0x65b00cb30d9409b27c164f80c9f0192273244064880c8f0991a1323406438cc860590c031f0a63e00c7b058f6031d4663a80c75018e80b1d0063a00c5f558bc0b178062d86c5a0589a6b12c262580c4b018940b128062482c49018900b10c562180c430188603108162082c41018800b10006191cc3105862030c4061802c3001860030bc16150ac29058500b0a0061382c2119842030801,0x69482d2805a4e0b484669002d1f05a3233464068c80d1901a282b448268900d1201a220b444068802d1001a1e0b428568482d0805a0e0b408568100d0201a04033fc367f02cfc099f8033ec167d80cfb019f6033e8167a0ccf4019e4133c8067900cf2019e20b3a8767482ce7099ce0339c067380ce3119c60338c067180ce3019bc2b374166d84cda059b0132fd965e06cb61996c032d80,0x6ec00dcf25b9a1372056e400dc50db861370c06e180dc109b820370016d724dab0db521369836d00cda001b400368006cf82d9f01b3e0367c06cf80d9f01b227364406c880d9101b220364406c880d9101b124361c26c284d8309afa335f406be02d7b05af6035ec06bd02d7a01ae4435c806b900d6f0dade035bc06b702d6915a9ae351096a182d3f11a7c0b4f8069e82d3d01a56934a81,0x75900eb105d582ba6d174d80e9909d3203a640744a0e8805d10039d1473a00e7401ce8039d0073808e6a19cd01399c173284e6501caa83938772196e3f11c7a138e8371796e2d09c541b884971002e1d0dc380b86c170c84e1805c2c13854170984e0d19c161382c070580e0a05c1013818270300e0505c061380c06f922df201be20b7bc26f780def01bda1378ca6ef88dda15bb0137600,0x79680f2d01e541bca8079482f2901e5203c88779100f2105e4203c84079080f1825e3003c60078c00f1801e2823c50078a00f1401e2803c5007878af0f01e1c0bbd5977a80ef309de603bac87730aee601dcc03b98077300ee211dbe1bb7c076b90ed701dac0bb40676782ece05d9c03b34176680ecd01d9613b2c076580ec129d8203b04076080ec005d8003b00076000eb52dd6a03ac83,0x7e702fbf3df7e03efc07df80fbf01f7623eec07dd80fbb01f7603eec07da8cf9875f3003e5827cb00f8e21f1423e2807c386f8701f081be0c17c180f8301f0603e0817c100f8201ef053de007bc00f7801eea1bdd407ba80f7111ec673d7857ae04f5811eb003d6007ac00f4649e8c03d0c37a180f3f11e7e03cf8179f00f3e01e7a0bcf4079e80f3719e6c0bcd8079a82f3501e6a03cb48,0x82983053020a40c128881e1d0371606a140c448188102c16058040a4381481029020520409c2813810270204e04074a80e8101d020380c03108060100b060101c01c180381006060061c008180100ffc19ff803ff007fe00ffa09ff403fe807fc82ff901ff203fe017fb04ff409fc493f8417f080fe005fbe0bf7c07ef80fd625faa0bf5407ea02fd401fa023f4007e800fd001fa003f3c1,0x87c830f9021f2043e018749f0e8061d0043a00873050e40a1c804390086c190d7061aa143501869050d1061a2043401867830c236146fc280384b93093121240c23848458708b021140c210684201083061060420c08418108302106041e8983d01075160ea041d4083a03074020e60c1ac88358106b020d6041a0383401063160c60418c083103062020c20c164882c81054160a8041500,0x8c28118406308045d8e8ba05174022e8045cc18b981172062e4045c808b88316b1a2d40c5a418b481168062c43458808b083161022b82c56c18ad8115b022b60456038ab83157022a81c55008aa011530628c6c4bd78978112f0225234494489203124022421c48408908111b1a2340c468088d0111a022167c42818850110a022101441c18820710306202144040880810fb1a1f40c3e80,0x913812260644c04898090e1521c024360c86c090d032170e4107c81438ff0f1fe023fc047f808fd871e84e3ce0c79c08ec9d1d9023b20475c28eb811d7023aa1474c28e9031ca223920c72408e0131c00237e0c6fc08dd0b1ba02374046e418dc811b80634e8c69818d3011a30e3440c650e8c887191023220464018c80118f0631e0463818c70118d0630e3461c08c3811870230c0c6141,0x954812a90254634a8c0951812a30254604a8c094e8d29d0253a04a6c2948952910251e14a3c09448d2851250a04a1409428128502502249f8393f012781a4f0049e0093b83277024da549b409368126d024da049b40936812632a4c604988193101261064bc1c93cf9278124d0a49a0491c69208d241024820490409208123d124741c8e8091a0d23402468048c43918812272a44e0489c0,0x99d1733a026720cce409998d3330266604ccc0999033320263e9cc7c098f8131f0263e04c60798c013180263004c60098a8730c2661804c30098487309026100cc200984013080260e0cbfc897f812fe065fc04be0697b832f7025ee04bd4297a032f4025e024bb82976052eb065d40cba41974812e21e5b834b40c95c312b70656624ac03958012b00255c14ab41956812a91255204aa40,0x9fc813f8067f004facd9f5813e51a7ca04f9409f2813e20e7c404f7849ee833dd027a45cf4809e8833d1027a204f14c9e2813c5027880cf1009e1833c20678404ed0e9da013b4027621cec409d8813b10276204ea879caab3940672804e3869c7013842a70804e0c19c181383026fa34df409b42b367066ce04d9c09b303366026aa8cd5409aa813511269a24d1879a2833450268a04d140,0xa56054a22a944052490a490148f0e91c0d2341a46034851e906152081a410147e128fa0d1f01a3d8347a068e63d1cc0a398146f128de051bc0a378146f028d81d1b00a360146a0a8d4051a80a35014680a8ce0d1981a2b9f4358a8680d0c82a190142c1a858050b00a158342322846050881a110141d1683a050701a0a11413068240d0480a090140d168141cff4d9fe813fc067f804fe43,0xaa28d54502a841d4f06a989753102a62054b05a960152c02a58054b00a8e2151b06a340d4584a8b015140aa28054500a878b50f02a1e054303a86014fd3e9fa053f40a7e814f8169ee0d3dc0a7b814eb329ca353901a72014e4029c60d38c0a70854de0e9b61d3291a65014ca02994053202a5c9f4b9029700d2d43a5a034b402968052cc1a59814b2069620d2c40a58814b1029600d2b82,0xb190b62242c16bd8281b050160a02bf67d7c4aaf7855ee06bd4257a80af4835e806bc62d7785aed875d80ebb0057582aeb015d40aba41573c3ae50b5b556b680d6d00ad70d5ad06b5a056b40ad6815ad02b3a856701ace0159c02b38056586aca8359502b241d6480ac88359102b200d6286ab4455650eabe3557c0aaf815591aab2055583aab015501aaa00553c1aa78154c0ea980552c1,0xb90097123addf1dbbc0b740f6e802dd005b904b72016e402db845b604b6b056d602dac05b388b63116b936d7205ae01b5c016b50ed6a05ad01b5a016a736d4e05a9c0b53816a702d3275a640b4b0769602d2c05a4c3b3d3367906cf2059e40b3a0b67402cd4559a80b348366902cd2059905b320165052ca0059400b248f64902c92059240b230763d26c7a058dc6b1b8163702c6e058dc0,0x17dc0efb60df34ebdca97b902f6635ecc0bd68d7a816f4825e58ebbeb377b0aef605dec0bb61f7612eeba25d6c2bad8175b02eb01dd408ba80174f06e9c0dd1c7ba20774402e8805cf86b9f0173e02e761dcec0b9d8173616e6c05cc45b980373002e6005cb82b960572b06e5215c905] : Array Nat).getD (j / 64) 0) 19 (j % 64)
def ld2186 (j : Nat) : Nat := unpack ((#[0x231920108c5001406c0060121e79280eb3d3c741e8a38ef441bc6278d2b10c67987e32ac3917f61c0bd24fc5c92662cc92c14432509a19084ccc7e252636126319892189c460c4022434f0f21a70770d0c3a867e1d03370de1998698c9c29064c14431508018a001009a8aa4a34452509fc7a7cf6bd2e769e8b378f4498e627cbd312e465887206c3f8da61cc4530e21c92970a693f834499beda4b1ea0c9eef464b731321b8c18fdb8cc6ed76633648313b019885584c408083262d50210f400d800403c00007f,0x2c1a10140cdc09062800c02a0227a200a0c9006d2800260180121920088c9004003001e01801b62700c0ca803803001a00c00c00600c190802c01802c34800f31a005010002406801e94200c18f004010803066c01493500919a0040ca8051e88026c4301261c008a4b0040c8401c63600d19b0058ca801c08404125001f7a780f3d1007587003894e01a4a100c8d0805c66c02a04e00600c0023d101fe4a00fcf4f07d7a283cbd101dd89e0e6c4307061c0339928190c840c463606031282f188015c69c0aa325,0x4a49a026b10412526c05e340010014025250003c05009494004b627024a5380b869c01c0280477a202330e00e926c05a64204049a01f0ca010925808092c03e49602230e010cc6c08263403f31401e80700ed25807462002518a00680780e187006cc3802a19a01a31040a466c01401e00900e00400700c9e8806293503049601798d40b8c5605a62000700f0150d000a9280056c4e0291a7013bd1009987004a6360547a2029b10c14987209cc3804c4a182424dc11525807863e03931b01b98a80d4c40066343,0x6b4a002218c01a4650086318042312036b0e010463008062406b61c01f8c600f86480d2c3803d00c037bd101b8c840d864006a31a01e0c901a003807662403a31203330e019525807231801901501c189018de8806e3180617a201b24c017de8806a62405a4a402ca5201698700b292c01601502eb0e017126e0b692c05832400a80a8159e880a2f4404761c013988005066c09a94104b49a81a0d040c468005633501301501da5001400380a2f4404661c02224f80e126c06c92c030321013188004866c09e025,0x9f7a284e3d1026d89e134c4309761c04a24b0234c9411264208731b0108c9821409c10602608100683e49401c9e880a86300201a103c31341d98820a632401f01b0332530148c600a293c050312027a4c01ec0380f92500717a2037a52818d2840c293105f49602e9938158c6209c63002231000f0d0801063c0f40250756200268c901e1e9a0e8c4204c19200e00d01d589809632401b01a0250c901d58980923240767ad03a31681706b409032401a01a023a4f01192780e52500717a2032a50816cc9c08a630,0x2900c0563d682a86b405002402731801318c00946301512500a77a205319080906481a52500d17a78683d14335e88196c4f0c762186230e02f4c941746420b831b05b18802d069e15a34e0a91a18528c5008c04814725009e92804cbd1025987011894c09e92804c3d1025587012694a0884a101118c821869c10833208218c84e80942664a0130f4408b4a104b4940255e8811494208f4a0048b0e023d870126f440923210481900238c68118c3808b4960451880221e8810cc380847a20413d102864a0140f4f,0xc96260258090128048192c4c0490120653d683218b415e35a04801202398f0118c7818d2500c57a205da5082b8c9c08a3300bf4a00220cc010c0300843240c161c020806010064817ec3803f00c061bd10308c841806400be31a01e00900ec6480743240bc61c05da4b029862807201803819205cbd100dc03006c6300b77a201a8c902ac6800680240b57a68550d080cc04806432403100c0180c900bc03005c01802d192059c9402c9882162c380b04a0857a4dc2b92580580180ab1a601580900a8030156c4c,0xf331002b80683c5e881e0c380ef49606c0c983b6ab81d865a0eb1ad074c9403886b01c034c0e27a68703d6839eab81cd25b0e5928072253838ccb41c235a0df1a706b8d603546980ac33c0d77a686abd68376ab81b925b0db92806d2538364cb41b064e0d61ad06a0d3815406019f2500c67a20541880150660198c4d0ca62085a8d342c869815834105301205e25301486600a263c04f318067c940315e8818694a0b94a105ba4b02c4c9c14e62004e198067009432588009a0240cc7a686431082c0698098024,0x11c61c08d3d1048de8a244f4412162188fb0e047525816c62605e19308d810846406c2289481147a208bbd1045987022a92c1133240760cf838c6641b232610d7a2081b0e03d925821e01810d92808130e03f52921ea92c05d1930860064425ea80b801a1074a6082806040e4a0204c380fc4a487a24b016c64c20201910000682d0cc01646601faf440fc61c02c00903e8c981f064c0f692807ab0e03d125822325011062588730e442d87021494b10849b88324cc41125a1fe92c0fe32587d99243e4c661ee627,0x1131a685e8c982346280ce02613e61c09ba4b02f0c4c1186200661930a10d2050009027831813b00e09f30e04d925817662608b3100328c984f407a27400d13761c09b24b0228c40286c3814149b89fa4b44e52582706271353100720c9c36863617431a08918a03200684b987025692c0b9313044188018c64c26203d12e7a2095bd104c9e8a260f4412f4a1896a4b04b0c7e2546200b818d0438c501880342512501273270308cf04964a00c003011c1a60903d1047987016e93205f31908d0d08481e8823cf44,0x933100378cc853cc982b864014e31a0b13d1056d2842a89401476200b03d105692842a494014649a0af3d1057587029e94115c49a8ada4b0568c4018431a09218a03700685558702a692c0c131304898801b464c2aac3815361c0ac30e455d8702ac9371544960a9188030063412031406c00d0a83d1053d88429c94214961c0a3a4b02fcc4c11e62006b1930a4b0e051d870298c3914b61c0a524dc52125828c6200be18d0470c501a80342caf451647a20b1b10c5858702be92c1593210a89900534c6c28a634,0xc431904b98801c066431c03f18a0128c000343e86982fd55c17d7a20be25685ed2842586420f91ad0bb25605d12982ecf4d0f81a60ba3d685e6ab82f125b1779280baa5685cd29c27064e0f71ad0b749405a5e8812c92c1376260b749405a1e882c0c4a12b62108f30e03d529c12a92c16d0188b4c9405a1e8826cc420f44a70b8c9405c1e9e2def4516c7a20b5b13c5a98862cec3815f4a509aa5084a926c23a92c11532787999383bcc8612862015d4a60a62500589e882c0c381504a10a5a500450c9a186632,0x1999280cc3d10414c9c32e04219daae0ce494066deb4334f4e13f4a7096a500410cb432c0241919280b4bd1031927c13292c07231f0c68cc462463227cc4c1919280b43d10589894240c381024a7062a4f82612580e263e18c1988c40c6464006231b25018c7a2080a53862c08430e3281861940c298c0610c6030ac3818449609e18a860c62830ef4418661c09d98d86086483132501887a209d2508400c9c30201c1949280c9bd3c649e8a31ef4417d61f8b3b0e058529427294211f49608b193c3fcc9c1e0643,0x16b4960e019586f4ca819632609b18a03b80986a8ca83523481b231a0d8a5006dc630360c4c1b60080d7b13032864c36a0560760130d419206c86303620100c91930d801281d404c35ec4c0c819303a00986b067835864c1aa9280d4bd3c6a1e882846421a71a70ddd5706ea4b43732501b87ad8da3d686cde8835cc5a19a61c0b524b058ccac35a64e14132109798d8484c4021035a1ab1a50d30d2031c64c1343140730130838d3068a4a034234e1a4aae0d1b1686818b020c35a19f19a0cc8cc04b9898330330,0x10e32d0789934340c6413e62007d1990e880906464a02dcf440cf49f04f24b01f0c7c3963311cb9280c83d105b587021894e0ce49904ea4b01e8c6439404211c0040e7c940705e9e338f4518f7a20bbb0fc5b18702c894a1304a109424fc49526624492c11732788599383a4c861ca63f0db31986698c828cc421386200791990e700fc7340663980271c90128e4006c6c8c503629341c518c0d8310071002035ec400cc1930e181581e004c37e9541bf7a20df190871aab8374f591c27a68e0bd106b9884336c38,0x1cf9280ddbd3c691e9633af451947a20bf312c5e587e2e2c380ed32587398fc374c661a46320a131003f8cc87952c03c86601e31b00f018d8751e883b63281db19a0e298d46dcc523b83351da1948e225046d926a3b23181c36268dab10477406c3b00101e6aae0e9bd107898b6374c591e162b8e131346e1886368c4119361c0bc24cc5c12583be6561de32a0730ccc37064e1a23260a018a0eb81581f804c3a43301d44aa0e9494043cc9c3ab55c1d392d0d9bd34649e882dec381654ab0a1a5304c928424692c,0x20561c0fc24b07c0054406f441ef01410049407fd8823fcc381ee0140fe19207b40503f52501f97a20fc31080e12803ecf4403731a0fa3d107b86783e52501f17a20f825087bcc9c3da6421eb7a210ac940851e9e426f4520f7a21033128811884404c382014a78fea5387ed2863ee92c06219a8fa8c647cc6283d802a1ea00916a4940b3de9e596f452c47a2159b128ac588455cc382a94a794aa538a2d28650692c27731f92d988095869e4a034324b19f8948cd492465647a31b23b18a90b0c507a40343ab251,0x2347a2119b1088c588045ec3822349610f18808b5e8845525022962091430e0874c4044b2502247a2111b1088824a043ef4421e62110ea53886de884340422187a211d49408e5e9e470f452357a211831288b9884458c3822b4a7913a53889928644492c22131f90e18807cc63443203121700690949407e98703e43361ff4a6102bd3084403842525020e7a5101bd107f989c3f2c380633208fb18947d0c403e23361eb18f10800f4828c8041034020c61c10530e082187041cf4420d621105b10082466840e034,0x26a62513431089998704ca94f2614a7130250c9712584ae64f25132189518d4870c404b4f4425949612c195495cc404a80482557a2129a4b0948c924a262024218d1268d3093529849f55c24e62d1260d6892a4a0488c582411ac05ca5307d8660488f4d2401a6120bd3490129849155c24792d9234940915e9c486c5a24232705c19008fc6b447c34e1f501204425308f24a010e640237928112b0e088125845294c22f7a611bc9408d1e9445af4422862711230e087d2583e862621b19e90c0c648d807a464c38,0x25d49611198807e064c5152502897a79443d14a19e88508c4227b49f92e24b0964c9e4a664312d31a91118807dc64c502f4c28032013f8d009e8c984f494c282aae13f3d589f5e884f8c5a27b61c13c99689e0c6c25834122118a139c94097d87044092c2634a6134bd309ce4a04e0f4a2677a2131313897987025694121f49613900f49b12804dcc3826c61c1383d109bd8844dac4026b31a134b0e097525843c6202677a2132494098d8824c4c3821d31012fc940979e884bac4227692813abd3c9d1e8a4e2f44,0x29a7a213224b08a8c404003262a632a1528d50a81e985452502a17a215030f8a7187053e94a2633101220c6c8a462853c04a1ff00d14e3d30a6a4a04c492c2283100ff0c98a640625512512a7928152313ca8d89653ac4129b61c94c30e0a5cc964f863326131014b0d2c93866648631b22718a0fe8068a4cca851c94c28e6260fe0090a52ab852525a2919281483d68a3de8851a95a28c32493018804bc66a44c3141fb00d143c94097d87044a92c1fa319142bd30a1e4a04bcc3812e4a091224b07e4c6450ac38,0x28131893798808cc62841a01a26e496119188083064c57cc392bd61c15e18cc9b4c4046231420b00d15d3d10ad98704d862020a18d15b30e0ae187256ec382b549613f8ccc9ac62841200e2c37a29613d10afd884576c4027e31f9351880ae466a56833423018a1030068a158704d292c22f3101028c98ac987050892c2683101228c6c8b862840801a26761c116a4b080cc64560f452af7a213ea4fc9992584586202021931472500ab6ab8524f592ac7a6955bd10a352845546552653101158c50804034542f4d,0x2d262b1492564ab129a53a94c2904a0944a4b0b44caa4ea62024718d91c8c50b400ac42801a29c6261675570b364b4586f562b27a61583d10a6d8b451ec4d28861c13a24b0954c9a2646412383101098c98b3004c50ef4427361c11ba4b0848c645923492c992814cbd389c987046c92c21031916400a8b2a4a0584f4a2af7a2155b13ca6189c50cc3827149612d193c4c0c8249463724631391e18848d4c4041e3262c701e963009cb14036580f4c2b832013824b0ae8c8256e6402343101070c98b05e88580c38,0x1f032097018d8b7cc400320412de00c96e8034b700105b4c382d949616c0098c4a4a0616f4a30a7a2184b13cc1d89c60ac383034a79022504c0526e60092d2f74960320d04bd464e5e23192ee18a16d80a8b5c0248072503f57a51fa3d10fbd89e7c6c4e3e161c1ea253cac52827929373bc4969d024b0e50c4e6f26203741a789a0d04dc066e6d632b35e1939a30c6ccf862a6263142d600d1674944b2a4a0528c4f28a61c141252c9d925849e64b24831391d188085464c544c5829f4a614f2530b4eab859af44,0x2e901517db0e0ba066c6112503044a097d24b0b9c05460d25020562097cb0e0198c825e86252f03101730cd8b6863c5c602830462617100a0b840506046482e00140fc3130b7c6685fc6402fd1a017fc940bf1e945f6f442fa62717cb0e0194c825e66252ef31016c8c78be007a5bc0342d800e17b00400ed28007494002532017a30e0bcd2580726402f218a16e80a8bc18705de92c2dc1951762500bacc805d40402e3320171a500b8467801a3402ed928174bd28ba1e885cec4e2e661c172a504b912585c464e,0x2f031318b8c64cc9898446c4c32e928196bd28cb1e88656c4e32a61c18fa4b0bbcc4c63a33d31618c99480f4ca0032648940325928191bd28c89e88642c4e32061c10f2504c7d25863833d31d61c18e24b0c6c06c62ec3831649618a80a8cf64a0672f4a3387a219bb13ccd589c666c383314a79172504cc126e65e92d327496193189cc78c405dc31a31a01e98c80dcc6005662800d3067a217fb0e0bb466c5d80402eb01418830e0c3c06c5fc6202ea00f17618d4bf4c4062294130e4a017e24b0c34680618040,0x3536269ab2558d3469817894c2f41981a9bd60d306b017694c2f31981a73134d3589869894d0a63261790c90d76ab86b32563589281abbd6cd55eb46a8f4435262d922b134d458701b464d0ba3261a81908d3cc6c68262034b1ad1a50d34d2468469033634718a178809023129811694c08a4a61a2bd10d1187068692c0893261a118c8d04c4c68004233f01b19a3d10cb987064a92c33b61c1921880cf128267494032d4961919880cb187064492c3369281992504cad258642620334928117b104ca987064092c,0x1374a099024b0e158984bac4c3804a01c0c940dfde946fcf4437d6271be30e04d928263e92c37b01e9c9c940e31e94716f4438a6279c43138e1987070894f2684a09c1a4dce0925a6f492c37532789a9904dc4c6e6d862b3623139a19884c78c406f0c383774961bb1954dd4c406e692c3723249b89880d406346def4436e4961b698c4db0c4069e31a3696261b41930d9c6986c234c3616261b55570d9a4ac6cb2503647ad1b1bd10d892581c864d3423101b00d68d7c6845ea02635c6261ad9930d6869869c358,0x3a331209d8d00ea64a074ef4a3a67a21d2b138e918702746413283101d10078eee4a076ef4a3b67a21dab13cec989c760c3837a4961bb993c4e4c826e66373513139a21884c9cc405ee3263ac01e9d5809cea803674200d39e6261ce9930e7069872e64c3976261cfd570e6e4ac7352503997ad1cc3d10e58cb472a6421381a69930c50e1de88702c383254961c8b0e0c90c4071cc383803101c92504e412806fe92c38f3209c69900c8cc406fcc383224961c4c940e152826fa92c3213101c3c9409a58826f8c38,0x1411a09980c50c0403478ec4c3c63261e0b130a15e98782c4c3c8aae1e2c958f124a0786f5a3c27a21e03168a1189877ec4238249609f9934db8c6a65e6203001931df0098ef4034762f4438161c19724b0bfcc6475e3493a918c9dcb0e0e00c405fc31a3a80069bfa4b0ee8c8277064032d31017e0c98e9c01a6fcc3832c49617d98c8e9863276925037d4961959880ecc6945f43263ae0189d28034ec64a06f8c3813e4a099524b0be4c647483193af9281d73d38ded87065292c2f83191d680a8ea0c80278634,0x33518a1f20128c1c034762f4438761c19a24b0c18c647c52503d76279593104f09872760c383984999c324b0de0c9e28664136f31b9b198ccd50c4e68a6213333101828c98f71eb07b6c4c3cd49a1eec940f71e887b6c3e3da4a51e0a4b0e14c406a631b33218a1ec8128c100347c155c3df7ab1e83164f7989a7b0c4c3d761c1e624d8f012587ac6553843101ea8d54d4863666231430300d1e91950f446a879a94c3cd4a61810090508c987a755c3d092d1e7c940f398b479895a3bf4961e59924e0cc40794349,0x3b83101fb8ccce7063671a31430d007200a504fed28078a92d3b74961cd989ce30c407f43413f61a01b30c9cd6463667231430b00d1e230e4ed987073493338b4961b298ccd60c4e67062030a1931f9d570f412b27bc94d3ce49a9daa4b0fc8caa7146203f11aa9ab8c6ccdc6287e005630900d1f30d50f7589a768c3838949619b1880c2064c7d86543eb1aa1ed3130d5864a7cd2503d94a09d9a4b0f940547dd2513ed9281f5253cfa52967b09413c34969d924b0fa0c967326273883101f38d2cd9064e6aa31b,0x55e928aac4941551e9ea98f4b5497a2a9dbd114d589ea54c4b51a621a88b0fd42d8729f2c384f2327a73992d384c869b663f4d731ba6698cd260c4a9286214893102160cd901463c5ac0421e901b0010078f89e887a6c433c861c9ddb0e0e7d26672692c36a3199ae989ccf4c406243264027a21e3a4b0e78c4a72462036919299e0c50c4403472292c33b3101880c98ffc01a800c393fe61c1fe98cce40c407f833335c18d99d0c50c3803477492c38f3101b40c98d6c63477292c38e3101fcb0e0fe0c6678c621,0x4227a220898f909589a82e64c2da1a62144941085e8883e94241d49620d1939040c7c81863140a3100f58d0902065400831e42700ca12bd3508a4a0842f4441c49620c9939058c845b234240719520fbd11075e88838c3841a61c20ca4b105527882893c41561c20a24b105d87082c92c41331e208c941041e8881e34e40e1a116c0109031e88814f444087a2203b0e10ae4a0854f4f4297a2a133d1109189e846c4342061c20f18d906cc4083034e4121a12068cc902c64a8123142d70210f500d901803c006012,0x441620a2019010fcc6c00e01044b9282253d3d125e88890c384474a7222a509110c8488463643e1a716e81090bc06c00c01c43c92821dbd110e987087294e4384a116e0d090b866c86433c018014a18003403065086064200b19a21b49410d5e885cac424344a721999390c4c8402e03542f006a17002121a4a29052504817a7a3e3d2d1ede8a8f0f44477627a3b310d1cd8708e494f46b4a7234a50d1692848ae92c4551a7a298d0d14466e83c33544c192a1e8c650dc6285b604242d01b0f600a8014024851250,0x45f49e22e0101185e888c0c3845f49622f1908b8406c86402a45c198234494119de9c8ccf4446562723230e118d2588c463e45d31e2290cad11463287031445b02117000d90c405403401245992822c3d10b7c68402c01045632a00a8041150c908883180190262218c600600688a494e44218c00b81011424a089ef4444e1a72268d08b780840283284464a02208d3004c0380243280111942200d0004003801e01c44662722198a90fc69c86002a00e00e006810003005088664200b01a0050040024020010010,0x2ed1a721b0d087c866c04031e485018a42009520c0228ce95846f4a723725311952808943192e702000f80492018808fe94047e1a023e81011918985cc34c47a92823a3d111b589c8b0c3841f320a2798c5124c4a8766204351a10f88cd807863c8f203143401a17281311d64a08e8f4446c627231b109120c4a8746202e41a100e8c787bc0505c60344719282383d1119d89a8dec4346e620a36b0e11b125888e31943918a17100d90cc0540380121ee01423519207c00983da0284614a42230c6406c0248c093c,0x49a7a2266494132de9e994f454c57a2261b13d2fd886978c384b14a525725092b126c92a92c4aa327a51993927cc8693662043d19b2058ca8bc40843ea03605501501180a126403c92cc3c40a49a01118d1259e8892f25049549820498a008465092125048c7a221e2508bc0c9892125048b7a221da5087d0c8487263443831a246494122de885de6424939282493d3d245e8a91ef4448e627a46b10d22987086e6362ee1a10f98cd91c18b091002448700823d49411d5e888d0c4e45961c22818c512cc4a878620,0x4a44a71798d0811466896ec404b531a2598cd12e587096ec384b561c259b0e12ede889749424b84a025b24d12d065096402803b1a001d0d012c187095e92c49c3102220ca80e40800703404ad7a201b80d1284c800680284ab7a6a5019080cc05006432844119501880700c065088032802f00e21f8ca00b803805a3284a9928254310529d87094c9414a549ba5224b10f865405801c4a132601580a00a8038942c4c02900e2513d69280cb405002802731a01318d009468093d25049d7a224e2508bc8684048328,0x4d6aae26ac941350cb49a664e44c1a02068ca13406385ea04e4ce00e264c9412f9e8893c92c44b32102a0cd131189a984c414ab326a541931288c828943360530142583130bd06980a433405132026400a131c0389932504bd7a225db1292b588492cc384a74a724ea4b1124c848186361f61a102b0cd813866893432a4c6018a60b100134050988f4d4c0621253193111c6680980284c16262230cd012c0500940284c162602480a1309eb4980c5a4a532d2228cd012005008e64004632025f49412f5e8895ec42,0x4eb7a225a0c912ccc609d2f444b2192278c9412c52609e064e4ee32627619013a86389d001c4e462425824c105cc500cc34c4e3624257a4c1058c500ca34c41531420a18a1391e889c6c3845419b2098c71399e889cac384e24a4257189114c66c82431c06402626f18a137a4a09c155c4df32d26e8c713700389b2c484ad49820f993018c6989b2f444da92826c24f12b0c4883c3400620202281931044c689a462844f32620818d1344c5099e32844e19a2078c7113466881c31c4d2928268bd10bd808499ef44,0x48c61c21124d8bfcc9c0e463650701ea830074be8680a069405023202808d00be4c989fd2504bd61ea45b0e108526c0e26364fb00e28449454164a0a08f4f5007a5a7fbd153f5e889ec94f4e54a1a5e24c522925884062a2f71a10380ca93f00969f403f4f562a20d18a01746500b801c4f462a20c98a016c6500b432805919427abd113d18708ac33605800e27c3d113dd8869ecc384f34aa22a8cd90606380ae01c4bb61e276a5313acc509d23284ba31225ca4c13bde889706244b7498276bd112d8c4896a630,0x4c031283a0079188668a3804c4613202301901178650a4125051f7a2286b0e147929c8d433645d19a18101087f006c8b802851c31e22d80a14a6ab8a5125a5279282933d69495e88a44c5a50c61c290a5294752909ee65b4bf312a4698811a466c8b433442318f28d81388100986020421fb01b0398079450c80a2f25051492828cd5714618b4a2cc5851531a2898cd14480688b294c1fa32622c25307e4c98a1ac481f81a6288557143e4a0a1cf5a50c7a722b9900c0069c3ee34050a01e28480713fa4a097cc3d,0x791952a1012d4fc07ea780274713201000d011c0c80a48c4046f19a291b101310c4a8dc33442518f18201007fc0680f001e46d3200ff0d014eaab8a732505287aca9c3d3d4dde9aa6cf4452262128730e130cc4a91c62047219b2358cd109063c60604220101b0fe80d01dc03ca6094052e3202960d014c9e88a60f4452e7a22963d114d24a0a66c4e53162629798d14b4668a5603452062a234190119c6688cc640524627291b131308c4a8ca33407600f28fb121190c8040a34c4c131283a807949189ca46c4c,0x5527a22a88d0940d2588fc32a4804a0a8124b14052588fa02a553620aa83101401870a9e64054e1a023e0cd953408060c65854baae2a54969495e9a9fef444e64a6a6524c52452588f66424293151828d3084c6840fa32a54801e2a380713fa4a0992c3d49061c23d25390a126c42464e07c31b2a280f551003a8f294c5410142a0007132126098e9304c661e213a4d14f8050a7a01c546928aa1c9414d9e9ea68f4b50f7a2a7ebd113e129e9e294b4da4a1a6aa4fd31526292e92d48f49623c1909098c5441e342,0x57701bab900cd5c004eac40195487a228530e1220c6ca8ef4450961c2438cd95564b2a8d2505397aca843d11218c84ac003055f008242a531570050a8b2505077a224225095124a0a0cf444833212a5c94550e4a0a52f4f5197a5a883d15415e889c094b4d649fa6624c524d25890464242b3151890d388546840fe32a55d025aad80fd568062ab20113081a62ab807155aab8aab25054a7a229431654e189ea6ec4d526620a8230e132cc4a92462048119b2150c78c2408460e04021401b03f00792006988fe334,0x57d1942be0ca15f5870af892c5807a22bfb0e15f8084af601c579aae2bc4940c6069cae83285747a22bb49415d409cae601c5719282b649415a1e88aca3423174a62b6494159de884309425641a12b4494159de8862c9425659282b23d10c54684adf25056e7a7ab6bd155ade88ad4c4f569621ab330e0c50c8442e63656301b300c9457f24a0bf0f4f5f27a5af7bd15795e88bc0c4f5d7625ae7310d71987eb82c395b061c2d5a52d69127eb3a93358c4962449898c4c68442c33658a027ac2012d604086af403f,0x566192adb012d6d007eb620255af9282d73d116b529cb589425a631a2d330e16aaab8b52f445a84ad2d3a508884684b4a32859f31a2cfbd1168eab8b452505a14ad2d02538c9869cb3c32859c0142c9c94163de8864a94e2204a12cd00a4c84c80b2ec40596320190253164e4a0b1cf4421f4a110e98d0878c98b1f25058e7a218fa50966e4a2b332505987a7acabd2d651e8ab24f44591627ac8310d63587063c64221c31b2c38d2d5fc67eb16f445899282c43d1161d870b0c04e5850212c1d571609e88632342,0x5d6aae2eac9697524a0ba6f5a5d27a22e83169709870b2092c48d3132e78d388b869866034222619b2b48065720680b972505c89282e6d5717318b4b94c585c919a2e380d089529844894c2233262e2d5717124a0b86f5a5c27a71979938888c80b800285b89282c7bd1123187c65c94e568318ad98cc56f80526566405bb32019525316e24a0b1cf4448b61f2b398c56c8662b6a0285b39282d93d10ca1284b7f2515bd9282de3d3d6e9e96b72f455b77a22d7312d6a587eb1ac3848a4991939909620696b0033f,0x33332611c190960869aada3255ee0142dc494164de88920c3e2374a72b618c57b0052bd20285ed928af5c941785e9ebbef4b5c47a2adbbd116bd896b44c3f59261c247a4c88d4c84b1634f5891a5abc0d0d5d867eae233356b192af5012d7a007ebce0335e6007915190174588066434022919a1141901792ab8bc72505d57acaf13d35785e88ba0c425c361c2c8a4b1238c4c66234222b19b1138cd15a8032bb66405d91a02eebd1176de88bb2f445df9282ef3139771898bb43345d801a2e8b1308bcc98ba2c4c,0x60400caf73d11701870b3892c5fa92caf6c94178deb2b7ef4459b61c30100717b24a0b7cf4459a61c2f8c9457ae4a0bacf4f5cd7a5ae2bd156f5e88b54c4b5a361faccb0e124d26467a64e23a3212c18d3d5e4686ade325600025aff80fd7f8066bfa01d3363262fdd5717ea4a0be0f445d562caf1313574d882b78c385984962fc9959248c4c66e3423351a011c8cd95b8032becf445974962dda4b1658c40beec415f56202dd30e1655258be83405f302019a25617c6ab8be125a5d27a6adcbd11651870922932,0x624194044193188a4a010e34061c31a30e3d11882ab8c3f25061e4ad30ea538d0869cc3632849649e30a98d1855e88c3355c61892830ba56985929c92a6303411a730a0ca0218650c24f4408500e308557183de88c1c65a340021306557182e4a0c1465a60932719f8138210c68c0f25008319404124d18164a0102628647aae323496d9164a2c8125063f7adb1f3d3d8ede88c70c386344ad315a55989d29cc4694a6214a130d24f984d26492863233e1a711d8d0828865410032861102d3068139820084c0c032,0x60f1ac04f250190c050c8955c63c92831cbd118dd8b4c66c5662262730fb12986187c92e93e23c32705198d8270c68c2435a60b1a73038cf981464ac8403164100684d8ca02686501329400984a031ed5718f24a0c6cc5a6296271a2193825cc6812c9400954a031d55718e64a0c6ac5a6286271a19938250c68c6ef4463661c31aa4b1838084c1403662f62631698d18c5e88c5ef4462d7a2319c9418c929cc6094c62e4a03160ca0230c9811664c08a3263153d118a5870c5092c0891a630480d989aab8c4a95a,0x49b3181a38d38294650ca635849a19e329bd3595eab8cad25b6559281a52539950c9cca435a6511a724c80c192de88c2a62064e012b25bd1193de8ac9af4464c621b2530e1850628d7355d6b6aae359c96daba4aed5b2516a89283533d6da89e9ed3ef4469e4adb4aa559a5129ed1494e6834a1309a4b1a04cb6ce465a66e327b321939970c84cb06204981981a301388f40841a602a0a40143280079924038c8955c63d92831d3d118998acc40c4a61961f05098d18406b4c1834e0a01943153160d14cb013e634,0x680aae33fc9419b1eb2cfcf4f67d7a6b3e3d119858b2cf6c4d679621b3c30e19d4c84ce66366173102518c90d2c08447e0360d600f05680719c0cb09443300ac0142508c902ac038ce0f584a019205500719c64cccde66649f1981a501602a4050ca201c0d500f336d5719b24b4cd725066a7ad334bd1198189acd0c4166761c33318d9858c40cca04e34902111f00d835003ccc755c662928330bd69981e9ccbec5a65e62732e9938d2009c93c93c0a831a24ea4f029cc689386240a61a632dd57196a4a0cb294e,0x6907ad347bd11a358b6d0cc4d68c61c33a9969974c6ccb26204ae19234581382e80986a004224201b32a0079a158b095a6300b91a6342bd359d0c98d1355c68892db43c941a19e9cd08c5a67332d33319392b064869e04e0b802033819312ac66016a02865300e34149659bcc9c9543300b401432900712a4c6016632867a620b3b99099d8c8095032434e0211a6810090406c1ae01e0b200e25398c02c4650ce86344a61921a6010890006816001c67a7ac2528c902bc0389486300ae19433bb1359d9898ce894c,0xca0142608cc0324050d48f584c019806400a1a964ccd46f666864ac33c9999980cb0cd064c65e32025f8cc09140b018e02864c00e25f2520318c8097a9480c532032598d1a86ab8d4125068c62733c256999d29c97863c3511a70620cd19286501b202869962625d98f1a5c6689743244b931834dbd112e064896e6306997a225b0c912cc660d2ef444b201234ec941a7129cd3494c6984a02588cc1a580501b40580d801433b9961a3989acec64c4b031805e0d31a39eb095e6300bb1a6349d571a4a4a0d22f5b,0x67e32d34119659f4cb0ce264d66a3262658cc0d5c09c6aa04c24702106e00a8344050cac01e6b27a6358a531ac0c98d5e04c68f62c334a561328c786a83580d019a3278ca132529019e6404c731826324f1aac038d5955c6a092834eb159a1d89cc30c3867c4ad331253996925898a63c2461a706d8cd8334668caa32a64d19435500c5aa404ad48f4c68e4a6342a5013106606a604c24402006600a1a9e4b2d46f4e68d4a73422501984cc8cf665865f3202618cc0d4809c4860400cb0143523d619e8cb0984330,0x6c8aae363c969b1a4a0d8af5a6c47a2361a4b1874c409a63266c20271af810837c03cd7cc3861c3102678cc9af9e88d80f456bf7a235ea4b186c62899c0266e1aaeb6fd571b7a4b6db32576d8928b6b4941b4d870da495b6d14a7b67a505869258d9265a6c13272668cc8d7809c1bc02a6bc00e33fa591ae8020d5955c6a1928349b169a2589cc32c3866d4ad331a53996d25899863c35d1ad1240d3837466c1a433465719535c0095adc0226ac04c6a77acb52bd35ad58c4d689626914a73482531a21284cd8664,0x6ec32d3731939b3cc62d0662662131026b8c98dac09cdc804212902012480d83a003cd9a9646e200836bd571b55e88c40c386c84ad26b18f8da86b41ce3366e0008b639991b30cb0d8a64c36402607300a9b75e98db894c6db32636d0131b112b06c63586c019436bd571b51e88da0c4d61f61c365a569354c7c1ca3366bf19435f18d1b56ab8da92506ca4ad361a538d8869cd7a3280e30140720161b424a06c20400e200f3675571b364a0d8ef596cc7a6b65bd11b29258c3c6204d41931b0010838403c1c001e,0x6863133864941a14c4ce1355c7087a6b83bd11bc9258e0c65668431309781004b8c98e0755c702928380bd69c01e9cdde95a6ea4a71b70d384b4680dfc9666fd4a00960131364c78df755c6fa92837ca569be129cdd064e4d81981b681384acc98ded55c6f592837a3d69bcde9cde4c5a6ed4ad373a538db069c2543406f07a2377a4b1bb8caadda6206eb7a237524b1ba4c92dd06316e7310372c941c5eab8e2d25b715928b88c941c3deb4e1af4e70b7a2385316dc158b4e08c4f6ff61c37e252dbdd27ade292c,0x71e62cb91b135c89870e4292c62531026f8c9893006c1d601e71faae38f3d69c758b4e36c3871a4963120c5137004ce5f55d72daae3963d6dca9e88e50c387274adb93253588d258e4065a71c32126d8cc892c0841d402a71900e38a5571c0de88df6c496f661c344a4c9c218b0d1062670e92c375a560dbc6b026434c714aae3884969c324a0e0ef5a7027a237d3125bd5870de095a6d049eb43a4c98892589b46326e51a70980d309286841d232a713024b890095c41e88e02c386f44963873d11c01870de692c,0xef19539e30e1ced258e7465573931039bb0e1cd927ae6a92c73431eb999881a2c634ef355c77792d3bac941dcdeb6ed6f5a7677a23b2316dc3589aec6c4b760621baeb0e5d41870e9e94b7494a4ba224cdcf5258e7065a72631eb7318d9b44c66d2862768a313313988138464ce6404e1340261b8010894006c1dc01e7244b23980041cae4a0e52f4462661c38fa539380c7c49e34e0ed19b3970045c78cc8e4665871d3201270101caeab8e4495a71b194394d571c852b4e343280ec01412680d1c96ab8e49250,0x13f1ac1298d01d7c0a8ebc02475b62a3ad01504f8c9827833475331209d8d004e8c98ea402875caae3acc969d624a0eaef5a7567a23a63125cf9870e7695a68c499314a4b1394c64e6a34e1391a61b98d083c0654eaa049754012ba88065cd00b09c863c4e331e3a75571d364a0e98f4474b4ad3a52509ba4c849c43303720271290109d1d2b0e8ef587489333a32599d1529827005813732609b1931d0eab8e8525a7419283a03d69cfde88de6c4d73e61c39ca569b9d26cc5092c7331a709a8d30dc46844a2336,0x78b3213c1990139c664ef601c76a9283ae3d11d398aae86c386934993b4bd11d6d870ed0f4475961c3bc2551d09258c832507587a23a0b0e1a49264eec042762620bba1981a44c4cee2f607704b03b95571dbd8b6edcc57765626babb0e1db52aee909337404963b61959a40c4ced2c5476aaae3b449699064a0e1cf4d7567a23a6b125cfd870e7895a6eb4a1347a4c98a92589cc6327371a70a18d309546841e232a68e3133b34981d95eb0d1a62673602c0a10131d89eccec265414102612a0d01c01eb0dd4940,0x79a620bccb0e1e61258d386266323102780c99e4de88f22c3869b499318a4b13bcc64f26f447917a23cb3d15e55e88f28c4379261c3c824b1a68c4cc606204ee1933c74941e35e9cf18c4e7877a23c2b0e1a65264c5e92c4ed3193c3bd11e15e88f14f457897a23c4310de19870f0892c69831331718813b064cefef4477d61c34b98c98b4c409d233277f7a23bebd11e09e8af02f44780621bbf30e1df1258d2c32662c18a2740099e9e4a2f4d2507a57a7bd1bd11e7d870f3a959695499315a4b1e5cc9cf1e64c,0x7777acbeb3d5df51e9efa2f457cc7a2387b165f2d8aef90c4f7c6621be230fdf05872f74c387b94abbd92555ec127ef5c9337a94963ce9925ce0c84e4e63f6ec31b36918cda78c4ec686204f21931ba010895806c22401e0f200e3cda561e29298f043287a49283d13d11e798b2d3ac3e63361c3c72539e252989e263e7811943c69961e68c98f1864078000e3bf98d1e924a0f3294e7924a63bf0ca1e15898efa6347a119a3d0bd11e8a4a0f3094e7904a63c22501df0650f4002879e9283ce4941e6de88f1ac4d,0x6ef4a012c8d00410650f860607c201208198d0408c682006287c0aae3dfc941d65eb2f7cf447b562abd530e1ced284c6c92c4f63191bb8d084586541fe3287bd02abde0095eec0321fc01c4f531e07e8ca13d0c781f83287b8aae3dbc96deda4a0f6af447b44a73d9a509ce8c9cddc6424f31981bb01389600841f601c0fa00e3d8a5603e40381f001c7af4ac07b80703d8c681ea6340f431a3d6d571eb24a0e84f597ab7a237a3165ea9870e729426ed49b31aa4b0dd46844ae3361151950798ca1f62ab8faf250,0x80f627c02312dfed886fe2c3f7ec61cbee30e1ea529ef3e94b73d4a1b9424fdbc526eda6933638496ac624b0de46844b63361661953e84941f01e88f5ac381111943ed0139f64084f9f2507bf7a23dc3155eb187022001c7ca626bdba555f54cc0ed126473c4a61bc0d30438650fa60607d201208698d1f42ab8f9f2507107acbdf3d11ed98aaf56c3879e4a4b7825098dd2589f063225a1a108b8ca842c650f9c0557cd0128850071f29e9af9266010900e3e3c9813dc64c21001c10700e3e2b160418038e02f64,0x7ff7a23feb169fb5870de694d5904963fe0d389a069870634226019b0b50ca9fd9880fe63407f89283fb4941fce4a0ff555c7f962d3fbb161fd5268fe83347f201a12fa5309792984ba64c7f0aae3f7c941fb9eb4fdaf4e38232712e1901fac050fc325058f7a21c0a5385a5284fd202937d3203f33101f94c80fc834037c4a63f0c941639e882d09427de0143f54945fa24a0fcef4f7e37a5bf13d15f81e88f54c4f73e621ac6b0e0de8c842ce6367df025bee80fe0ca4a305b25082a7a7c10bd2e079e8b028f44,0x81d0143f0c94164de884e694e16e4a140d80a606005102c02881c928c0d4942041e9f01cf4b7ef7a2bf03d11ead89ef44c4b6f5621b6a30fd8e5872b24c382713210b618da06409702e03f8150199321901ff988070a34026319a131190204eab90252508027acc08bd36041e88ffac427ee61c37a2565bc926ab2292c3841a11328cd89846682d632a80a6204041902018681018f4480a7a24043d12019e8901d25080d627405b13202526900e33480501a3ff31309a4c98ffcc4c803aae401496a0064a1000f5a,0x59b61c419807206e4a0fd2f4459a61c410494606a4a1006f4f7fa7a5bf83d15fa1e88e86c4f729625b7b310db5587ec74c3959961c1c999389d8c842e2636831025c1800fe0bc06705c01d38932641655720ae4a103ef4480262cc08b136001882fcec387424acba025056612587143423881a013a8cd85c0655050f44597496412bd11f99258fca92c5963103f224b20a588304ec407e361c4132506091280b2a92c8231a04110100e1d2b104155c81f92d3ffbd35f89e88e7ec4d59461c1c319309d0c842de636,0x84c4a64259932128099078c583981ac41b8cd211eab9084c5a83949aad124b20d86682ee32a7473209cb81005d803d08b55c84492841fbd6610de9b084f447af326ba3190d684c4072c04217500f0ba007a102ab907f25a83e92841ebd6a0f1e88e8a6415a031041d8138e540842e601e8399282cf98820dde8b06cf4459e18a428d57613eab909d25b84992bc24494611a4a108295a83a4a73d7196dd10c9f07062959d3101ca013a0d40502e401e81d7a23f5b0e167125905725981c9284093d65fa9e88f58c59,0x27b1a642b0cd219aab90c2c5a85849aad4a4b21546682fa32a27a01a432557218e4a10bcc59862626c30b0e1ec4c9adfc6375a831013c80d85f003d0bf55c85e7ad42ebd121718b50b6c386fd31aad398821680844f003617b00f42c3d11698c410acc3985561c2d28c521c2abb0dd55c86d7adc343d5e19de8b0caf448604ad42ca509ec0cb6df8643857314ad218809dc0850a802817a00f422319214802108f55c84062d2d1a4b0e7c6b42f232a850008c1fa59210d2b107a94c7483269cc81305e003d09af4c,0x4f93191d00d085fc65515e04b8a901fc5300ce27c04f11601987f62c44149421ed89d0ea9355af49643d25621f92990f09408867b2442a5021dd89910525087d62743a24d56b925910125087f7a243d31361f98830fac385ad31043dc9421e9e9d0f2f4487862743bb0e16b0c410eb2508747a2444c9462224a110ef4f8847a5c41bd16205e890f894e8764a143998a56acc410c6c64871008433494217d89cb5492c2821a70bf0caa1bc0230bc9648624ac42e25009f00810d8f5886b4a043519021a40810b6c4c,0x8a000e44f00a22564a0b66c383a94a70c4a4da24c66d1380293a532044ca502260c8074894c8959282d930e062126d12433689161e0c398a224187830c62818531a0c218d060cc51122f4489061c3a9a4da23cc407463361821944470c7a24e4a1124f4488d4983a91908e8868430231c89d928c4dc942269e9f12ef4b8967a2c4a3d11eed29eea29435b14961d09908600c5511802a8d5928c674942321e9f186f4b8be7a2c5a3d122058970cac3f7dc61c3dd253de8d296ea094372a49fb4fa4cd8ed25ab6092c,0x4ff49f1d81930648c6d12c3258c001f45f803a2f4050fc32505b87a227f312864528512a6318bb014c5b80a22f24a31752508827a5bf03d11ef989ef48c4b6a061fb1e30e56dd8709fa93e18f31b4590d2e29c67f148333894192c5c812e2e007f16c0338b5007c59c9662ca4a0fbef445b661c27e24fa2c409d1600367de61c2daa4b13ecc6515d55c8ad92d3eebd116d18709f493e18e31b456016a2ac06d15401c8a8aae453c940eacc9d1423288a17a2452d5722924a0f78c5a7546271d5193a28c0b514404e,0x50649f44e0c963446331852518ba9284333d2dfa1e88eb8c4f72b625b50b0fd8f5872b7ac3850549f1dd9938650c6d15c34b8a819fc528cce26c64b1a804b8d301fc6900ce34003b19e00f3b43261d98d02336ab91992508c17a2465b155f9d870eb29597574a0ade24b2328caca086323b51a11d90d0064c6551920558b3024c5680f626803318cf447e6496281989a264032fca92c5bb3102808c9a26001afc6c388c74a0c62a5016e9258a006328c41a044b8064ec52b118555c8c192d3f13d11d5989ab72c38,0x8bf928473bd6a399e891cac497ed61c3802535709258a186328e41a71420d30efc68433432a8e2aae470c940ef869d1bf55c8de9283e12569d7929c77a34e8dd02d46e013a3feabb1f755c8f992dc7ac95e3ce4a31e12508eb7ad471bd3a20d8af0cec4b7ec61c3e0a56dd7529edfe9415c149628598c8ef069c50634019519547000ca36c04ca1493c8bd7a23f5b0e1701258a1263289e00cc6c00363324b31792507ea7a23dfb1656fd870a1093e89d192c6c80fa35c0391ac00e50762445dc941fa5e88b7cc38,0x51119348200d067803d20400c8ef93248080724000191fc3188f2aae4754969fc1e88e06c4d5c561c28824f8f20cb451464c19d31b4710cfa37c6651fa01d8fc006c743d923b9eb11cef4c3c31a61448d023e80c11f0f4c8f74a647b0d3239a4b078465828832647a0030a1d2b11e555c8ed92d3f7bd11c0989ab88c3850f49f1431930670c6d1c233e8de1994788034f046811ad55c8ef9284743d663b9e9b1daf448ec62abf730e1c052b2b8692c50e3191e00d0866c6551d2c5428532628698f23aaab91d125a,0x760321b8218dda88c4ec7c6215ce31028d0c9a46809c56204c3c902114580d869403d226c589127b248c0041fe98712109405cd49628c98c869065522c01191300848a557244a4a110c9497f94963e29935730c40a303261a300f4880041fe1870b9692c5173190d10caa43802234201c90f928c86c942431296fee92c90b327ae5188145864c34001e19f00e3fb24b24224a120ec387f531028a8c6a41806cfe86205c918a289006a45eabb22b55c91162d48531622112aefe292c7c432dc8498d6414c68b8c620,0x1ab01449900706a86683520281a819a0d380724c2ab925f25b92e9283b0a53a4b4cb479404e1a6014493bd624898b123e95892a1a6493bd22498ca924a3549227a448f253247de9123c94c51c0120d619324aeab92532569289284923d6a48de89242c5a92061c48ea56a39125923863d7fc3100d68d3646c67ab9e31451b00d4bbd5765caab92df25b96592d4b0c95e5824a32bb25095c7adca9bd6a539e89296c5b93b62d471b0e221d2af27294b9354a4bfda4b1f18cb6f4a657934327b8699364c4c97258649,0x92e4a4ae924b1494c6524034e2b21a61478d086cc65451c03494d9324a63d60a34069284f589417a62920c98f340683640109403120d880424fc63c36001e9439284a13d12505870ffc92c6a4313ae898824f8694a4632691e01b0d7807a52aab92932509487a4ca3bd125198ad28ac4e944626c9eb1324f1870ffa92c6a3313ae8188148864d23a0423cc01b0d7007948466123805893a01429018f147cc78a3c324938aae49bc942395e8926c95a51d1981e58138a300852666481ad02c0d601324cd2b1236058,0x3d002114900d86e803d2c95649597b24a4319258cc992c404c9231ac4afd5725624b51e32509477ad45fbd12005870ba892c5273191e78d38a4468437232a95e02d4a6c9925118b125e6497623209e701006e003d286f589417a64a025006dc02127ec4c9563120db00424f98992aa31e1b500f4add57256a4a12b2f499587a24abb15a51589d298c4d93d626473b0e2001258d4a6275d33104aa0d5949864d24204229001b0da007a5458a92a0954952aae4a7c96a3c64a1278f5a8e67a249bb125ffd870e1c94d,0x86931fc039881768628a5601a98d928cc6494262589d30ac4c8684a5c0224b260cc6b2fc6345d73102950c9a5ec0692db56495a9324a4bd925e40a92f001095faae4a949423a9e89270c5580361c4982555759258a5263292b1ad1e98d38a5068437632a97602acba81265d007b2e601192602649281325924a92e296097033049201325ad8a92d095496b9284a8bd123a58707a404229301b4b44942541e887a204296eaae4b6c94253de891d0c3896c4ab4b525520092592d265696732a2ea98825986aca50326,0x94b621c9db10a3ad8713369579974aac36a4fe03d25932c65b70f32ccca195e63ccaaf9064f764321b9618fdc28c6ee0a6356a6313b1f9885780c40a6a3263d402115480d8a5406837801e98a7ac4c125025f468101cc389844a0cc0a50177d258a6863297c1a04c5c942629e890d893d80d4962ef18814cc64d018c385dd49629918ca621e8b30ef4498649fc05a4b1770c40a623269849284c03d12029258a606269807a24c13d16605e892fec3886a31fc0498814bc63501092c5db3102960c9a5f5e8b2f8f44,0x765320b8418d5a9cc4ebc46209a61ab29b8c98f780847b00402ac01b14e80d070803c53834094f9324d249624f1e987ae34c29b1a04d18180a68c9934355c9a0928476bd126658ab020c387104accc8a555c1d282bc292c5363191558d08a6068038232a99f02accf012667407a52e04099aaae4ccc9423b1e8933094e3d6027155010a654ca932a9647064a014b0101dc4c98ee2f5a993aae4c9496e6464a0f9295a9903271ea813a6eeabb37155c9b79284da3d6e595eb3360f579af7a7cd2bd36689e8b338f44,0x2ad1a11538d0071865537404e9b9008c7e55725b64b33412509497a7477bd126698ab024c389934aaaf1a4b14e4c65366f542a601a15280d26c9ea936c9609b533015200d26cd2a9358c4c9b29324d5c9625198993626402a301a4a6d5925158813246557ca326a9c0c9a50de987ba34c2a21a04a13d30f706985423409ac32015000d26a8c687b404094049a0e280424fd8813506241c400849f310269c63c7b204029e01a0e1807a6baab935b2509ab7a54d23d126a58ad288c4294c620c9eb1023b987102292c,0x9c802d4e380da71803938955c8b89282f3b0e0b18c9c39a6366a901945bbd12059870d5693264349629e98ca70aab916d2508157a23e6b169c4989cd54c3e64261c29e24f8b14c9c3906369c102d4e00139aa407d37e01d9be00e30780227524a339b25099c7a7cc63d2e3c1e8b168f44888625c2330fe051870f9894f7a64a5b88a50db5927ed50933640496af2a4b14ecc645883421c71954e5012e71407f3860339bd0139540d023f2ab935b2599a19284a53d3a359e89026c387094a0af224b14e8c647c034e,0x5493191f08d30b2c6843a032a9de0194ed809952127917af4481d61c2f724b151cc653ae00d9a092cc5e4942071e88f9ec595ed61c2a324fa76407d3b00329d600e4ea803951589117725081b7a22f630e151127d3a03198f2928c5d494211de97034f44714627b6bb12dab187ec88c395eb61c2a1a4f8b28c9c39e6369c91a5ce20cfe7086673a604b9d201fce880ce73c03b39c00f99e92cc5cc942065e88bd4c3854249f4e6013a72c06d030c385e94962a018ca726ab933b25a8177a22f430e14fd27c39c636,0x9f3320cf79901b64c66d5c6275f23102a60c9a7b80813d800c9e4ab24f580727a80193d031895292cc614942081e88ed4c595f161c2a5a4f8f88cb059c64e1d531b4ef8cfa7746653ce01d9e6006cead5727924a129ef599a47a6c60bd1278d8ab03ec387684accf125557c12593c265654a3191668d0874c6553bf55c8c07a21660d0a776ab8fa495a9dc02d4f4d576796ab93c125a9a27adcc6bd5e539e9b1e6f458be7a2444b15e12187f03cc387d14adbd3a55dd9d29ae2a9436d849fb56a4cd91525abde92c,0x77732cd04995e81ccaafa864f773321bb59905c58c6edbc6336b3313b2318857e0c413fa3565541931f78108f8c08059e0361d600f4fdc9423e187109a93182949636e98c57dcc40aa632682861c2fb24b1548c653f00199f97a2cfbbd127d927f04e92c9f531fb59189d7d4c40aa03268c761c41324b1b70c64d626268c661c412a4b27c9e893e293f8f7496c62a4b27c0c7f0966278243102a78c6a3d925b18892c84a313c119881b6864ed5e31b5f418a2a6806a7e98833e8c408f561cc61b0e212526704292c,0x3f2027168810a8398c141a960a0b32a505a591db1298d68932a0a3211f38132822ab93c52507d54ad3ba2538fc409c7cc34c3e50200ee804a804c683b80101db008500990076802135094195649ad011906800c6a3b20109a7626caab1067fcc483b0010a06aae502c942785e89408c599a6626caa3106329870bf2620a0319b4ff0c78fc00847c80402d001b0eb807a886abb43d55ca1d9284f03d1285d8b72cac59a1362bcd7b13e69589b2b8c43953620c7cb0e6321871424957a0f4aac2724ce0a925941865b,0xa25019d12009e88c02340c6603ee1a64f355727564a135cf5995b7a6c66bd120b1870ee494d5fb4962ab18c8fcc69c7da34c2d31a10f30caa88008543e0119e6aae4f249425b5eb32b4f4d8cc7a2508b1560ad8714109555fa4965029959554c6542cc547703209f6010079403cee264c1e301450d1904fac08143201ea1562a50e258286ccc343066076f320d020d50fa80803c401ea164aa4d52532855ec9352f589577a63b71936850c687d204c1e100f3b69935ad4c627d004ca11aae4f1c94232de89420942,0x6e149fb5ca4cd805258abc632a2d019516009a8ac0212eb2598d4928418bd11801870aba93ea290274e9d5725d24b5060f445ff61c2ada4fa89c0b53a555c8d39282ff30e1569278d700329d1aae46949420bde88d7003e9e7928ce7c9425cde9f22cf4b8fd7a2c683d121bd8970a0c3f82e61c397252db8127ed6e9335fd4962ac98ca7964a339b2509727a7c8abd2e3ede8b19cf4486e625c27b0fe0b5870ef294f72d4a5b8ba50db7d27ed6c933647496afe24b1560c6480634e2d41a10f38caa8a009744c03f,0x4ecc942365e88ac06309d89284f5bd16759e892f0c4391861fc80b0e635d8710e293f852499c19a4b1cc0c7edc46336ba313b01188157c64d43b2599e9928cea49426ddeb32eef4f9177a5c7fbd16355e890e0c4b85161fc1930e1f5d2b2e5e94b] : Array Nat).getD (j / 64) 0) 25 (j % 64)
def l2186 := chunkLinks110 li2186 ld2186 6 13 12 0 7
def ct2186 : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[28,42,44,48,65,68,74,80,96,28,42,44,15,23,27,39,41,66,72,15,23,27,39,41],rfl⟩
def b2186 : List Entry110 := [e2183,e2184,e727,e2159,e2024,e1700,e2185,e2180,e2006,e2168,e2169,e711,e1979,e2170,e1698,e2022,e2141,e2004,e712,e2166,e2111,e2126,e2153,e2139,e1977,e2018,e2157,e2106,e721,e1673,e2108,e1997,e699,e2016,e2021,e1694,e2158,e726,e2178,e2165]
def d2186 (j : Nat) := unpack 0x10010027f0000010b7f000000204f010000003f00000008bf0000200002004000010200000001000002040002000200002f000040008a0000200081000070029b000204010200003400020000040482000010010000400000070002000003000014080200404408030042400cae0000200e7f000020047f00000004270000000405000000042f000000206f002010023f002000001f0000000016000020067f00000000be0000040000000030022b000001037f0000200f7f000020157f000000051f000000215f000000091f0000000036000000044900003000020000300003004010000200000103030040200002000020068b000000003d0000000032000020063f00000000b60002000020000200000400000000150000000037000000003e00000000340000000837000000082f0000200282000030024f000001037b000000c0020000008010000000c0000000004020000000203d000020073b0000201d7f000000083300000019330000021d310000000d3b000000417f000000013b00000000b700000000c300807002bf000001027b000000001f00000001bf0000004067000000407700804011bf040000001800004000000000000192040040011b000040019b000000001b0000200004000000081d0000000097000040003f0000400e9f0000000e2f000010083f00000000260000200026000000004800000000b3000040003b00004006bb000000066f0000102c7f000010606f000010003b0000200097000000063b000020028a000000065f0000002d7f000000805f000000a15f000000011b00004100bf0000100027000000101700000010570000100017000000101f000001008a000000103300000050770000100033000000103b00000110bf000040101b0000202e7f0000000cae00000000220000000c160000000406000000041f000000040a0000200080000030003f00002004260000000417000000043f000000022f000000020d0000000039000000113f0000011207000001070700000002140000300b7f000000022400000002040000001107000001100f0000100b0f200000004020000000472000001147000001104f000010234f0000100b3f0000202c9b00000020020000202e3f00000404af0000040a0f0000000092000004086500000408050000040c0700000024310000000093000000013f00000024090000000840000020088a000030005f0000002411000000009a000001003f0000002c270000080001000000042100000004090000000c2d0000000c3f000000083f0000000227000000113b000001103b0000010f230000000202000020137f00000051670000015067000000436f000010033b000004083f0000040d8700000001230000202c2b0000202c4f0000203fbf000004051700000408040000040b070000002531000000133f000000002100000024210000000841000000080a000020016f000001103f00000004040000002d170000002d330000021d1d0000000d3f000000081f00000002970000000061000000001d0000000033000000003b000001001b00000020010000012f1b00000000110000200a3f0000200292000020027f00000080570000018057000010a25f000010021b0000000a070000000845000060028f0000000445000000082d0000000223000000003f00000002070000000201000040013f0000000407000000034f000000030f00000024010000000a05000000002f0000000a04000000011f000000020b000000080e000040002b00200008040000000904000000023f0000000209000020009a0000200241000000025f0000000020000000036f00004003bf000004000300000c000a000008034b0000080040000000234f000000033f00000408bf0000040ea300000006a300000000bf0000040e93000000268300000011bf00004110bf0000010347000001033f0000102e3f0000014367000001033b0000003f3f0000018257000001021b00000008050000000802000040014f000040033f0000050bbb0000413ebf0812402f8b0000110fbf00000024430000000804000000080f0000100ebf0000000827000000606700000103270000000a3f000010043f000000002b0000100e3f000000002900000011170000010217000000131f00001004820000000024000000000d000000113300000051770000010233000000133b00001011bf00000001190000000084000040023f000040406f000040023b0000000005000040805f000040021b0000110001000041100b0000050bbf000000063f00000044670000002e3b00000103bf000000000900000091570000003b1b0000413cbf000044088300000020000000400083800040010b0000400f8b000010028f00000020ca00000108be000000088f000000008600000008ae00000004ae0800000c2f00000020ee0000000cbe00000100be00000000aa00000000100000010cbe000200119f00000011de000000119e0000210082000000001c000000002c000030028300000104be000000080c00000019ba00020011bb00000051fe00000011ba00000111be0000000018000000109a0000302c8f0000000028000001128e001001128f00000112ce00000112be0000302c8b0000012cbe08000112ab00000152ee00000112ba0000202d8b0000013dbe000000000a0000200040000201029b00000182de000001029a00000408870000040a8300000002030000040a03000000268100000001830000000387001000030700000003c7000000038f0000002c870000002d87000004020b000004080800000408000000040a8e0000002209000000038b00000c23c30000000f830000002b8f0000013ebe000004088a0000040082000004000200001020000000011c8a000000001a000000080b000200000a0000000012000200008b000201088a000021008000020000000000300202000201008a000201119b0000000412000000040000000004100002002001000201021a00000003030000100000000001100b420000000000020000800202002049000200101b000004080b0000140c03000001000300000508030000112001000000111b0000013d1b0000102c8b0000302c030000102c9b0000200000000010001b0000102f02000011389b0000100c490000111c0b000004406f0000004c6d000000446d0000004407000000442f000000482f000000606f0000004041000000008800000460bf00000000630000004027000004006b0000444086000004404f00000040140000044067000004607d00000040120000004022000000603f0000004085000000408300000040c10000004087000000400200000040fd00000040130000400093000000407f000000400700000040470000404007000000406f000000607d000004607f0000046c7d00000040010000004000000000205900000008080000000803000000600100000020030000040006000004400c0000002009000000407d0000046cfd0000004807000000604700000448070000004023000000408100004000030000004c030000442c83000004606f000000488c000000448c0010004c0d0000004c8e00000060ce000000408200000440ce00000040aa000000400400000040800000042cc50000042c8a00000020490000042c4900000060ec000000406d000004805f0200000004000004a1fd000000817d0000008023000000807f000002cc5d000102845d0001028407000002841f000002881f000000207f00000080400000008047000002a05f00000080410000008015000004a13f000000005200000080170000000082000004005b000004004000000480570000008006000004804f000000018200000080120000008022000000a11f000000001700000080130000000057000000815f0000000008000000808000000020790001008007000100804700000080070000009013000000905f00000020040000008004000000a07d00000020400000000051000004ad7d000004b17f0000040045000004004700000020410000040004000004800c000002817d0000008081000006b1fd000004080700010288070000002447000102a047000000800300000488070000009113000140100300000099030000462183000000b15f000004008e00000080840000008000000002888c000002848c4010028c0d0000028c8e00000020cc000002a0ce000000800200000480ce000000919a00000621c5000004388a000200915b000004bd59000000b0dc000000805d000000084f000000004500080000040000100efd000018027d0000000027000000006f0000000044000000001400008a00470000100e7d000018028000000804000000000080000000005000000000600000090341000018067d000000084d00000a040000000211310000221d33000002117900000000850000000081000000114700001a13fd000002008400000200000000021117000002009204004200120000420193000002115f0000080080000810007900000201590000010040000140100b000081104f000008000200080a484d00010a804d0001020007000180000f00080a080f000000006700000000c1000000004f000000046f00008a007f000002004000000001400000001157000000104f000000055f000000115f10000a007f000000004000000000470001020047000180004f00008a400700008a800700080a044f0000020003000080000300008a0407000010063f000020060700000000060000000042000000044b00000000070000000402000420004d00002000420000000043000000044f00000800030000180e3f00000903390000021f3f000008000500000002410000090219000000080100000004010000000403000408080900000000490000080379000000000f00002800850000000240000042010b00000a000d00040a000d000000014d00040a004f000400004d000448030b000008034f0000090fbf000000080700000800840000000003000000044000000211030000c1100b00008a00070000004447000000914700000103070000e11c0b0000480f83000019074f000000088e0000800084000000008a000080000400001100c0000102118a000188008c401188000d000188048e00000004cc00000011cc10000a00c700018804ce00042000cc00000004ce0000080fc1000000008700000800850000000083000008000400000002c0000002018300000a008500100a000500040a008500000000c500000001c500040a00c700040800010004000004000000000400040000c40000000041000408038200000803c50000891c8a00008000000000110000000000000200000800000000000200000000000000040000000000020341000103114900000000010000991e4b00008114cc000000004d000000000b 40 (unpack 0xc430fc3a561b2561b235c36562984a2841172ef1c330b020080230a3a008c2708c1f0626705c1303c0b01c0008bfca5bb5cb182e1bf80802008bf6fcbedfc086fa08408285cb72ed4be6f872ef7bdaf5958081b0a5ab40804ca5878e82641102dfc022f40440bb461e1b0a5020590461e72c1372c08175cb854601821e72c0b046288c008bcdcb02c110106b879debc86c04ef19580b02ce8020085c2bfbc008022ef04eef04c08022088c5ac02ee71b06002c1304e1e6340802287bb9700205d2940829452bb61e87a1e1805fbb06037813ba0a5bac603780876eea3c228ba6e81b06cb9c6c04c131b256020083a2e63a2e5022e4b8c08b8ae1b800804c0bb7ede02c0bb76dc04c9e82008b6c08022da8d413020083a21eb4ed9b601375dac021acb5ed604c1302008021d7b55d7b500b3686c1b2d3b49bc0200b0101102011946d102008b42d002008020e802d20b3cb62daceb3408012cc879008d4949585f0200bb2c0802c088c4085aac4b2ac9b22c7b1ac5b10081dc9fac80823c9f7f0e8b0ec20852f7f00baa81f02dfc02dac02c0899013020e2278081b12099099266c10441102c6cb02be1b0081646c9901304dcb0205d04ebf045b42640b3a2be29408286bd8780b3a00802e640200b0203c02c080200402e3004c0b6d0608781304ce8046bc8c099266bb72c0402c6c020719fc0802c086ece802008ae80b021bb0200802008022b9ae2b7adab5ab61ead00836ab3ac808ac5cb2649e73eb072e8772dd7022af72dcb77eae1b2ad1b256ab013aac131b232aa813aa4113a1ac3a2a8046a10f0971b004a9c11a992f736a5a9011378118d6a372c4c72c118ca3172e301b00b8b00ba886ca840b3386c022a00469f3c29ea769c1665d04dcb72c5d128116d29b29408284a5020a11e29a8780b3a25d0200b0203c02c0801008011de1b0606b00b9764027c08a6408a6408a6008a5e9604e9502c9e0201375c08975cb02c08a5008a529302292a441f07c0b022900200b021103a008020088b00b0211002c080228f0006c1b28e7821a27e8d02c6ca306c1800b04e1e8681327e8b2968a5aa8902c6c9946c1800b02c1302e64a21e6368080228702286822856b2841b06002c0b97683a0a1ea06809fe400227e8ec089f46017e7c27c9f9ec601767902278022779d8a51227a940601767902278022779da759d04802273022729c67092d4e9be6e9b4049b1cb02008020da020049adcb0226a836699a2678fc08012661b004995cb020083a03c72c041b004020080226498e621b06c9846c98004010048b25f72e5e0f1cb01004975d775e3a75e5c96e5a012590125895c112841195a5572e5472e5386a521b00b6b00b02e2b0465125e5093e4e9364c92e4a925cb044048780b9206c91ce891a4504e4404c0890e4272c0402c6c904089023f8f8118f46c8f1cb0100b1b0138ec9e27a3a27a398b22c5844f8b238012378d811378118d63472dcb8cc118ca3172e3072c048be1a8b8088b46c02e2c02c0b8ac6c8a80b3386c1b0088a4f08a00889e26894c98922388e1e02008889ef884943262087dcb021c10461e0221d020080221c72c0486e1a3689f022180221802219862177bc4f02216010080200413e15798080203b0221484c048486c8440b8418d6b0080218d021e683de683a0d010080220c1b20b02e0a1b1ac1b1ac02209044116346c12208012073a0e802206814080f11b0220402e03808081d86c021ed806007fdfe7f41f020040f1fc7edfa07c1f7e41f07df802c0b02df57709f0203502035021f77d808020087d5cb02df47cc047c9cb0100b1b0087c5f07bc047b86c021ed7b0e87ac1f07c08708e83a008021c2265ea0f1e97a1e77741372de60f9e5045b45c1e42940878de2785e002ce877c0802c080f00b020040200b7786c181ac02ddd7709f021db021c0021da764137600b2780804dd7020627580b021d57500874dd207c1f02c087440802c080f0e8021d002c080f00b02008020086ed510200873dcb73813020e804408735cc72c0402c6c021ca7240802c08440e8020087200b0211002c0802008441c73a1c602c0b02db4181c53a0e8708080206c02008711c33a0e8709c11b008701bf265be6f57102c086ed706f008021bb020086e9b9001b86ddb604c0804db50c4310206c6d1ab27c08021b36c9b16c1af02ce86b8080218d020080bd8d0200802008020086b46c180da6b00b6ad9927c086a0086a0086a8086a5a804da7635a6020da04da5020080200969008021a36898d0219e684086819f678e83a00b02008674080218d020080bce8020080219c02c080bd8d0200866c0b0200b02008669936649f0219802198021970219665408020080219464c136340864991640080118f638130218d630080218b0218a6258861d86010080200407c08614080200861004011833689f021820218202181021805fc040117e0217d0117c0217b3697a020da5e404020085e008020085dc3c5d9750bc045d1735c97102c080bd705bc080202f5b8080216d020080216c5ac0802008020da5a8080200002c04020085a40b0200802008020085a0080200859c085980802008020080200959408021640200858c08589615800857c08020da5315e020080200802408024080200802008020da57408020080215c56c080200b56808564080200856157559555500401000021535480401151011500200853c080214d01004020085394d020083694c52c0852804524040114851c2f518045148e02128010045054450c0413d42505404fd3e2952d4f53c4ec0b02ce84e8e81640802d394e05d4949f04d3704c1304ce604d36410082953502c08020e802d3402d331b0114c9312648e4c12f4b911021204b4990452c17404021284a12741c0802d2802112020080112b264110200802c0802c08020084a92904404368040f121164110112102d1f1740402128010084a12849d07021260211204d0402d110200802c0802c080211049504410d2411240f0cf0f123044113241148811010044803c48459044110212002d1f32c5013d1e4751c0200832811020080451b33c08468084651802c1140d1744511444113241f40d1630c04021154551441c0844c08448134100b4440802c0802c08020080f0110200802c0802c0802110020080210f41d03020080210e434b8020080210c42d0a4250841c0841808414134100802d03020080200b0200b020080bc081b004010084080802101020080200802c0802c08020080200802008020080200840004010083fcfe3f4fc294fb264fb3e8d1364083e45d020083e008044f72bcd5020083d808354083c8043d408354083d0f33c8783c4f03bcee3b4ec2fcda3acea3a40b02ce839c1304ce604c133940839008020d502c5938c0b020e202ce12bc0b3806c37cde2dcb6020dd020dc36c6c020da0200b2d85f1b0083643c3605d2dcb6020080f00b0200835c0835cd70206b020d62fc0804c0b3540b02008020d434cd1344d2344d033808044cf338cd04459020b62403c330cb0201132408328c9020c831c98318c5310c32dcb6020080f00b02008308c2020c1020c02fc0804c0b2f80b02008020bd1b0080200802cbc020082ec082e8b92e0b72d808020080bc0b020082d4082d0082ccb2020b1020b02bc0804c0b2b80802c08020082b4042b0082ac080200802c08020aa010a92a0a7298a50200802008020082909d0200802008290a4290a304c0826408274a2174110200402008284042809f020080209e04c1304c082749c1b09b2689902008020981b008020081b097020080200802008028962549424c0802c922449023c8e22872020080208d2305d22c8a020080f06c02008020890200802008020080208821c862146c1b08414883044080440802808120821283003408020000b881020082007f1805d1f80b1ec0b1e8080200a020081f4081740a0207b0207a1e4040200a1f0081740a0207b0207a1e4791e0081b0081dc0802008020081ac11020081d8751d0730206b1c8081c46c020701bc041206e02c6d1b06b028081a8081a4081a00819c660f0651900818c62184590206002008174590205f02c5e020210200b0200b1745c0200816c08168081640802c0b1285815c3c0f0560103c078550f05401004010040f00814c0814851140040104f1384e0204d0204c12c4a1240a02008000080780802008120080204701c08020460204611408020010204402043020150201401c1302007108080200804408020081044007c3f0f83d028080203c0783b020080e808020390200802038020380e008020080dc080d8080d4080d0080cc320c43003408020080bc080b808020080b4080202c02c080202b0202b0202a0a408020280202702c260202502c0802c080202408c04088210800a020080201f0201e020080201d02008070070200806c0806c0806819020080600805c0805808054080500704c0801c120200802011020080201003c0803808020080200d0200c020080200802c08020080200a0200902008020080200801c060140400c0200400 10 j)
def sa2186 : Nat × Nat := (0x4261210c81e2a0c8e02c52030b8184d038dc50680b0c80e1e078b04c2a24140345b0c87c2c340190c1a2b0b07c1a1f241105238139942a450d1281a4f100c052610b14c4c2c121144443108a81c46070ac422c0d0a8221d1319c182e139984c34118c44e630a87c2231070a83639128d05231098c8161c08944161d0b8d4221c0b95436331190c4a2b138b42a34129143659031180e2f030783058138d430380b15c341f0d12c141e070b01a2f0707c8450138ac2e5609878365a0b0702e53138b81e1c108c42a1c07130361c12190904111188462a2018036530b8cc1a1c0b11c4e33100a824521311c1c2f0391c241e0d0702c46149a424320712828540387c4c46068b02e1d0791c5038078b4162a0d92c463205878142a2014084440b8781e4d2110428340c9641c4b120d01e4e241a032390d8ac321c078ac144a0b91c4663129944e3606130363a1391c804a0792c26330587c422b0994c1c1c0b8d8261f0d8741c4f060b05239241602a55128d44c66120b0301c148b02a3524130522a060701e1d20110162b0d168164b110c81a4d0b1588041128b4343a078b81a2d140b04e67078788462110a8281c130d82c36118cc321d068742e570d8784e370d96c4c2e0b8dc363b0a874845207138462b148b44e2f140a890490d078844a070b82c1e070788446241281e4f0b87c522b078bc361f0787c8443,225)
def ta2186 := dagTraceTags e2186.1 225 (dagTagBases e2186.2.1 0x454322f6d0a40228e4a1542ec9a6d2236d87ae213422dc14048614707d7628c6977efc4b89864145d32184ea0974e8a4676891fb70b8f1030b2cf3428046dffc53f4df741d465946a694146f9e532a427fef0262636bb3a625e858a8cbafd76e224b55bd99bf86dafc77ba7d635b7ff7f0398ced195f225e3bade6b7818fc7e89d312e89f9fee1af9df6acbdb9b5ade193d73440e1c7b7b01b7fad93e4297aff68208f4cf73fbb7fff0606f35b263d4efb4b9a1211b3889a81b1ae2f9d61155940f6e7407f 0x20020200000000000001000480000003208004002022040400041460602200c6f25e180741004145834108880100e4202748111950a0f0020308721880c0d2bc51781f141a475108261c844b8450224055ae0242432972e683481aa208afc2268a09517d89bf86527c37ba3d03525756f17bc5cd398f6a0a7ba8ecf683ce4fe80d70aea199e4c1ad9cd6a439a9b5eb451ad5e66dd3d7dff99b6fedb7ef297addf8202f4cf73fba7edf6262d75094bdffff4813df45d088bbe325ef6fb963554b60fee7007e 225) 11 f2186
def st2186 := dagTrace e2186.1 e2186.2.1 11 f2186
def ch2186 (j : Nat) := dagCheckNode e2186.1 e2186.2.2.2 ct2186 (dagKnownCloses e2186.2.2.2 (chose110 b2186 (d2186 j))) 2606 st2186 #[] l2186 sa2186 ta2186 j
def ro2186 := dagCheckRoots e2186.1 e2186.2.2.2 ct2186 (dagKnownCloses e2186.2.2.2 b2186) w2186 (dagRef 2606 st2186 #[] l2186 0) e2186.2.1 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r693 : ro693 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b693x0 : treeBlock 0 1 ch693 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v693 : Verified110 e693 := by
  have kx : Known b693 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d693) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r693 b693x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v699 : Verified110 e699 := by
  apply essentialLift (cut := e693.1) (cutStock := e693.2.1) (witnesses := w699) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v693
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r711 : ro711 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b711x0 : treeBlock 0 1 ch711 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v711 : Verified110 e711 := by
  have kx : Known b711 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d711) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r711 b711x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r712 : ro712 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b712x0 : treeBlock 0 1 ch712 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v712 : Verified110 e712 := by
  have kx : Known b712 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d712) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r712 b712x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r694 : ro694 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b694x0 : treeBlock 0 1 ch694 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v694 : Verified110 e694 := by
  have kx : Known b694 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d694) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r694 b694x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v721 : Verified110 e721 := by
  apply essentialLift (cut := e694.1) (cutStock := e694.2.1) (witnesses := w721) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v694
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r714 : ro714 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b714x0 : treeBlock 0 1 ch714 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v714 : Verified110 e714 := by
  have kx : Known b714 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d714) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r714 b714x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v720 : Verified110 e720 := by
  apply essentialLift (cut := e693.1) (cutStock := e693.2.1) (witnesses := w720) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v693
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v723 : Verified110 e723 := by
  apply essentialLift (cut := e714.1) (cutStock := e714.2.1) (witnesses := w723) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v714
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r726 : ro726 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b726x0 : treeBlock 0 3 ch726 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v726 : Verified110 e726 := by
  have kx : Known b726 := (extendKnown (bound := e723) (extendKnown (bound := e699) (extendKnown (bound := e720) (extendKnown (bound := e714) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) v714) v720) v699) v723)
  apply lowerDag (choose := d726) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r726 b726x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v700 : Verified110 e700 := by
  apply essentialLift (cut := e694.1) (cutStock := e694.2.1) (witnesses := w700) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v694
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r715 : ro715 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b715x0 : treeBlock 0 1 ch715 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v715 : Verified110 e715 := by
  have kx : Known b715 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d715) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r715 b715x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v724 : Verified110 e724 := by
  apply essentialLift (cut := e715.1) (cutStock := e715.2.1) (witnesses := w724) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v715
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r727 : ro727 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b727x0 : treeBlock 0 3 ch727 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v727 : Verified110 e727 := by
  have kx : Known b727 := (extendKnown (bound := e724) (extendKnown (bound := e700) (extendKnown (bound := e721) (extendKnown (bound := e715) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) v715) v721) v700) v724)
  apply lowerDag (choose := d727) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r727 b727x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1665 : ro1665 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1665x0 : treeBlock 0 1 ch1665 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1665 : Verified110 e1665 := by
  have kx : Known b1665 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d1665) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r1665 b1665x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1673 : Verified110 e1673 := by
  apply essentialLift (cut := e1665.1) (cutStock := e1665.2.1) (witnesses := w1673) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1665
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1694 : Verified110 e1694 := by
  apply essentialLift (cut := e1665.1) (cutStock := e1665.2.1) (witnesses := w1694) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1665
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1695 : ro1695 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1695x0 : treeBlock 0 5 ch1695 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1695 : Verified110 e1695 := by
  have kx : Known b1695 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d1695) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r1695 b1695x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1698 : Verified110 e1698 := by
  apply essentialLift (cut := e1695.1) (cutStock := e1695.2.1) (witnesses := w1698) (prior := 6)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1695
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1700 : Verified110 e1700 := by
  apply essentialLift (cut := e1695.1) (cutStock := e1695.2.1) (witnesses := w1700) (prior := 6)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1695
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1977 : ro1977 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1977x0 : treeBlock 0 1 ch1977 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1977 : Verified110 e1977 := by
  have kx : Known b1977 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d1977) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r1977 b1977x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1979 : Verified110 e1979 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w1979) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1997 : Verified110 e1997 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w1997) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2004 : Verified110 e2004 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w2004) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2006 : Verified110 e2006 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w2006) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1989 : ro1989 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b1989x0 : treeBlock 0 1 ch1989 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1989 : Verified110 e1989 := by
  have kx : Known b1989 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d1989) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r1989 b1989x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2016 : Verified110 e2016 := by
  apply essentialLift (cut := e1989.1) (cutStock := e1989.2.1) (witnesses := w2016) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1989
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2018 : Verified110 e2018 := by
  apply essentialLift (cut := e1989.1) (cutStock := e1989.2.1) (witnesses := w2018) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1989
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2001 : ro2001 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2001x0 : treeBlock 0 1 ch2001 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2001 : Verified110 e2001 := by
  have kx : Known b2001 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d2001) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2001 b2001x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2021 : Verified110 e2021 := by
  apply essentialLift (cut := e2001.1) (cutStock := e2001.2.1) (witnesses := w2021) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2001
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1995 : Verified110 e1995 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w1995) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2019 : Verified110 e2019 := by
  apply essentialLift (cut := e2001.1) (cutStock := e2001.2.1) (witnesses := w2019) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2001
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2022 : ro2022 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2022x0 : treeBlock 0 3 ch2022 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2022 : Verified110 e2022 := by
  have kx : Known b2022 := (extendKnown (bound := e2019) (extendKnown (bound := e1995) (extendKnown (bound := e2004) (extendKnown (bound := e2016) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) v2016) v2004) v1995) v2019)
  apply lowerDag (choose := d2022) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2022 b2022x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2024 : Verified110 e2024 := by
  apply essentialLift (cut := e2022.1) (cutStock := e2022.2.1) (witnesses := w2024) (prior := 7)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2022
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2106 : ro2106 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2106x0 : treeBlock 0 1 ch2106 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2106 : Verified110 e2106 := by
  have kx : Known b2106 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d2106) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2106 b2106x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2108 : Verified110 e2108 := by
  apply essentialLift (cut := e2106.1) (cutStock := e2106.2.1) (witnesses := w2108) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2106
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2109 : ro2109 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2109x0 : treeBlock 0 1 ch2109 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2109 : Verified110 e2109 := by
  have kx : Known b2109 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d2109) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2109 b2109x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2111 : Verified110 e2111 := by
  apply essentialLift (cut := e2109.1) (cutStock := e2109.2.1) (witnesses := w2111) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2109
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2126 : Verified110 e2126 := by
  apply essentialLift (cut := e2106.1) (cutStock := e2106.2.1) (witnesses := w2126) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2106
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2139 : Verified110 e2139 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w2139) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2141 : Verified110 e2141 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w2141) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2133 : ro2133 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2133x0 : treeBlock 0 1 ch2133 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2133 : Verified110 e2133 := by
  have kx : Known b2133 := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
  apply lowerDag (choose := d2133) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2133 b2133x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2151 : ro2151 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2151x0 : treeBlock 0 32 ch2151 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2151x32 : treeBlock 32 1 ch2151 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2151 : Verified110 e2151 := by
  have kx : Known b2151 := (extendKnown (bound := e2133) (extendKnown (bound := e1989) (extendKnown (bound := e693) (extendKnown (bound := e1665) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) v1665) v693) v1989) v2133)
  apply lowerDag (choose := d2151) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2151 (@treeBlock_merge 0 32 1 ch2151 b2151x0 b2151x32)
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2153 : Verified110 e2153 := by
  apply essentialLift (cut := e2151.1) (cutStock := e2151.2.1) (witnesses := w2153) (prior := 7)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2151
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2157 : Verified110 e2157 := by
  apply essentialLift (cut := e2151.1) (cutStock := e2151.2.1) (witnesses := w2157) (prior := 7)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2151
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2158 : Verified110 e2158 := by
  apply essentialLift (cut := e694.1) (cutStock := e694.2.1) (witnesses := w2158) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v694
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2159 : Verified110 e2159 := by
  apply essentialLift (cut := e2151.1) (cutStock := e2151.2.1) (witnesses := w2159) (prior := 7)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2151
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2165 : Verified110 e2165 := by
  apply essentialLift (cut := e2001.1) (cutStock := e2001.2.1) (witnesses := w2165) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2001
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2166 : Verified110 e2166 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w2166) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2168 : Verified110 e2168 := by
  apply essentialLift (cut := e1977.1) (cutStock := e1977.2.1) (witnesses := w2168) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1977
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2169 : Verified110 e2169 := by
  apply essentialLift (cut := e711.1) (cutStock := e711.2.1) (witnesses := w2169) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v711
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2170 : Verified110 e2170 := by
  apply essentialLift (cut := e712.1) (cutStock := e712.2.1) (witnesses := w2170) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v712
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2178 : Verified110 e2178 := by
  apply essentialLift (cut := e2151.1) (cutStock := e2151.2.1) (witnesses := w2178) (prior := 7)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2151
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2180 : Verified110 e2180 := by
  apply essentialLift (cut := e2151.1) (cutStock := e2151.2.1) (witnesses := w2180) (prior := 7)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2151
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v1697 : Verified110 e1697 := by
  apply essentialLift (cut := e1695.1) (cutStock := e1695.2.1) (witnesses := w1697) (prior := 6)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v1695
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2003 : Verified110 e2003 := by
  apply essentialLift (cut := e2001.1) (cutStock := e2001.2.1) (witnesses := w2003) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2001
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2127 : Verified110 e2127 := by
  apply essentialLift (cut := e2109.1) (cutStock := e2109.2.1) (witnesses := w2127) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2109
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2129 : Verified110 e2129 := by
  apply essentialLift (cut := e2109.1) (cutStock := e2109.2.1) (witnesses := w2129) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2109
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2163 : Verified110 e2163 := by
  apply essentialLift (cut := e2001.1) (cutStock := e2001.2.1) (witnesses := w2163) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2001
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2172 : Verified110 e2172 := by
  apply essentialLift (cut := e714.1) (cutStock := e714.2.1) (witnesses := w2172) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v714
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2173 : Verified110 e2173 := by
  apply essentialLift (cut := e715.1) (cutStock := e715.2.1) (witnesses := w2173) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v715
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2181 : ro2181 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2181x0 : treeBlock 0 11 ch2181 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2181 : Verified110 e2181 := by
  have kx : Known b2181 := (extendKnown (bound := e1695) (extendKnown (bound := e2163) (extendKnown (bound := e2172) (extendKnown (bound := e723) (extendKnown (bound := e2127) (extendKnown (bound := e714) (extendKnown (bound := e2001) (extendKnown (bound := e2109) (extendKnown (bound := e2019) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) v2019) v2109) v2001) v714) v2127) v723) v2172) v2163) v1695)
  apply lowerDag (choose := d2181) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2181 b2181x0
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2182 : Verified110 e2182 := by
  apply essentialLift (cut := e715.1) (cutStock := e715.2.1) (witnesses := w2182) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v715
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2183 : ro2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x0 : treeBlock 0 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x32 : treeBlock 32 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x64 : treeBlock 64 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x96 : treeBlock 96 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x128 : treeBlock 128 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x160 : treeBlock 160 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x192 : treeBlock 192 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x224 : treeBlock 224 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x256 : treeBlock 256 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x288 : treeBlock 288 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x320 : treeBlock 320 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x352 : treeBlock 352 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x384 : treeBlock 384 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x416 : treeBlock 416 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x448 : treeBlock 448 32 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2183x480 : treeBlock 480 4 ch2183 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2183 : Verified110 e2183 := by
  have kx : Known b2183 := (extendKnown (bound := e2181) (extendKnown (bound := e724) (extendKnown (bound := e1697) (extendKnown (bound := e715) (extendKnown (bound := e2172) (extendKnown (bound := e2182) (extendKnown (bound := e2021) (extendKnown (bound := e2165) (extendKnown (bound := e2173) (extendKnown (bound := e2129) (extendKnown (bound := e2111) (extendKnown (bound := e2003) (extendKnown (bound := e2163) (extendKnown (bound := e1695) (extendKnown (bound := e2019) (extendKnown (bound := e2127) (extendKnown (bound := e2001) (extendKnown (bound := e2109) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) v2109) v2001) v2127) v2019) v1695) v2163) v2003) v2111) v2129) v2173) v2165) v2021) v2182) v2172) v715) v1697) v724) v2181)
  apply lowerDag (choose := d2183) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2183 (@treeBlock_merge 0 256 228 ch2183 (@treeBlock_merge 0 128 128 ch2183 (@treeBlock_merge 0 64 64 ch2183 (@treeBlock_merge 0 32 32 ch2183 b2183x0 b2183x32) (@treeBlock_merge 64 32 32 ch2183 b2183x64 b2183x96)) (@treeBlock_merge 128 64 64 ch2183 (@treeBlock_merge 128 32 32 ch2183 b2183x128 b2183x160) (@treeBlock_merge 192 32 32 ch2183 b2183x192 b2183x224))) (@treeBlock_merge 256 128 100 ch2183 (@treeBlock_merge 256 64 64 ch2183 (@treeBlock_merge 256 32 32 ch2183 b2183x256 b2183x288) (@treeBlock_merge 320 32 32 ch2183 b2183x320 b2183x352)) (@treeBlock_merge 384 64 36 ch2183 (@treeBlock_merge 384 32 32 ch2183 b2183x384 b2183x416) (@treeBlock_merge 448 32 4 ch2183 b2183x448 b2183x480))))
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2124 : Verified110 e2124 := by
  apply essentialLift (cut := e2106.1) (cutStock := e2106.2.1) (witnesses := w2124) (prior := 4)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v2106
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2184 : ro2184 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2184x0 : treeBlock 0 32 ch2184 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2184x32 : treeBlock 32 9 ch2184 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2184 : Verified110 e2184 := by
  have kx : Known b2184 := (extendKnown (bound := e2181) (extendKnown (bound := e2157) (extendKnown (bound := e1698) (extendKnown (bound := e2178) (extendKnown (bound := e2022) (extendKnown (bound := e726) (extendKnown (bound := e2172) (extendKnown (bound := e711) (extendKnown (bound := e2166) (extendKnown (bound := e2004) (extendKnown (bound := e2124) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) v2124) v2004) v2166) v711) v2172) v726) v2022) v2178) v1698) v2157) v2181)
  apply lowerDag (choose := d2184) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2184 (@treeBlock_merge 0 32 9 ch2184 b2184x0 b2184x32)
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2185 : Verified110 e2185 := by
  apply essentialLift (cut := e727.1) (cutStock := e727.2.1) (witnesses := w2185) (prior := 7)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
  · exact v727
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2186 : ro2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x0 : treeBlock 0 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x32 : treeBlock 32 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x64 : treeBlock 64 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x96 : treeBlock 96 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x128 : treeBlock 128 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x160 : treeBlock 160 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x192 : treeBlock 192 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x224 : treeBlock 224 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x256 : treeBlock 256 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x288 : treeBlock 288 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x320 : treeBlock 320 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x352 : treeBlock 352 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x384 : treeBlock 384 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x416 : treeBlock 416 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x448 : treeBlock 448 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x480 : treeBlock 480 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x512 : treeBlock 512 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x544 : treeBlock 544 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x576 : treeBlock 576 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x608 : treeBlock 608 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x640 : treeBlock 640 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x672 : treeBlock 672 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x704 : treeBlock 704 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x736 : treeBlock 736 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x768 : treeBlock 768 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x800 : treeBlock 800 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x832 : treeBlock 832 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x864 : treeBlock 864 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x896 : treeBlock 896 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x928 : treeBlock 928 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x960 : treeBlock 960 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x992 : treeBlock 992 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1024 : treeBlock 1024 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1056 : treeBlock 1056 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1088 : treeBlock 1088 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1120 : treeBlock 1120 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1152 : treeBlock 1152 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1184 : treeBlock 1184 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1216 : treeBlock 1216 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1248 : treeBlock 1248 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1280 : treeBlock 1280 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1312 : treeBlock 1312 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1344 : treeBlock 1344 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1376 : treeBlock 1376 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1408 : treeBlock 1408 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1440 : treeBlock 1440 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1472 : treeBlock 1472 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1504 : treeBlock 1504 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1536 : treeBlock 1536 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1568 : treeBlock 1568 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1600 : treeBlock 1600 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1632 : treeBlock 1632 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1664 : treeBlock 1664 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1696 : treeBlock 1696 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1728 : treeBlock 1728 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1760 : treeBlock 1760 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1792 : treeBlock 1792 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1824 : treeBlock 1824 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1856 : treeBlock 1856 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1888 : treeBlock 1888 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1920 : treeBlock 1920 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1952 : treeBlock 1952 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x1984 : treeBlock 1984 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2016 : treeBlock 2016 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2048 : treeBlock 2048 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2080 : treeBlock 2080 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2112 : treeBlock 2112 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2144 : treeBlock 2144 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2176 : treeBlock 2176 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2208 : treeBlock 2208 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2240 : treeBlock 2240 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2272 : treeBlock 2272 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2304 : treeBlock 2304 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2336 : treeBlock 2336 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2368 : treeBlock 2368 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2400 : treeBlock 2400 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2432 : treeBlock 2432 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2464 : treeBlock 2464 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2496 : treeBlock 2496 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2528 : treeBlock 2528 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2560 : treeBlock 2560 32 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b2186x2592 : treeBlock 2592 14 ch2186 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem v2186 : Verified110 e2186 := by
  have kx : Known b2186 := (extendKnown (bound := e2183) (extendKnown (bound := e2184) (extendKnown (bound := e727) (extendKnown (bound := e2159) (extendKnown (bound := e2024) (extendKnown (bound := e1700) (extendKnown (bound := e2185) (extendKnown (bound := e2180) (extendKnown (bound := e2006) (extendKnown (bound := e2168) (extendKnown (bound := e2169) (extendKnown (bound := e711) (extendKnown (bound := e1979) (extendKnown (bound := e2170) (extendKnown (bound := e1698) (extendKnown (bound := e2022) (extendKnown (bound := e2141) (extendKnown (bound := e2004) (extendKnown (bound := e712) (extendKnown (bound := e2166) (extendKnown (bound := e2111) (extendKnown (bound := e2126) (extendKnown (bound := e2153) (extendKnown (bound := e2139) (extendKnown (bound := e1977) (extendKnown (bound := e2018) (extendKnown (bound := e2157) (extendKnown (bound := e2106) (extendKnown (bound := e721) (extendKnown (bound := e1673) (extendKnown (bound := e2108) (extendKnown (bound := e1997) (extendKnown (bound := e699) (extendKnown (bound := e2016) (extendKnown (bound := e2021) (extendKnown (bound := e1694) (extendKnown (bound := e2158) (extendKnown (bound := e726) (extendKnown (bound := e2178) (extendKnown (bound := e2165) (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) v2165) v2178) v726) v2158) v1694) v2021) v2016) v699) v1997) v2108) v1673) v721) v2106) v2157) v2018) v1977) v2139) v2153) v2126) v2111) v2166) v712) v2004) v2141) v2022) v1698) v2170) v1979) v711) v2169) v2168) v2006) v2180) v2185) v1700) v2024) v2159) v727) v2184) v2183)
  apply lowerDag (choose := d2186) _ _ _ _ (noMoves110 _ _) _ _ _ kx _ r2186 (@treeBlock_merge 0 1312 1294 ch2186 (@treeBlock_merge 0 640 672 ch2186 (@treeBlock_merge 0 320 320 ch2186 (@treeBlock_merge 0 160 160 ch2186 (@treeBlock_merge 0 64 96 ch2186 (@treeBlock_merge 0 32 32 ch2186 b2186x0 b2186x32) (@treeBlock_merge 64 32 64 ch2186 b2186x64 (@treeBlock_merge 96 32 32 ch2186 b2186x96 b2186x128))) (@treeBlock_merge 160 64 96 ch2186 (@treeBlock_merge 160 32 32 ch2186 b2186x160 b2186x192) (@treeBlock_merge 224 32 64 ch2186 b2186x224 (@treeBlock_merge 256 32 32 ch2186 b2186x256 b2186x288)))) (@treeBlock_merge 320 160 160 ch2186 (@treeBlock_merge 320 64 96 ch2186 (@treeBlock_merge 320 32 32 ch2186 b2186x320 b2186x352) (@treeBlock_merge 384 32 64 ch2186 b2186x384 (@treeBlock_merge 416 32 32 ch2186 b2186x416 b2186x448))) (@treeBlock_merge 480 64 96 ch2186 (@treeBlock_merge 480 32 32 ch2186 b2186x480 b2186x512) (@treeBlock_merge 544 32 64 ch2186 b2186x544 (@treeBlock_merge 576 32 32 ch2186 b2186x576 b2186x608))))) (@treeBlock_merge 640 320 352 ch2186 (@treeBlock_merge 640 160 160 ch2186 (@treeBlock_merge 640 64 96 ch2186 (@treeBlock_merge 640 32 32 ch2186 b2186x640 b2186x672) (@treeBlock_merge 704 32 64 ch2186 b2186x704 (@treeBlock_merge 736 32 32 ch2186 b2186x736 b2186x768))) (@treeBlock_merge 800 64 96 ch2186 (@treeBlock_merge 800 32 32 ch2186 b2186x800 b2186x832) (@treeBlock_merge 864 32 64 ch2186 b2186x864 (@treeBlock_merge 896 32 32 ch2186 b2186x896 b2186x928)))) (@treeBlock_merge 960 160 192 ch2186 (@treeBlock_merge 960 64 96 ch2186 (@treeBlock_merge 960 32 32 ch2186 b2186x960 b2186x992) (@treeBlock_merge 1024 32 64 ch2186 b2186x1024 (@treeBlock_merge 1056 32 32 ch2186 b2186x1056 b2186x1088))) (@treeBlock_merge 1120 96 96 ch2186 (@treeBlock_merge 1120 32 64 ch2186 b2186x1120 (@treeBlock_merge 1152 32 32 ch2186 b2186x1152 b2186x1184)) (@treeBlock_merge 1216 32 64 ch2186 b2186x1216 (@treeBlock_merge 1248 32 32 ch2186 b2186x1248 b2186x1280)))))) (@treeBlock_merge 1312 640 654 ch2186 (@treeBlock_merge 1312 320 320 ch2186 (@treeBlock_merge 1312 160 160 ch2186 (@treeBlock_merge 1312 64 96 ch2186 (@treeBlock_merge 1312 32 32 ch2186 b2186x1312 b2186x1344) (@treeBlock_merge 1376 32 64 ch2186 b2186x1376 (@treeBlock_merge 1408 32 32 ch2186 b2186x1408 b2186x1440))) (@treeBlock_merge 1472 64 96 ch2186 (@treeBlock_merge 1472 32 32 ch2186 b2186x1472 b2186x1504) (@treeBlock_merge 1536 32 64 ch2186 b2186x1536 (@treeBlock_merge 1568 32 32 ch2186 b2186x1568 b2186x1600)))) (@treeBlock_merge 1632 160 160 ch2186 (@treeBlock_merge 1632 64 96 ch2186 (@treeBlock_merge 1632 32 32 ch2186 b2186x1632 b2186x1664) (@treeBlock_merge 1696 32 64 ch2186 b2186x1696 (@treeBlock_merge 1728 32 32 ch2186 b2186x1728 b2186x1760))) (@treeBlock_merge 1792 64 96 ch2186 (@treeBlock_merge 1792 32 32 ch2186 b2186x1792 b2186x1824) (@treeBlock_merge 1856 32 64 ch2186 b2186x1856 (@treeBlock_merge 1888 32 32 ch2186 b2186x1888 b2186x1920))))) (@treeBlock_merge 1952 320 334 ch2186 (@treeBlock_merge 1952 160 160 ch2186 (@treeBlock_merge 1952 64 96 ch2186 (@treeBlock_merge 1952 32 32 ch2186 b2186x1952 b2186x1984) (@treeBlock_merge 2016 32 64 ch2186 b2186x2016 (@treeBlock_merge 2048 32 32 ch2186 b2186x2048 b2186x2080))) (@treeBlock_merge 2112 64 96 ch2186 (@treeBlock_merge 2112 32 32 ch2186 b2186x2112 b2186x2144) (@treeBlock_merge 2176 32 64 ch2186 b2186x2176 (@treeBlock_merge 2208 32 32 ch2186 b2186x2208 b2186x2240)))) (@treeBlock_merge 2272 160 174 ch2186 (@treeBlock_merge 2272 64 96 ch2186 (@treeBlock_merge 2272 32 32 ch2186 b2186x2272 b2186x2304) (@treeBlock_merge 2336 32 64 ch2186 b2186x2336 (@treeBlock_merge 2368 32 32 ch2186 b2186x2368 b2186x2400))) (@treeBlock_merge 2432 96 78 ch2186 (@treeBlock_merge 2432 32 64 ch2186 b2186x2432 (@treeBlock_merge 2464 32 32 ch2186 b2186x2464 b2186x2496)) (@treeBlock_merge 2528 32 46 ch2186 b2186x2528 (@treeBlock_merge 2560 32 14 ch2186 b2186x2560 b2186x2592)))))))
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · exact masks110 (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def physical : Circuit := ⟨[⟨.and, [3, 1]⟩,⟨.or, [7, 4]⟩,⟨.or, [5, 8]⟩,⟨.or, [0, 9]⟩,⟨.or, [2, 10]⟩,⟨.and, [5, 8]⟩,⟨.or, [5, 4]⟩,⟨.and, [13, 3]⟩,⟨.and, [14, 2]⟩,⟨.or, [12, 15]⟩,⟨.or, [6, 16]⟩,⟨.and, [11, 17]⟩], 18⟩

end PEqualNP.Outside.V_meta_110257__k12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_110257__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458648774399799555260416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458648774399799555260416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  let raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccc,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffff0000ffff0000ffff0000ffff0000,0xffffffff00000000ffffffff00000000,0xffffffffffffffff0000000000000000]
  let goal : BitVec 128 := 0xfffffffffffffefafffffc00f0000000
  have floor : PEqualNP.Outside.V_meta_110257__k12.Lower (PEqualNP.Outside.V_meta_110257__k12.fullMask 128) (raw.map BitVec.toNat) goal.toNat 12 :=
    PEqualNP.Outside.V_meta_110257__k12.hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) PEqualNP.Outside.V_meta_110257__k12.v2186
  refine ⟨⟨PEqualNP.Outside.V_meta_110257__k12.physical, ?_, by decide, by decide +kernel⟩,
    fun t ht => PEqualNP.Outside.V_meta_110257__k12.hcsLower (n := 7) raw goal 12 _ (by decide +kernel) (by decide +kernel) floor t ht⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_110257__k12.physical]
