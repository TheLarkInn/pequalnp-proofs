import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_102779__k11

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

def full : ℕ := 0xffffffffffffffffffffffffffffffffffff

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

def rowM : ℕ := 0x1001001001001001001001001001001001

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

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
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
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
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
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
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
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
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
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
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
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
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

def s0M : Nat := 0xaaaaaaaa0000000000000000aaaaaaaa
def s0G : Nat := 0xaaaaaaa8000000000000000088808800
def s0W : List Nat := [0x88888888000000000000000088888888, 0xa0a0a0a00000000000000000a0a0a0a0, 0xaa00aa000000000000000000aa00aa00, 0xaaaa00000000000000000000aaaa0000, 0xaaaaaaaa000000000000000000000000]
def s0F : Nat × List Nat × Nat × Nat := (s0M, s0W, 8, s0G)
def s0C : List (Nat × List Nat × Nat × Nat) := []
def s0H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 23, 99, 101, 105, 113, 11, 11, 11, 11, 11, 11, 7, 19, 29, 97, 7, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s0V := unpackWitnesses s0W [5641, 273939, 529923, 798215, 1099267]
def s0A : Nat × Nat := (0x3087cc27f089fc127f029fc067f099f40e7d009f42a7b069ec0e7b009ec0a79019e43277069dc0277049d406750e9cc1273029cc1a710c9bc2a6f099bc026f089b4066d0e9ac226b029ac2a690e99c22670499c32650c98c2a630698c021f3086c0a1b0485cc20f0883c2a0b0c9fc2a7f099fc1a7f039fcc27d089f4127d029f4c27b0e9ec227b049ec067b0a9e42679069e40279309dc3a77089dc0a77019dc3275099d41a75039d402750c9cc2a73039cc0273049c40a71019c4c26f0e9bc126f029bc066f0c9b42a6d039b4026d0c9ac266b069ac0e6b009ac2269029a406690a99c26670699c02670899412650199422630498c0a630887c121f0287c061f0a86c1a1b0386c021b0c85c1a170085c320f0a83c260f0083c220b0282c3a7f0c9f42a7d069f4327b099ecc2790e9e42279049e42a77099dc0e77309d43a75089d40a75309cc2273019cc32710a9c40271069bc0e6f309b43a6d049b40a6d309ac126b019ac3269069a402693099c0a670199c2a650699402650098c321f0a87c261f0687c0e1f0e86c221b0486c061b0885c0a170185c3a0f0483c0a0f0183c320b0682c020b0e98c0e71099a40e6909994c2170e9c43a690e994c20b0e82c26710399426630398c3a170982c0e0b0e9f432790a9d42673089c41a6d049a40e670299406630e87c321b0986c2a170683c0e0f0482c060b309c4c26930994c2630985c0e17, 230)
def s0D (i : Nat) := decodeNode 7 19 0x639718a241944392c76c40ecc51db142b31c56638a98a149942433c3ec5078ca0f0141ec3838054718d0d18e1a01c35870624b0c31b1831c2f268580c0b00c16c382b25854094a80c9593c286684cca098081363422650458d0861c0f92c1ec403ccd879950f3291e6503cc50799a0ec3819258318a463100c01e192782d8f0599e0b0341405028070549a066280c080180d0300e06c3805258098a413100231e0462808020161c81c380326e064cc0c968192c02c6e058cc0b158162902c4e058840b10013370266604cac09938131f0263c04c6c098a813140206e040cc0815810270203e0406c08098100f0201204020080f80 i
def s0L := dagLookupLinks 0x91024409102440910244091024409102440910240190024009002400900240090024008f063818e023808e023808e023808e023808e023418d023408d023018b062c08a06280890624089022408512140850214085021408502140850214085021408502140830a0427f09f817d05f407d01f017c01ec17b01ec07b01d077305c037001a476709903630564a58055044d1d301490d20146091413b28e813a00cc7300cb432d00b402d00a052800a0028008470180001 0x6631c6362862628656286431c6432863634616286392c62620613145c008600345d01c5f0345e028606285f31c5e31c5d6285c31c5c32857c38529354b92c4062a3762027314210085b33c5a628593285802857c384a92c3f62a36620263145602a21008506283d31c556345431c5301c3c31c52c385192c506364e6203b31e4131d3a31c353142c019250084f31c4e934396284d0304c0184bc384a92c34620243144902548019210084793c4633445328440104332443634423284163440c383f92c3e6203d3363c32a3b3293a328393142b00d230083833437c383692c3562934620223143301e210083293c3163c3033c2f0342e0282d01c2c9342b6282a040290342801c27c382692c25629246202331e223142100820c391fc381e9371d9331c92d1b92c1a637196331862b1762916627156211462013337123331132b103270f31f0e31e0d31b0c3150b3140a037090330802b070270601f0501b040130300f02009010080001f 14 6 12 7 1 7
def s0T := dagTraceTags s0M 230 (dagTagBases s0W 0x1fffffffffe03fffffffffffffff00007fffffffffe00003ee78ffc03cffffff000078ffffffffe0000003ff81fffffc00007ff8046113e0f08ffff803ff01dfffff00007fffc00ff1fffe000fff01ff1fcc583c63bd0ff81f0fc3c4eff803ff01ff00fe3c3f9e07f03f03f7c3f80c892969c2ff1e73bceefffe1f0f83c7c3e3c7ffffc61c38c38e3ffffe119f117fc7 0x300000000009011008000400000000000102202208000000110000003c224108eb7703e233198c08cc4c922275db6658410473244abb5be0f0084086b608ba2244a24522322809244d06ca104996092a19a0e84c6328009748b42e19158a294664a632a04b92362550b50962e152d3ab6969c041c4840900000a0140a8884945081204020c084082051221e07b114943 230) 7 s0D
def s0S := dagTrace s0M s0W 7 s0D
def s0E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s0B := dagMoves s0E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0O : DagMovesOK s0M s0G 128 s0B := dagMovesOfCheck (by decide +kernel)
def s0Y := dagCheckNode s0M s0G s0H (dagKnownCloses s0G s0C) 103 s0S s0B s0L s0A s0T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0R : dagCheckRoots s0M s0G s0H (dagKnownCloses s0G s0C) s0V (dagRef 103 s0S s0B s0L 0) s0W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P0 : treeBlock 0 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P8 : treeBlock 8 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P16 : treeBlock 16 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P24 : treeBlock 24 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P32 : treeBlock 32 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P40 : treeBlock 40 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P48 : treeBlock 48 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P56 : treeBlock 56 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P64 : treeBlock 64 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P72 : treeBlock 72 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P80 : treeBlock 80 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P88 : treeBlock 88 8 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0P96 : treeBlock 96 7 s0Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0N : treeBlock 0 103 s0Y = true := (@treeBlock_merge 0 64 39 s0Y (@treeBlock_merge 0 32 32 s0Y (@treeBlock_merge 0 16 16 s0Y (@treeBlock_merge 0 8 8 s0Y s0P0 s0P8) (@treeBlock_merge 16 8 8 s0Y s0P16 s0P24)) (@treeBlock_merge 32 16 16 s0Y (@treeBlock_merge 32 8 8 s0Y s0P32 s0P40) (@treeBlock_merge 48 8 8 s0Y s0P48 s0P56))) (@treeBlock_merge 64 32 7 s0Y (@treeBlock_merge 64 16 16 s0Y (@treeBlock_merge 64 8 8 s0Y s0P64 s0P72) (@treeBlock_merge 80 8 8 s0Y s0P80 s0P88)) s0P96))
theorem s0U : Known s0C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0K : Lower s0M s0W s0G 8 := by
  apply lowerDag _ _ _ _ s0O _ _ _ s0U _ s0R s0N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0W; decide +kernel
  · decide +kernel
  · simp only [s0C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s1M : Nat := 0xaaaa0000aaaa0000aaaa0000aaaa
def s1G : Nat := 0xaaa80000aaa00000aa0000008800
def s1W : List Nat := [0x8888000088880000888800008888, 0xa0a00000a0a00000a0a00000a0a0, 0xaa000000aa000000aa000000aa00, 0xaaaa000000000000aaaa00000000, 0xaaaa0000aaaa0000000000000000]
def s1F : Nat × List Nat × Nat × Nat := (s1M, s1W, 7, s1G)
def s1C : List (Nat × List Nat × Nat × Nat) := []
def s1H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 41, 69, 73, 99, 11, 11, 11, 11, 11, 11, 11, 13, 39, 67, 97, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def s1V := unpackWitnesses s1W [5641, 297537, 529923, 807433, 1083909]
def s1A : Nat × Nat := (0x119b40e6d009b44a6b069ac0e6b009ac4e69029a406690699c02670499406650498c0a633093c4a4f1193c024f13934424d019344e4b1092c0a4b1292446490392442470491c4645308bc862f008bc822d018b4822b028ac0e292083c420f1282cc26f219bc4a6f119bc1a6f039bc826d139b4426d049b40a6d209ac4e6b109ac126b019ac8669129a44669069a402692099c42670299c0667219944665069940e65009944a630398c02632093c4e4f0493c0a4f0193cc24d219344a4d03934024d3092c464b0692c0e4b0092c42490292406493091c4a471191c1a470091c4245049140645108bc122f028bc062f308b4462d038b4022d308ac862b128ac1a2b038ac022b208a40a29018a4860f1283c460f0083c820b1082c0a0b139bcc26d129b41a6d309ac866b119ac8269109a412693099c86671299c46670399c82651399442650299482631098c06632193c1a4f0393c824d049340a4d2092c124b0192c02492091c4e470291c0647129140e45009144a2f118bc1a2f038bc4e2d108b4122d028b44e2b108ac122b018ac4a29118a402291383c120f0283c060f1182c0e0b0082c1a631392486293082c4e45138a44e0b1398cc249219241a4930914864506914c229068a4860b0682cc2691399cc26512994466306934864b2092412492191c0e47209140a45138bc4a2d068b4462b108a412290683c0e0f0482c060b3098c8663, 230)
def s1D (i : Nat) := decodeNode 3 15 0xc7361c192c2c404cc898f13152628402080f8 i
def s1L := dagLookupLinks 0xa0a0a0a091909090901801 0x126388c383c9619880a664431e198a88c502010001f 8 4 12 4 1 5
def s1T := dagTraceTags s1M 230 (dagTagBases s1W 0x3fffffffc007ffffffffffffff000000fffffffffe0000064fe1fff003ffff0000ff1ffffffff0000003fffe03fffff00007fff014a067c03f0fff03ffe3fffffffc003ffff00ffffffffc003ff01fffffbb71f0f0ffce03cfe07f8dffc00ff8ffc03fffc01e3c0ff8fc3fff80f010383a3f8c078cfc71b9bfe0f83c1fe0f8f8f0fc7f8e3e1f8ef1e1e3fc980694c93f 0x200035261084220218808008c2444d3112488000000186d546a0039100edb58076318c44445313923280cbaab320012666688bf247c0360820a80008000421080808020124010001040012400444104012a0902685da149680325a50a236518c94088e486c02a8641b5cc4a59e4aaa178c31510ac65242a84d07492a51211648d08616868254b12a737a4494c915 230) 6 s1D
def s1S := dagTrace s1M s1W 6 s1D
def s1E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s1B := dagMoves s1E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1O : DagMovesOK s1M s1G 128 s1B := dagMovesOfCheck (by decide +kernel)
def s1Y := dagCheckNode s1M s1G s1H (dagKnownCloses s1G s1C) 10 s1S s1B s1L s1A s1T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1R : dagCheckRoots s1M s1G s1H (dagKnownCloses s1G s1C) s1V (dagRef 10 s1S s1B s1L 0) s1W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1P0 : treeBlock 0 8 s1Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1P8 : treeBlock 8 2 s1Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1N : treeBlock 0 10 s1Y = true := (@treeBlock_merge 0 8 2 s1Y s1P0 s1P8)
theorem s1U : Known s1C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1K : Lower s1M s1W s1G 7 := by
  apply lowerDag _ _ _ _ s1O _ _ _ s1U _ s1R s1N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1W; decide +kernel
  · decide +kernel
  · simp only [s1C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s2M : Nat := 0xaa00aa00aa00aa00aa00aa00aa00aa
def s2G : Nat := 0xaa00a800a000a000aa000000800000
def s2W : List Nat := [0x880088008800880088008800880088, 0xa000a000a000a000a000a000a000a0, 0xaa000000aa000000aa000000aa0000, 0xaa00aa0000000000aa00aa00000000, 0xaa00aa00aa00aa0000000000000000]
def s2F : Nat × List Nat × Nat × Nat := (s2M, s2W, 7, s2G)
def s2C : List (Nat × List Nat × Nat × Nat) := []
def s2H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[23, 49, 69, 99, 23, 23, 23, 23, 23, 23, 23, 23, 21, 39, 83, 97, 21, 21, 21, 21, 21, 21, 21, 21], rfl⟩
def s2V := unpackWitnesses s2W [11797, 273939, 536071, 811537, 1083909]
def s2A : Nat × Nat := (0x19c4a2670a99c26670099ca6650899406650898c0a633095c4a571195c02571395442550195442470891c464509914c237288dc8637008dca635208d40635208cc0a33218c40e312085c4217309dca277219dc4a77119dc2a77099dc0e77299d48275139d44275089d40a75209cc4e73109cc2273019cc8671129c446710a9c42671009c4a6672099c42670299c0667289948665119942a650399402652898c4a630998c0e630098c82571395c22570295c06573095486551295426550395402553091ca2471291c46470a91c26470091c4245089140645298dc4237088dc0a37018dcc235288d44635098d40e35008d4c233288cc8633128cc2a33038cc0233208c40a31018c4a2172185c4a171185c0217299dc4e77309d4a275129d42a75309cca273219cc4673099cca671209c44271089c4c2672199c4a671199c0e67209944e65109940a652098c42630198ca2572195c2a570995c0e57299548255089540a552991c82471391c0a470191ca245219144a45039140245128dc46370a8dc2637038dc4e35108d42235028d4a633138cc4233088cc0633288c44a31118c42631008c422170285c06170a98cc217299144e45298c44e312998c4e63309142a45308c42a312985c4e17299ccc271289c44e67309944a652198c46632995ca2550a95486470391c8245029144e37128d42a35118cc2633108c422310985c0e173098c2a17, 230)
def s2D (i : Nat) := decodeNode 1 13 0x30e325962098a402203e i
def s2L := dagLookupLinks 0x30c30c30341 0x5c38492c362023141008001f 6 3 12 3 1 4
def s2T := dagTraceTags s2M 230 (dagTagBases s2W 0x3ffffe000fffffffffffffffc000000fffffffffffc00000b3c3fff802ffc007ff3fffffffffe00000fffff83ffffff80000ffffe23ccff01fca00fe1fffffffff80007ff003fffffffffe001ff003fffff4c3f8387fd7f3ffff0ffff001ffc1fffffffe007ff007fc7ffffff801dc331cffc35e3f19e33ff03e07c0ffc0fe3e07f1fc3e1f0ff0f83e1f07c30e4e64cf 0x110801daae0c2106308430c02187098b3998898cc60010806aabab5002003b5400660c63042108a2c44512019a9159900084c631815695d01a89da00a900468843424a1044ca8a241095320016a840c5294aa5a8381592052000505494282194a28a01043911300154144c6aca10a555142bc16542a654c2ba13545a325614627122ac0f0b42b8aa9719313f0e4e64cc 230) 6 s2D
def s2S := dagTrace s2M s2W 6 s2D
def s2E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s2B := dagMoves s2E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2O : DagMovesOK s2M s2G 128 s2B := dagMovesOfCheck (by decide +kernel)
def s2Y := dagCheckNode s2M s2G s2H (dagKnownCloses s2G s2C) 6 s2S s2B s2L s2A s2T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2R : dagCheckRoots s2M s2G s2H (dagKnownCloses s2G s2C) s2V (dagRef 6 s2S s2B s2L 0) s2W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2P0 : treeBlock 0 6 s2Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2N : treeBlock 0 6 s2Y = true := s2P0
theorem s2U : Known s2C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2K : Lower s2M s2W s2G 7 := by
  apply lowerDag _ _ _ _ s2O _ _ _ s2U _ s2R s2N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2W; decide +kernel
  · decide +kernel
  · simp only [s2C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s3M : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def s3G : Nat := 0xaaaaaaa8aaa0aaa0aaaaaa0088808800
def s3W : List Nat := [0x88888888888888888888888888888888, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaa0000000000000000]
def s3F : Nat × List Nat × Nat × Nat := (s3M, s3W, 9, s3G)
def s3C : List (Nat × List Nat × Nat × Nat) := [s0F, s1F, s2F]
def s3H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 23, 41, 49, 69, 73, 99, 11, 11, 11, 11, 11, 29, 39, 83, 97, 29, 29, 29, 29, 29, 29, 29, 29], rfl⟩
def s3V := unpackWitnesses s3W [5641, 273939, 529923, 798215, 1069577, 1346053]
def s3A : Nat × Nat := (0x139bcc26d129b41a6d309ac866b119ac8269109a412693099c86671299c46670399c82651399442650299482631098c06632997c3a5f28974325d0a9741a5d2896c865b0c96c265b2996482590e964225904964a2572195c2a570995c0e572995482550e954225502954864f0693c0e4f209343a4d049340a4d2992c824b0492c064b2892486490c9241a4900924a6472091c4e470291c0647289148645129142a45069140e45009144e3f0e8fc4a3d0c8f42a3d068f4463b0c8ec263b108e43a39088e41239128dc46370a8dc2637038dc4e35108d43a35088d40a35298cc4e33108cc2233018cca231128c446310c8c42a31098c40231128bc462f068bc0e2f138b4422d0e8b4122d028b44e2b108ac122b018ac4a29118a43229068a402290c87c2a1f0987c1a1f0387ca61b0e86c221b0486c061b0885c0a170185c4e0f0e83c120f0283c060f2182c460b0c82c260b0682c0e0b0082c3a6313924a6293085cc20b299243a49299144e450e914a631138c43a31138a43a292982c4e0b0e82ca6631398cc24930914c231308a4a6171385c3a17299ccc271289c4c2691399cc2651299486631198c3a5d2996ca2590c964a657289542a5506934864b2092412492191c0e47209140a450e8f43239138dc4a350a8d44633098cc4231088c44e2f128b41a2d118ac4229048a43a1f0c86c261b0a85c26170385c1a0f0383c120b0182cc263, 230)
def s3D (i : Nat) := decodeNode 4 16 0x334e328e010e010cf44ac38a3489034801c60404f442c3823142f451f441c391c381343133f13371333131513141043103f103710331013100f10091008103f0 i
def s3L := dagLookupLinks 0x4a0941282504a0941282504a0941282504a094118a30422840f0de03a1740d0d90b01600b85702c158098c19001 0x1b6202a62869880a18a1f3343c65074040e0081bf44358704cc50c9a4180342e03858100afa214c38266284bd148fa210c391f87038d0c699f8c3371666628c54498a080430e07e180dc2819840130601e0802408040003f 11 5 12 6 1 6
def s3T := dagTraceTags s3M 230 (dagTagBases s3W 0xffffffffffffffffffe000000000000000000063e01e0ffffff0000007fffff00000000000007ffffffffffffc000001407c663fe0003fff801000003fffffe0000001ffffffffc0000fff800081c017e07f00ff81f83ff000fffe007fff8007ffc00000fffffff1ffedc0f92041e3c301ff1ef03fe3f007fffc01ffff80ffc003fe00f83fc008e00270e478fb8713e238f87c3c1f070f07c061c3e0f80f0783ffffff3003e1e2691309927ff 0x4d31128cc63123318c000000210000000400201e9097cf5366a0000007aab320000000000108512318630cc660001040b1293e97a0000d5b001000003ebb5ac1229090b3631a5380804e7220c53b5b05a07f00ca81f0041000548a0226230022a94040082311a4a0c290494804012243004e14b00aa130214ad40463dd84ad5092eb125a1683616f6830a4185b8712e2185a18160b85094551414170c92584a0b131d4cb6b61a26913099216a 230) 8 s3D
def s3S := dagTrace s3M s3W 8 s3D
def s3E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s3B := dagMoves s3E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3O : DagMovesOK s3M s3G 128 s3B := dagMovesOfCheck (by decide +kernel)
def s3Y := dagCheckNode s3M s3G s3H (dagKnownCloses s3G s3C) 32 s3S s3B s3L s3A s3T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3R : dagCheckRoots s3M s3G s3H (dagKnownCloses s3G s3C) s3V (dagRef 32 s3S s3B s3L 0) s3W 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3P0 : treeBlock 0 8 s3Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3P8 : treeBlock 8 8 s3Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3P16 : treeBlock 16 8 s3Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3P24 : treeBlock 24 8 s3Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3N : treeBlock 0 32 s3Y = true := (@treeBlock_merge 0 16 16 s3Y (@treeBlock_merge 0 8 8 s3Y s3P0 s3P8) (@treeBlock_merge 16 8 8 s3Y s3P16 s3P24))
theorem s3U : Known s3C := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2K) s1K) s0K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3K : Lower s3M s3W s3G 9 := by
  apply lowerDag _ _ _ _ s3O _ _ _ s3U _ s3R s3N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3W; decide +kernel
  · decide +kernel
  · simp only [s3C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s4M : Nat := 0x55555555555555555555555555555555
def s4G : Nat := 0x55555554555055505555000040400000
def s4W : List Nat := [0x44444444444444444444444444444444, 0x50505050505050505050505050505050, 0x55005500550055005500550055005500, 0x55550000555500005555000055550000, 0x55555555000000005555555500000000, 0x55555555555555550000000000000000]
def s4F : Nat × List Nat × Nat × Nat := (s4M, s4W, 8, s4G)
def s4C : List (Nat × List Nat × Nat × Nat) := []
def s4H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[22, 48, 68, 72, 98, 22, 22, 22, 22, 22, 22, 22, 26, 28, 46, 82, 96, 26, 26, 26, 26, 26, 26, 26], rfl⟩
def s4V := unpackWitnesses s4W [11284, 273426, 561216, 797702, 1073168, 1345540]
def s4A : Nat × Nat := (0x111a8146a201a05868151a04068041a0c066211985c66121984466031988064161904c6410190086420188546213188406201188a45e0e178345e07178a05c0c170285c06170a05a21168305a09168145a2916080580e16034580816010582815884560a158245603158a454201503854081500854211385c4e06138144e03138804c16130384c07130104c02130a44a20128544a0d1281c4a04128044a28120844814120304806120144800120a446201184c4607118084601118a0442111048440a1101844031100044160f8543e130f8383e0d0f81c3e170f0503c120f0303c0a0f0183c170e8503a110e8303a090e8143a160e05438100e038380d0e02038040e05c36120d844360a0d82436030d85834130d040340e0d02034020d0a432150c84c32100c83432080c80432280c05030120c044300c0c02830090c0003017078301e0a078241e06078141e030784c16080581c160205804160e1883444300583462171205c44170c05c622912038480d120a4440e110a4300e0c0343017058a46230120c044300c0a4160e0583416291c8c070281c05c6e161b0546a301a0506813198c06412190846211188385c29168345a28160305829158a0540a1501c4e06130844a051288048041208446031188044021105c3e160f0383c150e8343a140e03038130d848340a0d04432090c84030080c0381e0d0781c1e0a058241603058c062, 230)
def s4D (i : Nat) := decodeNode 3 15 0x639fd10e1c192c2c7c5884b10131d2628402081f8 i
def s4L := dagLookupLinks 0xb0b0b0b0a1a0a0a0a0a01901 0x28c713e888c383c96198f8ac424620198e88c502010003f 8 4 12 4 1 5
def s4T := dagTraceTags s4M 230 (dagTagBases s4W 0xffffffffffffffffffffffc000000000000000377e1c3fffffff800007fffff80000000000000000fffffffffffff000930748fff80001fff81000001fffffff0000000003fffffffffffffffc881e3f801fe007ffffbf80007ffff003fffffe000ffffff8000000fe008e0201f07c7e1fc07001ffc1fe003ffffe0007fffffc001ffe0003ffd90625c6390f87f0e1fb07e0ff87c0f83e07f01f80fc0fc07e07f00fffb100c7949b25993267f 0x218421118c318841830618000000000102000008251f3894ac5500000675ce700000001081020410e38e3871c38708102f00b85fe80001ab501000001dd6bad6011224412061861c30d1a39c2343fd1e801fe00152bb1690843a94d011cf1e3c204df5d76c122448cc4df6b831d0546a1fc070106b48a6020a56ba1021c7adae091aea4092ada3d2a086290382f0e16b23646d82e45c3625d456a26e0ad256875129755fb5c5949b259932636 230) 7 s4D
def s4S := dagTrace s4M s4W 7 s4D
def s4E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s4B := dagMoves s4E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4O : DagMovesOK s4M s4G 128 s4B := dagMovesOfCheck (by decide +kernel)
def s4Y := dagCheckNode s4M s4G s4H (dagKnownCloses s4G s4C) 11 s4S s4B s4L s4A s4T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4R : dagCheckRoots s4M s4G s4H (dagKnownCloses s4G s4C) s4V (dagRef 11 s4S s4B s4L 0) s4W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4P0 : treeBlock 0 8 s4Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4P8 : treeBlock 8 3 s4Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4N : treeBlock 0 11 s4Y = true := (@treeBlock_merge 0 8 3 s4Y s4P0 s4P8)
theorem s4U : Known s4C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4K : Lower s4M s4W s4G 8 := by
  apply lowerDag _ _ _ _ s4O _ _ _ s4U _ s4R s4N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4W; decide +kernel
  · decide +kernel
  · simp only [s4C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s5M : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def s5G : Nat := 0xf0f0f0c0f000f000f0f0a0008000800
def s5W : List Nat := [0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 0xf000f000f000f000f000f000f000f00, 0xf0f00000f0f00000f0f00000f0f0000, 0xf0f0f0f000000000f0f0f0f00000000, 0xf0f0f0f0f0f0f0f0000000000000000]
def s5F : Nat × List Nat × Nat × Nat := (s5M, s5W, 8, s5G)
def s5C : List (Nat × List Nat × Nat × Nat) := []
def s5H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 41, 48, 72, 98, 11, 11, 11, 11, 11, 11, 11, 25, 26, 35, 42, 83, 97, 25, 25, 25, 25, 25, 25], rfl⟩
def s5V := unpackWitnesses s5W [5642, 267785, 529923, 811040, 1069577, 1347592]
def s5A : Nat × Nat := (0x109a41269309a08068151a04068041a0c0632998c84632098c44631098c066329188866220188406201188a45b2896c865b0d16c325b0996ca65a28168845a0c168245a05168a6592816482590c164225904964a4582896080580d16032580816010582992c844b2092c144b0492c064b29128864a20128544a0d128104a01128c24928924864920124324904124024930120a04821120824814120304805120124800120543b118ec343b0c8ec263b140e8443a0c0e8243a050e85039108e43039088e41239150e040380d0e03238080e01038298cc4433108cc2433088cc0633290c85432118c840320d0c82632080c80432308c4a231118c440310c8c42631080c40231300c0a030140c04430108c03030090c02230000c0502b110ac422b050ac122b018ac4029040a402292986c301b0906c221b0506c121b0186c860b0982c100b0102c020b0c9884648298a4346229920a6300d0a4c20b29988c2481512034480c920c230150c046300d0c032302982cc262151884662308a45429118a432291502c460b0d02c320b299cca472309c4a271301c0a070151a8c269301a050683098c86631198cc0622118844622996ca45a0d168a2590c964a0580c160864b21128144a209241249201201048150e8343a0c8e450380c0e04633098cc4432090c84231088c44030080c0542b118ac5029108a412290d06c321b0986c140b0482c060b, 230)
def s5D (i : Nat) := decodeNode 3 15 0x6793d10e1c19323258588098a10422034402081f8 i
def s5L := dagLookupLinks 0xb0b0b0b0b0b0b0a1a0a01901 0x28cf13e888c383c991a4b0ac4043141821080682010003f 8 4 12 4 1 5
def s5T := dagTraceTags s5M 230 (dagTagBases s5W 0xffffffffffffffffff800000000000000000363e0700fffffffc000003ffff80000000000001fffffffffffffff000b687dfc3fffc000ffffc000001ffffff00000007ffffffffffff803f80101f000fc00fe03ffe0e3f8007ffffffffffffffffff00000001fffff6b7823fc0f03ffff807ff01fffffe000fff80007fe003fff00007e3ffe4600f0fc23fe1c31e18ff07f07e07e03f01fc01f07c0fc03fc01fffff230023fec4e264c2667ff 0x31e39c71c70e3878f0000002080c0c0002040b710c80fdb6d5a8000002b461000000001102218c63061c2c2e1c400041671fb0afb400095578000821bedb6e82224441cc63a68e4e47003c22fa63813d400fe01aaa0e128000c28a3461c183d6ad6d01202091324c4923ac96c0900a95f8057608d736d7048d7690227560a35ed24122a2ae9faceb6ec21be1c31e18b782b43705692b41d444b02c4ac93b42459979edcd76d6c4e264c2662db 230) 7 s5D
def s5S := dagTrace s5M s5W 7 s5D
def s5E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s5B := dagMoves s5E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5O : DagMovesOK s5M s5G 128 s5B := dagMovesOfCheck (by decide +kernel)
def s5Y := dagCheckNode s5M s5G s5H (dagKnownCloses s5G s5C) 11 s5S s5B s5L s5A s5T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5R : dagCheckRoots s5M s5G s5H (dagKnownCloses s5G s5C) s5V (dagRef 11 s5S s5B s5L 0) s5W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5P0 : treeBlock 0 8 s5Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5P8 : treeBlock 8 3 s5Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5N : treeBlock 0 11 s5Y = true := (@treeBlock_merge 0 8 3 s5Y s5P0 s5P8)
theorem s5U : Known s5C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5K : Lower s5M s5W s5G 8 := by
  apply lowerDag _ _ _ _ s5O _ _ _ s5U _ s5R s5N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5W; decide +kernel
  · decide +kernel
  · simp only [s5C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s6M : Nat := 0xa00aa00a50055005a00aa00a50055005
def s6G : Nat := 0xa00aa00850005000a00aa00040000000
def s6W : List Nat := [0x80088008400440048008800840044004, 0xa000a00050005000a000a00050005000, 0xa00a000050050000a00a000050050000, 0xa00aa00a00000000a00aa00a00000000, 0xa00aa00a500550050000000000000000]
def s6F : Nat × List Nat × Nat × Nat := (s6M, s6W, 8, s6G)
def s6C : List (Nat × List Nat × Nat × Nat) := []
def s6H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30, 45, 49, 76, 99, 30, 30, 30, 30, 30, 30, 30, 14, 28, 35, 82, 97, 14, 14, 14, 14, 14, 14, 14], rfl⟩
def s6V := unpackWitnesses s6W [15388, 277522, 539662, 809484, 1087500]
def s6A : Nat × Nat := (0x71cc0073061c40471281bc386f091bc006f291b4206d011b420630618cc25e11978005e10970045c10938204e09130c23f280fc843f000fca43d200f4043d200cc1833210c4a42f200bc202f280b4842d090b4801e10878c27f281fc847f119fc387f091fc1c7f291f4807d109f4207d061f48073109cc2073011cc8471119c43871091c40071291bc806f109bc186f011bca06d211b4466d0e1b41c6d001b4a0630918c006320178205e06178045e30970845c091701c5c00170c24e28138464e0e138244e00138424c08130044c290fc423f080fc183f010fcc23d280f4463d090f41c3d000f4c233280cc84330e0cc1c33000cc8031060c40431308bc842f0e0bc242f000bc802d080b4042d28078841e00078a47f309f4a07d0e1f4c273281cc8473119cc2473291c48071109c42071309bc846f119bc1c6f201b4426d061b480631098c046328178845e0e178245e07178a45c20170205c06170a44e20138184e01138a04c21130004c118fc383f090fc1c3f108f4203d060f4a433108cc2033010cca031090c40031108bc182f010bc002d08078181e010783863290b4c21e119301c310718ca44c290c4461e2918cc24c0e1301c4c308c446310e0c4c22d118b4382d070b4a41e291ccc271281c4c26d2118ca45e28170385c211381c4e20130184c0e0f44633090cc4231080c4462f070bc422d060b4241e3098c46630e0781c1e, 230)
def s6D (i : Nat) := decodeNode 5 17 0x30e34079901cc0185d902c639601cb61c524b28079333491944804258791630881844d0206510010861c324b18c40c028531824100cc785c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def s6L := dagLookupLinks 0x9809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809808e58e08e08e08458218017e17837806e56c16636035a35a05a05a05055004e14c14c04c04a14814804803e503e001 0x7b870da4b15310233143e010f70e1ac9629620446287c021e01e3b01c74060e5901c18e3701c6d870d64b14310213143e010d00f1999a3232862020c30f17b182e0305a680b0ca158082ac3853258a1881018a1f0084e050998c128202463c478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 6 1 6
def s6T := dagTraceTags s6M 230 (dagTagBases s6W 0x3ffffe00007ffffffffffffc00000007fffffffff000004b3c03ffc00cfff807fff9ffffffffc0000fffffff1fffffc0003ffff19a8fef80ffb3c01f1ff81fffffc000ff803ffffc03fffc00ff80fffc394c3879c3e130fe7fff1ffffe00ffe3ffffffe00fffe00fe3fffff80fee571f17f87cf3c7cde371ff0783e07f07e3e07e3e3c7c3c7f878f1e3bd2600633199f 0x22101daed70c4431848c6021871313773324c6660110031b247fa80080006a40003208882100214445100800922a48000222080614d850055303b406905a26911a126422ca8a280ca5a6400b5446558261a8969c2a12a4080004001420410c0842010432200200120a2414804518326015828e4a89254c61b80ea2d217146271454541e1c15c4ab1288afe52e331995 230) 7 s6D
def s6S := dagTrace s6M s6W 7 s6D
def s6E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s6B := dagMoves s6E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6O : DagMovesOK s6M s6G 128 s6B := dagMovesOfCheck (by decide +kernel)
def s6Y := dagCheckNode s6M s6G s6H (dagKnownCloses s6G s6C) 62 s6S s6B s6L s6A s6T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6R : dagCheckRoots s6M s6G s6H (dagKnownCloses s6G s6C) s6V (dagRef 62 s6S s6B s6L 0) s6W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6P0 : treeBlock 0 8 s6Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6P8 : treeBlock 8 8 s6Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6P16 : treeBlock 16 8 s6Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6P24 : treeBlock 24 8 s6Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6P32 : treeBlock 32 8 s6Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6P40 : treeBlock 40 8 s6Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6P48 : treeBlock 48 8 s6Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6P56 : treeBlock 56 6 s6Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6N : treeBlock 0 62 s6Y = true := (@treeBlock_merge 0 32 30 s6Y (@treeBlock_merge 0 16 16 s6Y (@treeBlock_merge 0 8 8 s6Y s6P0 s6P8) (@treeBlock_merge 16 8 8 s6Y s6P16 s6P24)) (@treeBlock_merge 32 16 14 s6Y (@treeBlock_merge 32 8 8 s6Y s6P32 s6P40) (@treeBlock_merge 48 8 6 s6Y s6P48 s6P56)))
theorem s6U : Known s6C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6K : Lower s6M s6W s6G 8 := by
  apply lowerDag _ _ _ _ s6O _ _ _ s6U _ s6R s6N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6W; decide +kernel
  · decide +kernel
  · simp only [s6C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s7M : Nat := 0xf00f0000f00f0000f00f0000f00f
def s7G : Nat := 0xf00c0000f0000000a00000008000
def s7W : List Nat := [0xa00a0000a00a0000a00a0000a00a, 0xc00c0000c00c0000c00c0000c00c, 0xf0000000f0000000f0000000f000, 0xf00f000000000000f00f00000000, 0xf00f0000f00f0000000000000000]
def s7F : Nat × List Nat × Nat × Nat := (s7M, s7W, 7, s7G)
def s7C : List (Nat × List Nat × Nat × Nat) := []
def s7H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[15, 45, 76, 98, 15, 15, 15, 15, 15, 15, 15, 15, 13, 35, 46, 67, 97, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def s7V := unpackWitnesses s7W [7694, 269837, 531971, 809485, 1087500]
def s7A : Nat × Nat := (0x109b81a6e019b8006e211b4446d071b4066d001b4866c119b0046c009b058630718c1a630018c186200988c04f1613c444f1093c004f30938464e10138024e17134464d10134044d11130424c01930c02f210bc822f000bc802d010b4800f1003cc06f211bc826f161bc446f109bc1c6f069bc066f309b8866e201b8466e101b8186e011b8866d201b45c6d119b4406d061b4026d211b0826c111b0426c071b01a6c001b080631718c40630118c0263209885862109881c620198800623093c804f1713c464f0613c044f0093cc04e20938584e111381a4e01938004e30134844d16134424d07134064d00134404c01130024c308bc862f100bc182f010bc022f300b4822d110b41c2d018b4002d2103c820f1603c440f1083c000f309bc866f171bc466f301b8846e161b8446e071b8c06d209b4586d109b41a6d309b0806c171b0406c061b0c0632118c82631118c42630198c80621018804622113c824f0713c1a4f0193c864e201385c4e06138044e30934864d20134184d00934c04c21130824c161301c4c00130582f110bc422f070bc1a2f018bc402d060b4022d0603c040f0083c1a6211930862d3083cc24c219305c4c30988866217188466206930c22d170b4462d2183c5c0f1183c5c6e309b4c06c161b0c2632198c466330188846211188864f211381c4e209341a4d20130184c170bc462f160b4422d0703c060f068b41a0f, 230)
def s7D (i : Nat) := decodeNode 3 15 0xcc2e1c192c2c404c5081b101a2012402080f8 i
def s7L := dagLookupLinks 0xa0a0a0a0a0919090901801 0x126608c383c9619880a6284036180d080242010001f 8 4 12 4 1 5
def s7T := dagTraceTags s7M 230 (dagTagBases s7W 0x3ffffffff807fffffffffffffffc0000ffffffffffff80067f81ffff00ffffe0001f9ffffffffff000000fff03ffffffc00001ff143dc7fe03cbffe07ffffffffffffe003ffffffffffffffe00ffffffffbf0ffe07ffff007fff01e7fffe0007fffffc00fc0fffe007ffff001f8f23c3c7fc3343e1e7c3c7fffc07f01f03f80fe3fffff07c1f8f83e07ff9807e9c4cff 0x2100420075703860c1083060c030c30cc631c4c639c0001ec48db6a0084241eeed03389870c318b162c4a283aed6b4c804849c40b6ddfda03c1081d2020000981120c850a1428041082294a00318434ca412a52015ab2f72044da88955362a28634293248e91d6022a6b5424a84cdcfc37c33385a48b519012f449541aa4a61471492d02e0585c324164fedda9c4c57 230) 6 s7D
def s7S := dagTrace s7M s7W 6 s7D
def s7E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s7B := dagMoves s7E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7O : DagMovesOK s7M s7G 128 s7B := dagMovesOfCheck (by decide +kernel)
def s7Y := dagCheckNode s7M s7G s7H (dagKnownCloses s7G s7C) 10 s7S s7B s7L s7A s7T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7R : dagCheckRoots s7M s7G s7H (dagKnownCloses s7G s7C) s7V (dagRef 10 s7S s7B s7L 0) s7W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7P0 : treeBlock 0 8 s7Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7P8 : treeBlock 8 2 s7Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7N : treeBlock 0 10 s7Y = true := (@treeBlock_merge 0 8 2 s7Y s7P0 s7P8)
theorem s7U : Known s7C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7K : Lower s7M s7W s7G 7 := by
  apply lowerDag _ _ _ _ s7O _ _ _ s7U _ s7R s7N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7W; decide +kernel
  · decide +kernel
  · simp only [s7C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s8M : Nat := 0x50055005500550055005500550055005
def s8G : Nat := 0x50055004500050005005000040000000
def s8W : List Nat := [0x40044004400440044004400440044004, 0x50005000500050005000500050005000, 0x50050000500500005005000050050000, 0x50055005000000005005500500000000, 0x50055005500550050000000000000000]
def s8F : Nat × List Nat × Nat × Nat := (s8M, s8W, 7, s8G)
def s8C : List (Nat × List Nat × Nat × Nat) := []
def s8H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30, 48, 76, 98, 30, 30, 30, 30, 30, 30, 30, 30, 28, 46, 82, 96, 28, 28, 28, 28, 28, 28, 28, 28], rfl⟩
def s8V := unpackWitnesses s8W [15388, 277522, 539662, 811024, 1087500]
def s8A : Nat × Nat := (0x11c0a06e0e1b8246e001b8a46c081b0046c08188186230178585e11178005e17170405c01170404e08138444c09130c03e280f8843e000f8a43c200f0043c200c81832210c01c3020078401e301f8a07e211f8587e111f8387e091f81c7e291f0807c171f0407c081f0187c201c85c72101c82072011c88470161c044700e1c02470001c0a46e201b8406e061b8046e281b0846c111b0386c071b0006c281885862091881c6200188805e17178205e06178045e30170845c16170245c07170005c30138a04e16138444e0e138244e00138404c08130044c290f8403e080f8183e010f8c03c280f0443c090f01c3c000f0c032280c88432160c83832070c80032200c01830010c0a01e21078581e11078001e291f85c7e301f0a07c161f0387c301c8a072211c84472091c8a470201c04070081c0c06e211b8586e111b81c6e201b05c6c101b0186c20188406201188a05e21178385e091781c5e29170805c08170185c29138804e17138184e01138a04c21130584c07130004c160f8443e0e0f8243e070f85c3c100f0203c060f0a432170c84032080c80432280c05830110c02430000c0201e06078041e0e188c01e291305c4c290c05c30291885c6230130384c300c03830290785c1e291c8c070281c05c6e301b0586c21188446229178a05c0e170844e07138804c061305c3e160f0383c110c82432100c02030090781c1e30188381e, 230)
def s8D (i : Nat) := decodeNode 1 13 0x30e325962098a402203e i
def s8L := dagLookupLinks 0x30c30c30341 0x5c38492c362023141008001f 6 3 12 3 1 4
def s8T := dagTraceTags s8M 230 (dagTagBases s8W 0x3ffffe000fffffffffffffffc000000fffffffffffc00000b3c3fff802ffc007ff3fffffffffe00000fffff83ffffff80000ffffe23ccff01fca00fe1fffffffff80007ff003fffffffffe001ff003fffff4c3f8387fd7f3ffff0ffff001ffc1fffffffe007ff007fc7ffffff801dc331cffc35e3f19e33ff03e07c0ffc0fe3e07f1fc3e1f0ff0f83e1f07c30e4e64cf 0x110801daae0c2106308430c02187098b3998898cc60010806aabab5002003b5400660c63042108a2c44512019a9159900084c631815695d01a89da00a900468843424a1044ca8a241095320016a840c5294aa5a8381592052000505494282194a28a01043911300154144c6aca10a555142bc16542a654c2ba13545a325614627122ac0f0b42b8aa9719313f0e4e64cc 230) 6 s8D
def s8S := dagTrace s8M s8W 6 s8D
def s8E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s8B := dagMoves s8E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8O : DagMovesOK s8M s8G 128 s8B := dagMovesOfCheck (by decide +kernel)
def s8Y := dagCheckNode s8M s8G s8H (dagKnownCloses s8G s8C) 6 s8S s8B s8L s8A s8T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8R : dagCheckRoots s8M s8G s8H (dagKnownCloses s8G s8C) s8V (dagRef 6 s8S s8B s8L 0) s8W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8P0 : treeBlock 0 6 s8Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8N : treeBlock 0 6 s8Y = true := s8P0
theorem s8U : Known s8C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8K : Lower s8M s8W s8G 7 := by
  apply lowerDag _ _ _ _ s8O _ _ _ s8U _ s8R s8N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8W; decide +kernel
  · decide +kernel
  · simp only [s8C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s9M : Nat := 0xf00ff00ff00ff00ff00ff00ff00ff00f
def s9G : Nat := 0xf00ff00cf000f000f00fa000c0008000
def s9W : List Nat := [0xa00aa00aa00aa00aa00aa00aa00aa00a, 0xc00cc00cc00cc00cc00cc00cc00cc00c, 0xf000f000f000f000f000f000f000f000, 0xf00f0000f00f0000f00f0000f00f0000, 0xf00ff00f00000000f00ff00f00000000, 0xf00ff00ff00ff00f0000000000000000]
def s9F : Nat × List Nat × Nat × Nat := (s9M, s9W, 9, s9G)
def s9C : List (Nat × List Nat × Nat × Nat) := [s6F, s7F, s8F]
def s9H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[15, 30, 45, 48, 76, 98, 15, 15, 15, 15, 15, 15, 29, 35, 46, 83, 97, 29, 29, 29, 29, 29, 29, 29], rfl⟩
def s9V := unpackWitnesses s9W [7694, 269837, 531971, 801806, 1071629, 1349644]
def s9A : Nat × Nat := (0x161b4426d069b4c26c201b05c6c101b0186c3018ca6632118c82631118c42630198ca4622198880621018804622917ca25f2197c3a5f0997ca65e28178845e0e178245e07178a65d28174825d0e174225d06974a45c28970805c0e970205c06170a64f2113c824f0713c1a4f0193ca44e21938804e17138184e01138c24d28934864d201343a4d06134024d30130a04c21130824c16130384c071301a4c001305c3f118fc3a3f098fc583e110f8383e090f81c3e160f4423d0e0f4223d068f45c3c100f03a3c080f0183c298cc4433108cc2433088cc0633290c85c32118c84032098c82032010c8c231288c44631100c43a31098c42031008c4c030280c05830110c042300e0c02430088c00030160bc442f108bc1c2f068bc062f100b4182d008b4a61f0e07c241f0887c1c1f0687c061f29078261e08078181e01078860f0983c180f0103c020f0e988c21e11930a62d29930a63011878c20f29988c24c171303a4c308c05c30118c03a3029878a60f309885c6211988c22d170b4462d0e8b45c1e0e8785c0f1183c3a0f299cca472309c4a271301c0a070171b8c26d301b0586c3098c86631198cc0622118844622997ca45e289743a5d28170385c2193c844e07138824d06934804c061305c3e0e8f4583c0e0f04633098cc4432090c84231088c44030080c05c2f118bc582d108b41a2d0e87c261f0e078241e070781c0f0683c060f, 230)
def s9D (i : Nat) := decodeNode 5 17 0x19467d12269106407b1a3cc71e038ff48719e38c71a020cf445e1c2c0456c92a334480824ca8f29063402fa20f0e06c403f44161c0a4b0467a231410040bd143e881c430e1f870e4387016430b1f858dc2c6616210b1004d0c267e1337099984c7c26361315098a04108207e0 i
def s9L := dagLookupLinks 0xf41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83c0f80f01d8781f00e01c0342661bc968ac0d6198b2863146088308600c00708b181a801 0x3232834698c7d113c961e62063e889a4b0eb101934260690bd901731a2d31c58038afd21519e2931c500209fd11361c1c6202e684940452324a33344402084ca904a41f3403de88770e0e3101634237e886b0e0cc961833d2e62858020afa294f44278864b0fc8e1c90c381ec86398fc6b1b8c63316c422988049a18833f0e66e18ccc298f8431b0662a08c5008210003f 11 5 12 6 1 6
def s9T := dagTraceTags s9M 230 (dagTagBases s9W 0xfffffffffffffffffe0000000000000000002a3c0e00fffffff8000003ffffc0000000000007fffffffffffffe0000948f3f83fffc001ffff0000000fffffe0000001ffffffffffff007ff81183e018fc00fc07ff83e3fc003fffffffffffffffff00000003ffffff7b70c7fc0f03fffe01fff00fffffe001ffe0001ff003ffe0000fc7ffff0e03e1fc23fc3847863ff83f83e07e07e07f00783e0fc07f803fffc1f1100479ec4e2c98999fc7 0x18f1ce71c71c71e3c000002081818000408417723900fdb6eb500000035a3080000000240886631861c585c3880000636e3f58afb4001555e0000410dedb6d04091106631a68c9c8e0078e227247029d400fc02aa83c294000428a28c3060f556b501004122649844803512f4090052be015ae046b9ad7041aea4089ab0435ea48245455ce8fa9b6d6c21bc384786175c15a1f056a568751138164aca76848b32d19ffdbedaec4e2c98998bc3 230) 8 s9D
def s9S := dagTrace s9M s9W 8 s9D
def s9E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s9B := dagMoves s9E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9O : DagMovesOK s9M s9G 128 s9B := dagMovesOfCheck (by decide +kernel)
def s9Y := dagCheckNode s9M s9G s9H (dagKnownCloses s9G s9C) 51 s9S s9B s9L s9A s9T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9R : dagCheckRoots s9M s9G s9H (dagKnownCloses s9G s9C) s9V (dagRef 51 s9S s9B s9L 0) s9W 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9P0 : treeBlock 0 8 s9Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9P8 : treeBlock 8 8 s9Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9P16 : treeBlock 16 8 s9Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9P24 : treeBlock 24 8 s9Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9P32 : treeBlock 32 8 s9Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9P40 : treeBlock 40 8 s9Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9P48 : treeBlock 48 3 s9Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9N : treeBlock 0 51 s9Y = true := (@treeBlock_merge 0 32 19 s9Y (@treeBlock_merge 0 16 16 s9Y (@treeBlock_merge 0 8 8 s9Y s9P0 s9P8) (@treeBlock_merge 16 8 8 s9Y s9P16 s9P24)) (@treeBlock_merge 32 16 3 s9Y (@treeBlock_merge 32 8 8 s9Y s9P32 s9P40) s9P48))
theorem s9U : Known s9C := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8K) s7K) s6K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9K : Lower s9M s9W s9G 9 := by
  apply lowerDag _ _ _ _ s9O _ _ _ s9U _ s9R s9N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9W; decide +kernel
  · decide +kernel
  · simp only [s9C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s10M : Nat := 0xf0f00000f0f00000f0f00000f0f
def s10G : Nat := 0xf0c00000f0000000a0000000800
def s10W : List Nat := [0xa0a00000a0a00000a0a00000a0a, 0xc0c00000c0c00000c0c00000c0c, 0xf0000000f0000000f0000000f00, 0xf0f0000000000000f0f00000000, 0xf0f00000f0f0000000000000000]
def s10F : Nat × List Nat × Nat × Nat := (s10M, s10W, 7, s10G)
def s10C : List (Nat × List Nat × Nat × Nat) := []
def s10H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 41, 72, 98, 11, 11, 11, 11, 11, 11, 11, 11, 9, 35, 42, 67, 97, 9, 9, 9, 9, 9, 9, 9], rfl⟩
def s10V := unpackWitnesses s10W [5642, 267785, 529923, 807433, 1085448]
def s10A : Nat × Nat := (0x109a8126a019a8006a211a44469051a40669001a48668119a00468009a050630518c12630018c106200988c04b1412c444b1092c004b30928464a10128024a15124464910124044911120424801920c02b210ac822b000ac8029010a4800b1002cc06b211ac826b141ac446b109ac146b049ac066b309a8866a201a8466a101a8106a011a88669201a45469119a44069041a40269211a08268111a04268051a01268001a080631518c40630118c02632098850621098814620198800623092c804b1512c464b0412c044b0092cc04a20928504a11128124a01928004a301248449141244249051240649001244048011200248308ac862b100ac102b010ac022b300a48229110a41429018a400292102c820b1402c440b1082c000b309ac866b151ac466b301a8846a141a8446a051a8c069209a45069109a41269309a08068151a04068041a0c0632118c82631118c42630198c80621018804622112c824b0512c124b0192c864a20128544a04128044a30924864920124104900924c04821120824814120144800120502b110ac422b050ac122b018ac4029040a402290402c040b0082c12621192086293082cc24821920544830988866215188466204920c229150a446292182c540b1182c546a309a4c068141a0c2632198c466330188846211188864b21128144a209241249201201048150ac462b140a442290502c060b048a4120b, 230)
def s10D (i : Nat) := decodeNode 3 15 0xcc2e1c192c2c404c5081b101a2012402080f8 i
def s10L := dagLookupLinks 0xa0a0a0a0a0919090901801 0x126608c383c9619880a6284036180d080242010001f 8 4 12 4 1 5
def s10T := dagTraceTags s10M 230 (dagTagBases s10W 0x3ffffffff807fffffffffffffffc0000ffffffffffff80067f81ffff00ffffe0001f9ffffffffff000000fff03ffffffc00001ff143dc7fe03cbffe07ffffffffffffe003ffffffffffffffe00ffffffffbf0ffe07ffff007fff01e7fffe0007fffffc00fc0fffe007ffff001f8f23c3c7fc3343e1e7c3c7fffc07f01f03f80fe3fffff07c1f8f83e07ff9807e9c4cff 0x2100420075703860c1083060c030c30cc631c4c639c0001ec48db6a0084241eeed03389870c318b162c4a283aed6b4c804849c40b6ddfda03c1081d2020000981120c850a1428041082294a00318434ca412a52015ab2f72044da88955362a28634293248e91d6022a6b5424a84cdcfc37c33385a48b519012f449541aa4a61471492d02e0585c324164fedda9c4c57 230) 6 s10D
def s10S := dagTrace s10M s10W 6 s10D
def s10E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s10B := dagMoves s10E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10O : DagMovesOK s10M s10G 128 s10B := dagMovesOfCheck (by decide +kernel)
def s10Y := dagCheckNode s10M s10G s10H (dagKnownCloses s10G s10C) 10 s10S s10B s10L s10A s10T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10R : dagCheckRoots s10M s10G s10H (dagKnownCloses s10G s10C) s10V (dagRef 10 s10S s10B s10L 0) s10W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10P0 : treeBlock 0 8 s10Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10P8 : treeBlock 8 2 s10Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10N : treeBlock 0 10 s10Y = true := (@treeBlock_merge 0 8 2 s10Y s10P0 s10P8)
theorem s10U : Known s10C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10K : Lower s10M s10W s10G 7 := by
  apply lowerDag _ _ _ _ s10O _ _ _ s10U _ s10R s10N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10W; decide +kernel
  · decide +kernel
  · simp only [s10C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s11M : Nat := 0x50500505505005055050050550500505
def s11G : Nat := 0x50500504505005005050000040400000
def s11W : List Nat := [0x40400404404004044040040440400404, 0x50000500500005005000050050000500, 0x50500000505000005050000050500000, 0x50500505000000005050050500000000, 0x50500505505005050000000000000000]
def s11F : Nat × List Nat × Nat × Nat := (s11M, s11W, 7, s11G)
def s11C : List (Nat × List Nat × Nat × Nat) := []
def s11H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[22, 52, 72, 84, 98, 22, 22, 22, 22, 22, 22, 22, 28, 42, 66, 96, 28, 28, 28, 28, 28, 28, 28, 28], rfl⟩
def s11V := unpackWitnesses s11W [11284, 299072, 535554, 813076, 1085448]
def s11A : Nat × Nat := (0x111f0147c001f050760e1d81476001d85474041d004740e1a8006a0a1a004680a188106230178505e11178005e15170405c01170545610158105614150445405150404a0a1284448300f8843e000f8803c010f08036040d8143420078401e14058c07e211f8507e111f8387e051f8807c151f0407c0a1f0107c201d85476101d82876011d88474141d044740e1d00074201a8406a041a8046a211a044680e1a01468001a0506205188006220178545e0a178105e01178c05c21170505c05170005c3015844560e158145600158405404150045430128504a11128384a0012840480a1200448100f8283e040f8043e300f0443c050f0003c300d88436140d83836050d80036200d01034010d0841e14078441e000788016100581016151f8c07c141f0387c301d88476111d88074101d02874301a8846a141a8446a051a88068151a04068041a0806210188046221178385e05178805c0a170105c20158285601158005420128544a04128044a14120144800120503e110f8383e050f8543c100f0283c040f05436100d82836010d85034110d0003415078281e04078041e110581416000583862151508434300585448150d0541615188c0542115038543012084480e120c0340e0d084160e058c074151a8c068141a044620e170845620150285421128144a201201048150f8503c0e0f04436100d028340e078141e0a0580416301888462, 230)
def s11D (i : Nat) := decodeNode 3 15 0xc7361c192c2c404cc898f13152628402080f8 i
def s11L := dagLookupLinks 0xa0a0a0a091909090901801 0x126388c383c9619880a664431e198a88c502010001f 8 4 12 4 1 5
def s11T := dagTraceTags s11M 230 (dagTagBases s11W 0x3fffffffc007ffffffffffffff000000fffffffffe0000064fe1fff003ffff0000ff1ffffffff0000003fffe03fffff00007fff014a067c03f0fff03ffe3fffffffc003ffff00ffffffffc003ff01fffffbb71f0f0ffce03cfe07f8dffc00ff8ffc03fffc01e3c0ff8fc3fff80f010383a3f8c078cfc71b9bfe0f83c1fe0f8f8f0fc7f8e3e1f8ef1e1e3fc980694c93f 0x200035261084220218808008c2444d3112488000000186d546a0039100edb58076318c44445313923280cbaab320012666688bf247c0360820a80008000421080808020124010001040012400444104012a0902685da149680325a50a236518c94088e486c02a8641b5cc4a59e4aaa178c31510ac65242a84d07492a51211648d08616868254b12a737a4494c915 230) 6 s11D
def s11S := dagTrace s11M s11W 6 s11D
def s11E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s11B := dagMoves s11E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11O : DagMovesOK s11M s11G 128 s11B := dagMovesOfCheck (by decide +kernel)
def s11Y := dagCheckNode s11M s11G s11H (dagKnownCloses s11G s11C) 10 s11S s11B s11L s11A s11T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11R : dagCheckRoots s11M s11G s11H (dagKnownCloses s11G s11C) s11V (dagRef 10 s11S s11B s11L 0) s11W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11P0 : treeBlock 0 8 s11Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11P8 : treeBlock 8 2 s11Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11N : treeBlock 0 10 s11Y = true := (@treeBlock_merge 0 8 2 s11Y s11P0 s11P8)
theorem s11U : Known s11C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11K : Lower s11M s11W s11G 7 := by
  apply lowerDag _ _ _ _ s11O _ _ _ s11U _ s11R s11N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11W; decide +kernel
  · decide +kernel
  · simp only [s11C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s12M : Nat := 0x90900909909009099090090990900909
def s12G : Nat := 0x90900908909009009090080080800800
def s12W : List Nat := [0x80800808808008088080080880800808, 0x90000900900009009000090090000900, 0x90900000909000009090000090900000, 0x90900909000000009090090900000000, 0x90900909909009090000000000000000]
def s12F : Nat × List Nat × Nat × Nat := (s12M, s12W, 7, s12G)
def s12C : List (Nat × List Nat × Nat × Nat) := []
def s12H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 23, 52, 72, 84, 99, 11, 11, 11, 11, 11, 11, 28, 35, 40, 67, 96, 28, 28, 28, 28, 28, 28, 28], rfl⟩
def s12V := unpackWitnesses s12W [5640, 267779, 536067, 813076, 1085448]
def s12A : Nat × Nat := (0x19f010770a1ac405f119705057200fc863c3007c807f101fc287f041fc067f219f0467c001f050770e1dc0077041d006740e1ac006b0a1a006680a18c10633017c505f1197c005f10170065c1015c10571012c284b300fc863f000fc803c018f08037040dc802b0a0ac801f1007cc07f219fc507f119fc387f201f0407c0a1f0107c201dc40770a1dc0677219d05074119d03874001d0806b101ac106b019ac8668119a03868001a000632017c285f0417c065f30170865c14170005c3015c46570e15c005710150105401950c04b1412c464b0e12c004b10120284801920403f0a0fc103f018fcc03c118f0003c300dc8637140dc3837000dc8034040d00634300ac862b0e0ac002b2187c501f1187c001f2005c40170405c800b1002c280b301f0507c0e1f0c077219dc4677201d040740a1d0c06b219ac506b119ac8068101a010682018c40630198c865f0e17c805c0a170105c2015c28570195c00542012c104b0192c0048140fc463f0e0fc403c0a0f0103c100dc2837018dc0034100ac102b018ac281f0407c061f0005c000b0e18c5054119504648218d0c0171405cc00b1418cc054219503854301208648141203848300d05034118d038342185c46170e05c860b1402c460b0e02cc074301a050680e17086572015028542192c804804120503c0e0f04637100d02834140ac462b0e07c28170185c100b0182cc0632198c4663, 230)
def s12D (i : Nat) := decodeNode 1 13 0x61c64b2c4131e98a402203e i
def s12L := dagLookupLinks 0xe38e38e38381 0x6c38592c4620331e23141008001f 6 3 12 3 1 4
def s12T := dagTraceTags s12M 230 (dagTagBases s12W 0x3f1fffffff001ffffffffffff80000003fffffffc0000f0ff001ff8007e37ffff003fe7ffffff000001ffffc00ffffe000fff822203c0701fc1f7ffff03fcfe7ffff803fff807fff0fe3fe007fc3ff1e6e70fe13c7ce0bbff83cfcfe7ffc01feff01fffc03fc7e07f1f0ffc3f4443c07b8f8e61dbf1ccfcfe7ff0f0787c3c7c78f8fffc71e3e3bb8eff87800fe1213ff 0xf0800200d5588884423204004c4c8926992522000000d6c8919b00061ca1400eaa00d9118880ac9c91a82192d55a4000d2201df2b937016c1480408a8010081221011008092010200482002900a41080111222424c044086a14100814414442224a040c890860110904a41230a4d4a9838a42241c11090480a01a0e0510908a414a0030a0c089022438242d412112b 230) 6 s12D
def s12S := dagTrace s12M s12W 6 s12D
def s12E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s12B := dagMoves s12E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12O : DagMovesOK s12M s12G 128 s12B := dagMovesOfCheck (by decide +kernel)
def s12Y := dagCheckNode s12M s12G s12H (dagKnownCloses s12G s12C) 7 s12S s12B s12L s12A s12T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12R : dagCheckRoots s12M s12G s12H (dagKnownCloses s12G s12C) s12V (dagRef 7 s12S s12B s12L 0) s12W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12P0 : treeBlock 0 7 s12Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12N : treeBlock 0 7 s12Y = true := s12P0
theorem s12U : Known s12C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12K : Lower s12M s12W s12G 7 := by
  apply lowerDag _ _ _ _ s12O _ _ _ s12U _ s12R s12N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12W; decide +kernel
  · decide +kernel
  · simp only [s12C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s13M : Nat := 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0f
def s13G : Nat := 0xf0f00f0cf0f00f00f0f00a00c0c00800
def s13W : List Nat := [0xa0a00a0aa0a00a0aa0a00a0aa0a00a0a, 0xc0c00c0cc0c00c0cc0c00c0cc0c00c0c, 0xf0000f00f0000f00f0000f00f0000f00, 0xf0f00000f0f00000f0f00000f0f00000, 0xf0f00f0f00000000f0f00f0f00000000, 0xf0f00f0ff0f00f0f0000000000000000]
def s13F : Nat × List Nat × Nat × Nat := (s13M, s13W, 9, s13G)
def s13C : List (Nat × List Nat × Nat × Nat) := [s10F, s11F, s12F]
def s13H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 22, 41, 52, 72, 84, 98, 11, 11, 11, 11, 11, 29, 35, 42, 67, 97, 29, 29, 29, 29, 29, 29, 29], rfl⟩
def s13V := unpackWitnesses s13W [5642, 267785, 529923, 797698, 1069577, 1347592]
def s13A : Nat × Nat := (0x151a04068041a0c0632118c82631118c42630198c80621018804622197c3a5f21178385e05178825d0e1742a5d04974805c0e970285c0417084572095c2a570195c865620158285601158c2552195480550e954285500954c0542115082540e1502a5400150844b2092c144b0492c064b21928804a15128104a01128c2492192480490e924104900924c04821120824814120384805120124800120543f118fc3a3f140f8443e0e0f8143e140f4423d0e0f42a3d048f4543c100f03a3c0a0f0103c110dc42370a8dc0637150d84636100d82836010d8c235118d440350e8d42835008d4c034140d04434108d038340a8d00034140ac442b108ac142b048ac062b100a41029008a4381f0a87c141f0487c061f150783a1e0a078101e0107886171185c3a170a05c04170085c84161105838160a85814160185800160402c040b0082c3a621515046541192086343085886293082cc254219503a54309208648151203a48308d05434118d03a34218585416118583a16309888662151884662308a45429118a43a292182c540b1182c3a0b309d4c074151a8c269301a050683098c86631198cc0622118844620e974385c2195c8456209542a552015028542192c844a05128824904924804804120543e0e8f4503c0e0f04637110d842350a8d440340a0d0542b118ac5029108a412290e87c381e050782a170185c281601058140b0482c060b, 230)
def s13D (i : Nat) := decodeNode 6 18 0x92cc58831314c4c72f31c6cca1ac38664b1931d64c71931464cf170344fd1116403d8d0f31c3c070f31c34040cf442f0e0b0112d900734017d103c380d8803f440b0e0292c08cf8233d08cf02314080202f4507d101c43070fc1c39070e01643058fc1637058cc162105880134304cfc133704ccc131f04c6c131504c501042040fc0 i
def s13L := dagLookupLinks 0x9609609609609609609419219208a48a08818808808808808808808808808808808808808808808808808808618418218017467407217016a36a06816806046005845805615414a54a04a04814614604414403c42c8035001 0xe58a1c3143992c70c40dcc51b0043631c66c78c98f1a98e3432867870ca4b1898eb031c5e628b8021719e1c34c59e88964b103102d03459e88924b0fb101b34256c80a98d1498e2801c4e638980412fa224c383cc405cd091808a233044c8084d0107a21fc383cc4058d08efa21cc383725868cf8c99e9833c2e62858020afa294f44278864b0fc8e1c90c381ec86398fc6b1b8c63316c422988049a18833f0e66e18ccc298f8431b0662a08c5008210003f 12 5 12 6 1 6
def s13T := dagTraceTags s13M 230 (dagTagBases s13W 0xfffffffffffffffff8000000000000000001e1fc03c03ffffff8000003ffc00000000000001fffffffffffe0000004500f0ff0fff0001fffc00000ffffffff8000007fffffffff007fffff0d9c3fc003003fc07fe0fe3803ffe00001ffffffffff000003ffff8003898f000ff3c0c0ffe07f871fff807f8007fe0007f003fe000fc7ffffff0a003fc3c8fcc384618ffc7e31e1e1f81f07e01c3e0f07e03fff07e038180000ff938ac98967e67 0x1c4a446671c631c7000000010400000104001fb2232236d8eb500000034c800001040024121b318ce71e3880820803acae6be6fed00015d7800000533110c3000204123188430600618618100444404400314028a0d428016aa00208630c3d6eb5080892656d1052601355255240c02be057868a9a804ca0856a8226504272810541639664f499b9db886cc3846182b4163168f1a94b86a44c164746a28b2b47228dffdbbdbb938ac98962e63 230) 8 s13D
def s13S := dagTrace s13M s13W 8 s13D
def s13E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s13B := dagMoves s13E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13O : DagMovesOK s13M s13G 128 s13B := dagMovesOfCheck (by decide +kernel)
def s13Y := dagCheckNode s13M s13G s13H (dagKnownCloses s13G s13C) 58 s13S s13B s13L s13A s13T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13R : dagCheckRoots s13M s13G s13H (dagKnownCloses s13G s13C) s13V (dagRef 58 s13S s13B s13L 0) s13W 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13P0 : treeBlock 0 8 s13Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13P8 : treeBlock 8 8 s13Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13P16 : treeBlock 16 8 s13Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13P24 : treeBlock 24 8 s13Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13P32 : treeBlock 32 8 s13Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13P40 : treeBlock 40 8 s13Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13P48 : treeBlock 48 8 s13Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13P56 : treeBlock 56 2 s13Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13N : treeBlock 0 58 s13Y = true := (@treeBlock_merge 0 32 26 s13Y (@treeBlock_merge 0 16 16 s13Y (@treeBlock_merge 0 8 8 s13Y s13P0 s13P8) (@treeBlock_merge 16 8 8 s13Y s13P16 s13P24)) (@treeBlock_merge 32 16 10 s13Y (@treeBlock_merge 32 8 8 s13Y s13P32 s13P40) (@treeBlock_merge 48 8 2 s13Y s13P48 s13P56)))
theorem s13U : Known s13C := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12K) s11K) s10K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13K : Lower s13M s13W s13G 9 := by
  apply lowerDag _ _ _ _ s13O _ _ _ s13U _ s13R s13N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13W; decide +kernel
  · decide +kernel
  · simp only [s13C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s14M : Nat := 0x99999999000000000000000099999999
def s14G : Nat := 0x99999998000000000000000088808800
def s14W : List Nat := [0x88888888000000000000000088888888, 0x90909090000000000000000090909090, 0x99009900000000000000000099009900, 0x99990000000000000000000099990000, 0x99999999000000000000000000000000]
def s14F : Nat × List Nat × Nat × Nat := (s14M, s14W, 8, s14G)
def s14C : List (Nat × List Nat × Nat × Nat) := []
def s14H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 23, 99, 100, 104, 112, 11, 11, 11, 11, 11, 11, 7, 19, 28, 96, 7, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s14V := unpackWitnesses s14W [5640, 273939, 529923, 798215, 1099267]
def s14A : Nat × Nat := (0x3007cc07f081fc107f021fc067f099f00e7c001f0287b061ec0e7b001ec0878019e03077061dc0077041d006740e1cc1073021cc18700c1bc286f099bc006f081b0066c0e1ac206b021ac28680e19c20670419c30640c18c28630618c001f3006c081b0405cc00f0803c280b0c1fc287f099fc187f039fcc07c081f0107c021f0c07b0e1ec207b041ec067b0a1e02678061e00078301dc3877081dc0877019dc3074099d01874039d000740c1cc2873039cc0073041c00870019c0c06f0e1bc106f021bc066f0c1b0286c039b0006c0c1ac266b061ac0e6b001ac2068021a006680a19c26670619c00670819010640199020630418c08630807c101f0207c061f0a06c181b0386c001b0c05c18170005c300f0a03c260f0003c200b0202c387f0c1f0287c061f0307b099ecc0780e1e02078041e02877099dc0e77301d03874081d00874301cc2073019cc30700a1c00070061bc0e6f301b0386c041b0086c301ac106b019ac3068061a000683019c08670199c28640619000640018c301f0a07c261f0607c0e1f0e06c201b0406c061b0805c08170185c380f0403c080f0183c300b0602c000b0e18c0e70099a00e6809990c0170e1c038680e190c00b0e02c26700399026630398c38170982c0e0b0e1f030780a1d02673081c0186c041a00e670219006630e07c301b0986c28170603c0e0f0402c060b301c0c06830190c0630985c0e17, 230)
def s14D (i : Nat) := decodeNode 7 19 0x639718a241944392c76c40ecc51db142b31c56638a98a149942433c3ec5078ca0f0141ec3838054718d0d18e1a01c35870624b0c31b1831c2f268580c0b00c16c382b25854094a80c9593c286684cca098081363422650458d0861c0f92c1ec403ccd879950f3291e6503cc50799a0ec3819258318a463100c01e192782d8f0599e0b0341405028070549a066280c080180d0300e06c3805258098a413100231e0462808020161c81c380326e064cc0c968192c02c6e058cc0b158162902c4e058840b10013370266604cac09938131f0263c04c6c098a813140206e040cc0815810270203e0406c08098100f0201204020080f80 i
def s14L := dagLookupLinks 0x91024409102440910244091024409102440910240190024009002400900240090024008f063818e023808e023808e023808e023808e023418d023408d023018b062c08a06280890624089022408512140850214085021408502140850214085021408502140830a0427f09f817d05f407d01f017c01ec17b01ec07b01d077305c037001a476709903630564a58055044d1d301490d20146091413b28e813a00cc7300cb432d00b402d00a052800a0028008470180001 0x6631c6362862628656286431c6432863634616286392c62620613145c008600345d01c5f0345e028606285f31c5e31c5d6285c31c5c32857c38529354b92c4062a3762027314210085b33c5a628593285802857c384a92c3f62a36620263145602a21008506283d31c556345431c5301c3c31c52c385192c506364e6203b31e4131d3a31c353142c019250084f31c4e934396284d0304c0184bc384a92c34620243144902548019210084793c4633445328440104332443634423284163440c383f92c3e6203d3363c32a3b3293a328393142b00d230083833437c383692c3562934620223143301e210083293c3163c3033c2f0342e0282d01c2c9342b6282a040290342801c27c382692c25629246202331e223142100820c391fc381e9371d9331c92d1b92c1a637196331862b1762916627156211462013337123331132b103270f31f0e31e0d31b0c3150b3140a037090330802b070270601f0501b040130300f02009010080001f 14 6 12 7 1 7
def s14T := dagTraceTags s14M 230 (dagTagBases s14W 0x1fffffffffe03fffffffffffffff00007fffffffffe00003ee78ffc03cffffff000078ffffffffe0000003ff81fffffc00007ff8046113e0f08ffff803ff01dfffff00007fffc00ff1fffe000fff01ff1fcc583c63bd0ff81f0fc3c4eff803ff01ff00fe3c3f9e07f03f03f7c3f80c892969c2ff1e73bceefffe1f0f83c7c3e3c7ffffc61c38c38e3ffffe119f117fc7 0x300000000009011008000400000000000102202208000000110000003c224108eb7703e233198c08cc4c922275db6658410473244abb5be0f0084086b608ba2244a24522322809244d06ca104996092a19a0e84c6328009748b42e19158a294664a632a04b92362550b50962e152d3ab6969c041c4840900000a0140a8884945081204020c084082051221e07b114943 230) 7 s14D
def s14S := dagTrace s14M s14W 7 s14D
def s14E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s14B := dagMoves s14E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14O : DagMovesOK s14M s14G 128 s14B := dagMovesOfCheck (by decide +kernel)
def s14Y := dagCheckNode s14M s14G s14H (dagKnownCloses s14G s14C) 103 s14S s14B s14L s14A s14T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14R : dagCheckRoots s14M s14G s14H (dagKnownCloses s14G s14C) s14V (dagRef 103 s14S s14B s14L 0) s14W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P0 : treeBlock 0 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P8 : treeBlock 8 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P16 : treeBlock 16 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P24 : treeBlock 24 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P32 : treeBlock 32 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P40 : treeBlock 40 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P48 : treeBlock 48 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P56 : treeBlock 56 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P64 : treeBlock 64 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P72 : treeBlock 72 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P80 : treeBlock 80 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P88 : treeBlock 88 8 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14P96 : treeBlock 96 7 s14Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14N : treeBlock 0 103 s14Y = true := (@treeBlock_merge 0 64 39 s14Y (@treeBlock_merge 0 32 32 s14Y (@treeBlock_merge 0 16 16 s14Y (@treeBlock_merge 0 8 8 s14Y s14P0 s14P8) (@treeBlock_merge 16 8 8 s14Y s14P16 s14P24)) (@treeBlock_merge 32 16 16 s14Y (@treeBlock_merge 32 8 8 s14Y s14P32 s14P40) (@treeBlock_merge 48 8 8 s14Y s14P48 s14P56))) (@treeBlock_merge 64 32 7 s14Y (@treeBlock_merge 64 16 16 s14Y (@treeBlock_merge 64 8 8 s14Y s14P64 s14P72) (@treeBlock_merge 80 8 8 s14Y s14P80 s14P88)) s14P96))
theorem s14U : Known s14C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14K : Lower s14M s14W s14G 8 := by
  apply lowerDag _ _ _ _ s14O _ _ _ s14U _ s14R s14N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14W; decide +kernel
  · decide +kernel
  · simp only [s14C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s15M : Nat := 0xaa55aa550000000000000000aa55aa55
def s15G : Nat := 0xaa55aa54000000000000000088408800
def s15W : List Nat := [0x88448844000000000000000088448844, 0xa050a0500000000000000000a050a050, 0xaa00aa000000000000000000aa00aa00, 0xaa5500000000000000000000aa550000, 0xaa55aa55000000000000000000000000]
def s15F : Nat × List Nat × Nat × Nat := (s15M, s15W, 8, s15G)
def s15C : List (Nat × List Nat × Nat × Nat) := []
def s15H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 22, 98, 100, 105, 112, 11, 11, 11, 11, 11, 11, 6, 18, 29, 96, 6, 6, 6, 6, 6, 6, 6, 6], rfl⟩
def s15V := unpackWitnesses s15W [5641, 273426, 529922, 797702, 1098754]
def s15A : Nat × Nat := (0x3007cc07f081fc127f021fc047f091f40c7d001f4287b069ec0c7b001ec0879011e43276069d80076049d004740e9c81272021c81a700c9bc286f091bc006f081b4046d0e9ac206b021ac28690e99820660499832640c988286206988001f3006c081b04858c00f0803c280b0c9fc287f091fc1a7f031fcc07d081f4127d021f4c07b0e9ec207b049ec047b0a1e42479069e40079301d83a76081d80876011d83274091d01a74031d000740c9c82872031c80072049c00870011c0c06f0e9bc126f021bc046f0c9b4286d031b4006d0c9ac246b069ac0c6b001ac2069021a404690a19824660699800660819012640119020620498808620807c121f0207c041f0a06c1a1b0306c001b0c8581a1600058320f0a03c240f0003c200b0202c3a7f0c9f4287d069f4327b091ecc0790e9e42079049e42876091d80c76301d03a74081d00874301c82072011c832700a1c00070069bc0c6f301b43a6d049b4086d301ac126b011ac3269069a4006930198086601198286406990006400188321f0a07c241f0687c0c1f0e86c201b0486c041b080580816010583a0f0483c080f0103c320b0682c000b0e9880c70091a40c6909190c0160e9c03a690e990c00b0e82c2470031902462031883a160902c0c0b0e9f432790a1d02472081c01a6d049a40c660219004620e87c321b0906c28160683c0c0f0482c040b301c0c06930190c062090580c16, 230)
def s15D (i : Nat) := decodeNode 7 19 0x639718a241944392c76c40ecc51db142b31c56638a98a149942433c3ec5078ca0f0141ec3838054718d0d18e1a01c35870624b0c31b1831c2f268580c0b00c16c382b25854094a80c9593c286684cca098081363422650458d0861c0f92c1ec403ccd879950f3291e6503cc50799a0ec3819258318a463100c01e192782d8f0599e0b0341405028070549a066280c080180d0300e06c3805258098a413100231e0462808020161c81c380326e064cc0c968192c02c6e058cc0b158162902c4e058840b10013370266604cac09938131f0263c04c6c098a813140206e040cc0815810270203e0406c08098100f0201204020080f80 i
def s15L := dagLookupLinks 0x91024409102440910244091024409102440910240190024009002400900240090024008f063818e023808e023808e023808e023808e023418d023408d023018b062c08a06280890624089022408512140850214085021408502140850214085021408502140830a0427f09f817d05f407d01f017c01ec17b01ec07b01d077305c037001a476709903630564a58055044d1d301490d20146091413b28e813a00cc7300cb432d00b402d00a052800a0028008470180001 0x6631c6362862628656286431c6432863634616286392c62620613145c008600345d01c5f0345e028606285f31c5e31c5d6285c31c5c32857c38529354b92c4062a3762027314210085b33c5a628593285802857c384a92c3f62a36620263145602a21008506283d31c556345431c5301c3c31c52c385192c506364e6203b31e4131d3a31c353142c019250084f31c4e934396284d0304c0184bc384a92c34620243144902548019210084793c4633445328440104332443634423284163440c383f92c3e6203d3363c32a3b3293a328393142b00d230083833437c383692c3562934620223143301e210083293c3163c3033c2f0342e0282d01c2c9342b6282a040290342801c27c382692c25629246202331e223142100820c391fc381e9371d9331c92d1b92c1a637196331862b1762916627156211462013337123331132b103270f31f0e31e0d31b0c3150b3140a037090330802b070270601f0501b040130300f02009010080001f 14 6 12 7 1 7
def s15T := dagTraceTags s15M 230 (dagTagBases s15W 0x1fffffffffe03fffffffffffffff00007fffffffffe00003ee78ffc03cffffff000078ffffffffe0000003ff81fffffc00007ff8046113e0f08ffff803ff01dfffff00007fffc00ff1fffe000fff01ff1fcc583c63bd0ff81f0fc3c4eff803ff01ff00fe3c3f9e07f03f03f7c3f80c892969c2ff1e73bceefffe1f0f83c7c3e3c7ffffc61c38c38e3ffffe119f117fc7 0x300000000009011008000400000000000102202208000000110000003c224108eb7703e233198c08cc4c922275db6658410473244abb5be0f0084086b608ba2244a24522322809244d06ca104996092a19a0e84c6328009748b42e19158a294664a632a04b92362550b50962e152d3ab6969c041c4840900000a0140a8884945081204020c084082051221e07b114943 230) 7 s15D
def s15S := dagTrace s15M s15W 7 s15D
def s15E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s15B := dagMoves s15E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15O : DagMovesOK s15M s15G 128 s15B := dagMovesOfCheck (by decide +kernel)
def s15Y := dagCheckNode s15M s15G s15H (dagKnownCloses s15G s15C) 103 s15S s15B s15L s15A s15T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15R : dagCheckRoots s15M s15G s15H (dagKnownCloses s15G s15C) s15V (dagRef 103 s15S s15B s15L 0) s15W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P0 : treeBlock 0 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P8 : treeBlock 8 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P16 : treeBlock 16 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P24 : treeBlock 24 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P32 : treeBlock 32 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P40 : treeBlock 40 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P48 : treeBlock 48 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P56 : treeBlock 56 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P64 : treeBlock 64 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P72 : treeBlock 72 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P80 : treeBlock 80 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P88 : treeBlock 88 8 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15P96 : treeBlock 96 7 s15Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15N : treeBlock 0 103 s15Y = true := (@treeBlock_merge 0 64 39 s15Y (@treeBlock_merge 0 32 32 s15Y (@treeBlock_merge 0 16 16 s15Y (@treeBlock_merge 0 8 8 s15Y s15P0 s15P8) (@treeBlock_merge 16 8 8 s15Y s15P16 s15P24)) (@treeBlock_merge 32 16 16 s15Y (@treeBlock_merge 32 8 8 s15Y s15P32 s15P40) (@treeBlock_merge 48 8 8 s15Y s15P48 s15P56))) (@treeBlock_merge 64 32 7 s15Y (@treeBlock_merge 64 16 16 s15Y (@treeBlock_merge 64 8 8 s15Y s15P64 s15P72) (@treeBlock_merge 80 8 8 s15Y s15P80 s15P88)) s15P96))
theorem s15U : Known s15C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15K : Lower s15M s15W s15G 8 := by
  apply lowerDag _ _ _ _ s15O _ _ _ s15U _ s15R s15N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15W; decide +kernel
  · decide +kernel
  · simp only [s15C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s16M : Nat := 0xffffffff0000000000000000ffffffff
def s16G : Nat := 0xfffffffc0000000000000000c8c08800
def s16W : List Nat := [0xaaaaaaaa0000000000000000aaaaaaaa, 0xcccccccc0000000000000000cccccccc, 0xf0f0f0f00000000000000000f0f0f0f0, 0xff00ff000000000000000000ff00ff00, 0xffff00000000000000000000ffff0000, 0xffffffff000000000000000000000000]
def s16F : Nat × List Nat × Nat × Nat := (s16M, s16W, 9, s16G)
def s16C : List (Nat × List Nat × Nat × Nat) := [s14F, s15F, s0F]
def s16H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 22, 98, 100, 104, 112, 11, 11, 11, 11, 11, 11, 7, 14, 19, 26, 29, 97, 7, 7, 7, 7, 7, 7], rfl⟩
def s16V := unpackWitnesses s16W [5642, 267785, 535570, 792067, 1059846, 1360898]
def s16A : Nat × Nat := (0x91d80c76309d43a750a1d42275029d4c0740e1d02a74081d00874309cc2473089cc0673301c83472099c82072011c8c0710c9c42a71099c42071009c430700a1c02470089c00070071bc1a6f039bc186e051b80c6e309b43a6d061b4126d029b4c06c0e1b01c6c069b0106c021b0c26b051ac126b019acc06a0d1a81c6a041a8046a301a43269069a41069009a43068061a01468049a000683099c0c670299c0667301981c6603998086601198c0650a9941a65039940865009942864061900c640299000643018c26630398c04630098c2462051880c620198800620e07c341f0c87c2a1f0987c1c1f0687c0e1f0e878301e0a078241e06078141e030783a1b0c06c241b0886c141b0486c061b0e85c28170905c22170305c0a170185c38160a85820160205804160e83c180f0503c120f0303c0a0f0183c320b0682c100b0102c020b0e9881c70039c02668039a0346409990c2160e9c03a680e9903470099c03468071a01c64039903462099881c62039883a163082c3a0b309c0c26830990c2620d0582616070580e160d02c260b0702c0e0b0e9f4387c0d1e832790c1e02a750a1d02673091c8c271089c4c070081c01c6e069b4186c051a8c269049a4c068041a00e6703198c26502994c06402190c2630198cc062011883a1f0e078341e07078341b0c86c261b0a85c26170385c2816090580c160703c1a0f0383c140b0482c060b, 230)
def s16D (i : Nat) := decodeNode 1 2 0x0 i
def s16L := dagLookupLinks 0x0 0x0 1 1 1 1 1 2
def s16T := dagTraceTags s16M 230 (dagTagBases s16W 0xffffffffffffffffffffffffc00000000000fefff8f00fffffffe00003fffffffc0000000000000000ffffffffc0018660123c3ffe00007ffc000000000fffffffff00000003fffff000fff18460340ff807f801fc0ffffc00003fffe00003ffffc00fffe03ffff801c8610bc3181c1f878ff8c00ff800fc007fc00ff800ffffffffffffff81007f1ff2184861fffffcf83c1f838f81e0f83c1f83e0ff01fff83ffc00000c03e558996647e3f 0x210884000210442008840080000000000000010002f0000505154000027399cf780420084400084110f8f1e3c720425bf194333fea000077d8010804210d9cf339de041080239b366810f1cc4f7550aaf807a801f80d96b400423d6ba042219cf788497ab0336b323a38e740cf181c1a868b78c0056884ac042b40456884779345952a12a27e1ff80ff2184860a75bb4d92c8e898d896068ac8e89a23b812e5a25e6efa2bfd56558996643e1b 230) 8 s16D
def s16S := dagTrace s16M s16W 8 s16D
def s16E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s16B := dagMoves s16E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16O : DagMovesOK s16M s16G 128 s16B := dagMovesOfCheck (by decide +kernel)
def s16Y := dagCheckNode s16M s16G s16H (dagKnownCloses s16G s16C) 0 s16S s16B s16L s16A s16T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16R : dagCheckRoots s16M s16G s16H (dagKnownCloses s16G s16C) s16V (dagRef 0 s16S s16B s16L 0) s16W 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16N : treeBlock 0 0 s16Y = true := rfl
theorem s16U : Known s16C := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0K) s15K) s14K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16K : Lower s16M s16W s16G 9 := by
  apply lowerDag _ _ _ _ s16O _ _ _ s16U _ s16R s16N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16W; decide +kernel
  · decide +kernel
  · simp only [s16C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s17M : Nat := 0xaa550000aa550000aa550000aa55
def s17G : Nat := 0xaa540000aa500000aa0000008800
def s17W : List Nat := [0x8844000088440000884400008844, 0xa0500000a0500000a0500000a050, 0xaa000000aa000000aa000000aa00, 0xaa55000000000000aa5500000000, 0xaa550000aa550000000000000000]
def s17F : Nat × List Nat × Nat × Nat := (s17M, s17W, 7, s17G)
def s17C : List (Nat × List Nat × Nat × Nat) := []
def s17H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 41, 68, 73, 98, 11, 11, 11, 11, 11, 11, 11, 13, 38, 66, 96, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def s17V := unpackWitnesses s17W [5641, 297024, 529922, 807433, 1083396]
def s17A : Nat × Nat := (0x111b40c6d001b4486b069ac0c6b001ac4c69021a404690699800660499004640498808623013c484f1113c004f13134404d011344c4b1012c084b121244449031244046049184444300bc842f000bc802d010b4802b020ac0c292003c400f1202cc06f211bc486f111bc1a6f031bc806d131b4406d049b4086d201ac4c6b101ac126b011ac8469121a44469069a40069201984066021980466211904464069900c640019048620318800622013c4c4f0493c084f0113cc04d21134484d03134004d3012c444b0692c0c4b0012c4049021240449301184846111181a46001184044049100444100bc122f020bc042f300b4442d030b4002d300ac842b120ac1a2b030ac002b200a40829010a4840f1203c440f0003c800b1002c080b131bcc06d121b41a6d301ac846b111ac8069101a412693019884661219844660319880641319040640219080621018804622113c1a4f0313c804d04934084d2012c124b0112c0049201184c46021180446121100c4400110482f110bc1a2f030bc4c2d100b4122d020b44c2b100ac122b010ac4829110a400291303c120f0203c040f1102c0c0b0002c1a621312484293002c4c44130a44c0b13188c049211241a4930110844406910c029068a4840b0682cc06913198c06412190446206934844b201241249211180c46201100844130bc482d068b4442b100a412290683c0c0f0482c040b301888462, 230)
def s17D (i : Nat) := decodeNode 3 15 0xc7361c192c2c404cc898f13152628402080f8 i
def s17L := dagLookupLinks 0xa0a0a0a091909090901801 0x126388c383c9619880a664431e198a88c502010001f 8 4 12 4 1 5
def s17T := dagTraceTags s17M 230 (dagTagBases s17W 0x3fffffffc007ffffffffffffff000000fffffffffe0000064fe1fff003ffff0000ff1ffffffff0000003fffe03fffff00007fff014a067c03f0fff03ffe3fffffffc003ffff00ffffffffc003ff01fffffbb71f0f0ffce03cfe07f8dffc00ff8ffc03fffc01e3c0ff8fc3fff80f010383a3f8c078cfc71b9bfe0f83c1fe0f8f8f0fc7f8e3e1f8ef1e1e3fc980694c93f 0x200035261084220218808008c2444d3112488000000186d546a0039100edb58076318c44445313923280cbaab320012666688bf247c0360820a80008000421080808020124010001040012400444104012a0902685da149680325a50a236518c94088e486c02a8641b5cc4a59e4aaa178c31510ac65242a84d07492a51211648d08616868254b12a737a4494c915 230) 6 s17D
def s17S := dagTrace s17M s17W 6 s17D
def s17E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s17B := dagMoves s17E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17O : DagMovesOK s17M s17G 128 s17B := dagMovesOfCheck (by decide +kernel)
def s17Y := dagCheckNode s17M s17G s17H (dagKnownCloses s17G s17C) 10 s17S s17B s17L s17A s17T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17R : dagCheckRoots s17M s17G s17H (dagKnownCloses s17G s17C) s17V (dagRef 10 s17S s17B s17L 0) s17W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17P0 : treeBlock 0 8 s17Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17P8 : treeBlock 8 2 s17Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17N : treeBlock 0 10 s17Y = true := (@treeBlock_merge 0 8 2 s17Y s17P0 s17P8)
theorem s17U : Known s17C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17K : Lower s17M s17W s17G 7 := by
  apply lowerDag _ _ _ _ s17O _ _ _ s17U _ s17R s17N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17W; decide +kernel
  · decide +kernel
  · simp only [s17C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s18M : Nat := 0x550055005500550055005500550055
def s18G : Nat := 0x550054005000500055000000400000
def s18W : List Nat := [0x440044004400440044004400440044, 0x500050005000500050005000500050, 0x550000005500000055000000550000, 0x550055000000000055005500000000, 0x550055005500550000000000000000]
def s18F : Nat × List Nat × Nat × Nat := (s18M, s18W, 7, s18G)
def s18C : List (Nat × List Nat × Nat × Nat) := []
def s18H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[22, 48, 68, 98, 22, 22, 22, 22, 22, 22, 22, 22, 20, 38, 82, 96, 20, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s18V := unpackWitnesses s18W [11284, 273426, 535558, 811024, 1083396]
def s18A : Nat × Nat := (0x11c0a0660a198246600198a46408190046408188086230158485611158005613150405401150404608118444409110c036280d88436000d8a434200d00434200c80832210c00c30200584016301d8a076211d84876111d82876091d80c76291d08074131d04074081d00874201c84c72101c82072011c88470121c044700a1c02470001c0a466201984066021980466281908464111902864031900064281884862091880c6200188805613158205602158045630150845412150245403150005430118a0461211844460a1182446001184044081100444290d84036080d80836010d8c034280d04434090d00c34000d0c032280c88432120c82832030c80032200c00830010c0a016210584816110580016291d84c76301d0a074121d02874301c8a072211c84472091c8a470201c04070081c0c066211984866111980c66201904c6410190086420188406201188a056211582856091580c5629150805408150085429118804613118084601118a044211104844031100044120d844360a0d82436030d84c34100d02034020d0a432130c84032080c80432280c04830110c02430000c020160205804160a188c016291104c44290c04c30291884c62301102844300c02830290584c16291c8c070281c04c6630190486421188446229158a0540a1508446031188044021104c36120d02834110c82432100c02030090580c16301882816, 230)
def s18D (i : Nat) := decodeNode 1 13 0x30e325962098a402203e i
def s18L := dagLookupLinks 0x30c30c30341 0x5c38492c362023141008001f 6 3 12 3 1 4
def s18T := dagTraceTags s18M 230 (dagTagBases s18W 0x3ffffe000fffffffffffffffc000000fffffffffffc00000b3c3fff802ffc007ff3fffffffffe00000fffff83ffffff80000ffffe23ccff01fca00fe1fffffffff80007ff003fffffffffe001ff003fffff4c3f8387fd7f3ffff0ffff001ffc1fffffffe007ff007fc7ffffff801dc331cffc35e3f19e33ff03e07c0ffc0fe3e07f1fc3e1f0ff0f83e1f07c30e4e64cf 0x110801daae0c2106308430c02187098b3998898cc60010806aabab5002003b5400660c63042108a2c44512019a9159900084c631815695d01a89da00a900468843424a1044ca8a241095320016a840c5294aa5a8381592052000505494282194a28a01043911300154144c6aca10a555142bc16542a654c2ba13545a325614627122ac0f0b42b8aa9719313f0e4e64cc 230) 6 s18D
def s18S := dagTrace s18M s18W 6 s18D
def s18E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s18B := dagMoves s18E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18O : DagMovesOK s18M s18G 128 s18B := dagMovesOfCheck (by decide +kernel)
def s18Y := dagCheckNode s18M s18G s18H (dagKnownCloses s18G s18C) 6 s18S s18B s18L s18A s18T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18R : dagCheckRoots s18M s18G s18H (dagKnownCloses s18G s18C) s18V (dagRef 6 s18S s18B s18L 0) s18W 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18P0 : treeBlock 0 6 s18Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18N : treeBlock 0 6 s18Y = true := s18P0
theorem s18U : Known s18C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18K : Lower s18M s18W s18G 7 := by
  apply lowerDag _ _ _ _ s18O _ _ _ s18U _ s18R s18N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18W; decide +kernel
  · decide +kernel
  · simp only [s18C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s19M : Nat := 0xaa55aa55aa55aa55aa55aa55aa55aa55
def s19G : Nat := 0xaa55aa54aa50aa50aa55aa0088408800
def s19W : List Nat := [0x88448844884488448844884488448844, 0xa050a050a050a050a050a050a050a050, 0xaa00aa00aa00aa00aa00aa00aa00aa00, 0xaa550000aa550000aa550000aa550000, 0xaa55aa5500000000aa55aa5500000000, 0xaa55aa55aa55aa550000000000000000]
def s19F : Nat × List Nat × Nat × Nat := (s19M, s19W, 9, s19G)
def s19C : List (Nat × List Nat × Nat × Nat) := [s15F, s17F, s18F]
def s19H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 22, 41, 48, 68, 73, 98, 11, 11, 11, 11, 11, 29, 38, 82, 96, 29, 29, 29, 29, 29, 29, 29, 29], rfl⟩
def s19V := unpackWitnesses s19W [5641, 273426, 529922, 797702, 1069577, 1345540]
def s19A : Nat × Nat := (0x131bcc06d121b41a6d301ac846b111ac8069101a412693019884661219844660319880641319040640219080621018804622917c3a5f28174325d0a1741a5d2816c845b0c96c245b2916480590e964205904964a056211582856091580c562915080540e950205402150844f0693c0c4f201343a4d04934084d2912c804b0492c044b2812484490c9241a4900124a446201184c46021180446281108444121102844069100c44001104c3f0e8fc483d0c8f4283d068f4443b0c8ec243b100e43a39080e41239120d844360a0d82436030d84c34100d03a34080d00834290c84c32100c82032010c8a030120c044300c8c02830090c00030120bc442f068bc0c2f130b4402d0e8b4122d020b44c2b100ac122b010ac4829110a43229068a400290c87c281f0907c1a1f0307ca41b0e86c201b0486c041b080580816010584c0f0e83c120f0203c040f2102c440b0c82c240b0682c0c0b0002c3a6213124a42930058c00b291243a49291104c440e910a430130c03a30130a43a292902c4c0b0e82ca46213188c04930110c030300a4a416130583a16291c8c070281c0c06913198c064121908462111883a5d2916ca0590c964a45628150285406934844b201241249211180c462011008440e8f43239130d848340a0d04432090c84030080c04c2f120b41a2d110ac4029048a43a1f0c86c241b0a0582416030581a0f0303c120b0102cc062, 230)
def s19D (i : Nat) := decodeNode 4 16 0x334e328e010e010cf44ac38a3489034801c60404f442c3823142f451f441c391c381343133f13371333131513141043103f103710331013100f10091008103f0 i
def s19L := dagLookupLinks 0x4a0941282504a0941282504a0941282504a094118a30422840f0de03a1740d0d90b01600b85702c158098c19001 0x1b6202a62869880a18a1f3343c65074040e0081bf44358704cc50c9a4180342e03858100afa214c38266284bd148fa210c391f87038d0c699f8c3371666628c54498a080430e07e180dc2819840130601e0802408040003f 11 5 12 6 1 6
def s19T := dagTraceTags s19M 230 (dagTagBases s19W 0xffffffffffffffffffe000000000000000000063e01e0ffffff0000007fffff00000000000007ffffffffffffc000001407c663fe0003fff801000003fffffe0000001ffffffffc0000fff800081c017e07f00ff81f83ff000fffe007fff8007ffc00000fffffff1ffedc0f92041e3c301ff1ef03fe3f007fffc01ffff80ffc003fe00f83fc008e00270e478fb8713e238f87c3c1f070f07c061c3e0f80f0783ffffff3003e1e2691309927ff 0x4d31128cc63123318c000000210000000400201e9097cf5366a0000007aab320000000000108512318630cc660001040b1293e97a0000d5b001000003ebb5ac1229090b3631a5380804e7220c53b5b05a07f00ca81f0041000548a0226230022a94040082311a4a0c290494804012243004e14b00aa130214ad40463dd84ad5092eb125a1683616f6830a4185b8712e2185a18160b85094551414170c92584a0b131d4cb6b61a26913099216a 230) 8 s19D
def s19S := dagTrace s19M s19W 8 s19D
def s19E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s19B := dagMoves s19E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19O : DagMovesOK s19M s19G 128 s19B := dagMovesOfCheck (by decide +kernel)
def s19Y := dagCheckNode s19M s19G s19H (dagKnownCloses s19G s19C) 32 s19S s19B s19L s19A s19T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19R : dagCheckRoots s19M s19G s19H (dagKnownCloses s19G s19C) s19V (dagRef 32 s19S s19B s19L 0) s19W 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19P0 : treeBlock 0 8 s19Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19P8 : treeBlock 8 8 s19Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19P16 : treeBlock 16 8 s19Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19P24 : treeBlock 24 8 s19Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19N : treeBlock 0 32 s19Y = true := (@treeBlock_merge 0 16 16 s19Y (@treeBlock_merge 0 8 8 s19Y s19P0 s19P8) (@treeBlock_merge 16 8 8 s19Y s19P16 s19P24))
theorem s19U : Known s19C := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s18K) s17K) s15K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19K : Lower s19M s19W s19G 9 := by
  apply lowerDag _ _ _ _ s19O _ _ _ s19U _ s19R s19N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19W; decide +kernel
  · decide +kernel
  · simp only [s19C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s20M : Nat := 0xffff0000ffff0000ffff0000ffff
def s20G : Nat := 0xfffc0000fff00000aa0000008800
def s20W : List Nat := [0xaaaa0000aaaa0000aaaa0000aaaa, 0xcccc0000cccc0000cccc0000cccc, 0xf0f00000f0f00000f0f00000f0f0, 0xff000000ff000000ff000000ff00, 0xffff000000000000ffff00000000, 0xffff0000ffff0000000000000000]
def s20F : Nat × List Nat × Nat × Nat := (s20M, s20W, 8, s20G)
def s20C : List (Nat × List Nat × Nat × Nat) := []
def s20H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 41, 68, 72, 98, 11, 11, 11, 11, 11, 11, 11, 13, 39, 46, 67, 97, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def s20V := unpackWitnesses s20W [5642, 267785, 559168, 792067, 1069577, 1345540]
def s20A : Nat × Nat := (0x399cc066211985c66139984866111980c66301948265139944865109940a65309908064161904c6412990406402190c0632118c82631398c44631098c06632018854621318846621018804622193c1c4f0693c0e4f211385c4e06138144e03138824d06134124d02934804c161301c4c06930104c02130844b2092c144b0492c064b21928804a151281c4a04128044a309248649201241a490412402493012084482092050480612014480492000482111c82471391c0c470291c0647219188046131181c4603918084601118c245219148045129141a4503914084500914c044211108244121101844031100a4400110582f150bc4c2f128bc462f070bc1a2f038bc5c2d140b44e2d120b4422d060b4122d028b45c2b140ac4e2b110ac422b050ac122b018ac5829150a44a29118a44029040a402291703c4e0f0603c140f0483c0c0f0283c060f1502c460b0702c100b0382c040b0082c1a62139205c48171104e44218a4c20b171884e6230920864806920c244219101a44170a44e291702c4e0b309888662308a41a292182c1a0b171b8586c151a8c269301a050681399c4c66309944a653019048643098c86631198cc062211884462071381a4d06130864b21128144a2092412492012010482191c0e47211180c46209140a45201100844170bc4e2f160b44a2d068b4542b118ac5029108a412290703c1a0f0383c140b0482c060b, 230)
def s20D (i : Nat) := decodeNode 4 16 0x628a63c56284f441c38192c163e162a1621162013141042102610091008103f0 i
def s20L := dagLookupLinks 0x11088442211088405e2f0783c1c2d1683403801 0xf62834060e63c358a0cf442f0e0a92c258f8862a1d884662014c5040420c098200904020003f 9 4 12 5 1 5
def s20T := dagTraceTags s20M 230 (dagTagBases s20W 0xffffffffffffffffffffffffffe000000000007cff0c3ffffffffc0003ffffffff0000000000000000007fffffff00010b033cffffc0000ffc0000000003ffffffffffc0000001fffffffffffb338f3ff000ffc03ffffffffe000ffffe000000fffffffffff8000ff00301c00c3f0380fff838ff0007ffffe007ff0003ffe0001fe01fe03fffc1c03ce8c3f9c3c318fe03f01fc0f0781f03f00fc07f807ffffffffffe0c03cf12ce14cccffff 0x60c3070822110630e3830c1c1c00000000000003360e862b61aaa800017aebd39e0402002209020848487c7c7c7cc0c0f793e8fffb40000f7801000800419ccf18e187801010118d8d8d8ae2c5889a179000e5402b5da74d3a20876aba01040838f0f0f5bdad050e629f327c5c35038055f838bb2042d77760456d4112dba8888db416aa357b3ed2f4a8c1b9c3c318b621b886c4b0588b835226e26e910d9595994b4b9dfd7f12ce14ccc5adb 230) 7 s20D
def s20S := dagTrace s20M s20W 7 s20D
def s20E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s20B := dagMoves s20E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20O : DagMovesOK s20M s20G 128 s20B := dagMovesOfCheck (by decide +kernel)
def s20Y := dagCheckNode s20M s20G s20H (dagKnownCloses s20G s20C) 16 s20S s20B s20L s20A s20T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20R : dagCheckRoots s20M s20G s20H (dagKnownCloses s20G s20C) s20V (dagRef 16 s20S s20B s20L 0) s20W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20P0 : treeBlock 0 8 s20Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20P8 : treeBlock 8 8 s20Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20N : treeBlock 0 16 s20Y = true := (@treeBlock_merge 0 8 8 s20Y s20P0 s20P8)
theorem s20U : Known s20C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20K : Lower s20M s20W s20G 8 := by
  apply lowerDag _ _ _ _ s20O _ _ _ s20U _ s20R s20N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20W; decide +kernel
  · decide +kernel
  · simp only [s20C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s21M : Nat := 0x55000055550000555500005555000055
def s21G : Nat := 0x55000054550000505500000040000000
def s21W : List Nat := [0x44000044440000444400004444000044, 0x50000050500000505000005050000050, 0x55000000550000005500000055000000, 0x55000055000000005500005500000000, 0x55000055550000550000000000000000]
def s21F : Nat × List Nat × Nat × Nat := (s21M, s21W, 8, s21G)
def s21C : List (Nat × List Nat × Nat × Nat) := []
def s21H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30, 56, 68, 88, 98, 30, 30, 30, 30, 30, 30, 30, 26, 28, 38, 66, 96, 26, 26, 26, 26, 26, 26, 26], rfl⟩
def s21V := unpackWitnesses s21W [15388, 277530, 539654, 815128, 1083396]
def s21A : Nat × Nat := (0xe1e80c7a001e84c78021e004780e198346600198306401190306202188c05e12178445e001784c5c10170045c13168405a021684858111600c5810118304611110c03e210f8003e200f0043c200e8083a030e0801e10078c07e211f8487e111f8387e0d1f80c7e201f04c7c101f0307c021f0807a131e8407a0c1e8047a211e04878111e038780d1e000782019840660219804662119044640e1900c64001904862031880062201784c5e0c178085e01178c05c21170485c0d1700c5c00170c05a11168385a03168005a10160085801160c0461211844460e11834460011840440c1100444100f8303e020f8043e300f0443c0d0f00c3c000f0c03a210e8483a0e0e80c3a000e88038020e0043812078441e000784c7e301f0487c0e1f0c07a211e8447a0d1e88078101e0307830198846612198446603198806413190406402190806210188046221178385e0d1780c5e20170305c02170805a0c168045a001608046131180846011184844031100044120f8443e0e0f8343e030f84c3c100f0303c020f04c3a100e8303a010e84838110e000380c078081e01078386213160c01e0d11084380d1884c44130e0841e13188c0582116038580d160c044211103844300e038380d0e04c1e301e04c6630190486411188385c21168345a201603058211180c46201100844130f8483c0e0f0443a0d0e840380c0e00c1e3018884620e078341e, 230)
def s21D (i : Nat) := decodeNode 5 17 0x30e35279933cc81e658d30639801cc0185d902c639601cb61c524b28079333491944804240611010861c324b18c40c33c580e224c0e0684c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def s21L := dagLookupLinks 0x9809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809808e58e08e08e08457e37837617037006656415e35c15a15a05a05a05054e14e04e04c14a14a04a04814803e503e001 0x7b870ca4b15310233143e010f70e18c9629620446287c021e49e3b33c74078e58d1c18e3701c6c060d5901a18e3301c65870c64b14310213143e010c00f1799a2e3285a020b00c158082ac3853258a1881018a1f0084e678980712c9824034478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 6 1 6
def s21T := dagTraceTags s21M 230 (dagTagBases s21W 0x3ffffffe007fffffffffffffff000007fffffffffc00006b3fc3fff00cfff80007f9ffffffffc0000003ffff1fffffc0000ffff11a80ef803fb3f01fff1ffffffff000ffffe00ffffffff000ffe03ffffb4de3e1f0ff303e7f03fc7ffe003fe3ff807fffe00fe03fe3f87fff80e65071743f84f8e7e38dcdff07c0f07f81f1f8f07e3c78f87f1de3e1e3d260052cc99f 0x10001a9608420880861010008610264c448910000001459a28aa00c10076dac03618c6111114627123140dd4acc80024c6660c6c49f8035220d400040006108602020840324208008900064800c4424a06581502a3da0a4b40185528508d9451928084729600aa14836acc458691554178495485632922b426a1d24aca251172454385a1b04a97128afea8d2cc995 230) 7 s21D
def s21S := dagTrace s21M s21W 7 s21D
def s21E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s21B := dagMoves s21E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21O : DagMovesOK s21M s21G 128 s21B := dagMovesOfCheck (by decide +kernel)
def s21Y := dagCheckNode s21M s21G s21H (dagKnownCloses s21G s21C) 62 s21S s21B s21L s21A s21T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21R : dagCheckRoots s21M s21G s21H (dagKnownCloses s21G s21C) s21V (dagRef 62 s21S s21B s21L 0) s21W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21P0 : treeBlock 0 8 s21Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21P8 : treeBlock 8 8 s21Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21P16 : treeBlock 16 8 s21Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21P24 : treeBlock 24 8 s21Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21P32 : treeBlock 32 8 s21Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21P40 : treeBlock 40 8 s21Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21P48 : treeBlock 48 8 s21Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21P56 : treeBlock 56 6 s21Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21N : treeBlock 0 62 s21Y = true := (@treeBlock_merge 0 32 30 s21Y (@treeBlock_merge 0 16 16 s21Y (@treeBlock_merge 0 8 8 s21Y s21P0 s21P8) (@treeBlock_merge 16 8 8 s21Y s21P16 s21P24)) (@treeBlock_merge 32 16 14 s21Y (@treeBlock_merge 32 8 8 s21Y s21P32 s21P40) (@treeBlock_merge 48 8 6 s21Y s21P48 s21P56)))
theorem s21U : Known s21C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21K : Lower s21M s21W s21G 8 := by
  apply lowerDag _ _ _ _ s21O _ _ _ s21U _ s21R s21N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21W; decide +kernel
  · decide +kernel
  · simp only [s21C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s22M : Nat := 0xa50000a5a50000a5a50000a5a50000a5
def s22G : Nat := 0xa50000a4a50000a0a500000080000000
def s22W : List Nat := [0x84000084840000848400008484000084, 0xa00000a0a00000a0a00000a0a00000a0, 0xa5000000a5000000a5000000a5000000, 0xa50000a500000000a50000a500000000, 0xa50000a5a50000a50000000000000000]
def s22F : Nat × List Nat × Nat × Nat := (s22M, s22W, 8, s22G)
def s22C : List (Nat × List Nat × Nat × Nat) := []
def s22H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[31, 56, 69, 88, 98, 31, 31, 31, 31, 31, 31, 31, 26, 29, 39, 66, 96, 26, 26, 26, 26, 26, 26, 26], rfl⟩
def s22V := unpackWitnesses s22W [15901, 278042, 540167, 815128, 1083909]
def s22A : Nat × Nat := (0xe9e80e7a001e84e78029e004780e99c34670019c306501194306202988c05f1297c445f0017c4e5d10174045d13968405a029684a58111600e581011c304711114c03f210fc003f200f4043d200e80a3a038e0801f1007cc07f211fc4a7f111fc3a7f0d1fc0e7f201f44e7d101f4307d029f4807a139e8407a0c1e8047a211e04a78111e03a780d1e000782019c40670299c04672119444650e9940e65001944a620398800622017c4e5f0c17c0a5f0117cc05d211744a5d0d1740e5d00174c05a111683a5a03968005a101600a5801160c0471291c44470e91c34470011c40450c1140445100fc303f028fc043f300f4443d0d0f40e3d000f4c03a210e84a3a0e8e80e3a000e88038028e004381287c441f0007c4e7f301f44a7d0e9f4c07a211e8447a0d1e88078101e030783019c84671299c44670399c80651399440650299480621018804622117c3a5f0d17c0e5f20174305d02974805a0c168045a0016080471391c0a470111c4a45039140045128fc443f0e8fc343f038fc4e3d100f4303d028f44e3a100e8303a010e84a38110e000380c07c0a1f0107c3a6213960c01f0d11484380d1884e45138e0841f13988c058211603a580d160c045211143a45300e03a380d0e04e1f301e04e67301944a65111883a5d21168345a2016030582111c0e47201140a45138fc4a3d0e8f4443a0d0e840380c0e00e1f3018884620e87c341f, 230)
def s22D (i : Nat) := decodeNode 5 17 0x30e35279933cc81e658d30639801cc0185d902c639601cb61c524b28079333491944804240611010861c324b18c40c33c580e224c0e0684c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def s22L := dagLookupLinks 0x9809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809808e58e08e08e08457e37837617037006656415e35c15a15a05a05a05054e14e04e04c14a14a04a04814803e503e001 0x7b870ca4b15310233143e010f70e18c9629620446287c021e49e3b33c74078e58d1c18e3701c6c060d5901a18e3301c65870c64b14310213143e010c00f1799a2e3285a020b00c158082ac3853258a1881018a1f0084e678980712c9824034478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 6 1 6
def s22T := dagTraceTags s22M 230 (dagTagBases s22W 0x3ffffffe007fffffffffffffff000007fffffffffc00006b3fc3fff00cfff80007f9ffffffffc0000003ffff1fffffc0000ffff11a80ef803fb3f01fff1ffffffff000ffffe00ffffffff000ffe03ffffb4de3e1f0ff303e7f03fc7ffe003fe3ff807fffe00fe03fe3f87fff80e65071743f84f8e7e38dcdff07c0f07f81f1f8f07e3c78f87f1de3e1e3d260052cc99f 0x10001a9608420880861010008610264c448910000001459a28aa00c10076dac03618c6111114627123140dd4acc80024c6660c6c49f8035220d400040006108602020840324208008900064800c4424a06581502a3da0a4b40185528508d9451928084729600aa14836acc458691554178495485632922b426a1d24aca251172454385a1b04a97128afea8d2cc995 230) 7 s22D
def s22S := dagTrace s22M s22W 7 s22D
def s22E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s22B := dagMoves s22E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22O : DagMovesOK s22M s22G 128 s22B := dagMovesOfCheck (by decide +kernel)
def s22Y := dagCheckNode s22M s22G s22H (dagKnownCloses s22G s22C) 62 s22S s22B s22L s22A s22T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22R : dagCheckRoots s22M s22G s22H (dagKnownCloses s22G s22C) s22V (dagRef 62 s22S s22B s22L 0) s22W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22P0 : treeBlock 0 8 s22Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22P8 : treeBlock 8 8 s22Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22P16 : treeBlock 16 8 s22Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22P24 : treeBlock 24 8 s22Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22P32 : treeBlock 32 8 s22Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22P40 : treeBlock 40 8 s22Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22P48 : treeBlock 48 8 s22Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22P56 : treeBlock 56 6 s22Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22N : treeBlock 0 62 s22Y = true := (@treeBlock_merge 0 32 30 s22Y (@treeBlock_merge 0 16 16 s22Y (@treeBlock_merge 0 8 8 s22Y s22P0 s22P8) (@treeBlock_merge 16 8 8 s22Y s22P16 s22P24)) (@treeBlock_merge 32 16 14 s22Y (@treeBlock_merge 32 8 8 s22Y s22P32 s22P40) (@treeBlock_merge 48 8 6 s22Y s22P48 s22P56)))
theorem s22U : Known s22C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22K : Lower s22M s22W s22G 8 := by
  apply lowerDag _ _ _ _ s22O _ _ _ s22U _ s22R s22N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22W; decide +kernel
  · decide +kernel
  · simp only [s22C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s23M : Nat := 0xaa0000aa55000055aa0000aa55000055
def s23G : Nat := 0xaa0000a855000050aa00000040000000
def s23W : List Nat := [0x88000088440000448800008844000044, 0xa00000a050000050a00000a050000050, 0xaa00000055000000aa00000055000000, 0xaa0000aa00000000aa0000aa00000000, 0xaa0000aa550000550000000000000000]
def s23F : Nat × List Nat × Nat × Nat := (s23M, s23W, 8, s23G)
def s23C : List (Nat × List Nat × Nat × Nat) := []
def s23H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[30, 57, 68, 88, 99, 30, 30, 30, 30, 30, 30, 30, 26, 28, 39, 66, 97, 26, 26, 26, 26, 26, 26, 26], rfl⟩
def s23V := unpackWitnesses s23W [15388, 277530, 539654, 815640, 1083396]
def s23A : Nat × Nat := (0xe1ec0c7b001ec4e79021e404790e19c34670019c30650119430630218cc25e12978465e001784e5c10970045c13968425a021684a58119600c5810918304611910c23f210fc003f200f4043d200ec083b030e4801e10878c27f211fc4a7f119fc387f0d1fc0c7f201f44e7d109f4307d021f4807b139ec427b0c1ec047b211e44a79119e438790d1e400792019c42670219c04672119446650e1940c65001944a630318c0063201784e5e0c178085e01178c25c211704a5c0d1700c5c00170c25a11968385a03168005a10960085801160c2461291846460e11834460011842440c1100444108fc303f020fc043f308f4463d0d0f40c3d000f4c23b210ec4a3b0e0ec0c3b000ec8039020e4043912878461e000784e7f309f44a7d0e1f4c27b211ec467b0d1ec8079109e430793099c84671299c46670319c80651399442650219480631098c046321178385e0d1780c5e20170305c02170805a0c168045a001608046139180846011184a44031100044128fc463f0e0fc343f030fc4e3d108f4303d020f44e3b108ec303b010ec4a39118e400390c078081e01078386313960c21e0d11084390d18c4e44138e4841e1398cc2582116038580d160c244211103844308e438390d0e44e1e309e44e67309944a651198c385c21168345a201603058211180c46201100844138fc4a3d0e0f4463b0d0ec42390c0e40c1e3098c84630e078341e, 230)
def s23D (i : Nat) := decodeNode 5 17 0x30e35279933cc81e658d30639801cc0185d902c639601cb61c524b28079333491944804240611010861c324b18c40c33c580e224c0e0684c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def s23L := dagLookupLinks 0x9809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809809808e58e08e08e08457e37837617037006656415e35c15a15a05a05a05054e14e04e04c14a14a04a04814803e503e001 0x7b870ca4b15310233143e010f70e18c9629620446287c021e49e3b33c74078e58d1c18e3701c6c060d5901a18e3301c65870c64b14310213143e010c00f1799a2e3285a020b00c158082ac3853258a1881018a1f0084e678980712c9824034478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 6 1 6
def s23T := dagTraceTags s23M 230 (dagTagBases s23W 0x3ffffffe007fffffffffffffff000007fffffffffc00006b3fc3fff00cfff80007f9ffffffffc0000003ffff1fffffc0000ffff11a80ef803fb3f01fff1ffffffff000ffffe00ffffffff000ffe03ffffb4de3e1f0ff303e7f03fc7ffe003fe3ff807fffe00fe03fe3f87fff80e65071743f84f8e7e38dcdff07c0f07f81f1f8f07e3c78f87f1de3e1e3d260052cc99f 0x10001a9608420880861010008610264c448910000001459a28aa00c10076dac03618c6111114627123140dd4acc80024c6660c6c49f8035220d400040006108602020840324208008900064800c4424a06581502a3da0a4b40185528508d9451928084729600aa14836acc458691554178495485632922b426a1d24aca251172454385a1b04a97128afea8d2cc995 230) 7 s23D
def s23S := dagTrace s23M s23W 7 s23D
def s23E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s23B := dagMoves s23E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23O : DagMovesOK s23M s23G 128 s23B := dagMovesOfCheck (by decide +kernel)
def s23Y := dagCheckNode s23M s23G s23H (dagKnownCloses s23G s23C) 62 s23S s23B s23L s23A s23T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23R : dagCheckRoots s23M s23G s23H (dagKnownCloses s23G s23C) s23V (dagRef 62 s23S s23B s23L 0) s23W 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23P0 : treeBlock 0 8 s23Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23P8 : treeBlock 8 8 s23Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23P16 : treeBlock 16 8 s23Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23P24 : treeBlock 24 8 s23Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23P32 : treeBlock 32 8 s23Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23P40 : treeBlock 40 8 s23Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23P48 : treeBlock 48 8 s23Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23P56 : treeBlock 56 6 s23Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23N : treeBlock 0 62 s23Y = true := (@treeBlock_merge 0 32 30 s23Y (@treeBlock_merge 0 16 16 s23Y (@treeBlock_merge 0 8 8 s23Y s23P0 s23P8) (@treeBlock_merge 16 8 8 s23Y s23P16 s23P24)) (@treeBlock_merge 32 16 14 s23Y (@treeBlock_merge 32 8 8 s23Y s23P32 s23P40) (@treeBlock_merge 48 8 6 s23Y s23P48 s23P56)))
theorem s23U : Known s23C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23K : Lower s23M s23W s23G 8 := by
  apply lowerDag _ _ _ _ s23O _ _ _ s23U _ s23R s23N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23W; decide +kernel
  · decide +kernel
  · simp only [s23C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s24M : Nat := 0xff0000ffff0000ffff0000ffff0000ff
def s24G : Nat := 0xff0000fcff0000f0ff000000c8000000
def s24W : List Nat := [0xaa0000aaaa0000aaaa0000aaaa0000aa, 0xcc0000cccc0000cccc0000cccc0000cc, 0xf00000f0f00000f0f00000f0f00000f0, 0xff000000ff000000ff000000ff000000, 0xff0000ff00000000ff0000ff00000000, 0xff0000ffff0000ff0000000000000000]
def s24F : Nat × List Nat × Nat × Nat := (s24M, s24W, 9, s24G)
def s24C : List (Nat × List Nat × Nat × Nat) := [s21F, s22F, s23F]
def s24H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[27, 30, 56, 68, 88, 98, 27, 27, 27, 27, 27, 27, 26, 29, 39, 67, 97, 26, 26, 26, 26, 26, 26, 26], rfl⟩
def s24V := unpackWitnesses s24W [13850, 275993, 539674, 800259, 1077272, 1345540]
def s24A : Nat × Nat := (0x12194426502994c264201904c6412990406402190c0632118c82631398c44631098c0663201884c6211988406201188865f0e97c0e5f21178385e0d1780c5e20974385d0c9740a5d201703a5c0c170085c2116c825b0d16c325b0196c865a20168305a01168c2592196480590e964305900964c0582116082580e16032580016084472091c4e470311c0a470191c8646201184c4603918084601118c245219148045129143a4503914084500914c044211108244121103844031100a44001104c3f128fc463f0e8fc0e3f138f8483e110f8383e0d0f80c3e138f4483d108f4383d0c8f40a3d130f04a3c100f03a3c0c0f0083c138ec443b108ec343b0c8ec063b130e8463a100e8303a010e8c239128e44639100e43a390c0e40239300e04838110e042380e0e03238000e04e1f0e07c341f0c87c0c1f0287c061f13078301e03878081e01078461b0c06c0e1b0106c021b0e9884e58308788638139103444138e0861e3086c4e620d188c258219603a583091086440e910c2380e8e04e1e1386cc2622198834580d0e03a1e2186c3a1b309e4c0781399c4c66309944a653019048643098c86631198cc0622118844620e974385c2196c845a0d16882590c96480580c16086470391c8446031188245029148044021104e3f130f84a3d0e8f4483c0e0f0463b110e8343a108e43239100e030380e87c0e1f0e0780c1e0c86c061b0d078341b, 230)
def s24D (i : Nat) := decodeNode 1 2 0x0 i
def s24L := dagLookupLinks 0x0 0x0 1 1 1 1 1 2
def s24T := dagTraceTags s24M 230 (dagTagBases s24W 0xfffffffffffffffffffff8000000000000000331fe1c3fffffff800003ffffe0000000000000001fffffffffffe00009260668fffc0001fff00000007ffffffff80000007fffffffffffffffdce71e7f000ff807ffffffe001fffc00001ffffffffffffc000001ffe02d039043f0301fff80f2007ffff00ff8007ff80007ff000ffe0007fffe878079cc3f387861c3ff81fc1c3c3e1f81f81fe01f03f03f07f01fc1f0080083ace2999964ccd 0x187084888c671c618707000000000102000000c66d18b2b635550000035d39c0000010404112121ce38e38e78f102106ad25c0ffb40001d6a00000002666310c30000404086186184183384221092874000ca800a56ae9a210d5540020871c3c3dbd75d60824499ac4ca44b85350300abf80f0042d6db00aca085b6a22256b820d7240855ad97da46e8c1b387861c15dc86c9c2d171a94dc9ba44f82b52b475152c95fbdffe7ace2999964ccc 230) 8 s24D
def s24S := dagTrace s24M s24W 8 s24D
def s24E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s24B := dagMoves s24E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24O : DagMovesOK s24M s24G 128 s24B := dagMovesOfCheck (by decide +kernel)
def s24Y := dagCheckNode s24M s24G s24H (dagKnownCloses s24G s24C) 0 s24S s24B s24L s24A s24T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24R : dagCheckRoots s24M s24G s24H (dagKnownCloses s24G s24C) s24V (dagRef 0 s24S s24B s24L 0) s24W 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24N : treeBlock 0 0 s24Y = true := rfl
theorem s24U : Known s24C := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s23K) s22K) s21K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24K : Lower s24M s24W s24G 9 := by
  apply lowerDag _ _ _ _ s24O _ _ _ s24U _ s24R s24N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24W; decide +kernel
  · decide +kernel
  · simp only [s24C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s25M : Nat := 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
def s25G : Nat := 0xbbbbbbb8bbb0bbb0bbbbaa0088808800
def s25W : List Nat := [0x88888888888888888888888888888888, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0, 0xbb00bb00bb00bb00bb00bb00bb00bb00, 0xbbbb0000bbbb0000bbbb0000bbbb0000, 0xbbbbbbbb00000000bbbbbbbb00000000, 0xbbbbbbbbbbbbbbbb0000000000000000]
def s25F : Nat × List Nat × Nat × Nat := (s25M, s25W, 10, s25G)
def s25C : List (Nat × List Nat × Nat × Nat) := [s3F]
def s25H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 23, 41, 48, 68, 72, 99, 11, 11, 11, 11, 11, 29, 39, 44, 83, 97, 29, 29, 29, 29, 29, 29, 29], rfl⟩
def s25V := unpackWitnesses s25W [5641, 283176, 536083, 792067, 1060359, 1331721, 1607684]
def s25A : Nat × Nat := (0x140f0483c0e8f0303c0a0f0183c118ec323b098ec5039108e43a390c0e42239048e45838100e038380c8e02038040e04a37118dc2a37098dc0e37138d44835108d43a350a0d42235028d45834128d040340e0d02a34080d00834298cc4e33108cc2233018ccc231288c44a31118c440310c8c42a31098c42031008c4c030280c05030120c042300c0c02830088c00030160bc4a2f118bc1a2f038bc502d138b4482d108b43a2d060b4122d028b4502b138ac422b048ac062b128a44629100a43229068a41029008a4381f0c87c2a1f0987c1a1f0387ca61b0e86c301b0886c121b0186c28170885c0a170185c4e0f0e83c180f0483c0a0f0183c860b1182c320b0982c1a0b0402c0e0b0082c3a63139205863298a4c2171605ca6480e920a644139103a44298c04e300e8c0c20b1602cc24816120c24416110c230160c04e290e8a4a60b1382c3a0b2998c4e63308a458292985c4e170e85ca673309c4a271301c0a070161b0c269301a050681399cc26512994c0641219086631198c3a5d0e170a65b2896432592816030582995ca2550a954a0540a1501a4d06130864b2092412492012010482191c0e47209140a452011008440e8f4583c0e0f03239140e03038138dc4a350a8d448340a0d04633098cc4231088c44030080c04e2f160b44a2d068b4462b140a44229048a43a1f0c86c261b0a85c26170385c1a0f0383c120b0182cc263, 230)
def s25D (i : Nat) := decodeNode 1 2 0x0 i
def s25L := dagLookupLinks 0x0 0x0 1 1 1 1 1 2
def s25T := dagTraceTags s25M 230 (dagTagBases s25W 0x71f0780c1ffffffffff000000001ffffffffffffffffffffff8000000160381e3c7fff8000003fffffe007fffffffffffffffc000001fffe000060e0600ff001ffe000ffff807e0fffff80000000000fffffffff87ffea60787cc03c07f07f03f001ffc7bf0001ffffc000003ffe001f81ff8006701800e08f983f83fe3e0784f803fe07ff80fffe00ffffffffffffff780607fff139dce5cf24e79ffffc0e001f0003e00003e01f01fffffffd601807cf00864204300218447ff 0x218060000000004000400d49544a9f6546b46aa000000001c26186387065c170e7873800004080d897fc9d2bfe80000012d55dc004e671c61c3a48f238010011e79881849da00d8b5001ffe000b4aa807c0b55b68044800204894748764d038594a4aaa4482406506503f000ab851b04515dbb50440936da8895a15d0572b6abb5608a980b815e3e0784b823b627eda4ffba127adbf6bfbbeff7b7fd57fbf139dce5cf24e7977ffc0a000b8003222000a809402c230e9296c016cd008642043002184416a 230) 9 s25D
def s25S := dagTrace s25M s25W 9 s25D
def s25E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s25B := dagMoves s25E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25O : DagMovesOK s25M s25G 128 s25B := dagMovesOfCheck (by decide +kernel)
def s25Y := dagCheckNode s25M s25G s25H (dagKnownCloses s25G s25C) 0 s25S s25B s25L s25A s25T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25R : dagCheckRoots s25M s25G s25H (dagKnownCloses s25G s25C) s25V (dagRef 0 s25S s25B s25L 0) s25W 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25N : treeBlock 0 0 s25Y = true := rfl
theorem s25U : Known s25C := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25K : Lower s25M s25W s25G 10 := by
  apply lowerDag _ _ _ _ s25O _ _ _ s25U _ s25R s25N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25W; decide +kernel
  · decide +kernel
  · simp only [s25C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s26M : Nat := 0xafafafafafafafafafafafafafafafaf
def s26G : Nat := 0xafafafacafa0afa0afafaa0088808800
def s26W : List Nat := [0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c, 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xaf00af00af00af00af00af00af00af00, 0xafaf0000afaf0000afaf0000afaf0000, 0xafafafaf00000000afafafaf00000000, 0xafafafafafafafaf0000000000000000]
def s26F : Nat × List Nat × Nat × Nat := (s26M, s26W, 10, s26G)
def s26C : List (Nat × List Nat × Nat × Nat) := [s3F, s5F]
def s26H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 23, 41, 48, 69, 72, 98, 11, 11, 11, 11, 11, 26, 29, 39, 42, 83, 97, 26, 26, 26, 26, 26, 26], rfl⟩
def s26V := unpackWitnesses s26W [5641, 273939, 529930, 792067, 1060359, 1331721, 1608197]
def s26A : Nat × Nat := (0x48e45438100e034380c8e02038040e04a37118dc2a37098dc0e37138d442350e8d42235028d4a633138cc4433108cc2433088cc0633290c85432118c840320d0c82632080c80432308c4a231128c44631100c432310a8c42631080c40231300c0a030140c04430108c03030090c02230000c0542f128bc462f068bc0e2f140b44e2d108b43a2d048b40a2d140ac4e2b110ac422b050ac122b018ac4a29118a440290c8a41a29040a402290d07c321f0a87c261f0687c0e1f2986c3a1b0c06c241b0886c141b0486c061b0905c22170285c06171383c3a0f0503c120f0283c060f2182c460b0c82c260b0682c100b0382c040b0082c3a621392054450d114a6293085c54170d188a6480e920a630138c03a300d0a4c20b299884e623092054480d120a645139143a45308c054300d0c04e290e8a434172982c4e0b0e82cc26215188c245308a454292985c4e170e85c540b0d02ca673291c8c271289c4c070281c0546a309a4c068141a04e67309944a653098c86631198cc0622118844620e974a65b29168345a2896432592816030582995ca2550a9541a4d2192c844a0512882490492480480412086470391c8245029143a3d150e8343a0c8e450380c0e04e37128d42a35118cc2633110c82432108c42231100c02030138bc4a2d068b4542b118ac5029108a412290e87c341b0c86c261b0a85c26170385c1a0f0383c140b0482c060b, 230)
def s26D (i : Nat) := decodeNode 1 2 0x0 i
def s26L := dagLookupLinks 0x0 0x0 1 1 1 1 1 2
def s26T := dagTraceTags s26M 230 (dagTagBases s26W 0x1e383fc01c07fffffffffe000000000fffffffffffffffffff00000000449ec0f86c1ffffc000007fffffc003ffffffffffff8000003ffff00000c7003900e7e000ffe001ffff00fe0fe00000000001fffffffffc3fffa463381b8c607803fc7f87e003ffc7e07fffc03ff007fffffffffffffe7c0c1c7e7fd89f8ccf99f27ccfffff01ff800000001ffc000fc03ff001b0007041380070203c07c1c03823e007c1fffc00007c0fe03ffffffff0e07001f8fe113f708e18c4f098fff 0x1020300c000000000800020019469209687ecb66acd54000000000618c3870b82e1ce3c7000002040330972d17d457fb40000025aab78000718d1a391e470040023cf8c40c133da34ba0aea000ffe001695500fc0da0200480409129a30ec9981c2c59a6196ca4e04802544a87e000d785a27ffac93dd093df57b5fcb7dfeb99f79e6f6e589f8ccf99f27ccebbfb015aa00022000b550442d00b20a602c43198180050200c02c1c03822e142e1d7b444125506a825959a74cf76b79dc9de111b708e18c4f09856d 230) 9 s26D
def s26S := dagTrace s26M s26W 9 s26D
def s26E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s26B := dagMoves s26E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26O : DagMovesOK s26M s26G 128 s26B := dagMovesOfCheck (by decide +kernel)
def s26Y := dagCheckNode s26M s26G s26H (dagKnownCloses s26G s26C) 0 s26S s26B s26L s26A s26T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26R : dagCheckRoots s26M s26G s26H (dagKnownCloses s26G s26C) s26V (dagRef 0 s26S s26B s26L 0) s26W 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26N : treeBlock 0 0 s26Y = true := rfl
theorem s26U : Known s26C := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5K) s3K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26K : Lower s26M s26W s26G 10 := by
  apply lowerDag _ _ _ _ s26O _ _ _ s26U _ s26R s26N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26W; decide +kernel
  · decide +kernel
  · simp only [s26C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s27M : Nat := 0xaaaaffffaaaaffffaaaaffffaaaaffff
def s27G : Nat := 0xaaaafffcaaa0fff0aaaaaa0088808800
def s27W : List Nat := [0x8888cccc8888cccc8888cccc8888cccc, 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0, 0xaa00ff00aa00ff00aa00ff00aa00ff00, 0xaaaa0000aaaa0000aaaa0000aaaa0000, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xaaaaffff00000000aaaaffff00000000, 0xaaaaffffaaaaffff0000000000000000]
def s27F : Nat × List Nat × Nat × Nat := (s27M, s27W, 10, s27G)
def s27C : List (Nat × List Nat × Nat × Nat) := [s3F, s20F]
def s27H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 23, 41, 49, 68, 72, 98, 11, 11, 11, 11, 11, 29, 39, 46, 83, 97, 29, 29, 29, 29, 29, 29, 29], rfl⟩
def s27V := unpackWitnesses s27W [5641, 273939, 529923, 798215, 1054218, 1331721, 1607684]
def s27A : Nat × Nat := (0x121101844031100a44001105c3f138fc3a3f160f44a3d0c8f42a3d068f4543b118ec323b098ec5039108e43a39088e41239130dc4a37118dc2a37098dc0e37138d44835108d43a35088d40a35298cc4e33110cc4233088cc0633288c44a31118c440310c8c42a31098c40231160bc542f130bc4a2f118bc1c2f068bc0e2f170b4502d138b4482d108b43a2d060b4122d028b45c2b140ac4e2b110ac422b050ac122b018ac5829150a44a29118a440290c8a41a29040a402290c87c2a1f0987c1c1f0687c0e1f2986c3a1b0886c141b0486c061b0885c0c170285c06171703c4e0f0e83c180f0503c120f0303c0a0f0183c860b1502c460b0c82c260b0702c1a0b0402c0e0b0102c020b0e9884e48170c4a6293085ca648171203a48299105c44139103a441705cc20b299885c6213988c24830910a631138c43a31170a44e290e8a4a60b1702c4e0b0e82cc262308c4c2292985c4e170e85ca673309c4a271171b8586c151a8c269301a050681399c4c66309944a653019048643098c86631198cc0622118844620e974a65b2896432592995ca2550a9541c4e06934184c2192c844a0512882490492480480412086470391c8446031188245029148044021103a3d0c8e44e37128d42a35118cc2633108c42231170bc4e2f160b44a2d068b4542b118ac5029108a412290e87c321b0986c2a170985c0e170703c1a0f0383c140b0482c060b, 230)
def s27D (i : Nat) := decodeNode 1 2 0x0 i
def s27L := dagLookupLinks 0x0 0x0 1 1 1 1 1 2
def s27T := dagTraceTags s27M 230 (dagTagBases s27W 0x3e0000000000000000000000000000c7f3e0041fffffffffff8000000007ffffffffffffffffffc000000002c00e7e1c7ffffc000001ffffc0001ffffffffffffffffffffffffffff380c1ffbfc4b38fea6667fffffff07ffffffffff000000003fffc00000a020700bf00003f80001ff003f001ffff0000003fffffffffff0fffff570443f903f000f1ff80603ffe3ffff803ffc000ffff80003f03ffe00023e080038c3f023f01ff70f827e01c1e0fc0fc03fc01fe00fffffffff880f807cf28c3f49387813318fff 0x8200000000000200004001c8670479c62b66c35550000000086c6638e1c70f8f87c7c0000300c01a9b7acdd2fffb40000006af780004deef7efdfbc6cb6566defbb65dd5ddb6fddffc4b38fea6667fd6bfdb01319861a28e0004000238e208030256485322d00003f8000195003e0116b5500400231b1d8d8e9960bc2b8a35906a823900091ca80602b5c36f7d8135d5044b7b6d0511741bcc0d38de63ee18c35020f00ab70f825e0981a0ae0e489b6816aa03655caf6676eb9b70d28c1b493878133182ed 230) 9 s27D
def s27S := dagTrace s27M s27W 9 s27D
def s27E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s27B := dagMoves s27E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27O : DagMovesOK s27M s27G 128 s27B := dagMovesOfCheck (by decide +kernel)
def s27Y := dagCheckNode s27M s27G s27H (dagKnownCloses s27G s27C) 0 s27S s27B s27L s27A s27T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27R : dagCheckRoots s27M s27G s27H (dagKnownCloses s27G s27C) s27V (dagRef 0 s27S s27B s27L 0) s27W 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27N : treeBlock 0 0 s27Y = true := rfl
theorem s27U : Known s27C := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s20K) s3K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27K : Lower s27M s27W s27G 10 := by
  apply lowerDag _ _ _ _ s27O _ _ _ s27U _ s27R s27N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27W; decide +kernel
  · decide +kernel
  · simp only [s27C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s28M : Nat := 0xaaaaaaaaffffffffaaaaaaaaffffffff
def s28G : Nat := 0xaaaaaaa8fff0fff0aaaaaa00c8c08800
def s28W : List Nat := [0x88888888cccccccc88888888cccccccc, 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0, 0xaa00aa00ff00ff00aa00aa00ff00ff00, 0xaaaa0000ffff0000aaaa0000ffff0000, 0xaaaaaaaa00000000aaaaaaaa00000000, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xaaaaaaaaffffffff0000000000000000]
def s28F : Nat × List Nat × Nat × Nat := (s28M, s28W, 10, s28G)
def s28C : List (Nat × List Nat × Nat × Nat) := [s3F]
def s28H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 22, 41, 49, 68, 72, 99, 11, 11, 11, 11, 11, 14, 26, 29, 39, 83, 97, 14, 14, 14, 14, 14, 14], rfl⟩
def s28V := unpackWitnesses s28W [5641, 273426, 529923, 797702, 1069577, 1316362, 1607684]
def s28A : Nat × Nat := (0xd0ec323b098ec42390e8e43039088e41239128dc46370a8dc2637038dc4e35108d43a350a0d42235028d4a633138cc4233090cc2233018cca231128c446310c8c42a31098c42031008c44a2f118bc1c2f068bc0e2f138b4422d0e8b4182d048b40a2d138ac422b050ac122b018ac4a29118a43229068a41029008a4381f0d07c321f0a87c261f0707c1a1f0387c3a1e0c078281e09078181e050780c1e2986c3a1b0c06c241b0886c141b0486c061b2985c4e170e85c28170905c22170305c0a170185ca4160e0582a16098582016038580816010584e0f0e83c180f0503c120f0303c0a0f0183c860b1182c320b0982c1a0b0402c0e0b0102c020b0e98c4e48070c4c2160d18c1c630d110a629299203a48299104e440e91034310d0a41c293082cc2480d1201c48309101c44298c44e310e8c44e290e8a4a616138583a162982c4e0b0e82ca6631398cc231308a4341607058340b0702ca673309c4a271309a44e67309944a652198c46630e974385c2996ca45a0d168a2590c964a0580c160a65729158a2550a954a0540a1501c4e06934184c2192c844a0512882490492480480412086470391c8446031188245029148044021103a3d0c8e44e37128d42a35118cc2633108c42231138bc4a2d068b4462b108a412290e87c381e0d0781c1e0d06c321b0986c2a170985c0e170a0582416030581c0f0683c0e0f0502c120b0182cc263, 230)
def s28D (i : Nat) := decodeNode 1 2 0x0 i
def s28L := dagLookupLinks 0x0 0x0 1 1 1 1 1 2
def s28T := dagTraceTags s28M 230 (dagTagBases s28W 0x33be1f00181ffffffffff800000001fffffffffffffffe03fffe01ffffad0783e3f9ffe99629999fffe3f1fffffffffffffff800000000000002b41c0f81e1ff000000007fff00001ffffffff800001fffffffffe00003004039c16703fff80001ff03ffe03fc000001fffffffffff00007fffd070fc18e2620ff81ff80603ffe07e00ffe0007ff001fffc03fffffe0012380c1c0607301ff01ff70e3c7fc383e07e01f03e07fffffffffffffe7002007f9f13386138781324fffff 0x4100000000000808040004004683284961ea357435550000000017bff7dfeefbdfa77032f966997f5d1f8cbfff87fe99629999fffe1f0dc431830c18c31800000040004020140432524e0bd000000001ab600001ee31d34f008011f1e3e2f1f080608bee22b6c5503fff800019503bec0334040020638c773666620203c162b93cd2921e00ca81ca806009fc06c08ada8245ed8492f5501cccdcc14e45915eda2853002f00ab70e345bc281706a48d82a8268b95cacacae99bedcdd6d9f133861387813243adda 230) 9 s28D
def s28S := dagTrace s28M s28W 9 s28D
def s28E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s28B := dagMoves s28E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28O : DagMovesOK s28M s28G 128 s28B := dagMovesOfCheck (by decide +kernel)
def s28Y := dagCheckNode s28M s28G s28H (dagKnownCloses s28G s28C) 0 s28S s28B s28L s28A s28T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28R : dagCheckRoots s28M s28G s28H (dagKnownCloses s28G s28C) s28V (dagRef 0 s28S s28B s28L 0) s28W 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28N : treeBlock 0 0 s28Y = true := rfl
theorem s28U : Known s28C := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28K : Lower s28M s28W s28G 10 := by
  apply lowerDag _ _ _ _ s28O _ _ _ s28U _ s28R s28N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s28W; decide +kernel
  · decide +kernel
  · simp only [s28C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s29M : Nat := 0xaaaaaaaaaaaaaaaaffffffffffffffff
def s29G : Nat := 0xaaaaaaa8aaa0aaa0ffffaa00c8c08800
def s29W : List Nat := [0x8888888888888888cccccccccccccccc, 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0, 0xaa00aa00aa00aa00ff00ff00ff00ff00, 0xaaaa0000aaaa0000ffff0000ffff0000, 0xaaaaaaaa00000000ffffffff00000000, 0xaaaaaaaaaaaaaaaa0000000000000000, 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa]
def s29F : Nat × List Nat × Nat × Nat := (s29M, s29W, 10, s29G)
def s29C : List (Nat × List Nat × Nat × Nat) := [s3F]
def s29H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 22, 41, 48, 69, 73, 99, 11, 11, 11, 11, 11, 26, 29, 39, 46, 83, 97, 26, 26, 26, 26, 26, 26], rfl⟩
def s29V := unpackWitnesses s29W [5641, 273426, 529923, 797702, 1069577, 1346053, 1578506]
def s29A : Nat × Nat := (0x118c440310c8c42a31098c42031008c45030120c04430108c030300a0c02430088c00030160bc542f130bc4a2f118bc1c2f068bc0e2f170b4502d138b4482d108b43a2d060b4122d028b45c2b140ac4e2b110ac422b050ac122b018ac5829150a44a29118a440290c8a41a29040a402290e07c341f0c87c2a1f0987c1c1f0687c0e1f170783a1e0c078281e09078181e050780c1e2986c3a1b0c06c241b0886c141b0486c061b2985c4e170e85c28170905c22170305c0a170185c4c160e0582a16098582016070580e160205804161703c4e0f0e83c180f0503c120f0303c0a0f0183c860b1502c460b0c82c260b0702c1a0b0402c0e0b0102c020b0e98c3445308583463171244e4917114a6291718c3449298c05c30138c03a300d0a4c20b299243a49299144e450e914c2300d0c05c29138a43a29298585c16138583a162982c5c0b1382c3a0b2998c4e6330924c245308a434160d02ca673309c4a271309a44e67309944a652198c46630e974a65b2896432592995ca2550a9541a4d2192c82490492486470391c8245029145c3e0e8f4583c0e0f0543a0d0e83239140e03038138dc4c36128d42a35120d02834118cc2633110c82432108c42231100c02030170bc4e2f160b44a2d068b4542b118ac5029108a412290e87c381e0d0781c1e0d06c321b0986c2a170985c0e170a0582416030581c0f0683c0e0f0502c120b0182cc263, 230)
def s29D (i : Nat) := decodeNode 1 2 0x0 i
def s29L := dagLookupLinks 0x0 0x0 1 1 1 1 1 2
def s29T := dagTraceTags s29M 230 (dagTagBases s29W 0x3f803ffffffffff00ffff803fffff7f0fe70ffbfffffe84b333ff8fc7f0000000000000000000000000000dec0f8003c7fffff80000000000007ffffffffffff000000000000000246f81f00c9ff0001ffffffff00001ffff000000003ffffffffff00000203c063c01703f807fffff003ffe000003ffffffffffffff00003ffffc350f070f2a20f1e1ff0003fffe07e0000ffff80003fffc03ffffff8006200383c050723c7f83f00f83c7fc00003fc01fe00fffffffffffffffec20400ffc713489918c3c318fffff 0x2e8886cb6566d3b40cbe59919775694b7f3bbf9fffffe84b3316b87c3700000000000000002020000004002121a4222e7a9b35000000000000070783e3e1f1f00080004040300c00ba64566678bd000152eaabde000013c1e000400023e1e3e2f0f0200c0d166ea6661d03f802b4555003bec0084431b1d8d8ee6e66620222f0ae36b592d5506009121ff0002b5fc06c1088b7b6d05125f5501cdcef30348e9c59ddd00520c2f83f00f8345bc22111b6816aa04d8b95cacb72bd997feaceeec713489918c3c3183adda 230) 9 s29D
def s29S := dagTrace s29M s29W 9 s29D
def s29E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s29B := dagMoves s29E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29O : DagMovesOK s29M s29G 128 s29B := dagMovesOfCheck (by decide +kernel)
def s29Y := dagCheckNode s29M s29G s29H (dagKnownCloses s29G s29C) 0 s29S s29B s29L s29A s29T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29R : dagCheckRoots s29M s29G s29H (dagKnownCloses s29G s29C) s29V (dagRef 0 s29S s29B s29L 0) s29W 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29N : treeBlock 0 0 s29Y = true := rfl
theorem s29U : Known s29C := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29K : Lower s29M s29W s29G 10 := by
  apply lowerDag _ _ _ _ s29O _ _ _ s29U _ s29R s29N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s29W; decide +kernel
  · decide +kernel
  · simp only [s29C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s30M : Nat := 0xccffccffccffccffccffccffccffccff
def s30G : Nat := 0xccffccfcccf0ccf0ccff8800c8c08800
def s30W : List Nat := [0x88aa88aa88aa88aa88aa88aa88aa88aa, 0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0, 0xcc00cc00cc00cc00cc00cc00cc00cc00, 0xcccccccccccccccccccccccccccccccc, 0xccff0000ccff0000ccff0000ccff0000, 0xccffccff00000000ccffccff00000000, 0xccffccffccffccff0000000000000000]
def s30F : Nat × List Nat × Nat × Nat := (s30M, s30W, 10, s30G)
def s30C : List (Nat × List Nat × Nat × Nat) := []
def s30H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 22, 48, 68, 74, 98, 11, 11, 11, 11, 11, 11, 21, 26, 39, 46, 83, 97, 21, 21, 21, 21, 21, 21], rfl⟩
def s30V := unpackWitnesses s30W [5642, 273426, 529923, 797716, 1059846, 1335312, 1607684]
def s30A : Nat × Nat := (0x90e8143a130dc4a37118dc2a37098dc0e37170d84e36120d844360a0d82436030d84e35120d442350a0d42235028d44c34128d040340a8d02034020d0a633138cc4433108cc2433088cc0633290c85432130c84632100c83432098c82032010c8c231288c44a31118c440310a8c42631080c40231300c0a030120c04430108c02830090c02230000c0542f130bc4a2f118bc1c2f038bc5c2b138ac442b108ac142b018ac341f0a87c261f0707c0e1f17078281e09078141e03078a61b0906c221b0506c061b2985c4e170a05c24170885c0c170285c0617290584c16098582016070580e160205804161703c4e0f0503c0c0f0283c060f2182c540b1182c260b0702c0e0b0102c020b0a9882a4a308584e4a0d110346230928a644171104e44298c05c30138c0c20b0a82ca662171884e62299285c4a309102a44308c034300a8c0a616170584e162982c5c0b1382cc2620d12834160a858340b299cca472309c4a271301c0a070171b8546a1399c4c66309944a653019048643098c86631198cc0622118844622996ca45a0d168a65729158a2550a954a0540a1501c4e2192c844a0512886470391c8446031188245029148044021105c3e150e8343a138dc4c36128d42a35120d02834118cc2633110c82432108c42231100c02030170bc4e2f150ac462b0d0781c1e0d06c261b0a85c26170385c2816090580c160703c0e0f0502c060b, 230)
def s30D (i : Nat) := decodeNode 8 21 0x669c0028de19a6980434c04930324914a5408071e24a0e2f446f61c37a4b1bcc40de3356f194b78c51bc024de3486c02631004160c80ae31c571a4293d1141870a092c50310280cf94066ca031450008a80021400989e04c4e020270131340689a0244c32a258d61240187400d393201b8100de4a06af54344aa1a0d50d126866034334a4193160c5268626343119a1880d0c64a05ef442f1aa170150b92805a0282d624160120b065056f482a01e153158a52b452028280081449409de884ec38270151380a49c0224e05426326129900946384a01c25024120c708c07844030200081049407de883ec381f4960f80987c04a3e0111f4aa0f0d30746803a3341d1940e804075890389481c19a0d8ca06402032c561862a0c00c0618ac2e34c170180b0d30564a026f441361c09a4b04cc40266541292888c94045e8822c381149608992444c402234a111a4888d2044682223141100408802041e881b250097a204b0e025258126200918a0481382403412008094960401601c0980e0400700e03c94019e880cc380649603192818c840c6200618e830c501809c0c04d060260301041806a0c01106004030d680c664063260302b0180a80c03c07250027a20130e009258046200218a0101380804c0401a020048100200a4a203250017a780bd2c05e8a02f440162780b12c0588602c3f0161c80b0e00529e0294b014a180a4fc0526e029330149680a4b004c9e0264b013218098fc04c6e02633013108098800469e0234b011a1808cfc0466e0233301195808c9c0463e0231b0118a808c500409e0204e0102580810c0407e02037010198080ac0404e020260100f80806c040340201301007808024040100207f00 i
def s30L := dagLookupLinks 0x148029005200a40148029005200a40148029005200a40148028c15102a201420a8405080a10142028405080a10142028405080a00540028005000a00140028005000a00140028005000a00140028005000a00140028005000a00140028005000a00140028005000a00140028005000a00140027e0cfc09f813f027e04fc09f813f027e04fc09f813f027e04fc09f813f027c0cf419e813c06760cec09d813b027604e819d013a027404e809d013a02720ce409c8139027204e409c8139027204e409c8139027204e409c8138066e0cdc09b8137026e04dc09b8137026c0cd029a013306640cc4198032f065c0cb4191952206440484190812102420484090812102420484090031f063e047c08f031e023c047808f011d06380c6828b8716062a0c501898312061e1c1898205010dfe13f817e82fd01f80bf007e00fc01f803f007e00fc01f803f007e00fc01f803f007e00fa09e053c007704ee01c8538436f84de05b22b6406794cd0992231c26302c4098412fc35998b109582aa825482a80550029434c989805262a442480290011c122c3448487090c0a1803e147a08da69b0136006c00d609ac035806a04c2498012d8a4b4096012c0228c3a2c03c8001 0x758d01da328768cd1d8010750101d8028758cd1d40106b8c91b604c6c8061b000c6b8c61d2024740c91ce34c73a5298e008729951cc01c721921c6648711921ae318709921cb2506d8d31c8f4471b0e1c492c709881a4341700cd5be3296f0c51ba0126e0021b6f486e0d21ae3486d81318c0086a8d31a834c698d31b40106c9901b031c6b8071a204c680d319e04c670d31ae34866810198034650041acf446ab0e1a892c699881a433e688cd9a03146780459c00866813196034660131960406480419404c6480d1900246399518c3583a8d618a00c60c9416af445330e12c92c3e9880d03322d0c9888314620034740086199018404060c94168f4452b0e12a92c3e1880e834e338cc8b2326218c5074008603d517e9545f0d517a9345e00d1769485d3161729345c18d16e3345b00d16b2505a3d1148c384a24b0f6620398d38cc3322c0c98843141d00216635459015154c3e58a501023315800a15ec485701215a328563d215603c5531595295a328cc1500285380414d25052bd1148c3849a4b0f4620388d38ae326208c514602a5100a5420111d0021400543681313e64c4f19013a31c2b00913801c4d8120aa0184d0c713203c2a0c91300304b80412d2504abd1128c3849a4b0f2620360d38c8326200c5124026488095200111d00211e954470d311a340460cd11632845004112c484425210e334430ca10a01042315906c544100c102c56400d30fe030298060fc34c3ec940f8f443db0e0f492c3c9880d634e318c98a431a1f8c50740083c1950940083bc944ed2503abd10e8c3839a4b0e4649389880e034a378d24dc348368d04d8314358020d400834bd1092314344940cef443330e0ca92c321880c6314310138c201a300020be92c240c50bc0582e8130b80402d8070b52502cbd10b0c382ba4b0ac64a2a9908a8620298c74a4314288138a004d2781309c0412680d4980112580209435a248cc8903262381588c02a2280788925021bd1084c3820a4b0806201f8c507c04e1e80987801a1d8024740081cc944712501bbd3c6cf4b1abd1468f4419b13c64c4b18b10c60c3f17b0e45cc3816a53c5894b15a50c5493f14a4dc5093313a4b44c92c12993c4864b11990c4463f1098dc406330f98843c6200e8d3c3834b0d8d0c3433f0c8cdc303330b8cac2c3270a8c7c2831b098c542431408813c2004e07812c1c0430680fc180370580cc1402b04809c1002603807c0c01b0280680801301803c040090080200007f 15 6 13 8 1 7
def s30T := dagTraceTags s30M 230 (dagTagBases s30W 0xdfc1fc018ffffffffff800000000ffffffffffffffffff80000000000210e70e043ffffc00001fffff0003ffffffffffffffe001fffffffc000203803f06fc000ff8007fffc3ff0fffe001fffe00007ffffffffffffffd81fc1fff0f0ffe1fe1f0f0fffff000000000000001ffffffc0003fff5206300e903000e078070003fc0f3fffffe000000007e07fe0fffffc00a70031c180bf007f1ff3f00ccff0fc07e07f007fc01ffff07ffc03fff0006000e1b0b38962660b333cf8f 0x4080603000000042020008023252a490fc2b6dd35500000000038f1c70e1e170b879e02004040c180cb7368dc0affb400001baaaf00021830c346872391c001c672e2c0010cd2325c8fd4000ff800115542f60ebd7041d7da24126fddefbd5edf7f877e7c5fb70f06fe1fe1f0f0ff6fd020000004400001145290800228480c909124d030002048070002b80a35ebaea808048243782f20664ed833436b52d880b5000b0ab3f00c4b707d056a6b127b4246aad0572c913b5f36f6edb2b0b38962660b3314785 230) 9 s30D
def s30S := dagTrace s30M s30W 9 s30D
def s30E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s30B := dagMoves s30E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30O : DagMovesOK s30M s30G 128 s30B := dagMovesOfCheck (by decide +kernel)
def s30Y := dagCheckNode s30M s30G s30H (dagKnownCloses s30G s30C) 238 s30S s30B s30L s30A s30T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30R : dagCheckRoots s30M s30G s30H (dagKnownCloses s30G s30C) s30V (dagRef 238 s30S s30B s30L 0) s30W 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P0 : treeBlock 0 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P8 : treeBlock 8 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P16 : treeBlock 16 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P24 : treeBlock 24 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P32 : treeBlock 32 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P40 : treeBlock 40 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P48 : treeBlock 48 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P56 : treeBlock 56 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P64 : treeBlock 64 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P72 : treeBlock 72 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P80 : treeBlock 80 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P88 : treeBlock 88 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P96 : treeBlock 96 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P104 : treeBlock 104 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P112 : treeBlock 112 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P120 : treeBlock 120 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P128 : treeBlock 128 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P136 : treeBlock 136 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P144 : treeBlock 144 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P152 : treeBlock 152 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P160 : treeBlock 160 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P168 : treeBlock 168 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P176 : treeBlock 176 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P184 : treeBlock 184 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P192 : treeBlock 192 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P200 : treeBlock 200 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P208 : treeBlock 208 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P216 : treeBlock 216 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P224 : treeBlock 224 8 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30P232 : treeBlock 232 6 s30Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30N : treeBlock 0 238 s30Y = true := (@treeBlock_merge 0 128 110 s30Y (@treeBlock_merge 0 64 64 s30Y (@treeBlock_merge 0 32 32 s30Y (@treeBlock_merge 0 16 16 s30Y (@treeBlock_merge 0 8 8 s30Y s30P0 s30P8) (@treeBlock_merge 16 8 8 s30Y s30P16 s30P24)) (@treeBlock_merge 32 16 16 s30Y (@treeBlock_merge 32 8 8 s30Y s30P32 s30P40) (@treeBlock_merge 48 8 8 s30Y s30P48 s30P56))) (@treeBlock_merge 64 32 32 s30Y (@treeBlock_merge 64 16 16 s30Y (@treeBlock_merge 64 8 8 s30Y s30P64 s30P72) (@treeBlock_merge 80 8 8 s30Y s30P80 s30P88)) (@treeBlock_merge 96 16 16 s30Y (@treeBlock_merge 96 8 8 s30Y s30P96 s30P104) (@treeBlock_merge 112 8 8 s30Y s30P112 s30P120)))) (@treeBlock_merge 128 64 46 s30Y (@treeBlock_merge 128 32 32 s30Y (@treeBlock_merge 128 16 16 s30Y (@treeBlock_merge 128 8 8 s30Y s30P128 s30P136) (@treeBlock_merge 144 8 8 s30Y s30P144 s30P152)) (@treeBlock_merge 160 16 16 s30Y (@treeBlock_merge 160 8 8 s30Y s30P160 s30P168) (@treeBlock_merge 176 8 8 s30Y s30P176 s30P184))) (@treeBlock_merge 192 32 14 s30Y (@treeBlock_merge 192 16 16 s30Y (@treeBlock_merge 192 8 8 s30Y s30P192 s30P200) (@treeBlock_merge 208 8 8 s30Y s30P208 s30P216)) (@treeBlock_merge 224 8 6 s30Y s30P224 s30P232))))
theorem s30U : Known s30C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30K : Lower s30M s30W s30G 10 := by
  apply lowerDag _ _ _ _ s30O _ _ _ s30U _ s30R s30N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s30W; decide +kernel
  · decide +kernel
  · simp only [s30C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s31M : Nat := 0xffffffff00ff00ffffffffff00ff00ff
def s31G : Nat := 0xfffffffc00f000f0ffffaa0000c00000
def s31W : List Nat := [0xaaaaaaaa00aa00aaaaaaaaaa00aa00aa, 0xcccccccc00cc00cccccccccc00cc00cc, 0xf0f0f0f000f000f0f0f0f0f000f000f0, 0xff00ff0000000000ff00ff0000000000, 0xffff000000ff0000ffff000000ff0000, 0xffffffff00000000ffffffff00000000, 0xffffffff00ff00ff0000000000000000]
def s31F : Nat × List Nat × Nat × Nat := (s31M, s31W, 10, s31G)
def s31C : List (Nat × List Nat × Nat × Nat) := []
def s31H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[22, 41, 48, 68, 98, 104, 22, 22, 22, 22, 22, 22, 21, 39, 46, 83, 97, 21, 21, 21, 21, 21, 21, 21], rfl⟩
def s31V := unpackWitnesses s31W [21032, 273428, 535570, 807457, 1059846, 1335312, 1607684]
def s31A : Nat × Nat := (0x121102844031100a44001105c3f138fc583e150f84c3e160f44a3d0a8f45c3c140f0483c0a0f0543b118ec263b170e8503a110e8243a140e44239088e45838150e04038080e04c37128dc46370a8dc2637038dc5c36138d84836110d82836090d80c36138d44835108d42835088d40a35160d04c34128d040340a8d02034020d0a633138cc4433108cc2433088cc0633290c85432130c84632100c82632080c80432308c4a231128c44631100c42a31098c42031008c4c030280c05030120c04430108c02830090c02230000c0582f150bc4c2f128bc462f038bc5c2d140b44e2d120b4422d028b45c2b140ac4e2b110ac422b018ac5829150a44a29118a44029008a4a6171385c28170905c22170305c0a170185ca416130582616080580e160205804160a9a02a6230858a668139a0a629299105c4413910a630170c04e300a8a45c68299885c6213988c2440a910c2300a8c05c29138a4a616170584e16309a0c262308a42a16299cca472309c4a271301c0a070171b8586c151a8c269301a050681399c4c66309944a653019048643098c86631198cc0622118844622995ca456289542a552815028542191c0e47211180c46209140a45201100844170f8583c150e85038138dc4c36128d42a35120d02834118cc2633110c82432108c42231100c02030170bc4e2f160b44a2d150ac462b140a442290a85c26170385c2816090580c16, 230)
def s31D (i : Nat) := decodeNode 9 22 0x187190496640c41901946386518d19462cc5189194620c51861a05e06817531455c6395700e55d87152496548c415218a5480215061c5392594e3105386294e0045386394d18e520039483145106394400e5118713f4964fcc413f18a4fc0213d61c4ed2593b3104ec6293b0044ec6393a18e4dc0393718e4d80393618e4cc0393318e4c80393249a4b8c512a1944a8c51291944a4c511b194469298ff0143fc078f519e3b0090d9018361878c60242f0060bb4a02d5268b549a2ac050aa928290c50a431a28de88a261c289258a2315288c52a2314288c40a218f28803ca24a42806909e1a0278c909d1a42706809c32426cc508f02623989088324220c9883498205e888061c20125880321200c6480310a00c40801981f86507e3141f46607c1941f0c507b3141d8650763141d4650750081c52686f3141bc6506f7a21a98706a4961a8c406a18e1a1e886661c1992586631019862866314194c906418e1900386431418c650637a218987062496188c7c62315188c406218f18863a6218e1886286200f18803a6200e1880106218e1840386131418065060026181e885f61c17d2585f31f17cc545f31017c63c5f18e97c6385f18a17c03c5f00e97c0385f00417cc505e1941780985e01a178c505d1941740985d01a174c505c1941700785c4aa1592685449a14cc68531ac14c68053314140650500060f801a3d02a0f00803b01a0e80203a9280e406c3901a8e4022397aa0e0ca8381aa0e12683719a0dc068371a40d80903662c0d4c683519a0d4068350180d0018349280cde88330188cc01a3302a0c9280313140c4650310140c4078309280bde882f61f0bd8702f4a70bd27c2f4960bc0642f4ac0b8c502e1940b80502e0240b40482d00c0b40202d9280b1e882c61c0b007c2c01e8b006c2c0128b00322c0088b06a82b3260a8c802a31a0a86382a00e0aa4a8296240a4690290240a46382831a098038260180964a0247a209187024496090c9c2431b090c402401309063823928085e882161c08526c214960840542132a0806801f19a07c0201f6240780901e194075e901c62d0706b41b1ac06c6681b00806c0601a928065e881961c06525819327064c6c1931006463c1918a06404c191940612ac171a605a4a0147a20518701449b05125814315050c40140150512a81392884a4a0127a20498921261c04925812325048c9212324048c8212315048c401218f0486281200f048010120040464a00e7a20398700e49b0392580e315038c400e1950386280e02703806c0e0130380100e7a20352680d928031e880c62703187c0c61c8318700c496030c620c315030c520c314030c400c18f0306280c00f0300100c01a02d8700a49a024c680902c0240800901402403809928021e880861c0212940849b02125808315020c5208314020c4008195020652081940206280802702009a0802602006c0801a8200680800e82002208004021258073100158840349b00cc6c031ad00c694031a100c6640302b00c0940301b00c0540300f00e4a0027a20098700249b00925802315008c40021950086280202700807c0201b00804c02004808010029288064a0017a7805e96017a2805e88016278058960162180587e0161c805870014a78052960149b80526c0149980525a01496004c9e01325804c860131f804c6e01319804c5601315004c4e01310804c40011a7804696011a180467e0119b804666011958046540119380463e0118d80462a0118a00409e010270040960102180407e0101f00406e0101b0040660101580404e0101300403e0100d80402601007804012010040040fe00 i
def s31L := dagLookupLinks 0xce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce80ce41ce01ce00cdc1cd81cd80cd80cd41cd40cd40cd40ccc2cc81cc41cc40cc40cb83ca45ca40c9c2c942c901c882c841c801c782c741c701c700c682c680c641c5c2c542c540c540c540c501c500c500c500c482c441c440c3c2c381c380c341c301c2c1c281c280c241c201c1c1c181c102c0c1c042bfc2bf81bf02bec1be42bdc2bd42bd01bd00bd00bc82bc02bb82bb02ba82b9c3b9c0b9c0b981b980b845b801b7c1b7c0b685b641b640b640b5c2b542b4c2b442b3c2b342b283b280b280b241b240b105b0c1b081b080af45af01ae82ae02ad82ad02ac82ac02ab82ab02ab00ab00ab00aac1aac0aa42a9c2a942a8c2a8c0a8c0a8c0a8c0a8c0a881a880a880a880a880a880a880a880a841a801a800a800a800a800a800a7c1a7c0a7c0a781a780a780a780a780a780a780a6c3a681a641a601a5c1a503a4c1a481a480a441a401a382a380a341a340a340a340a340a340a340a340a301a300a300a300a300a300a300a300a300a2c1a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a2c0a281a241a201a1c1a142a0c2a0c0a081a080a080a080a080a041a040a040a040a040a040a040a040a040a040a0019fc19fc09fc09fc09fc09fc09f819f419f019ec19e429dc29dc09d819d419d019d009c829c809c809c809c809c419c409c019c009c009b829b029b009ac19a819a419a0199829884958c94c39442944093c29381930292c192c092c092c092c092819280924192409201920091c19181908490809080904190018fc18f038ec18e818e418e408d448d408c838a0a8a008982894188c288818880888087c38703864385838580858084c3838582c38185810280827fc37f427c0d7b437a837a0276cd760375437405708e6fc36e856b0e6a04690468436840684068016782670266c166c066816584658065806502650065006500650065006500650065006500650065006500650065006500650065006482610e60c160815fc35bd05a465983590257865684530e520450c54f854b514a444887449044414305420441c141c0414240c23c523c013c00388e38413783370236c13642354434c2305230012fc12f812f802c0e2b8227512701270026c1238d22c31ed01e811e411c8716d71681168016411640134c0f8f007d0001 0x1b30203620286b8080d600a1ab0043ae31c754038ee24d1db49a3a2640764638ec0071dc61c3b692c768c40eb0c51d40043a0340764650e78d01d81943826286cc680eb8ca1b361e3ac6286b8680ea8ca1ae61e3a86286cc638d70071c13143a631c748038d88c71ac00e38263c74c680d88ca1b13123a43406b0650d61891aa0043520086a0010d38021c10143800286fc050df0cd1cd1a037a334730680e58d01bb1943940406e8050dc8cd1c81a037033471c680e30d01b619438a3406d4650e20d01b419438262870c050d78041c2014364010738c50e48ca1cd314390328730c50e38ca1d13143a031c73c038e50041ce61c39a92c730c40e58c51c400438a31c728020e4b0e1c849638e620718628e28021c418e3860406b4020e10101b000838631c708038df18a1b919437a6286e0650de18a1b7194382628700638df8071ba00837cc386f5258de1881bb18a3680086d4638dd0041b961c37092c6dcc40db0c51b500436831c6cc080d880a1b20203600286cc638d90071b118e36001c6bc080d680a1ae0203580286bc638d70071ad18e35801c6ad268d50d31a819a35234c69c668d518a1a919435062869c650af18f1a631434a328691268d198a1a031433a32860c098b600916b00c2d4018578c48cf98a19c1942fe0345f8668be8cd17c19a2f604c691298d180a14201434403c684678b48c91681922ce324598648d001218902033e0305d80509c00617519433cc4e679878b20c91631922c4324584648ce8121860203380305cc050b280316018c26601866d280cd24d1721942be318665268968021974aa330028651290af18c1934a432494865e4a0cb18a18332632a634628650c380a1947a2326c38649258ab19059131532062963cc50c718818d18f31031463003cc28021837a431231c618038c5a5217b326314348624680c41921871a430c340614c90c200a13800c266018578c90c218a13831426632860c098bf80d12c0042fc9345f5268c13121813242f66285e8c50bca4d17849a30064c5fcc68bb8ca1740142fe9305d8638b980717e7a22fac385f1258bd99097a3192846265e4c42bc18817518a2e40085dc660bb0ca1753142e83305cc650b918a12b18a2e204c5bc068950c51700262dc0345c4c50b80ca1290042de6285b86509400216949a2c8634518680b424d16331a2b034c514680b680416749a2c463455c698b624d16b3142d432850c068af00a155026284028550698a08cd16518e2a604c500068a901313f01a2d2f445a1870b3a4b1663102be314574084ad81055102029602a5240529f00a134008a60008580c50a80d313d19a2ca31c53c0989e00d14e026276034591e88b1b0e1624962c2620580628ae01095a020a9a040528054a400a53a01426e0114bc010af98a14c1a6272334578c90ae8c715c00e2b6628568650a380d13600e264010565e88ac30e1574962ac63e554c54aa18815318f2a431d544638a80c514f00f29c01d534038a600214231429631c528038a498a14819428e04c4d4038988041467a228ac38511258a198f94231528262050063c9f8c753e18e27a3144f003c9d80753a00e2720084e0c509b8ca13602626a0344d0c50998ca1320262620344c0c50978ca12e01e2583344ac6489380a12a19224c0284b52a89624d12b49a2546344a46b0940d012731424c32829c6b09280311f92821af4440d88479b0e0dc49b1a692c2fcc6c591880981a51123421c4664260c512400687c00848c0a8910100971a42420344800208fc9410c7a2204c423c98706da4d8d249617c6362c4c40528d38881a10e033212c6288f00d91d01aa380110f80108dbd50ff49a2346544646a8628cd48702c23093445c6688b00d1151a422804844d8b07f25010149a2246344446688800d0fd62010634043c0608700310d928218f443c58706d24d8d149617a6362c0c40520d389619f0de3321286288580c50a00687c008360c505d8ca10902a14004c4212808398a1061940dc0304140506b98a0ba19420803c20006836809103928204f4440587c8030e0ff4a71fc93e3f5258681880af18a13e04e25407c7e00c8810151140291fc0502c0024490041f69583e8c507c8ca0f80141ac9342e4c68360cc0f70241ec0243d40307a0040f39281e4f443c587067a4b0ae31013c34e25067c3f0cd84818a1e003e3bc07a7700d8ed0129d80193ac0221f0020ea1aa1d264c3a0c807398d0e618e1ca01c3924a871b120e21a41c20483806386f98d0de00e1ba0301a80486e4940db7a21b4c383652586c1938d731b1ac6202e063c568c509d02712603e1f406c6a80986b00d0ee0191a40302b8024470041a831c34e4a0693d10d161c1a093633d2585b98a8ac31013834e24867c3e0cd86819308c3143380541f0020cd32a19834032c668650040c962419004831c650633d20c562d18835a30c6b0610cd0c10081800301980485fc940be7a217ac382f12585d9938ba31b1726202e063c5b8c509b02712203e1ec06c5b00986700d0ec0191940302b00244500416a3282d12ac598d30b2928162f442c187057a4d8ae49615a62a2b0c404d0d389019f0f433619064c220c50ab01507c0082a92a82a8020a992895125029de88533124a561c10e94d291258519928a2324942648280c824f98a89e31013a31e2706284d80789a0041320081506284c4940977a212cc3825526c4a24b093315124620244654480c508f02711c03623404c4600208b7a211493414c01044c940887a210ec4e21987c42b0e48461c10692c208c624098a8803148fe6281f8c403e8c787c18a0f601e1e80103c80d07861c0ee9341d8c68290c507502c0e80401cc050390070719280e0f441bd8703725286d49b0d892c1acc543518a4693140d062019c654330ca4651940c831418c09c310134610260c003617c06a2f00d05d00e8b801116c0102d24b0593100b0c4215d26c2b18d8551ad0a834a14c684290cc85102b0a004a13c06c2700a84d00f09925012de882530e04949b09092c11cc542318804519508831410c09c2100f84101b0800260fc0121f00203d9288792500ede9e1d3d2c397a2870f440dd89e1b312c35621868c3f0cd8721930e0314a786094b0bd26e1724d82d49985892d0ad25815193c2932585064309cc7e1318dc2531984862b08cc5411189c2131084062007c69e0f0d2c1d1a183833f06c66e0d0ccc1919583032a05c64e0b0c7c1518d82831504c62809013c1102702004b03c0860700fc0d01f01803702c06c0500cc0901581002701c04c03007c0500d80801300c01e0100240100400007f 16 6 13 9 1 7
def s31T := dagTraceTags s31M 230 (dagTagBases s31W 0x3e0000000000000000000000000000000db87e033fffffffff0000000007ffffffffffffffffffffffffffe000371fe78effffff0003ffffff001fffffffffffffffffffff8000007fff207019c7f00003f00ffffc03f07fffffe000000000000001fffffe0002703018a03f0000003c000ff03fffe0007fffffe000000007ff8007fff238061c40c3f03fffcfc03c3f07c07f01fff0007fff00001f81f81fffd800e075c28c3fc3c2b0f0ccfc18e1c387e03f01fc03fe007fffffff800408060ac12ce2ccc0b333ff8 0x10203018000000040403642513bf18adbaaa0000000087f76eddc78e3c3878b85e1f7df7c8080a6d75be2bffed0003faaaff0100224488c1860d1a191c870000005c58d64a2907500003f000155403605a64c98040020004000101861860000004941200390000003c000aa03ddf62046bd75ea808090245b6d143326c9bdaec40c3500555cfc03c2d26c47b095eb81075f512048dd16a9abd47fde1f0c28c1bc3c2b0f0cc6c4860c183e82b29ac53da090e5966e594fedafb7ec12ce2ccc0b331578 230) 9 s31D
def s31S := dagTrace s31M s31W 9 s31D
def s31E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s31B := dagMoves s31E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31O : DagMovesOK s31M s31G 128 s31B := dagMovesOfCheck (by decide +kernel)
def s31Y := dagCheckNode s31M s31G s31H (dagKnownCloses s31G s31C) 477 s31S s31B s31L s31A s31T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31R : dagCheckRoots s31M s31G s31H (dagKnownCloses s31G s31C) s31V (dagRef 477 s31S s31B s31L 0) s31W 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P0 : treeBlock 0 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P8 : treeBlock 8 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P16 : treeBlock 16 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P24 : treeBlock 24 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P32 : treeBlock 32 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P40 : treeBlock 40 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P48 : treeBlock 48 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P56 : treeBlock 56 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P64 : treeBlock 64 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P72 : treeBlock 72 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P80 : treeBlock 80 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P88 : treeBlock 88 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P96 : treeBlock 96 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P104 : treeBlock 104 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P112 : treeBlock 112 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P120 : treeBlock 120 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P128 : treeBlock 128 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P136 : treeBlock 136 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P144 : treeBlock 144 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P152 : treeBlock 152 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P160 : treeBlock 160 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P168 : treeBlock 168 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P176 : treeBlock 176 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P184 : treeBlock 184 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P192 : treeBlock 192 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P200 : treeBlock 200 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P208 : treeBlock 208 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P216 : treeBlock 216 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P224 : treeBlock 224 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P232 : treeBlock 232 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P240 : treeBlock 240 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P248 : treeBlock 248 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P256 : treeBlock 256 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P264 : treeBlock 264 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P272 : treeBlock 272 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P280 : treeBlock 280 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P288 : treeBlock 288 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P296 : treeBlock 296 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P304 : treeBlock 304 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P312 : treeBlock 312 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P320 : treeBlock 320 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P328 : treeBlock 328 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P336 : treeBlock 336 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P344 : treeBlock 344 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P352 : treeBlock 352 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P360 : treeBlock 360 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P368 : treeBlock 368 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P376 : treeBlock 376 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P384 : treeBlock 384 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P392 : treeBlock 392 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P400 : treeBlock 400 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P408 : treeBlock 408 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P416 : treeBlock 416 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P424 : treeBlock 424 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P432 : treeBlock 432 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P440 : treeBlock 440 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P448 : treeBlock 448 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P456 : treeBlock 456 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P464 : treeBlock 464 8 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31P472 : treeBlock 472 5 s31Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31N : treeBlock 0 477 s31Y = true := (@treeBlock_merge 0 256 221 s31Y (@treeBlock_merge 0 128 128 s31Y (@treeBlock_merge 0 64 64 s31Y (@treeBlock_merge 0 32 32 s31Y (@treeBlock_merge 0 16 16 s31Y (@treeBlock_merge 0 8 8 s31Y s31P0 s31P8) (@treeBlock_merge 16 8 8 s31Y s31P16 s31P24)) (@treeBlock_merge 32 16 16 s31Y (@treeBlock_merge 32 8 8 s31Y s31P32 s31P40) (@treeBlock_merge 48 8 8 s31Y s31P48 s31P56))) (@treeBlock_merge 64 32 32 s31Y (@treeBlock_merge 64 16 16 s31Y (@treeBlock_merge 64 8 8 s31Y s31P64 s31P72) (@treeBlock_merge 80 8 8 s31Y s31P80 s31P88)) (@treeBlock_merge 96 16 16 s31Y (@treeBlock_merge 96 8 8 s31Y s31P96 s31P104) (@treeBlock_merge 112 8 8 s31Y s31P112 s31P120)))) (@treeBlock_merge 128 64 64 s31Y (@treeBlock_merge 128 32 32 s31Y (@treeBlock_merge 128 16 16 s31Y (@treeBlock_merge 128 8 8 s31Y s31P128 s31P136) (@treeBlock_merge 144 8 8 s31Y s31P144 s31P152)) (@treeBlock_merge 160 16 16 s31Y (@treeBlock_merge 160 8 8 s31Y s31P160 s31P168) (@treeBlock_merge 176 8 8 s31Y s31P176 s31P184))) (@treeBlock_merge 192 32 32 s31Y (@treeBlock_merge 192 16 16 s31Y (@treeBlock_merge 192 8 8 s31Y s31P192 s31P200) (@treeBlock_merge 208 8 8 s31Y s31P208 s31P216)) (@treeBlock_merge 224 16 16 s31Y (@treeBlock_merge 224 8 8 s31Y s31P224 s31P232) (@treeBlock_merge 240 8 8 s31Y s31P240 s31P248))))) (@treeBlock_merge 256 128 93 s31Y (@treeBlock_merge 256 64 64 s31Y (@treeBlock_merge 256 32 32 s31Y (@treeBlock_merge 256 16 16 s31Y (@treeBlock_merge 256 8 8 s31Y s31P256 s31P264) (@treeBlock_merge 272 8 8 s31Y s31P272 s31P280)) (@treeBlock_merge 288 16 16 s31Y (@treeBlock_merge 288 8 8 s31Y s31P288 s31P296) (@treeBlock_merge 304 8 8 s31Y s31P304 s31P312))) (@treeBlock_merge 320 32 32 s31Y (@treeBlock_merge 320 16 16 s31Y (@treeBlock_merge 320 8 8 s31Y s31P320 s31P328) (@treeBlock_merge 336 8 8 s31Y s31P336 s31P344)) (@treeBlock_merge 352 16 16 s31Y (@treeBlock_merge 352 8 8 s31Y s31P352 s31P360) (@treeBlock_merge 368 8 8 s31Y s31P368 s31P376)))) (@treeBlock_merge 384 64 29 s31Y (@treeBlock_merge 384 32 32 s31Y (@treeBlock_merge 384 16 16 s31Y (@treeBlock_merge 384 8 8 s31Y s31P384 s31P392) (@treeBlock_merge 400 8 8 s31Y s31P400 s31P408)) (@treeBlock_merge 416 16 16 s31Y (@treeBlock_merge 416 8 8 s31Y s31P416 s31P424) (@treeBlock_merge 432 8 8 s31Y s31P432 s31P440))) (@treeBlock_merge 448 16 13 s31Y (@treeBlock_merge 448 8 8 s31Y s31P448 s31P456) (@treeBlock_merge 464 8 5 s31Y s31P464 s31P472)))))
theorem s31U : Known s31C := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31K : Lower s31M s31W s31G 10 := by
  apply lowerDag _ _ _ _ s31O _ _ _ s31U _ s31R s31N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31W; decide +kernel
  · decide +kernel
  · simp only [s31C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s32M : Nat := 0xffffffffffffffffffffffffffffffff
def s32G : Nat := 0xfffffffcfff0fff0ffffaa00c8c08800
def s32W : List Nat := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def s32F : Nat × List Nat × Nat × Nat := (s32M, s32W, 11, s32G)
def s32C : List (Nat × List Nat × Nat × Nat) := [s3F, s4F, s5F, s9F, s13F, s16F, s19F, s20F, s24F, s25F, s26F, s27F, s28F, s29F, s30F, s31F]
def s32H : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 22, 41, 48, 68, 72, 98, 11, 11, 11, 11, 11, 26, 29, 39, 46, 83, 97, 26, 26, 26, 26, 26, 26], rfl⟩
def s32V := unpackWitnesses s32W [5642, 267785, 535570, 792067, 1059846, 1331721, 1607684]
def s32A : Nat × Nat := (0x140ac4e2b110ac422b050ac122b018ac5829150a44a29118a440290c8a41a29040a402290e07c341f0c87c2a1f0987c1c1f0687c0e1f170783a1e0c078281e09078181e050780c1e2986c3a1b0c06c241b0886c141b0486c061b2985c4e170e85c28170905c22170305c0a170185ca4161305838160a8582616080581c16038580816010585c0f1383c3a0f0603c140f0483c0c0f0283c060f2182c540b1182c320b0982c1c0b0682c100b0382c040b0082c3a6213920c2160d110a6290d188a648171203a48299105c44139103a44298c05c30138c03a300d0a4c20b299885c6213988c2480d120c244308c03430170a44e290e8a4a616170584e160e858a60b1702c4e0b0e82cc262308a434160d02ca673291c8c271289c4c070281c05c6e161b0546a309a4c068141a04e6713198c26512994c06412190c2632198c4663301888462111883a5d0e170a65b29168345a2896432592816030582995ca456289542a55281502854071381a4d06130864b21128144a2092412492012010482191c0e47211180c46209140a45201100844170f83a3d160f0383c150e8343a0c8e450380c0e04e37130d84a350a8d448340a0d04633098cc4432090c84231088c44030080c05c2f138bc582d128b41a2d150ac462b140a44229048a43a1f0e078341e07078341b0c86c261b0a85c26170385c2816090580c160703c1a0f0383c140b0482c060b, 230)
def s32D (i : Nat) := decodeNode 9 22 0x6699e1a5664c697f32456c033360144c00332492848006916024444031113204406a90d1a04306910b3204286810a7a441c032f99283d64a0f27a23c8080e5024384680db1a03646a8cf620338668ce1a4334668cc62a310032c09282f00a8bb9282e5e88b99282d1e88b461c2d0050b302a2b64a0a37a228d870a349628cc40a31a728c0809b0242606689462424c6808a19a2286508a928211e888461c2112588431021069c841a1210682843201f58a87a61e1d92807032b1a8c906a32b1a068068320184c505f00c9524a050928135e884d01412e4a0487a21218704892810de884361c10d2584301a0ec06a3a0200e24a0369280cde88339280c1e883061c0c126a304960c0c54309280b5e882d61c0b40942d9280a1e882861c0a1294284960a0c9c283210a24a0277a209d870274a509d258271a00940202519a08c6502392807de881f61c07d2941f49607cc521f31007e4a01e7a20798821e61c0792581e31f078c7a1e31007863a1e18a0780821e0040780841d01b0740641d01507403c1d00d07401a1d02187006e1c0198700561c00f8700361c006872ab81b92806c6aa1baae069e881a6208692821a49e868c821a1a086aab81992d0664ac1902106406c1901506403c1900d0664a2189280600861801b8600561800f86003618aae05e4a0177a685de881732b05c6aa17aae05a4b416928059e88161a485a4a215928055e9e157a5855e8a157a2056ab814928051eb2147a2051870141ac8506aa1402b052ab81392804de881362d04d8b2134a084d2581331504eab812928049eb4127ab049e9c127a5049e881262d0486821219e84807c12aae0464a0117a20458b41162b0458841102d0440ac11025044034119288424a0107a7841e96107a2841e88106278418861061c04009e1002584007e1000d842ab80f92803de880f61c03d2580f1aa83eab80e92d03a4a00e7ad039e880e6250398700e4960386920eaae0364a00d7ad035eac0d7a7035e940d7a2835e880d62d0352580d32703467a0daae0324a00c7a20318b40c62b03189c0c6250318840c61c0312b40c4a10312580c32d030c9c0c19a8306620c0190324a20b92802de9e0b7a582de8a0b7a202d89e0b62182d8700b4a782d2960b49b82d25a0b49602eab80a928029e880a61c0292580a32b028c400aaae0264a0097a202587009496024cb40932c824684091a08246800919b0246640919502462809aae0224b4089288224a0087a20218940861c02125808320820c40081ab02009408aae01e4a0077a201d8700749601ccb40732701cc9a071ab01c6840719b01c6640719501c6520719401c62807aae01a4a0067ad019eac067a7019e94067a2819e880662d019258063100186b4061a701aab805928015e880561c0152b4054ab01529c054a501528405496815258053270146b4051a7016ab804928011e880461c0112580432d010cac04327010c9404321010c540402d0100ac040270100940402101006c040150124a20392800de9e037a580de8a037a200d89e0362180d870034a780d2960349b80d25a0349600cc9e0332180cc6e0331580cc400302780c0960302180c07e0301b80c0560300f80e4a202928009e9e027a5809e8a027a200989e02621809870024a7809296024a500926e0249680925802327808c860231b808c5602314808c40021a7808696021a180867e0219b80863e0218a8086280202700a4a201928005e9e017a5805e8a017a200589e01621805870014a78052960149b80525a01496004c9e01321804c6e01315804c40011a7804696011a180467e0119b80463e0118a804628010130040fe00 i
def s32L := dagLookupLinks 0xd181a30346068c0d181a30346068c0d181a30346068a1d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a28345068a0d141a2834506881d101a1874306841d081a087400e800d001a0034006800d001a0034006800d001a0034006800d001a0034006800d001a0034006800d001a0033f0e7e0cf839f033e067c0cf819f033e067c0cf439e833d067a0cf419e833d067a0cf419e833d067a0cf419e833d067a0cf419e833d067a0cf419e833d067a0cf419e833d067a0cf039e033c06780cf019d873b06760cec19d833b06760ce839d033a06740ce819a9735066a0cd419a8335066a0cd419a8335066a0cd419a8335066a0cd419a8335066a0cd41979b2f065e0cbc197832f065c1cb8197032e065c0cb4396832d065a0cb4196832d064e6c9c193832706445c88191032206440c88191032206440c8438f8b1e0e3c0c7818e0b191e2e2c5c18b83160e2a1c503890b1206240c44388831106201c3c387070e061c0c38187030d0e1a0c3418683082e100c20184030426080c10180130006000c00180030006000c00180030006000c0018002ff0dfe0bfc17f82fe0dfc0bf437e82fd05fa0bf037e02fb0df60bec17d82fb05f60bec17d06f90df01bdc37a0ef30de41bc817886f105e20bc417806ef0ddc1bb817702ee05d06ba017402e805c65b8837102dd2dba0b7036e02db0dae4b5836b02d605ac0b5816b02d50da81b4c36982d20da21b4036802d005a00b1d36382c7058e0b1c16382c7058e0b1836302c50d881b1016186c305841b0436006bf0d7c1af435e82bc0d761ae835b8eb7056c1ad815b02b60558aab015602ac05580aac35582a915520aa415406a805500aa015386a7054e0a9c15382a705483a9015186a305460a8c1500ea0053c2a7814f029e053c0a7814f029d0d3a0a7034e029c05380a7014e029c05380a7014e029c052c6a5814b029605225a44148828c2d180a2854502890d0a4a141428285050819fcb3f827f04fe09fc13f827f04fe09f073a9e740ce619cc135a26b04d6098d13182620cb2996412c82523ca219403280250048e9900f1f863d147a08ec51d823b047608cd113b212abf397adceeb9cc8b67968a2cbad81b2e1158daa945437a559475a8644fc81d1434ac60c4af9137422643cc06980ad30ef60ef801e0001 0x1dc00c3bc340778668ee8d01dd1a03ba34a770c50ee18d1db0143b6648624048c40cc1da9283b0f44731870df24b1953103af25072de88deb0e19449630c63e768032ec80a19e1a03af250729e88ddb0e19349630a63e760032ebc941c97a2374c38649258c218f98319e30433c758068c08cf1d33143000305fc660ea8121d400c3a66405f8048e90d51d11a03a034873cc80e70d01cd7a42fa63c5f0c78bd98f17a198397250729e88dcb0e19049639801972e4a0e4bd11b861c31e92c72a4a0e4bd11b761c31c92c720080e381219a19438c340714680bc8cc1781982ee3307106a8e1b101c219a2ec024704690e00cd1751982e80185cc030dfb151bd928376f446e5870c6a4b17231937c0196f64a0dd3d11b861c31892c5c4c64de0151bb928374f446dd870c5a4b1703192de3305b8c60dcc941b87a236ec38629258db00a1b502a36864c6ccc98d89901b032035e3346d24a0d9bd11b261c36292c6c0c40d78d39ac1a132e3145b404cd70101ab02435a048660638d60cd1ab62434e634698c68d298d1a431a34431c684638d00ca1aa1a03523346a0650b58091a792834cf44695870d224b1a331034434e684684d00d059618a2d4026679880cf99019d1a633cc54675878ce25019b32733234e668c50cd99599a324330340664caccc0d019732032c6286524a0c9bd119061c31a92c5a4c64ca806594928324f4463d870c624b168319327250649e88c730e18b4962ce632598660c880a16531832125063de88c730e18a4962c83246364a0c63d118b61c31492c58cc4cc1b151611ac31203461a4a0c2bd117d61c2f29355c9258b498818801aac004c61c080c34941847a2304c4a5f1870bc24d5714962d062057c69cc2c941847a2302c4a5ed870bba4d5704962ce62057869cae016183928304f44605870c024d57f4962fc62a5bcc40b30c515d0272fb2505f1e88bdb0e16e4962ca62056c69cbd0129743142e66285e64a0bc3d117761c2ec94a5d5258ba1939733212c831456809cb94941717a22e0c385bd294b724b1633102b234e560098b68d016c0082d63345a8650b4c941687a22cec38599294b2a4b164314ac662055c69cb14941617a22c0c4157d870af24b15d31f2b863d56cc40ad0c755918a2b004155c010a3c9654592aa6d2504b9eb2923d111d62ca2cc553e587075a564c04961626592accaa2a18803a1992ac04255406caa00c9530152a401e544034a800353e928a6b2504a5e9e91bd110e621a06c393e187073253cdd4a19a29372fd2584e993c913259026431d0c563318845331007233253c086a700dd4d019a9802b52c03ea5006d49006a9155c51e4a09ebd112862ca5ac4d4898707ba4b0e532c9c66412f8c404e0d65461aa8a43140e004ca2d5713c928288f4450d88290b0e1424a0a8293d3d9258a01904bd31027e34122467a288c503701327d55c4f64b49e4959267a6a40f443d5870712534bc49613264d240c92281880361992760424e806c9c80a93800f26e01a4da4a29ac9412c7a7a3ef4446d89e8ab12d0d621a04c393d187075253cdc4a19a09372ed25858193caa3259006431ccc563298844f31006a3324d00869980dd32015a6201f4c003697d5712e928250f594b5e9a963d110c4aca0e9353cd2586d99652b32b1aa6352e8c403f8d652a1aa8f23351386281a009929aae25125a49e4a0933d10f24961b264d2e4c403e8d35251a489a3140cc04c92494523928244f4f485e96903d151f7a2234c4f45189680b0e4f161c1d294f38128667a4dcb849615e64f2a4c964b990c8f31f8e462b190c422618803219923d55c4764a08e3d651b7a2218c5946987089a529124a4a0092c338cb26418a4b73102323594606aa258c511702b06202645aab88ac941147a2226c5a4498b27fb0e1114a0a2092c43cc545b18804a18a0600320bc0608755710d928218f5a42deac853d39097a5210f4441d8b47f24b0ca32098e6292d4c40830d050519e89231441007c17009903aae205250405e88803168ff62b1fcc4231926a5a24b04831005a3320b06607e8168fc02b1f604a3e80347cc944f89281eef4f3d9e967abd14f47a21e6c4f3c988678b0e0e84a79be94335126e59a4b0ae32795064b258c864718fc7831b8e262b18cc42239880f00279de04b3b807e76806cecaae1d7250395eb2753d10db62c9d2c383392b27424b0c53150e035939c6aa230c502b0131cd55c3964b4724940e37ad1c4f4436589a70b128e061c1be92c34cc6c6218a86e1a69bc349254682348c744518a054026376ab86e4940db7ad1b4f56365e9c6c3d28d77a29acf443558b4652504d44961a664e1b0682690cf44418a052026346ab8684940cf7a219cc5a3358ac663138cb625194c42325870642568c74a118c92c314cb4621938c319a98433110c6286080c82801304e0243024a25fc940be7a797af4b2f1e8a5dbd10ba627972c432e18705ba53cb64a596a9372d125a59a4b0ac32794e64b250c864698fc7731b8c4621108c40130c98b2aae163250271eb2583d107f62c95ec382b9258381964ad32b158620298694528d248c19f0ec3361a063c308c502501315755c2aa4a054bd10a861c14e92c298cb4529964933270c0620224694520d08a31a094434028466c500cc89f19513c3140900644ed5709c92d13725126a4a04cbd107d626930c4a25d8704b24b06e32692a641250c40498d588b19f11433d1d466c338c785f18a12404a08c04c48d5709092811ef4423987046a4b08c32d11664e228c9a2f1880891ab11034221c66c430cc88519510832920c650410c502201910355c2024a03fbd687e7ab0faf4e1f1e943dbd147a7a20f2c5a1e1258361904773100ec35a1d469c2e8c50210130e955c1ce4a0393d107161c0e095a1bd2ac3725386d4a50d89421ad25a3524b0693270d035a19c69c2e0c50200190cd55c1964a0323d106361c0c492c184cb43019585f3270bc64a174c842e18a81f1990b605a1680ac2c8138580250ae04215806c2a80a8549288a7250149e9e28bd2c507a289ef4413989e26b10c4c61c09694f12929624a4dc4849688e92c118c9e22990c4431b88662b108c400f0c984102788004b0fc0861f00fc3d01b87802b0ec03e1d494439928070f4f0dde961b3d14357a2068c4f0cd8861930e0314a786094b0bd2941724dc2d49685892c0acc9e15190c2931b85062b09cc52131880251a784834b08c686110cfc2119b84031f07c62a0f0c501d02703925106e4a00d3d3c197a5830f4505de880b313c15621828c3804d29e09252c1149b82092d03d25807193c0d32181863702cc56051880091a781034b01c686030cfc0519b80831f00c62a010c500101300007f 15 5 13 9 1 6
def s32T := dagTraceTags s32M 230 (dagTagBases s32W 0x6bfc0fc0011ffffffffffffff0000000000000ffff0000000000000001180fb8f8067fffff800000003fffffffe000000003ffffffffff800001003c031e05f80001fffc0000fffffe007ffc0ffffffffff00001ffffe9700c6387a81f8007fc0ffc03fe0007fffc0fc0003fffc03ffffffc00183c0041e04061f8180ff80fff07e01f078ff8fe00ffffffffffffffff48007807fde1461f9c309c3c231878631ffffffffffc03fffe007ffff8400300e1eb6096714cb14ccc425999ffc7e3f 0x20201000020015221961119f8c56c6ae86aaa0000000000000f1f00080004020180600c2665db33615fff6800000002a5d557bc000000023e1e3e2f178100604f666893327a80001fffc0000568aaa0077d808d8ee6e66620111785712b55926aa981c8006540e5403fe00056bf80d905125f5501cce77981a60ddc60eee0061a8180178055f07e01f068b786aa04d8b95cae5b95eccbeeeba7771e1460d9c309c3c23187863075bb559b4ed032f963232eeaf56edb677796096714cb14ccc425998b5c3e1b 230) 10 s32D
def s32S := dagTrace s32M s32W 10 s32D
def s32E : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128)) := []
def s32B := dagMoves s32E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32O : DagMovesOK s32M s32G 128 s32B := dagMovesOfCheck (by decide +kernel)
def s32Y := dagCheckNode s32M s32G s32H (dagKnownCloses s32G s32C) 479 s32S s32B s32L s32A s32T
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32R : dagCheckRoots s32M s32G s32H (dagKnownCloses s32G s32C) s32V (dagRef 479 s32S s32B s32L 0) s32W 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P0 : treeBlock 0 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P8 : treeBlock 8 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P16 : treeBlock 16 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P24 : treeBlock 24 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P32 : treeBlock 32 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P40 : treeBlock 40 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P48 : treeBlock 48 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P56 : treeBlock 56 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P64 : treeBlock 64 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P72 : treeBlock 72 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P80 : treeBlock 80 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P88 : treeBlock 88 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P96 : treeBlock 96 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P104 : treeBlock 104 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P112 : treeBlock 112 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P120 : treeBlock 120 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P128 : treeBlock 128 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P136 : treeBlock 136 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P144 : treeBlock 144 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P152 : treeBlock 152 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P160 : treeBlock 160 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P168 : treeBlock 168 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P176 : treeBlock 176 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P184 : treeBlock 184 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P192 : treeBlock 192 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P200 : treeBlock 200 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P208 : treeBlock 208 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P216 : treeBlock 216 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P224 : treeBlock 224 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P232 : treeBlock 232 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P240 : treeBlock 240 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P248 : treeBlock 248 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P256 : treeBlock 256 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P264 : treeBlock 264 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P272 : treeBlock 272 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P280 : treeBlock 280 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P288 : treeBlock 288 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P296 : treeBlock 296 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P304 : treeBlock 304 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P312 : treeBlock 312 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P320 : treeBlock 320 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P328 : treeBlock 328 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P336 : treeBlock 336 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P344 : treeBlock 344 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P352 : treeBlock 352 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P360 : treeBlock 360 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P368 : treeBlock 368 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P376 : treeBlock 376 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P384 : treeBlock 384 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P392 : treeBlock 392 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P400 : treeBlock 400 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P408 : treeBlock 408 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P416 : treeBlock 416 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P424 : treeBlock 424 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P432 : treeBlock 432 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P440 : treeBlock 440 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P448 : treeBlock 448 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P456 : treeBlock 456 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P464 : treeBlock 464 8 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32P472 : treeBlock 472 7 s32Y = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32N : treeBlock 0 479 s32Y = true := (@treeBlock_merge 0 256 223 s32Y (@treeBlock_merge 0 128 128 s32Y (@treeBlock_merge 0 64 64 s32Y (@treeBlock_merge 0 32 32 s32Y (@treeBlock_merge 0 16 16 s32Y (@treeBlock_merge 0 8 8 s32Y s32P0 s32P8) (@treeBlock_merge 16 8 8 s32Y s32P16 s32P24)) (@treeBlock_merge 32 16 16 s32Y (@treeBlock_merge 32 8 8 s32Y s32P32 s32P40) (@treeBlock_merge 48 8 8 s32Y s32P48 s32P56))) (@treeBlock_merge 64 32 32 s32Y (@treeBlock_merge 64 16 16 s32Y (@treeBlock_merge 64 8 8 s32Y s32P64 s32P72) (@treeBlock_merge 80 8 8 s32Y s32P80 s32P88)) (@treeBlock_merge 96 16 16 s32Y (@treeBlock_merge 96 8 8 s32Y s32P96 s32P104) (@treeBlock_merge 112 8 8 s32Y s32P112 s32P120)))) (@treeBlock_merge 128 64 64 s32Y (@treeBlock_merge 128 32 32 s32Y (@treeBlock_merge 128 16 16 s32Y (@treeBlock_merge 128 8 8 s32Y s32P128 s32P136) (@treeBlock_merge 144 8 8 s32Y s32P144 s32P152)) (@treeBlock_merge 160 16 16 s32Y (@treeBlock_merge 160 8 8 s32Y s32P160 s32P168) (@treeBlock_merge 176 8 8 s32Y s32P176 s32P184))) (@treeBlock_merge 192 32 32 s32Y (@treeBlock_merge 192 16 16 s32Y (@treeBlock_merge 192 8 8 s32Y s32P192 s32P200) (@treeBlock_merge 208 8 8 s32Y s32P208 s32P216)) (@treeBlock_merge 224 16 16 s32Y (@treeBlock_merge 224 8 8 s32Y s32P224 s32P232) (@treeBlock_merge 240 8 8 s32Y s32P240 s32P248))))) (@treeBlock_merge 256 128 95 s32Y (@treeBlock_merge 256 64 64 s32Y (@treeBlock_merge 256 32 32 s32Y (@treeBlock_merge 256 16 16 s32Y (@treeBlock_merge 256 8 8 s32Y s32P256 s32P264) (@treeBlock_merge 272 8 8 s32Y s32P272 s32P280)) (@treeBlock_merge 288 16 16 s32Y (@treeBlock_merge 288 8 8 s32Y s32P288 s32P296) (@treeBlock_merge 304 8 8 s32Y s32P304 s32P312))) (@treeBlock_merge 320 32 32 s32Y (@treeBlock_merge 320 16 16 s32Y (@treeBlock_merge 320 8 8 s32Y s32P320 s32P328) (@treeBlock_merge 336 8 8 s32Y s32P336 s32P344)) (@treeBlock_merge 352 16 16 s32Y (@treeBlock_merge 352 8 8 s32Y s32P352 s32P360) (@treeBlock_merge 368 8 8 s32Y s32P368 s32P376)))) (@treeBlock_merge 384 64 31 s32Y (@treeBlock_merge 384 32 32 s32Y (@treeBlock_merge 384 16 16 s32Y (@treeBlock_merge 384 8 8 s32Y s32P384 s32P392) (@treeBlock_merge 400 8 8 s32Y s32P400 s32P408)) (@treeBlock_merge 416 16 16 s32Y (@treeBlock_merge 416 8 8 s32Y s32P416 s32P424) (@treeBlock_merge 432 8 8 s32Y s32P432 s32P440))) (@treeBlock_merge 448 16 15 s32Y (@treeBlock_merge 448 8 8 s32Y s32P448 s32P456) (@treeBlock_merge 464 8 7 s32Y s32P464 s32P472)))))
theorem s32U : Known s32C := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s31K) s30K) s29K) s28K) s27K) s26K) s25K) s24K) s20K) s19K) s16K) s13K) s9K) s5K) s4K) s3K)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32K : Lower s32M s32W s32G 11 := by
  apply lowerDag _ _ _ _ s32O _ _ _ s32U _ s32R s32N
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s32W; decide +kernel
  · decide +kernel
  · simp only [s32C, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def actual (x : Fin 7 → Bool) : Bool := (0xfffffffcfff0fff0ffffaa00c8c08800 : Nat).testBit (tableIndex x)
def tape : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 actual 11 :=
  ⟨tape, by simp [tape, FanInTwo], by decide, by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower : ∀ t, HasCircuitSize 7 actual t → 11 ≤ t := by
  let raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
  let goal : BitVec 128 := 0xfffffffcfff0fff0ffffaa00c8c08800
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s32K
  exact hcsLower (n := 7) raw goal 11 actual (by decide +kernel) (by decide +kernel) root

end PEqualNP.Outside.V_meta_102779__k11

theorem PEqualNP.Outside.V_meta_102779__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235841756586119553240565760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683235841756586119553240565760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_102779__k11.upper, PEqualNP.Outside.V_meta_102779__k11.lower⟩
