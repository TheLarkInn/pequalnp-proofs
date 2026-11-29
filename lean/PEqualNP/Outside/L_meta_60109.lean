import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60109
def p64 (v : List ℕ) := v.foldr (fun a z => a ||| (z <<< 64)) 0
def bigNat_0 : Nat := p64 [0x0,0x0,0x0,0x0,0xf6fffffedb7fffff,0xdfffffd6dab7ffff,0x5b557fffff5fffff,0xffefffffed7fffff,0xffd6bfffffadafff,0xfb7fffff5b555fff,0xfeadfffffd6bffff,0xab6abfffffaaffff,0xffeffff7fffbfffd,0xfffdfffff7fffbff,0xffffdfffefffffbf,0xffff7ffffdfffff7,0x7fffbfffff7ffffe,0xbfffff7fffbfffff,0xdfffffbfffdfffff,0xfffff]
def bigNat_1 : Nat := p64 [0x0,0x0,0x0,0x0,0x900000124800000,0x2000002925480000,0xa4aa800000a00000,0x10000012800000,0x29400000525000,0x4800000a4aaa000,0x152000002940000,0x5495400000550000,0x2]
def bigNat_2 : Nat := p64 [0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x10000800040000,0x2000008000400,0x200010000040,0x800002000008,0x8000400000800001,0x4000008000400000,0x2000004000200000,0x100000]
def bigNat_3 : Nat := p64 [0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaaaaaaaaa,0x6000000db7fffff,0x1fffffc01a300000,0x51000000400000,0xfffffe1000000,0x21a000,0x37fffff00104000,0x1080000,0x8000000020000,0x9560889044482224,0x844295330444832,0x2108c111214a9981,0x88902108c084230,0x4448108492318ea,0x8102890444810849,0x400c448222408444,0x4222,0x0,0x0,0x0,0x2a89200415400000,0x500146004154c008,0x415480105500105,0x82a8200415400220,0x20aa4140082a800,0x1540000801055000,0x1055210020aa2004,0x20aa040082a8000,0xffff0000000000,0xfffe00007ffffc00,0x1fffff000003f,0x0,0xfffffc00000]
def bigNat_4 : Nat := p64 [0xcccccccccccccccc,0xcccccccccccccccc,0xcccccccccccccccc,0xcccccccccccccccc,0x6fffffec3000000,0xc0000010c2800000,0x43140000005fffff,0xffe0000000000000,0x108000002c2fff,0x300000000400000,0x8c000001600000,0x60800000080000,0x19c0112008900448,0x32a8008440089023,0xa558022410cab04,0x11210a558008441,0x8900109200210c,0x5120089001092,0x9aa8890044800889,0x8044,0x0,0x0,0x0,0xb318640159800000,0x6208504015984802,0x159890056610056,0x2b30040159882284,0xacc484802b3080,0x5980000100566212,0x5662c200acc6401,0xacc10802b31190,0xfe00000000000412,0x7ffffdff,0x1fffff7ffff80,0xffff800000fffff8,0xf,0x0,0xf000000000000000,0x3ffff]
def bigNat_5 : Nat := p64 [0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0f0f0f0f0,0xf0000000d8000000,0x1602b7ffff,0x58157fffff000000,0x0,0x160000002d8000,0xf800000003010000,0xa00000016bffff,0x300000000000000,0x2201024081204090,0x23303119a0812040,0x402202048188cd06,0x10241486685219a0,0x812020124040230,0x22d6240812020124,0x30120409011012,0x10409,0x0,0x0,0x0,0x3c1b00819e000000,0x8240520819e00103,0x819e002067802067,0x33c000819e0902a0,0x40cf05b01033c010,0x9e002020206782c0,0x67825040cf00081,0x40cf0001033c1402,0x2000,0xfffeffff00000000,0x1fffff7ffffbf,0xffffbffffe000000,0xf,0xe000000000000000,0x7ffff]
def bigNat_6 : Nat := p64 [0xff00ff00ff00ff00,0xff00ff00ff00ff00,0xff00ff00ff00ff00,0xff00ff00ff00ff00,0xdb7fffff,0x16d8000000,0x5b40000000000000,0xc000000,0x16bfffff800000,0x18040000,0xadfffffc000000,0x802000000200000,0x62201110088804,0x4004420031100884,0x8c44c44022100188,0x220118c44c631131,0x110094a439084042,0x8418011100a4a5c1,0x40c1008880422100,0x20880,0x0,0x0,0x0,0xc0124029e0000000,0x2da00029e000053,0x29e0000a78000a78,0x3c018029e00b6800,0x14f00000053c0005,0xe00100800a780250,0xa78000014f000029,0x14f0040053c01480,0x40,0x0,0xfffc000000000000,0xffffbffffefffffb,0xffffe0000000000f,0x7ffffe00007]
def bigNat_7 : Nat := p64 [0xffff0000ffff0000,0xffff0000ffff0000,0xffff0000ffff0000,0xffff0000ffff0000,0xf6fffffe00000000,0x16dab7ffff,0x0,0xd7fffff,0xffc0000000000000,0x40055fff,0xfe00000000000000,0x20000000002affff,0x4384446222311118,0x84388421c2223108,0x10870888c4210e10,0x44462108708421c2,0x222318c63e318c7c,0x860462223084606,0x8302231111844223,0x41111,0x0,0x0,0x0,0xe00000000,0x930400e000801c,0xe00000380000380,0xc000a00e00000000,0x700000001c00001,0x8803800000,0x380000007000000e,0x70004401c000000,0x0,0x0,0x0,0x0,0xffffefffffdfffe0,0x7]
def bigNat_8 : Nat := p64 [0xffffffff00000000,0xffffffff00000000,0xffffffff00000000,0xffffffff00000000,0x0,0xdfffffc000000000,0x5b557fffff5fffff,0xd7fffff,0x0,0x5b500000,0x0,0x8002bfffff800000,0x7c08078403c201e1,0x7c1003e0403c200,0xf8100f0801f020,0x8078400f81003e04,0x403c2007c0400f80,0x108078403c3087f8,0xc003c201e187c3c,0x8201e,0x0,0x0,0x0,0x13000000000,0x1300000260,0x3000004c00004c00,0x1013000024801,0x9800000026000026,0xb4a004c000000,0xc000000980000130,0x9800000260000004,0x100040,0x0,0x0,0x0,0x0,0x7ffffeffff0,0x3fffff00000]
def bigNat_9 : Nat := p64 [0x0,0xffffffffffffffff,0x0,0xffffffffffffffff,0x0,0x0,0x0,0xffefffffe0000000,0xffd6bfffffadafff,0x5b555fff,0x0,0xab68000000000000,0x800078003c001e01,0xf80007c0003c000f,0x1f0000f0003e0000,0x78001f00007c000,0x3c000f80001f000,0x20ff8003c000f800,0x1003c001e0107fc0,0xfc1e0,0x0,0x0,0x0,0x9c000000000,0x9c00001380,0xc000027000027000,0x9c000000009,0xe000012138000138,0xa6a2270000084,0x4e000009c0,0xe000001380000027,0x356904,0x0,0x0,0x0,0x0,0xeffff00000000000,0x3fffff7ffff,0x1fffff80000]
def bigNat_10 : Nat := p64 [0x0,0x0,0xffffffffffffffff,0xffffffffffffffff,0x0,0x0,0x0,0x0,0x0,0xfb7fffff00000000,0xfeadfffffd6bffff,0xab6abfffffaaffff,0xf8007c003e001,0x1f80007c003f0,0xe0001f000fc0003f,0xf8007e0001f80007,0x7c003f00007e0000,0x3f00007c003f0000,0x1ffc003e001f8000,0xffe00,0x0,0x0,0x0,0xe0000000000,0xe000001c00,0x38000038000,0xe000000000e,0x1c00001c0,0x380000007,0x87000004e00,0x11c00000138,0x254d17,0x0,0x0,0x0,0x0,0x0,0xf7fff80000000000,0x1fffffbffff]
def bigNat_11 : Nat := p64 [0xfffffefefefcaa00,0xfffffffeffffffee,0xfffffffffffffffa,0xfffffffffffffffe,0xf6fffffedb7fffff,0xdfffffd6dab7ffff,0x5b557fffff5fffff,0xffefffffed7fffff,0xffd6bfffffadafff,0xfb7fffff5b555fff,0xfeadfffffd6bffff,0xab6abfffffaaffff,0xffeffff7fffbfffd,0xfffdfffff7fffbff,0xffffdfffefffffbf,0xffff7ffffdfffff7,0x7fffbfffff7ffffe,0xbfffff7fffbfffff,0xdfffffbfffdfffff,0xfffff]
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
def Z0 : ℕ → ℕ := fun _ => 0
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
inductive SolB (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q u : ℕ} {S : Set ℕ} : T ∈ S → SolB m T q u S
  | un {q u : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → SolB m T q u (insert (a ^^^ m) S) → SolB m T q (u + 1) S
  | bi {q u : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → SolB m T q u (insert (op d a b) S) → SolB m T (q + 1) u S
lemma SolB.mono {m T q u : ℕ} {S : Set ℕ} (h : SolB m T q u S) :
    ∀ {q' u' : ℕ} {S' : Set ℕ}, q ≤ q' → u ≤ u' → S ⊆ S' → SolB m T q' u' S' := by
  induction h with
  | done h => intro q' u' S' _ _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, u' = r + 1 := ⟨u' - 1, by omega⟩
    exact .un (hs h) (ih hq (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 _ ih =>
    intro q' u' S' hq hu hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) (ih (by omega) hu (Set.insert_subset_insert hs))
lemma SolB.sol {m T q u : ℕ} {S : Set ℕ} (h : SolB m T q u S) : Sol Z0 m T (q + u) S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 _ ih => rw [Nat.add_right_comm]; exact .bi h1 h2 (al0 _ _ _) ih
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; tauto
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
lemma SolB.live {m T q u : ℕ} {S : Set ℕ} (h : SolB m T q u S) :
    ∃ k ≤ q, ∃ t ≤ u, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live Z0 m T (k + t) t S0 := by
  induction h with
  | @done q u S h => exact ⟨0, by omega, 0, by omega, {T}, by simpa using h, .stop⟩
  | @un q u S a ha _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k, hk, t + 1, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, hk, t, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q u S d a b ha hb _ ih =>
    obtain ⟨k, hk, t, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, ht, insert a (insert b (S1.erase (op d a b))), ?_, ?_⟩
      · intro x hx
        simp at hx
        rcases hx with rfl | rfl | ⟨h1, h2⟩
        · exact ha
        · exact hb
        · exact (hs h1).resolve_left h2
      · rw [Nat.add_right_comm]; exact .bi hab (al0 _ _ _) (by rwa [Finset.insert_erase hg])
    · exact ⟨k, by omega, t, ht, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
lemma Un.imB {a q u : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : SolB n (T &&& n) q u (C n (Im n S'))) :
    SolB n (T &&& n) q (u + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.imB {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : SolB n (T &&& n) q u (C n (Im n S'))) :
    SolB n (T &&& n) (q + 1) u (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (hs.mono le_rfl le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
omit hn in
lemma Bi.killB {a b q u : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : SolB n (T &&& n) q u (C n (Im n S'))) : SolB n (T &&& n) q u (C n (Im n S)) :=
  hs.mono le_rfl le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.constB (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + t + (S.filter (Cst n)).card ≤ k ∧ SolB n (T &&& n) q t (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    refine ⟨q, ?_, hu.imB hn hs⟩
    by_cases hc : Cst n a
    · rw [Finset.filter_insert, ite_eq_left ((Cst_neg hn).2 hc), Finset.card_insert_of_notMem (by simp [hf])] at hq
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.killB (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.killB (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.imB hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; tauto
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; tauto
  · rintro rfl; tauto
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; tauto)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; tauto
    · split_ifs with h <;> simp at hb ⊢; tauto
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; tauto
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; clear * - h1 q1; tauto
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; clear * - h2 q2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; clear * - h1 q1; tauto
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; clear * - h2 q2; tauto
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 1237
def AA : Nat := bigNat_0
def HX : Nat := bigNat_1
def HY : Nat := bigNat_2
noncomputable section core
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w _ ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩ :: ih) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st z (fun z => mk (f z))) (Nat.beq (Nat.land z g) g)
def put (m s x y : Nat) (v : List W) (h : List W → Bool) : Bool :=
  (st (s) (fun s => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((st (x) (fun x1 => (st (y) (fun y1 => (st (Nat.lor x y) (fun w => ins ⟨s, x1, y1, w, 0⟩ v h))))))) (false) (Nat.beq s m))) (false) (Nat.beq s 0))))
def kids (c : ((List W → Bool) → Bool) → Nat → Bool) (e n z x y a c' : Nat) (oa oc : Bool) (mk : (List W → Bool) → Bool) : Bool :=
  (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c mk (Nat.sub (Nat.sub z x) y)) (Nat.ble (Nat.succ (Nat.succ n)) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a a r h)) (Nat.sub z y)) (oa))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm c' c' r h)) (Nat.sub z x)) (oc))))) (Nat.ble (Nat.succ n) e))))) (true) ((Bool.rec (motive := fun _ => Bool) (false) ((Bool.rec (motive := fun _ => Bool) (false) (c (fun h => mk (fun r => rm a c' r h)) z) (oc))) (oa))))
def mid (f : Nat → List W → Bool) (m g e n z : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) ((st (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) (fun z => kids (child f g) e n z a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0) (put m s x y v)))) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g))
def f0 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.lor da dc) 0))
def f1 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  (Bool.rec (motive := fun _ => Bool) (false) (h a c da dc s x y) (Nat.beq (Nat.mul da dc) 0))
def f2 (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool := h a c da dc s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u => X.rec (motive := fun _ => Bool) (fun c s' q' u' => (Bool.rec (motive := fun _ => Bool) (h a c (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) (true) (h a c (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b)))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nots (f : Nat → Nat → List W → Bool) (m g e n z q : Nat) (v r : List W) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) ((Bool.rec (motive := fun _ => Bool) ((st (Nat.xor a.s m) (fun s => (st z (fun z => ins ⟨s, a.b, a.a, a.c, 0⟩ v (fun v => (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (fun h => h v) (Nat.sub z a.c)) (Nat.ble (Nat.succ n) e))) (true) ((Bool.rec (motive := fun _ => Bool) (false) (child (f s) g (rm a.s a.s v) z) (Nat.ble n e)))))))))) (false) (Nat.beq (Nat.succ a.s) q))))) (r))
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def uF (l o : Nat) (w : W) : Nat := Nat.land (sp false l w.s) o
def nbL (F : W → Nat) (w : W) (t : List W) : List W :=
  List.rec (motive := fun _ => List W) [] (fun x _ ih => Bool.rec (motive := fun _ => List W) ih (x :: ih) (hit (F w) (F x))) t
def eA (U : W → Nat) (u : Nat) (nb : List W) (el : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) el (fun x _ jh => Nat.lor u (U x) :: jh) nb
def eL (F U : W → Nat) (v : List W) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun w t ih => eA U (U w) (nbL F w t) ih) v
def tB (F U : W → Nat) (u : Nat) (x : W) (r : List W) (tl : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) tl (fun y _ jh => Bool.rec (motive := fun _ => List Nat) jh
    (Nat.lor u (Nat.lor (U x) (U y)) :: jh) (hit (F x) (F y))) r
def tA (F U : W → Nat) (u : Nat) (nb : List W) (tl : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) tl (fun x r ih => tB F U u x r ih) nb
def tL (F U : W → Nat) (v : List W) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun w t ih => tA F U (U w) (nbL F w t) ih) v
def avoid (q : Nat) (L : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq (Nat.land m q) 0)) L
def pen (l o : Nat) (v : List W) (a c : W) : Nat :=
  (fun q => Bool.rec (motive := fun _ => Nat) (Bool.rec (motive := fun _ => Nat) 0 1 (avoid q (eL (flag false l o) (uF l o) v))) 2
    (avoid q (tL (flag false l o) (uF l o) v))) (Nat.lor (uF l o a) (uF l o c))
def modeB (n e : Nat) (h : W → W → Nat → Nat → Nat → Nat → Nat → Bool) (a c : W) (da dc s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (f0 h a c da dc s x y)
    (Bool.rec (motive := fun _ => Bool) (f1 h a c da dc s x y) (h a c da dc s x y) (Nat.ble (Nat.succ n) e)) (Nat.ble n e)
def hP (f : Nat → List W → Bool) (l m g e n z o : Nat) (v : List W) (a c : W) (da dc s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (st (Nat.sub e (pen l o v a c)) (fun e' => modeB n e' (mid f m g e' (Nat.pred n) z v) a c da dc s x y)) (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)
def node (f : Nat → List W → Bool) (d : Bool) (l m g e n z : Nat) (v : List W) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 (mid f m g e (Nat.pred n) z v))) xs)
    (go (pair (hP f l m g e n z (wst d l v) v)) xs) (Nat.ble n e))
    (mkX d l (wst d l v) v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
def tst (d : Bool) (l e : Nat) (v : List W) (F : Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst d l v) v star)) false (bip l (wst d l v) v []))
      (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) (F 0) false (rect d l (wst d l v) v [])) (Nat.beq n e)) v.length
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g k t z : Nat) (v : List W) (y : Nat) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (Nat.sub k s) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun y =>
          node (F (Nat.sub k 3) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 2) s) y) v.length z v (pairsQ q q'))))
          m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z (Nat.succ q) v v)) true
        (node (F (Nat.sub k 2) s) (pos s) l m g (Nat.sub (Nat.sub (Nat.sub k 1) s) y) v.length z v (pairsP q)))))
      m g (Nat.sub (Nat.sub k s) y) n z 0 v v)) true
    (node (F (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) n z v pairsN)) v.length
def stepCover (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)
def look (l m g : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => stepCover (pos t) l v (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y => mv ih l m g k t z v y)) true (Nat.ble v.length 1))) fuel
def look1 (l m g K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => stepCover (pos t) l v (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (ih (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1))) fuel
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
def segsX : List (ℕ × ℕ) := [(255, 279), (279, 282), (282, 285), (285, 288), (288, 312), (312, 315), (315, 339), (339, 342), (342, 344), (344, 346), (346, 349), (349, 352), (352, 355), (355, 357), (357, 381), (381, 405), (405, 407), (407, 431), (431, 433), (433, 435), (435, 437), (437, 439), (439, 442), (442, 445), (445, 447), (447, 471), (471, 473), (473, 476), (476, 500), (500, 524), (524, 526), (526, 529), (529, 532), (532, 534), (534, 558), (558, 560), (560, 563), (563, 565), (565, 589), (589, 591), (591, 593), (593, 595), (595, 597), (597, 599), (599, 602), (602, 605), (605, 607), (607, 631), (631, 634), (634, 658), (658, 660), (660, 663), (663, 665), (665, 689), (689, 692), (692, 694), (694, 696), (696, 720), (720, 722), (722, 724), (724, 726), (726, 750), (750, 752), (752, 754), (754, 756), (756, 759), (759, 762), (762, 764), (764, 766), (766, 769)]
def segsY : List (ℕ × ℕ) := [(769, 786), (786, 803), (803, 820), (820, 842), (842, 859), (859, 881), (881, 902), (902, 924), (924, 941), (941, 963), (963, 985), (985, 1007), (1007, 1024), (1024, 1047), (1047, 1070), (1070, 1087), (1087, 1110), (1110, 1127), (1127, 1150), (1150, 1173), (1173, 1190), (1190, 1213), (1213, 1236)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
def Cl (P : List ℕ) (T k t : ℕ) (b : ℕ → ℕ) (S : Finset ℕ) : Prop := ∀ j < P.length, ∀ q, q + t + b j < k →
  ¬ SolB (P.getD j 0) (T &&& P.getD j 0) q t (C (P.getD j 0) (Im (P.getD j 0) S))
structure StOk (P : List ℕ) (T l k t z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ b : ℕ → ℕ, (∀ j < P.length, b j ≤ 15) ∧ Cl P T k t b S ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : Cl P T k t b S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  obtain ⟨q, hq, hs⟩ := hm.constB p1 p2 p3
  have hqb : ¬ q + t + b j < k := fun h => hc j hj q h hs
  have : cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
    have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
      clear hr hw
      induction v with
      | nil => rfl
      | cons w v ih =>
        rw [cnt_cons, ih, List.filter_cons, fl]
        cases w.c.testBit (5 * j) <;> simp; omega
    rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
    apply Finset.card_le_card
    intro x hx
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
    obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
    rw [Finset.mem_filter]
    exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
  omega
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, hb, hc, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r)
    (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g mk z = false) : f z r = false := by
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, hmk] at h
  exact h
end sound
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0⟩
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hsh : Shape (opW d' a c) a c v ka kc r) :
    StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hrep : Rep r S' := by
    refine hsh.rep hs.rep ha hc hab hfS fun x => ?_
    obtain ⟨_, U, e1, e2, _⟩ := hb
    rw [opW_s] at hfS ⊢
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, f1, f2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := f2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hsh.mem hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hsh.mem hw with rfl | h
    · rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · exact hs.good w h
  let b' : ℕ → ℕ := fun j => b j - max (fl a j) (fl c j)
  have hcl' : Cl P T k t b' S' := by
    intro j hj q hq hsol
    have hl1 := hle j hj
    have h2 := cnt_two ha hc hs.rep.1 hab j
    simp only [b'] at hq
    by_cases hkill : a.c.testBit (5 * j) = true ∨ c.c.testBit (5 * j) = true
    · refine hcl j hj q ?_ (hb.killB (hkill.imp (wa.cst hj) (wc.cst hj)) hsol)
      have : 1 ≤ max (fl a j) (fl c j) := by
        rcases hkill with h | h <;> simp [fl, h]
      have := fl_le a j; have := fl_le c j; omega
    · push Not at hkill
      refine hcl j hj (q + 1) ?_ (hb.imB hsol)
      have e1 : fl a j = 0 := by simp [fl, hkill.1]
      have e2 : fl c j = 0 := by simp [fl, hkill.2]
      rw [e1, e2] at hq; simp at hq; omega
  have hmin := hb.min hl hm.2
  have hle' := cnt_le X hrep hwok hcl' hmin hk
  have num : ∀ j < P.length, 1 ≤ 16 + b j - cnt v j + fl a j * fl c j ∧ fl (opW d' a c) j ≤ 1 ∧
      16 ≤ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j ∧ 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j < 32 ∧
      16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (bif ka then fl a j else 0) - (bif kc then fl c j else 0) = 16 + b' j - cnt r j := by
    intro j hj
    have q1 := hle j hj; have q2 := hle' j hj; have q3 := cnt_two ha hc hs.rep.1 hab j; have q4 := hb15 j hj
    have q5 := hsh.cnt j; have q6 := fl_le a j; have q7 := fl_le c j; have q8 := fl_le (opW d' a c) j
    simp only [b'] at q2 ⊢
    generalize fl a j = fa at *; generalize fl c j = fc at *; generalize fl (opW d' a c) j = fo at *
    interval_cases fa <;> interval_cases fc <;> cases ka <;> cases kc <;> simp at q2 q3 q5 ⊢ <;> omega
  have e1 : z + (a.c &&& c.c) - (opW d' a c).c = pk P.length (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, fl_pk wo, pk_add, pk_sub]
    intro j hj; have := num j hj; omega
  refine ⟨⟨hrep, hwok, hgood, b', fun j hj => ?_, hcl', ?_⟩, ?_⟩
  · have := hb15 j hj; simp only [b']; omega
  · rw [e1]
    have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact fl_pk wa
    have ec : (bif kc then c.c else 0) = pk P.length (fun j => bif kc then fl c j else 0) := by
      cases kc
      · simp [pk]
      · exact fl_pk wc
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    have le2 : ∀ j, (bif kc then fl c j else 0) ≤ 1 := fun j => by cases kc <;> simp [fl_le]
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (num j hj).2.2.2.2
    · intro j hj; have := num j hj; have := le1 j; have := le2 j; omega
    · intro j hj; have := num j hj; have := le1 j; omega
  · rw [e1, nl, X.hg, pk_guard]; · simp
    intro j hj; have := num j hj; omega
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
def mkx (d : Bool) (l o : ℕ) (w : W) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o⟩
lemma mkX_eq (d : Bool) (l o : ℕ) (v : List W) : mkX d l o v = v.map (mkx d l o) := by
  induction v with
  | nil => rfl
  | cons w v ih => change _ :: mkX d l o v = _; rw [ih]; rfl
def modeF (n e : ℕ) : (W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) → W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ n) e then f2 else f1) else f0
lemma modeB_eq (n e : ℕ) (h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (a c : W) (da dc s x y : ℕ) :
    modeB n e h a c da dc s x y = modeF n e h a c da dc s x y := by
  unfold modeB modeF
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ n) e <;> rfl
lemma hP_eq (f : ℕ → List W → Bool) (l m g e n z o : ℕ) (v : List W) (a c : W) (da dc s x y : ℕ) :
    hP f l m g e n z o v a c da dc s x y =
      modeF n (e - pen l o v a c) (mid f m g (e - pen l o v a c) (Nat.pred n) z v) a c da dc s x y := by
  unfold hP
  cases h : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g with
  | true => rw [st_eq,modeB_eq]; rfl
  | false =>
    unfold modeF
    cases hc : Nat.ble n (e - pen l o v a c) <;>
      cases ht : Nat.ble (Nat.succ n) (e - pen l o v a c) <;>
      cases h0 : Nat.beq (Nat.lor da dc) 0 <;>
      cases h1 : Nat.beq (Nat.mul da dc) 0 <;>
      simp only [Bool.cond_false,Bool.cond_true,f0,f1,f2,mid,h,h0,h1] <;> rfl
lemma node_eq (f : ℕ → List W → Bool) (d : Bool) (l m g e n z : ℕ) (v : List W) (go : (X → X → Bool) → List X → Bool) :
    node f d l m g e n z v go = bif Nat.ble n e then go (pair (hP f l m g e n z (wst d l v) v)) (v.map (mkx d l (wst d l v)))
      else go (pair (modeF n e (mid f m g e (Nat.pred n) z v))) (v.map (mkx d l (wst d l v))) := by
  rw [← mkX_eq]; unfold node modeF
  cases Nat.ble n e <;> rfl
lemma pair_congr {h h' : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hh : ∀ da dc s x y, h a c da dc s x y = h' a c da dc s x y) :
    pair h (mkx d l o a) (mkx d l o c) = pair h' (mkx d l o a) (mkx d l o c) := by
  simp only [pair, mkx, hh]
lemma avoid_true {q : ℕ} : ∀ {L : List ℕ}, avoid q L = true → ∃ e ∈ L, e &&& q = 0 := by
  intro L
  induction L with
  | nil => intro h; exact Bool.noConfusion h
  | cons e L ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (avoid q L) true (Nat.beq (Nat.land e q) 0) : Bool) = true at h
    rw [bR] at h
    cases h1 : Nat.beq (Nat.land e q) 0 with
    | true => exact ⟨e, by simp, Nat.eq_of_beq_eq_true h1⟩
    | false =>
      rw [h1, cond_false] at h
      obtain ⟨e', he', h'⟩ := ih h
      exact ⟨e', by simp [he'], h'⟩
lemma nbL_cons (F : W → ℕ) (w y : W) (t : List W) : nbL F w (y :: t) =
    bif hit (F w) (F y) then y :: nbL F w t else nbL F w t := by
  show (Bool.rec (motive := fun _ => List W) (nbL F w t) (y :: nbL F w t) (hit (F w) (F y)) : List W) = _
  cases hit (F w) (F y) <;> rfl
lemma nbL_sub (F : W → ℕ) (w : W) : ∀ t : List W, (nbL F w t).Sublist t := by
  intro t
  induction t with
  | nil => exact List.Sublist.slnil
  | cons y t ih =>
    rw [nbL_cons]
    cases hit (F w) (F y)
    · exact ih.cons _
    · exact ih.cons₂ _
lemma nbL_hit {F : W → ℕ} {w x : W} : ∀ {t : List W}, x ∈ nbL F w t → hit (F w) (F x) = true := by
  intro t
  induction t with
  | nil => intro h; exact absurd h (List.not_mem_nil)
  | cons y t ih =>
    intro h
    rw [nbL_cons] at h
    cases h1 : hit (F w) (F y) with
    | false => rw [h1, cond_false] at h; exact ih h
    | true =>
      rw [h1, cond_true] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact h1
      · exact ih h
lemma eA_mem {U : W → ℕ} {u : ℕ} {el : List ℕ} {e : ℕ} : ∀ {nb : List W}, e ∈ eA U u nb el → (∃ x ∈ nb, e = u ||| U x) ∨ e ∈ el := by
  intro nb
  induction nb with
  | nil => intro h; exact Or.inr h
  | cons y nb ih =>
    intro h
    change e ∈ (Nat.lor u (U y)) :: eA U u nb el at h
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl ⟨y, by simp, rfl⟩
    · rcases ih h with ⟨x, hx, rfl⟩ | h
      · exact Or.inl ⟨x, by simp [hx], rfl⟩
      · exact Or.inr h
lemma eL_mem {F U : W → ℕ} {e : ℕ} : ∀ {v : List W}, e ∈ eL F U v → ∃ w1 w2, [w1, w2].Sublist v ∧
    hit (F w1) (F w2) = true ∧ e = U w1 ||| U w2 := by
  intro v
  induction v with
  | nil => intro h; exact absurd h (List.not_mem_nil)
  | cons w t ih =>
    intro h
    change e ∈ eA U (U w) (nbL F w t) (eL F U t) at h
    rcases eA_mem h with ⟨x, hx, rfl⟩ | h
    · exact ⟨w, x, (List.singleton_sublist.2 ((nbL_sub F w t).subset hx)).cons₂ _, nbL_hit hx, rfl⟩
    · obtain ⟨w1, w2, h1, h2, h3⟩ := ih h
      exact ⟨w1, w2, h1.cons _, h2, h3⟩
lemma tB_cons (F U : W → ℕ) (u : ℕ) (x y : W) (r : List W) (tl : List ℕ) : tB F U u x (y :: r) tl =
    bif hit (F x) (F y) then (u ||| (U x ||| U y)) :: tB F U u x r tl else tB F U u x r tl := by
  show (Bool.rec (motive := fun _ => List ℕ) (tB F U u x r tl) (Nat.lor u (Nat.lor (U x) (U y)) :: tB F U u x r tl)
    (hit (F x) (F y)) : List ℕ) = _
  cases hit (F x) (F y) <;> rfl
lemma tB_mem {F U : W → ℕ} {u : ℕ} {x : W} {tl : List ℕ} {e : ℕ} : ∀ {r : List W}, e ∈ tB F U u x r tl →
    (∃ y ∈ r, hit (F x) (F y) = true ∧ e = u ||| (U x ||| U y)) ∨ e ∈ tl := by
  intro r
  induction r with
  | nil => intro h; exact Or.inr h
  | cons y r ih =>
    intro h
    rw [tB_cons] at h
    cases h1 : hit (F x) (F y) with
    | false =>
      rw [h1, cond_false] at h
      rcases ih h with ⟨y', hy', q⟩ | h
      · exact Or.inl ⟨y', by simp [hy'], q⟩
      · exact Or.inr h
    | true =>
      rw [h1, cond_true] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact Or.inl ⟨y, by simp, h1, rfl⟩
      · rcases ih h with ⟨y', hy', q⟩ | h
        · exact Or.inl ⟨y', by simp [hy'], q⟩
        · exact Or.inr h
lemma tA_mem {F U : W → ℕ} {u : ℕ} {tl : List ℕ} {e : ℕ} : ∀ {nb : List W}, e ∈ tA F U u nb tl →
    (∃ x y, [x, y].Sublist nb ∧ hit (F x) (F y) = true ∧ e = u ||| (U x ||| U y)) ∨ e ∈ tl := by
  intro nb
  induction nb with
  | nil => intro h; exact Or.inr h
  | cons x r ih =>
    intro h
    change e ∈ tB F U u x r (tA F U u r tl) at h
    rcases tB_mem h with ⟨y, hy, q1, q2⟩ | h
    · exact Or.inl ⟨x, y, (List.singleton_sublist.2 hy).cons₂ _, q1, q2⟩
    · rcases ih h with ⟨x', y', q0, q1, q2⟩ | h
      · exact Or.inl ⟨x', y', q0.cons _, q1, q2⟩
      · exact Or.inr h
lemma tL_mem {F U : W → ℕ} {e : ℕ} : ∀ {v : List W}, e ∈ tL F U v → ∃ w1 w2 w3, [w1, w2, w3].Sublist v ∧
    hit (F w1) (F w2) = true ∧ hit (F w1) (F w3) = true ∧ hit (F w2) (F w3) = true ∧ e = U w1 ||| (U w2 ||| U w3) := by
  intro v
  induction v with
  | nil => intro h; exact absurd h (List.not_mem_nil)
  | cons w t ih =>
    intro h
    change e ∈ tA F U (U w) (nbL F w t) (tL F U t) at h
    rcases tA_mem h with ⟨x, y, q0, q1, q2⟩ | h
    · have hx : x ∈ nbL F w t := q0.subset (by simp)
      have hy : y ∈ nbL F w t := q0.subset (by simp)
      exact ⟨w, x, y, (q0.trans (nbL_sub F w t)).cons₂ _, nbL_hit hx, nbL_hit hy, q1, q2⟩
    · obtain ⟨w1, w2, w3, h1, h2⟩ := ih h
      exact ⟨w1, w2, w3, h1.cons _, h2⟩
lemma pen_eq (l o : ℕ) (v : List W) (a c : W) : pen l o v a c =
    bif avoid (uF l o a ||| uF l o c) (tL (flag false l o) (uF l o) v) then 2
      else bif avoid (uF l o a ||| uF l o c) (eL (flag false l o) (uF l o) v) then 1 else 0 := by
  show (Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 0 1 (avoid (uF l o a ||| uF l o c) (eL (flag false l o) (uF l o) v))) 2
    (avoid (uF l o a ||| uF l o c) (tL (flag false l o) (uF l o) v)) : ℕ) = _
  cases avoid (uF l o a ||| uF l o c) (tL (flag false l o) (uF l o) v) <;>
    cases avoid (uF l o a ||| uF l o c) (eL (flag false l o) (uF l o) v) <;> rfl
lemma uF_avoid {l o e q : ℕ} {w b : W} (h0 : e &&& q = 0) (h1 : ∀ i, (uF l o w).testBit i = true → e.testBit i = true)
    (h2 : ∀ i, (uF l o b).testBit i = true → q.testBit i = true) (hne : uF l o w ≠ 0) : w.s ≠ b.s := by
  intro hs
  have hu : uF l o w = uF l o b := by unfold uF; rw [hs]
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
  have h3 := congrArg (fun x => x.testBit i) h0
  simp only [Nat.testBit_and, Nat.zero_testBit] at h3
  rw [h1 i hi, h2 i (hu ▸ hi)] at h3
  exact absurd h3 (by decide)
lemma eN_of {k t n y : ℕ} {Q : Prop} (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ Q)) : n ≤ k - t - y → k - t - y = k - t := by
  rcases hy with rfl | ⟨rfl, h1, _⟩ <;> intro h <;> omega
lemma modeF_false {n e : ℕ} {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {a c : W} {da dc : ℕ} {s x y : ℕ}
    (hf : modeF n e h a c da dc s x y = false) (h0 : ¬ n ≤ e → da = 0 ∧ dc = 0) (h1 : ¬ n + 1 ≤ e → da = 0 ∨ dc = 0) :
    h a c da dc s x y = false := by
  unfold modeF at hf
  cases b1 : Nat.ble n e with
  | false =>
    have := h0 (fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1)
    rw [b1, this.1, this.2] at hf; rw [this.1, this.2]; exact hf
  | true =>
    cases b2 : Nat.ble (Nat.succ n) e with
    | false =>
      have := h1 (fun h => by rw [Nat.ble_eq_true_of_le h] at b2; simp at b2)
      have h3 : Nat.beq (Nat.mul da dc) 0 = true := by
        change Nat.beq (da * dc) 0 = true
        rcases this with h | h <;> simp [h]
      rw [b1, b2] at hf
      simp only [Bool.cond_true, Bool.cond_false, f1, h3] at hf
      exact hf
    | true => rw [b1, b2] at hf; exact hf
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o : ℕ} {a c : W}
    (hp : pair h (mkx d l o a) (mkx d l o c) = false) (d' : Bool) :
    h a c (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, mkx, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma put_eq {m : ℕ} {o : W} {v : List W} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v h = ins o v h := by
  have hb0 : Nat.beq o.s 0 = false := Bool.eq_false_iff.2 fun h => h0 (Nat.eq_of_beq_eq_true h)
  have hb1 : Nat.beq o.s m = false := Bool.eq_false_iff.2 fun h => h1 (Nat.eq_of_beq_eq_true h)
  simp only [put, st_eq, hb0, hb1, ho]
  rw [← hr]
lemma mid_false {f : ℕ → List W → Bool} {m g e n z : ℕ} {v : List W} {a c : W} {da dc : ℕ} {d' : Bool}
    (h : mid f m g e n z v a c da dc (opW d' a c).s (opW d' a c).a (opW d' a c).b = false)
    (hg : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - (opW d' a c).c) a.c c.c a.s c.s (Nat.beq da 0) (Nat.beq dc 0)
      (put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v) = false := by
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  simp only [mid, st_eq, ec] at h
  have hg' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (opW d' a c).c) g) g = true := hg
  rw [hg'] at h
  exact h
lemma kids_false {ch : ((List W → Bool) → Bool) → ℕ → Bool} {e n z x y a c : ℕ} {oa oc : Bool} {mk : (List W → Bool) → Bool}
    (h : kids ch e n z x y a c oa oc mk = false) :
    (oa = true → oc = true → ch (fun h => mk (fun r => rm a c r h)) z = false) ∧
    (oc = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm c c r h)) (z - x) = false) ∧
    (oa = true → n + 1 ≤ e → ch (fun h => mk (fun r => rm a a r h)) (z - y) = false) ∧
    (n + 2 ≤ e → ch mk (z - x - y) = false) := by
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1 h2; subst h1 h2
    revert h; simp only [Bool.cond_true]; cases ch (fun h => mk (fun r => rm a c r h)) z <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) = false
    cases ch (fun h => mk (fun r => rm c c r h)) (Nat.sub z x) <;> simp
  · intro h1 h2; subst h1; rw [b1 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) = false
    cases ch (fun h => mk (fun r => rm a a r h)) (Nat.sub z y) <;> simp
  · intro h2; rw [b2 h2] at h
    revert h; simp only [Bool.cond_true]
    change _ → ch mk (Nat.sub (Nat.sub z x) y) = false
    cases ch mk (Nat.sub (Nat.sub z x) y) <;> simp
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma rect_ok {t k k' z : ℕ} {r : List W} {S : Finset ℕ} (hr : StOk P T l k t z r S) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : r.length + t = k + 1) : rect (pos' t) l (wst (pos' t) l r) r [] = false := by
  cases hrect : rect (pos' t) l (wst (pos' t) l r) r [] with
  | false => rfl
  | true =>
      exfalso
      have hs := hm.size
      have hcard := hr.rep.card
      have hpos : 0 < S.card := hm.1.pos
      have htight : S.card + t = k' + 1 := by omega
      rw [rect_false (o := wst (pos' t) l r)] at hrect; · simp at hrect
      · have hnd : r.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hr.rep.1
        refine hnd.imp_of_mem fun {a b} ha hb' hab => ?_
        by_contra hhit
        rw [Bool.not_eq_false] at hhit
        obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec hhit
        have hu : ∀ w, ∀ i, (Nat.land (sp (pos' t) l w) (wst (pos' t) l r)).testBit i = true → AA.testBit i = true := by
          intro w i hi
          simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
          exact (X.lg i hi.1.1).2
        obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x1
        obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x2
        obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y1
        obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y2
        obtain ⟨l1, u1⟩ := uq_of hr.rep ha a3
        obtain ⟨l2, u2⟩ := uq_of hr.rep hb' b3
        obtain ⟨l3, u3⟩ := uq_of hr.rep ha c3
        obtain ⟨l4, u4⟩ := uq_of hr.rep hb' d3
        have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
        have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
          intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
          exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
        have ma := hr.rep.mem.2 ⟨a, ha, rfl⟩
        have mb := hr.rep.mem.2 ⟨b, hb', rfl⟩
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · have hd' : pos' 0 = false := by simp [pos']
          rw [hd'] at u1 u2 u3 u4
          exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
        · have hd' : pos' t = true := by simp [pos', htp]
          rw [hd'] at u1 u2 u3 u4
          exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
            ma mb hab g1 g2 u1 u2 u3 u4
      · simp
lemma hit_ht {k t z : ℕ} {r : List W} {S : Finset ℕ} {d : Bool} (hr : StOk P T l k t z r S) {a b : W} (ha : a ∈ r) (hb : b ∈ r)
    (h : hit (flag false l (wst d l r) a) (flag false l (wst d l r) b) = true) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, x1, x2⟩, ⟨s', hs2, y1, y2⟩⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) (wst d l r)).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  have uq : ∀ {w : W} {i : ℕ}, w ∈ r → (Nat.land (sp false l w.s) (wst d l r)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr.rep hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨i1, a1, a2, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, b1, b2, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  obtain ⟨j1, c1, c2, c3⟩ := flag_seg segY_ok (hu a.s) hs2 y1
  obtain ⟨j2, d1, d2, d3⟩ := flag_seg segY_ok (hu b.s) hs2 y2
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.rep.mem.1 hw
    exact (hr.good w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
end sound
lemma hits_true {f : ℕ} {m : List ℕ} (h : hits f m = true) : ∃ e ∈ m, hit f e = true := by
  by_contra hc
  push Not at hc
  rw [hits_false fun e he => by simpa using hc e he] at h; simp at h
lemma app_mem {x y : List ℕ} {e : ℕ} : e ∈ app x y ↔ e ∈ x ∨ e ∈ y := by
  induction x with
  | nil => simp [app]
  | cons a x ih =>
    change e ∈ a :: app x y ↔ _
    simp only [List.mem_cons, ih, or_assoc]
def CmOk (F : W → ℕ) (r : List W) (col : ℕ → ℕ) (c : Cm) : Prop := ∃ κ ≤ 1, (∀ e ∈ c.a, ∃ w ∈ r, F w = e ∧ col w.s = κ) ∧
  ∀ e ∈ c.b, ∃ w ∈ r, F w = e ∧ col w.s = 1 - κ
lemma join_false {F : W → ℕ} {r : List W} {col : ℕ → ℕ} {k : List Cm → Bool} {w : W} (hw1 : col w.s ≤ 1)
    (hh : ∀ w' ∈ r, hit (F w) (F w') = true → col w.s ≠ col w'.s)
    (hk : ∀ cs, (∀ c ∈ cs, CmOk F (w :: r) col c) → k cs = false) : ∀ (cs : List Cm) (S O : List ℕ) (Q : List Cm),
    (∀ c ∈ cs, CmOk F r col c) → (∀ c ∈ Q, CmOk F (w :: r) col c) → (∀ e ∈ S, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = col w.s) →
    (∀ e ∈ O, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = 1 - col w.s) → join k (F w) cs S O Q = false := by
  intro cs
  induction cs with
  | nil =>
    intro S O Q _ hQ hS hO
    refine hk _ fun c hc => ?_
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨col w.s, hw1, hS, hO⟩
    · exact hQ c hc
  | cons c cs ih =>
    intro S O Q hcs hQ hS hO
    have hc := hcs c (by simp)
    have hcs' : ∀ c ∈ cs, CmOk F r col c := fun c' h => hcs c' (by simp [h])
    obtain ⟨κ, hκ, ha, hb⟩ := hc
    have e : join k (F w) (c :: cs) S O Q = bif hits (F w) c.a then (bif hits (F w) c.b then true else join k (F w) cs (app c.b S) (app c.a O) Q)
        else (bif hits (F w) c.b then join k (F w) cs (app c.a S) (app c.b O) Q else join k (F w) cs S O (c :: Q)) := by
      change (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs S O (c :: Q)) (join k (F w) cs (app c.a S) (app c.b O) Q) (hits (F w) c.b))
        (Bool.rec (motive := fun _ => Bool) (join k (F w) cs (app c.b S) (app c.a O) Q) true (hits (F w) c.b)) (hits (F w) c.a) : Bool) = _
      rw [bR, bR, bR]
    rw [e]
    have hA : hits (F w) c.a = true → κ = 1 - col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := ha x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have hB : hits (F w) c.b = true → κ = col w.s := by
      intro h
      obtain ⟨x, hx, hhx⟩ := hits_true h
      obtain ⟨w', hw', e1, e2⟩ := hb x hx
      have := hh w' hw' (by rw [e1]; exact hhx)
      omega
    have up : ∀ {κ' : ℕ} {L : List ℕ}, (∀ e ∈ L, ∃ w' ∈ r, F w' = e ∧ col w'.s = κ') → ∀ e ∈ L, ∃ w' ∈ w :: r, F w' = e ∧ col w'.s = κ' := by
      intro κ' L h e he
      obtain ⟨w', h1, h2⟩ := h e he
      exact ⟨w', by simp [h1], h2⟩
    cases h1 : hits (F w) c.a with
    | true =>
      have k1 := hA h1
      cases h2 : hits (F w) c.b with
      | true => have k2 := hB h2; omega
      | false =>
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
    | false =>
      cases h2 : hits (F w) c.b with
      | true =>
        have k2 := hB h2
        simp only [cond_true, cond_false]
        refine ih _ _ _ hcs' hQ ?_ ?_
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up ha e h; exact ⟨w', q1, q2, by omega⟩
          · exact hS e h
        · intro e he
          rcases app_mem.1 he with h | h
          · obtain ⟨w', q1, q2, q3⟩ := up hb e h; exact ⟨w', q1, q2, by omega⟩
          · exact hO e h
      | false =>
        simp only [cond_false]
        refine ih _ _ _ hcs' ?_ hS hO
        intro c' hc'
        simp only [List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨κ, hκ, up ha, up hb⟩
        · exact hQ c' hc'
lemma bip_aux {l o : ℕ} {col : ℕ → ℕ} : ∀ (v r : List W) (cs : List Cm), (∀ w ∈ v, col w.s ≤ 1) → (∀ c ∈ cs, CmOk (flag false l o) r col c) →
    (∀ w ∈ v, ∀ w' ∈ r, hit (flag false l o w) (flag false l o w') = true → col w.s ≠ col w'.s) →
    v.Pairwise (fun a b => hit (flag false l o b) (flag false l o a) = true → col b.s ≠ col a.s) → bip l o v cs = false := by
  intro v
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro r cs h1 h2 h3 h4
    rw [List.pairwise_cons] at h4
    change join (bip l o v) (flag false l o w) cs [flag false l o w] [] [] = false
    refine join_false (F := flag false l o) (h1 w (by simp)) (h3 w (by simp)) ?_ cs _ _ _ h2 (by simp) ?_ (by simp)
    · intro cs' hcs'
      refine ih (w :: r) cs' (fun x hx => h1 x (by simp [hx])) hcs' ?_ h4.2
      intro x hx w' hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | hw'
      · exact h4.1 x hx
      · exact h3 x (by simp [hx]) w' hw'
    · intro e he
      simp only [List.mem_singleton] at he
      exact ⟨w, by simp, he.symm, rfl⟩
lemma anyE_false : ∀ {m : List ℕ}, m.Pairwise (fun p q => hit p q = false) → anyE m = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons f t ih =>
    intro h
    rw [List.pairwise_cons] at h
    change (Bool.rec (motive := fun _ => Bool) (anyE t) true (hits f t) : Bool) = false
    rw [bR, hits_false h.1, ih h.2]; rfl
lemma rmF_eq (F : W → ℕ) (f : ℕ) (t : List W) : rmF f (t.map F) = (t.eraseP (fun q => hit f (F q))).map F := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    change (Bool.rec (motive := fun _ => List ℕ) (F x :: rmF f (t.map F)) (t.map F) (hit f (F x)) : List ℕ) = _
    rw [List.eraseP_cons]
    cases h : hit f (F x)
    · simp [ih]
    · simp
lemma eraseP_not {α : Type} {p : α → Bool} {a : α} : ∀ {t : List α}, t.Nodup → a ∈ t → p a = true → (∀ x ∈ t, p x = true → x = a) → a ∉ t.eraseP p := by
  intro t
  induction t with
  | nil => intro _ h; simp at h
  | cons x t ih =>
    intro hn ha hp hx
    rw [List.nodup_cons] at hn
    rw [List.eraseP_cons]
    cases h : p x
    · have hax : a ≠ x := fun e => by rw [← e, hp] at h; simp at h
      simp only [Bool.false_eq_true, if_false, List.mem_cons, not_or]
      simp only [List.mem_cons] at ha
      exact ⟨hax, ih hn.2 (ha.resolve_left hax) hp fun y hy => hx y (by simp [hy])⟩
    · have := hx x (by simp) h
      subst this
      simpa using hn.1
lemma star_false {F : W → ℕ} {a : W} : ∀ {v : List W}, v.Nodup → star (v.map F) = false →
    ∃ p q : W, [p, q].Sublist v ∧ hit (F p) (F q) = true ∧ p ≠ a ∧ q ≠ a := by
  intro v hn hst
  by_contra hno
  push Not at hno
  have bad : ∀ p q : W, [p, q].Sublist v → hit (F p) (F q) = true → p = a ∨ q = a := by
    intro p q h1 h2
    by_cases h : p = a
    · exact Or.inl h
    · exact Or.inr (hno p q h1 h2 h)
  clear hno
  have key : star (v.map F) = true := by
    clear hst
    induction v with
    | nil => rfl
    | cons w t ih =>
      rw [List.nodup_cons] at hn
      have bt : ∀ p q : W, [p, q].Sublist t → hit (F p) (F q) = true → p = a ∨ q = a := fun p q h => bad p q (h.cons w)
      have e : star ((w :: t).map F) = bif hits (F w) (t.map F) then (bif anyE (t.map F) then (bif hits (F w) (rmF (F w) (t.map F)) then false else
          (bif anyE (rmF (F w) (t.map F)) then false else true)) else true) else star (t.map F) := by
        change (Bool.rec (motive := fun _ => Bool) (star (t.map F)) (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF (F w) (t.map F)))) false (hits (F w) (rmF (F w) (t.map F)))) (anyE (t.map F))) (hits (F w) (t.map F)) : Bool) = _
        rw [bR, bR, bR, bR]
      rw [e]
      have edge : ∀ u : List W, u.Sublist t → a ∉ u → anyE (u.map F) = false := by
        intro u hu ha
        refine anyE_false ?_
        rw [List.pairwise_map, List.pairwise_iff_forall_sublist]
        intro p q hpq
        by_contra hc
        rw [Bool.not_eq_false] at hc
        have hm : ∀ x ∈ [p, q], x ∈ u := fun x hx => hpq.subset hx
        rcases bt p q (hpq.trans hu) hc with rfl | rfl
        · exact ha (hm p (by simp))
        · exact ha (hm q (by simp))
      cases h1 : hits (F w) (t.map F) with
      | false => rw [cond_false]; exact ih hn.2 bt
      | true =>
        rw [cond_true]
        have part : ∀ q ∈ t, hit (F w) (F q) = true → w = a ∨ q = a := fun q hq h => bad w q ((List.singleton_sublist.2 hq).cons_cons w) h
        by_cases hwa : w = a
        · subst hwa
          rw [edge t (List.Sublist.refl t) hn.1]; rfl
        · have pa : ∀ q ∈ t, hit (F w) (F q) = true → q = a := fun q hq h => (part q hq h).resolve_left hwa
          obtain ⟨x, hx, hhx⟩ := hits_true h1
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
          have hqa := pa q hq hhx
          subst hqa
          have hna : q ∉ t.eraseP (fun q => hit (F w) (F q)) := eraseP_not hn.2 hq hhx pa
          rw [rmF_eq, edge _ List.eraseP_sublist hna]
          have : hits (F w) ((t.eraseP (fun q => hit (F w) (F q))).map F) = false := by
            refine hits_false fun e he => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
            by_contra hc
            rw [Bool.not_eq_false] at hc
            have hyt : y ∈ t := List.eraseP_sublist.subset hy
            exact hna (pa y hyt hc ▸ hy)
          rw [this]
          cases anyE (t.map F) <;> rfl
  rw [key] at hst; simp at hst
lemma flk_eq (l o : ℕ) (v : List W) : ∀ k, flk l o v k = k (v.map (flag false l o)) := by
  induction v with
  | nil => intro k; rfl
  | cons w v ih =>
    intro k
    change flk l o v (fun r => k (flag false l o w :: r)) = _
    rw [ih]; rfl
def NK (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) : Prop :=
  (∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → S1.card < S.card) ∧
  ∀ a S1 k0 t0, k' = k0 + 1 → t = t0 + 1 → Un m a S S1 → Live R m T k0 t0 S1 → S1.card ≤ S.card
lemma Rep.nodup {v : List W} {S : Finset ℕ} (h : Rep v S) : v.Nodup := List.Nodup.of_map _ h.1
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nk_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S)
    (hx : k' ≤ S.card + t) (hst : flk l (wst (pos' t) l v) v star = false) : NK R m T k' t S := by
  rw [flk_eq] at hst
  have hsz := hm.size
  have av : ∀ a : ℕ, a ∈ S → ∃ p q : ℕ, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ p ≠ a ∧ q ≠ a ∧ Ht NN m T (pos' t) S p q := by
    intro a ha
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 ha
    obtain ⟨p, q, hpq, hh, h1, h2⟩ := star_false (F := flag false l (wst (pos' t) l v)) (a := wa) hs.rep.nodup hst
    have hp : p ∈ v := hpq.subset (by simp)
    have hq : q ∈ v := hpq.subset (by simp)
    have hne : p ≠ q := by
      have := hs.rep.nodup.sublist hpq
      simpa using this
    refine ⟨p.s, q.s, hs.rep.mem.2 ⟨p, hp, rfl⟩, hs.rep.mem.2 ⟨q, hq, rfl⟩, fun e => hne (hs.rep.inj hp hq e), fun e => h1 (hs.rep.inj hp hwa e),
      fun e => h2 (hs.rep.inj hq hwa e), hit_ht X hs hp hq hh⟩
  have he : ∀ t', pos' t = true ∨ t = t' → pos' t = true ∨ t' = 0 := by
    intro t' h
    rcases h with h | h
    · exact Or.inl h
    · subst h
      rcases Nat.eq_zero_or_pos t with h | h
      · exact Or.inr h
      · exact Or.inl (by simp [pos', h])
  have kb : ∀ d a b S1 k0, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → ∀ U, S = insert a (insert b U) → S1 = insert (op d a b) U → a ∈ U → b ∉ U → False := by
    rintro d a b S1 k0 rfl hb hl U rfl rfl ha hbU
    have hab := hb.1
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he t (Or.inr rfl))
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS, Finset.card_insert_of_notMem hbU] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    have hne : (if p = a ∨ p = b then op d a b else p) ≠ (if q = a ∨ q = b then op d a b else q) := by
      simp only [hpa, hqa, false_or]
      have h1' : p = b ∨ p ∈ U := by simp at hp; clear * - hp hpa; tauto
      have h2' : q = b ∨ q ∈ U := by simp at hq; clear * - hq hqa; tauto
      split_ifs with r s s
      · exact absurd (r.trans s.symm) hpq
      · intro e; exact hf (e ▸ h2'.resolve_left s)
      · intro e; exact hf (e ▸ h1'.resolve_left r)
      · exact hpq
    have k1 := h3 _ m1 _ m2 hne this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
  constructor
  · intro d a b S1 k0 hk' hb hl
    by_contra hc
    obtain ⟨hab, U, e1, e2, hal⟩ := id hb
    have hfS : op d a b ∉ S := fun h => hb.fresh hl (by rw [← hk']; exact hm.2) (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by rw [e1]; simp [h])
    have hs1 := (hb.min hl (by rw [← hk']; exact hm.2)).size.1
    have hcS1 : S1.card = U.card + 1 := by rw [e2, Finset.card_insert_of_notMem hf]
    by_cases ha : a ∈ U
    · by_cases hbU : b ∈ U
      · have : S = U := by rw [e1, Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem ha]
        rw [this] at hx; omega
      · exact kb d a b S1 k0 hk' hb hl U e1 e2 ha hbU
    · by_cases hbU : b ∈ U
      · exact kb d b a S1 k0 hk' hb.symm hl U (by rw [e1, Finset.insert_comm]) (by rw [e2, op_comm]) hbU ha
      · have : S.card = U.card + 2 := by
          rw [e1, Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hbU]
        omega
  · rintro a S1 k0 t0 rfl rfl hu hl
    by_contra hc
    obtain ⟨U, rfl, rfl⟩ := id hu
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm.2 (sub_C _ _ (by simp [h]))
    have ha : a ∈ U := by
      by_contra ha
      rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem ha] at hc; omega
    have eS : insert a U = U := Finset.insert_eq_of_mem ha
    obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := true) hl (hu.min hl hm.2).2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at h1
    rw [eS] at hx
    obtain ⟨p, q, hp, hq, hpq, hpa, hqa, hh⟩ := av a (by simp)
    have hpos : pos' (t0 + 1) = true := by simp [pos']
    rw [hpos] at hh
    have := ht_un hp hq (fun e => absurd e hpa) (fun e => absurd e hqa) hh
    simp only [hpa, hqa, if_false] at this
    have m1 : p ∈ insert (a ^^^ m) U := by rw [eS] at hp; simp [hp]
    have m2 : q ∈ insert (a ^^^ m) U := by rw [eS] at hq; simp [hq]
    have k1 := h3 _ m1 _ m2 hpq this
    have c1 := h2 _ m1; have c2 := h2 _ m2
    omega
lemma tst_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ y, (∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = F y) ∧ (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) := by
  have hsz := hm.size
  have hcard := hs.rep.card
  have e : ∀ F : ℕ → Bool, tst (pos' t) l (k + 1 - t) v F = bif Nat.beq v.length (k + 1 - t) then (bif rect (pos' t) l (wst (pos' t) l v) v [] then false else F 0) else
      (bif Nat.beq (v.length + 1) (k + 1 - t) then (bif bip l (wst (pos' t) l v) v [] then false else
        (bif flk l (wst (pos' t) l v) v star then F 0 else F 1)) else F 0) := by
    intro F
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (F 0) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F 1) (F 0) (flk l (wst (pos' t) l v) v star)) false
        (bip l (wst (pos' t) l v) v [])) (Nat.beq (v.length + 1) (k + 1 - t)))
      (Bool.rec (motive := fun _ => Bool) (F 0) false (rect (pos' t) l (wst (pos' t) l v) v [])) (Nat.beq v.length (k + 1 - t)) : Bool) = _
    rw [bR, bR, bR, bR, bR]
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have hr := rect_ok X hs hm hk (by omega)
    exact ⟨0, fun F => by rw [e, h1, hr]; rfl, Or.inl rfl⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | false => exact ⟨0, fun F => by rw [e, h1, h2]; rfl, Or.inl rfl⟩
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      have hbip : bip l (wst (pos' t) l v) v [] = false := by
        obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (by
          rcases Nat.eq_zero_or_pos t with h | h
          · exact Or.inr h
          · exact Or.inl (by simp [pos', h]))
        refine bip_aux (col := f) v [] [] ?_ (by simp) (by simp) ?_
        · intro w hw
          have := q2 w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩); omega
        · have hnd : v.Pairwise (fun a b => a.s ≠ b.s) := List.pairwise_map.1 hs.rep.1
          refine hnd.imp_of_mem fun {a b} ha hb hab hh => ?_
          exact q3 b.s (hs.rep.mem.2 ⟨b, hb, rfl⟩) a.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (Ne.symm hab) (hit_ht X hs hb ha hh)
      cases h3 : flk l (wst (pos' t) l v) v star with
      | true => exact ⟨0, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inl rfl⟩
      | false => exact ⟨1, fun F => by rw [e, h1, h2, hbip, h3]; rfl, Or.inr ⟨rfl, by omega, nk_ok X hs hm (by omega) h3⟩⟩
lemma stepCover_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : stepCover (pos t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  have he : pos t = pos' t := by cases t <;> simp [pos, pos']
  unfold stepCover at h
  rw [he,hcov] at h
  exact h
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k t z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
end sound
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma gate_sound {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hp : pair (modeF n e (mid f m g e (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
  subst hd hn
  have hmin := hb.min hl hm.2
  have hpos := hl.pos
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  obtain ⟨r0, hr0, hins⟩ := ins_spec (opW d' a c) v hosS
  obtain ⟨s1, s2, s3, s4⟩ := shape_all hosS hr0 hs.rep.1 ha hc hb.1
  have hp := pair_false hp d'
  generalize hoa : dfc (pos' t) d' l (wst (pos' t) l v) a c = da at hp
  generalize hoc : dfc (pos' t) d' l (wst (pos' t) l v) c a = dc at hp
  have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
      dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
    intro x y hu
    unfold dfc
    generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
    cases d'
    · simp only [Bool.cond_false, nl, nx] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
    · simp only [Bool.cond_true, nl, nsr] at hu ⊢
      apply Nat.eq_of_testBit_eq; intro i
      have := hu i
      rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
  have fa : a.s ∉ S' → da = 0 := fun h => by
    rw [← hoa]; exact filt fun i hi => drop_ok X hs.rep hb hl ha h hi
  have fc : c.s ∉ S' → dc = 0 := fun h => by
    rw [← hoc]; exact filt fun i hi => drop_ok X hs.rep hb.symm hl hc h hi
  have b0 : ∀ {q : ℕ}, q = 0 → Nat.beq q 0 = true := fun h => by rw [h]; rfl
  have hput : ∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v h = h r0 := fun h => by
    rw [put_eq (by cases d' <;> rfl) (by cases d' <;> rfl) ho0 ho1, hins]
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hb.1] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  have main : ∀ {ka kc : Bool} {r : List W}, ka = decide (a.s ∈ S') → kc = decide (c.s ∈ S') → Shape (opW d' a c) a c v ka kc r →
      r.length = S'.card ∧ StOk P T l k t (z + (a.c &&& c.c) - (opW d' a c).c - (bif ka then a.c else 0) - (bif kc then c.c else 0)) r S' ∧
      ∀ w ∈ r, w = opW d' a c ∨ w ∈ v := by
    intro ka kc r h1 h2 h3
    have := (bi_st X hs hm hk hb hl ha hc h1 h2 h3).1
    exact ⟨this.rep.card.symm, this, fun w hw => h3.mem hw⟩
  have hguard : Nat.beq (Nat.land (z + (a.c &&& c.c) - (opW d' a c).c) g) g = true := by
    by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s4).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s2).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s3).2
    · exact (bi_st X hs hm hk hb hl ha hc (by simp [q1]) (by simp [q2]) s1).2
  have fin : ∀ {z' : ℕ} {r : List W} {mk : (List W → Bool) → Bool}, (∀ h, mk h = h r) → StOk P T l k t z' r S' → (∀ w ∈ r, w = opW d' a c ∨ w ∈ v) →
      child f g mk z' = false → ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = opW d' a c ∨ w ∈ v :=
    fun {z' r mk} h1 h2 h3 h4 => ⟨z', r, child_sound X h1 h2 hmin hk h4, h2, h3⟩
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s4
    have hlen := s4.len; simp at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => by omega)) hguard
    exact fin hput c3 c4 ((kids_false hmid).2.2.2 (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s2
    have hlen := s2.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inr (fc q2))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.1 (b0 (fc q2)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s3
    have hlen := s3.len; simp only [Bool.cond_true, Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => by omega) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).2.2.1 (b0 (fa q1)) (by omega))
  · obtain ⟨c1, c3, c4⟩ := main (by simp [q1]) (by simp [q2]) s1
    have hlen := s1.len; simp only [Bool.cond_false] at hlen
    have hmid := mid_false (modeF_false hp (fun h => ⟨fa q1, fc q2⟩) (fun h => Or.inl (fa q1))) hguard
    exact fin (fun h => by rw [hput, rm_eq]) (by simpa using c3) c4 ((kids_false hmid).1 (b0 (fa q1)) (b0 (fc q2)))
end sound
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma un_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {a : W} {ka : Bool}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hsh : bif ka then r.Perm (notW m a :: v) else (a :: r).Perm (notW m a :: v)) :
    StOk P T l k t (z - (bif ka then a.c else 0)) r S' := by
  obtain ⟨b, hb15, hcl, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hcl hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hov : ((notW m a :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW] using hm
  have hov2 : ∀ x, x ∈ (notW m a :: v).map W.s ↔ x = a.s ^^^ m ∨ x ∈ S := fun x => by
    rw [← hs.rep.2]; simp [notW]
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  have hrep : Rep r S' := by
    cases hkk : ka with
    | true =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      refine ⟨hn, Finset.ext fun x => ?_⟩
      rw [List.mem_toFinset, (hsh.map W.s).mem_iff, hov2, hS']; simp
    | false =>
      rw [hkk] at hsh hS'
      have hn := (hsh.map W.s).nodup_iff.2 hov
      simp only [List.map_cons, List.nodup_cons] at hn
      refine ⟨hn.2, Finset.ext fun x => ?_⟩
      have hx := (hsh.map W.s).mem_iff (a := x)
      rw [hov2] at hx; simp only [List.map_cons, List.mem_cons] at hx
      rw [List.mem_toFinset, hS']
      constructor
      · intro h1
        rcases hx.1 (Or.inr h1) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨e, fun e => absurd (e ▸ h1) hn.1⟩
      · rintro (e | ⟨e, f1⟩)
        · exact (hx.2 (Or.inl e)).resolve_left fun e' => hne (e'.symm.trans e)
        · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  have hmem : ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
    intro w hw
    have : w ∈ notW m a :: v := by
      cases hkk : ka <;> rw [hkk] at hsh
      · exact List.Perm.subset hsh (by simp [hw])
      · exact List.Perm.subset hsh hw
    simpa using this
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have ef : fl (notW m a) j = fl a j := rfl
    cases hkk : ka <;> rw [hkk] at hsh
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
    · have := cnt_perm hsh j; simp only [cnt_cons, ef] at this; simp; omega
  have hwok : ∀ w ∈ r, WOk P w := fun w hw => (hmem w hw).elim (fun e => e ▸ wo) (hs.wok w)
  have hgood : ∀ w ∈ r, Good l w.s := fun w hw => by
    rcases hmem w hw with rfl | h
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · exact hs.good w h
  have hcl' : Cl P T k t b S' := fun j hj q hq hsol =>
    hcl j hj q (by omega) (hb.imB (X.hP j hj).1 hsol)
  have hle' := cnt_le X hrep hwok hcl' (hb.min hl hm.2) hk
  refine ⟨hrep, hwok, hgood, b, hb15, hcl', ?_⟩
  have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
    cases ka
    · simp [pk]
    · exact fl_pk wa
  rw [ea, hz, pk_sub]
  · refine pk_congr fun j hj => ?_
    have q2 := hle' j hj; have q5 := hcnt j
    cases ka <;> simp at q5 ⊢ <;> omega
  · intro j hj
    have q1 := hle j hj; have q6 := fl_le a j
    cases ka <;> simp <;> omega
end sound
lemma nots_false {f : ℕ → ℕ → List W → Bool} {m g e n z q : ℕ} {v r : List W} (h : nots f m g e n z q v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) : ins (notW m a) v (fun v =>
      (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
      (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) = false := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f m g e n z q v r) true (Bool.rec (motive := fun _ => Bool)
      (st (Nat.xor w.s m) (fun s => st z (fun z => ins ⟨s, w.b, w.a, w.c, 0⟩ v (fun v =>
        Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (child (f s) g (fun h => h v) (Nat.sub z w.c)) (Nat.ble (Nat.succ n) e)) true
          (Bool.rec (motive := fun _ => Bool) false (child (f s) g (rm w.s w.s v) z) (Nat.ble n e)))))) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    rw [bR, bR] at h
    simp only [st_eq, bR] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [Bool.eq_false_iff.2 fun h => hq (Nat.eq_of_beq_eq_true h), Bool.cond_false] at h
      cases hh : ins (notW m a) v (fun v =>
        (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
        (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) with
      | false => rfl
      | true =>
        have h : (bif ins (notW m a) v (fun v =>
          (bif (bif Nat.ble n e then child (f (a.s ^^^ m)) g (rm a.s a.s v) z else false) then true else
          (bif Nat.ble (n + 1) e then child (f (a.s ^^^ m)) g (fun h => h v) (z - a.c) else false))) then true
          else nots f m g e n z q v r) = false := h
        rw [hh] at h; simp at h
    · refine ih ?_ ha
      revert h
      cases nots f m g e n z q v r <;> simp
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {e n z q t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) (t + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f m g e n z q v rr = false) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, w = notW m a ∨ w ∈ v := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨r0, hr0, hins⟩ := ins_spec (notW m a) v hosS
  have h := nots_false hp har' hq
  rw [hins] at h
  have hl0 : r0.length = v.length + 1 := by rw [hr0.length_eq]; simp
  have hnd : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
  have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
  have hmem : ∀ w ∈ r0, w = notW m a ∨ w ∈ v := fun w hw => by simpa using hr0.subset hw
  by_cases q1 : a.s ∈ S'
  · have hst := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) hr0
    have hc := hst.rep.card
    have hb1 : Nat.ble (v.length + 1) e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (fun h => h r0) (z - a.c) <;> simp
    exact ⟨_, _, child_sound X (fun h => rfl) hst hmin hk h, hst, hmem⟩
  · have hperm : (a :: r0.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))).Perm (notW m a :: v) := by
      rw [filter1]; exact (filter_perm hnd har).trans hr0
    have hst := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) hperm
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    have hc := hst.rep.card
    have hlen := hperm.length_eq
    simp only [List.length_cons] at hlen
    have hb1 : Nat.ble v.length e = true := Nat.ble_eq_true_of_le (by omega)
    rw [hb1] at h
    have h : child (f (a.s ^^^ m)) g (rm a.s a.s r0) z = false := by
      revert h; simp only [Bool.cond_true]
      cases child (f (a.s ^^^ m)) g (rm a.s a.s r0) z <;> simp
    exact ⟨_, _, child_sound X (rm_eq _ _ _) hst hmin hk h, hst, fun w hw => hmem w (List.mem_of_mem_filter hw)⟩
end sound
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : L_meta_60109.X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
lemma opW_r (d : Bool) (a c : W) : (opW d a c).r = 0 := by cases d <;> rfl
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g k t z : ℕ) (v : List W) (y : ℕ) (h : mv F l m g k t z v y = false) :
    node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tst (pos' s) l (k - s) v (fun y =>
      bif node (F (k - 2) s) (pos' s) l m g (k - 1 - s - y) v.length z v (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tst (pos' s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos' s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)))) m g (k - s - y) v.length z 0 v v = false := by
  change (Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tst (pos s) l (k - s) v (fun y =>
      (Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tst (pos s) l (k - 1 - s) v (fun y =>
        node (F (k - 3) s) (pos s) l m g (k - 2 - s - y) v.length z v (pairsQ q q'))))
        m g (k - 1 - s - y) v.length z (q + 1) v v)) true
        (node (F (k - 2) s) (pos s) l m g (k - 1 - s - y) v.length z v (pairsP q)) : Bool)))) m g (k - s - y) v.length z 0 v v)) true
      (node (F (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsN) : Bool) = false at h
  simp only [bR, pos_eq] at h
  cases h1 : node (F (k - 1) t) (pos' t) l m g (k - t - y) v.length z v pairsN with
  | true => rw [h1] at h; simp at h
  | false =>
    rw [h1, Bool.cond_false] at h
    refine ⟨rfl, ?_⟩
    rintro s rfl
    exact h
lemma NK.sizeB {m T k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) t S) (hk : k' + 1 ≤ k)
    (hb : Bi R d a b S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + t = k ∧ NK R m T (k' + 1) t S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.1 d a b S1 k' rfl hb hl; omega
lemma NK.sizeU {m T k k' t : ℕ} {S S1 : Finset ℕ} {a n y : ℕ} (hn : S.card = n) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' + 1 ≤ k)
    (hb : Un m a S S1) (hl : Live R m T k' t S1) (hy : y = 0 ∨ (y = 1 ∧ n + (t + 1) = k ∧ NK R m T (k' + 1) (t + 1) S)) : S1.card ≤ k - t - y := by
  have hs := (hb.min hl hm.2).size.1
  rcases hy with rfl | ⟨rfl, h1, h2⟩
  · omega
  · have := h2.2 a S1 k' t rfl rfl hb hl; omega
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma hit_u {o : ℕ} {a b : W} (h : hit (flag false l o a) (flag false l o b) = true) : uF l o a ≠ 0 ∧ uF l o b ≠ 0 := by
  obtain ⟨⟨s, hs1, x1, x2⟩, _⟩ := hit_spec h
  have hu : ∀ w, ∀ i, (Nat.land (sp false l w) o).testBit i = true → AA.testBit i = true := by
    intro w i hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi
    exact (X.lg i hi.1.1).2
  obtain ⟨i1, _, _, a3⟩ := flag_seg segX_ok (hu a.s) hs1 x1
  obtain ⟨i2, _, _, b3⟩ := flag_seg segX_ok (hu b.s) hs1 x2
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have e' : Nat.land (sp false l a.s) o = 0 := e
    rw [e'] at a3; simp at a3
  · have e' : Nat.land (sp false l b.s) o = 0 := e
    rw [e'] at b3; simp at b3
lemma pen_card {t k k' z : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') :
    S'.card + t + pen l (wst (pos' t) l v) v a c ≤ k + 1 := by
  have hmin := hb.min hl hm.2
  obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hl hmin.2 (by
    rcases Nat.eq_zero_or_pos t with h | h
    · exact Or.inr h
    · exact Or.inl (by simp [pos', h]))
  suffices hx : pen l (wst (pos' t) l v) v a c ≤ x by omega
  have key : ∀ {w1 w2 : W}, w1 ∈ v → w2 ∈ v → w1.s ≠ w2.s → w1.s ≠ a.s → w1.s ≠ c.s → w2.s ≠ a.s → w2.s ≠ c.s →
      hit (flag false l (wst (pos' t) l v) w1) (flag false l (wst (pos' t) l v) w2) = true →
      f w1.s ≠ f w2.s ∧ f w1.s ≤ x ∧ f w2.s ≤ x := by
    intro w1 w2 h1 h2 h12 h1a h1c h2a h2c hh
    have hH := hit_ht X hs h1 h2 hh
    have m1 := hs.rep.mem.2 ⟨w1, h1, rfl⟩
    have m2 := hs.rep.mem.2 ⟨w2, h2, rfl⟩
    obtain ⟨hab, U, rfl, rfl, hal⟩ := hb
    have hH' := ht_bi hab (Or.inr rfl) hl m1 m2 (fun e => absurd e h1a) (fun e => absurd e h1c) (fun e => absurd e h2a)
      (fun e => absurd e h2c) hH
    rw [if_neg (not_or.2 ⟨h1a, h1c⟩), if_neg (not_or.2 ⟨h2a, h2c⟩)] at hH'
    have n1 : w1.s ∈ insert (op d' a.s c.s) U := Finset.mem_insert_of_mem (by simpa [h1a, h1c] using m1)
    have n2 : w2.s ∈ insert (op d' a.s c.s) U := Finset.mem_insert_of_mem (by simpa [h2a, h2c] using m2)
    exact ⟨q3 _ n1 _ n2 h12 hH', q2 _ n1, q2 _ n2⟩
  have av : ∀ {e : ℕ} {w w' : W}, e &&& (uF l (wst (pos' t) l v) a ||| uF l (wst (pos' t) l v) c) = 0 →
      (∀ i, (uF l (wst (pos' t) l v) w).testBit i = true → e.testBit i = true) →
      (hit (flag false l (wst (pos' t) l v) w) (flag false l (wst (pos' t) l v) w') = true ∨
        hit (flag false l (wst (pos' t) l v) w') (flag false l (wst (pos' t) l v) w) = true) → w.s ≠ a.s ∧ w.s ≠ c.s := by
    intro e w w' h0 h1 hh
    have hne : uF l (wst (pos' t) l v) w ≠ 0 := hh.elim (fun h => (hit_u X h).1) (fun h => (hit_u X h).2)
    exact ⟨uF_avoid h0 h1 (fun i hi => by simp [hi]) hne, uF_avoid h0 h1 (fun i hi => by simp [hi]) hne⟩
  rw [pen_eq]
  cases ht : avoid (uF l (wst (pos' t) l v) a ||| uF l (wst (pos' t) l v) c) (tL (flag false l (wst (pos' t) l v)) (uF l (wst (pos' t) l v)) v) with
  | true =>
    rw [cond_true]
    obtain ⟨e, he, h0⟩ := avoid_true ht
    obtain ⟨w1, w2, w3, hsub, h12, h13, h23, rfl⟩ := tL_mem he
    have hnd := hs.rep.1.sublist (hsub.map W.s)
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnd
    obtain ⟨a1, c1⟩ := av h0 (fun i hi => by simp [hi]) (Or.inl h12)
    obtain ⟨a2, c2⟩ := av h0 (fun i hi => by simp [hi]) (Or.inr h12)
    obtain ⟨a3, c3⟩ := av h0 (fun i hi => by simp [hi]) (Or.inr h13)
    have m1 : w1 ∈ v := hsub.subset (by simp)
    have m2 : w2 ∈ v := hsub.subset (by simp)
    have m3 : w3 ∈ v := hsub.subset (by simp)
    have k12 := key m1 m2 hnd.1.1 a1 c1 a2 c2 h12
    have k13 := key m1 m3 hnd.1.2 a1 c1 a3 c3 h13
    have k23 := key m2 m3 hnd.2 a2 c2 a3 c3 h23
    omega
  | false =>
    rw [cond_false]
    cases he : avoid (uF l (wst (pos' t) l v) a ||| uF l (wst (pos' t) l v) c) (eL (flag false l (wst (pos' t) l v)) (uF l (wst (pos' t) l v)) v) with
    | false => exact Nat.zero_le _
    | true =>
      rw [cond_true]
      obtain ⟨e, he', h0⟩ := avoid_true he
      obtain ⟨w1, w2, hsub, h12, rfl⟩ := eL_mem he'
      have hnd := hs.rep.1.sublist (hsub.map W.s)
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true, not_false_eq_true] at hnd
      obtain ⟨a1, c1⟩ := av h0 (fun i hi => by simp [hi]) (Or.inl h12)
      obtain ⟨a2, c2⟩ := av h0 (fun i hi => by simp [hi]) (Or.inr h12)
      have k12 := key (hsub.subset (by simp)) (hsub.subset (by simp)) hnd a1 c1 a2 c2 h12
      omega
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {go : (L_meta_60109.X → L_meta_60109.X → Bool) → List L_meta_60109.X → Bool}
    (hs : StOk P T l (k + 1) t z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (he : n ≤ e → e = k + 1 - t) (hb : Bi R d' x y S S') (hl : Live R m T k' t S')
    (hgo : ∀ h xs, go h xs = false → ∀ a c : W, a ∈ v → c ∈ v → a.s = x → c.s = y → xs = v.map (mkx d l (wst d l v)) →
      h (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false ∨ h (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false)
    (hp : node f d l m g e n z v go = false) : ∃ z' r, f z' r = false ∧ StOk P T l k t z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ w ∈ v := by
  rw [node_eq] at hp
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  have main : (∃ e1, S'.card ≤ e1 ∧ pair (modeF n e1 (mid f m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) a) (mkx d l (wst d l v) c) = false) ∨
      (∃ e1, S'.card ≤ e1 ∧ pair (modeF n e1 (mid f m g e1 (Nat.pred n) z v)) (mkx d l (wst d l v) c) (mkx d l (wst d l v) a) = false) := by
    cases hne : Nat.ble n e with
    | false =>
      rw [hne, cond_false] at hp
      rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
      · exact Or.inl ⟨e, hSe, h⟩
      · exact Or.inr ⟨e, hSe, h⟩
    | true =>
      rw [hne, cond_true] at hp
      have e0 := he (Nat.le_of_ble_eq_true hne)
      subst hd
      rcases hgo _ _ hp a c ha hc rfl rfl rfl with h | h
      · refine Or.inl ⟨e - pen l (wst (pos' t) l v) v a c, ?_, ?_⟩
        · have := pen_card X hs hm hk hb hl; omega
        · rw [← pair_congr (hP_eq f l m g e n z (wst (pos' t) l v) v a c)]; exact h
      · refine Or.inr ⟨e - pen l (wst (pos' t) l v) v c a, ?_, ?_⟩
        · have := pen_card X hs hm hk hb.symm hl; omega
        · rw [← pair_congr (hP_eq f l m g e n z (wst (pos' t) l v) v c a)]; exact h
  rcases main with ⟨e1, h1, h⟩ | ⟨e1, h1, h⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn h1 hb hl ha hc h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s], by rw [e, opW_r]⟩) id⟩
  · obtain ⟨z', r, h1, h2, h3⟩ := gate_sound X hs hm hk hd hn h1 hb.symm hl hc ha h
    exact ⟨z', r, h1, h2, fun w hw => (h3 w hw).imp (fun e => ⟨by rw [e, opW_s, op_comm], by rw [e, opW_r]⟩) id⟩
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k t z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g k t z v y = false) : ∀ k' ≤ k, Min R m T k' t S → (y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK R m T k' t S)) → False := by
  intro k' hk hm hy
  obtain ⟨hA, hN⟩ := mv_false F l m g k t z v y h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | h
    · exact Or.inl h
    · exact hv w h
  have codU : ∀ {v r : List W} {a : W}, Cod R v → (∀ w ∈ r, w = notW m a ∨ w ∈ v) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with h | h
    · exact Or.inl (by rw [h]; rfl)
    · exact hv w h
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (NK.sizeB hcard hm hk hb hl hy) (eN_of hy) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      refine pairsN_false hp (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) ?_ ?_
      · intro e
        have : a.s = c.s := congrArg L_meta_60109.X.s e
        exact hb.1 (by rw [← hax, ← hcy, this])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.r = R a.s := (hcod a ha).resolve_left hc'.1
        have h2 : c.r = R c.s := (hcod c hc).resolve_left hc'.2
        have g1 : a.r ≠ 0 := hc'.1
        have g2 : c.r ≠ 0 := hc'.2
        rw [← hax, ← hcy] at hal
        exact hR _ _ _ (by rw [← h1]; exact g1) (by rw [← h2]; exact g2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl1 hy) hu hl1 hwa (by omega) hwa h2
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (NK.sizeB hst1.rep.card hm1 (by omega) hb hl hy1) (eN_of hy1) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsP_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) (fun e => hb.1 (by rw [← hcy, ← e]; rfl)))) hf2
    exact hF _ _ _ _ _ hf hst (codB (codU hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (NK.sizeU hcard hm hk hu hl2 hy) hu hl2 hwa (by omega) hwa h2
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨y1, hF1, hy1⟩ := tst_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (NK.sizeU hst1.rep.card hm1 (by omega) hu' hl1 hy1) hu' hl1 hwa' (by omega) hwa' hf1
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨y2, hF3, hy2⟩ := tst_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (NK.sizeB hst2.rep.card hm2 (by omega) hb hl hy2) (eN_of hy2) hb hl (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      exact Or.inl (pairsQ_false hp (List.mem_map_of_mem ha) hax (List.mem_map_of_mem hc) hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codU (codU hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g fuel k t z v = false → StOk P T l k t z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change stepCover (pos t) l v _ = false at h
    replace h := stepCover_ok X hs hm.1 h
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => mv (look l m g fuel) l m g k t z v y)) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hyk
end sound
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; clear * - z; tauto
      · ext z; simp only [Finset.mem_insert]; clear * - z; tauto
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma NK.toR {m T k t : ℕ} {S : Finset ℕ} (h : NK Z0 m T k t S) : NK R m T k t S :=
  ⟨fun d a b S1 k0 e hb hl => h.1 d a b S1 k0 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b),
    fun a S1 k0 t0 e e' hu hl => h.2 a S1 k0 t0 e e' hu (hl.rel fun d a b _ => al0 d a b)⟩
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False)
    {k t z y : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ))))
    (hy : y = 0 ∨ (y = 1 ∧ v.length + t = k ∧ NK Z0 m T k' t S))
    (h2 : mv (look l m g K) l m g k t z v y = false)
    (h1 : ∀ a ∈ v, ∀ c ∈ v, a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → ∃ go : (L_meta_60109.X → L_meta_60109.X → Bool) → List L_meta_60109.X → Bool,
      node (f (k - 1) t) (pos' t) l m g (k - t - y) v.length z v go = false ∧
      ∀ h, go h (v.map (mkx (pos' t) l (wst (pos' t) l v))) = false →
        h (mkx (pos' t) l (wst (pos' t) l v) a) (mkx (pos' t) l (wst (pos' t) l v) c) = false ∨
        h (mkx (pos' t) l (wst (pos' t) l v) c) (mkx (pos' t) l (wst (pos' t) l v) a) = false) : False := by
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  have hcard := hs.rep.card
  rcases front hR2 hl hmW with hlR | ⟨k0, d, a, b, S1, rfl, ha, hb', hb, hl1⟩
  · exact mv_sound X hR (look_sound X hR K) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk ⟨hlR, hmin.2⟩ (hy.imp id fun ⟨q1, q2, q3⟩ => ⟨q1, q2, q3.toR⟩)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
    obtain ⟨go, hg1, hg2⟩ := h1 wa hwa wb hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb')
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hmin (by omega) rfl rfl (NK.sizeB hcard hmin hk hb hl1 hy) (eN_of hy) hb hl1 (fun h xs hp a c ha hc hax hcy hxs => by
      subst hxs
      rw [hs.rep.inj ha hwa hax, hs.rep.inj hc hwb hcy]
      exact hg2 h hp) hg1
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    refine hF _ _ _ _ _ hf hst ?_ k0 (by simpa using hk) hl1 ?_
    · intro w hw
      rcases hmem w hw with ⟨e1, e2⟩ | h
      · rw [e1, e2, hfr]
      · exact hcod w h
    · intro q hq hs'
      refine hmW (q + 1) (by omega) (.bi (d := d) (a := wa.s) (b := wb.s) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs'.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · have hx' := hb.sub.2.2 hx
        simp only [Finset.mem_insert] at hx'
        rcases hx' with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr hx'))
      · exact Or.inr (Or.inr hx)
lemma or_false' {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  clear X
  cases a <;> simp_all
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K : ℕ} : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ),
    look1 l m g K fuel k t z v = false → StOk P T l k t z v S → (∀ w ∈ v, w.r = R w.s) →
      ∀ k' ≤ k, Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) → False := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW
    change stepCover (pos t) l v _ = false at h
    replace h := stepCover_ok X hs hl h
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y => Bool.rec (motive := fun _ => Bool) (mv (look l m g K) l m g k t z v y) true
        (node (look1 l m g K fuel (k - 1) t) (pos t) l m g (k - t - y) v.length z v pairsS))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
      obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_false' X hy
      refine one_sound X hR hR2 ih hs hcod hlen hk hl hmW hyk hy2 fun a ha c hc hne har hcr => ⟨pairsS, hy1, fun h hp => ?_⟩
      exact pairs_any hp (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_60109.X.s e))
end sound
def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9, bigNat_10]
def xw (e : ℕ × ℕ) : ℕ := rawP.getD e.1 0 ||| rawP.getD e.2 0
def rawL (E : List (ℕ × ℕ)) : List ℕ := rawP ++ E.map xw
def six : List (ℕ × ℕ) := []
def rawG : List ℕ := rawL six
def FPM : ℕ := 2 ^ 256 - 1
def FULL : ℕ := 2 ^ NN - 1
def TG : ℕ := bigNat_11
def kz (Z : Nat) : Nat :=
  let allw := 2 ^ (2 * NN) - 1
  let bad := (List.range 8).foldr (fun i a =>
    let w := rawP.getD i 0
    let f := if Z.testBit i then w else 0
    let t := if Z.testBit (i+8) then w ^^^ allw else 0
    a ||| f ||| t) 0
  ((bad ||| (bad >>> NN)) &&& AA) ||| (bad &&& FPM)
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawG.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma wire_good {w : ℕ} (hw : w ∈ rawG) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
noncomputable section Local1
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end Local1
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)), pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)),
  Nat.lor (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0))) (pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n))), 3⟩
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0); rwa [List.length_map] at this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n); rwa [List.length_map] at this
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section Local2
def addS (o : W) (v : List W) : List W := List.rec (motive := fun _ => List W) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List W) (w :: ih) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def avl (P : List ℕ) (m : ℕ) (L : List ℕ) : List W := List.rec (motive := fun _ => List W) []
  (fun w _ ih => Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land w m)) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def frc (v : List W) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun w _ ih h => st w.s fun s => st w.a fun a => st w.b fun b => st w.c fun c => ih fun r => h (⟨s, a, b, c, w.r⟩ :: r)) v
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 214
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (look1 l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
def startv (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topC l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
end Local2
lemma frc_eq (v : List W) : ∀ h, frc v h = h v := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change st w.s (fun s => st w.a fun a => st w.b fun b => st w.c fun c => frc v fun r => h (⟨s, a, b, c, w.r⟩ :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addS_cons (o w : W) (t : List W) : addS o (w :: t) = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then w :: t else o :: w :: t) else w :: addS o t := by
  change Bool.rec (motive := fun _ => List W) (w :: addS o t) (Bool.rec (motive := fun _ => List W) (o :: w :: t) (w :: t) (Nat.beq o.s w.s)) (Nat.ble w.s o.s) = _
  cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> rfl
def Srt (v : List W) : Prop := v.Pairwise (fun a b => b.s < a.s)
lemma addS_spec {o : W} {v : List W} (hv : Srt v) : Srt (addS o v) ∧ (∀ w ∈ addS o v, w = o ∨ w ∈ v) ∧
    (∃ w ∈ addS o v, w.s = o.s) ∧ ∀ w ∈ v, w ∈ addS o v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addS], ⟨o, by simp [addS], rfl⟩, by simp⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2, i3, i4⟩ := ih hp.2
    rw [addS_cons]
    cases h1 : Nat.ble x.s o.s with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o.s x.s with
      | true => exact ⟨hv, fun w hw => Or.inr hw, ⟨x, by simp, (Nat.eq_of_beq_eq_true h2).symm⟩, fun w hw => hw⟩
      | false =>
        have hne : o.s ≠ x.s := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w hw => by simpa using hw, ⟨o, by simp, rfl⟩, fun w hw => by simp at hw ⊢; tauto⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o.s < x.s := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w hw => ?_, ?_, fun w hw => ?_⟩
      · rcases i2 w hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · rcases i2 w hw with h | h <;> simp [h]
      · obtain ⟨w, hw, e⟩ := i3; exact ⟨w, by simp [hw], e⟩
      · simp only [Bool.cond_false, List.mem_cons] at hw ⊢
        rcases hw with rfl | hw
        · simp
        · exact Or.inr (i4 w hw)
lemma avl_spec (P : List ℕ) (m : ℕ) (L : List ℕ) : Srt (avl P m L) ∧ (∀ w ∈ avl P m L, ∃ x ∈ L, w = mkW P (x &&& m)) ∧
    ∀ x ∈ L, x &&& m ≠ 0 → x &&& m ≠ m → ∃ w ∈ avl P m L, w.s = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl], by simp⟩
  | cons y L ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have e : avl P m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl P m L else bif Nat.beq (Nat.land y m) m then avl P m L else addS (mkW P (Nat.land y m)) (avl P m L) := by
      change Bool.rec (motive := fun _ => List W) (Bool.rec (motive := fun _ => List W) (addS (mkW P (Nat.land y m)) (avl P m L)) (avl P m L) (Nat.beq (Nat.land y m) m)) (avl P m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    have old : ∀ w ∈ avl P m L, ∃ x ∈ y :: L, w = mkW P (x &&& m) := fun w hw => by
      obtain ⟨x, hx, e⟩ := i2 w hw; exact ⟨x, by simp [hx], e⟩
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact absurd (Nat.eq_of_beq_eq_true h1) h2
      · exact i3 x hx h2 h3
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        refine ⟨i1, old, fun x hx h2 h3 => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd (Nat.eq_of_beq_eq_true h1') h3
        · exact i3 x hx h2 h3
      | false =>
        obtain ⟨j1, j2, j3, j4⟩ := addS_spec (o := mkW P (Nat.land y m)) i1
        refine ⟨j1, fun w hw => ?_, fun x hx h2 h3 => ?_⟩
        · rcases j2 w hw with rfl | h
          · exact ⟨y, by simp, rfl⟩
          · exact old w h
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact j3
          · obtain ⟨w, hw, e⟩ := i3 x hx h2 h3; exact ⟨w, j4 w hw, e⟩
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
section sound
variable {P : List ℕ} {l m g T : ℕ} (X : Ctx P l m g T)
include X
lemma topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g K p.1 p.2 k t z v = false) (hs : StOk P T l k t z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : ∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ tst (pos' t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos' t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs)))) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (k + 1 - t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq p.2 1)) true
      (node (look1 l m g K K (k - 1) t) (pos t) l m g (k - t - y) v.length z v (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble v.length 1) : Bool) = false at h
    rw [bR, pos_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  have hmin : Min Z0 m T k' t S := ⟨hl, fun q hq hs => hmW q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
  obtain ⟨y, hFy, hyk⟩ := tst_sound X hs hmin hk
  have un2 := fun p hp => (hFy _).symm.trans (un p hp).2
  refine one_sound X hR hR2 (K := K) (f := look1 l m g K K) (look1_sound X hR hR2 (K := K) K) hs hcod (un p0 hp0).1 hk hl hmW hyk ?_ ?_
  · have := (or_false' X (un2 p0 hp0)).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro a ha c hc hne har hcr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((a.s + c.s) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    refine ⟨_, (or_false' X (un2 p hpM)).1, fun h hp => ?_⟩
    have hpw := pairsC_false hp
    have : Std.Symm (fun a b : L_meta_60109.X => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
      ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
    exact (hpw.imp (S := fun a b => hb p.1 (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall
      (fs_mem (List.mem_map_of_mem ha) har) (fs_mem (List.mem_map_of_mem hc) hcr) (fun e => hne (congrArg L_meta_60109.X.s e)) hpb
end sound
def WZ (E : List (ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def ImpB (E : List (ℕ × ℕ)) (Z L t : ℕ) : Prop := ∀ q, q + t < L → ¬ SolB (mz Z) (tz Z) q t (C (mz Z) (WZ E Z))
lemma Imp.toB {E : List (ℕ × ℕ)} {Z L : ℕ} (h : Imp E Z L) (t : ℕ) : ImpB E Z L t := fun q hq hs => h (q + t) hq hs.sol
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def pwr (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (xw e) (mz Z)).headD 0
noncomputable def chk (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startv l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
open Classical in
noncomputable def RZ (E : List (ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
lemma RZ_set (E : List (ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_setOf_eq]; split_ifs with h <;> simp [h]
lemma RZ_R (E : List (ℕ × ℕ)) (Z : ℕ) : RR (RZ E Z) := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
lemma RZ_R2 (E : List (ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
lemma rawL_sub {E : List (ℕ × ℕ)} (hE : ∀ e ∈ E, e ∈ six) {w : ℕ} (hw : w ∈ rawL E) : w ∈ rawG := by
  simp only [rawG, rawL, List.mem_append, List.mem_map] at hw ⊢
  rcases hw with h | ⟨e, he, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨e, hE e he, rfl⟩
theorem imp_of_live {E Q : List (ℕ × ℕ)} {Z L k t : ℕ} {S : Finset ℕ}
    (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16)
    (hI : ∀ e ∈ Q, ImpB E e.1 e.2 t)
    (hk : k < L) (hS : (S : Set ℕ) ⊆ C (mz Z) (WZ E Z)) (hl : Live Z0 (mz Z) (tz Z) k t S)
    (hmin : ∀ q < k, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : False := by
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => hmin q' hq' (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q, q + t < e.2 → ¬ SolB (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.constB h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + t + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine hmin q hq (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
theorem imp_of {E Q : List (ℕ × ℕ)} {Z L : ℕ} (hE : E = [] ∨ ∃ e ∈ six, E = [e] ∧ Imp [] Z L) (hp : pOk Z Q = true) (hL : L ≤ 16) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk E Q Z (L - 1) t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE6 : ∀ e ∈ E, e ∈ six := by
    rcases hE with rfl | ⟨e, he, rfl, _⟩
    · simp
    · intro e' he'; simp only [List.mem_singleton] at he'; rw [he']; exact he
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q, q + t < e.2 → ¬ SolB (mz e.1) (tz Z &&& mz e.1) q t (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact (hI e he).toB t q hq (hs.mono le_rfl le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.constB h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, he, rfl, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
      · have hx : xw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2, a3⟩ := avl_spec (PZ Q) (mz Z) (rawL E)
  set v := (avl (PZ Q) (mz Z) (rawL E)).filter (fun w => decide (w.s ∈ S)) with hv
  have hsub : v.Sublist (avl (PZ Q) (mz Z) (rawL E)) := List.filter_sublist
  have hnd : (v.map W.s).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (a1.sublist hsub).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hv, List.mem_filter] at hw; simpa using hw.2
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      obtain ⟨w', hw', e⟩ := a3 w hw (fun e => h0 (e ▸ hx)) (fun e => h1 (e ▸ hx))
      exact ⟨w', by rw [hv, List.mem_filter]; exact ⟨hw', by simpa [e] using hx⟩, e⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := a2 w (hsub.subset hw); exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw)
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := a2 w (hsub.subset hw); exact wire_good (rawL_sub hE6 hx) Z
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, L - 1)).1 ∧ Q.getD j (0, L - 1) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hcl : Cl (PZ Q) (tz Z) (L - 1) t (fun j => L - 1 - (Q.getD j (0, L - 1)).2) S := by
    intro j hj q hq
    obtain ⟨e1, e2⟩ := hPget j hj
    have hq' : q + t + (L - 1 - (Q.getD j (0, L - 1)).2) < L - 1 := hq
    rw [e1]; exact hno _ e2 q (by omega)
  have hle := cnt_le X hrep hwok hcl hm (by omega)
  have hst : StOk (PZ Q) (tz Z) (lz Z) (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v S := by
    refine ⟨hrep, hwok, hgood, _, fun j _ => by omega, hcl, ?_⟩
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, pos_eq, hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble v.length (Nat.sub (Nat.succ (L - 1)) t) = true := Nat.ble_eq_true_of_le (by
    change v.length ≤ L - 1 + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, topC (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (L - 1) p.1 p.2 (L - 1) t (pL (Q.map fun e => 16 + (L - 1 - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chk, frc_eq, st_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startv, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => topC (lz Z) (mz Z) _ (L - 1) p.1 p.2 (L - 1) t z r) (fun h => rfl) hst hm (by omega) h3
  refine topC_sound X (RZ_R E Z) (RZ_R2 E Z) hMf all hst hcod (by omega) hl ?_
  intro q hq hs
  rw [RZ_set] at hs
  refine Nat.find_min hex (show q < Nat.find hex by omega) (hs.mono le_rfl ?_)
  rintro x ((hx | hx) | hx)
  · exact Or.inl hx
  · exact Or.inl (hSW hx)
  · exact Or.inr hx
def FF : ℕ := 2 ^ MM - 1
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
noncomputable def okT (E Q : List (ℕ × ℕ)) (Z L : ℕ) (ts : List ℕ) : Bool := ts.all (fun t => !chk E Q Z (L - 1) t FF 1)
noncomputable def okE (E Q : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := pOk e.1 Q && Nat.ble e.2 15 && (Q.any (fun x => Nat.ble e.2 x.2) || okT E Q e.1 e.2 (List.range e.2))
lemma imp_okE {E Q : List (ℕ × ℕ)} {e : ℕ × ℕ} (hE : E = [] ∨ ∃ e' ∈ six, E = [e'] ∧ Imp [] e.1 e.2) (h : okE E Q e = true) (hI : ∀ e' ∈ Q, Imp E e'.1 e'.2) : Imp E e.1 e.2 := by
  simp only [okE, okT, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine imp_of hE h.1.1 (by have := Nat.le_of_ble_eq_true h.1.2; omega) hI (h.2.imp (fun ⟨x, hx, hx2⟩ => ⟨x, hx, Nat.le_of_ble_eq_true hx2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp; exact h t ht
def pr (T : List (ℕ × ℕ)) (Z : ℕ) : List (ℕ × ℕ) := T.filter (fun e => Nat.beq (Nat.land Z e.1) Z && !Nat.beq Z e.1)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun e => okE [] (pr T e.1) e) = true)
    (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, Imp [] e.1 e.2 := fun e he => imp_okE
  (Or.inl rfl) (List.all_eq_true.1 h e he) (fun e' h' => hT e' (List.mem_of_mem_filter h'))
lemma apI {E A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, Imp E e.1 e.2) (hb : ∀ e ∈ B, Imp E e.1 e.2) : ∀ e ∈ A ++ B, Imp E e.1 e.2 := fun e he =>
  (List.mem_append.1 he).elim (ha e) (hb e)
lemma one1 {Q : List (ℕ × ℕ)} {Z K t : ℕ} (h : chk [] Q Z K t FF 1 = false) :
    ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] Q Z K t p.1 p.2 = false :=
  ⟨[(FF, 1)], ffull, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact h⟩
theorem impB_one {Q : List (ℕ × ℕ)} {Z L : ℕ} (hp : pOk Z Q = true) (hL : L + 1 ≤ 15) (hA : Imp [] Z L)
    (hI : ∀ e ∈ Q, ImpB [] e.1 e.2 1) (hc : chk [] Q Z L 1 FF 1 = false) : ImpB [] Z (L + 1) 1 := by
  intro q hq hs
  obtain ⟨k, hk, t, ht, S, hS, hl⟩ := hs.live
  by_cases hkt : k + t < L
  · exact hA (k + t) hkt (hl.sol.mono le_rfl hS)
  · obtain rfl : t = 1 := by omega
    obtain rfl : L = k + 1 := by omega
    exact imp_of_live (L := k + 1 + 1) (Or.inl rfl) hp (by omega) hI (by omega) hS hl hA (Or.inr (one1 hc))
def up (B T : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  T.map fun e => (e.1, bif B.any (fun x => Nat.beq x.1 e.1 && Nat.beq x.2 e.2) then e.2 + 1 else e.2)
lemma up_imp {B T : List (ℕ × ℕ)} (hB : ∀ e ∈ B, ImpB [] e.1 (e.2 + 1) 1) (hT : ∀ e ∈ T, Imp [] e.1 e.2) :
    ∀ e ∈ up B T, ImpB [] e.1 e.2 1 := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  change ImpB [] x.1 (bif B.any (fun y => Nat.beq y.1 x.1 && Nat.beq y.2 x.2) then x.2 + 1 else x.2) 1
  cases hc : B.any (fun y => Nat.beq y.1 x.1 && Nat.beq y.2 x.2) with
  | false => exact (hT x hx).toB 1
  | true =>
    obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 hc
    rw [Bool.and_eq_true] at hxy
    obtain rfl : y = x := Prod.ext (Nat.eq_of_beq_eq_true hxy.1) (Nat.eq_of_beq_eq_true hxy.2)
    exact hB y hy
noncomputable def okB (B A T : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  A.any (fun x => Nat.beq x.1 e.1 && Nat.beq x.2 e.2) && pOk e.1 (up B (pr T e.1)) && Nat.ble (e.2 + 1) 15 &&
    !chk [] (up B (pr T e.1)) e.1 e.2 1 FF 1
lemma okAllB {B A T U : List (ℕ × ℕ)} (h : U.all (okB B A T) = true) (hB : ∀ e ∈ B, ImpB [] e.1 (e.2 + 1) 1)
    (hA : ∀ e ∈ A, Imp [] e.1 e.2) (hT : ∀ e ∈ T, Imp [] e.1 e.2) : ∀ e ∈ U, ImpB [] e.1 (e.2 + 1) 1 := by
  intro e he
  have h := List.all_eq_true.1 h e he
  simp only [okB, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨x, hx, hx1, hx2⟩, hp⟩, hL⟩, hc⟩ := h
  obtain rfl : x = e := Prod.ext (Nat.eq_of_beq_eq_true hx1) (Nat.eq_of_beq_eq_true hx2)
  exact impB_one hp (Nat.le_of_ble_eq_true hL) (hA x hx) (up_imp hB fun y hy => hT y (List.mem_of_mem_filter hy)) hc
lemma apB {A B : List (ℕ × ℕ)} (ha : ∀ e ∈ A, ImpB [] e.1 (e.2 + 1) 1) (hb : ∀ e ∈ B, ImpB [] e.1 (e.2 + 1) 1) :
    ∀ e ∈ A ++ B, ImpB [] e.1 (e.2 + 1) 1 := fun e he => (List.mem_append.1 he).elim (ha e) (hb e)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
def f (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 2 && x 5) || (x 4 && x 5) || (x 0 && x 6) || (x 1 && x 6) || (x 3 && x 6) || (x 4 && x 6) || (x 0 && x 7) || (x 2 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7)
def EF : ℕ := (rawP.getD 0 0 &&& rawP.getD 3 0) ||| (rawP.getD 1 0 &&& rawP.getD 4 0) ||| (rawP.getD 2 0 &&& rawP.getD 4 0) ||| (rawP.getD 0 0 &&& rawP.getD 5 0) ||| (rawP.getD 1 0 &&& rawP.getD 5 0) ||| (rawP.getD 2 0 &&& rawP.getD 5 0) ||| (rawP.getD 4 0 &&& rawP.getD 5 0) ||| (rawP.getD 0 0 &&& rawP.getD 6 0) ||| (rawP.getD 1 0 &&& rawP.getD 6 0) ||| (rawP.getD 3 0 &&& rawP.getD 6 0) ||| (rawP.getD 4 0 &&& rawP.getD 6 0) ||| (rawP.getD 0 0 &&& rawP.getD 7 0) ||| (rawP.getD 2 0 &&& rawP.getD 7 0) ||| (rawP.getD 3 0 &&& rawP.getD 7 0) ||| (rawP.getD 4 0 &&& rawP.getD 7 0) ||| (rawP.getD 5 0 &&& rawP.getD 7 0)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
lemma rawP_len : rawP.length = 8 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 8 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 8 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 8 → Bool, D.eval (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩


open PEqualNP.CircuitLowerBounds


open PEqualNP.CircuitLowerBounds


open PEqualNP.CircuitLowerBounds



open PEqualNP.CircuitLowerBounds



open PEqualNP.CircuitLowerBounds



open PEqualNP.CircuitLowerBounds



open PEqualNP.CircuitLowerBounds

def edgePairs : List ℕ := [0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7]

def goal (x : Fin 8 → Bool) : Bool :=
  decide (∃ i < edgePairs.length / 2,
    (List.ofFn x).getD (edgePairs.getD (2 * i) 0) false = true ∧
    (List.ofFn x).getD (edgePairs.getD (2 * i + 1) 0) false = true)

def monotoneGate (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2
def computes (C : Circuit) : Prop := ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = goal x

def upper : Circuit := ⟨[⟨.or,[0,1]⟩, ⟨.or,[0,2]⟩, ⟨.or,[5,6]⟩, ⟨.or,[4,8]⟩, ⟨.and,[10,11]⟩, ⟨.and,[7,9]⟩, ⟨.or,[12,13]⟩, ⟨.or,[6,7]⟩, ⟨.or,[0,15]⟩, ⟨.and,[3,16]⟩, ⟨.or,[14,17]⟩, ⟨.or,[2,7]⟩, ⟨.or,[1,19]⟩, ⟨.or,[4,5]⟩, ⟨.and,[20,21]⟩, ⟨.or,[18,22]⟩],23⟩

theorem upper_legal : ∀ g ∈ upper.gates, monotoneGate g := by
  simp [upper, monotoneGate]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem upper_correct : computes upper := by
  intro x
  have rows : ∀ a b c d e f g h : Bool,
      Circuit.eval upper (List.ofFn ![a,b,c,d,e,f,g,h]) = goal ![a,b,c,d,e,f,g,h] := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide +kernel
  have hv : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  exact hv ▸ rows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

theorem upper_dominates (C : Circuit) (hk : 16 ≤ C.gates.length) :
    ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, monotoneGate g) ∧
      gs.length ≤ C.gates.length ∧ computes ⟨gs,o⟩ :=
  ⟨upper.gates,upper.output,upper_legal,hk,upper_correct⟩




set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma goalF : ∀ x : Fin 8 → Bool, goal x = f x := by
  intro x
  have rows : ∀ a b c d e g h i : Bool,
    goal ![a,b,c,d,e,g,h,i] = f ![a,b,c,d,e,g,h,i] := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide +kernel
  have hv : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  exact hv ▸ rows (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem fanInTwo_of {gates : List Gate} {o : ℕ}
    (h : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) :
    FanInTwo ⟨gates, o⟩ := by
  intro g hg; obtain ⟨ho, hl⟩ := h g hg
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ho, hl⟩


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {R : ℕ → ℕ}
inductive SolE (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → SolE R m T q 0 S
  | un {q t : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → SolE R m T q t (insert (a ^^^ m) S) → SolE R m T (q + 1) (t + 1) S
  | bi {q t : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      SolE R m T q t (insert (op d a b) S) → SolE R m T (q + 1) t S
lemma SolE.live_drop {m T q t : ℕ} {S : Set ℕ} (h : SolE R m T q t S) :
    ∃ k t', k + (t - t') ≤ q ∧ t' ≤ t ∧ ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t' S0 := by
  induction h with
  | @done q S h => exact ⟨0, 0, by omega, by omega, {T}, by simpa using h, .stop⟩
  | @un q t S a ha _ ih =>
    obtain ⟨k, t', hk, ht, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, t' + 1, by omega, by omega, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx; simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, t', by omega, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q t S d a b ha hb hal _ ih =>
    obtain ⟨k, t', hk, ht, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, t', by omega, by omega, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, t', by omega, by omega, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx; simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, t', by omega, by omega, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
def isNotOp (g : Gate) : Bool := match g.op with | .not => true | _ => false
lemma isNotOp_eq_true (g : Gate) : isNotOp g = true ↔ g.op = GateOp.not := by
  cases g with | mk op ins => cases op <;> simp [isNotOp]
lemma ex_solE (m : ℕ) {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) →
    ∃ q t, q + (gs.countP isNotOp - t) ≤ gs.length ∧
      t ≤ gs.countP isNotOp ∧ SolE Z0 m T q t S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact ⟨0, 0, by simp, by simp, .done (getD_mem hw h0 i)⟩
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    have hstay : gv m w ⟨o, l⟩ ∈ S → ∃ q t, q + (gs.countP isNotOp - t) ≤ gs.length ∧
        t ≤ gs.countP isNotOp ∧ SolE Z0 m T q t S := fun h =>
      ih (w ++ [gv m w ⟨o, l⟩]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT
    have hgo := ih (w ++ [gv m w ⟨o, l⟩]) (insert (gv m w ⟨o, l⟩) S) (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => obtain ⟨q, t, h1, h2, h3⟩ := hstay hm; exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | [i] => obtain ⟨q, t, h1, h2, h3⟩ := hstay (rd i); exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | i :: j :: _ =>
        obtain ⟨q, t, h1, h2, h3⟩ := hgo
        exact ⟨q + 1, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, .bi (d := false) (rd i) (rd j) (al0 _ _ _) h3⟩
    · match l with
      | [] => obtain ⟨q, t, h1, h2, h3⟩ := hstay h0; exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | [i] => obtain ⟨q, t, h1, h2, h3⟩ := hstay (rd i); exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | i :: j :: _ =>
        obtain ⟨q, t, h1, h2, h3⟩ := hgo
        exact ⟨q + 1, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, .bi (d := true) (rd i) (rd j) (al0 _ _ _) h3⟩
    · match l with
      | [] => obtain ⟨q, t, h1, h2, h3⟩ := hstay hm; exact ⟨q, t, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, h3⟩
      | i :: _ =>
        obtain ⟨q, t, h1, h2, h3⟩ := hgo
        exact ⟨q + 1, t + 1, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, by simp only [List.countP_cons, isNotOp, List.length_cons, Bool.false_eq_true, ite_true, ite_false]; omega, .un (rd i) h3⟩
lemma countP_not_le_one (gs : List Gate)
    (huniq : ∀ i j : Fin gs.length, (gs.get i).op = GateOp.not → (gs.get j).op = GateOp.not → i = j) :
    gs.countP isNotOp ≤ 1 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hgn : g.op = GateOp.not
    · have hrest : gs.countP isNotOp = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.1 hx
        intro hxn
        have heq := huniq ⟨0, by simp⟩ ⟨idx.val + 1, by simp [idx.isLt]⟩ hgn ((isNotOp_eq_true _).1 hxn)
        simp at heq
      simp [(isNotOp_eq_true g).2 hgn, hrest]
    · have hle := ih (fun i j hi hj => by
        have heq := huniq ⟨i.val + 1, by simp [i.isLt]⟩ ⟨j.val + 1, by simp [j.isLt]⟩ hi hj
        exact Fin.ext (by simpa using congrArg Fin.val heq))
      have hgnf : isNotOp g = false := Bool.eq_false_iff.2 fun h => hgn ((isNotOp_eq_true g).1 h)
      simp [hgnf, hle]
theorem countedBridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 8 → Bool, D.eval (List.ofFn y) = f y) :
    ∃ q t, q + (D.gates.countP isNotOp - t) ≤ D.gates.length ∧ t ≤ D.gates.countP isNotOp ∧ SolE Z0 (mz 0) (tz 0) q t (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 8 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_solE (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma transferFloor {L : ℕ} (ordinary : Imp [] 0 L) (gs : List Gate) (o : ℕ) (fan : FanInTwo ⟨gs,o⟩) (corr : computes ⟨gs,o⟩) : L ≤ gs.length := by
  obtain ⟨q,t,hb,ht,run⟩ := countedBridge ⟨gs,o⟩ fan (fun x => (corr x).trans (goalF x))
  change q + (gs.countP isNotOp - t) ≤ gs.length at hb
  obtain ⟨k,u,hk,hu,S,hS,live⟩ := run.live_drop
  have low : L ≤ k := by
    by_contra! h
    exact ordinary k h (live.sol.mono le_rfl hS)
  omega

lemma toSigned {m T q t : ℕ} {S : Set ℕ} (h : SolE Z0 m T q t S) : t ≤ q ∧ SolB m T (q-t) t S := by
  induction h with
  | done h => exact ⟨by omega,by simpa using SolB.done h⟩
  | un ha _ ih => exact ⟨by omega,by simpa using SolB.un ha ih.2⟩
  | @bi q t S d a b ha hb _ _ ih =>
    refine ⟨by omega,?_⟩
    rw [show q+1-t=q-t+1 by omega]
    exact SolB.bi ha hb ih.2
theorem transferPaid {L : ℕ} (ordinary : Imp [] 0 L) (signed : ImpB [] 0 (L+1) 1) (gs : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2)
    (hu : ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j)
    (hn : ∃ g ∈ gs, g.op = .not) (corr : computes ⟨gs,o⟩) : L+1 ≤ gs.length := by
  have le := countP_not_le_one gs hu
  obtain ⟨g,hm,ho⟩ := hn
  have gt := List.countP_pos_iff.mpr ⟨g,hm,(isNotOp_eq_true g).mpr ho⟩
  obtain ⟨q,t,hb,ht,run⟩ := countedBridge ⟨gs,o⟩ (fanInTwo_of (o := o) hg) (fun x => (corr x).trans (goalF x))
  change q + (gs.countP isNotOp - t) ≤ gs.length at hb
  change t ≤ gs.countP isNotOp at ht
  obtain ⟨hqt,hs⟩ := toSigned run
  have ht1 : t ≤ 1 := by omega
  interval_cases t
  · have hq : L ≤ q := by
      by_contra! small
      exact ordinary q small (by simpa using hs.sol)
    omega
  · by_contra! small
    exact signed (q-1) (by omega) hs
def certifiedPair (e : ℕ × ℕ) : Prop := Imp [] e.1 e.2 ∧ ImpB [] e.1 (e.2+1) 1
def charged (q : List (ℕ × ℕ)) := q.map fun e => (e.1,e.2+1)
lemma paidData {q : List (ℕ × ℕ)} (a : ∀ e ∈ q, certifiedPair e) : ∀ e ∈ charged q, ImpB [] e.1 e.2 1 := by
  intro e h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.1 h
  exact (a v hv).2
noncomputable def testPair (q : List (ℕ × ℕ)) (z L : ℕ) : Bool :=
  okE [] q (z,L) && pOk z (charged q) && Nat.ble (L+1) 15 && !chk [] (charged q) z L 1 FF 1
lemma checkPair {q : List (ℕ × ℕ)} {z L : ℕ} (h : testPair q z L = true)
    (hs : ∀ v ∈ q, certifiedPair v) : certifiedPair (z,L) := by
  simp only [testPair,Bool.and_eq_true,Bool.not_eq_true'] at h
  have ho := imp_okE (Or.inl rfl) h.1.1.1 (fun v hv => (hs v hv).1)
  exact ⟨ho, impB_one h.1.1.2 (Nat.le_of_ble_eq_true h.1.2) ho (paidData hs) h.2⟩
lemma goodNil : ∀ e ∈ ([] : List (ℕ × ℕ)), certifiedPair e := by simp
lemma goodCons {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} (a : certifiedPair c)
    (b : ∀ e ∈ cs, certifiedPair e) : ∀ e ∈ c :: cs, certifiedPair e := by
  intro e he
  rcases List.mem_cons.1 he with rfl | h
  · exact a
  · exact b e h
lemma paidCase {Q : List (ℕ × ℕ)} {Z L : ℕ} (a : Imp [] Z L)
    (hp : pOk Z Q = true) (hL : L+1 ≤ 16) (prev : ∀ e ∈ Q, ImpB [] e.1 e.2 1)
    (cut : ∃ U : List (ℕ × ℕ), mFull U = true ∧ ∀ p ∈ U, chk [] Q Z L 1 p.1 p.2 = false) :
    ImpB [] Z (L+1) 1 := by
  intro q hq h
  obtain ⟨k,hk,t,ht,S,hS,live⟩ := h.live
  by_cases lt : k+t < L
  · exact a (k+t) lt (live.sol.mono le_rfl hS)
  · obtain rfl : t = 1 := by omega
    obtain rfl : L = k+1 := by omega
    exact imp_of_live (Or.inl rfl) hp hL prev (by omega) hS live a (Or.inr cut)
noncomputable def packPass (Q : List (ℕ × ℕ)) (z K t : ℕ) (H : List (ℕ × ℕ)) : Bool :=
  H.all (fun p => !chk [] Q z K t p.1 p.2)
lemma packJoin {Q : List (ℕ × ℕ)} {z K t : ℕ} {a b : List (ℕ × ℕ)}
    (ha : packPass Q z K t a = true) (hb : packPass Q z K t b = true) : packPass Q z K t (a ++ b) = true := by
  simpa only [packPass,List.all_append,Bool.and_eq_true] using And.intro ha hb
lemma packFinish {Q : List (ℕ × ℕ)} {z K t : ℕ} {U : List (ℕ × ℕ)} (hu : mFull U = true)
    (hp : packPass Q z K t U = true) : ∃ H : List (ℕ × ℕ), mFull H = true ∧ ∀ p ∈ H, chk [] Q z K t p.1 p.2 = false := by
  refine ⟨U,hu,?_⟩
  simpa only [packPass,List.all_eq_true,Bool.not_eq_true'] using hp
lemma prependO {e : ℕ × ℕ} {l : List (ℕ × ℕ)} (a : Imp [] e.1 e.2) (b : ∀ v ∈ l, Imp [] v.1 v.2) : ∀ v ∈ e :: l, Imp [] v.1 v.2 := by
  intro v hv; rcases List.mem_cons.1 hv with rfl | hv; exact a; exact b v hv
lemma prependP {e : ℕ × ℕ} {l : List (ℕ × ℕ)} (a : ImpB [] e.1 e.2 1) (b : ∀ v ∈ l, ImpB [] v.1 v.2 1) : ∀ v ∈ e :: l, ImpB [] v.1 v.2 1 := by
  intro v hv; rcases List.mem_cons.1 hv with rfl | hv; exact a; exact b v hv
lemma ofNoNot {gs : List PEqualNP.CircuitLowerBounds.Gate} {o : ℕ} (h : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (hn : ¬∃ g ∈ gs, g.op = .not) (hc : computes ⟨gs,o⟩) : ∃ (gs' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gs', monotoneGate g) ∧ gs'.length ≤ gs.length ∧ computes ⟨gs',o'⟩ := by
  refine ⟨gs,o,?_,le_rfl,hc⟩
  intro g hmem; rcases h g hmem with ⟨h0,w⟩; rcases h0 with ha | hb | hc
  · exact ⟨Or.inl ha,w⟩
  · exact ⟨Or.inr hb,w⟩
  · exact False.elim (hn ⟨g,hmem,hc⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c31 : certifiedPair (31,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c47 : certifiedPair (47,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c55 : certifiedPair (55,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c59 : certifiedPair (59,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c61 : certifiedPair (61,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c62 : certifiedPair (62,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c79 : certifiedPair (79,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c87 : certifiedPair (87,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c91 : certifiedPair (91,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c93 : certifiedPair (93,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c94 : certifiedPair (94,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c103 : certifiedPair (103,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c107 : certifiedPair (107,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c109 : certifiedPair (109,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c110 : certifiedPair (110,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c115 : certifiedPair (115,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c117 : certifiedPair (117,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c118 : certifiedPair (118,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c121 : certifiedPair (121,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c122 : certifiedPair (122,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c124 : certifiedPair (124,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c143 : certifiedPair (143,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c151 : certifiedPair (151,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c155 : certifiedPair (155,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c157 : certifiedPair (157,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c158 : certifiedPair (158,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c171 : certifiedPair (171,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c173 : certifiedPair (173,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c174 : certifiedPair (174,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c179 : certifiedPair (179,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c181 : certifiedPair (181,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c182 : certifiedPair (182,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c185 : certifiedPair (185,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c186 : certifiedPair (186,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c188 : certifiedPair (188,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c199 : certifiedPair (199,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c203 : certifiedPair (203,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c205 : certifiedPair (205,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c206 : certifiedPair (206,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c211 : certifiedPair (211,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c213 : certifiedPair (213,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c214 : certifiedPair (214,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c217 : certifiedPair (217,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c218 : certifiedPair (218,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c220 : certifiedPair (220,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c227 : certifiedPair (227,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c229 : certifiedPair (229,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c230 : certifiedPair (230,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c233 : certifiedPair (233,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c234 : certifiedPair (234,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c236 : certifiedPair (236,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c242 : certifiedPair (242,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c244 : certifiedPair (244,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c15 : certifiedPair (15,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c23 : certifiedPair (23,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c27 : certifiedPair (27,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c29 : certifiedPair (29,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c30 : certifiedPair (30,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c43 : certifiedPair (43,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c45 : certifiedPair (45,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c46 : certifiedPair (46,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c51 : certifiedPair (51,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c53 : certifiedPair (53,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c54 : certifiedPair (54,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c57 : certifiedPair (57,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c58 : certifiedPair (58,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c60 : certifiedPair (60,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c71 : certifiedPair (71,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c75 : certifiedPair (75,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c77 : certifiedPair (77,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c78 : certifiedPair (78,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c83 : certifiedPair (83,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c85 : certifiedPair (85,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c86 : certifiedPair (86,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c89 : certifiedPair (89,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c90 : certifiedPair (90,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c92 : certifiedPair (92,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c99 : certifiedPair (99,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c101 : certifiedPair (101,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c102 : certifiedPair (102,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c105 : certifiedPair (105,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c106 : certifiedPair (106,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c108 : certifiedPair (108,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c113 : certifiedPair (113,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c114 : certifiedPair (114,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c116 : certifiedPair (116,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c120 : certifiedPair (120,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c139 : certifiedPair (139,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c141 : certifiedPair (141,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c142 : certifiedPair (142,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c147 : certifiedPair (147,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c149 : certifiedPair (149,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c150 : certifiedPair (150,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c153 : certifiedPair (153,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c154 : certifiedPair (154,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c156 : certifiedPair (156,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c169 : certifiedPair (169,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c170 : certifiedPair (170,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c172 : certifiedPair (172,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c177 : certifiedPair (177,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c178 : certifiedPair (178,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c180 : certifiedPair (180,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c184 : certifiedPair (184,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c195 : certifiedPair (195,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c197 : certifiedPair (197,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c198 : certifiedPair (198,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c201 : certifiedPair (201,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c202 : certifiedPair (202,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c204 : certifiedPair (204,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c209 : certifiedPair (209,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c210 : certifiedPair (210,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c212 : certifiedPair (212,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c216 : certifiedPair (216,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c225 : certifiedPair (225,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c226 : certifiedPair (226,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c228 : certifiedPair (228,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c232 : certifiedPair (232,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c240 : certifiedPair (240,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c270 : certifiedPair (270,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c278 : certifiedPair (278,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c282 : certifiedPair (282,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c284 : certifiedPair (284,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c298 : certifiedPair (298,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c300 : certifiedPair (300,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c306 : certifiedPair (306,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c308 : certifiedPair (308,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c312 : certifiedPair (312,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c326 : certifiedPair (326,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c330 : certifiedPair (330,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c332 : certifiedPair (332,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c338 : certifiedPair (338,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c340 : certifiedPair (340,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c344 : certifiedPair (344,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c354 : certifiedPair (354,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c356 : certifiedPair (356,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c360 : certifiedPair (360,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c368 : certifiedPair (368,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c394 : certifiedPair (394,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c396 : certifiedPair (396,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c402 : certifiedPair (402,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c404 : certifiedPair (404,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c408 : certifiedPair (408,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c424 : certifiedPair (424,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c432 : certifiedPair (432,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c450 : certifiedPair (450,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c452 : certifiedPair (452,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c456 : certifiedPair (456,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c464 : certifiedPair (464,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c480 : certifiedPair (480,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c525 : certifiedPair (525,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c533 : certifiedPair (533,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c537 : certifiedPair (537,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c540 : certifiedPair (540,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c553 : certifiedPair (553,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c556 : certifiedPair (556,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c561 : certifiedPair (561,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c564 : certifiedPair (564,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c568 : certifiedPair (568,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c581 : certifiedPair (581,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c585 : certifiedPair (585,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c588 : certifiedPair (588,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c593 : certifiedPair (593,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c596 : certifiedPair (596,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c600 : certifiedPair (600,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c609 : certifiedPair (609,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c612 : certifiedPair (612,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c616 : certifiedPair (616,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c624 : certifiedPair (624,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c649 : certifiedPair (649,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c652 : certifiedPair (652,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c657 : certifiedPair (657,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c660 : certifiedPair (660,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c664 : certifiedPair (664,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c680 : certifiedPair (680,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c688 : certifiedPair (688,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c705 : certifiedPair (705,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c708 : certifiedPair (708,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c712 : certifiedPair (712,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c720 : certifiedPair (720,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c736 : certifiedPair (736,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1035 : certifiedPair (1035,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1043 : certifiedPair (1043,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1049 : certifiedPair (1049,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1050 : certifiedPair (1050,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1065 : certifiedPair (1065,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1066 : certifiedPair (1066,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1073 : certifiedPair (1073,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1074 : certifiedPair (1074,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1080 : certifiedPair (1080,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1091 : certifiedPair (1091,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1097 : certifiedPair (1097,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1098 : certifiedPair (1098,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1105 : certifiedPair (1105,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1106 : certifiedPair (1106,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1112 : certifiedPair (1112,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1121 : certifiedPair (1121,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1122 : certifiedPair (1122,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1128 : certifiedPair (1128,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1136 : certifiedPair (1136,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1161 : certifiedPair (1161,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1162 : certifiedPair (1162,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1169 : certifiedPair (1169,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1170 : certifiedPair (1170,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1176 : certifiedPair (1176,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1192 : certifiedPair (1192,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1200 : certifiedPair (1200,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1217 : certifiedPair (1217,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1218 : certifiedPair (1218,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1224 : certifiedPair (1224,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1232 : certifiedPair (1232,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1248 : certifiedPair (1248,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2067 : certifiedPair (2067,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2069 : certifiedPair (2069,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2070 : certifiedPair (2070,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2097 : certifiedPair (2097,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2098 : certifiedPair (2098,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2100 : certifiedPair (2100,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2115 : certifiedPair (2115,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2117 : certifiedPair (2117,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2118 : certifiedPair (2118,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2129 : certifiedPair (2129,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2130 : certifiedPair (2130,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2132 : certifiedPair (2132,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2145 : certifiedPair (2145,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2146 : certifiedPair (2146,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2148 : certifiedPair (2148,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2160 : certifiedPair (2160,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2193 : certifiedPair (2193,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2194 : certifiedPair (2194,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2196 : certifiedPair (2196,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2224 : certifiedPair (2224,1) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2241 : certifiedPair (2241,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2242 : certifiedPair (2242,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2244 : certifiedPair (2244,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2256 : certifiedPair (2256,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2272 : certifiedPair (2272,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4107 : certifiedPair (4107,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4109 : certifiedPair (4109,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4110 : certifiedPair (4110,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4137 : certifiedPair (4137,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4138 : certifiedPair (4138,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4140 : certifiedPair (4140,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4163 : certifiedPair (4163,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4165 : certifiedPair (4165,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4166 : certifiedPair (4166,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4169 : certifiedPair (4169,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4170 : certifiedPair (4170,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4172 : certifiedPair (4172,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4193 : certifiedPair (4193,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4194 : certifiedPair (4194,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4196 : certifiedPair (4196,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4200 : certifiedPair (4200,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4233 : certifiedPair (4233,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4234 : certifiedPair (4234,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4236 : certifiedPair (4236,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4264 : certifiedPair (4264,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4289 : certifiedPair (4289,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4290 : certifiedPair (4290,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4292 : certifiedPair (4292,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4296 : certifiedPair (4296,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4320 : certifiedPair (4320,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8203 : certifiedPair (8203,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8205 : certifiedPair (8205,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8206 : certifiedPair (8206,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8211 : certifiedPair (8211,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8213 : certifiedPair (8213,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8214 : certifiedPair (8214,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8217 : certifiedPair (8217,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8218 : certifiedPair (8218,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8220 : certifiedPair (8220,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8259 : certifiedPair (8259,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8261 : certifiedPair (8261,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8262 : certifiedPair (8262,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8265 : certifiedPair (8265,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8266 : certifiedPair (8266,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8268 : certifiedPair (8268,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8273 : certifiedPair (8273,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8274 : certifiedPair (8274,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8276 : certifiedPair (8276,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8280 : certifiedPair (8280,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8329 : certifiedPair (8329,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8330 : certifiedPair (8330,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8332 : certifiedPair (8332,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8337 : certifiedPair (8337,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8338 : certifiedPair (8338,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8340 : certifiedPair (8340,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8344 : certifiedPair (8344,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8385 : certifiedPair (8385,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8386 : certifiedPair (8386,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8388 : certifiedPair (8388,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8392 : certifiedPair (8392,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8400 : certifiedPair (8400,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16395 : certifiedPair (16395,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16397 : certifiedPair (16397,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16398 : certifiedPair (16398,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16403 : certifiedPair (16403,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16405 : certifiedPair (16405,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16406 : certifiedPair (16406,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16409 : certifiedPair (16409,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16410 : certifiedPair (16410,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16412 : certifiedPair (16412,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16425 : certifiedPair (16425,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16426 : certifiedPair (16426,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16428 : certifiedPair (16428,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16433 : certifiedPair (16433,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16434 : certifiedPair (16434,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16436 : certifiedPair (16436,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16440 : certifiedPair (16440,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16521 : certifiedPair (16521,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16522 : certifiedPair (16522,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16524 : certifiedPair (16524,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16529 : certifiedPair (16529,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16530 : certifiedPair (16530,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16532 : certifiedPair (16532,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16536 : certifiedPair (16536,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16552 : certifiedPair (16552,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16560 : certifiedPair (16560,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32779 : certifiedPair (32779,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32781 : certifiedPair (32781,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32782 : certifiedPair (32782,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32787 : certifiedPair (32787,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32789 : certifiedPair (32789,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32790 : certifiedPair (32790,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32793 : certifiedPair (32793,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32794 : certifiedPair (32794,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32796 : certifiedPair (32796,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32809 : certifiedPair (32809,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32810 : certifiedPair (32810,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32812 : certifiedPair (32812,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32817 : certifiedPair (32817,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32818 : certifiedPair (32818,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32820 : certifiedPair (32820,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32824 : certifiedPair (32824,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32835 : certifiedPair (32835,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32837 : certifiedPair (32837,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32838 : certifiedPair (32838,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32841 : certifiedPair (32841,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32842 : certifiedPair (32842,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32844 : certifiedPair (32844,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32849 : certifiedPair (32849,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32850 : certifiedPair (32850,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32852 : certifiedPair (32852,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32856 : certifiedPair (32856,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32865 : certifiedPair (32865,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32866 : certifiedPair (32866,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32868 : certifiedPair (32868,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32872 : certifiedPair (32872,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32880 : certifiedPair (32880,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c7 : certifiedPair (7,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c11 : certifiedPair (11,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c13 : certifiedPair (13,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c14 : certifiedPair (14,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c19 : certifiedPair (19,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c21 : certifiedPair (21,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c22 : certifiedPair (22,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c25 : certifiedPair (25,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c26 : certifiedPair (26,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c28 : certifiedPair (28,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c35 : certifiedPair (35,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c37 : certifiedPair (37,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c38 : certifiedPair (38,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c41 : certifiedPair (41,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c42 : certifiedPair (42,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c44 : certifiedPair (44,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c49 : certifiedPair (49,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c50 : certifiedPair (50,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c52 : certifiedPair (52,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c56 : certifiedPair (56,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c67 : certifiedPair (67,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c69 : certifiedPair (69,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c70 : certifiedPair (70,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c73 : certifiedPair (73,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c74 : certifiedPair (74,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c76 : certifiedPair (76,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c81 : certifiedPair (81,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c82 : certifiedPair (82,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c84 : certifiedPair (84,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c88 : certifiedPair (88,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c97 : certifiedPair (97,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c98 : certifiedPair (98,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c100 : certifiedPair (100,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c104 : certifiedPair (104,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c112 : certifiedPair (112,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c131 : certifiedPair (131,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c133 : certifiedPair (133,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c134 : certifiedPair (134,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c137 : certifiedPair (137,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c138 : certifiedPair (138,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c140 : certifiedPair (140,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c145 : certifiedPair (145,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c146 : certifiedPair (146,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c148 : certifiedPair (148,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c152 : certifiedPair (152,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c161 : certifiedPair (161,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c162 : certifiedPair (162,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c164 : certifiedPair (164,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c168 : certifiedPair (168,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c176 : certifiedPair (176,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c193 : certifiedPair (193,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c194 : certifiedPair (194,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c196 : certifiedPair (196,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c200 : certifiedPair (200,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c208 : certifiedPair (208,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c224 : certifiedPair (224,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c262 : certifiedPair (262,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c266 : certifiedPair (266,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c268 : certifiedPair (268,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c274 : certifiedPair (274,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c276 : certifiedPair (276,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c280 : certifiedPair (280,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c290 : certifiedPair (290,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c292 : certifiedPair (292,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c296 : certifiedPair (296,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c304 : certifiedPair (304,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c322 : certifiedPair (322,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c324 : certifiedPair (324,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c328 : certifiedPair (328,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c336 : certifiedPair (336,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c352 : certifiedPair (352,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c386 : certifiedPair (386,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c388 : certifiedPair (388,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c392 : certifiedPair (392,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c400 : certifiedPair (400,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c416 : certifiedPair (416,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c448 : certifiedPair (448,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c517 : certifiedPair (517,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c521 : certifiedPair (521,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c524 : certifiedPair (524,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c529 : certifiedPair (529,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c532 : certifiedPair (532,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c536 : certifiedPair (536,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c545 : certifiedPair (545,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c548 : certifiedPair (548,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c552 : certifiedPair (552,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c560 : certifiedPair (560,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c577 : certifiedPair (577,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c580 : certifiedPair (580,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c584 : certifiedPair (584,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c592 : certifiedPair (592,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c608 : certifiedPair (608,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c641 : certifiedPair (641,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c644 : certifiedPair (644,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c648 : certifiedPair (648,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c656 : certifiedPair (656,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c672 : certifiedPair (672,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c704 : certifiedPair (704,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1027 : certifiedPair (1027,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1033 : certifiedPair (1033,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1034 : certifiedPair (1034,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1041 : certifiedPair (1041,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1042 : certifiedPair (1042,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1048 : certifiedPair (1048,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1057 : certifiedPair (1057,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1058 : certifiedPair (1058,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1064 : certifiedPair (1064,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1072 : certifiedPair (1072,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1089 : certifiedPair (1089,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1090 : certifiedPair (1090,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1096 : certifiedPair (1096,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1104 : certifiedPair (1104,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1120 : certifiedPair (1120,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1153 : certifiedPair (1153,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1154 : certifiedPair (1154,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1160 : certifiedPair (1160,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1168 : certifiedPair (1168,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1184 : certifiedPair (1184,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1216 : certifiedPair (1216,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2051 : certifiedPair (2051,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2053 : certifiedPair (2053,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2054 : certifiedPair (2054,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2065 : certifiedPair (2065,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2066 : certifiedPair (2066,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2068 : certifiedPair (2068,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2081 : certifiedPair (2081,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2082 : certifiedPair (2082,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2084 : certifiedPair (2084,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2096 : certifiedPair (2096,2) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2113 : certifiedPair (2113,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2114 : certifiedPair (2114,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2116 : certifiedPair (2116,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2128 : certifiedPair (2128,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2144 : certifiedPair (2144,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2177 : certifiedPair (2177,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2178 : certifiedPair (2178,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2180 : certifiedPair (2180,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2192 : certifiedPair (2192,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2208 : certifiedPair (2208,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2240 : certifiedPair (2240,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4099 : certifiedPair (4099,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4101 : certifiedPair (4101,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4102 : certifiedPair (4102,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4105 : certifiedPair (4105,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4106 : certifiedPair (4106,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4108 : certifiedPair (4108,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4129 : certifiedPair (4129,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4130 : certifiedPair (4130,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4132 : certifiedPair (4132,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4136 : certifiedPair (4136,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4161 : certifiedPair (4161,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4162 : certifiedPair (4162,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4164 : certifiedPair (4164,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4168 : certifiedPair (4168,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4192 : certifiedPair (4192,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4225 : certifiedPair (4225,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4226 : certifiedPair (4226,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4228 : certifiedPair (4228,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4232 : certifiedPair (4232,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4256 : certifiedPair (4256,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4288 : certifiedPair (4288,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8195 : certifiedPair (8195,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8197 : certifiedPair (8197,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8198 : certifiedPair (8198,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8201 : certifiedPair (8201,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8202 : certifiedPair (8202,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8204 : certifiedPair (8204,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8209 : certifiedPair (8209,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8210 : certifiedPair (8210,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8212 : certifiedPair (8212,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8216 : certifiedPair (8216,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8257 : certifiedPair (8257,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8258 : certifiedPair (8258,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8260 : certifiedPair (8260,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8264 : certifiedPair (8264,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8272 : certifiedPair (8272,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8321 : certifiedPair (8321,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8322 : certifiedPair (8322,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8324 : certifiedPair (8324,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8328 : certifiedPair (8328,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8336 : certifiedPair (8336,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8384 : certifiedPair (8384,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16387 : certifiedPair (16387,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16389 : certifiedPair (16389,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16390 : certifiedPair (16390,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16393 : certifiedPair (16393,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16394 : certifiedPair (16394,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16396 : certifiedPair (16396,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16401 : certifiedPair (16401,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16402 : certifiedPair (16402,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16404 : certifiedPair (16404,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16408 : certifiedPair (16408,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16417 : certifiedPair (16417,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16418 : certifiedPair (16418,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16420 : certifiedPair (16420,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16424 : certifiedPair (16424,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16432 : certifiedPair (16432,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16513 : certifiedPair (16513,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16514 : certifiedPair (16514,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16516 : certifiedPair (16516,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16520 : certifiedPair (16520,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16528 : certifiedPair (16528,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16544 : certifiedPair (16544,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32771 : certifiedPair (32771,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32773 : certifiedPair (32773,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32774 : certifiedPair (32774,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32777 : certifiedPair (32777,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32778 : certifiedPair (32778,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32780 : certifiedPair (32780,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32785 : certifiedPair (32785,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32786 : certifiedPair (32786,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32788 : certifiedPair (32788,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32792 : certifiedPair (32792,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32801 : certifiedPair (32801,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32802 : certifiedPair (32802,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32804 : certifiedPair (32804,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32808 : certifiedPair (32808,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32816 : certifiedPair (32816,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32833 : certifiedPair (32833,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32834 : certifiedPair (32834,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32836 : certifiedPair (32836,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32840 : certifiedPair (32840,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32848 : certifiedPair (32848,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32864 : certifiedPair (32864,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c3 : certifiedPair (3,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c5 : certifiedPair (5,10) := checkPair (by decide +kernel) (goodCons c13 (goodCons c21 (goodCons c37 (goodCons c69 (goodCons c133 (goodCons c517 (goodCons c2053 (goodCons c8197 goodNil))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c6 : certifiedPair (6,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c9 : certifiedPair (9,10) := checkPair (by decide +kernel) (goodCons c11 (goodCons c13 (goodCons c41 goodNil)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c10 : certifiedPair (10,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c12 : certifiedPair (12,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c17 : certifiedPair (17,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c18 : certifiedPair (18,10) := checkPair (by decide +kernel) (goodCons c50 (goodCons c82 (goodCons c146 goodNil)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c20 : certifiedPair (20,10) := checkPair (by decide +kernel) (goodCons c21 (goodCons c28 (goodCons c52 (goodCons c84 (goodCons c276 (goodCons c532 (goodCons c8212 (goodCons c16404 (goodCons c32788 goodNil)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c24 : certifiedPair (24,9) := checkPair (by decide +kernel) (goodCons c25 goodNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c33 : certifiedPair (33,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c34 : certifiedPair (34,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c36 : certifiedPair (36,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c40 : certifiedPair (40,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c48 : certifiedPair (48,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c65 : certifiedPair (65,9) := checkPair (by decide +kernel) (goodCons c73 goodNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c66 : certifiedPair (66,10) := checkPair (by decide +kernel) (goodCons c67 (goodCons c74 (goodCons c98 goodNil)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c68 : certifiedPair (68,10) := checkPair (by decide +kernel) (goodCons c100 (goodCons c196 goodNil))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c72 : certifiedPair (72,9) := checkPair (by decide +kernel) (goodCons c74 goodNil)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c80 : certifiedPair (80,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c96 : certifiedPair (96,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c129 : certifiedPair (129,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c130 : certifiedPair (130,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c132 : certifiedPair (132,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c136 : certifiedPair (136,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c144 : certifiedPair (144,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c160 : certifiedPair (160,9) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c192 : certifiedPair (192,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c258 : certifiedPair (258,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c260 : certifiedPair (260,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c264 : certifiedPair (264,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c272 : certifiedPair (272,3) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c288 : certifiedPair (288,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c320 : certifiedPair (320,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c513 : certifiedPair (513,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c516 : certifiedPair (516,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c520 : certifiedPair (520,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c528 : certifiedPair (528,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c544 : certifiedPair (544,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c576 : certifiedPair (576,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1025 : certifiedPair (1025,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1026 : certifiedPair (1026,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1032 : certifiedPair (1032,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1040 : certifiedPair (1040,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1056 : certifiedPair (1056,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1088 : certifiedPair (1088,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2049 : certifiedPair (2049,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2050 : certifiedPair (2050,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2052 : certifiedPair (2052,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2064 : certifiedPair (2064,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2080 : certifiedPair (2080,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2112 : certifiedPair (2112,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4097 : certifiedPair (4097,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4098 : certifiedPair (4098,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4100 : certifiedPair (4100,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4104 : certifiedPair (4104,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4128 : certifiedPair (4128,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4160 : certifiedPair (4160,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8193 : certifiedPair (8193,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8194 : certifiedPair (8194,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8196 : certifiedPair (8196,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8200 : certifiedPair (8200,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8208 : certifiedPair (8208,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8256 : certifiedPair (8256,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16385 : certifiedPair (16385,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16386 : certifiedPair (16386,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16388 : certifiedPair (16388,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16392 : certifiedPair (16392,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16400 : certifiedPair (16400,7) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16416 : certifiedPair (16416,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32769 : certifiedPair (32769,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32770 : certifiedPair (32770,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32772 : certifiedPair (32772,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32776 : certifiedPair (32776,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32784 : certifiedPair (32784,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32800 : certifiedPair (32800,5) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32832 : certifiedPair (32832,4) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8 : certifiedPair (8,12) := checkPair (by decide +kernel) (goodCons c9 (goodCons c10 (goodCons c11 (goodCons c12 (goodCons c13 (goodCons c14 (goodCons c15 (goodCons c24 (goodCons c25 (goodCons c26 (goodCons c27 (goodCons c28 (goodCons c29 (goodCons c30 (goodCons c31 (goodCons c40 (goodCons c41 (goodCons c42 (goodCons c43 (goodCons c44 (goodCons c45 (goodCons c46 (goodCons c47 (goodCons c56 (goodCons c57 (goodCons c58 (goodCons c59 (goodCons c60 (goodCons c61 (goodCons c62 (goodCons c72 (goodCons c73 (goodCons c74 (goodCons c75 (goodCons c76 (goodCons c77 (goodCons c78 (goodCons c79 (goodCons c88 (goodCons c89 (goodCons c90 (goodCons c91 (goodCons c92 (goodCons c93 (goodCons c94 (goodCons c104 (goodCons c105 (goodCons c106 (goodCons c107 (goodCons c108 (goodCons c109 (goodCons c110 (goodCons c120 (goodCons c121 (goodCons c122 (goodCons c124 (goodCons c136 (goodCons c137 (goodCons c138 (goodCons c139 (goodCons c140 (goodCons c141 (goodCons c142 (goodCons c143 (goodCons c152 (goodCons c153 (goodCons c154 (goodCons c155 (goodCons c156 (goodCons c157 (goodCons c158 (goodCons c168 (goodCons c169 (goodCons c170 (goodCons c171 (goodCons c172 (goodCons c173 (goodCons c174 (goodCons c184 (goodCons c185 (goodCons c186 (goodCons c188 (goodCons c200 (goodCons c201 (goodCons c202 (goodCons c203 (goodCons c204 (goodCons c205 (goodCons c206 (goodCons c216 (goodCons c217 (goodCons c218 (goodCons c220 (goodCons c232 (goodCons c233 (goodCons c234 (goodCons c236 (goodCons c264 (goodCons c266 (goodCons c268 (goodCons c270 (goodCons c280 (goodCons c282 (goodCons c284 (goodCons c296 (goodCons c298 (goodCons c300 (goodCons c312 (goodCons c328 (goodCons c330 (goodCons c332 (goodCons c344 (goodCons c360 (goodCons c392 (goodCons c394 (goodCons c396 (goodCons c408 (goodCons c424 (goodCons c456 (goodCons c520 (goodCons c521 (goodCons c524 (goodCons c525 (goodCons c536 (goodCons c537 (goodCons c540 (goodCons c552 (goodCons c553 (goodCons c556 (goodCons c568 (goodCons c584 (goodCons c585 (goodCons c588 (goodCons c600 (goodCons c616 (goodCons c648 (goodCons c649 (goodCons c652 (goodCons c664 (goodCons c680 (goodCons c712 (goodCons c1032 (goodCons c1033 (goodCons c1034 (goodCons c1035 (goodCons c1048 (goodCons c1049 (goodCons c1050 (goodCons c1064 (goodCons c1065 (goodCons c1066 (goodCons c1080 (goodCons c1096 (goodCons c1097 (goodCons c1098 (goodCons c1112 (goodCons c1128 (goodCons c1160 (goodCons c1161 (goodCons c1162 (goodCons c1176 (goodCons c1192 (goodCons c1224 (goodCons c4104 (goodCons c4105 (goodCons c4106 (goodCons c4107 (goodCons c4108 (goodCons c4109 (goodCons c4110 (goodCons c4136 (goodCons c4137 (goodCons c4138 (goodCons c4140 (goodCons c4168 (goodCons c4169 (goodCons c4170 (goodCons c4172 (goodCons c4200 (goodCons c4232 (goodCons c4233 (goodCons c4234 (goodCons c4236 (goodCons c4264 (goodCons c4296 (goodCons c8200 (goodCons c8201 (goodCons c8202 (goodCons c8203 (goodCons c8204 (goodCons c8205 (goodCons c8206 (goodCons c8216 (goodCons c8217 (goodCons c8218 (goodCons c8220 (goodCons c8264 (goodCons c8265 (goodCons c8266 (goodCons c8268 (goodCons c8280 (goodCons c8328 (goodCons c8329 (goodCons c8330 (goodCons c8332 (goodCons c8344 (goodCons c8392 (goodCons c16392 (goodCons c16393 (goodCons c16394 (goodCons c16395 (goodCons c16396 (goodCons c16397 (goodCons c16398 (goodCons c16408 (goodCons c16409 (goodCons c16410 (goodCons c16412 (goodCons c16424 (goodCons c16425 (goodCons c16426 (goodCons c16428 (goodCons c16440 (goodCons c16520 (goodCons c16521 (goodCons c16522 (goodCons c16524 (goodCons c16536 (goodCons c16552 (goodCons c32776 (goodCons c32777 (goodCons c32778 (goodCons c32779 (goodCons c32780 (goodCons c32781 (goodCons c32782 (goodCons c32792 (goodCons c32793 (goodCons c32794 (goodCons c32796 (goodCons c32808 (goodCons c32809 (goodCons c32810 (goodCons c32812 (goodCons c32824 (goodCons c32840 (goodCons c32841 (goodCons c32842 (goodCons c32844 (goodCons c32856 (goodCons c32872 goodNil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16 : certifiedPair (16,12) := checkPair (by decide +kernel) (goodCons c17 (goodCons c18 (goodCons c19 (goodCons c20 (goodCons c21 (goodCons c22 (goodCons c23 (goodCons c24 (goodCons c25 (goodCons c26 (goodCons c27 (goodCons c28 (goodCons c29 (goodCons c30 (goodCons c31 (goodCons c48 (goodCons c49 (goodCons c50 (goodCons c51 (goodCons c52 (goodCons c53 (goodCons c54 (goodCons c55 (goodCons c56 (goodCons c57 (goodCons c58 (goodCons c59 (goodCons c60 (goodCons c61 (goodCons c62 (goodCons c80 (goodCons c81 (goodCons c82 (goodCons c83 (goodCons c84 (goodCons c85 (goodCons c86 (goodCons c87 (goodCons c88 (goodCons c89 (goodCons c90 (goodCons c91 (goodCons c92 (goodCons c93 (goodCons c94 (goodCons c112 (goodCons c113 (goodCons c114 (goodCons c115 (goodCons c116 (goodCons c117 (goodCons c118 (goodCons c120 (goodCons c121 (goodCons c122 (goodCons c124 (goodCons c144 (goodCons c145 (goodCons c146 (goodCons c147 (goodCons c148 (goodCons c149 (goodCons c150 (goodCons c151 (goodCons c152 (goodCons c153 (goodCons c154 (goodCons c155 (goodCons c156 (goodCons c157 (goodCons c158 (goodCons c176 (goodCons c177 (goodCons c178 (goodCons c179 (goodCons c180 (goodCons c181 (goodCons c182 (goodCons c184 (goodCons c185 (goodCons c186 (goodCons c188 (goodCons c208 (goodCons c209 (goodCons c210 (goodCons c211 (goodCons c212 (goodCons c213 (goodCons c214 (goodCons c216 (goodCons c217 (goodCons c218 (goodCons c220 (goodCons c240 (goodCons c242 (goodCons c244 (goodCons c272 (goodCons c274 (goodCons c276 (goodCons c278 (goodCons c280 (goodCons c282 (goodCons c284 (goodCons c304 (goodCons c306 (goodCons c308 (goodCons c312 (goodCons c336 (goodCons c338 (goodCons c340 (goodCons c344 (goodCons c368 (goodCons c400 (goodCons c402 (goodCons c404 (goodCons c408 (goodCons c432 (goodCons c464 (goodCons c528 (goodCons c529 (goodCons c532 (goodCons c533 (goodCons c536 (goodCons c537 (goodCons c540 (goodCons c560 (goodCons c561 (goodCons c564 (goodCons c568 (goodCons c592 (goodCons c593 (goodCons c596 (goodCons c600 (goodCons c624 (goodCons c656 (goodCons c657 (goodCons c660 (goodCons c664 (goodCons c688 (goodCons c720 (goodCons c1040 (goodCons c1041 (goodCons c1042 (goodCons c1043 (goodCons c1048 (goodCons c1049 (goodCons c1050 (goodCons c1072 (goodCons c1073 (goodCons c1074 (goodCons c1080 (goodCons c1104 (goodCons c1105 (goodCons c1106 (goodCons c1112 (goodCons c1136 (goodCons c1168 (goodCons c1169 (goodCons c1170 (goodCons c1176 (goodCons c1200 (goodCons c1232 (goodCons c2064 (goodCons c2065 (goodCons c2066 (goodCons c2067 (goodCons c2068 (goodCons c2069 (goodCons c2070 (goodCons c2096 (goodCons c2097 (goodCons c2098 (goodCons c2100 (goodCons c2128 (goodCons c2129 (goodCons c2130 (goodCons c2132 (goodCons c2160 (goodCons c2192 (goodCons c2193 (goodCons c2194 (goodCons c2196 (goodCons c2224 (goodCons c2256 (goodCons c8208 (goodCons c8209 (goodCons c8210 (goodCons c8211 (goodCons c8212 (goodCons c8213 (goodCons c8214 (goodCons c8216 (goodCons c8217 (goodCons c8218 (goodCons c8220 (goodCons c8272 (goodCons c8273 (goodCons c8274 (goodCons c8276 (goodCons c8280 (goodCons c8336 (goodCons c8337 (goodCons c8338 (goodCons c8340 (goodCons c8344 (goodCons c8400 (goodCons c16400 (goodCons c16401 (goodCons c16402 (goodCons c16403 (goodCons c16404 (goodCons c16405 (goodCons c16406 (goodCons c16408 (goodCons c16409 (goodCons c16410 (goodCons c16412 (goodCons c16432 (goodCons c16433 (goodCons c16434 (goodCons c16436 (goodCons c16440 (goodCons c16528 (goodCons c16529 (goodCons c16530 (goodCons c16532 (goodCons c16536 (goodCons c16560 (goodCons c32784 (goodCons c32785 (goodCons c32786 (goodCons c32787 (goodCons c32788 (goodCons c32789 (goodCons c32790 (goodCons c32792 (goodCons c32793 (goodCons c32794 (goodCons c32796 (goodCons c32816 (goodCons c32817 (goodCons c32818 (goodCons c32820 (goodCons c32824 (goodCons c32848 (goodCons c32849 (goodCons c32850 (goodCons c32852 (goodCons c32856 (goodCons c32880 goodNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32 : certifiedPair (32,12) := checkPair (by decide +kernel) (goodCons c33 (goodCons c34 (goodCons c35 (goodCons c36 (goodCons c37 (goodCons c38 (goodCons c40 (goodCons c41 (goodCons c42 (goodCons c44 (goodCons c48 (goodCons c49 (goodCons c50 (goodCons c52 (goodCons c56 (goodCons c96 (goodCons c97 (goodCons c98 (goodCons c100 (goodCons c104 (goodCons c112 (goodCons c160 (goodCons c161 (goodCons c162 (goodCons c164 (goodCons c168 (goodCons c176 (goodCons c224 (goodCons c288 (goodCons c290 (goodCons c292 (goodCons c296 (goodCons c304 (goodCons c352 (goodCons c416 (goodCons c544 (goodCons c545 (goodCons c548 (goodCons c552 (goodCons c560 (goodCons c608 (goodCons c672 (goodCons c1056 (goodCons c1057 (goodCons c1058 (goodCons c1064 (goodCons c1072 (goodCons c1120 (goodCons c1184 (goodCons c2080 (goodCons c2081 (goodCons c2082 (goodCons c2084 (goodCons c2096 (goodCons c2144 (goodCons c2208 (goodCons c4128 (goodCons c4129 (goodCons c4130 (goodCons c4132 (goodCons c4136 (goodCons c4192 (goodCons c4256 (goodCons c16416 (goodCons c16417 (goodCons c16418 (goodCons c16420 (goodCons c16424 (goodCons c16432 (goodCons c16544 (goodCons c32800 (goodCons c32801 (goodCons c32802 (goodCons c32804 (goodCons c32808 (goodCons c32816 (goodCons c32864 goodNil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c64 : certifiedPair (64,12) := checkPair (by decide +kernel) (goodCons c65 (goodCons c66 (goodCons c67 (goodCons c68 (goodCons c69 (goodCons c70 (goodCons c71 (goodCons c72 (goodCons c73 (goodCons c74 (goodCons c75 (goodCons c76 (goodCons c77 (goodCons c78 (goodCons c79 (goodCons c80 (goodCons c81 (goodCons c82 (goodCons c83 (goodCons c84 (goodCons c85 (goodCons c86 (goodCons c87 (goodCons c88 (goodCons c89 (goodCons c90 (goodCons c91 (goodCons c92 (goodCons c93 (goodCons c94 (goodCons c96 (goodCons c97 (goodCons c98 (goodCons c99 (goodCons c100 (goodCons c101 (goodCons c102 (goodCons c103 (goodCons c104 (goodCons c105 (goodCons c106 (goodCons c107 (goodCons c108 (goodCons c109 (goodCons c110 (goodCons c112 (goodCons c113 (goodCons c114 (goodCons c115 (goodCons c116 (goodCons c117 (goodCons c118 (goodCons c120 (goodCons c121 (goodCons c122 (goodCons c124 (goodCons c192 (goodCons c193 (goodCons c194 (goodCons c195 (goodCons c196 (goodCons c197 (goodCons c198 (goodCons c199 (goodCons c200 (goodCons c201 (goodCons c202 (goodCons c203 (goodCons c204 (goodCons c205 (goodCons c206 (goodCons c208 (goodCons c209 (goodCons c210 (goodCons c211 (goodCons c212 (goodCons c213 (goodCons c214 (goodCons c216 (goodCons c217 (goodCons c218 (goodCons c220 (goodCons c224 (goodCons c225 (goodCons c226 (goodCons c227 (goodCons c228 (goodCons c229 (goodCons c230 (goodCons c232 (goodCons c233 (goodCons c234 (goodCons c236 (goodCons c240 (goodCons c242 (goodCons c244 (goodCons c320 (goodCons c322 (goodCons c324 (goodCons c326 (goodCons c328 (goodCons c330 (goodCons c332 (goodCons c336 (goodCons c338 (goodCons c340 (goodCons c344 (goodCons c352 (goodCons c354 (goodCons c356 (goodCons c360 (goodCons c368 (goodCons c448 (goodCons c450 (goodCons c452 (goodCons c456 (goodCons c464 (goodCons c480 (goodCons c576 (goodCons c577 (goodCons c580 (goodCons c581 (goodCons c584 (goodCons c585 (goodCons c588 (goodCons c592 (goodCons c593 (goodCons c596 (goodCons c600 (goodCons c608 (goodCons c609 (goodCons c612 (goodCons c616 (goodCons c624 (goodCons c704 (goodCons c705 (goodCons c708 (goodCons c712 (goodCons c720 (goodCons c736 (goodCons c1088 (goodCons c1089 (goodCons c1090 (goodCons c1091 (goodCons c1096 (goodCons c1097 (goodCons c1098 (goodCons c1104 (goodCons c1105 (goodCons c1106 (goodCons c1112 (goodCons c1120 (goodCons c1121 (goodCons c1122 (goodCons c1128 (goodCons c1136 (goodCons c1216 (goodCons c1217 (goodCons c1218 (goodCons c1224 (goodCons c1232 (goodCons c1248 (goodCons c2112 (goodCons c2113 (goodCons c2114 (goodCons c2115 (goodCons c2116 (goodCons c2117 (goodCons c2118 (goodCons c2128 (goodCons c2129 (goodCons c2130 (goodCons c2132 (goodCons c2144 (goodCons c2145 (goodCons c2146 (goodCons c2148 (goodCons c2160 (goodCons c2240 (goodCons c2241 (goodCons c2242 (goodCons c2244 (goodCons c2256 (goodCons c2272 (goodCons c4160 (goodCons c4161 (goodCons c4162 (goodCons c4163 (goodCons c4164 (goodCons c4165 (goodCons c4166 (goodCons c4168 (goodCons c4169 (goodCons c4170 (goodCons c4172 (goodCons c4192 (goodCons c4193 (goodCons c4194 (goodCons c4196 (goodCons c4200 (goodCons c4288 (goodCons c4289 (goodCons c4290 (goodCons c4292 (goodCons c4296 (goodCons c4320 (goodCons c8256 (goodCons c8257 (goodCons c8258 (goodCons c8259 (goodCons c8260 (goodCons c8261 (goodCons c8262 (goodCons c8264 (goodCons c8265 (goodCons c8266 (goodCons c8268 (goodCons c8272 (goodCons c8273 (goodCons c8274 (goodCons c8276 (goodCons c8280 (goodCons c8384 (goodCons c8385 (goodCons c8386 (goodCons c8388 (goodCons c8392 (goodCons c8400 (goodCons c32832 (goodCons c32833 (goodCons c32834 (goodCons c32835 (goodCons c32836 (goodCons c32837 (goodCons c32838 (goodCons c32840 (goodCons c32841 (goodCons c32842 (goodCons c32844 (goodCons c32848 (goodCons c32849 (goodCons c32850 (goodCons c32852 (goodCons c32856 (goodCons c32864 (goodCons c32865 (goodCons c32866 (goodCons c32868 (goodCons c32872 (goodCons c32880 goodNil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c128 : certifiedPair (128,11) := checkPair (by decide +kernel) (goodCons c129 (goodCons c130 (goodCons c132 (goodCons c136 goodNil))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c256 : certifiedPair (256,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c512 : certifiedPair (512,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1024 : certifiedPair (1024,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c2048 : certifiedPair (2048,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c4096 : certifiedPair (4096,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c8192 : certifiedPair (8192,6) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c16384 : certifiedPair (16384,8) := checkPair (by decide +kernel) goodNil
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c32768 : certifiedPair (32768,6) := checkPair (by decide +kernel) goodNil
def qo1 : List (ℕ × ℕ) := [(3, 9), (5, 10), (7, 6), (9, 10), (11, 8), (13, 7), (17, 9), (19, 7), (21, 7), (25, 7), (33, 9), (35, 6), (37, 6), (41, 8), (49, 5), (65, 9), (67, 8), (69, 7), (73, 8), (81, 6), (97, 6), (129, 9), (131, 7), (133, 7), (137, 7), (145, 5), (161, 6), (193, 5), (513, 5), (517, 4), (521, 4), (529, 4), (545, 4), (577, 4), (641, 2), (1025, 5), (1027, 4), (1033, 4), (1041, 4), (1057, 4), (1089, 2), (1153, 4), (2049, 7), (2051, 6), (2053, 6), (2065, 4), (2081, 4), (2113, 6), (2177, 6), (4097, 4), (4099, 3), (4101, 3), (4105, 4), (4129, 3), (4161, 3), (4225, 3), (8193, 5), (8195, 4), (8197, 4), (8201, 3), (8209, 4), (8257, 3), (8321, 4), (16385, 7), (16387, 6), (16389, 4), (16393, 6), (16401, 6), (16417, 4), (16513, 4), (32769, 5), (32771, 3), (32773, 4), (32777, 4), (32785, 4), (32801, 4), (32833, 3)]
def m0 : List (ℕ × ℕ) := [(2^132,0)]
def m1 : List (ℕ × ℕ) := [(2^84,0)]
def m2 : List (ℕ × ℕ) := [(2^186,0)]
def m3 : List (ℕ × ℕ) := [(2^134,0)]
def m4 : List (ℕ × ℕ) := [(2^162,0)]
def m5 : List (ℕ × ℕ) := [(2^114,0)]
def m6 : List (ℕ × ℕ) := [(2^204,0)]
def m7 : List (ℕ × ℕ) := [(2^66,0)]
def m8 : List (ℕ × ℕ) := [(2^62,0)]
def m9 : List (ℕ × ℕ) := [(2^12,0)]
def m10 : List (ℕ × ℕ) := [(2^116,0)]
def m11 : List (ℕ × ℕ) := [(2^14,0)]
def m12 : List (ℕ × ℕ) := [(2^144,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fefff) 64) 0xfbfffffbfffeffaf) 64) 0xffebffffebeffffb) 64) 0xbffffbffffffafff,1)]
def m13 : List (ℕ × ℕ) := [(2^42,0),(2^92,0)]
def m14 : List (ℕ × ℕ) := [(2^90,0)]
def m15 : List (ℕ × ℕ) := [(2^114,0),(2^116,0)]
def m16 : List (ℕ × ℕ) := [(2^12,0),(2^62,0)]
def m17 : List (ℕ × ℕ) := [(2^14,0),(2^144,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fefff) 64) 0xfbfffffbfffeffaf) 64) 0xffebffffebeffffb) 64) 0xbffffbffffffafff,1)]
def m18 : List (ℕ × ℕ) := [(2^42,0),(2^90,0),(2^92,0)]
def m19 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fefff) 64) 0xfbfffffbfffeffaf) 64) 0xffebffffebeffffb) 64) 0xbffffbffffffafff,1)]
def m20 : List (ℕ × ℕ) := [(2^132,0),(2^14,0),(2^90,0)]
def m21 : List (ℕ × ℕ) := [(2^162,0),(2^84,0),(2^42,0)]
def m22 : List (ℕ × ℕ) := [(2^204,0),(2^186,0),(2^62,0),(2^116,0),(2^92,0)]
def m23 : List (ℕ × ℕ) := [(2^134,0),(2^66,0),(2^12,0),(2^114,0)]
def m24 : List (ℕ × ℕ) := [(2^144,0)]
def m25 : List (ℕ × ℕ) := [(2^162,0),(2^132,0),(2^204,0),(2^134,0),(2^186,0),(2^144,0),(2^12,0),(2^42,0),(2^14,0)]
def m26 : List (ℕ × ℕ) := [(2^62,0),(2^66,0),(2^84,0),(2^114,0),(2^116,0),(2^90,0),(2^92,0)]
def m27 : List (ℕ × ℕ) := [(2^62,0),(2^12,0),(2^66,0),(2^114,0),(2^132,0),(2^144,0),(2^14,0),(2^42,0),(2^116,0)]
def m28 : List (ℕ × ℕ) := [(2^84,0),(2^90,0),(2^134,0),(2^162,0),(2^204,0),(2^92,0),(2^186,0)]
def m29 : List (ℕ × ℕ) := [(FF,1)]
def qp1 : List (ℕ × ℕ) := [(3, 10), (5, 11), (7, 7), (9, 11), (11, 9), (13, 8), (17, 10), (19, 8), (21, 8), (25, 8), (33, 10), (35, 7), (37, 7), (41, 9), (49, 6), (65, 10), (67, 9), (69, 8), (73, 9), (75, 8), (81, 7), (97, 7), (129, 10), (131, 8), (133, 8), (137, 8), (145, 6), (161, 7), (193, 6), (513, 6), (517, 5), (521, 5), (529, 5), (545, 5), (577, 5), (641, 3), (1025, 6), (1027, 5), (1033, 5), (1041, 5), (1057, 5), (1089, 3), (1153, 5), (2049, 8), (2051, 7), (2053, 7), (2065, 5), (2081, 5), (2113, 7), (2177, 7), (4097, 5), (4099, 4), (4101, 4), (4105, 5), (4129, 4), (4161, 4), (4225, 4), (8193, 6), (8195, 5), (8197, 5), (8201, 4), (8209, 5), (8257, 4), (8321, 5), (16385, 8), (16387, 7), (16389, 5), (16393, 7), (16401, 7), (16417, 5), (16513, 5), (32769, 6), (32771, 4), (32773, 5), (32777, 5), (32785, 5), (32801, 5), (32833, 4)]
def m30 : List (ℕ × ℕ) := [(2^42,0)]
def m31 : List (ℕ × ℕ) := [(2^92,0)]
def qo2 : List (ℕ × ℕ) := [(3, 9), (6, 9), (10, 9), (11, 8), (18, 10), (34, 9), (66, 10), (67, 8), (74, 8), (98, 8), (130, 9), (258, 5), (1026, 7), (2050, 7), (4098, 5), (8194, 5), (16386, 7), (32770, 4)]
def m32 : List (ℕ × ℕ) := [(2^124,0)]
def m33 : List (ℕ × ℕ) := [(2^74,0)]
def m34 : List (ℕ × ℕ) := [(2^152,0)]
def m35 : List (ℕ × ℕ) := [(2^126,0)]
def m36 : List (ℕ × ℕ) := [(2^172,0)]
def m37 : List (ℕ × ℕ) := [(2^106,0)]
def m38 : List (ℕ × ℕ) := [(2^184,0)]
def m39 : List (ℕ × ℕ) := [(2^174,0)]
def m40 : List (ℕ × ℕ) := [(2^72,0)]
def m41 : List (ℕ × ℕ) := [(2^146,0)]
def m42 : List (ℕ × ℕ) := [(2^206,0)]
def m43 : List (ℕ × ℕ) := [(2^158,0)]
def m44 : List (ℕ × ℕ) := [(2^46,0)]
def m45 : List (ℕ × ℕ) := [(2^94,0),(2^64,0)]
def m46 : List (ℕ × ℕ) := [(2^90,0),(2^12,0),(2^112,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fbfff) 64) 0xfaffafffbefbffff) 64) 0xaffefbffabfffafe) 64) 0xffffbfffffffefff,1)]
def m47 : List (ℕ × ℕ) := [(2^92,0),(2^12,0)]
def m48 : List (ℕ × ℕ) := [(2^152,0),(2^94,0)]
def m49 : List (ℕ × ℕ) := [(2^146,0),(2^72,0)]
def m50 : List (ℕ × ℕ) := [(2^158,0),(2^206,0)]
def m51 : List (ℕ × ℕ) := [(2^184,0),(2^46,0),(2^112,0)]
def m52 : List (ℕ × ℕ) := [(2^186,0),(2^74,0)]
def m53 : List (ℕ × ℕ) := [(2^174,0),(2^106,0)]
def m54 : List (ℕ × ℕ) := [(2^172,0),(2^90,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fbfff) 64) 0xfaffafffbefbffff) 64) 0xaffefbffabfffafe) 64) 0xffffbfffffffefff,1),(2^64,0)]
def m55 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fbfff) 64) 0xfaffafffbefbffff) 64) 0xaffefbffabfffafe) 64) 0xffffbfffffffefff,1)]
def m56 : List (ℕ × ℕ) := [(2^126,0),(2^158,0),(2^106,0)]
def m57 : List (ℕ × ℕ) := [(2^186,0),(2^92,0),(2^124,0),(2^172,0)]
def m58 : List (ℕ × ℕ) := [(2^174,0),(2^152,0),(2^146,0),(2^74,0),(2^184,0),(2^206,0)]
def m59 : List (ℕ × ℕ) := [(2^46,0),(2^94,0),(2^72,0),(2^112,0),(2^12,0),(2^90,0),(2^64,0)]
def m60 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fbfff) 64) 0xfaffafffbefbffff) 64) 0xaffefbffabfffafe) 64) 0xffffbfffffffefff,1),(2^12,0),(2^94,0),(2^126,0)]
def m61 : List (ℕ × ℕ) := [(2^92,0),(2^106,0),(2^46,0),(2^112,0),(2^124,0),(2^64,0),(2^146,0),(2^206,0),(2^90,0)]
def m62 : List (ℕ × ℕ) := [(2^152,0),(2^74,0),(2^158,0),(2^172,0),(2^174,0),(2^72,0),(2^184,0),(2^186,0)]
def m63 : List (ℕ × ℕ) := [(2^12,0),(2^46,0),(2^94,0),(2^90,0),(2^92,0),(2^64,0),(2^72,0),(2^74,0),(2^112,0)]
def m64 : List (ℕ × ℕ) := [(2^124,0),(2^106,0),(2^126,0),(2^146,0),(2^172,0),(2^152,0),(2^158,0),(2^184,0),(2^174,0)]
def m65 : List (ℕ × ℕ) := [(2^186,0),(2^206,0)]
def qp2 : List (ℕ × ℕ) := [(3, 10), (6, 10), (7, 7), (10, 10), (11, 9), (14, 7), (18, 11), (19, 8), (22, 8), (26, 8), (34, 10), (35, 7), (38, 7), (42, 7), (50, 8), (66, 11), (67, 9), (70, 8), (74, 9), (75, 8), (82, 8), (98, 9), (130, 10), (131, 8), (134, 7), (138, 7), (146, 8), (162, 8), (194, 8), (258, 6), (262, 4), (266, 5), (274, 4), (290, 5), (322, 5), (386, 5), (1026, 8), (1027, 5), (1034, 5), (1042, 7), (1058, 7), (1090, 5), (1154, 7), (2050, 8), (2051, 7), (2054, 5), (2066, 5), (2082, 5), (2114, 7), (2178, 7), (4098, 6), (4099, 4), (4102, 5), (4106, 4), (4130, 5), (4162, 5), (4226, 5), (8194, 6), (8195, 5), (8198, 5), (8202, 4), (8210, 5), (8258, 4), (8322, 5), (16386, 8), (16387, 7), (16390, 5), (16394, 7), (16402, 7), (16418, 5), (16514, 5), (32770, 5), (32771, 4), (32774, 4), (32778, 4), (32786, 4), (32802, 4), (32834, 5)]
def m66 : List (ℕ × ℕ) := [(2^94,0)]
def m67 : List (ℕ × ℕ) := [(2^64,0)]
def m68 : List (ℕ × ℕ) := [(2^112,0)]
def qo4 : List (ℕ × ℕ) := [(5, 10), (6, 9), (12, 9), (20, 10), (36, 9), (68, 10), (132, 9), (260, 5), (516, 7), (2052, 7), (4100, 5), (8196, 5), (16388, 5), (32772, 5)]
def m69 : List (ℕ × ℕ) := [(2^10,0)]
def m70 : List (ℕ × ℕ) := [(2^26,0)]
def m71 : List (ℕ × ℕ) := [(2^30,0)]
def m72 : List (ℕ × ℕ) := [(2^36,0)]
def m73 : List (ℕ × ℕ) := [(2^52,0)]
def m74 : List (ℕ × ℕ) := [(2^130,0)]
def m75 : List (ℕ × ℕ) := [(2^188,0)]
def m76 : List (ℕ × ℕ) := [(2^76,0)]
def m77 : List (ℕ × ℕ) := [(2^140,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fabff) 64) 0xefffffbfffffefeb) 64) 0xfffbffffefffebfb) 64) 0xffafffefabfffbff,1)]
def m78 : List (ℕ × ℕ) := [(2^202,0)]
def m79 : List (ℕ × ℕ) := [(2^166,0)]
def m80 : List (ℕ × ℕ) := [(2^54,0)]
def m81 : List (ℕ × ℕ) := [(2^28,0)]
def m82 : List (ℕ × ℕ) := [(2^10,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fabff) 64) 0xefffffbfffffefeb) 64) 0xfffbffffefffebfb) 64) 0xffafffefabfffbff,1)]
def m83 : List (ℕ × ℕ) := [(2^204,0),(2^166,0)]
def m84 : List (ℕ × ℕ) := [(2^188,0),(2^114,0)]
def m85 : List (ℕ × ℕ) := [(2^74,0),(2^36,0)]
def m86 : List (ℕ × ℕ) := [(2^92,0),(2^52,0),(2^54,0)]
def m87 : List (ℕ × ℕ) := [(2^28,0),(2^130,0),(2^132,0)]
def m88 : List (ℕ × ℕ) := [(2^202,0),(2^206,0),(2^66,0)]
def m89 : List (ℕ × ℕ) := [(2^76,0),(2^140,0)]
def m90 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fabff) 64) 0xefffffbfffffefeb) 64) 0xfffbffffefffebfb) 64) 0xffafffefabfffbff,1),(2^92,0)]
def m91 : List (ℕ × ℕ) := [(2^30,0),(2^74,0),(2^52,0),(2^188,0)]
def m92 : List (ℕ × ℕ) := [(2^76,0),(2^10,0),(2^26,0),(2^204,0),(2^140,0)]
def m93 : List (ℕ × ℕ) := [(2^130,0),(2^66,0),(2^114,0),(2^54,0),(2^36,0),(2^206,0),(2^28,0),(2^166,0),(2^202,0)]
def m94 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fabff) 64) 0xefffffbfffffefeb) 64) 0xfffbffffefffebfb) 64) 0xffafffefabfffbff,1)]
def m95 : List (ℕ × ℕ) := [(2^10,0),(2^188,0),(2^26,0),(2^28,0),(2^92,0),(2^114,0),(2^76,0),(2^130,0),(2^202,0)]
def m96 : List (ℕ × ℕ) := [(2^206,0),(2^52,0),(2^140,0),(2^204,0),(2^30,0),(2^54,0),(2^74,0),(2^166,0),(2^36,0)]
def m97 : List (ℕ × ℕ) := [(2^66,0),(2^132,0)]
def m98 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3fabff) 64) 0xefffffbfffffefeb) 64) 0xfffbffffefffebfb) 64) 0xffafffefabfffbff,1),(2^10,0)]
def m99 : List (ℕ × ℕ) := [(2^26,0),(2^30,0),(2^54,0),(2^28,0),(2^52,0),(2^130,0),(2^114,0),(2^36,0),(2^74,0)]
def m100 : List (ℕ × ℕ) := [(2^132,0),(2^66,0),(2^76,0),(2^92,0),(2^166,0),(2^140,0),(2^204,0),(2^188,0),(2^206,0)]
def qp4 : List (ℕ × ℕ) := [(5, 11), (6, 10), (7, 7), (12, 10), (13, 8), (14, 7), (20, 11), (21, 8), (22, 8), (28, 7), (36, 10), (37, 7), (38, 7), (44, 7), (52, 8), (68, 11), (69, 8), (70, 8), (76, 8), (84, 8), (100, 8), (132, 10), (133, 8), (134, 7), (140, 7), (148, 7), (164, 9), (196, 8), (260, 6), (262, 4), (268, 5), (276, 4), (292, 5), (324, 5), (388, 5), (516, 8), (517, 5), (524, 5), (532, 7), (548, 7), (580, 7), (644, 5), (2052, 8), (2053, 7), (2054, 5), (2068, 5), (2084, 5), (2116, 7), (2180, 7), (4100, 6), (4101, 4), (4102, 5), (4108, 4), (4132, 5), (4164, 5), (4228, 5), (8196, 6), (8197, 5), (8198, 5), (8204, 4), (8212, 5), (8260, 4), (8324, 5), (16388, 6), (16389, 5), (16390, 5), (16396, 5), (16404, 5), (16420, 4), (16516, 4), (32772, 6), (32773, 5), (32774, 4), (32780, 5), (32788, 5), (32804, 5), (32836, 4)]
def m101 : List (ℕ × ℕ) := [(2^140,0)]
def qo16 : List (ℕ × ℕ) := [(17, 9), (18, 10), (19, 7), (20, 10), (21, 7), (22, 7), (24, 9), (25, 7), (26, 7), (28, 6), (48, 8), (49, 5), (50, 7), (52, 7), (56, 5), (80, 9), (81, 6), (82, 7), (84, 7), (88, 6), (112, 5), (144, 8), (145, 5), (146, 7), (148, 6), (152, 5), (176, 5), (208, 5), (272, 3), (274, 3), (276, 3), (280, 2), (304, 2), (336, 2), (400, 2), (528, 7), (529, 4), (532, 6), (536, 4), (560, 6), (592, 6), (656, 3), (1040, 7), (1041, 4), (1042, 6), (1048, 4), (1072, 6), (1104, 3), (1168, 6), (2064, 5), (2065, 4), (2066, 4), (2068, 4), (2096, 2), (2128, 4), (2192, 4), (8208, 5), (8209, 4), (8210, 4), (8212, 4), (8216, 3), (8272, 3), (8336, 4), (16400, 7), (16401, 6), (16402, 6), (16404, 4), (16408, 6), (16432, 4), (16528, 4), (32784, 5), (32785, 4), (32786, 3), (32788, 4), (32792, 4), (32816, 4), (32848, 3)]
def m102 : List (ℕ × ℕ) := [(2^6,0)]
def m103 : List (ℕ × ℕ) := [(2^24,0)]
def m104 : List (ℕ × ℕ) := [(2^170,0)]
def m105 : List (ℕ × ℕ) := [(2^68,0)]
def m106 : List (ℕ × ℕ) := [(2^16,0)]
def m107 : List (ℕ × ℕ) := [(2^50,0)]
def m108 : List (ℕ × ℕ) := [(2^56,0)]
def m109 : List (ℕ × ℕ) := [(2^4,0)]
def m110 : List (ℕ × ℕ) := [(2^20,0)]
def m111 : List (ℕ × ℕ) := [(2^182,0)]
def m112 : List (ℕ × ℕ) := [(2^122,0)]
def m113 : List (ℕ × ℕ) := [(2^178,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3effff) 64) 0xfebbfbffbfffffef) 64) 0xfbffffffffffefef) 64) 0xbefbfbffbeeebfaf,1)]
def m114 : List (ℕ × ℕ) := [(2^158,0),(2^208,0)]
def m115 : List (ℕ × ℕ) := [(2^42,0),(2^14,0)]
def m116 : List (ℕ × ℕ) := [(2^16,0),(2^132,0)]
def m117 : List (ℕ × ℕ) := [(2^50,0),(2^20,0)]
def m118 : List (ℕ × ℕ) := [(2^56,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3effff) 64) 0xfebbfbffbfffffef) 64) 0xfbffffffffffefef) 64) 0xbefbfbffbeeebfaf,1)]
def m119 : List (ℕ × ℕ) := [(2^122,0),(2^184,0),(2^178,0)]
def m120 : List (ℕ × ℕ) := [(2^182,0),(2^208,0),(2^158,0)]
def m121 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3effff) 64) 0xfebbfbffbfffffef) 64) 0xfbffffffffffefef) 64) 0xbefbfbffbeeebfaf,1)]
def m122 : List (ℕ × ℕ) := [(2^76,0),(2^42,0),(2^182,0)]
def m123 : List (ℕ × ℕ) := [(2^68,0),(2^16,0)]
def m124 : List (ℕ × ℕ) := [(2^6,0),(2^30,0),(2^178,0)]
def m125 : List (ℕ × ℕ) := [(2^170,0),(2^24,0),(2^132,0)]
def m126 : List (ℕ × ℕ) := [(2^62,0),(2^4,0),(2^50,0),(2^184,0)]
def m127 : List (ℕ × ℕ) := [(2^56,0),(2^20,0),(2^122,0),(2^158,0),(2^14,0),(2^208,0)]
def m128 : List (ℕ × ℕ) := [(2^6,0),(2^170,0),(2^24,0),(2^68,0),(2^4,0),(2^42,0),(2^178,0),(2^76,0),(2^14,0)]
def m129 : List (ℕ × ℕ) := [(2^62,0),(2^30,0),(2^50,0),(2^56,0),(2^16,0),(2^122,0),(2^20,0),(2^208,0),(2^182,0)]
def m130 : List (ℕ × ℕ) := [(2^132,0),(2^158,0),(2^184,0)]
def m131 : List (ℕ × ℕ) := [(2^4,0),(2^6,0),(2^50,0),(2^14,0),(2^42,0),(2^56,0),(2^158,0),(2^170,0),(2^178,0)]
def m132 : List (ℕ × ℕ) := [(2^208,0),(2^16,0),(2^24,0),(2^132,0),(2^184,0),(2^20,0),(2^30,0),(2^62,0),(2^76,0)]
def m133 : List (ℕ × ℕ) := [(2^122,0),(2^182,0),(2^68,0)]
def qo0 : List (ℕ × ℕ) := [(1, 13), (2, 13), (3, 9), (4, 13), (5, 10), (6, 9), (8, 12), (9, 10), (10, 9), (12, 9), (16, 13), (17, 9), (18, 10), (20, 10), (24, 9), (32, 12), (33, 9), (34, 9), (36, 9), (40, 9), (64, 12), (65, 9), (66, 10), (68, 10), (72, 9), (80, 9), (96, 9), (128, 11), (129, 9), (130, 9), (132, 9), (160, 9), (256, 6), (512, 8), (1024, 8), (2048, 8), (4096, 6), (8192, 6), (16384, 8), (32768, 6)]
def m136 : List (ℕ × ℕ) := [(2^84,0),(2^72,0),(2^140,0),(2^196,0)]
def m137 : List (ℕ × ℕ) := [(2^152,0),(2^28,0),(2^62,0),(2^6,0),(2^18,0),(2^88,0),(2^174,0),(2^98,0),(2^176,0)]
def m138 : List (ℕ × ℕ) := [(2^22,0),(2^94,0),(2^82,0),(2^156,0),(2^186,0),(2^130,0),(2^108,0),(2^38,0),(2^184,0)]
def m139 : List (ℕ × ℕ) := [(2^200,0),(2^210,0),(2^118,0),(2^190,0),(2^212,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2bfeef) 64) 0xbafebfffeeffeffb) 64) 0xffbfeffbbeebfeff) 64) 0xbfffffbfefbbffbf,1)]
def m140 : List (ℕ × ℕ) := [(2^84,0),(2^72,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2bfeef) 64) 0xbafebfffeeffeffb) 64) 0xffbfeffbbeebfeff) 64) 0xbfffffbfefbbffbf,1),(2^156,0),(2^174,0),(2^184,0)]
def m141 : List (ℕ × ℕ) := [(2^140,0),(2^152,0),(2^28,0)]
def m142 : List (ℕ × ℕ) := [(2^196,0),(2^176,0),(2^22,0),(2^88,0),(2^186,0),(2^190,0),(2^212,0),(2^200,0),(2^38,0)]
def m143 : List (ℕ × ℕ) := [(2^62,0),(2^94,0),(2^210,0),(2^98,0),(2^82,0),(2^108,0),(2^6,0),(2^118,0),(2^18,0)]
def m144 : List (ℕ × ℕ) := [(2^84,0),(2^28,0)]
def m145 : List (ℕ × ℕ) := [(2^140,0),(2^72,0),(2^82,0)]
def m146 : List (ℕ × ℕ) := [(2^152,0),(2^196,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2bfeef) 64) 0xbafebfffeeffeffb) 64) 0xffbfeffbbeebfeff) 64) 0xbfffffbfefbbffbf,1),(2^22,0),(2^108,0),(2^38,0)]
def m147 : List (ℕ × ℕ) := [(2^98,0),(2^176,0),(2^212,0),(2^118,0),(2^18,0),(2^62,0),(2^190,0),(2^6,0),(2^88,0)]
def m148 : List (ℕ × ℕ) := [(2^200,0),(2^94,0),(2^210,0),(2^130,0),(2^184,0),(2^156,0),(2^174,0),(2^186,0)]
def m149 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2bfeef) 64) 0xbafebfffeeffeffb) 64) 0xffbfeffbbeebfeff) 64) 0xbfffffbfefbbffbf,1),(2^140,0),(2^212,0),(2^6,0)]
def m150 : List (ℕ × ℕ) := [(2^84,0),(2^72,0),(2^152,0),(2^210,0),(2^18,0),(2^200,0),(2^62,0),(2^88,0),(2^38,0)]
def m151 : List (ℕ × ℕ) := [(2^196,0),(2^28,0),(2^22,0),(2^130,0),(2^82,0),(2^94,0),(2^98,0),(2^108,0),(2^156,0)]
def m152 : List (ℕ × ℕ) := [(2^118,0),(2^174,0),(2^176,0),(2^190,0),(2^184,0),(2^186,0)]
def m153 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2bfeef) 64) 0xbafebfffeeffeffb) 64) 0xffbfeffbbeebfeff) 64) 0xbfffffbfefbbffbf,1),(2^140,0),(2^156,0),(2^152,0),(2^84,0),(2^108,0)]
def m154 : List (ℕ × ℕ) := [(2^190,0),(2^174,0),(2^186,0),(2^184,0),(2^212,0),(2^82,0),(2^88,0),(2^98,0),(2^176,0)]
def m155 : List (ℕ × ℕ) := [(2^196,0),(2^72,0),(2^6,0),(2^94,0),(2^200,0),(2^118,0),(2^130,0),(2^210,0),(2^22,0)]
def m156 : List (ℕ × ℕ) := [(2^18,0),(2^62,0),(2^28,0),(2^38,0)]
def m157 : List (ℕ × ℕ) := [(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2bfeef) 64) 0xbafebfffeeffeffb) 64) 0xffbfeffbbeebfeff) 64) 0xbfffffbfefbbffbf,1)]
def m158 : List (ℕ × ℕ) := [(2^196,0),(2^152,0),(2^184,0),(2^174,0),(2^200,0),(2^72,0),(2^176,0),(2^190,0),(2^88,0)]
def m159 : List (ℕ × ℕ) := [(2^186,0),(2^156,0),(2^18,0),(2^22,0),(2^62,0),(2^98,0),(2^118,0),(2^140,0),(2^6,0)]
def m160 : List (ℕ × ℕ) := [(2^38,0),(2^28,0),(2^82,0),(2^210,0),(2^94,0),(2^212,0),(2^130,0),(2^84,0),(2^108,0)]
def qt : List (ℕ × ℕ) := [(1, 14), (2, 14), (3, 10), (4, 14), (5, 11), (6, 10), (8, 13), (9, 11), (10, 10), (12, 10), (16, 13), (17, 10), (18, 11), (20, 11), (24, 10), (32, 13), (33, 10), (34, 10), (36, 10), (40, 10), (48, 9), (64, 13), (65, 10), (66, 11), (68, 11), (72, 10), (80, 10), (96, 10), (128, 12), (129, 10), (130, 10), (132, 10), (136, 9), (144, 9), (160, 10), (192, 9), (256, 7), (512, 9), (1024, 9), (2048, 9), (4096, 7), (8192, 7), (16384, 9), (32768, 7)]
def u0 : List (ℕ × ℕ) := [(2^28,0)]
def u1 : List (ℕ × ℕ) := [(2^62,0)]
def u2 : List (ℕ × ℕ) := [(2^72,0)]
def u3 : List (ℕ × ℕ) := [(2^84,0)]
def u4 : List (ℕ × ℕ) := [(2^130,0)]
def u5 : List (ℕ × ℕ) := [(2^140,0)]
def u6 : List (ℕ × ℕ) := [(2^152,0)]
def u7 : List (ℕ × ℕ) := [(2^174,0)]
def u8 : List (ℕ × ℕ) := [(2^186,0)]
def u9 : List (ℕ × ℕ) := [(2^196,0)]
def u10 : List (ℕ × ℕ) := [(2^6,0),(2^18,0),(2^22,0),(2^38,0),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2bfeef) 64) 0xbafebfffeeffeffb) 64) 0xffbfeffbbeebfeff) 64) 0xbfffffbfefbbffbf,1),(2^82,0),(2^88,0)]
def u11 : List (ℕ × ℕ) := [(2^94,0),(2^98,0),(2^108,0),(2^118,0),(2^156,0),(2^176,0),(2^184,0)]
def u12 : List (ℕ × ℕ) := [(2^190,0),(2^200,0),(2^212,0),(2^210,0)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ro1 (ok : ∀ e ∈ qo1, Imp [] e.1 e.2) (n0 : packPass qo1 1 12 0 m0 = true) (n1 : packPass qo1 1 12 0 m1 = true) (n2 : packPass qo1 1 12 0 m2 = true) (n3 : packPass qo1 1 12 0 m3 = true) (n4 : packPass qo1 1 12 0 m4 = true) (n5 : packPass qo1 1 12 0 m5 = true) (n6 : packPass qo1 1 12 0 m6 = true) (n7 : packPass qo1 1 12 0 m7 = true) (n8 : packPass qo1 1 12 0 m8 = true) (n9 : packPass qo1 1 12 0 m9 = true) (n10 : packPass qo1 1 12 0 m10 = true) (n11 : packPass qo1 1 12 0 m11 = true) (n12 : packPass qo1 1 12 0 m12 = true) (n13 : packPass qo1 1 12 0 m13 = true) (n14 : packPass qo1 1 12 0 m14 = true) (n15 : packPass qo1 1 12 1 m0 = true) (n16 : packPass qo1 1 12 1 m1 = true) (n17 : packPass qo1 1 12 1 m6 = true) (n18 : packPass qo1 1 12 1 m4 = true) (n19 : packPass qo1 1 12 1 m2 = true) (n20 : packPass qo1 1 12 1 m7 = true) (n21 : packPass qo1 1 12 1 m3 = true) (n22 : packPass qo1 1 12 1 m15 = true) (n23 : packPass qo1 1 12 1 m16 = true) (n24 : packPass qo1 1 12 1 m17 = true) (n25 : packPass qo1 1 12 1 m18 = true) (n26 : packPass qo1 1 12 2 m19 = true) (n27 : packPass qo1 1 12 2 m20 = true) (n28 : packPass qo1 1 12 2 m21 = true) (n29 : packPass qo1 1 12 2 m22 = true) (n30 : packPass qo1 1 12 2 m23 = true) (n31 : packPass qo1 1 12 2 m24 = true) (n32 : packPass qo1 1 12 3 m19 = true) (n33 : packPass qo1 1 12 3 m25 = true) (n34 : packPass qo1 1 12 3 m26 = true) (n35 : packPass qo1 1 12 4 m19 = true) (n36 : packPass qo1 1 12 4 m27 = true) (n37 : packPass qo1 1 12 4 m28 = true) (n38 : packPass qo1 1 12 5 m29 = true) (n39 : packPass qo1 1 12 6 m29 = true) (n40 : packPass qo1 1 12 7 m29 = true) (n41 : packPass qo1 1 12 8 m29 = true) (n42 : packPass qo1 1 12 9 m29 = true) (n43 : packPass qo1 1 12 10 m29 = true) (n44 : packPass qo1 1 12 11 m29 = true) (n45 : packPass qo1 1 12 12 m29 = true) : Imp [] 1 13 := by
  apply imp_of (Q := qo1) (Or.inl rfl) (by decide +kernel) (by decide) ok
  right
  intro t ht
  interval_cases t
  · exact packFinish (U := (List.append m0 (List.append m1 (List.append m2 (List.append m3 (List.append m4 (List.append m5 (List.append m6 (List.append m7 (List.append m8 (List.append m9 (List.append m10 (List.append m11 (List.append m12 (List.append m13 m14))))))))))))))) (by decide +kernel) (packJoin n0 (packJoin n1 (packJoin n2 (packJoin n3 (packJoin n4 (packJoin n5 (packJoin n6 (packJoin n7 (packJoin n8 (packJoin n9 (packJoin n10 (packJoin n11 (packJoin n12 (packJoin n13 n14))))))))))))))
  · exact packFinish (U := (List.append m0 (List.append m1 (List.append m6 (List.append m4 (List.append m2 (List.append m7 (List.append m3 (List.append m15 (List.append m16 (List.append m17 m18))))))))))) (by decide +kernel) (packJoin n15 (packJoin n16 (packJoin n17 (packJoin n18 (packJoin n19 (packJoin n20 (packJoin n21 (packJoin n22 (packJoin n23 (packJoin n24 n25))))))))))
  · exact packFinish (U := (List.append m19 (List.append m20 (List.append m21 (List.append m22 (List.append m23 m24)))))) (by decide +kernel) (packJoin n26 (packJoin n27 (packJoin n28 (packJoin n29 (packJoin n30 n31)))))
  · exact packFinish (U := (List.append m19 (List.append m25 m26))) (by decide +kernel) (packJoin n32 (packJoin n33 n34))
  · exact packFinish (U := (List.append m19 (List.append m27 m28))) (by decide +kernel) (packJoin n35 (packJoin n36 n37))
  · exact packFinish (U := m29) (by decide +kernel) n38
  · exact packFinish (U := m29) (by decide +kernel) n39
  · exact packFinish (U := m29) (by decide +kernel) n40
  · exact packFinish (U := m29) (by decide +kernel) n41
  · exact packFinish (U := m29) (by decide +kernel) n42
  · exact packFinish (U := m29) (by decide +kernel) n43
  · exact packFinish (U := m29) (by decide +kernel) n44
  · exact packFinish (U := m29) (by decide +kernel) n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rp1 (prev : Imp [] 1 13) (ok : ∀ e ∈ qp1, ImpB [] e.1 e.2 1) (n46 : packPass qp1 1 13 1 m0 = true) (n47 : packPass qp1 1 13 1 m2 = true) (n48 : packPass qp1 1 13 1 m6 = true) (n49 : packPass qp1 1 13 1 m4 = true) (n50 : packPass qp1 1 13 1 m1 = true) (n51 : packPass qp1 1 13 1 m3 = true) (n52 : packPass qp1 1 13 1 m7 = true) (n53 : packPass qp1 1 13 1 m5 = true) (n54 : packPass qp1 1 13 1 m9 = true) (n55 : packPass qp1 1 13 1 m8 = true) (n56 : packPass qp1 1 13 1 m11 = true) (n57 : packPass qp1 1 13 1 m10 = true) (n58 : packPass qp1 1 13 1 m24 = true) (n59 : packPass qp1 1 13 1 m30 = true) (n60 : packPass qp1 1 13 1 m14 = true) (n61 : packPass qp1 1 13 1 m19 = true) (n62 : packPass qp1 1 13 1 m31 = true) : ImpB [] 1 14 1 := by
  exact paidCase prev (Q := qp1) (by decide +kernel) (by decide) ok (packFinish (U := (List.append m0 (List.append m2 (List.append m6 (List.append m4 (List.append m1 (List.append m3 (List.append m7 (List.append m5 (List.append m9 (List.append m8 (List.append m11 (List.append m10 (List.append m24 (List.append m30 (List.append m14 (List.append m19 m31))))))))))))))))) (by decide +kernel) (packJoin n46 (packJoin n47 (packJoin n48 (packJoin n49 (packJoin n50 (packJoin n51 (packJoin n52 (packJoin n53 (packJoin n54 (packJoin n55 (packJoin n56 (packJoin n57 (packJoin n58 (packJoin n59 (packJoin n60 (packJoin n61 n62)))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ro2 (ok : ∀ e ∈ qo2, Imp [] e.1 e.2) (n63 : packPass qo2 2 12 0 m31 = true) (n64 : packPass qo2 2 12 0 m32 = true) (n65 : packPass qo2 2 12 0 m33 = true) (n66 : packPass qo2 2 12 0 m34 = true) (n67 : packPass qo2 2 12 0 m35 = true) (n68 : packPass qo2 2 12 0 m2 = true) (n69 : packPass qo2 2 12 0 m36 = true) (n70 : packPass qo2 2 12 0 m37 = true) (n71 : packPass qo2 2 12 0 m38 = true) (n72 : packPass qo2 2 12 0 m39 = true) (n73 : packPass qo2 2 12 0 m40 = true) (n74 : packPass qo2 2 12 0 m41 = true) (n75 : packPass qo2 2 12 0 m42 = true) (n76 : packPass qo2 2 12 0 m43 = true) (n77 : packPass qo2 2 12 0 m44 = true) (n78 : packPass qo2 2 12 0 m45 = true) (n79 : packPass qo2 2 12 0 m46 = true) (n80 : packPass qo2 2 12 1 m32 = true) (n81 : packPass qo2 2 12 1 m35 = true) (n82 : packPass qo2 2 12 1 m47 = true) (n83 : packPass qo2 2 12 1 m48 = true) (n84 : packPass qo2 2 12 1 m49 = true) (n85 : packPass qo2 2 12 1 m50 = true) (n86 : packPass qo2 2 12 1 m51 = true) (n87 : packPass qo2 2 12 1 m52 = true) (n88 : packPass qo2 2 12 1 m53 = true) (n89 : packPass qo2 2 12 1 m54 = true) (n90 : packPass qo2 2 12 2 m55 = true) (n91 : packPass qo2 2 12 2 m56 = true) (n92 : packPass qo2 2 12 2 m57 = true) (n93 : packPass qo2 2 12 2 m58 = true) (n94 : packPass qo2 2 12 2 m59 = true) (n95 : packPass qo2 2 12 3 m60 = true) (n96 : packPass qo2 2 12 3 m61 = true) (n97 : packPass qo2 2 12 3 m62 = true) (n98 : packPass qo2 2 12 4 m55 = true) (n99 : packPass qo2 2 12 4 m63 = true) (n100 : packPass qo2 2 12 4 m64 = true) (n101 : packPass qo2 2 12 4 m65 = true) (n102 : packPass qo2 2 12 5 m29 = true) (n103 : packPass qo2 2 12 6 m29 = true) (n104 : packPass qo2 2 12 7 m29 = true) (n105 : packPass qo2 2 12 8 m29 = true) (n106 : packPass qo2 2 12 9 m29 = true) (n107 : packPass qo2 2 12 10 m29 = true) (n108 : packPass qo2 2 12 11 m29 = true) (n109 : packPass qo2 2 12 12 m29 = true) : Imp [] 2 13 := by
  apply imp_of (Q := qo2) (Or.inl rfl) (by decide +kernel) (by decide) ok
  right
  intro t ht
  interval_cases t
  · exact packFinish (U := (List.append m31 (List.append m32 (List.append m33 (List.append m34 (List.append m35 (List.append m2 (List.append m36 (List.append m37 (List.append m38 (List.append m39 (List.append m40 (List.append m41 (List.append m42 (List.append m43 (List.append m44 (List.append m45 m46))))))))))))))))) (by decide +kernel) (packJoin n63 (packJoin n64 (packJoin n65 (packJoin n66 (packJoin n67 (packJoin n68 (packJoin n69 (packJoin n70 (packJoin n71 (packJoin n72 (packJoin n73 (packJoin n74 (packJoin n75 (packJoin n76 (packJoin n77 (packJoin n78 n79))))))))))))))))
  · exact packFinish (U := (List.append m32 (List.append m35 (List.append m47 (List.append m48 (List.append m49 (List.append m50 (List.append m51 (List.append m52 (List.append m53 m54)))))))))) (by decide +kernel) (packJoin n80 (packJoin n81 (packJoin n82 (packJoin n83 (packJoin n84 (packJoin n85 (packJoin n86 (packJoin n87 (packJoin n88 n89)))))))))
  · exact packFinish (U := (List.append m55 (List.append m56 (List.append m57 (List.append m58 m59))))) (by decide +kernel) (packJoin n90 (packJoin n91 (packJoin n92 (packJoin n93 n94))))
  · exact packFinish (U := (List.append m60 (List.append m61 m62))) (by decide +kernel) (packJoin n95 (packJoin n96 n97))
  · exact packFinish (U := (List.append m55 (List.append m63 (List.append m64 m65)))) (by decide +kernel) (packJoin n98 (packJoin n99 (packJoin n100 n101)))
  · exact packFinish (U := m29) (by decide +kernel) n102
  · exact packFinish (U := m29) (by decide +kernel) n103
  · exact packFinish (U := m29) (by decide +kernel) n104
  · exact packFinish (U := m29) (by decide +kernel) n105
  · exact packFinish (U := m29) (by decide +kernel) n106
  · exact packFinish (U := m29) (by decide +kernel) n107
  · exact packFinish (U := m29) (by decide +kernel) n108
  · exact packFinish (U := m29) (by decide +kernel) n109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rp2 (prev : Imp [] 2 13) (ok : ∀ e ∈ qp2, ImpB [] e.1 e.2 1) (n110 : packPass qp2 2 13 1 m31 = true) (n111 : packPass qp2 2 13 1 m32 = true) (n112 : packPass qp2 2 13 1 m37 = true) (n113 : packPass qp2 2 13 1 m34 = true) (n114 : packPass qp2 2 13 1 m2 = true) (n115 : packPass qp2 2 13 1 m35 = true) (n116 : packPass qp2 2 13 1 m38 = true) (n117 : packPass qp2 2 13 1 m33 = true) (n118 : packPass qp2 2 13 1 m41 = true) (n119 : packPass qp2 2 13 1 m43 = true) (n120 : packPass qp2 2 13 1 m39 = true) (n121 : packPass qp2 2 13 1 m40 = true) (n122 : packPass qp2 2 13 1 m42 = true) (n123 : packPass qp2 2 13 1 m36 = true) (n124 : packPass qp2 2 13 1 m44 = true) (n125 : packPass qp2 2 13 1 m66 = true) (n126 : packPass qp2 2 13 1 m14 = true) (n127 : packPass qp2 2 13 1 m67 = true) (n128 : packPass qp2 2 13 1 m9 = true) (n129 : packPass qp2 2 13 1 m68 = true) (n130 : packPass qp2 2 13 1 m55 = true) : ImpB [] 2 14 1 := by
  exact paidCase prev (Q := qp2) (by decide +kernel) (by decide) ok (packFinish (U := (List.append m31 (List.append m32 (List.append m37 (List.append m34 (List.append m2 (List.append m35 (List.append m38 (List.append m33 (List.append m41 (List.append m43 (List.append m39 (List.append m40 (List.append m42 (List.append m36 (List.append m44 (List.append m66 (List.append m14 (List.append m67 (List.append m9 (List.append m68 m55))))))))))))))))))))) (by decide +kernel) (packJoin n110 (packJoin n111 (packJoin n112 (packJoin n113 (packJoin n114 (packJoin n115 (packJoin n116 (packJoin n117 (packJoin n118 (packJoin n119 (packJoin n120 (packJoin n121 (packJoin n122 (packJoin n123 (packJoin n124 (packJoin n125 (packJoin n126 (packJoin n127 (packJoin n128 (packJoin n129 n130)))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ro4 (ok : ∀ e ∈ qo4, Imp [] e.1 e.2) (n131 : packPass qo4 4 12 0 m69 = true) (n132 : packPass qo4 4 12 0 m70 = true) (n133 : packPass qo4 4 12 0 m71 = true) (n134 : packPass qo4 4 12 0 m72 = true) (n135 : packPass qo4 4 12 0 m31 = true) (n136 : packPass qo4 4 12 0 m6 = true) (n137 : packPass qo4 4 12 0 m73 = true) (n138 : packPass qo4 4 12 0 m5 = true) (n139 : packPass qo4 4 12 0 m74 = true) (n140 : packPass qo4 4 12 0 m33 = true) (n141 : packPass qo4 4 12 0 m75 = true) (n142 : packPass qo4 4 12 0 m0 = true) (n143 : packPass qo4 4 12 0 m76 = true) (n144 : packPass qo4 4 12 0 m77 = true) (n145 : packPass qo4 4 12 0 m42 = true) (n146 : packPass qo4 4 12 0 m7 = true) (n147 : packPass qo4 4 12 0 m78 = true) (n148 : packPass qo4 4 12 0 m79 = true) (n149 : packPass qo4 4 12 0 m80 = true) (n150 : packPass qo4 4 12 0 m81 = true) (n151 : packPass qo4 4 12 1 m71 = true) (n152 : packPass qo4 4 12 1 m70 = true) (n153 : packPass qo4 4 12 1 m82 = true) (n154 : packPass qo4 4 12 1 m83 = true) (n155 : packPass qo4 4 12 1 m84 = true) (n156 : packPass qo4 4 12 1 m85 = true) (n157 : packPass qo4 4 12 1 m86 = true) (n158 : packPass qo4 4 12 1 m87 = true) (n159 : packPass qo4 4 12 1 m88 = true) (n160 : packPass qo4 4 12 1 m89 = true) (n161 : packPass qo4 4 12 2 m90 = true) (n162 : packPass qo4 4 12 2 m91 = true) (n163 : packPass qo4 4 12 2 m92 = true) (n164 : packPass qo4 4 12 2 m93 = true) (n165 : packPass qo4 4 12 2 m0 = true) (n166 : packPass qo4 4 12 3 m94 = true) (n167 : packPass qo4 4 12 3 m95 = true) (n168 : packPass qo4 4 12 3 m96 = true) (n169 : packPass qo4 4 12 3 m97 = true) (n170 : packPass qo4 4 12 4 m98 = true) (n171 : packPass qo4 4 12 4 m99 = true) (n172 : packPass qo4 4 12 4 m100 = true) (n173 : packPass qo4 4 12 4 m78 = true) (n174 : packPass qo4 4 12 5 m29 = true) (n175 : packPass qo4 4 12 6 m29 = true) (n176 : packPass qo4 4 12 7 m29 = true) (n177 : packPass qo4 4 12 8 m29 = true) (n178 : packPass qo4 4 12 9 m29 = true) (n179 : packPass qo4 4 12 10 m29 = true) (n180 : packPass qo4 4 12 11 m29 = true) (n181 : packPass qo4 4 12 12 m29 = true) : Imp [] 4 13 := by
  apply imp_of (Q := qo4) (Or.inl rfl) (by decide +kernel) (by decide) ok
  right
  intro t ht
  interval_cases t
  · exact packFinish (U := (List.append m69 (List.append m70 (List.append m71 (List.append m72 (List.append m31 (List.append m6 (List.append m73 (List.append m5 (List.append m74 (List.append m33 (List.append m75 (List.append m0 (List.append m76 (List.append m77 (List.append m42 (List.append m7 (List.append m78 (List.append m79 (List.append m80 m81)))))))))))))))))))) (by decide +kernel) (packJoin n131 (packJoin n132 (packJoin n133 (packJoin n134 (packJoin n135 (packJoin n136 (packJoin n137 (packJoin n138 (packJoin n139 (packJoin n140 (packJoin n141 (packJoin n142 (packJoin n143 (packJoin n144 (packJoin n145 (packJoin n146 (packJoin n147 (packJoin n148 (packJoin n149 n150)))))))))))))))))))
  · exact packFinish (U := (List.append m71 (List.append m70 (List.append m82 (List.append m83 (List.append m84 (List.append m85 (List.append m86 (List.append m87 (List.append m88 m89)))))))))) (by decide +kernel) (packJoin n151 (packJoin n152 (packJoin n153 (packJoin n154 (packJoin n155 (packJoin n156 (packJoin n157 (packJoin n158 (packJoin n159 n160)))))))))
  · exact packFinish (U := (List.append m90 (List.append m91 (List.append m92 (List.append m93 m0))))) (by decide +kernel) (packJoin n161 (packJoin n162 (packJoin n163 (packJoin n164 n165))))
  · exact packFinish (U := (List.append m94 (List.append m95 (List.append m96 m97)))) (by decide +kernel) (packJoin n166 (packJoin n167 (packJoin n168 n169)))
  · exact packFinish (U := (List.append m98 (List.append m99 (List.append m100 m78)))) (by decide +kernel) (packJoin n170 (packJoin n171 (packJoin n172 n173)))
  · exact packFinish (U := m29) (by decide +kernel) n174
  · exact packFinish (U := m29) (by decide +kernel) n175
  · exact packFinish (U := m29) (by decide +kernel) n176
  · exact packFinish (U := m29) (by decide +kernel) n177
  · exact packFinish (U := m29) (by decide +kernel) n178
  · exact packFinish (U := m29) (by decide +kernel) n179
  · exact packFinish (U := m29) (by decide +kernel) n180
  · exact packFinish (U := m29) (by decide +kernel) n181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rp4 (prev : Imp [] 4 13) (ok : ∀ e ∈ qp4, ImpB [] e.1 e.2 1) (n182 : packPass qp4 4 13 1 m71 = true) (n183 : packPass qp4 4 13 1 m69 = true) (n184 : packPass qp4 4 13 1 m70 = true) (n185 : packPass qp4 4 13 1 m31 = true) (n186 : packPass qp4 4 13 1 m5 = true) (n187 : packPass qp4 4 13 1 m7 = true) (n188 : packPass qp4 4 13 1 m6 = true) (n189 : packPass qp4 4 13 1 m74 = true) (n190 : packPass qp4 4 13 1 m76 = true) (n191 : packPass qp4 4 13 1 m101 = true) (n192 : packPass qp4 4 13 1 m33 = true) (n193 : packPass qp4 4 13 1 m75 = true) (n194 : packPass qp4 4 13 1 m73 = true) (n195 : packPass qp4 4 13 1 m72 = true) (n196 : packPass qp4 4 13 1 m79 = true) (n197 : packPass qp4 4 13 1 m0 = true) (n198 : packPass qp4 4 13 1 m42 = true) (n199 : packPass qp4 4 13 1 m81 = true) (n200 : packPass qp4 4 13 1 m78 = true) (n201 : packPass qp4 4 13 1 m80 = true) (n202 : packPass qp4 4 13 1 m94 = true) : ImpB [] 4 14 1 := by
  exact paidCase prev (Q := qp4) (by decide +kernel) (by decide) ok (packFinish (U := (List.append m71 (List.append m69 (List.append m70 (List.append m31 (List.append m5 (List.append m7 (List.append m6 (List.append m74 (List.append m76 (List.append m101 (List.append m33 (List.append m75 (List.append m73 (List.append m72 (List.append m79 (List.append m0 (List.append m42 (List.append m81 (List.append m78 (List.append m80 m94))))))))))))))))))))) (by decide +kernel) (packJoin n182 (packJoin n183 (packJoin n184 (packJoin n185 (packJoin n186 (packJoin n187 (packJoin n188 (packJoin n189 (packJoin n190 (packJoin n191 (packJoin n192 (packJoin n193 (packJoin n194 (packJoin n195 (packJoin n196 (packJoin n197 (packJoin n198 (packJoin n199 (packJoin n200 (packJoin n201 n202)))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ro16 (ok : ∀ e ∈ qo16, Imp [] e.1 e.2) (n203 : packPass qo16 16 12 0 m102 = true) (n204 : packPass qo16 16 12 0 m103 = true) (n205 : packPass qo16 16 12 0 m76 = true) (n206 : packPass qo16 16 12 0 m104 = true) (n207 : packPass qo16 16 12 0 m105 = true) (n208 : packPass qo16 16 12 0 m106 = true) (n209 : packPass qo16 16 12 0 m8 = true) (n210 : packPass qo16 16 12 0 m107 = true) (n211 : packPass qo16 16 12 0 m108 = true) (n212 : packPass qo16 16 12 0 m109 = true) (n213 : packPass qo16 16 12 0 m71 = true) (n214 : packPass qo16 16 12 0 m30 = true) (n215 : packPass qo16 16 12 0 m110 = true) (n216 : packPass qo16 16 12 0 m0 = true) (n217 : packPass qo16 16 12 0 m111 = true) (n218 : packPass qo16 16 12 0 m112 = true) (n219 : packPass qo16 16 12 0 m113 = true) (n220 : packPass qo16 16 12 0 m38 = true) (n221 : packPass qo16 16 12 0 m11 = true) (n222 : packPass qo16 16 12 0 m114 = true) (n223 : packPass qo16 16 12 1 m76 = true) (n224 : packPass qo16 16 12 1 m104 = true) (n225 : packPass qo16 16 12 1 m105 = true) (n226 : packPass qo16 16 12 1 m103 = true) (n227 : packPass qo16 16 12 1 m102 = true) (n228 : packPass qo16 16 12 1 m8 = true) (n229 : packPass qo16 16 12 1 m71 = true) (n230 : packPass qo16 16 12 1 m109 = true) (n231 : packPass qo16 16 12 1 m115 = true) (n232 : packPass qo16 16 12 1 m116 = true) (n233 : packPass qo16 16 12 1 m117 = true) (n234 : packPass qo16 16 12 1 m118 = true) (n235 : packPass qo16 16 12 1 m119 = true) (n236 : packPass qo16 16 12 1 m120 = true) (n237 : packPass qo16 16 12 2 m121 = true) (n238 : packPass qo16 16 12 2 m122 = true) (n239 : packPass qo16 16 12 2 m123 = true) (n240 : packPass qo16 16 12 2 m124 = true) (n241 : packPass qo16 16 12 2 m125 = true) (n242 : packPass qo16 16 12 2 m126 = true) (n243 : packPass qo16 16 12 2 m127 = true) (n244 : packPass qo16 16 12 3 m121 = true) (n245 : packPass qo16 16 12 3 m128 = true) (n246 : packPass qo16 16 12 3 m129 = true) (n247 : packPass qo16 16 12 3 m130 = true) (n248 : packPass qo16 16 12 4 m121 = true) (n249 : packPass qo16 16 12 4 m131 = true) (n250 : packPass qo16 16 12 4 m132 = true) (n251 : packPass qo16 16 12 4 m133 = true) (n252 : packPass qo16 16 12 5 m29 = true) (n253 : packPass qo16 16 12 6 m29 = true) (n254 : packPass qo16 16 12 7 m29 = true) (n255 : packPass qo16 16 12 8 m29 = true) (n256 : packPass qo16 16 12 9 m29 = true) (n257 : packPass qo16 16 12 10 m29 = true) (n258 : packPass qo16 16 12 11 m29 = true) (n259 : packPass qo16 16 12 12 m29 = true) : Imp [] 16 13 := by
  apply imp_of (Q := qo16) (Or.inl rfl) (by decide +kernel) (by decide) ok
  right
  intro t ht
  interval_cases t
  · exact packFinish (U := (List.append m102 (List.append m103 (List.append m76 (List.append m104 (List.append m105 (List.append m106 (List.append m8 (List.append m107 (List.append m108 (List.append m109 (List.append m71 (List.append m30 (List.append m110 (List.append m0 (List.append m111 (List.append m112 (List.append m113 (List.append m38 (List.append m11 m114)))))))))))))))))))) (by decide +kernel) (packJoin n203 (packJoin n204 (packJoin n205 (packJoin n206 (packJoin n207 (packJoin n208 (packJoin n209 (packJoin n210 (packJoin n211 (packJoin n212 (packJoin n213 (packJoin n214 (packJoin n215 (packJoin n216 (packJoin n217 (packJoin n218 (packJoin n219 (packJoin n220 (packJoin n221 n222)))))))))))))))))))
  · exact packFinish (U := (List.append m76 (List.append m104 (List.append m105 (List.append m103 (List.append m102 (List.append m8 (List.append m71 (List.append m109 (List.append m115 (List.append m116 (List.append m117 (List.append m118 (List.append m119 m120)))))))))))))) (by decide +kernel) (packJoin n223 (packJoin n224 (packJoin n225 (packJoin n226 (packJoin n227 (packJoin n228 (packJoin n229 (packJoin n230 (packJoin n231 (packJoin n232 (packJoin n233 (packJoin n234 (packJoin n235 n236)))))))))))))
  · exact packFinish (U := (List.append m121 (List.append m122 (List.append m123 (List.append m124 (List.append m125 (List.append m126 m127))))))) (by decide +kernel) (packJoin n237 (packJoin n238 (packJoin n239 (packJoin n240 (packJoin n241 (packJoin n242 n243))))))
  · exact packFinish (U := (List.append m121 (List.append m128 (List.append m129 m130)))) (by decide +kernel) (packJoin n244 (packJoin n245 (packJoin n246 n247)))
  · exact packFinish (U := (List.append m121 (List.append m131 (List.append m132 m133)))) (by decide +kernel) (packJoin n248 (packJoin n249 (packJoin n250 n251)))
  · exact packFinish (U := m29) (by decide +kernel) n252
  · exact packFinish (U := m29) (by decide +kernel) n253
  · exact packFinish (U := m29) (by decide +kernel) n254
  · exact packFinish (U := m29) (by decide +kernel) n255
  · exact packFinish (U := m29) (by decide +kernel) n256
  · exact packFinish (U := m29) (by decide +kernel) n257
  · exact packFinish (U := m29) (by decide +kernel) n258
  · exact packFinish (U := m29) (by decide +kernel) n259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ro0 (ok : ∀ e ∈ qo0, Imp [] e.1 e.2) (n282 : packPass qo0 0 14 0 m136 = true) (n283 : packPass qo0 0 14 0 m137 = true) (n284 : packPass qo0 0 14 0 m138 = true) (n285 : packPass qo0 0 14 0 m139 = true) (n286 : packPass qo0 0 14 1 m140 = true) (n287 : packPass qo0 0 14 1 m141 = true) (n288 : packPass qo0 0 14 1 m142 = true) (n289 : packPass qo0 0 14 1 m143 = true) (n290 : packPass qo0 0 14 1 m74 = true) (n291 : packPass qo0 0 14 2 m144 = true) (n292 : packPass qo0 0 14 2 m145 = true) (n293 : packPass qo0 0 14 2 m146 = true) (n294 : packPass qo0 0 14 2 m147 = true) (n295 : packPass qo0 0 14 2 m148 = true) (n296 : packPass qo0 0 14 3 m149 = true) (n297 : packPass qo0 0 14 3 m150 = true) (n298 : packPass qo0 0 14 3 m151 = true) (n299 : packPass qo0 0 14 3 m152 = true) (n300 : packPass qo0 0 14 4 m153 = true) (n301 : packPass qo0 0 14 4 m154 = true) (n302 : packPass qo0 0 14 4 m155 = true) (n303 : packPass qo0 0 14 4 m156 = true) (n304 : packPass qo0 0 14 5 m157 = true) (n305 : packPass qo0 0 14 5 m158 = true) (n306 : packPass qo0 0 14 5 m159 = true) (n307 : packPass qo0 0 14 5 m160 = true) (n308 : packPass qo0 0 14 6 m29 = true) (n309 : packPass qo0 0 14 7 m29 = true) (n310 : packPass qo0 0 14 8 m29 = true) (n311 : packPass qo0 0 14 9 m29 = true) (n312 : packPass qo0 0 14 10 m29 = true) (n313 : packPass qo0 0 14 11 m29 = true) (n314 : packPass qo0 0 14 12 m29 = true) (n315 : packPass qo0 0 14 13 m29 = true) (n316 : packPass qo0 0 14 14 m29 = true) : Imp [] 0 15 := by
  apply imp_of (Q := qo0) (Or.inl rfl) (by decide +kernel) (by decide) ok
  right
  intro t ht
  interval_cases t
  · exact packFinish (U := (List.append m136 (List.append m137 (List.append m138 m139)))) (by decide +kernel) (packJoin n282 (packJoin n283 (packJoin n284 n285)))
  · exact packFinish (U := (List.append m140 (List.append m141 (List.append m142 (List.append m143 m74))))) (by decide +kernel) (packJoin n286 (packJoin n287 (packJoin n288 (packJoin n289 n290))))
  · exact packFinish (U := (List.append m144 (List.append m145 (List.append m146 (List.append m147 m148))))) (by decide +kernel) (packJoin n291 (packJoin n292 (packJoin n293 (packJoin n294 n295))))
  · exact packFinish (U := (List.append m149 (List.append m150 (List.append m151 m152)))) (by decide +kernel) (packJoin n296 (packJoin n297 (packJoin n298 n299)))
  · exact packFinish (U := (List.append m153 (List.append m154 (List.append m155 m156)))) (by decide +kernel) (packJoin n300 (packJoin n301 (packJoin n302 n303)))
  · exact packFinish (U := (List.append m157 (List.append m158 (List.append m159 m160)))) (by decide +kernel) (packJoin n304 (packJoin n305 (packJoin n306 n307)))
  · exact packFinish (U := m29) (by decide +kernel) n308
  · exact packFinish (U := m29) (by decide +kernel) n309
  · exact packFinish (U := m29) (by decide +kernel) n310
  · exact packFinish (U := m29) (by decide +kernel) n311
  · exact packFinish (U := m29) (by decide +kernel) n312
  · exact packFinish (U := m29) (by decide +kernel) n313
  · exact packFinish (U := m29) (by decide +kernel) n314
  · exact packFinish (U := m29) (by decide +kernel) n315
  · exact packFinish (U := m29) (by decide +kernel) n316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma thinRule (prev : Imp [] 0 15) (ok : ∀ e ∈ qt, ImpB [] e.1 e.2 1) (h0 : packPass qt 0 15 1 u0 = true) (h1 : packPass qt 0 15 1 u1 = true) (h2 : packPass qt 0 15 1 u2 = true) (h3 : packPass qt 0 15 1 u3 = true) (h4 : packPass qt 0 15 1 u4 = true) (h5 : packPass qt 0 15 1 u5 = true) (h6 : packPass qt 0 15 1 u6 = true) (h7 : packPass qt 0 15 1 u7 = true) (h8 : packPass qt 0 15 1 u8 = true) (h9 : packPass qt 0 15 1 u9 = true) (h10 : packPass qt 0 15 1 u10 = true) (h11 : packPass qt 0 15 1 u11 = true) (h12 : packPass qt 0 15 1 u12 = true) : ImpB [] 0 16 1 := paidCase prev (Q := qt) (by decide +kernel) (by decide) ok (packFinish (U := (List.append u0 (List.append u1 (List.append u2 (List.append u3 (List.append u4 (List.append u5 (List.append u6 (List.append u7 (List.append u8 (List.append u9 (List.append u10 (List.append u11 u12))))))))))))) (by decide +kernel) (packJoin h0 (packJoin h1 (packJoin h2 (packJoin h3 (packJoin h4 (packJoin h5 (packJoin h6 (packJoin h7 (packJoin h8 (packJoin h9 (packJoin h10 (packJoin h11 h12)))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n0 : packPass qo1 1 12 0 m0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n1 : packPass qo1 1 12 0 m1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n2 : packPass qo1 1 12 0 m2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n3 : packPass qo1 1 12 0 m3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n4 : packPass qo1 1 12 0 m4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n5 : packPass qo1 1 12 0 m5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n6 : packPass qo1 1 12 0 m6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n7 : packPass qo1 1 12 0 m7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n8 : packPass qo1 1 12 0 m8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n9 : packPass qo1 1 12 0 m9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n10 : packPass qo1 1 12 0 m10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n11 : packPass qo1 1 12 0 m11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n12 : packPass qo1 1 12 0 m12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n13 : packPass qo1 1 12 0 m13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n14 : packPass qo1 1 12 0 m14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n15 : packPass qo1 1 12 1 m0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n16 : packPass qo1 1 12 1 m1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n17 : packPass qo1 1 12 1 m6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n18 : packPass qo1 1 12 1 m4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n19 : packPass qo1 1 12 1 m2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n20 : packPass qo1 1 12 1 m7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n21 : packPass qo1 1 12 1 m3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n22 : packPass qo1 1 12 1 m15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n23 : packPass qo1 1 12 1 m16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n24 : packPass qo1 1 12 1 m17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n25 : packPass qo1 1 12 1 m18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n26 : packPass qo1 1 12 2 m19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n27 : packPass qo1 1 12 2 m20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n28 : packPass qo1 1 12 2 m21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n29 : packPass qo1 1 12 2 m22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n30 : packPass qo1 1 12 2 m23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n31 : packPass qo1 1 12 2 m24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n32 : packPass qo1 1 12 3 m19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n33 : packPass qo1 1 12 3 m25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n34 : packPass qo1 1 12 3 m26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n35 : packPass qo1 1 12 4 m19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n36 : packPass qo1 1 12 4 m27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n37 : packPass qo1 1 12 4 m28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n38 : packPass qo1 1 12 5 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n39 : packPass qo1 1 12 6 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n40 : packPass qo1 1 12 7 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n41 : packPass qo1 1 12 8 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n42 : packPass qo1 1 12 9 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n43 : packPass qo1 1 12 10 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n44 : packPass qo1 1 12 11 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n45 : packPass qo1 1 12 12 m29 = true := by decide +kernel
namespace PinCells
abbrev RF := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List W → Bool
noncomputable def topCut (F : RF) (l m g K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g K) l m g k t z v y) (Nat.beq ph 1)) true
      (node (F l m g K K (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v (fun h xs => pairsC H h (fs xs))))) true (Nat.ble v.length 1)
noncomputable def startCut (F : RF) (l m g B K t p H ph : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child (fun z r => topCut F l m g K H ph K t z r) g (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble v.length (Nat.sub (Nat.succ K) t))) (hasP p v)
noncomputable def rootCut (F : RF) (E Q : List (ℕ × ℕ)) (Z K t H ph : ℕ) : Bool :=
  (fun l => (fun m => (fun P => (fun g => (fun B => (fun p =>
    frc (avl P m (rawL E)) (fun v => st l fun l => st m fun m => st g fun g => st B fun B => st p fun p =>
      anySub (pos t) l v 0 (fun r => startCut F l m g B K t p H ph r)))
    (pwr E Z)) (pL (Q.map fun e => 16 + (K - e.2)))) (pL (Q.map fun _ => 16))) (PZ Q)) (mz Z)) (lz Z)
abbrev Row := Nat × Nat × Nat × Nat × Nat
abbrev Key := (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) × List Row
def enc (w : W) : Row := (w.s,w.a,w.b,w.c,w.r)
def dec (t : Row) : W := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩
lemma roundTrip (v : List W) : (v.map enc).map dec = v := by
  induction v with
  | nil => rfl
  | cons w v ih => cases w; simp only [List.map_cons,ih]; rfl
noncomputable def run (p : Key) : Bool :=
  let (l,m,g,K,f,k,t,z) := p.1
  look1 l m g K f k t z (p.2.map dec)
def lift (F : Key → Bool) : RF := fun l m g K f k t z v => F ((l,m,g,K,f,k,t,z),v.map enc)
lemma liftOk : lift run = look1 := by
  funext l m g K f k t z v
  change look1 l m g K f k t z ((v.map enc).map dec) = _
  rw [roundTrip]
def chunks (a : List Nat) := a.foldr (fun q b => q ||| (b <<< 64)) 0
def d0 : Nat := chunks [0x2942318c2728d232,0x739ca5294a7294e1,0xad6c5a94b5ad594e,0x5a94a5294a5b14a5,0xada96ad6b6b56b6b,0x4a5ad7b5a92a5a94,0x2f]
def d1 : Nat := chunks [0x0,0x0,0x5555555555555555,0x5555555555555555,0x0,0x0,0x0,0x0,0x0,0xa800000000000000,0xaaadff7d5463fefa,0xab62bfefaaa8ffbe,0xf00000003c001,0x7800000,0xc0001e000000003e,0xf0007c0001f00007,0x78003e0000000000,0x3e000078003e0000,0x1ff0003c001f0000,0xfbc00,0x0,0x0,0x0,0x0,0xe000001c00,0x38000000000,0xe000000000e,0x1c0000000,0x380000007,0x87000000000,0x11c00000138,0x254c17,0x0,0x0,0x0,0x0,0x0,0x67bbb00000000000,0x1f7bbb3fe77]
def d2 : Nat := chunks [0x0,0x2108400000000000,0x800000001084,0x20000000040000,0x800000001000000,0x40000000]
def d3 : Nat := chunks [0x0,0x0,0x0,0x0,0x0,0x1084210800000000,0x2]
def d4 : Nat := chunks [0x0,0x2108400000000000,0x800000001084,0x20000000040000,0x800000001000000,0x1084210840000000,0x2]
def d5 : Nat := chunks [0x0,0x5555555555555555,0x0,0x5555555555555555,0x0,0x0,0x0,0xeaa0000000000000,0xd556bfefaa8c0ffb,0x5b451ff7,0x0,0xab60000000000000,0x700000001c01,0xf000000000380000,0x1e0000e000000000,0x70001e000078000,0x38000f000000000,0x20fd00038000f000,0x10038001c0107b80,0xf81c0,0x0,0x0,0x0,0x0,0x9c00001380,0xc000027000000000,0x9c000000009,0xe000010138000000,0xa682270000084,0x4e00000000,0xe000001380000027,0x356804,0x0,0x0,0x0,0x0,0xcf77600000000000,0x3ef7767dfae,0x1f7bbb00000]
def d6 : Nat := chunks [0x0,0x21084210800,0x40000001000,0x1000000002000,0x40000000080000,0x0,0x2]
def d7 : Nat := chunks [0x0,0x0,0x0,0x0,0x0,0x42108421]
def d8 : Nat := chunks [0x0,0x21084210800,0x40000001000,0x1000000002000,0x40000000080000,0x42108421,0x2]
def d9 : Nat := chunks [0x4444444444444444,0x4444444444444444,0x4444444444444444,0x4444444444444444,0xffbeaa00000000,0x40000010c0800000,0x43040000001ff7d5,0xeaa0000000000000,0x108000000c0ffb,0x400000,0x8c000000600000,0x60800000080000,0x112000000448,0x32a8000000089000,0xa55002240000004,0x11210a550008441,0x89001092000000,0x5120089001092,0x9aa0890044800889,0x8044,0x0,0x0,0x0,0x9100000000000000,0x208104014880802,0x148810052200000,0x40148882084,0xa4408080291000,0x100522212,0x5220c200a440000,0xa4410802911190,0xec00000000000412,0x1ee,0x7def700,0xbdee000000fbdee0,0xf,0x0,0x6000000000000000,0x3fe77]
def d10 : Nat := chunks [0x80000800100401,0x8000080010000,0x200000000000000,0x8000000010000000,0x400000000,0x10000000020]
def d11 : Nat := chunks [0x0,0x0,0x842108420000]
def d12 : Nat := chunks [0x80000800100401,0x8000080010000,0x200842108420000,0x8000000010000000,0x400000000,0x10000000020]
def d13 : Nat := chunks [0x5555555500000000,0x5555555500000000,0x5555555500000000,0x5555555500000000,0x0,0x4000000000000000,0x5b047fdf551ff7d5,0xc7fdf55,0x0,0x5b400000,0x0,0x8002bfefaa800000,0x80700000201c1,0x780000004038000,0xf0100e00000020,0x8070400f01003c04,0x4038200780000000,0x10807040383087b0,0xc0038201c187838,0x8201c,0x0,0x0,0x0,0x0,0x1300000260,0x3000004c00000000,0x1013000024001,0x9800000026000000,0xb48004c000000,0xc000000980000000,0x9800000260000004,0x100040,0x0,0x0,0x0,0x0,0x7def6cf7760,0x3ef77600000]
def d14 : Nat := chunks [0x1084000000000000,0x20000000042,0x2000000080,0x80000000100,0x4000,0x1000000002000000]
def d15 : Nat := chunks [0x0,0x0,0x0,0x0,0x842108420000000]
def d16 : Nat := chunks [0x1084000000000000,0x20000000042,0x2000000080,0x80000000100,0x842108420004000,0x1000000002000000]
def d17 : Nat := chunks [0x5050505050505050,0x5050505050505050,0x5050505050505050,0x5050505050505050,0x5000000000000000,0x160087fdf5,0x58047fdf55000000,0x0,0x160000000c0000,0xa800000003010000,0xa000000063fefa,0x300000000000000,0x1024000004090,0x2330000000812000,0x4022020480000006,0x1024148660521980,0x812020124000000,0x22d4240812020124,0x30120409011012,0x10409,0x0,0x0,0x0,0x1400000000000000,0x240100818a00103,0x818a002062800000,0x818a090080,0x40c5018010314000,0x2020206282c0,0x62804040c500000,0x40c5000103141402,0x2000,0xf77600000000,0x7def700,0xbdee3ef7b8000000,0xf,0xc000000000000000,0x7dfae]
def d18 : Nat := chunks [0x1000010002000420,0x100000000200000,0x400000,0x200000000,0x8000000010,0x200000000400]
def d19 : Nat := chunks [0x0,0x0,0x4210000000000000,0x42108]
def d20 : Nat := chunks [0x1000010002000420,0x100000000200000,0x4210000000400000,0x200042108,0x8000000010,0x200000000400]
def d21 : Nat := chunks [0x5500550055005500,0x5500550055005500,0x5500550055005500,0x5500550055005500,0x0,0x16c0000000,0x5b00000000000000,0xc000000,0x16bfefaa800000,0x18040000,0xadff7d54000000,0x802000000200000,0x2200000008800,0x4000000001100000,0x8c44044000000008,0x220018c440631101,0x110014a430000000,0x41800110024a580,0xc1000880022100,0x20880,0x0,0x0,0x0,0xc000000000000000,0x2d800029e000053,0x29e0000a78000000,0x18029e00b6000,0x14f00000053c0000,0x100800a780250,0xa78000014f000000,0x14f0040053c01480,0x40,0x0,0xddd8000000000000,0xbdee3ef7b8fbdee3,0xdef6c0000000000f,0x7def6c00007]
def d22 : Nat := chunks [0x200002108000,0x2000000084000002,0x4000000008000000,0x0,0x100000000200,0x4000000008000]
def d23 : Nat := chunks [0x0,0x0,0x0,0x21084210800000]
def d24 : Nat := chunks [0x200002108000,0x2000000084000002,0x4000000008000000,0x21084210800000,0x100000000200,0x4000000008000]
def d25 : Nat := chunks [0x5555000055550000,0x5555000055550000,0x5555000055550000,0x5555000055550000,0x50ffbeaa00000000,0x16c087fdf5,0x0,0xc7fdf55,0xd540000000000000,0x40051ff7,0xaa00000000000000,0x200000000028ffbe,0x4446000011118,0x8438000002223000,0x10870888c0000010,0x44462108708421c2,0x222318c636000000,0x860462223084606,0x8302231111844223,0x41111,0x0,0x0,0x0,0x0,0x900000a0000014,0xa00000280000000,0x800a00000000,0x500000001400000,0x8002800000,0x2800000050000000,0x500040014000000,0x0,0x0,0x0,0x0,0xdef6c000001eeec0,0x7]
def d26 : Nat := chunks [0x210840000000,0x1000000040,0x100000004,0x4000000008,0x2000000000000,0x80000000100000]
def d27 : Nat := chunks [0x0,0x0,0x0,0x8400000000000000,0x1084210]
def d28 : Nat := chunks [0x210840000000,0x1000000040,0x100000004,0x8400004000000008,0x2000001084210,0x80000000100000]
def d29 : Nat := chunks [0x5555000000000000,0x5555000000000000,0x5555000000000000,0x5555000000000000,0x0,0x0,0x0,0xc7fdf55,0x0,0x40000000,0x0,0x0,0x40000000100,0x400000000020000,0x80000800000000,0x40000800002000,0x20000600000000,0x400020000600,0x200010004020,0x10]
def d30 : Nat := chunks [0x1084210840000000,0x21000000042,0x2100000084,0x84000000108,0x2000000004000,0x1080000002100000]
def d31 : Nat := chunks [0x39c652946728d232,0x739ca7394a7294e3,0xad6c5ab5b5ad59d2,0xd694ad694a5b15ad,0xa5695a5295ad695a,0x5adad7b5ab3a5a94,0x2f]
def d32 : Nat := chunks [0x5555555555550000,0x5555555555550000,0x5555555555550000,0x5555555555550000,0x50ffbeaa00000000,0x40000016c087fdf5,0x5b047fdf551ff7d5,0xc7fdf55,0xd540000000000000,0x5b451ff7,0xaa00000000000000,0xa002bfefaaa8ffbe,0xc4760000311d9,0x87b800000623b000,0x10f7188ec0000030,0xc476610f71843dc6,0x623b38c7b6000000,0x18e076623b38c7b6,0x8f023b311d9c7a3b,0xc311d,0x0,0x0,0x0,0x0,0x900013a0000274,0x3a00004e80000000,0x1813a00024001,0x9d00000027400000,0xb48804e800000,0xe8000009d0000000,0x9d00040274000004,0x100040,0x0,0x0,0x0,0xdef6c000001eeec0,0x7def6cf7767,0x3ef77600000]
def d33 : Nat := chunks [0x0,0x40]
def d34 : Nat := chunks [0x0,0x0,0x0,0x8400000000000000,0x842108421084210]
def d35 : Nat := chunks [0x0,0x40,0x0,0x8400000000000000,0x842108421084210]
def d36 : Nat := chunks [0x2942739ca728d232,0x318c25494a7294e1,0xad6b5a96b5ad394e,0xde54a5a94a5314b5,0xa5ab6ad6b5bd6d7b,0x4ad6b6ad294a5a94,0x2d]
def d37 : Nat := chunks [0x0,0x0,0x5555555500000000,0x5555555500000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8002bfefaa800000,0x8000000020001,0x4000000,0x100000000020,0x8000400001000004,0x4000200000000000,0x1000004000300000,0xc00002000180000,0x82000]
def d38 : Nat := chunks [0x1084000000000000,0x2108420000000042,0x802000001084,0x20080000040100,0x800000001004000,0x1000000042000000]
def d39 : Nat := chunks [0x39c6739ca728d232,0x529467494a729523,0xad6bdab6b5ad4952,0xde74ada94a5715b5,0xa5695a5296bdad7b,0x4a5295a56b4a5a94,0x2b]
def d40 : Nat := chunks [0x5555555500000000,0x5555555500000000,0x5555555555555555,0x5555555555555555,0x0,0x4000000000000000,0x5b047fdf551ff7d5,0xc7fdf55,0x0,0xa80000005b400000,0xaaadff7d5463fefa,0xab62bfefaaa8ffbe,0xf07000003c1c1,0x780000007838000,0xc0f01e0e0000003e,0xf0707c0f01f03c07,0x78383e0780000000,0x3e807078383e87b0,0x1ff0383c1c1f7838,0xfbc1c,0x0,0x0,0x0,0x0,0xf300001e60,0x300003cc00000000,0x10f300002400f,0x98000001e6000000,0xb4803cc000007,0xc000087980000000,0x9800011e6000013c,0x354c57,0x0,0x0,0x0,0x0,0x7def6cf7760,0x67bbb3ef77600000,0x1f7bbb3fe77]
def d41 : Nat := chunks [0x0,0x0,0x80]
def d42 : Nat := chunks [0x0,0x0,0x0,0x0,0x842108420000000,0x1084210800000000,0x2]
def d43 : Nat := chunks [0x0,0x0,0x80,0x0,0x842108420000000,0x1084210800000000,0x2]
def w0 : Row := (d1,d2,d3,d4,3)
def w1 : Row := (d5,d6,d7,d8,3)
def w2 : Row := (d9,d10,d11,d12,3)
def w3 : Row := (d13,d14,d15,d16,3)
def w4 : Row := (d17,d18,d19,d20,3)
def w5 : Row := (d21,d22,d23,d24,3)
def w6 : Row := (d25,d26,d27,d28,3)
def w7 : Row := (d29,d30,0,d30,0)
def w8 : Row := (d32,d33,d34,d35,0)
def w9 : Row := (d37,d38,0,d38,0)
def w10 : Row := (d40,d41,d42,d43,0)
noncomputable def p0 : Key := ((lz 1,mz 1,pL (qp1.map fun _ => 16),13,13,12,1,d0),[w0,w1,w2,w3,w4,w5,w6,w7])
noncomputable def p1 : Key := ((lz 1,mz 1,pL (qp1.map fun _ => 16),13,13,12,1,d31),[w0,w1,w2,w8,w3,w4,w5,w6])
noncomputable def p2 : Key := ((lz 1,mz 1,pL (qp1.map fun _ => 16),13,13,12,1,d36),[w0,w1,w2,w3,w4,w5,w6,w9])
noncomputable def p3 : Key := ((lz 1,mz 1,pL (qp1.map fun _ => 16),13,13,12,1,d39),[w10,w0,w1,w2,w3,w4,w5,w6])
set_option synthInstance.maxSize 4096 in
def prune (p : Key) (f : Key → Bool) (x : Key) : Bool := if x == p then false else f x
set_option synthInstance.maxSize 4096 in
lemma pruneEq {p : Key} {f : Key → Bool} (h : f p = false) : prune p f = f := by
  funext x
  unfold prune
  split
  next hx =>
    have he : x = p := eq_of_beq hx
    rw [he,h]
  next => rfl
noncomputable def clipped := prune p0 (prune p1 (prune p2 (prune p3 run)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cutOnly : rootCut (lift clipped) [] qp1 1 13 1 (2^132) 0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma reduction (h0 : run p0 = false) (h1 : run p1 = false) (h2 : run p2 = false) (h3 : run p3 = false) : packPass qp1 1 13 1 m0 = true := by
  have eqn : clipped = run := by
    unfold clipped
    rw [pruneEq h3,pruneEq h2,pruneEq h1,pruneEq h0]
  have hc := cutOnly
  rw [eqn,liftOk] at hc
  change chk [] qp1 1 13 1 (2^132) 0 = false at hc
  simpa only [packPass,m0,List.all_cons,List.all_nil,Bool.and_true,Bool.not_eq_true'] using hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf0 : run p0 = false := by decide +kernel
namespace Deep
abbrev G := pL (qp1.map fun _ => 16)
noncomputable def reduced (p : Key) : Bool :=
  let (l,m,g,K,f,k,t,z) := p.1
  if K == 0 then look l m g f k t z (p.2.map dec) else look1 l m g K f k t z (p.2.map dec)
noncomputable def pick (F : Key → Bool) (K f k t z : Nat) (v : List W) := F ((lz 1,mz 1,G,K,f,k,t,z),v.map enc)
lemma pick0 : pick reduced 0 13 = look (lz 1) (mz 1) G 13 := by
  funext k t z v
  change look (lz 1) (mz 1) G 13 k t z ((v.map enc).map dec) = _
  rw [roundTrip]
lemma pick1 : pick reduced 13 12 = look1 (lz 1) (mz 1) G 13 12 := by
  funext k t z v
  change look1 (lz 1) (mz 1) G 13 12 k t z ((v.map enc).map dec) = _
  rw [roundTrip]
noncomputable def nextShape (x : Key) (A B : Nat → Nat → Nat → List W → Bool) : Bool :=
  let (l,m,g,_,_,k,t,z) := x.1
  let v := x.2.map dec
  stepCover (pos t) l v (Bool.rec (motive := fun _ => Bool) (tst (pos t) l (Nat.sub (Nat.succ k) t) v (fun y =>
      Bool.rec (motive := fun _ => Bool) (mv B l m g k t z v y) true
        (node (A (Nat.sub k 1) t) (pos t) l m g (Nat.sub (Nat.sub k t) y) v.length z v pairsS))) true (Nat.ble v.length 1))
lemma unfoldStep (l m g K f k t z : Nat) (v : List Row) :
  run ((l,m,g,K,f+1,k,t,z),v) = nextShape ((l,m,g,K,f+1,k,t,z),v) (look1 l m g K f) (look l m g K) := rfl
set_option maxRecDepth 100000 in
lemma normalized : run p1 = nextShape p1 (look1 (lz 1) (mz 1) G 13 12) (look (lz 1) (mz 1) G 13) := unfoldStep (lz 1) (mz 1) G 13 12 12 1 d31 [w0,w1,w2,w8,w3,w4,w5,w6]
def big0 : Nat := chunks [0x39c652946728d232,0x529467394a7294e3,0xad6bdab5b5ad494e,0x5274ad694a5715ad,0x9d695a5294a5274a,0x3a5295a56b3a5a94,0x2b]
def big1 : Nat := chunks [0x39c652946728d232,0x529467394a7294e3,0xad6bdab5b5ad494e,0xd674ad694a5715ad,0x9d2749ce74ad695a,0x49d295a56b3a5a94,0x2b]
def big2 : Nat := chunks [0x29c651946528ce12,0x729ca7394a5294e3,0x294c5ab5b56d59d2,0xd694ad674a52d49d,0x9d2749ce75ad694a,0x5adab7b5ab3a5694,0x2f]
def big3 : Nat := chunks [0x29c651946528ce12,0x729ca7394a5294e3,0x294c5ab5b56d59d2,0x5294ad674a52d3a5,0xa56959d294a5274a,0x5adab7b5ab3a5694,0x2f]
def big4 : Nat := chunks [0x39c6318c2728d232,0x529467294a7294a3,0xad6bdab4b5ad494a,0xce74ad294a5715a5,0x9d675a52939ce539,0x39d295a56b2a5a94,0x2b]
def big5 : Nat := chunks [0x39c652946728d232,0x739ca528c6518ce3,0xad6c56b5b5ad49d2,0xd693ad694a5af5ad,0x9d2749ce75a5695a,0x5adad7b529195252,0x2d]
def big6 : Nat := chunks [0x39c652946728d232,0x52946528c6518ce3,0xad6bd6b5b5ad394e,0xd673ad694a56f5ad,0x9d295a5294a5695a,0x39d295a527195252,0x2b]
def big7 : Nat := chunks [0x2946518c6518ca11,0x7294a738ca5194e3,0x294b5273a52959d2,0x5694ad673a52d39d,0xa56959ce95ad694a,0x5adab6b5ab3a5674,0x2f]
def big8 : Nat := chunks [0x3946528c6718ce31,0x528c6738ca7194e3,0xab6b5273a529494e,0x5674ad693a5715ad,0x9d695a4e94ad695a,0x39d295a56b3a5a74,0x2b]
def big9 : Nat := chunks [0x39c6318c2728d232,0x739ca7294a7294a3,0xad6c5ab4b5ad59ce,0xce73a52739db15a5,0xa5675a52939ce739,0x5a5ad7b5ab2a5a94,0x2f]
def big10 : Nat := chunks [0x3946528c6718ce31,0x7394a738ca7194e3,0xab6b5293a52959d2,0x5694ad693a5b15ad,0x9d2749ce75ad695a,0x5adad6b5ab3a5a74,0x2f]
def big11 : Nat := chunks [0x29c651946528ce12,0x519467394a5294e3,0x294bdab5b56d494e,0xd674ad674a52d39d,0x9d6959d294ad694a,0x39d295a56b3a5694,0x2b]
def big12 : Nat := chunks [0x3946528c6718ce31,0x7394a738ca7194e3,0xab6b5274a52959d2,0x5294ad693a5b15ad,0xa5695a4e94a5274a,0x5adad6b5ab3a5a74,0x2f]
def big13 : Nat := chunks [0x39c6318c2728d232,0x739ca518c6518ca3,0xad6c56b4b5ad49ce,0xce93ad294a5af5a5,0xa5275a52939ce539,0x5a5ad7b527195252,0x2d]
def big14 : Nat := chunks [0x294252946728d232,0x529465394a7294a1,0xad6bda95b5ad48ce,0xd674a5694a5714ad,0x94e5394a54ad295a,0x39d295a5693a5a94,0x2b]
def big15 : Nat := chunks [0x394631842718ce31,0x7394a728ca7194a3,0xab6b5273a52959ce,0xce94ad293a5b15a5,0xa5675a4e939ce539,0x5a5ad6b5ab2a5a74,0x2f]
def big16 : Nat := chunks [0x3946328c65084e31,0x5394a738467194e1,0x6b6b5273a52959d2,0x56529ce5295b15ad,0xa5694a4e95ad675a,0x5ad6d6b5ab39da74,0x2f]
def big17 : Nat := chunks [0x294252946728d232,0x739ca328c6518ca1,0xad6c5695b5ad4952,0xd693a5694a5af4ad,0x94e5394a55a5295a,0x4adad7b527195252,0x2d]
def big18 : Nat := chunks [0x38c652846708ca30,0x738ca318423084e3,0xa96bd294ad6b39d2,0xd692ad692a5ad5ad,0xa4e95a4a959d6959,0x5adad5b56929d653,0x2b]
def big19 : Nat := chunks [0x28c2528c6718ce31,0x7394a538ca7194a1,0xab6b5273a5295952,0x5694a5693a5b14ad,0x94e5394a55ad295a,0x4adad6b5a93a5a74,0x2f]
def big20 : Nat := chunks [0x29c6319463184e12,0x529ca738c65294e1,0x294c5ab5ad6d59d2,0xd6529ce52952d39d,0xa56949d295ad674a,0x5ad6b7b5ab39d694,0x2f]
def big21 : Nat := chunks [0x29c6308c2528ce12,0x729ca7294a5294a3,0x294c5ab4b56d59ce,0xce94ad274a52d39d,0xa56759d2939ce539,0x5a5ab7b5ab2a5694,0x2f]
def big22 : Nat := chunks [0x29c651946528ce12,0x729ca528c6318ce3,0x294c56b5b56d49d2,0xd693ad674a52d39d,0xa52959d295a5694a,0x5adab7b527195252,0x2d]
def big23 : Nat := chunks [0x39c6118c25185232,0x539ca728c67294a1,0x6d6c5ab4adad59ce,0xce529ce5295b15a5,0xa5674a52939ce539,0x5a56d7b5ab29da94,0x2f]
noncomputable def row0 : Row := enc (opW true (dec w0) (dec w6))
noncomputable def row1 : Row := enc (opW true (dec w3) (dec w4))
noncomputable def row2 : Row := enc (opW true (dec w4) (dec w6))
noncomputable def row3 : Row := enc (opW true (dec w1) (dec w3))
noncomputable def row4 : Row := enc (opW true (dec w0) (dec w1))
noncomputable def row5 : Row := enc (opW true (dec w2) (dec w4))
noncomputable def row6 : Row := enc (opW true (dec w0) (dec w2))
noncomputable def row7 : Row := enc (opW true (dec w5) (dec w6))
noncomputable def row8 : Row := enc (opW true (dec w2) (dec w3))
noncomputable def row9 : Row := enc (opW true (dec w0) (dec w4))
noncomputable def row10 : Row := enc (opW true (dec w2) (dec w6))
noncomputable def row11 : Row := enc (opW true (dec w1) (dec w6))
noncomputable def row12 : Row := enc (opW true (dec w2) (dec w5))
noncomputable def row13 : Row := enc (opW false (dec w1) (dec w2))
noncomputable def row14 : Row := enc (opW true (dec w4) (dec w5))
noncomputable def row15 : Row := enc (opW true (dec w1) (dec w4))
noncomputable def hot0 : Key := ((lz 1,mz 1,G,13,12,11,1,big0),[row0,w0,w1,w2,w8,w3,w4,w5])
noncomputable def hot1 : Key := ((lz 1,mz 1,G,13,12,11,1,big1),[w10,w0,w1,w2,w8,w4,w5,w6])
noncomputable def hot2 : Key := ((lz 1,mz 1,G,13,12,11,1,big2),[w0,w1,w2,row1,w8,w4,w5,w6])
noncomputable def hot3 : Key := ((lz 1,mz 1,G,13,12,11,1,big3),[w0,w1,w2,w8,w3,row2,w4,w5])
noncomputable def hot4 : Key := ((lz 1,mz 1,G,13,12,11,1,big4),[row0,w0,w1,w2,w8,w3,w4,w5,w6])
noncomputable def hot5 : Key := ((lz 1,mz 1,G,13,12,11,1,big5),[w0,row3,w1,w2,w8,w4,w5,w6])
noncomputable def hot6 : Key := ((lz 1,mz 1,G,13,12,11,1,big6),[row4,w0,w1,w2,w8,w3,w4,w5,w6])
noncomputable def hot7 : Key := ((lz 1,mz 1,G,13,12,11,1,big7),[w0,w1,row5,w2,w8,w3,w4,w5,w6])
noncomputable def hot8 : Key := ((lz 1,mz 1,G,13,12,11,1,big8),[row6,w0,w1,w2,w8,w3,w4,w5,w6])
noncomputable def hot9 : Key := ((lz 1,mz 1,G,13,12,11,1,big9),[w0,w1,w2,w8,w3,w4,row7,w6])
noncomputable def hot10 : Key := ((lz 1,mz 1,G,13,12,11,1,big10),[w0,w1,row8,w2,w8,w4,w5,w6])
noncomputable def hot11 : Key := ((lz 1,mz 1,G,13,12,11,1,big11),[row9,w0,w1,w2,w8,w3,w4,w5,w6])
noncomputable def hot12 : Key := ((lz 1,mz 1,G,13,12,11,1,big12),[w0,w1,row10,w2,w8,w3,w4,w5])
noncomputable def hot13 : Key := ((lz 1,mz 1,G,13,12,11,1,big13),[w0,row11,w1,w2,w8,w3,w4,w5,w6])
noncomputable def hot14 : Key := ((lz 1,mz 1,G,13,12,11,1,big14),[w10,w0,w1,w2,w8,w3,w4,w5,w6])
noncomputable def hot15 : Key := ((lz 1,mz 1,G,13,12,11,1,big15),[w0,w1,row10,w2,w8,w3,w4,w5,w6])
noncomputable def hot16 : Key := ((lz 1,mz 1,G,13,12,11,1,big16),[w0,w1,row12,w2,w8,w3,w4,w5,w6])
noncomputable def hot17 : Key := ((lz 1,mz 1,G,13,12,11,1,big17),[w0,row3,w1,w2,w8,w3,w4,w5,w6])
noncomputable def hot18 : Key := ((lz 1,mz 1,G,13,12,11,1,big18),[w0,w1,w2,w8,w3,w4,w5,w6,row13])
noncomputable def hot19 : Key := ((lz 1,mz 1,G,13,12,11,1,big19),[w0,w1,row8,w2,w8,w3,w4,w5,w6])
noncomputable def hot20 : Key := ((lz 1,mz 1,G,13,12,11,1,big20),[w0,w1,w2,w8,w3,row14,w4,w5,w6])
noncomputable def hot21 : Key := ((lz 1,mz 1,G,13,12,11,1,big21),[w0,w1,w2,w8,w3,row2,w4,w5,w6])
noncomputable def hot22 : Key := ((lz 1,mz 1,G,13,12,11,1,big22),[w0,row15,w1,w2,w8,w3,w4,w5,w6])
noncomputable def hot23 : Key := ((lz 1,mz 1,G,13,12,11,1,big23),[w0,w1,w2,w8,w3,w4,row7,w5,w6])
noncomputable def cool := prune hot0 (prune hot1 (prune hot2 (prune hot3 (prune hot4 (prune hot5 (prune hot6 (prune hot7 (prune hot8 (prune hot9 (prune hot10 (prune hot11 (prune hot12 (prune hot13 (prune hot14 (prune hot15 (prune hot16 (prune hot17 (prune hot18 (prune hot19 (prune hot20 (prune hot21 (prune hot22 (prune hot23 (reduced))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma coolOnly : nextShape p1 (pick cool 13 12) (pick cool 0 13) = false := by decide +kernel
set_option maxRecDepth 100000 in
lemma glue (h0 : reduced hot0 = false) (h1 : reduced hot1 = false) (h2 : reduced hot2 = false) (h3 : reduced hot3 = false) (h4 : reduced hot4 = false) (h5 : reduced hot5 = false) (h6 : reduced hot6 = false) (h7 : reduced hot7 = false) (h8 : reduced hot8 = false) (h9 : reduced hot9 = false) (h10 : reduced hot10 = false) (h11 : reduced hot11 = false) (h12 : reduced hot12 = false) (h13 : reduced hot13 = false) (h14 : reduced hot14 = false) (h15 : reduced hot15 = false) (h16 : reduced hot16 = false) (h17 : reduced hot17 = false) (h18 : reduced hot18 = false) (h19 : reduced hot19 = false) (h20 : reduced hot20 = false) (h21 : reduced hot21 = false) (h22 : reduced hot22 = false) (h23 : reduced hot23 = false) : run p1 = false := by
  have he : cool = reduced := by
    unfold cool
    rw [pruneEq h23,pruneEq h22,pruneEq h21,pruneEq h20,pruneEq h19,pruneEq h18,pruneEq h17,pruneEq h16,pruneEq h15,pruneEq h14,pruneEq h13,pruneEq h12,pruneEq h11,pruneEq h10,pruneEq h9,pruneEq h8,pruneEq h7,pruneEq h6,pruneEq h5,pruneEq h4,pruneEq h3,pruneEq h2,pruneEq h1,pruneEq h0]
  have hc := coolOnly
  rw [he,pick0,pick1] at hc
  exact normalized.trans hc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch0 : reduced hot0 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch6 : reduced hot6 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch12 : reduced hot12 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch18 : reduced hot18 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch1 : reduced hot1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch7 : reduced hot7 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch13 : reduced hot13 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch19 : reduced hot19 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch2 : reduced hot2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch8 : reduced hot8 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch14 : reduced hot14 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch20 : reduced hot20 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch3 : reduced hot3 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch9 : reduced hot9 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch15 : reduced hot15 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch21 : reduced hot21 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch4 : reduced hot4 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch10 : reduced hot10 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch16 : reduced hot16 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch22 : reduced hot22 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch5 : reduced hot5 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch11 : reduced hot11 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch17 : reduced hot17 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ch23 : reduced hot23 = false := by decide +kernel
end Deep
lemma leaf1 : run p1 = false := Deep.glue Deep.ch0 Deep.ch1 Deep.ch2 Deep.ch3 Deep.ch4 Deep.ch5 Deep.ch6 Deep.ch7 Deep.ch8 Deep.ch9 Deep.ch10 Deep.ch11 Deep.ch12 Deep.ch13 Deep.ch14 Deep.ch15 Deep.ch16 Deep.ch17 Deep.ch18 Deep.ch19 Deep.ch20 Deep.ch21 Deep.ch22 Deep.ch23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf2 : run p2 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma leaf3 : run p3 = false := by decide +kernel
end PinCells
lemma n46 : packPass qp1 1 13 1 m0 = true := PinCells.reduction PinCells.leaf0 PinCells.leaf1 PinCells.leaf2 PinCells.leaf3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n47 : packPass qp1 1 13 1 m2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n48 : packPass qp1 1 13 1 m6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n49 : packPass qp1 1 13 1 m4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n50 : packPass qp1 1 13 1 m1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n51 : packPass qp1 1 13 1 m3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n52 : packPass qp1 1 13 1 m7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n53 : packPass qp1 1 13 1 m5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n54 : packPass qp1 1 13 1 m9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n55 : packPass qp1 1 13 1 m8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n56 : packPass qp1 1 13 1 m11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n57 : packPass qp1 1 13 1 m10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n58 : packPass qp1 1 13 1 m24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n59 : packPass qp1 1 13 1 m30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n60 : packPass qp1 1 13 1 m14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n61 : packPass qp1 1 13 1 m19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n62 : packPass qp1 1 13 1 m31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n63 : packPass qo2 2 12 0 m31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n64 : packPass qo2 2 12 0 m32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n65 : packPass qo2 2 12 0 m33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n66 : packPass qo2 2 12 0 m34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n67 : packPass qo2 2 12 0 m35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n68 : packPass qo2 2 12 0 m2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n69 : packPass qo2 2 12 0 m36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n70 : packPass qo2 2 12 0 m37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n71 : packPass qo2 2 12 0 m38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n72 : packPass qo2 2 12 0 m39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n73 : packPass qo2 2 12 0 m40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n74 : packPass qo2 2 12 0 m41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n75 : packPass qo2 2 12 0 m42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n76 : packPass qo2 2 12 0 m43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n77 : packPass qo2 2 12 0 m44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n78 : packPass qo2 2 12 0 m45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n79 : packPass qo2 2 12 0 m46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n80 : packPass qo2 2 12 1 m32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n81 : packPass qo2 2 12 1 m35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n82 : packPass qo2 2 12 1 m47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n83 : packPass qo2 2 12 1 m48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n84 : packPass qo2 2 12 1 m49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n85 : packPass qo2 2 12 1 m50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n86 : packPass qo2 2 12 1 m51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n87 : packPass qo2 2 12 1 m52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n88 : packPass qo2 2 12 1 m53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n89 : packPass qo2 2 12 1 m54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n90 : packPass qo2 2 12 2 m55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n91 : packPass qo2 2 12 2 m56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n92 : packPass qo2 2 12 2 m57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n93 : packPass qo2 2 12 2 m58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n94 : packPass qo2 2 12 2 m59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n95 : packPass qo2 2 12 3 m60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n96 : packPass qo2 2 12 3 m61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n97 : packPass qo2 2 12 3 m62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n98 : packPass qo2 2 12 4 m55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n99 : packPass qo2 2 12 4 m63 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n100 : packPass qo2 2 12 4 m64 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n101 : packPass qo2 2 12 4 m65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n102 : packPass qo2 2 12 5 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n103 : packPass qo2 2 12 6 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n104 : packPass qo2 2 12 7 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n105 : packPass qo2 2 12 8 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n106 : packPass qo2 2 12 9 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n107 : packPass qo2 2 12 10 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n108 : packPass qo2 2 12 11 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n109 : packPass qo2 2 12 12 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n110 : packPass qp2 2 13 1 m31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n111 : packPass qp2 2 13 1 m32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n112 : packPass qp2 2 13 1 m37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n113 : packPass qp2 2 13 1 m34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n114 : packPass qp2 2 13 1 m2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n115 : packPass qp2 2 13 1 m35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n116 : packPass qp2 2 13 1 m38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n117 : packPass qp2 2 13 1 m33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n118 : packPass qp2 2 13 1 m41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n119 : packPass qp2 2 13 1 m43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n120 : packPass qp2 2 13 1 m39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n121 : packPass qp2 2 13 1 m40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n122 : packPass qp2 2 13 1 m42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n123 : packPass qp2 2 13 1 m36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n124 : packPass qp2 2 13 1 m44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n125 : packPass qp2 2 13 1 m66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n126 : packPass qp2 2 13 1 m14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n127 : packPass qp2 2 13 1 m67 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n128 : packPass qp2 2 13 1 m9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n129 : packPass qp2 2 13 1 m68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n130 : packPass qp2 2 13 1 m55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n131 : packPass qo4 4 12 0 m69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n132 : packPass qo4 4 12 0 m70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n133 : packPass qo4 4 12 0 m71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n134 : packPass qo4 4 12 0 m72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n135 : packPass qo4 4 12 0 m31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n136 : packPass qo4 4 12 0 m6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n137 : packPass qo4 4 12 0 m73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n138 : packPass qo4 4 12 0 m5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n139 : packPass qo4 4 12 0 m74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n140 : packPass qo4 4 12 0 m33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n141 : packPass qo4 4 12 0 m75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n142 : packPass qo4 4 12 0 m0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n143 : packPass qo4 4 12 0 m76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n144 : packPass qo4 4 12 0 m77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n145 : packPass qo4 4 12 0 m42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n146 : packPass qo4 4 12 0 m7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n147 : packPass qo4 4 12 0 m78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n148 : packPass qo4 4 12 0 m79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n149 : packPass qo4 4 12 0 m80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n150 : packPass qo4 4 12 0 m81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n151 : packPass qo4 4 12 1 m71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n152 : packPass qo4 4 12 1 m70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n153 : packPass qo4 4 12 1 m82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n154 : packPass qo4 4 12 1 m83 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n155 : packPass qo4 4 12 1 m84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n156 : packPass qo4 4 12 1 m85 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n157 : packPass qo4 4 12 1 m86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n158 : packPass qo4 4 12 1 m87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n159 : packPass qo4 4 12 1 m88 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n160 : packPass qo4 4 12 1 m89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n161 : packPass qo4 4 12 2 m90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n162 : packPass qo4 4 12 2 m91 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n163 : packPass qo4 4 12 2 m92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n164 : packPass qo4 4 12 2 m93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n165 : packPass qo4 4 12 2 m0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n166 : packPass qo4 4 12 3 m94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n167 : packPass qo4 4 12 3 m95 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n168 : packPass qo4 4 12 3 m96 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n169 : packPass qo4 4 12 3 m97 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n170 : packPass qo4 4 12 4 m98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n171 : packPass qo4 4 12 4 m99 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n172 : packPass qo4 4 12 4 m100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n173 : packPass qo4 4 12 4 m78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n174 : packPass qo4 4 12 5 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n175 : packPass qo4 4 12 6 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n176 : packPass qo4 4 12 7 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n177 : packPass qo4 4 12 8 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n178 : packPass qo4 4 12 9 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n179 : packPass qo4 4 12 10 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n180 : packPass qo4 4 12 11 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n181 : packPass qo4 4 12 12 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n182 : packPass qp4 4 13 1 m71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n183 : packPass qp4 4 13 1 m69 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n184 : packPass qp4 4 13 1 m70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n185 : packPass qp4 4 13 1 m31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n186 : packPass qp4 4 13 1 m5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n187 : packPass qp4 4 13 1 m7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n188 : packPass qp4 4 13 1 m6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n189 : packPass qp4 4 13 1 m74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n190 : packPass qp4 4 13 1 m76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n191 : packPass qp4 4 13 1 m101 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n192 : packPass qp4 4 13 1 m33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n193 : packPass qp4 4 13 1 m75 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n194 : packPass qp4 4 13 1 m73 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n195 : packPass qp4 4 13 1 m72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n196 : packPass qp4 4 13 1 m79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n197 : packPass qp4 4 13 1 m0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n198 : packPass qp4 4 13 1 m42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n199 : packPass qp4 4 13 1 m81 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n200 : packPass qp4 4 13 1 m78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n201 : packPass qp4 4 13 1 m80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n202 : packPass qp4 4 13 1 m94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n203 : packPass qo16 16 12 0 m102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n204 : packPass qo16 16 12 0 m103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n205 : packPass qo16 16 12 0 m76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n206 : packPass qo16 16 12 0 m104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n207 : packPass qo16 16 12 0 m105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n208 : packPass qo16 16 12 0 m106 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n209 : packPass qo16 16 12 0 m8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n210 : packPass qo16 16 12 0 m107 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n211 : packPass qo16 16 12 0 m108 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n212 : packPass qo16 16 12 0 m109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n213 : packPass qo16 16 12 0 m71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n214 : packPass qo16 16 12 0 m30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n215 : packPass qo16 16 12 0 m110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n216 : packPass qo16 16 12 0 m0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n217 : packPass qo16 16 12 0 m111 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n218 : packPass qo16 16 12 0 m112 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n219 : packPass qo16 16 12 0 m113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n220 : packPass qo16 16 12 0 m38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n221 : packPass qo16 16 12 0 m11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n222 : packPass qo16 16 12 0 m114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n223 : packPass qo16 16 12 1 m76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n224 : packPass qo16 16 12 1 m104 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n225 : packPass qo16 16 12 1 m105 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n226 : packPass qo16 16 12 1 m103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n227 : packPass qo16 16 12 1 m102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n228 : packPass qo16 16 12 1 m8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n229 : packPass qo16 16 12 1 m71 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n230 : packPass qo16 16 12 1 m109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n231 : packPass qo16 16 12 1 m115 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n232 : packPass qo16 16 12 1 m116 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n233 : packPass qo16 16 12 1 m117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n234 : packPass qo16 16 12 1 m118 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n235 : packPass qo16 16 12 1 m119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n236 : packPass qo16 16 12 1 m120 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n237 : packPass qo16 16 12 2 m121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n238 : packPass qo16 16 12 2 m122 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n239 : packPass qo16 16 12 2 m123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n240 : packPass qo16 16 12 2 m124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n241 : packPass qo16 16 12 2 m125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n242 : packPass qo16 16 12 2 m126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n243 : packPass qo16 16 12 2 m127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n244 : packPass qo16 16 12 3 m121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n245 : packPass qo16 16 12 3 m128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n246 : packPass qo16 16 12 3 m129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n247 : packPass qo16 16 12 3 m130 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n248 : packPass qo16 16 12 4 m121 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n249 : packPass qo16 16 12 4 m131 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n250 : packPass qo16 16 12 4 m132 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n251 : packPass qo16 16 12 4 m133 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n252 : packPass qo16 16 12 5 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n253 : packPass qo16 16 12 6 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n254 : packPass qo16 16 12 7 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n255 : packPass qo16 16 12 8 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n256 : packPass qo16 16 12 9 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n257 : packPass qo16 16 12 10 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n258 : packPass qo16 16 12 11 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n259 : packPass qo16 16 12 12 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n282 : packPass qo0 0 14 0 m136 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n283 : packPass qo0 0 14 0 m137 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n284 : packPass qo0 0 14 0 m138 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n285 : packPass qo0 0 14 0 m139 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n286 : packPass qo0 0 14 1 m140 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n287 : packPass qo0 0 14 1 m141 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n288 : packPass qo0 0 14 1 m142 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n289 : packPass qo0 0 14 1 m143 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n290 : packPass qo0 0 14 1 m74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n291 : packPass qo0 0 14 2 m144 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n292 : packPass qo0 0 14 2 m145 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n293 : packPass qo0 0 14 2 m146 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n294 : packPass qo0 0 14 2 m147 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n295 : packPass qo0 0 14 2 m148 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n296 : packPass qo0 0 14 3 m149 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n297 : packPass qo0 0 14 3 m150 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n298 : packPass qo0 0 14 3 m151 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n299 : packPass qo0 0 14 3 m152 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n300 : packPass qo0 0 14 4 m153 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n301 : packPass qo0 0 14 4 m154 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n302 : packPass qo0 0 14 4 m155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n303 : packPass qo0 0 14 4 m156 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n304 : packPass qo0 0 14 5 m157 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n305 : packPass qo0 0 14 5 m158 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n306 : packPass qo0 0 14 5 m159 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n307 : packPass qo0 0 14 5 m160 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n308 : packPass qo0 0 14 6 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n309 : packPass qo0 0 14 7 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n310 : packPass qo0 0 14 8 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n311 : packPass qo0 0 14 9 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n312 : packPass qo0 0 14 10 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n313 : packPass qo0 0 14 11 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n314 : packPass qo0 0 14 12 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n315 : packPass qo0 0 14 13 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma n316 : packPass qo0 0 14 14 m29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut0 : packPass qt 0 15 1 u0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut1 : packPass qt 0 15 1 u1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut2 : packPass qt 0 15 1 u2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut3 : packPass qt 0 15 1 u3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut4 : packPass qt 0 15 1 u4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut5 : packPass qt 0 15 1 u5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut6 : packPass qt 0 15 1 u6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut7 : packPass qt 0 15 1 u7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut8 : packPass qt 0 15 1 u8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut9 : packPass qt 0 15 1 u9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut10 : packPass qt 0 15 1 u10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut11 : packPass qt 0 15 1 u11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cut12 : packPass qt 0 15 1 u12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1 : Imp [] 1 13 := ro1 (prependO (e := (3,9)) c3.1 (prependO (e := (5,10)) c5.1 (prependO (e := (7,6)) c7.1 (prependO (e := (9,10)) c9.1 (prependO (e := (11,8)) c11.1 (prependO (e := (13,7)) c13.1 (prependO (e := (17,9)) c17.1 (prependO (e := (19,7)) c19.1 (prependO (e := (21,7)) c21.1 (prependO (e := (25,7)) c25.1 (prependO (e := (33,9)) c33.1 (prependO (e := (35,6)) c35.1 (prependO (e := (37,6)) c37.1 (prependO (e := (41,8)) c41.1 (prependO (e := (49,5)) c49.1 (prependO (e := (65,9)) c65.1 (prependO (e := (67,8)) c67.1 (prependO (e := (69,7)) c69.1 (prependO (e := (73,8)) c73.1 (prependO (e := (81,6)) c81.1 (prependO (e := (97,6)) c97.1 (prependO (e := (129,9)) c129.1 (prependO (e := (131,7)) c131.1 (prependO (e := (133,7)) c133.1 (prependO (e := (137,7)) c137.1 (prependO (e := (145,5)) c145.1 (prependO (e := (161,6)) c161.1 (prependO (e := (193,5)) c193.1 (prependO (e := (513,5)) c513.1 (prependO (e := (517,4)) c517.1 (prependO (e := (521,4)) c521.1 (prependO (e := (529,4)) c529.1 (prependO (e := (545,4)) c545.1 (prependO (e := (577,4)) c577.1 (prependO (e := (641,2)) c641.1 (prependO (e := (1025,5)) c1025.1 (prependO (e := (1027,4)) c1027.1 (prependO (e := (1033,4)) c1033.1 (prependO (e := (1041,4)) c1041.1 (prependO (e := (1057,4)) c1057.1 (prependO (e := (1089,2)) c1089.1 (prependO (e := (1153,4)) c1153.1 (prependO (e := (2049,7)) c2049.1 (prependO (e := (2051,6)) c2051.1 (prependO (e := (2053,6)) c2053.1 (prependO (e := (2065,4)) c2065.1 (prependO (e := (2081,4)) c2081.1 (prependO (e := (2113,6)) c2113.1 (prependO (e := (2177,6)) c2177.1 (prependO (e := (4097,4)) c4097.1 (prependO (e := (4099,3)) c4099.1 (prependO (e := (4101,3)) c4101.1 (prependO (e := (4105,4)) c4105.1 (prependO (e := (4129,3)) c4129.1 (prependO (e := (4161,3)) c4161.1 (prependO (e := (4225,3)) c4225.1 (prependO (e := (8193,5)) c8193.1 (prependO (e := (8195,4)) c8195.1 (prependO (e := (8197,4)) c8197.1 (prependO (e := (8201,3)) c8201.1 (prependO (e := (8209,4)) c8209.1 (prependO (e := (8257,3)) c8257.1 (prependO (e := (8321,4)) c8321.1 (prependO (e := (16385,7)) c16385.1 (prependO (e := (16387,6)) c16387.1 (prependO (e := (16389,4)) c16389.1 (prependO (e := (16393,6)) c16393.1 (prependO (e := (16401,6)) c16401.1 (prependO (e := (16417,4)) c16417.1 (prependO (e := (16513,4)) c16513.1 (prependO (e := (32769,5)) c32769.1 (prependO (e := (32771,3)) c32771.1 (prependO (e := (32773,4)) c32773.1 (prependO (e := (32777,4)) c32777.1 (prependO (e := (32785,4)) c32785.1 (prependO (e := (32801,4)) c32801.1 (prependO (e := (32833,3)) c32833.1 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 n41 n42 n43 n44 n45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p1 : ImpB [] 1 14 1 := rp1 o1 (prependP (e := (3,10)) c3.2 (prependP (e := (5,11)) c5.2 (prependP (e := (7,7)) c7.2 (prependP (e := (9,11)) c9.2 (prependP (e := (11,9)) c11.2 (prependP (e := (13,8)) c13.2 (prependP (e := (17,10)) c17.2 (prependP (e := (19,8)) c19.2 (prependP (e := (21,8)) c21.2 (prependP (e := (25,8)) c25.2 (prependP (e := (33,10)) c33.2 (prependP (e := (35,7)) c35.2 (prependP (e := (37,7)) c37.2 (prependP (e := (41,9)) c41.2 (prependP (e := (49,6)) c49.2 (prependP (e := (65,10)) c65.2 (prependP (e := (67,9)) c67.2 (prependP (e := (69,8)) c69.2 (prependP (e := (73,9)) c73.2 (prependP (e := (75,8)) c75.2 (prependP (e := (81,7)) c81.2 (prependP (e := (97,7)) c97.2 (prependP (e := (129,10)) c129.2 (prependP (e := (131,8)) c131.2 (prependP (e := (133,8)) c133.2 (prependP (e := (137,8)) c137.2 (prependP (e := (145,6)) c145.2 (prependP (e := (161,7)) c161.2 (prependP (e := (193,6)) c193.2 (prependP (e := (513,6)) c513.2 (prependP (e := (517,5)) c517.2 (prependP (e := (521,5)) c521.2 (prependP (e := (529,5)) c529.2 (prependP (e := (545,5)) c545.2 (prependP (e := (577,5)) c577.2 (prependP (e := (641,3)) c641.2 (prependP (e := (1025,6)) c1025.2 (prependP (e := (1027,5)) c1027.2 (prependP (e := (1033,5)) c1033.2 (prependP (e := (1041,5)) c1041.2 (prependP (e := (1057,5)) c1057.2 (prependP (e := (1089,3)) c1089.2 (prependP (e := (1153,5)) c1153.2 (prependP (e := (2049,8)) c2049.2 (prependP (e := (2051,7)) c2051.2 (prependP (e := (2053,7)) c2053.2 (prependP (e := (2065,5)) c2065.2 (prependP (e := (2081,5)) c2081.2 (prependP (e := (2113,7)) c2113.2 (prependP (e := (2177,7)) c2177.2 (prependP (e := (4097,5)) c4097.2 (prependP (e := (4099,4)) c4099.2 (prependP (e := (4101,4)) c4101.2 (prependP (e := (4105,5)) c4105.2 (prependP (e := (4129,4)) c4129.2 (prependP (e := (4161,4)) c4161.2 (prependP (e := (4225,4)) c4225.2 (prependP (e := (8193,6)) c8193.2 (prependP (e := (8195,5)) c8195.2 (prependP (e := (8197,5)) c8197.2 (prependP (e := (8201,4)) c8201.2 (prependP (e := (8209,5)) c8209.2 (prependP (e := (8257,4)) c8257.2 (prependP (e := (8321,5)) c8321.2 (prependP (e := (16385,8)) c16385.2 (prependP (e := (16387,7)) c16387.2 (prependP (e := (16389,5)) c16389.2 (prependP (e := (16393,7)) c16393.2 (prependP (e := (16401,7)) c16401.2 (prependP (e := (16417,5)) c16417.2 (prependP (e := (16513,5)) c16513.2 (prependP (e := (32769,6)) c32769.2 (prependP (e := (32771,4)) c32771.2 (prependP (e := (32773,5)) c32773.2 (prependP (e := (32777,5)) c32777.2 (prependP (e := (32785,5)) c32785.2 (prependP (e := (32801,5)) c32801.2 (prependP (e := (32833,4)) c32833.2 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), ImpB [] e.1 e.2 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) n46 n47 n48 n49 n50 n51 n52 n53 n54 n55 n56 n57 n58 n59 n60 n61 n62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o2 : Imp [] 2 13 := ro2 (prependO (e := (3,9)) c3.1 (prependO (e := (6,9)) c6.1 (prependO (e := (10,9)) c10.1 (prependO (e := (11,8)) c11.1 (prependO (e := (18,10)) c18.1 (prependO (e := (34,9)) c34.1 (prependO (e := (66,10)) c66.1 (prependO (e := (67,8)) c67.1 (prependO (e := (74,8)) c74.1 (prependO (e := (98,8)) c98.1 (prependO (e := (130,9)) c130.1 (prependO (e := (258,5)) c258.1 (prependO (e := (1026,7)) c1026.1 (prependO (e := (2050,7)) c2050.1 (prependO (e := (4098,5)) c4098.1 (prependO (e := (8194,5)) c8194.1 (prependO (e := (16386,7)) c16386.1 (prependO (e := (32770,4)) c32770.1 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2))))))))))))))))))) n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79 n80 n81 n82 n83 n84 n85 n86 n87 n88 n89 n90 n91 n92 n93 n94 n95 n96 n97 n98 n99 n100 n101 n102 n103 n104 n105 n106 n107 n108 n109
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p2 : ImpB [] 2 14 1 := rp2 o2 (prependP (e := (3,10)) c3.2 (prependP (e := (6,10)) c6.2 (prependP (e := (7,7)) c7.2 (prependP (e := (10,10)) c10.2 (prependP (e := (11,9)) c11.2 (prependP (e := (14,7)) c14.2 (prependP (e := (18,11)) c18.2 (prependP (e := (19,8)) c19.2 (prependP (e := (22,8)) c22.2 (prependP (e := (26,8)) c26.2 (prependP (e := (34,10)) c34.2 (prependP (e := (35,7)) c35.2 (prependP (e := (38,7)) c38.2 (prependP (e := (42,7)) c42.2 (prependP (e := (50,8)) c50.2 (prependP (e := (66,11)) c66.2 (prependP (e := (67,9)) c67.2 (prependP (e := (70,8)) c70.2 (prependP (e := (74,9)) c74.2 (prependP (e := (75,8)) c75.2 (prependP (e := (82,8)) c82.2 (prependP (e := (98,9)) c98.2 (prependP (e := (130,10)) c130.2 (prependP (e := (131,8)) c131.2 (prependP (e := (134,7)) c134.2 (prependP (e := (138,7)) c138.2 (prependP (e := (146,8)) c146.2 (prependP (e := (162,8)) c162.2 (prependP (e := (194,8)) c194.2 (prependP (e := (258,6)) c258.2 (prependP (e := (262,4)) c262.2 (prependP (e := (266,5)) c266.2 (prependP (e := (274,4)) c274.2 (prependP (e := (290,5)) c290.2 (prependP (e := (322,5)) c322.2 (prependP (e := (386,5)) c386.2 (prependP (e := (1026,8)) c1026.2 (prependP (e := (1027,5)) c1027.2 (prependP (e := (1034,5)) c1034.2 (prependP (e := (1042,7)) c1042.2 (prependP (e := (1058,7)) c1058.2 (prependP (e := (1090,5)) c1090.2 (prependP (e := (1154,7)) c1154.2 (prependP (e := (2050,8)) c2050.2 (prependP (e := (2051,7)) c2051.2 (prependP (e := (2054,5)) c2054.2 (prependP (e := (2066,5)) c2066.2 (prependP (e := (2082,5)) c2082.2 (prependP (e := (2114,7)) c2114.2 (prependP (e := (2178,7)) c2178.2 (prependP (e := (4098,6)) c4098.2 (prependP (e := (4099,4)) c4099.2 (prependP (e := (4102,5)) c4102.2 (prependP (e := (4106,4)) c4106.2 (prependP (e := (4130,5)) c4130.2 (prependP (e := (4162,5)) c4162.2 (prependP (e := (4226,5)) c4226.2 (prependP (e := (8194,6)) c8194.2 (prependP (e := (8195,5)) c8195.2 (prependP (e := (8198,5)) c8198.2 (prependP (e := (8202,4)) c8202.2 (prependP (e := (8210,5)) c8210.2 (prependP (e := (8258,4)) c8258.2 (prependP (e := (8322,5)) c8322.2 (prependP (e := (16386,8)) c16386.2 (prependP (e := (16387,7)) c16387.2 (prependP (e := (16390,5)) c16390.2 (prependP (e := (16394,7)) c16394.2 (prependP (e := (16402,7)) c16402.2 (prependP (e := (16418,5)) c16418.2 (prependP (e := (16514,5)) c16514.2 (prependP (e := (32770,5)) c32770.2 (prependP (e := (32771,4)) c32771.2 (prependP (e := (32774,4)) c32774.2 (prependP (e := (32778,4)) c32778.2 (prependP (e := (32786,4)) c32786.2 (prependP (e := (32802,4)) c32802.2 (prependP (e := (32834,5)) c32834.2 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), ImpB [] e.1 e.2 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) n110 n111 n112 n113 n114 n115 n116 n117 n118 n119 n120 n121 n122 n123 n124 n125 n126 n127 n128 n129 n130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o4 : Imp [] 4 13 := ro4 (prependO (e := (5,10)) c5.1 (prependO (e := (6,9)) c6.1 (prependO (e := (12,9)) c12.1 (prependO (e := (20,10)) c20.1 (prependO (e := (36,9)) c36.1 (prependO (e := (68,10)) c68.1 (prependO (e := (132,9)) c132.1 (prependO (e := (260,5)) c260.1 (prependO (e := (516,7)) c516.1 (prependO (e := (2052,7)) c2052.1 (prependO (e := (4100,5)) c4100.1 (prependO (e := (8196,5)) c8196.1 (prependO (e := (16388,5)) c16388.1 (prependO (e := (32772,5)) c32772.1 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2))))))))))))))) n131 n132 n133 n134 n135 n136 n137 n138 n139 n140 n141 n142 n143 n144 n145 n146 n147 n148 n149 n150 n151 n152 n153 n154 n155 n156 n157 n158 n159 n160 n161 n162 n163 n164 n165 n166 n167 n168 n169 n170 n171 n172 n173 n174 n175 n176 n177 n178 n179 n180 n181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4 : ImpB [] 4 14 1 := rp4 o4 (prependP (e := (5,11)) c5.2 (prependP (e := (6,10)) c6.2 (prependP (e := (7,7)) c7.2 (prependP (e := (12,10)) c12.2 (prependP (e := (13,8)) c13.2 (prependP (e := (14,7)) c14.2 (prependP (e := (20,11)) c20.2 (prependP (e := (21,8)) c21.2 (prependP (e := (22,8)) c22.2 (prependP (e := (28,7)) c28.2 (prependP (e := (36,10)) c36.2 (prependP (e := (37,7)) c37.2 (prependP (e := (38,7)) c38.2 (prependP (e := (44,7)) c44.2 (prependP (e := (52,8)) c52.2 (prependP (e := (68,11)) c68.2 (prependP (e := (69,8)) c69.2 (prependP (e := (70,8)) c70.2 (prependP (e := (76,8)) c76.2 (prependP (e := (84,8)) c84.2 (prependP (e := (100,8)) c100.2 (prependP (e := (132,10)) c132.2 (prependP (e := (133,8)) c133.2 (prependP (e := (134,7)) c134.2 (prependP (e := (140,7)) c140.2 (prependP (e := (148,7)) c148.2 (prependP (e := (164,9)) c164.2 (prependP (e := (196,8)) c196.2 (prependP (e := (260,6)) c260.2 (prependP (e := (262,4)) c262.2 (prependP (e := (268,5)) c268.2 (prependP (e := (276,4)) c276.2 (prependP (e := (292,5)) c292.2 (prependP (e := (324,5)) c324.2 (prependP (e := (388,5)) c388.2 (prependP (e := (516,8)) c516.2 (prependP (e := (517,5)) c517.2 (prependP (e := (524,5)) c524.2 (prependP (e := (532,7)) c532.2 (prependP (e := (548,7)) c548.2 (prependP (e := (580,7)) c580.2 (prependP (e := (644,5)) c644.2 (prependP (e := (2052,8)) c2052.2 (prependP (e := (2053,7)) c2053.2 (prependP (e := (2054,5)) c2054.2 (prependP (e := (2068,5)) c2068.2 (prependP (e := (2084,5)) c2084.2 (prependP (e := (2116,7)) c2116.2 (prependP (e := (2180,7)) c2180.2 (prependP (e := (4100,6)) c4100.2 (prependP (e := (4101,4)) c4101.2 (prependP (e := (4102,5)) c4102.2 (prependP (e := (4108,4)) c4108.2 (prependP (e := (4132,5)) c4132.2 (prependP (e := (4164,5)) c4164.2 (prependP (e := (4228,5)) c4228.2 (prependP (e := (8196,6)) c8196.2 (prependP (e := (8197,5)) c8197.2 (prependP (e := (8198,5)) c8198.2 (prependP (e := (8204,4)) c8204.2 (prependP (e := (8212,5)) c8212.2 (prependP (e := (8260,4)) c8260.2 (prependP (e := (8324,5)) c8324.2 (prependP (e := (16388,6)) c16388.2 (prependP (e := (16389,5)) c16389.2 (prependP (e := (16390,5)) c16390.2 (prependP (e := (16396,5)) c16396.2 (prependP (e := (16404,5)) c16404.2 (prependP (e := (16420,4)) c16420.2 (prependP (e := (16516,4)) c16516.2 (prependP (e := (32772,6)) c32772.2 (prependP (e := (32773,5)) c32773.2 (prependP (e := (32774,4)) c32774.2 (prependP (e := (32780,5)) c32780.2 (prependP (e := (32788,5)) c32788.2 (prependP (e := (32804,5)) c32804.2 (prependP (e := (32836,4)) c32836.2 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), ImpB [] e.1 e.2 1)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) n182 n183 n184 n185 n186 n187 n188 n189 n190 n191 n192 n193 n194 n195 n196 n197 n198 n199 n200 n201 n202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o16 : Imp [] 16 13 := ro16 (prependO (e := (17,9)) c17.1 (prependO (e := (18,10)) c18.1 (prependO (e := (19,7)) c19.1 (prependO (e := (20,10)) c20.1 (prependO (e := (21,7)) c21.1 (prependO (e := (22,7)) c22.1 (prependO (e := (24,9)) c24.1 (prependO (e := (25,7)) c25.1 (prependO (e := (26,7)) c26.1 (prependO (e := (28,6)) c28.1 (prependO (e := (48,8)) c48.1 (prependO (e := (49,5)) c49.1 (prependO (e := (50,7)) c50.1 (prependO (e := (52,7)) c52.1 (prependO (e := (56,5)) c56.1 (prependO (e := (80,9)) c80.1 (prependO (e := (81,6)) c81.1 (prependO (e := (82,7)) c82.1 (prependO (e := (84,7)) c84.1 (prependO (e := (88,6)) c88.1 (prependO (e := (112,5)) c112.1 (prependO (e := (144,8)) c144.1 (prependO (e := (145,5)) c145.1 (prependO (e := (146,7)) c146.1 (prependO (e := (148,6)) c148.1 (prependO (e := (152,5)) c152.1 (prependO (e := (176,5)) c176.1 (prependO (e := (208,5)) c208.1 (prependO (e := (272,3)) c272.1 (prependO (e := (274,3)) c274.1 (prependO (e := (276,3)) c276.1 (prependO (e := (280,2)) c280.1 (prependO (e := (304,2)) c304.1 (prependO (e := (336,2)) c336.1 (prependO (e := (400,2)) c400.1 (prependO (e := (528,7)) c528.1 (prependO (e := (529,4)) c529.1 (prependO (e := (532,6)) c532.1 (prependO (e := (536,4)) c536.1 (prependO (e := (560,6)) c560.1 (prependO (e := (592,6)) c592.1 (prependO (e := (656,3)) c656.1 (prependO (e := (1040,7)) c1040.1 (prependO (e := (1041,4)) c1041.1 (prependO (e := (1042,6)) c1042.1 (prependO (e := (1048,4)) c1048.1 (prependO (e := (1072,6)) c1072.1 (prependO (e := (1104,3)) c1104.1 (prependO (e := (1168,6)) c1168.1 (prependO (e := (2064,5)) c2064.1 (prependO (e := (2065,4)) c2065.1 (prependO (e := (2066,4)) c2066.1 (prependO (e := (2068,4)) c2068.1 (prependO (e := (2096,2)) c2096.1 (prependO (e := (2128,4)) c2128.1 (prependO (e := (2192,4)) c2192.1 (prependO (e := (8208,5)) c8208.1 (prependO (e := (8209,4)) c8209.1 (prependO (e := (8210,4)) c8210.1 (prependO (e := (8212,4)) c8212.1 (prependO (e := (8216,3)) c8216.1 (prependO (e := (8272,3)) c8272.1 (prependO (e := (8336,4)) c8336.1 (prependO (e := (16400,7)) c16400.1 (prependO (e := (16401,6)) c16401.1 (prependO (e := (16402,6)) c16402.1 (prependO (e := (16404,4)) c16404.1 (prependO (e := (16408,6)) c16408.1 (prependO (e := (16432,4)) c16432.1 (prependO (e := (16528,4)) c16528.1 (prependO (e := (32784,5)) c32784.1 (prependO (e := (32785,4)) c32785.1 (prependO (e := (32786,3)) c32786.1 (prependO (e := (32788,4)) c32788.1 (prependO (e := (32792,4)) c32792.1 (prependO (e := (32816,4)) c32816.1 (prependO (e := (32848,3)) c32848.1 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) n203 n204 n205 n206 n207 n208 n209 n210 n211 n212 n213 n214 n215 n216 n217 n218 n219 n220 n221 n222 n223 n224 n225 n226 n227 n228 n229 n230 n231 n232 n233 n234 n235 n236 n237 n238 n239 n240 n241 n242 n243 n244 n245 n246 n247 n248 n249 n250 n251 n252 n253 n254 n255 n256 n257 n258 n259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o0 : Imp [] 0 15 := ro0 (prependO (e := (1,13)) o1 (prependO (e := (2,13)) o2 (prependO (e := (3,9)) c3.1 (prependO (e := (4,13)) o4 (prependO (e := (5,10)) c5.1 (prependO (e := (6,9)) c6.1 (prependO (e := (8,12)) c8.1 (prependO (e := (9,10)) c9.1 (prependO (e := (10,9)) c10.1 (prependO (e := (12,9)) c12.1 (prependO (e := (16,13)) o16 (prependO (e := (17,9)) c17.1 (prependO (e := (18,10)) c18.1 (prependO (e := (20,10)) c20.1 (prependO (e := (24,9)) c24.1 (prependO (e := (32,12)) c32.1 (prependO (e := (33,9)) c33.1 (prependO (e := (34,9)) c34.1 (prependO (e := (36,9)) c36.1 (prependO (e := (40,9)) c40.1 (prependO (e := (64,12)) c64.1 (prependO (e := (65,9)) c65.1 (prependO (e := (66,10)) c66.1 (prependO (e := (68,10)) c68.1 (prependO (e := (72,9)) c72.1 (prependO (e := (80,9)) c80.1 (prependO (e := (96,9)) c96.1 (prependO (e := (128,11)) c128.1 (prependO (e := (129,9)) c129.1 (prependO (e := (130,9)) c130.1 (prependO (e := (132,9)) c132.1 (prependO (e := (160,9)) c160.1 (prependO (e := (256,6)) c256.1 (prependO (e := (512,8)) c512.1 (prependO (e := (1024,8)) c1024.1 (prependO (e := (2048,8)) c2048.1 (prependO (e := (4096,6)) c4096.1 (prependO (e := (8192,6)) c8192.1 (prependO (e := (16384,8)) c16384.1 (prependO (e := (32768,6)) c32768.1 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), Imp [] e.1 e.2))))))))))))))))))))))))))))))))))))))))) n282 n283 n284 n285 n286 n287 n288 n289 n290 n291 n292 n293 n294 n295 n296 n297 n298 n299 n300 n301 n302 n303 n304 n305 n306 n307 n308 n309 n310 n311 n312 n313 n314 n315 n316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p0 : ImpB [] 0 16 1 := thinRule o0 (prependP (e := (1,14)) p1 (prependP (e := (2,14)) p2 (prependP (e := (3,10)) c3.2 (prependP (e := (4,14)) p4 (prependP (e := (5,11)) c5.2 (prependP (e := (6,10)) c6.2 (prependP (e := (8,13)) c8.2 (prependP (e := (9,11)) c9.2 (prependP (e := (10,10)) c10.2 (prependP (e := (12,10)) c12.2 (prependP (e := (16,13)) c16.2 (prependP (e := (17,10)) c17.2 (prependP (e := (18,11)) c18.2 (prependP (e := (20,11)) c20.2 (prependP (e := (24,10)) c24.2 (prependP (e := (32,13)) c32.2 (prependP (e := (33,10)) c33.2 (prependP (e := (34,10)) c34.2 (prependP (e := (36,10)) c36.2 (prependP (e := (40,10)) c40.2 (prependP (e := (48,9)) c48.2 (prependP (e := (64,13)) c64.2 (prependP (e := (65,10)) c65.2 (prependP (e := (66,11)) c66.2 (prependP (e := (68,11)) c68.2 (prependP (e := (72,10)) c72.2 (prependP (e := (80,10)) c80.2 (prependP (e := (96,10)) c96.2 (prependP (e := (128,12)) c128.2 (prependP (e := (129,10)) c129.2 (prependP (e := (130,10)) c130.2 (prependP (e := (132,10)) c132.2 (prependP (e := (136,9)) c136.2 (prependP (e := (144,9)) c144.2 (prependP (e := (160,10)) c160.2 (prependP (e := (192,9)) c192.2 (prependP (e := (256,7)) c256.2 (prependP (e := (512,9)) c512.2 (prependP (e := (1024,9)) c1024.2 (prependP (e := (2048,9)) c2048.2 (prependP (e := (4096,7)) c4096.2 (prependP (e := (8192,7)) c8192.2 (prependP (e := (16384,9)) c16384.2 (prependP (e := (32768,7)) c32768.2 (by simp : ∀ e ∈ ([] : List (ℕ × ℕ)), ImpB [] e.1 e.2 1))))))))))))))))))))))))))))))))))))))))))))) cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12
end PEqualNP.Outside.L_meta_60109

theorem PEqualNP.Outside.L_meta_60109 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 4, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gs o hg hu hc
  by_cases hn : ∃ v ∈ gs, v.op = .not
  · exact PEqualNP.Outside.L_meta_60109.upper_dominates ⟨gs,o⟩ (PEqualNP.Outside.L_meta_60109.transferPaid PEqualNP.Outside.L_meta_60109.o0 PEqualNP.Outside.L_meta_60109.p0 gs o hg hu hn hc)
  · exact PEqualNP.Outside.L_meta_60109.ofNoNot hg hn hc
