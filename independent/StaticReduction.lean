import Info

/- Finite tables in static.py realize this game with the reachable image of z.
   The bridge itself works on arbitrary types.  The action is a whole decoder
   menu entry: the encoder does not see z, and z is not a delayed observation. -/
namespace StaticReduction
open Gap Info
variable {X S Z A : Type} (s : X → S) (z : X → Z) (R : X → A → Prop)

def menuGame : Game X Unit (Z → A) Unit where
  init := fun _ => True
  safe := fun _ => True
  step := fun x _ _ _ y => y = x
  ok := fun x _ f _ _ => R x (f (z x))

theorem liveIffCode [Nonempty X] (k : Nat) :
    Live (menuGame z R) s k ↔ Code s z R k := by
  constructor
  · intro l
    obtain ⟨W, init, closed⟩ := (dynamic _ _ _).1 l
    obtain ⟨e, d, bound, cont⟩ := (closed _ init).2 ()
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let enc : S → Fin k := fun u =>
      if h : e u < k then ⟨e u, h⟩ else ⟨e (s x₀), bound x₀ trivial⟩
    refine ⟨enc, fun v i => d i.val v, ?_⟩
    intro x
    have b : e (s x) < k := bound x trivial
    have a : R x (d (e (s x)) (z x)) :=
      ((cont (e (s x))).1 x ⟨trivial, rfl⟩).2 () x rfl
    simpa only [enc, dif_pos b] using a
  · rintro ⟨e, d, h⟩
    obtain ⟨x₀⟩ := ‹Nonempty X›
    let dec : Nat → Z → A := fun i v =>
      d v (if b : i < k then ⟨i, b⟩ else e (s x₀))
    apply (dynamic _ _ _).2
    refine ⟨fun _ => True, trivial, fun B _ => ⟨fun _ _ => trivial, fun _ =>
      ⟨fun u => (e u).val, dec, fun x _ => (e (s x)).isLt, ?_⟩⟩⟩
    intro i
    refine ⟨?_, fun _ => trivial⟩
    rintro x ⟨_, rfl⟩
    refine ⟨⟨(), x, rfl⟩, ?_⟩
    intro _ _ _
    change R x (dec (e (s x)).val (z x))
    simpa only [dec, dif_pos (e (s x)).isLt] using h x

theorem liveIffCover [Nonempty X] (k : Nat) :
    Live (menuGame z R) s k ↔ Cover s z R k :=
  (liveIffCode s z R k).trans (coverIff s z R k)

theorem liveStaticPrice [Nonempty X] {k : Nat} (h : Least (Cover s z R) k) (b : Nat) :
    Live (menuGame z R) s (2^b) ↔ bits k ≤ b :=
  (liveIffCode s z R _).trans (staticPrice h b)


/-- The sender may not use the receiver-only criterion.  Encode a whole table of
    criterion responses as the chosen action for each receiver observation. -/
theorem liveIffShared [Nonempty X] {T : Type} (Q : T → X → A → Prop) (k : Nat) :
    Live (menuGame z (fun x (f : T → A) => ∀ t, Q t x (f t))) s k ↔ Shared s z Q k := by
  rw [liveIffCode]
  constructor
  · rintro ⟨e, d, h⟩
    exact ⟨e, fun t v i => d v i t, fun t x => h x t⟩
  · rintro ⟨e, d, h⟩
    exact ⟨e, fun v i t => d t v i, fun x t => h t x⟩

/-- One available symbol is zero communicated bits.  There is then precisely
    ordinary partial-observation control. A default action handles impossible
    histories; the executable schema has at least one action. -/
theorem zeroDynamic {C O : Type} [Nonempty A] (G : Game X C A O) :
    Live G s 1 ↔ ∃ p, Wins G p := by
  rw [dynamic, exactControl]
  constructor
  · rintro ⟨W, hi, hw⟩
    refine ⟨W, hi, fun B hB => ⟨(hw B hB).1, fun c => ?_⟩⟩
    obtain ⟨e, d, b, h⟩ := (hw B hB).2 c
    have eq : part s B e 0 = B := by
      funext x
      apply propext
      exact ⟨fun q => q.1, fun q => ⟨q, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (b x q))⟩⟩
    have t := h 0
    rw [eq] at t
    exact ⟨d 0, t⟩
  · rintro ⟨W, hi, hw⟩
    -- Add every empty belief, even though W need not have been downward closed.
    let W' : Bel X → Prop := fun B => W B ∨ ∀ x, ¬B x
    refine ⟨W', Or.inl hi, ?_⟩
    intro B hB
    rcases hB with b | e
    · refine ⟨(hw B b).1, fun c => ?_⟩
      obtain ⟨a, h, p⟩ := (hw B b).2 c
      refine ⟨fun _ => 0, fun _ => a, fun _ _ => Nat.zero_lt_one, ?_⟩
      intro i
      refine ⟨fun x hx => h x hx.1, fun o => ?_⟩
      cases i with
      | zero =>
        have eq : part s B (fun _ => 0) 0 = B := by
          funext x
          exact propext ⟨fun q => q.1, fun q => ⟨q, rfl⟩⟩
        rw [eq]
        exact Or.inl (p o)
      | succ i =>
        right
        rintro y ⟨x, hx, _⟩
        exact Nat.zero_ne_add_one i hx.2
    · obtain ⟨a⟩ := ‹Nonempty A›
      refine ⟨fun x hx => False.elim (e x hx), fun c => ?_⟩
      refine ⟨fun _ => 0, fun _ => a, fun _ _ => Nat.zero_lt_one,
              fun i => ⟨fun x hx => False.elim (e x hx.1), fun o => ?_⟩⟩
      right
      rintro y ⟨x, hx, _⟩
      exact e x hx.1

end StaticReduction
#print axioms StaticReduction.liveIffCode
#print axioms StaticReduction.liveIffCover
#print axioms StaticReduction.liveStaticPrice
#print axioms StaticReduction.liveIffShared
#print axioms StaticReduction.zeroDynamic
