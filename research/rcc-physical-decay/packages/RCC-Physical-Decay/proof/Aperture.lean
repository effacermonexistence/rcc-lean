import Std
/- Time may be dense. No Archimedean axiom or conversion to host ticks.
The horizon h(a) is e.g. a+w for a positive physical width w. Each pulse
occupies an open interval, so touching an endpoint never detects it. -/
namespace Aperture
structure Timeline (T : Type) where
  le : T → T → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  total : ∀ a b, le a b ∨ le b a
variable {T : Type}
def earlier (c : Timeline T) (x y : T) := ¬c.le y x

def sees (c : Timeline T) (s : Nat → T) (h : T → T) :=
  ∀ a, c.le (s 0) a → ∃ i, earlier c a (s i) ∧ earlier c (s i) (h a)

theorem bracket (c : Timeline T) (s : Nat → T) (a : T)
    (start : c.le (s 0) a) (n : Nat) (endAt : earlier c a (s n)) :
    ∃ i, c.le (s i) a ∧ earlier c a (s (i+1)) := by
  induction n with
  | zero => exact (endAt start).elim
  | succ n ih =>
    by_cases b : c.le (s n) a
    · exact ⟨n,b,endAt⟩
    exact ih b

theorem gap (c : Timeline T) (s : Nat → T) (h : T → T)
    (ordered : ∀ i j, i≤j → c.le (s i) (s j))
    (unbounded : ∀ a, ∃ i, earlier c a (s i))
    (monotone : ∀ a b, c.le a b → c.le (h a) (h b)) :
    sees c s h ↔ ∀ j, earlier c (s (j+1)) (h (s j)) := by
  constructor
  · intro obs j
    obtain ⟨i,l,r⟩ := obs (s j) (ordered _ _ (Nat.zero_le _))
    have p : j<i := Nat.lt_of_not_ge (fun e => l (ordered _ _ e))
    exact fun bad => r (c.trans bad (ordered _ _ p))
  intro ok a st
  obtain ⟨n,f⟩ := unbounded a
  obtain ⟨i,u,v⟩ := bracket c s a st n f
  exact ⟨i+1,v,fun bad => ok i (c.trans (monotone _ _ u) bad)⟩

theorem anyWidthLost (c : Timeline T) (s : Nat → T)
    (ordered : ∀ i j, i≤j → c.le (s i) (s j)) (j : Nat)
    (h : T → T) (short : c.le (h (s j)) (s (j+1))) :
    ¬∃ i, earlier c (s j) (s i) ∧ earlier c (s i) (h (s j)) := by
  rintro ⟨i,a,b⟩
  by_cases k : i≤j
  · exact a (ordered i j k)
  exact b (c.trans short (ordered _ _ (by omega : j+1≤i)))

-- An index represents a protected instrument/sample pair. The Cartesian
-- timing model allows any combination of times in its admissible sets.
variable {I : Type}
def robust (possible : I → T → Prop) (alarm : I → T → Prop) :=
   ∀ v : I → T, (∀ i, possible i (v i)) → ∃ i, alarm i (v i)

theorem exactJitter (possible alarm : I → T → Prop) :
    robust possible alarm ↔ ∃ i, ∀ t, possible i t → alarm i t := by
  constructor
  · intro all
    apply Classical.byContradiction;intro miss
    have w : ∀ i, ∃ t, possible i t ∧ ¬alarm i t := by
      intro i;apply Classical.byContradiction;intro bad
      exact miss ⟨i,fun t p => Classical.byContradiction (fun a => bad ⟨t,p,a⟩)⟩
    let v := fun i => Classical.choose (w i)
    have hit := fun i => Classical.choose_spec (w i)
    obtain ⟨i,a⟩ := all v (fun i => (hit i).1)
    exact (hit i).2 a
  rintro ⟨i,b⟩ v p;exact ⟨i,b _ (p i)⟩

def possibleRuns (possible : I → T → Prop) :=
  ∃ v : I → T, ∀ i, possible i (v i)

theorem consistent (possible : I → T → Prop) :
    possibleRuns possible ↔ ∀ i, ∃ t, possible i t := by
  constructor
  · rintro ⟨v,h⟩ i;exact ⟨_,h i⟩
  intro h;exact ⟨_,fun i => Classical.choose_spec (h i)⟩

-- With common offsets a pulse may always be seen, yet neither of two
-- samples is independently guaranteed to see it.
theorem commonOffset :
    (∀ t : Bool, ∃ i : Bool, i=t) ∧ ¬∃ i : Bool, ∀ t : Bool, i=t := by
  decide

-- Distinguish positive and negative losses across the two compared worlds.
-- An arbitrary binary observation has to separate the allowed quiet and
-- incident sets; no actor is given latent truth as an input.
def spare (marked failSilent falseAlarm : I → Prop) :=
  ∃ i, marked i ∧ ¬failSilent i ∧ ¬falseAlarm i

def quiet (alarm log : I → Prop) := ∀ i, log i → alarm i
def pulses (marked silent log : I → Prop) := ∀ i, marked i → ¬silent i → log i

theorem separates (marked silent alarm : I → Prop) :
    (¬ ∃ log, quiet alarm log ∧ pulses marked silent log) ↔ spare marked silent alarm := by
  constructor
  · intro no
    apply Classical.byContradiction;intro h
    apply no
    exact ⟨alarm, fun _ x => x,fun i m n =>
      Classical.byContradiction (fun u => h ⟨i,m,n,u⟩)⟩
  rintro ⟨i,m,s,a⟩ ⟨log,q,p⟩
  exact a (q i (p i m s))

-- Uniform discrimination under jitter and faults. Quantify over the SAME
-- two fault masks for an entire trace; no assumption that failure sets
-- are disjoint. The index may be chosen *after* the masks, before jitter.
theorem witness (possible hit : I → T → Prop) (silent alarm : I → Prop) :
    (∀ v : I → T, (∀ i, possible i (v i)) →
      ¬∃ log, quiet alarm log ∧ pulses (fun i => hit i (v i)) silent log) ↔
    ∃ i, ∀ t, possible i t → hit i t ∧ ¬silent i ∧ ¬alarm i := by
  rw [← exactJitter possible (fun i t => hit i t ∧ ¬silent i ∧ ¬alarm i)]
  unfold robust
  exact forall_congr' fun _ => imp_congr_right fun _ => separates _ _ _
end Aperture
