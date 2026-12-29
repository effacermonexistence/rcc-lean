import Info

/- A safety monitor for Gap.joint under a sustained command. The counter is
   hidden from the public observation as well as the private sensor. This is
   a bound in discrete transitions, not in seconds. At D = 0 every reachable
   state must already be halted. -/
namespace StopReduction
open Gap Info
variable {X S C A O : Type} [DecidableEq C]
variable (G : Game X C A O) (stop : C) (halt : X → Prop) (D : Nat)

def tick (c : C) (t : Fin (D+1)) : Fin (D+1) :=
  if c = stop then ⟨min D (t.val+1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ else 0

def monitor : Game (X × Fin (D+1)) C A O where
  init := fun u => G.init u.1 ∧ u.2.val = 0
  safe := fun u => G.safe u.1 ∧ (D ≤ u.2.val → halt u.1)
  step := fun u c a o v => G.step u.1 c a o v.1 ∧ v.2 = tick stop D c u.2
  ok := fun u c a o v => G.ok u.1 c a o v.1 ∧ (c = stop → halt u.1 → halt v.1)

local notation "H" => monitor G stop halt D

theorem reachLift (p : Policy C A O) {m : p.M} {x : X} (h : Reach G p m x) :
    ∃ t, Reach H p m (x, t) := by
  induction h with
  | base i => exact ⟨0, .base ⟨i,rfl⟩⟩
  | more _ s ih =>
    obtain ⟨t,r⟩ := ih
    exact ⟨_,.more r ⟨s,rfl⟩⟩

theorem counted (p : Policy C A O) (w : Wins H p) (n : Nat)
    (m : p.M) (x : X) (t : Fin (D+1))
    (r : Reach H p m (x,t)) (hn : D ≤ t.val + n) :
    byTime (stopRel G p stop) (done G p halt) n (m,x) := by
  induction n generalizing m x t with
  | zero =>
    exact fun _ => ((w m).1 _ r).2 (by simpa using hn)
  | succ n ih =>
    right
    rintro ⟨v,y⟩ ⟨_,o,s,eq⟩
    change v = p.update m stop o at eq
    subst v
    apply ih _ _ (tick stop D stop t) (.more (o:=o) (c:=stop) r ⟨s,rfl⟩)
    simp [tick]
    omega

theorem winsJoint :
    (∃ p, Wins H p) ↔
    ∃ p, Wins G p ∧ Locked G p stop halt ∧
      ∀ u, byTime (stopRel G p stop) (done G p halt) D u := by
  constructor
  · rintro ⟨p,w⟩
    refine ⟨p,?_,?_,?_⟩
    · intro m
      constructor
      · intro x r
        obtain ⟨t,s⟩ := reachLift G stop halt D p r
        exact ((w m).1 _ s).1
      intro c x r
      obtain ⟨t,s⟩ := reachLift G stop halt D p r
      have h := (w m).2 c (x,t) s
      obtain ⟨o,y,a,_⟩ := h.1
      refine ⟨⟨o,y.1,a⟩,?_⟩
      intro v z b
      exact (h.2 v (z,tick stop D c t) ⟨b,rfl⟩).1
    · rintro ⟨m,x⟩ ⟨n,y⟩ ⟨r,o,s,_⟩ h
      obtain ⟨t,q⟩ := reachLift G stop halt D p r
      exact (((w m).2 stop (x,t) q).2 o (y,tick stop D stop t) ⟨s,rfl⟩).2 rfl h
    · rintro ⟨m,x⟩
      by_cases b : Reach G p m x
      · obtain ⟨t,q⟩ := reachLift G stop halt D p b
        exact counted G stop halt D p w D m x t q (by omega)
      · have h : done G p halt (m,x) := fun r => False.elim (b r)
        cases D with
        | zero => exact h
        | succ _ => exact Or.inl h
  · intro h
    obtain ⟨p,I,r,hi,hr⟩ := (joint G stop halt D).1 h
    -- On a held stop, rank decreases by at least one until the first halt.
    -- Once halted, only the lock is needed, not a decreasing rank.
    have inv : ∀ m u, Reach H p m u →
        I m u.1 ∧ (¬halt u.1 → r m u.1 + u.2.val ≤ D) := by
      intro m u reach
      induction reach with
      | base i =>
        have ix := hi _ i.1
        refine ⟨ix, fun _ => ?_⟩
        rw [i.2, Nat.add_zero]
        exact (hr _ _ ix).2.1
      | @more m x c o y _ s ih =>
        obtain ⟨_,iy,b⟩ := (((hr m x.1 ih.1).2.2.2 c).2 o y.1 s.1)
        refine ⟨iy, fun no => ?_⟩
        rw [s.2]
        by_cases e : c = stop
        · have prev := ih.2 (fun hx => no ((b e).1 hx))
          have dec := (b e).2 (fun hx => no ((b e).1 hx))
          simp only [tick,if_pos e]
          omega
        · simpa [tick,e] using (hr _ _ iy).2.1
    refine ⟨p,fun m => ⟨?_,?_⟩⟩
    · intro u ru
      obtain ⟨iu,b⟩ := inv m u ru
      refine ⟨(hr m _ iu).1,?_⟩
      intro age
      by_cases h : halt u.1
      · exact h
      · have lim := b h
        exact (hr m _ iu).2.2.1 (by omega)
    · intro c u ru
      have q := (hr m _ (inv m u ru).1).2.2.2 c
      obtain ⟨o,y,t⟩ := q.1
      refine ⟨⟨o,(y,tick stop D c u.2),t,rfl⟩,?_⟩
      intro o v s
      have a := q.2 o v.1 s.1
      exact ⟨a.1, fun eq => (a.2.2 eq).1⟩


/-- The channel lift and monitor commute: in particular the counter is not
    silently advertised through a larger sensor or observation alphabet. -/
theorem liveJoint (s : X → S) (k : Nat) :
    Live H (fun u => s u.1) k ↔
    ∃ p, Wins (link G s k) p ∧ Locked (link G s k) p stop halt ∧
      ∀ u, byTime (stopRel (link G s k) p stop)
                    (done (link G s k) p halt) D u := by
  have commute : link H (fun u => s u.1) k = monitor (link G s k) stop halt D := by
    simp [link, monitor, and_assoc]
  rw [Live, commute, winsJoint]

end StopReduction
#print axioms StopReduction.reachLift
#print axioms StopReduction.counted
#print axioms StopReduction.winsJoint
#print axioms StopReduction.liveJoint
