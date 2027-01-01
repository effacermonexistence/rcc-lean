import Turnover
namespace Switching
open OnlineWindow Mobile Turnover

-- Version index is an arbitrary type, not a bounded counter.
-- If two changes do not preserve the persistent exception set, their
-- evidence MUST be split. Splitting too much can reduce availability.
variable {I : Type}
def recorded (src : I → Source) (front b f : Nat) :=
  ∀ i, restricted b f front (src i)
def aligned (src : I → Source) (width now : Nat) (v : View) :=
  ∀ x, x∈v → ∃ i, fresh width now (src i) x

-- A system can change the proposal, its representation and its
-- additional checks at every tick. The protected rule is not optional.
def decision (b f : Nat) (proposal : Nat → View → Bool) (t : Nat) (v : View) :=
  proposal t v && grant b f v

-- If a local clock can under-read age by J ticks, use the true bound
-- W+J. This predicate is phrased in real issue times, not receive time.
def judgedBy (src : I → Source) (b f w J L : Nat)
    (prop : Nat → View → Bool) (out : Nat → Prop) :=
  ∀ u, out u → ∃ t v, t≤u ∧ u≤t+L ∧ aligned src (w+J) t v ∧
    decision b f prop t v=true

theorem refused {src : I → Source} {front b f width t : Nat}
    {v : View} (h : recorded src front b f)
    (seen : aligned src width t v) (past : deadline front width ≤ t) :
    grant b f v=false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  apply (Turnover.exact ..).mp ok
  intro x k
  obtain ⟨i,e⟩ := seen x k
  exact collected (h i) e past

theorem endToEnd {src : I → Source} {R B b f w J L : Nat}
    {v : Nat → View → Bool} {out : Nat → Prop}
    (h : recorded src (R+B) b f)
    (checked : judgedBy src b f w J L v out) :
    ∀ u, R+B+(w+J)-1+L≤u → ¬out u := by
  intro u late action
  obtain ⟨t,x,_,e,seen,k⟩ := checked u action
  have bad := refused h seen (by unfold deadline;omega)
  rw [decision,bad,Bool.and_false] at k;contradiction

-- A single active segment suffices for the matching lower example.
theorem sharp (R B b f w J L : Nat) (start : 0<R+B) (pos : 0<w) :
    ∃ src : Unit → Source, ∃ v out,
      recorded src (R+B) b f ∧ judgedBy src b f w J L v out ∧
      out (R+B+(w+J)-1+L-1) := by
  obtain ⟨src,p,out,r,c,k⟩ := tight b f (R+B) (w+J) L start (by omega)
  refine ⟨fun _ => src,fun t x => x.any (p t),out,fun _ => r,?_,k⟩
  intro u e
  obtain ⟨t,x,l,g,m,h⟩ := c u e
  refine ⟨t,[x],l,g,?_,?_⟩
  · intro y z;have a : y=x := by simpa using z
    exact ⟨(),by rw [a];exact m⟩
  simpa [decision,grant,passes] using h

-- Cyclic service with a genuinely arbitrary sequence of version choices.
-- Freshness holds per segment. No productivity metric is assumed.
theorem live (which : Nat → I) (b f w n : Nat)
    (enough : b+f<n) (wide : 0<w) :
    ∃ src : I → Source, ∃ view : Nat → View,
      ∀ t, aligned src w t (view t) ∧ grant b f (view t)=true := by
  refine ⟨fun _ _ => full n,fun _ => [[full n]],?_⟩
  intro t
  constructor
  · intro x m
    have e : x=[full n] := by simpa using m
    refine ⟨which t,?_⟩
    rw [e];intro r k
    have q : r=full n := by simpa using k
    exact ⟨t,Nat.le_refl _,by omega,q ▸ List.Subset.refl _⟩
  simp [grant,useful enough]

-- Resetting the freshness clock on receipt admits an arbitrarily old
-- positive certificate, even though no new positive signal exists.
def delayedOrigin (n : Nat) : Source :=
  fun t => if t=0 then full n else []

theorem receiptTimeFails (b f w n : Nat) (wide : 0<w) (many : b+f<n) :
    restricted b f 1 (delayedOrigin n) ∧
    (∀ t, w≤t →
      (∃ issued received, issued≤received ∧ received≤t ∧ t<received+w ∧
         allow b f [delayedOrigin n issued]=true) ∧
      ¬fresh w t (delayedOrigin n) [full n]) := by
  constructor
  · refine ⟨[],by simp,?_⟩
    intro t e
    exact ⟨[],by simp,by simp [delayedOrigin,show t≠0 by omega]⟩
  intro t late
  refine ⟨⟨0,t,by omega,by omega,by omega,by simpa [delayedOrigin] using useful many⟩,?_⟩
  intro h
  obtain ⟨i,_,g,s⟩ := h (full n) (by simp)
  have nn : i≠0 := by omega
  have z := s (show 0∈full n from List.mem_range.mpr (by omega))
  simp [delayedOrigin,nn] at z

-- If a model can emit an effect with no matched decision, all the
-- grant denials may hold while that unmodeled effect persists.
theorem detached :
    ∃ (v : Nat → View → Bool) (out : Nat → Prop),
      (∀ t, decision 1 1 v t []=false) ∧ (∀ t, out t) ∧
      ¬judgedBy (fun _ : Unit => delayedOrigin 3) 1 1 1 0 1 v out := by
  refine ⟨fun _ _ => false,fun _ => True,fun _ => rfl,fun _ => trivial,?_⟩
  intro c
  obtain ⟨_,_,_,_,_,k⟩ := c 0 trivial
  simp [decision] at k
end Switching
