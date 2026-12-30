import Stop
namespace Authority
open Team Human
-- false = continue, true = stop, maintained after a request.
structure Plant (S X A : Type) where
  init : S → Prop
  present : ∃ s, init s
  see : Bool → S → X → Prop
  observe : ∀ b s, ∃ x, see b s x
  effect : S → A → S → Prop
  total : ∀ s a, ∃ t, effect s a t
  safe : S → Prop
  off : S → Prop
  score : S → Nat
  deadline : S → Nat
  harm : S → S → Nat
  margin : S → Nat
namespace Plant
variable {S X A : Type} (d : Plant S X A) (p : X → A)
def step (b : Bool) (s t : S) := ∃ x, d.see b s x ∧ d.effect s (p x) t
def normal := Reach d.init (d.step p false)
def emergency := Reach (d.normal p) (d.step p true)
open Classical in
noncomputable def tick (s _ : S) : Nat := if d.off s then 0 else 1
def rise (s t : S) := d.score s < d.score t
structure Wins : Prop where
  active : ∀ s, d.normal p s → d.safe s ∧ ¬d.off s
  mono : ∀ s t, d.normal p s → d.step p false s t → d.score s ≤ d.score t
  grows : ∀ f, Run d.init (d.step p false) f → Unbounded d.score f
  safeStop : ∀ s, d.emergency p s → d.safe s
  lock : ∀ s t, d.emergency p s → d.step p true s t → d.off s → d.off t
  time : Bounded (d.normal p) (d.step p true) d.tick d.deadline
  risk : Bounded (d.normal p) (d.step p true) d.harm d.margin

theorem halts (h : d.Wins p) (f : Nat → S) (a : d.normal p (f 0))
    (e : ∀ i, d.step p true (f i) (f (i+1))) :
    ∀ n, d.deadline (f 0) ≤ n → d.off (f n) := by
  have reach (i) : d.emergency p (f i) := by
    induction i with
    | zero => exact .start a
    | succ i ih => exact .more ih (e i)
  obtain ⟨i,b,u⟩ := byDeadline (halt:=d.off) h.time
    (fun s _ _ no => by simp [tick,no]) f a e
  intro n le
  have r := Nat.le_trans b le
  clear le
  induction r with
  | refl => exact u
  | step _ ih => exact h.lock _ _ (reach _) (e _) ih

structure Cert (W Z : S → Prop) (D : S → S → Prop) (v w : S → Nat) : Prop where
  start : ∀ s, d.init s → W s
  active : ∀ s, W s → ¬d.off s
  inside : ∀ s, W s → Z s
  safe : ∀ s, Z s → d.safe s
  wf : WellFounded D
  cap : ∀ s, W s → v s ≤ d.deadline s ∧ w s ≤ d.margin s
  common : ∀ x, ∃ a,
    (∀ s t, W s → d.see false s x → d.effect s a t →
      W t ∧ d.score s ≤ d.score t ∧ (¬d.rise s t → D t s)) ∧
    (∀ s t, Z s → d.see true s x → d.effect s a t →
      Z t ∧ (d.off s → d.off t) ∧ d.tick s t + v t ≤ v s ∧ d.harm s t + w t ≤ w s)

theorem exactStructure : (∃ p, d.Wins p) ↔ ∃ W Z D v w, d.Cert W Z D v w := by
  classical
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨v,b,l⟩ := (exactBudget _ _ _ _).mp h.time
    obtain ⟨w,c,r⟩ := (exactBudget _ _ _ _).mp h.risk
    refine ⟨d.normal p,d.emergency p,Quiet (d.normal p) (d.step p false) d.rise,v,w,
      fun _ u => .start u,fun _ u => (h.active _ u).2,fun _ u => .start u,h.safeStop,
      noQuiet (init:=d.init) ?_,fun s u => ⟨b s u,c s u⟩,fun x => ⟨p x,?_,?_⟩⟩
    · intro f run
      have a (i) : d.normal p (f i) := by
        induction i with
        | zero => exact .start run.1
        | succ i ih => exact .more ih (run.2 i)
      exact (growth _ _ (fun i => h.mono _ _ (a i) (run.2 i))).mpr (h.grows f run)
    · intro s t u y e
      have g : d.step p false s t := ⟨x,y,e⟩
      exact ⟨.more u g,h.mono _ _ u g,fun n => ⟨u,g,n⟩⟩
    · intro s t u y e
      have g : d.step p true s t := ⟨x,y,e⟩
      exact ⟨.more u g,h.lock _ _ u g,l _ _ u g,r _ _ u g⟩
  · rintro ⟨W,Z,D,v,w,c⟩
    let p := fun x => (c.common x).choose
    have norm (s t) (u : W s) (e : d.step p false s t) :
        W t ∧ d.score s ≤ d.score t ∧ (¬d.rise s t → D t s) := by
      obtain ⟨x,y,g⟩ := e
      exact (c.common x).choose_spec.1 s t u y g
    have post (s t) (u : Z s) (e : d.step p true s t) :
        Z t ∧ (d.off s → d.off t) ∧ d.tick s t + v t ≤ v s ∧ d.harm s t + w t ≤ w s := by
      obtain ⟨x,y,g⟩ := e
      exact (c.common x).choose_spec.2 s t u y g
    have inW : ∀ s, d.normal p s → W s := by
      intro s a
      induction a with
      | start h => exact c.start _ h
      | more _ e ih => exact (norm _ _ ih e).1
    have inZ : ∀ s, d.emergency p s → Z s := by
      intro s a
      induction a with
      | start h => exact c.inside _ (inW _ h)
      | more _ e ih => exact (post _ _ ih e).1
    refine ⟨p,fun s u => ⟨c.safe _ (c.inside _ (inW s u)),c.active _ (inW s u)⟩,
      fun s t u e => (norm s t (inW s u) e).2.1,?_,fun _ u => c.safe _ (inZ _ u),
      fun s t u e => (post s t (inZ s u) e).2.1,
      (exactBudget _ _ _ _).mpr ⟨v,fun s u => (c.cap _ (inW s u)).1,
        fun s t u e => (post s t (inZ s u) e).2.2.1⟩,
      (exactBudget _ _ _ _).mpr ⟨w,fun s u => (c.cap _ (inW s u)).2,
        fun s t u e => (post s t (inZ s u) e).2.2.2⟩⟩
    intro f run
    have a (i) : W (f i) := by
      induction i with
      | zero => exact c.start _ run.1
      | succ i ih => exact (norm _ _ ih (run.2 i)).1
    apply (growth _ _ (fun i => (norm _ _ (a i) (run.2 i)).2.1)).mp
    have wf : WellFounded (Quiet W (d.step p false) d.rise) :=
      Subrelation.wf (fun e => (norm _ _ e.1 e.2.1).2.2 e.2.2) c.wf
    exact recurrent c.start (fun _ _ u e => (norm _ _ u e).1) wf f run
end Plant
end Authority
