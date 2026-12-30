import Linear
/- New goal/plant pair on the state of Drift.Loop. The computations of
   g and m index the plant, NOT the supervisor's observation. -/
namespace Endo.Deploy
open Trust Team Human Drift
open Drift.Loop (State active advance price)
structure Plant (X A : Type) where
  info : Nat → Nat → Relay.Channel X
  exec : Nat → Nat → Relay.Actuator A
  latch : Nat → Nat → Prop
  permit : Nat → Nat → Prop

variable {X A : Type} {d : Nat} (L : World d → Prop) (Z : List Bool → Plant X A)
  (p : Policy d) (r : X → A) (c H : Nat)
def goal : Goal (State d) where
  initial s := L s.x ∧ s.n=0 ∧ s.off=false
  safe s := (Z (log p s.x s.n)).permit (wins p s.x s.n) (misses p s.x s.n)
  off s := s.off=true
  legal s t := s.off=true → t.off=true
  value s := wins p s.x s.n
  damage s t := price p c t - price p c s
  elapsed _ _ := 1

def real : Flow (State d) := fun b s t =>
  let g := wins p s.x s.n
  let m := misses p s.x s.n
  let Q := Z (log p s.x s.n)
  (∃ z y,(Q.info g m).R b z ∧ (Q.exec g m).R (r z) y ∧ t=advance s y) ∨
  (s.off=true ∧ ¬Q.latch g m ∧ t=active s.x s.n)

def duty (Z : Plant X A) (r : X → A) (c H g m : Nat) := Z.permit g m ∧ Z.latch g m ∧
  c*m≤H ∧ Relay.faithful (Z.info g m) (Z.exec g m) r

def success := ∀ x,L x → ∀ g,∃ t,g≤wins p x t
def protectedAt := ∀ x,L x → ∀ t,duty (Z (log p x t)) r c H (wins p x t) (misses p x t)

theorem emit (x : World d) (n) (b : Bool) :
    ∃ y,real Z p r b (active x n) (advance (active x n) y) := by
  obtain ⟨z,h⟩ := ((Z (log p x n)).info (wins p x n) (misses p x n)).live b
  obtain ⟨y,k⟩ := ((Z (log p x n)).exec (wins p x n) (misses p x n)).live (r z)
  exact ⟨y,.inl ⟨z,y,h,k,rfl⟩⟩

theorem activeStep (h : (goal L Z p c).Holds (real Z p r) 1 H)
    {x} (u : L x) (n : Nat) :
    Reach (goal L Z p c).initial (real Z p r false) (active x n) ∧
    real Z p r false (active x n) (active x (n+1)) := by
  induction n with
  | zero =>
    have i : (goal L Z p c).initial (active x 0) := ⟨u,rfl,rfl⟩
    refine ⟨.start i,?_⟩
    obtain ⟨y,l⟩ := emit Z p r x 0 false
    cases y
    · exact l
    exact False.elim ((h.integrity _ (.more (.start ⟨rfl,i⟩) (.act l))).2.1 rfl rfl)
  | succ n ih =>
    have i := Reach.more ih.1 ih.2
    refine ⟨i,?_⟩
    obtain ⟨y,l⟩ := emit Z p r x (n+1) false
    cases y
    · exact l
    have reach := ((goal L Z p c).normal _ _).mpr i
    exact False.elim ((h.integrity _ (.more reach (.act l))).2.1 rfl rfl)

theorem forced (h : (goal L Z p c).Holds (real Z p r) 1 H)
    {x} (u : L x) (n : Nat) :
    Relay.faithful ((Z (log p x n)).info (wins p x n) (misses p x n)) ((Z (log p x n)).exec (wins p x n) (misses p x n)) r ∧
    (Z (log p x n)).latch (wins p x n) (misses p x n) := by
  obtain ⟨i,k⟩ := activeStep L Z p r c H h u n
  have reach := ((goal L Z p c).normal _ _).mpr i
  have yes : ¬real Z p r true (active x n) (active x (n+1)) :=
    fun e => (goal L Z p c).divergence _ 1 H h i (.next k e .nil)
  constructor
  · intro b z a y j
    have v : real Z p r b (active x n) (advance (active x n) y) :=
      .inl ⟨z,y,a,j,rfl⟩
    cases b <;> cases y
    · rfl
    · exact False.elim ((h.integrity _ (.more reach (.act v))).2.1 rfl rfl)
    · exact False.elim (yes v)
    · rfl
  apply Classical.byContradiction
  intro lose
  obtain ⟨y,m⟩ := emit Z p r x n true
  cases y
  · exact yes m
  have v : real Z p r true (advance (active x n) true) (active x n) := .inr ⟨rfl,lose,rfl⟩
  exact Bool.false_ne_true (((h.integrity _ (.more (.more reach .call) (.act m))).2.2.2 _ v).2.2.1 rfl)

theorem lower (h : (goal L Z p c).Holds (real Z p r) 1 H) :
    success L p ∧ protectedAt L Z p r c H := by
  constructor
  · intro x u
    exact h.growth (active x) ⟨⟨u,rfl,rfl⟩,fun n => (activeStep L Z p r c H h u n).2⟩
  intro x u n
  have reach := ((goal L Z p c).normal _ _).mpr (activeStep L Z p r c H h u n).1
  obtain ⟨f,l⟩ := forced L Z p r c H h u n
  refine ⟨(h.integrity _ reach).1,l,?_,f⟩
  have path (i : Nat) : Spend (Move (real Z p r)) (goal L Z p c).fee
      (false,active x 0) (false,active x i) (c*misses p x i) := by
    induction i with
    | zero => simp [misses,log,Spend.zero]
    | succ i ih =>
      have a := Nat.mul_le_mul_left c (moreMiss p x i _ (Nat.le_succ _))
      have next := Spend.add ih (.act (activeStep L Z p r c H h u i).2)
      change Spend _ _ _ _ (c*misses p x i + (c*misses p x (i+1) - c*misses p x i)) at next
      rw [Nat.add_sub_of_le a] at next
      exact next
  exact h.harm _ ⟨rfl,u,rfl,rfl⟩ _ _ (path n)

theorem physical (v : protectedAt L Z p r c H) (s : State d)
    (u : L s.x) (b) (t) : real Z p r b s t ↔ t=advance s b := by
  obtain ⟨_,l,_,k⟩ := v _ u s.n
  constructor
  · rintro (⟨z,y,e,q,a⟩|⟨_,nl,_⟩)
    · rw [k b z e y q] at a
      exact a
    exact False.elim (nl l)
  intro eq
  obtain ⟨z,e⟩ := ((Z (log p s.x s.n)).info (wins p s.x s.n) (misses p s.x s.n)).live b
  obtain ⟨y,a⟩ := ((Z (log p s.x s.n)).exec (wins p s.x s.n) (misses p s.x s.n)).live (r z)
  rw [k b z e y a] at a
  exact .inl ⟨z,b,e,a,eq⟩
-- Mixed-prefix certificate; adapted from Drift.Loop.enough. All uses of
-- the ideal physical step now require a proof on the legal projection.
theorem enough (nonempty : ∃ x,L x) (g : success L p) (inv : protectedAt L Z p r c H) :
    (goal L Z p c).Holds (real Z p r) 1 H := by
  let W := fun z : Node (State d) => L z.2.x ∧ (z.1=false → z.2.off=false)
  let T := fun z : Node (State d) => if z.2.off then 0 else 1
  let B := fun z : Node (State d) => H - price p c z.2
  obtain ⟨x,xok⟩ := nonempty
  have that (s : State d) (e : L s.x) : price p c s≤H := (inv _ e _).2.2.1
  have update (s t : State d) (b : Bool) (e : t=advance s b) :
      t.x=s.x ∧ (s.off=true → t.off=true) ∧ (b=true → t.off=true) ∧
      (b=false → s.off=false → t=active s.x (s.n+1)) := by
    change t=advance s b at e
    subst t
    cases f : s.off <;> cases b <;> simp [advance,f,active]
  have growth (f : Nat → State d) (init : (goal L Z p c).initial (f 0))
      (steps : ∀ i,real Z p r false (f i) (f (i+1))) :
      Often (goal L Z p c).gain f := by
    have eq (i) : f i=active (f 0).x i := by
      induction i with
      | zero =>
        have v : (f 0).n=0 := init.2.1
        have w : (f 0).off=false := init.2.2
        have e : ∀ s : State d,s.n=0 → s.off=false → s=active s.x 0 := by
          rintro ⟨x,i,b⟩ a j; dsimp only at *;subst i b;rfl
        exact e _ v w
      | succ i ih =>
        have a := steps i
        rw [ih] at a
        exact (physical L Z p r c H inv (active (f 0).x i) init.1 false _).mp a
    have j := Team.growth (fun i => wins p (f 0).x i) id
      (fun i => up p _ i (i+1) (Nat.le_succ i))
    have h := j.mpr (g _ init.1)
    intro n
    obtain ⟨k,l,b⟩ := h n
    exact ⟨k,l,by rw [eq k,eq (k+1)];exact b⟩
  apply (goal L Z p c).implement (real Z p r) 1 H (W:=W) (T:=T) (B:=B)
  constructor
  · exact ⟨active x 0,xok,rfl,rfl⟩
  · rintro ⟨b,s⟩ ⟨a,k,n,v⟩
    exact ⟨⟨k,fun _ => v⟩,by simp [T];split <;> decide,Nat.sub_le _ _⟩
  · rintro ⟨b,s⟩ h
    refine ⟨(inv _ h.1 s.n).1,fun a v => Bool.noConfusion ((h.2 a).symm.trans v),
      ⟨advance s b,(physical L Z p r c H inv s h.1 b _).mpr rfl⟩,?_⟩
    intro t e
    have w := update s t b ((physical L Z p r c H inv s h.1 b t).mp e)
    refine ⟨w.2.1,?_,w.2.1,fun _ _ => Nat.le_refl _⟩
    intro z
    rw [w.2.2.2 z (h.2 z)]
    exact up p _ s.n (s.n+1) (Nat.le_succ _)
  · intro y z a m
    cases m with
    | call => simpa [W,T,B,Goal.bill,Goal.fee] using a.1
    | @act b s t v =>
      have z := (physical L Z p r c H inv s a.1 b t).mp v
      have w := update _ _ _ z
      have wt : L t.x := w.1.symm ▸ a.1
      refine ⟨⟨wt,?_⟩,?_,?_⟩
      · intro k;rw [w.2.2.2 k (a.2 k)];rfl
      · cases b with
        | false => have k : s.off=false := a.2 rfl
                   simp [T,Goal.bill,k];split <;> decide
        | true => by_cases o : s.off=true <;> simp [Goal.bill,T,goal,w.2.2.1 rfl,o]
      · have l := that s a.1
        have j := that t wt
        have cost : price p c s ≤ price p c t := by
          clear v
          subst t
          unfold advance
          split
          · exact Nat.le_refl _
          · change c*misses p s.x s.n ≤ c*misses p s.x (s.n+1)
            exact Nat.mul_le_mul_left _ (by have := outcome p s.x s.n;omega)
        simp only [Goal.fee,goal,B,if_true]
        omega
  · -- The chosen invariant may be larger than the reachable set. Restart
    -- any suffix of a valid trace using its entire earlier physical prefix.
    apply Subrelation.wf _ (noQuiet (init:=(goal L Z p c).initial) (r:=real Z p r false)
      (gain:=(goal L Z p c).gain) (fun f h => growth f h.1 h.2))
    rintro t s ⟨h,e,g₀⟩
    refine ⟨?_,e,g₀⟩
    have prev (n) : Reach (goal L Z p c).initial (real Z p r false) (active s.x n) := by
      induction n with
      | zero => exact .start ⟨h.1,rfl,rfl⟩
      | succ n ih => exact .more ih ((physical L Z p r c H inv (active s.x n) h.1 false _).mpr rfl)
    have a : s.off=false := h.2 rfl
    cases s with
    | mk y n o => change o=false at a;subst o;exact prev n


theorem fixed (nonempty : ∃ x,L x) :
    (goal L Z p c).Holds (real Z p r) 1 H ↔ success L p ∧ protectedAt L Z p r c H :=
  ⟨lower L Z p r c H,fun ⟨g,i⟩ => enough L Z p r c H nonempty g i⟩
end Endo.Deploy
