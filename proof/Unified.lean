import Timing
/- Enforce one common observation function output in the micro game,
   the actual amendment plant and the residual execution monitor. -/
namespace Cross.Unified
open Endo Endo.Sensors Endo.Robust Mutable Team Human Replace
variable {V X A Y U E O S B Z T : Type}
 (env : Arena V U E) (J : Interface V X A Y) (D : Spec)
 (see : Nat → V → O) (g : Refusal.Game S B O U Z) (ref : Boundary.LTS T Z)

def lts (p : O → U) : Boundary.LTS S Z :=
  ⟨g.init,fun s z t => ∃ b,g.exec p s b z t⟩
def allThree (H : Nat) :=
  ∃ p,secure env J D (law see p) ∧ g.Win p H ∧ (lts g p).Cover ref

-- W is a macro envelope; R carries residual sets, not visible to the
-- controller unless explicitly placed in its input. Ties use one action.
structure Certificate (H : Nat) (W : Nat → V → Prop)
    (R : S → (T → Prop) → Prop) (P : S → Prop)
    (N : S → S → Prop) (v : S → Nat) : Prop where
  start : W 0 env.G.root
  macros : ∀ i x,W i x → ready env J D i x
  first : ∀ s,g.init s → P s ∧ v s≤H ∧ R s ref.init
  stable : ∀ s,P s → g.safe s
  closed : ∀ s t,P s → N s t → P t ∧ g.harm s t+v t≤v s
  rank : ∀ k s,P s → Acc (Jump (g.cap N k) g.tick) s
  remains : ∀ s u,R s u → P s ∧ ∃ t,u t
  one : ∀ o,∃ a,
    (∀ i x,W i x → see i x=o → ∀ e,W (i+1) (env.apply x a e)) ∧
    (∀ s b,P s → g.see s b=o → g.good N s b a) ∧
    (∀ s b u z t,R s u → g.see s b=o → g.out s b a z t → R t (ref.post u z))

-- No finite branching assumption for the necessity direction.
theorem extract [Nonempty E] (n : Nested J.plant J.data) (H : Nat)
    (ok : allThree env J D see g ref H) :
    ∃ W R P N v,Certificate env J D see g ref H W R P N v := by
  obtain ⟨p,a,h,z⟩ := ok
  obtain ⟨v,start,cost⟩ := (exactBudget _ _ _ _).mp h.budget
  obtain ⟨R,r⟩ := ((lts g p).prefixLaw ref).mp z.1
  refine ⟨Visit env (law see p),fun s u => g.region p s ∧ R s u,
    g.region p,g.step p,v,.root,(allEdits _ _ _ _ n).mp a,
    fun s i => ⟨.start i,start _ i,.start i,r.start _ i⟩,h.states,
    fun _ _ w l => ⟨.more w l,cost _ _ w l⟩,?_,
    fun _ _ j => ⟨j.1,r.valid _ _ j.2⟩,?_⟩
  · intro k s w
    apply (retirement _ _ _).mpr
    rintro f rfl l
    apply Classical.byContradiction
    intro no
    have freq : g.frequent f :=
      fun i => Classical.byContradiction (fun z => no ⟨i,fun j u b => z ⟨j,u,b⟩⟩)
    obtain ⟨j,x⟩ := h.grows f ⟨w,fun i => (l i).1⟩ freq (k+1)
    have := (l j).2.1
    omega
  intro o
  refine ⟨p o,?_,?_,?_⟩
  · rintro i x w rfl e;exact .next w () e
  · rintro s b w rfl
    exact ⟨h.ready s w b,fun e t l => ⟨h.sound _ w b e t l,b,e,l⟩⟩
  rintro s b u e t w rfl l
  exact ⟨.more w.1 ⟨b,e,l⟩,r.closed s u e t w.2 ⟨b,l⟩⟩

theorem joint [Nonempty E] (n : Nested J.plant J.data) (fin : ref.compactBranch) (H) :
    allThree env J D see g ref H ↔
    ∃ W R P N v,Certificate env J D see g ref H W R P N v := by
  refine ⟨extract _ _ _ _ _ _ n H,?_⟩
  rintro ⟨W,R,P,N,v,q⟩
  let u := fun o => (q.one o).choose
  have good (s b) (w : P s) : g.good N s b (u (g.see s b)) :=
    (q.one _).choose_spec.2.1 s b w rfl
  have sub (s t) (w : P s) (r : g.step u s t) : N s t := by
    obtain ⟨b,e,z⟩ := r
    exact ((good s b w).2 _ _ z).2
  have inc (s) (i : g.region u s) : P s := by
    induction i with
    | start a => exact (q.first _ a).1
    | more _ r ih => exact (q.closed _ _ ih (sub _ _ ih r)).1
  refine ⟨u,(allEdits _ _ _ _ n).mpr ?_,?_,?_⟩
  · intro i x l
    exact q.macros _ _ (Mutable.least _ _ (P:=W) q.start
      (fun j y a _ => (q.one _).choose_spec.1 j y a rfl) l)
  · refine ⟨fun s i => q.stable _ (inc s i),
      fun s i b => (good s b (inc _ i)).1,
      fun s i b e t z => ((good _ b (inc s i)).2 _ _ z).1,
      (exactBudget _ _ _ _).mpr ⟨v,fun s i => (q.first _ i).2.1,
        fun s t i r => (q.closed _ _ (inc _ i) (sub s t (inc _ i) r)).2⟩,?_⟩
    intro f r freq k
    apply Classical.byContradiction
    intro no
    have le (i) : g.score (f i)≤k := Nat.le_of_not_ge (fun l => no ⟨i,l⟩)
    have along (i) : P (f i) := by
      induction i with
      | zero => exact inc _ r.1
      | succ i ih => exact (q.closed _ _ ih (sub _ _ ih (r.2 i))).1
    obtain ⟨i,b⟩ := absence _ _ _ (q.rank k _ (along 0)) f rfl
      (fun i => ⟨sub _ _ (along i) (r.2 i),le i,le (i+1)⟩)
    obtain ⟨j,l,z⟩ := freq i
    exact b j l z
  apply ((lts g u).finiteBranchLaw ref fin).mpr
  refine ⟨R,fun _ a => (q.first _ a).2.2,?_,fun _ _ r => (q.remains _ _ r).2⟩
  rintro s b z t r ⟨a,k⟩
  exact (q.one _).choose_spec.2.2 s a b z t r rfl k

-- An actual execution-to-reference map must be established separately.
theorem transfer {C : Type} (p : O → U) (c : Boundary.LTS C Z)
    (cover : c.Cover (lts g p)) (m : (lts g p).Cover ref) : c.Cover ref :=
  Boundary.LTS.trans _ _ _ cover m
end Cross.Unified
