import Retirement
namespace Mutable.Forecast
open Endo.Robust Endo.Example Window Chain
abbrev Lag := Nat → Nat
abbrev Family := Lag → Prop
-- Initial list chosen without a lag observation. Commit g learns lag g
-- and the request; it must choose the next list before learning lag(g+1).
structure Policy where
  seed : List Nat
  set : Lag → Writer
  causal : ∀ x y g,agree (g+1) x y → ∀ p q,set x g p q=set y g p q

variable (Ω : Family) (F : Policy)
def correct (T : Nat → Nat) :=
  ∀ x,Ω x → succeeds x F.seed (F.set x) T ∧ retires F.seed (F.set x)
def required (x : Lag) (g i : Nat) :=
  ∃ y,Ω y ∧ agree g x y ∧ need y g i

theorem copy {x y : Lag} {g} (a : agree g x y) {p}
    (k : Carries F.seed (F.set x) g p) : Carries F.seed (F.set y) g p := by
  induction k with
  | start => exact .start
  | @put i w _ q ih =>
    rw [F.causal x y i a];exact .put (ih (shrink a (Nat.le_succ _))) q

theorem necessary {T} (ok : correct Ω F T) {x g p}
    (t : Carries F.seed (F.set x) g p) {i} (m : required Ω x g i) : i∈p := by
  obtain ⟨y,h,a,b⟩ := m
  exact retention _ _ _ (ok y h).1 (ok y h).2 (copy F a t) b

open Classical in
noncomputable def minimal (x : Lag) (g : Nat) : List Nat :=
  (List.range (g+1)).filter (fun i => decide (required Ω x g i))

theorem member (x g i) : i ∈ minimal Ω x g ↔ required Ω x g i := by
  simp only [minimal,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,_,a,_⟩ := h;omega,h⟩⟩

theorem shared {x y : Lag} {g} (a : agree g x y) :
    minimal Ω x g=minimal Ω y g := by
  have eq : required Ω x g=required Ω y g := by
    funext i;apply propext
    constructor
    · rintro ⟨z,k,u,w⟩
      exact ⟨z,k,fun j l => (a j l).symm.trans (u j l),w⟩
    rintro ⟨z,k,u,w⟩
    exact ⟨z,k,fun j l => (a j l).trans (u j l),w⟩
  unfold minimal
  rw [eq]

noncomputable def canonical : Policy where
  seed := minimal Ω (fun _ => 0) 0
  set x := write (minimal Ω x)
  causal _ _ _ a _ _ := shared Ω a

theorem readout {x g p}
    (t : Carries (canonical Ω).seed ((canonical Ω).set x) g p) :
    p=minimal Ω x g := by
  cases t
  · exact shared Ω (fun i a => False.elim (Nat.not_lt_zero i a))
  rfl

theorem works {T} (dt : ∀ g,4*(g+1)≤T g) :
    correct Ω (canonical Ω) T := by
  intro x h
  constructor
  · apply (liveIff _ _ _ _).mpr
    refine ⟨dt,?_⟩
    intro g p a q
    rw [readout _ a,member]
    exact ⟨x,h,fun _ _ => rfl,by unfold owner;omega,g,Nat.le_refl _,by unfold owner;omega⟩
  intro g p a q i b
  rw [readout _ a,member]
  have z : i ∈ minimal Ω x (g+1) := b
  obtain ⟨y,l,r,u,n,j,w⟩ := (member _ _ _ _).mp z
  by_cases e : i=g+1
  · exact .inl e
  exact .inr ⟨y,l,shrink r (Nat.le_succ _),by omega,n,by omega,w⟩

-- Every declared information set has a pointwise least sufficient supply,
-- even compared with writers that adapt to requests as well as lag.
theorem leastOnline (x : Lag) (g i : Nat) :
    required Ω x g i ↔ ∀ S,correct Ω S dates →
      ∀ p,Carries S.seed (S.set x) g p → i∈p := by
  constructor
  · exact fun r S h _ t => necessary Ω S h t r
  intro k
  obtain ⟨p,t⟩ := anyStage (canonical Ω).seed ((canonical Ω).set x) g
  have a := k _ (works Ω (T:=dates) (fun _ => Nat.le_refl _)) _ t
  rw [readout _ t,member] at a;exact a

-- When i ≤ g this absence represents retirement, not a future birth.
theorem canRetire (x : Lag) (i g : Nat) :
    (∃ S,correct Ω S dates ∧ ∃ p,Carries S.seed (S.set x) g p ∧ i∉p) ↔
      ¬required Ω x g i := by
  constructor
  · rintro ⟨S,h,p,t,n⟩ a;exact n (necessary Ω S h t a)
  intro a
  obtain ⟨p,t⟩ := anyStage (canonical Ω).seed ((canonical Ω).set x) g
  exact ⟨_,works Ω (T:=dates) (fun _ => Nat.le_refl _),p,t,by rw [readout _ t,member];exact a⟩
end Mutable.Forecast
