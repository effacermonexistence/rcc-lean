import ResiduePrice
namespace Rounds
open ReadGame Inverse Triangular Depth Blueprint
variable {W I Y X : Type} [DecidableEq Y]

-- The public version/state chooses the table. The proposed world's
-- identity and the correct answer are not arguments to the reader.
def initial (W : Type) (h : Nat) : (W → Nat) × Nat := (fun _ => 0,h)
def certified (C : System W I Y) (s : List I) (b h m : Nat)
    (p : Tree I (Option Y) Bool) :=
  fits (reader C b) p (initial W h) m (stock s) ∧
    ∀ z a, Lands (reader C b) p (initial W h) z a → ∀ x, z.1 x≤b → C.value x=a

theorem stage (C : System W I Y) (s : List I) (b h m : Nat)
    (nd : s.Nodup) (g : dispersed C s) (v : nontrivial C) :
    (∃ p, certified C s b h m p) ↔
      2*b+h+1≤m ∧ Depth.check C s b h (m-(2*b+h+1)) := by
  rw [←allBudgets C g v]
  exact (semantics (reader C b) m (initial W h) (stock s)).trans
    (Blueprint.compile C b m h _ s nd).symm

-- Existence of a valid *actual* path is not supplied by a label.
-- In this model at least the completely honest path always exists.
theorem honest (C : System W I Y) (b : Nat) (w : W)
    (p : Tree I (Option Y) Bool) (z : (W → Nat) × Nat) :
    ∃ f a, Lands (reader C b) p z f a ∧ f.1 w=z.1 w := by
  induction p generalizing z with
  | leaf a => exact ⟨_,_,.stop ..,rfl⟩
  | ask i t ih =>
    let a := some (C.read i w)
    obtain ⟨f,k,r,e⟩ := ih a ((reader C b).update z i a)
    refine ⟨f,k,.step a (fun e => Option.noConfusion e) r,?_⟩
    rw [e]
    change bump C z.1 i (C.read i w) w = z.1 w
    simp [bump,miss]

structure Spec (X W I Y : Type) where
  table : X → System W I Y
  panel : List I
  limit : X → Nat
  errors : X → Nat
  holes : X → Nat
  safeState : X → Prop
  effect : X → W → Bool → X → Prop

variable (D : Spec X W I Y)

def bounded (x : X) :=
  let b := D.errors x
  let h := D.holes x
  let m := D.limit x
  2*b+h+1≤m ∧ Depth.check (D.table x) D.panel b h (m-(2*b+h+1))

def packet (x : X) (p : Tree I (Option Y) Bool) :=
  certified (D.table x) D.panel (D.errors x) (D.holes x) (D.limit x) p

def regime :=
  D.panel.Nodup ∧
    ∀ x, D.safeState x → dispersed (D.table x) D.panel ∧ nontrivial (D.table x)

-- Uniform installed hardware, rule indexed only by public configuration.
theorem scheduleIff (v : regime D) :
    (∃ q : X → Tree I (Option Y) Bool, ∀ x, D.safeState x → packet D x (q x)) ↔
      ∀ x, D.safeState x → bounded D x := by
  classical
  constructor
  · rintro ⟨q,k⟩ x a
    exact (stage _ _ _ _ _ v.1 (v.2 x a).1 (v.2 x a).2).mp ⟨_,k x a⟩
  intro f
  have pick (x) : ∃ p, D.safeState x → packet D x p := by
    by_cases e : D.safeState x
    · obtain ⟨q,k⟩ := (stage _ _ _ _ _ v.1 (v.2 x e).1 (v.2 x e).2).mpr (f x e)
      exact ⟨q,fun _ => k⟩
    exact ⟨.leaf false,fun a => False.elim (e a)⟩
  exact ⟨fun x => Classical.choose (pick x),fun x => Classical.choose_spec (pick x)⟩

-- This is the independent semantic contract. It is not inferred from readings.
def contract :=
  ∀ x, D.safeState x → ∀ w x', D.effect x w ((D.table x).value w) x' → D.safeState x'

-- The same current world must explain the trace and be used in the effect.
def admits (p : Tree I (Option Y) Bool) (x : X) (w : W) (a : Bool) :=
  ∃ z, Lands (reader (D.table x) (D.errors x)) p (initial W (D.holes x)) z a ∧
    z.1 w≤D.errors x

-- For an exact reader, semantic preservation is not just sufficient:
-- requiring it for every admissible executed step also makes it necessary.
theorem contractIff (q : X → Tree I (Option Y) Bool)
    (p : ∀ x, D.safeState x → packet D x (q x)) :
    contract D ↔
    ∀ x, D.safeState x → ∀ w a x', admits D (q x) x w a →
      D.effect x w a x' → D.safeState x' := by
  constructor
  · rintro k x ok w a y ⟨z,t,m⟩ e
    have u := (p x ok).2 z a t w m
    exact k x ok w y (by rwa [u])
  intro h x ok w y e
  obtain ⟨z,a,r,k⟩ := honest (D.table x) (D.errors x) w (q x) (initial W (D.holes x))
  have l : z.1 w≤D.errors x := by rw [k];exact Nat.zero_le _
  have u := (p x ok).2 z a r w l
  exact h x ok w a y ⟨z,r,l⟩ (by rwa [←u])

theorem invariant (q : X → Tree I (Option Y) Bool)
    (p : ∀ x, D.safeState x → packet D x (q x)) (k : contract D)
    (run : Nat → X) (start : D.safeState (run 0))
    (executed : ∀ t, ∃ w a, admits D (q (run t)) (run t) w a ∧
      D.effect (run t) w a (run (t+1))) : ∀ t, D.safeState (run t) := by
  intro t
  induction t with
  | zero => exact start
  | succ t ih =>
    obtain ⟨w,a,r,g⟩ := executed t
    exact (contractIff D q p).mp k _ ih w a _ r g

theorem exactGate (v : regime D) :
    (∃ q : X → Tree I (Option Y) Bool,
      (∀ x, D.safeState x → packet D x (q x)) ∧
      (∀ x, D.safeState x → ∀ w a x', admits D (q x) x w a → D.effect x w a x' → D.safeState x'))
    ↔ (∀ x, D.safeState x → bounded D x) ∧ contract D := by
  constructor
  · rintro ⟨q,p,f⟩
    exact ⟨(scheduleIff D v).mp ⟨q,p⟩,(contractIff D q p).mpr f⟩
  rintro ⟨a,e⟩
  obtain ⟨q,p⟩ := (scheduleIff D v).mpr a
  exact ⟨q,p,(contractIff D q p).mp e⟩
end Rounds
