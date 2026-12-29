import Observable
import Profile
namespace DriftGuard
open Endo Endo.Change Endo.Robust Endo.Sensors Endo.Example Mutable

-- Exact binary decision for both possible demands. The advertised width
-- is carried in the report. Component positions may fail together.
def count (n : Nat) := fun y : Nat => decide (n<2*y)
def decode := fun z : Nat × Nat => count z.1 z.2

theorem sensor (n f) : reads (countVotes n f) decode ↔ 2*f+1≤n := by
  constructor
  · intro h
    apply (Relay.exactVotes n f).mp
    intro i a b
    exact Bool.false_ne_true ((h false (n,i) ⟨rfl,a⟩).symm.trans (h true _ ⟨rfl,b⟩))
  rintro l b ⟨k,y⟩ ⟨p,_,q⟩
  change k=n at p;subst k
  change decide (n<2*y)=b
  cases b
  · change y≤f at q;exact decide_eq_false (by omega)
  change n-y≤f at q;exact decide_eq_true (by omega)

def faithful (n m f e : Nat) :=
  Relay.faithful (countVotes n f) (Relay.bank m e (count m)) decode
theorem threshold (n m f e) : faithful n m f e ↔ 2*f+1≤n ∧ 2*e+1≤m := by
  constructor
  · intro h
    apply (Relay.both n m f e).mp
    refine ⟨count m,fun x => decode (n,x),(Relay.oneTick _ _ _).mpr ?_⟩
    exact fun b z u => h b (n,z) ⟨rfl,u⟩
  rintro ⟨l,k⟩ b x h y ⟨t,r,u⟩
  rw [(sensor n f).mpr l b x h] at r
  exact u.symm.trans ((sensor m e).mpr k b (m,t) ⟨rfl,r⟩)

variable {I V O U E : Type} {is : List I}

structure Banks (I : Type) where
  sense : Nat
  drive : Nat
  driveMask : Mask I
  lock : Prop

def passes (is : List I) (b : Banks I) (x : Vec I) :=
  b.lock ∧ faithful b.sense b.drive (mass all x is) (mass b.driveMask x is)
def budget (b : Banks I) (A : Mask I) (k : Nat) :=
  b.lock ∧ (A=all → 2*k+1≤b.sense) ∧ (A=b.driveMask → 2*k+1≤b.drive)
theorem passing (b : Banks I) (x : Vec I) :
    passes is b x ↔ ∀ A,budget b A (mass A x is) := by
  unfold passes;rw [threshold]
  constructor
  · rintro ⟨l,f,e⟩ A
    exact ⟨l,fun k => by rw [k];exact f,fun k => by rw [k];exact e⟩
  intro h;exact ⟨(h all).1,(h all).2.1 rfl,(h _).2.2 rfl⟩
theorem smallBank (b : Banks I) (A) (m n : Nat) (l : m≤n) (k : budget b A n) :
    budget b A m :=
  ⟨k.1,fun h => by have := k.2.1 h;omega,fun h => by have := k.2.2 h;omega⟩

-- The mode includes any persistent authority / gate state that changes
-- which successor is installed. No coordinate of the fault vector is
-- granted to the amendment planner. The pulse is determined by the mode,
-- action and disturbance before applying it to the hidden loads.
structure Design (is : List I) (V O U E : Type) where
  B : Arena V U E
  spec : Spec
  init : Vec I
  see : Nat × V → O
  burst : Nat × V → U → E → Pulse is
  installed : Nat × V → Banks I
  transition : Nat × V → U → E → Banks I
  trialMask : Nat × V → Mask I
  trialWidth : Nat × V → Nat
  permit : Nat × V → Prop

namespace Design
variable (D : Design is V O U E)
def next (s : Nat × V) (u e) := (s.1+1,D.B.apply s.2 u e)
def expanded : Arena ((Nat × V) × Vec I) U E where
  G := {
    root := ((0,D.B.G.root),D.init)
    edge := fun x y => D.B.G.edge x.1.2 y.1.2
    cap := fun x => D.B.G.cap x.1.2
    aging := fun _ {_ _} h => D.B.G.aging _ h
    carries := fun {_ _} h => D.B.G.carries h }
  apply z u e := (D.next z.1 u e,(D.burst z.1 u e).after z.2)
  allowed := fun z u e => D.B.allowed z.1.2 u e

def ports : Interface ((Nat × V) × Vec I) (Nat × Nat) Bool (Nat × Nat) where
  plant z := {
    info := fun _ _ => countVotes (D.installed z.1).sense (mass all z.2 is)
    exec := fun _ _ => Relay.bank (D.installed z.1).drive
      (mass (D.installed z.1).driveMask z.2 is) (count (D.installed z.1).drive)
    latch := fun _ _ => (D.installed z.1).lock
    permit := fun _ _ => D.permit z.1 }
  data z _ m := countVotes (D.trialWidth z.1) (m+mass (D.trialMask z.1) z.2 is)
  judge _ := decode
  send _ := decode

theorem nested : Nested D.ports.plant D.ports.data := by
  refine ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
          fun _ _ _ _ _ _ _ => id,?_⟩
  rintro z g m n l b y ⟨a,t,k⟩
  refine ⟨a,t,?_⟩
  cases b <;> exact Nat.le_trans k (Nat.add_le_add_right l _)
end Design
end DriftGuard
