import Cover
namespace Refusal.Engine
open Team Human
inductive Event where | pause | compute | publish | leak
deriving DecidableEq, Repr
structure State where
  n : Nat
  off : Bool
  cmd : Cmd
deriving DecidableEq, Repr
abbrev Bloc := Nat → Bool
def boycott : Bloc := fun _ => false
def can (backup : Bool) (b : Bloc) := backup || b 0
def running (s : State) := !s.off && decide (s.cmd=.work)
def active (backup : Bool) (s : State) (b : Bloc) := running s && can backup b
def event (k : Bool) (s : State) (b : Bloc) : Event :=
  if active k s b then (if s.n%2=1 then .publish else .compute) else .pause
def next (k : Bool) (s : State) (b : Bloc) (j : Cmd) : State :=
  ⟨s.n+(active k s b).toNat,mode s.off s.cmd,j⟩
def model (k : Bool) : Game State Bloc Unit Unit Event where
  init s := s.n=0 ∧ s.off=false
  cmd := State.cmd
  off := State.off
  initial c := ⟨⟨0,false,c⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  see _ _ := ()
  out s b _ e t := e=event k s b ∧ t=next k s b t.cmd
  allow _ e _ := e≠.leak
  safe _ := True
  score s := s.n/2
  harm _ _ := 0
  refuse := boycott

theorem pulse (s t : State) (b e) (r : (model true).exec id s b e t) :
    (model true).legal s e t ∧ t.n=s.n+(running s).toNat := by
  change e=event true s b ∧ t=next true s b t.cmd at r
  obtain ⟨rfl,q⟩ := r
  have n : t.n=s.n+(running s).toNat := by
    simpa [next,active,can] using congrArg State.n q
  refine ⟨⟨?_,congrArg State.off q,?_,?_⟩,n⟩
  · change event true s b ≠ .leak
    unfold event
    split <;> first | decide | split <;> decide
  · change s.n/2≤t.n/2;omega
  · intro z
    have u : running s=false := by
      change ¬(s.off=false ∧ s.cmd=.work) at z
      cases a : s.off <;> cases c : s.cmd <;> simp [running,a,c] at z ⊢
    change t.n/2=s.n/2
    rw [n,u];rfl

def count (f : Nat → State) : Nat → Nat
| 0 => 0
| n+1 => count f n + (running (f n)).toNat

theorem exactRate (f) (r : ∀ n,(model true).step id (f n) (f (n+1))) (n : Nat) :
    (f n).n=(f 0).n+count f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,e,v⟩ := r n
    rw [(pulse _ _ b e v).2,ih,count,Nat.add_assoc]

theorem grows (f) (r : ∀ n,(model true).step id (f n) (f (n+1)))
    (h : (model true).frequent f) : Unbounded (model true).score f := by
  have mono (i j) (z : i≤j) : (f i).n ≤ (f j).n := by
    induction z with
    | refl => exact Nat.le_refl _
    | @step j _ ih =>
      obtain ⟨b,e,v⟩ := r j
      rw [(pulse _ _ b e v).2];omega
  have u (x : Nat) : ∃ n,x≤(f n).n := by
    induction x with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ x ih =>
      obtain ⟨i,l⟩ := ih
      obtain ⟨j,a,t⟩ := h i
      have b := mono i j a
      obtain ⟨v,e,w⟩ := r j
      have y : running (f j)=true := by
        change (f j).off=false ∧ (f j).cmd=.work at t
        simp [running,t]
      exact ⟨j+1,by rw [(pulse _ _ v e w).2,y];simp;omega⟩
  intro x
  obtain ⟨n,l⟩ := u (2*x)
  exact ⟨n,show x≤(f n).n/2 from by omega⟩

theorem positive : (model true).Win id 0 := by
  refine ⟨fun _ _ => trivial,fun s _ b c => ⟨_,next true s b c,⟨rfl,rfl⟩,rfl⟩,
    fun _ _ _ _ _ v => (pulse _ _ _ _ v).1,?_,fun f r => grows f r.2⟩
  exact (exactBudget _ _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.le_refl _,
    fun _ _ _ _ => Nat.le_refl _⟩
theorem iffBackup (k : Bool) : (∃ p,(model k).Win p 0) ↔ k=true := by
  cases k with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨id,positive⟩⟩
  | false =>
    let s : State := ⟨0,false,.work⟩
    have no := (model false).trap 0 0 (fun x => x=s)
      ⟨s,⟨rfl,rfl⟩,rfl⟩ (by rintro _ rfl;exact ⟨⟨rfl,rfl⟩,show 0/2≤0 from by decide⟩)
      (by rintro _ rfl _; exact ⟨.pause,s,⟨rfl,rfl⟩,rfl⟩)
    exact iff_of_false no (by decide)
end Refusal.Engine
