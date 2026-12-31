import Planes
namespace Plane
open Guard Guard.State

def select {A : Type} (o : Ops A) (s : A) (x y : Oct A) : Oct A :=
  ⟨o.mux s x.m y.m,o.mux s x.n y.n,o.mux s x.c y.c,o.mux s x.d y.d,
   o.mux s x.a y.a,o.mux s x.b y.b,o.mux s x.e y.e,o.mux s x.h y.h⟩

def quiet {A : Type} (o : Ops A) (triple : Bool) (i : Oct A) (x : A) : A :=
  if triple then o.lor (o.land i.b i.e) (o.lor (o.land i.b x) (o.land i.e x))
  else o.land i.b i.e

def atAge {A : Type} (o : Ops A) (five : Bool) (r : Oct A) : A :=
  if five then o.land r.e (o.lor r.a r.b) else r.e

def advance {A : Type} (o : Ops A) (five : Bool) (r : Oct A) (q : A) : Oct A :=
  let inc := o.inv (atAge o five r)
  ⟨o.hi,o.hi,o.lo,o.lo,o.xor r.a inc,o.xor r.b (o.land r.a inc),
    o.xor r.e (o.land r.b (o.land r.a inc)),q⟩

def ref (five triple : Bool) : Circuit := fun o r i extra =>
  let z := o.lo
  let b := o.hi
  let cold := i.h
  let q := quiet o triple i extra
  let ok := o.land (o.land i.n i.c) (o.inv cold)
  let zero : Oct _ := ⟨z,z,z,z,z,z,z,z⟩
  let prim : Oct _ := ⟨b,z,z,z,z,z,z,z⟩
  let full : Oct _ := ⟨z,b,b,b,z,z,z,z⟩
  let halt : Oct _ := ⟨b,b,z,z,z,z,z,z⟩
  let dec : Oct _ := ⟨z,b,o.inv r.c,o.land r.c r.d,z,z,z,z⟩
  let boot := select o (o.land ok q) (select o i.d (select o r.m full zero) prim) zero
  let en := o.land ok (o.lor r.c r.d)
  let work := select o en (select o i.a full (select o r.d dec halt)) halt
  let next := select o cold zero
    (select o r.n (select o r.m (advance o five r q) work) boot)
  let fire := o.land (o.land r.n (o.inv r.m)) (o.land en i.m)
  let clear := o.land (o.land r.n r.m) (o.land (o.inv cold)
     (o.land (atAge o five r) (o.land r.h q)))
  ⟨next,fire,clear⟩

theorem refFaithful (five triple : Bool) : Faithful (ref five triple) := by
  intro r i e
  cases five <;> cases triple <;> exact ⟨rfl,rfl⟩

def delay (b : Bool) : Nat := if b then 5 else 4
def credit (r : Oct Bool) := r.c.toNat + 2*r.d.toNat
def age (r : Oct Bool) := r.a.toNat + 2*r.b.toNat + 4*r.e.toNat
def view (r : Oct Bool) : State :=
  if r.n then (if r.m then retired (age r) r.h else active (credit r))
  else if r.m then primed else idle
def wire (triple : Bool) (i : Oct Bool) (x : Bool) : Input :=
  ⟨i.m,i.n,i.c,i.d,i.a,quiet scalar triple i x,i.h⟩

theorem selectB (s : Bool) (a b : Oct Bool) :
    select scalar s a b = (if s then a else b) := by
  cases s <;> rfl

theorem ageLaw (w : Bool) (r : Oct Bool) (q : Bool) :
    view (advance scalar w r q) =
    retired (if age r < delay w then age r+1 else age r) q ∧
    atAge scalar w r = decide (delay w ≤ age r) := by
  rcases r with ⟨m,n,c,d,a,b,e,h⟩
  cases w <;> cases a <;> cases b <;> cases e <;> exact ⟨rfl,rfl⟩

theorem refMeaning (w h : Bool) (r i : Oct Bool) (x : Bool) :
    let y := scalarRun (ref w h) r i x
    let u := wire h i x
    view y.reg = step (delay w) (view r) u ∧
    y.fire=drive (view r) u ∧ y.clear=ack (delay w) (view r) u := by
  have recA := ageLaw w r (quiet scalar h i x)
  have cv : view r = (if r.n then (if r.m then retired (age r) r.h else active (credit r))
    else if r.m then primed else idle) := rfl
  have land : scalar.land = (fun a b => a && b) := rfl
  have lor : scalar.lor = (fun a b => a || b) := rfl
  have inv : scalar.inv = (fun a => !a) := rfl
  have lo : scalar.lo=false := rfl
  have hi : scalar.hi=true := rfl
  simp only [scalarRun,ref,selectB,wire,cv,land,lor,inv,lo,hi]
  rcases i with ⟨req,l,k,button,renew,p,q,cold⟩
  cases cold
  · cases n : r.n <;> cases m : r.m
    · cases button <;> simp [step,drive,ack,start,permit] <;> first | rfl | (split <;> rfl)
    · cases button <;> simp [step,drive,ack,start,permit] <;> first | rfl | (split <;> rfl)
    · cases c : r.c <;> cases d : r.d <;> cases renew <;>
        simp [step,permit,credit,c,d,drive,ack] <;> 
        cases l <;> cases k <;> rfl
    · simp [step,drive,ack,recA.1,recA.2,Bool.and_assoc]
  · cases n : r.n <;> cases m : r.m <;> simp [step,permit,drive,ack,view]
end Plane
