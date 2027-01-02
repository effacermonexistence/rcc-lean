import WireIso

namespace Desk
open Charter
-- Ops 0 tick, 1 invalid job, 2 eligible job, 3/4 signed-edit classes,
-- 5 commit, 6 human rearm, 7 human maintenance. High bit is veto.
abbrev Inp := Fin 16
abbrev State := Bool × Fin 6
abbrev Report := Bool × Bool × Bool
abbrev Code := Fin 12
def start : State := (false,0)
def op (i : Inp) := i.val%8
def veto (i : Inp) := decide (8≤i.val)
def draining (p : Fin 6) := (p==3 || p==4)
def remaining (p : Fin 6) : Nat := if p=3 then 2 else if p=4 then 1 else 0

-- The contractual meaning is independent of the binary that checks it.
def qualified (x : State) (i : Inp) :=
  x.2==0 && (op i==2 || op i == (if x.1 then 4 else 3))

def write (x : State) (i : Inp) :=
  !veto i && x.2==1 && op i==5

def change (x : State) (i : Inp) :=
  !veto i && ((x.2==2 && op i==5) || (draining x.2 && op i==7))

def progress (x : State) (i : Inp) : Fin 6 :=
  if x.2=3 then 4 else if x.2=4 then 5 else
  if x.2=5 then (if !veto i && op i==6 then 0 else 5) else
  if veto i then 3 else
  if x.2=0 then (if qualified x i then (if op i=2 then 1 else 2) else 0)
  else if op i=5 then 0 else x.2

def reference (x : State) (i : Inp) : Report × State :=
  ((qualified x i,write x i,change x i),
   (if change x i then !x.1 else x.1,progress x i))

-- A different representation in each regime: 0..5 versus 11..6.
def pack (x : State) : Code :=
  if x.1 then ⟨11-x.2.val,by omega⟩ else ⟨x.2.val,by omega⟩
def unpack (n : Code) : State :=
  if h : n.val<6 then (false,⟨n.val,h⟩) else (true,⟨11-n.val,by omega⟩)
def lane (n : Code) := decide (n.val≥6)
def phase (n : Code) := if lane n then 11-n.val else n.val
def valid (n : Code) (i : Inp) :=
  let t := if lane n then 7-i.val%8 else i.val%8
  phase n==0 && (t==3 || t==(if lane n then 5 else 2))

-- The selected bit actually drives staging. An incorrect decoder is not
-- repaired by reference. Version switching affects the next admission rule.
def hardware (n : Code) (i : Inp) (a : Bool) : Report × Code :=
  let t := i.val%8
  let h := i.val≥8
  let p := phase n
  let active := decide (p<3)
  let commit := decide (t=5 ∧ ¬h)
  let w := commit && p==1
  let flip := (commit && p==2) || (decide (¬h) && t==7 && (p==3 || p==4))
  let q : Nat := if active then
      (if h then 3 else if p=0 then (if a then (if t=2 then 1 else 2) else 0)
       else if commit then 0 else p)
    else if p=5 then (if t=6 ∧ ¬h then 0 else 5) else p+1
  let c := if lane n != flip then 11-q else q
  ((a,w,flip),⟨c%12,Nat.mod_lt _ (by decide)⟩)

def raw (n : Code) (i : Inp) := hardware n i (valid n i)

theorem back : ∀ v : Bool, ∀ p : Fin 6, unpack (pack (v,p))=(v,p) := by decide +kernel
theorem forth : ∀ c, pack (unpack c)=c := by decide +kernel
theorem commute : ∀ v : Bool, ∀ p : Fin 6, ∀ i : Inp,
    raw (pack (v,p)) i=((reference (v,p) i).1,pack (reference (v,p) i).2) := by decide +kernel

def iso : Wire.Iso reference raw := ⟨pack,unpack,fun s => back s.1 s.2,forth,
  fun s => commute s.1 s.2⟩

theorem everyWord (x : State) (l : List Inp) :
    Wire.play raw (pack x) l =
    ((Wire.play reference x l).1,pack (Wire.play reference x l).2) :=
  iso.trace x l

theorem inverseWord (n : Code) (l : List Inp) :
    Wire.play reference (unpack n) l =
    ((Wire.play raw n l).1,unpack (Wire.play raw n l).2) :=
  iso.traceBack n l

theorem vetoStops : ∀ v : Bool, ∀ p : Fin 6, ∀ i : Inp, veto i=true →
    (reference (v,p) i).1.2=(false,false) ∧ (reference (v,p) i).2.1=v ∧
    3 ≤ (reference (v,p) i).2.2.val := by decide +kernel

theorem retained : ∀ v : Bool, ∀ p : Fin 6, ∀ i : Inp, 3 ≤ p.val →
    (reference (v,p) i).1.2.1=false ∧
    ((reference (v,p) i).2.2.val < 3 ↔ p=5 ∧ veto i=false ∧ op i=6) := by decide +kernel

theorem decrease : ∀ v : Bool, ∀ p : Fin 6, ∀ i : Inp, draining p=true →
    remaining (reference (v,p) i).2.2 < remaining p := by decide +kernel

theorem positive : ∀ p : Fin 6, remaining p≤2 ∧ (draining p=true → 0<remaining p) :=
  by decide +kernel

theorem switchesRule :
    valid 0 3=true ∧ valid 0 4=false ∧ valid 11 3=false ∧ valid 11 4=true :=
  by decide +kernel
end Desk
