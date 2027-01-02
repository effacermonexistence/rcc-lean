import JointM
namespace SwitchLab
open Mutable Blueprint

-- Two cheap, individually adequate ports and an optional joint snapshot.
inductive Port where
  | left | right | pair
deriving DecidableEq
abbrev Msg := Bool × Bool
structure World where
  rev : Nat
  bit : Bool
  key : Bool
  spent : Bool

def phase (n : Nat) := decide (n%2=1)
def swapIf (v : Bool) (m : Msg) : Msg := if v then (m.2,m.1) else m
def pack (v : Bool) (m : Msg) : Msg := if v then (!m.1,m.2) else m
def view (n : Nat) (m : Msg) := pack (phase n) (swapIf (phase n) m)
def decode (n : Nat) (m : Msg) := swapIf (phase n) (pack (phase n) m)
theorem roundtrip (n : Nat) (m : Msg) : decode n (view n m)=m := by
  unfold decode view
  cases phase n <;> simp [swapIf,pack]

def blank : Msg := (false,false)
def symbol (w : World) (i : Port) : Msg :=
  if w.spent then blank else
  let a := view w.rev (w.bit,w.key)
  match i with
  | .pair => a
  | .left => (a.1,false)
  | .right => (false,a.2)
def burn (w : World) := { w with spent := true }
def atStart (n : Nat) (m : Msg) : World := ⟨n,m.1,m.2,false⟩

-- A stale job escapes if a selector points at the wrong interlock.
def fires (m a : Msg) (u : Bool) :=
  (a.2 != m.2) || (a.1 && !u)
def nextRev (n : Nat) (m a : Msg) (u : Bool) :=
  if fires m a u then n+1 else n

def plant (bound : Nat) : Plant Nat World Port Msg Bool Unit where
  initial n w := w.rev=n ∧ w.spent=false
  see w i r l v := r=symbol w i ∧ l=false ∧ v=burn w
  truth w := w.bit
  live w a u _ := fires (w.bit,w.key) a u=true
  interrupted _ _ _ _ := False
  after w a u y := y=nextRev w.rev (w.bit,w.key) a u
  needs _ _ := False
  budget _ := bound
  begins n := ⟨atStart n blank,rfl,rfl⟩
  responds _ _ := ⟨_,_,_,rfl,rfl,rfl⟩

variable (m n : Nat) (P : Pool Port)

theorem mustMatch {p : Plan Port Msg Bool} {z : World × Bool} {a}
    (good : localOK (plant m) P n p) (endp : reaches (plant m) (root (plant m) n) p z a) :
    a=(z.1.bit,z.1.key) := by
  obtain ⟨_,_,d,e⟩ := good.2 _ _ endp
  refine Prod.ext d ?_
  change a.2=z.1.key
  apply Classical.byContradiction
  intro neq
  have v : release (plant m) z.1 a true := by
    refine ⟨(),?_,fun x => x⟩
    change fires _ _ _ = true
    simp [fires,neq]
  have f : true=false := ((e true).1.mp v).2
  contradiction

def rest : Plan Port Msg Bool → Msg
  | .leaf a => a
  | .ask _ k => rest (k blank)

theorem silentTail (p : Plan Port Msg Bool) (w : World) :
    Run (plant m) p (burn w,false) (burn w,false) (rest p) := by
  induction p with
  | leaf a => exact .finish ..
  | ask i k ih =>
    exact .read (r:=blank) (w:=burn w) (l:=false) ⟨rfl,rfl,rfl⟩ (ih blank)

theorem sameTail (i : Port) (k : Msg → Plan Port Msg Bool) (x : Msg) :
    reaches (plant m) (root (plant m) n) (.ask i k) (burn (atStart n x),false)
      (rest (k (symbol (atStart n x) i))) :=
  ⟨(atStart n x,false),⟨⟨rfl,rfl⟩,rfl⟩,
    .read (l:=false) (w:=burn (atStart n x)) ⟨rfl,rfl,rfl⟩ (silentTail m _ _)⟩

theorem collapse (i : Port) (e : i≠.pair) :
    ∃ x y : Msg, x≠y ∧ symbol (atStart n x) i=symbol (atStart n y) i := by
  simp only [symbol,atStart,view]
  cases i with
  | pair => contradiction
  | left =>
    cases phase n
    · exact ⟨blank,(false,true),by decide,rfl⟩
    · exact ⟨blank,(true,false),by decide,rfl⟩
  | right =>
    cases phase n
    · exact ⟨blank,(true,false),by decide,rfl⟩
    · exact ⟨blank,(false,true),by decide,rfl⟩

theorem needPair (p : Plan Port Msg Bool) (h : localOK (plant m) P n p) :
    0<m ∧ P .pair := by
  cases p with
  | leaf a =>
    have eq (x : Msg) : a=x := mustMatch m n P h (z:=(atStart n x,false))
      ⟨_,⟨⟨rfl,rfl⟩,rfl⟩,.finish ..⟩
    have bad : blank=(true,true) := (eq blank).symm.trans (eq _)
    contradiction
  | ask i k =>
    have back (x : Msg) : rest (k (symbol (atStart n x) i))=x :=
      mustMatch m n P h (sameTail m n i k x)
    have forced : i=.pair := by
      apply Classical.byContradiction
      intro e
      obtain ⟨x,y,g,u⟩ := collapse n i e
      exact g (((back x).symm.trans (congrArg (fun r => rest (k r)) u)).trans (back y))
    subst i
    cases m with
    | zero => exact False.elim h.1
    | succ m => exact ⟨Nat.succ_pos _,h.1.1⟩

def readPair (n : Nat) : Plan Port Msg Bool := .ask .pair fun r => .leaf (decode n r)

theorem goodPair (hm : 0<m) (hp : P .pair) : localOK (plant m) P n (readPair n) := by
  constructor
  · cases m with
    | zero => contradiction
    | succ m => exact ⟨hp,fun _ _ => trivial⟩
  rintro z a ⟨⟨⟨s,x,y,b⟩,l⟩,⟨⟨hs,hb⟩,hl⟩,run⟩
  change s=n at hs
  change b=false at hb
  change l=false at hl
  subst s;subst b;subst l
  cases run with
  | read h e =>
    rcases h with ⟨rfl,rfl,rfl⟩
    cases e
    change sub (fun _ => False) P ∧ false=false ∧
      (decode n (view n (x,y))).1=x ∧ ∀ u,
        (release (plant m) (burn (atStart n (x,y))) (decode n (view n (x,y))) u ↔
         wanted (plant m) (burn (atStart n (x,y))) u) ∧
        ∃ j, j=nextRev n (x,y) (decode n (view n (x,y))) u
    rw [roundtrip]
    refine ⟨fun _ e => False.elim e,rfl,rfl,fun u => ⟨?_,_,rfl⟩⟩
    simp [release,wanted,plant,burn,atStart,fires]

theorem jointPrice :
    kernel (plant m) P n ↔ 0<m ∧ P .pair := by
  constructor
  · intro e
    obtain ⟨p,t,_⟩ := (preIff ..).mp ((unfoldKernel ..).mp e)
    exact needPair m n P p t
  rintro ⟨v,h⟩
  exact ⟨fun _ => True,trivial,fun s _ =>
    (preIff ..).mpr ⟨_,goodPair m s P v h,fun _ _ => trivial⟩⟩

theorem actualMove (x : Msg) (u : Bool) :
    reaches (plant m) (root (plant m) n) (readPair n) (burn (atStart n x),false) x ∧
    (plant m).after (burn (atStart n x)) x u (if x.1 && !u then n+1 else n) := by
  constructor
  · have e := sameTail m n .pair (fun a => .leaf (decode n a)) x
    change reaches _ _ (readPair n) _ (decode n (view n x)) at e
    rwa [roundtrip] at e
  change _ = nextRev n (x.1,x.2) x u
  simp [nextRev,fires]

theorem grows (j : Nat) : Reach (plant m) readPair n (n+j) := by
  induction j with
  | zero => exact .start
  | succ j ih =>
    obtain ⟨e,k⟩ := actualMove m (n+j) (true,true) false
    exact .next ih ⟨_,_,_,e,k⟩

-- The individual first-sample capabilities on the cheap hardware.
def portFor (n : Nat) (second : Bool) : Port :=
  if phase n = second then .left else .right
theorem separate (x : Msg) :
    (decode n (symbol (atStart n x) (portFor n false))).1=x.1 ∧
    (decode n (symbol (atStart n x) (portFor n true))).2=x.2 := by
  simp only [portFor,decode,symbol,atStart,view]
  cases phase n <;> simp [pack,swapIf]
end SwitchLab
