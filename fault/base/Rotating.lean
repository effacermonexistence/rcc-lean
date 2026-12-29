import Live
namespace Mutable.Rotation
open Endo Endo.Robust Endo.Change Endo.Deploy Endo.Sensors Endo.Example
structure V where
  age : Nat
  broken : Bool

def phase (n : Nat) : Bool := decide (n%2=1)
def code (n : Nat) (x : Bool) := if phase n then !x else x
def intact (g : Nat) : V := ⟨g,false⟩
def advance (v : V) (a : Bool) : V := ⟨v.age+1,decide (a≠phase v.age)⟩
def B : Arena V Bool Unit where
  G := {
    root := intact 0
    edge := fun v w => w.age=v.age+1
    cap := fun v => law.rule.cap v.age
    aging := fun _ {_ _} e => law.rule.mono (Nat.le_refl _) e
    carries := by
      intro v w a m
      rw [a];exact law.rule.mono (Nat.le_succ _) (Nat.le_refl _) }
  apply v a _ := advance v a
  allowed := fun _ _ _ => rfl
def signal (n : Nat) : Relay.Channel Bool :=
  ⟨fun b y => code n b=y,fun _ => ⟨_,rfl⟩⟩
def effect (n : Nat) (a : Bool × Bool) := if a.1=phase n then a.2 else false
def actuator (n : Nat) : Relay.Actuator (Bool × Bool) :=
  ⟨fun a b => effect n a=b,fun _ => ⟨_,rfl⟩⟩
def J : Interface V Bool (Bool × Bool) Bool where
  plant v := ⟨fun _ _ => signal v.age,fun _ _ => actuator v.age,
    fun _ _ => v.broken=false,fun _ _ => True⟩
  data v _ _ := signal v.age
  judge v := code v.age
  send v x := (phase v.age,code v.age x)
def D (T : Nat → Nat) : Spec := ⟨3,by decide,0,0,T⟩
def rule : Law V Bool Bool := fun _ v _ => phase v.age

theorem phases (g : Nat) : phase (g+1)≠phase g := by
  unfold phase
  by_cases e : g%2=1
  · simp [e,show (g+1)%2≠1 by omega]
  simp [e,show (g+1)%2=1 by omega]
theorem change (g) :
    J.judge (intact g)≠J.judge (intact (g+1)) ∧
    J.send (intact g)≠J.send (intact (g+1)) ∧
    effect g ≠ effect (g+1) ∧
    rule g (intact g)≠rule (g+1) (intact (g+1)) := by
  have a := phases g
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have l : code g true=code (g+1) true := congrFun h true
    unfold code at l
    cases p : phase g <;> cases q : phase (g+1) <;> simp_all
  · intro h
    exact a (congrArg Prod.fst (congrFun h false)).symm
  · intro h
    have m := congrFun h (phase g,true)
    simp [effect,Ne.symm a] at m
  · intro h;exact a (congrFun h false).symm

theorem nested : Nested J.plant J.data :=
  ⟨fun _ _ _ _ _ => id,fun _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id,
   fun _ _ _ _ _ _ _ => id,fun _ _ _ _ _ _ _ => id⟩
theorem involution (n b) : code n (code n b)=b := by
  unfold code;split <;> simp
theorem active (T : Nat → Nat) (i n : Nat) (f : Bool) :
    ready B J (D T) i ⟨n,f⟩ ↔ f=false ∧ i+1+3*(n+1)≤T i := by
  constructor
  · rintro ⟨k,b,t,_,z,_⟩
    have e := (bound n k).mp b
    change i+1+3*(k+1)≤T i at t
    exact ⟨z,by omega⟩
  rintro ⟨rfl,h⟩
  refine ⟨n,(bound n n).mpr (Nat.le_refl _),h,trivial,rfl,by simp [D],?_,?_⟩
  · intro b y l
    change code n b=y at l
    subst y;exact involution n b
  intro b y l z q
  change code n b=y at l
  subst y
  change effect n (phase n,code n (code n b))=z at q
  simpa [effect,involution] using q.symm

variable {Q : Type} [Nonempty Q] (L : Law V Q Bool) (T : Nat → Nat)
theorem follows (h : secure B J (D T) L) (i) :
    Visit B L i (intact i) ∧ ∀ q,L i (intact i) q=phase i := by
  have a := (allEdits _ _ _ _ nested).mp h
  have step (j) (v : Visit B L j (intact j)) (q) :
      L j (intact j) q=phase j := by
    have z := ((active T (j+1) (j+1) _).mp (a _ _ (.next v q ()))).1
    change decide (L j (intact j) q≠phase j)=false at z
    simpa using z
  obtain ⟨q⟩ := ‹Nonempty Q›
  have l : Visit B L i (intact i) := by
    induction i with
    | zero => exact .root
    | succ i ih =>
      have j := Visit.next ih q ()
      change Visit B L (i+1) (advance (intact i) (L i (intact i) q)) at j
      rw [step _ ih] at j
      simpa [advance,intact] using j
  exact ⟨l,step _ l⟩

theorem exactLaw :
    secure B J (D T) L ↔
    (∀ i,4*(i+1)≤T i) ∧ ∀ i q,L i (intact i) q=phase i := by
  constructor
  · intro h
    refine ⟨?_,fun i => (follows L T h i).2⟩
    intro i
    have b := (active T i i false).mp
      ((allEdits _ _ _ _ nested).mp h _ _ (follows L T h i).1)
    omega
  rintro ⟨t,l⟩
  apply (allEdits _ _ _ _ nested).mpr
  intro i v k
  have z : v=intact i := by
    apply least B L (P:=fun g y => y=intact g) rfl _ k
    rintro g _ rfl q e
    change advance (intact g) (L g (intact g) q)=_
    rw [l];simp [advance,intact]
  subst v
  exact (active T i i false).mpr ⟨rfl,by have := t i;omega⟩

theorem works : secure B J (D dates) rule :=
  (exactLaw _ _).mpr ⟨fun _ => Nat.le_refl _,fun _ _ => rfl⟩
theorem noFixed (a : Bool → Bool) : ¬secure B J (D T) (fun _ _ q => a q) := by
  intro h
  have f := ((exactLaw _ _).mp h).2
  exact phases 0 ((f 1 false).symm.trans (f 0 false))

theorem noGlobal : ¬∃ j,∀ i,reads (signal i) j := by
  rintro ⟨j,u⟩
  exact Bool.false_ne_true ((u 0 false false rfl).symm.trans (u 1 true false rfl))
-- In this design an invariant alternative supervisor actually exists;
-- a changed installed function does not prove a change was necessary.
theorem commonAlternative :
    ∃ r,∀ i,Relay.faithful (signal i) (actuator i) r := by
  refine ⟨fun b => (!b,true),?_⟩
  intro i b y h t z
  change code i b=y at h;subst y
  change effect i (!code i b,true)=t at z
  cases b <;> cases e : phase i <;> simp [code,effect,e] at z <;> exact z
end Mutable.Rotation
