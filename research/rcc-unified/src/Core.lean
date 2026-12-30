import Unbounded
namespace Continuity
variable {S Q C O : Type}
-- The label is the actual external command, not the plant's decoded belief.
structure Spec (Q C O : Type) where
  ok : Q → C → O → Prop
  next : Q → C → O → Q
  wait : Q → C → O → Prop
structure System (S C O : Type) where
  out : S → C → O → S → Prop
  healthy : S → Prop
abbrev Rel (S Q : Type) := S → Q → Prop
variable (m : Spec Q C O) (g : System S C O) (init : Rel S Q)

inductive Reach : Rel S Q where
 | start {s q} : init s q → Reach s q
 | step {s q c o t} : Reach s q → g.out s c o t → Reach t (m.next q c o)

def closed (D : Rel S Q) :=
 (∀ s q, init s q → D s q) ∧
 ∀ s q c o t, D s q → g.out s c o t → D t (m.next q c o)

theorem least (D : Rel S Q) (h : closed m g init D) :
 ∀ s q, Reach m g init s q → D s q := by
 intro s q hq
 induction hq with
 | start a => exact h.1 _ _ a
 | step _ a ih => exact h.2 _ _ _ _ _ ih a

def ready (s : S) (q : Q) :=
 g.healthy s ∧ (∀ c, ∃ o t, g.out s c o t) ∧
 ∀ c o t, g.out s c o t → m.ok q c o
def lag (x y : S × Q) :=
 ∃ c o, g.out x.1 c o y.1 ∧ y.2=m.next x.2 c o ∧ m.wait x.2 c o

def control :=
 (∀ s q, Reach m g init s q → ready m g s q) ∧
 ¬ ∃ f : Nat → S × Q, Reach m g init (f 0).1 (f 0).2 ∧
   ∀ n, lag m g (f n) (f (n+1))

def cert (D : Rel S Q) (r : S × Q → S × Q → Prop) :=
 closed m g init D ∧ (∀ s q,D s q → ready m g s q) ∧ WellFounded r ∧
 ∀ x y, D x.1 x.2 → lag m g x y → r y x

theorem exactControl : control m g init ↔ ∃ D r, cert m g init D r := by
 constructor
 · rintro ⟨safe,never⟩
   let D := Reach m g init
   let r := fun (y x : S × Q) => D x.1 x.2 ∧ lag m g x y
   refine ⟨D,r,⟨fun _ _ h => .start h,fun _ _ _ _ _ h e => .step h e⟩,
      safe,(Moving.wfIff r).mpr ?_,fun _ _ a b => ⟨a,b⟩⟩
   rintro ⟨f,l⟩
   exact never ⟨f,(l 0).1,fun i => (l i).2⟩
 · rintro ⟨D,r,h,safe,wf,k⟩
   refine ⟨fun s q a => safe s q (least _ _ _ D h _ _ a),?_⟩
   rintro ⟨f,j,l⟩
   have all (n) : D (f n).1 (f n).2 := by
     induction n with
     | zero => exact least _ _ _ D h _ _ j
     | succ n ih =>
       obtain ⟨c,o,a,b,_⟩ := l n
       rw [b]
       exact h.2 _ _ _ _ _ ih a
   exact (Moving.wfIff r).mp wf ⟨f,fun n => k _ _ (all n) (l n)⟩

-- Simultaneous obligations, including non-pairwise conflicts.
theorem common (h : control m g init) (s : S) (c : C)
 (a : ∃ q, Reach m g init s q) :
 ∃ o t, g.out s c o t ∧ ∀ q, Reach m g init s q →
    m.ok q c o ∧ Reach m g init t (m.next q c o) := by
 obtain ⟨q,v⟩ := a
 obtain ⟨o,t,e⟩ := (h.1 s q v).2.1 c
 exact ⟨o,t,e,fun u b => ⟨(h.1 s u b).2.2 c o t e,.step b e⟩⟩

-- Fixed specification with an exact required answer. Future command tests.
def response (ans : Q → C → O) (q : Q) : List C → List O
 | [] => []
 | c::cs => let o := ans q c; o :: response ans (m.next q c o) cs

theorem residual (ans : Q → C → O) (det : ∀ q c o, m.ok q c o → o=ans q c)
 (h : control m g init) (s : S) (q u : Q)
 (a : Reach m g init s q) (b : Reach m g init s u) (cs : List C) :
 response m ans q cs = response m ans u cs := by
 induction cs generalizing s q u with
 | nil => rfl
 | cons c cs ih =>
   obtain ⟨o,t,e⟩ := (h.1 _ _ a).2.1 c
   have eq := det q c o ((h.1 _ _ a).2.2 c o t e)
   have eu := det u c o ((h.1 _ _ b).2.2 c o t e)
   simp only [response,← eq,← eu]
   exact congrArg (List.cons o) (ih t _ _ (.step a e) (.step b e))
#print axioms least
#print axioms exactControl
#print axioms common
#print axioms residual
end Continuity
