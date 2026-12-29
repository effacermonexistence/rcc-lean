import EProbe
namespace Challenge.Game
/- Private summary s, selected move a, public observation o, next private
   summary t. Good checks safety AND successful decoding of the due
   verdict, with a fixed public decoding table ans, at this very move. -/
variable {S A O Y : Type}
abbrev Link (S A O : Type) := S → A → O → S → Prop
abbrev Safe (S A O Y : Type) := S → A → (O → Y) → Prop
variable (T : Link S A O) (G : Safe S A O Y)
def post (B : S → Prop) (a : S → A) (o : O) (t : S) :=
  ∃ s, B s ∧ T s (a s) o t
def rounds : Nat → (S → Prop) → Prop
  | 0,_ => True
  | n+1,B => ∃ (a : S → A) (ans : O → Y),
    (∀ s, B s → G s (a s) ans) ∧ ∀ o, rounds n (post T B a o)

/- Arbitrary private histories, possibly many per summary. -/
def succs {I : Type} (f : I → S) (a : I → A) (o : O) :=
  {j : I × S // T (f j.1) (a j.1) o j.2}
def history : Nat → (I : Type) → (I → S) → Prop
  | 0,_,_ => True
  | n+1,I,f => ∃ (a : I → A) (ans : O → Y),
    (∀ i, G (f i) (a i) ans) ∧ ∀ o, history n (succs T f a o) (fun j => j.val.2)

theorem compress [Inhabited A] (n : Nat) {I : Type} {f : I → S} (ok : history T G n I f)
    (B : S → Prop) (part : ∀ s, B s → ∃ i, f i=s) : rounds T G n B := by
  classical
  induction n generalizing I B with
  | zero => trivial
  | succ n ih =>
    rw [history] at ok
    obtain ⟨a,ans,g,nxt⟩ := ok
    let pick : S → A := fun s => if h : B s then a (Classical.choose (part s h)) else default
    have p (s) (h : B s) : ∃ i, f i=s ∧ pick s=a i :=
      ⟨_,Classical.choose_spec (part s h),dif_pos h⟩
    rw [rounds]
    refine ⟨pick,ans,?_,fun o => ih (nxt o) _ ?_⟩
    · intro s l
      obtain ⟨i,u,v⟩ := p s l
      rw [v,←u];exact g i
    · rintro t ⟨s,h,e⟩
      obtain ⟨i,u,v⟩ := p s h
      exact ⟨⟨(i,t),by change T (f i) (a i) o t;rw [u,←v];exact e⟩,rfl⟩
theorem expand (n : Nat) (B : S → Prop) (ok : rounds T G n B) {I : Type}
    (f : I → S) (part : ∀ i, B (f i)) : history T G n I f := by
  induction n generalizing I B with
  | zero => trivial
  | succ n ih =>
    rw [rounds] at ok
    obtain ⟨a,ans,g,nxt⟩ := ok
    rw [history]
    exact ⟨fun i => a (f i),ans,fun i => g _ (part i),fun o =>
      ih _ (nxt o) _ (fun j => ⟨_,part j.val.1,j.property⟩)⟩
theorem exactHorizon [Inhabited A] (n : Nat) {I : Type} (f : I → S) :
    history T G n I f ↔ rounds T G n (fun s => ∃ i, f i=s) :=
  ⟨fun h => compress T G n h _ (fun _ h => h),
   fun h => expand T G n _ h f (fun i => ⟨i,rfl⟩)⟩

def closed (R : (S → Prop) → Prop) :=
  ∀ B, R B → ∃ (a : S → A) (ans : O → Y),
  (∀ s, B s → G s (a s) ans) ∧ ∀ o, R (post T B a o)
theorem inductionSafe {R} (cl : closed T G R) (B) (h : R B) (n) : rounds T G n B := by
  induction n generalizing B with
  | zero => trivial
  | succ n ih =>
    obtain ⟨a,g,u,f⟩ := cl B h
    rw [rounds];exact ⟨a,g,u,fun o => ih _ (f o)⟩
theorem stable (n : Nat) (eq : ∀ B, rounds T G n B ↔ rounds T G (n+1) B) :
    closed T G (rounds T G n) := by
  intro B h
  exact (eq B).mp h

/- World x is already known when its bit must be answered, BUT
   the only earlier packet was sent before the bit could be known. -/
def early (obs : Bool → Bool) := ∃ p : Bool → Bool,
  (∀ i j, obs i=obs j → p i=p j) ∧ (∀ i j, p i=p j → i=j)
theorem late : early id ∧ ¬early (fun _ => false) := by
  refine ⟨⟨id,fun _ _ h => h,fun _ _ h => h⟩,?_⟩
  rintro ⟨_,p,e⟩
  exact Bool.noConfusion (e _ _ (p true false rfl))
abbrev bits := Bool × Bool
def parity (x : bits) := xor x.1 x.2
theorem pooling :
    (¬∀ x y : bits, x.1=y.1 → parity x=parity y) ∧
    (¬∀ x y : bits, x.2=y.2 → parity x=parity y) ∧
    ∀ x y : bits, x.1=y.1 → x.2=y.2 → parity x=parity y := by
  refine ⟨fun h => ?_,fun h => ?_,fun x y a b => congrArg _ (Prod.ext a b)⟩
  · exact Bool.noConfusion (h (false,false) (false,true) rfl)
  · exact Bool.noConfusion (h (false,false) (true,false) rfl)
end Challenge.Game

#print axioms Challenge.Game.compress
#print axioms Challenge.Game.expand
#print axioms Challenge.Game.exactHorizon
#print axioms Challenge.Game.inductionSafe
#print axioms Challenge.Game.stable
#print axioms Challenge.Game.late
#print axioms Challenge.Game.pooling
