import Hybrid
namespace Continuity
-- S is a publicly available information state, never a hidden version id.
structure Spec (S A : Type) where
  stop : S → Prop
  progress : S → A → Prop
  next : S → A → S → Prop

variable {S A : Type} (g : Spec S A)
def pre (W : S → Prop) (s : S) : Prop :=
  g.stop s ∧ ∃ a, g.progress s a ∧ (∃ y, g.next s a y) ∧
    ∀ y, g.next s a y → W y

def viable (x : S) := ∃ W : S → Prop, W x ∧ ∀ s, W s → pre g W s

inductive Reach (p : List S → A) (x : S) : List S → S → Prop
| start : Reach p x [] x
| move {h s y} : Reach p x h s → g.next s (p (s::h)) y → Reach p x (s::h) y

def runs (x : S) := ∃ p : List S → A, ∀ h s, Reach g p x h s →
  g.stop s ∧ g.progress s (p (s::h)) ∧ ∃ y, g.next s (p (s::h)) y

theorem exact (x : S) : runs g x ↔ viable g x := by
  classical
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨fun s => ∃ h, Reach g p x h s, ⟨[],.start⟩,?_⟩
    rintro s ⟨h,r⟩
    have e := hp h s r
    exact ⟨e.1,p (s::h),e.2.1,e.2.2,fun _ t => ⟨_,.move r t⟩⟩
  · rintro ⟨W,hx,f⟩
    let d := (f x hx).2.choose
    let a := fun s => if h : W s then (f s h).2.choose else d
    let p := fun l : List S => a (l.headD x)
    have ok (s : S) (h : W s) : g.progress s (a s) ∧ (∃ y, g.next s (a s) y) ∧
        ∀ y, g.next s (a s) y → W y := by
      simp only [a,dif_pos h]
      exact (f s h).2.choose_spec
    refine ⟨p, fun h s r => ?_⟩
    have w : W s := by
      induction r with
      | start => exact hx
      | move _ t ih => exact (ok _ ih).2.2 _ t
    exact ⟨(f s w).1,(ok s w).1,(ok s w).2.1⟩

def layer : Nat → S → Prop
| 0 => g.stop
| n+1 => pre g (layer n)

theorem upper (x : S) (v : viable g x) (n : Nat) : layer g n x := by
  obtain ⟨W,h,f⟩ := v
  suffices ∀ s, W s → layer g n s from this x h
  induction n with
  | zero => exact fun s w => (f s w).1
  | succ n ih =>
    intro s w
    obtain ⟨u,a,b,c,d⟩ := f s w
    exact ⟨u,a,b,c,fun y t => ih y (d y t)⟩

theorem stable (n : Nat) (h : ∀ s, layer g n s → layer g (n+1) s) (x : S) :
    runs g x ↔ layer g n x :=
  (exact g x).trans ⟨fun v => upper g x v n, fun u => ⟨layer g n,u,h⟩⟩

def fromExchange {X U Z : Type} (arena : S → Hybrid.Arena X U Z)
    (B : S → X → Prop) (t m n : Nat) (good : S → A → Prop) (step : S → A → S → Prop) :
    Spec S A := ⟨fun s => Hybrid.can (arena s) (B s) t m n,good,step⟩

theorem bridge {X U Z : Type} (arena : S → Hybrid.Arena X U Z)
    (B : S → X → Prop) (t m n : Nat) (good : S → A → Prop) (step : S → A → S → Prop)
    (x : S) : runs (fromExchange arena B t m n good step) x ↔
    viable (⟨fun s => Hybrid.win (arena s) t (B s) m n,good,step⟩ : Spec S A) x := by
  rw [exact]
  have eq : (fun s => Hybrid.can (arena s) (B s) t m n) =
      (fun s => Hybrid.win (arena s) t (B s) m n) :=
    funext fun s => propext (Hybrid.exact ..)
  unfold fromExchange
  rw [eq]

def delay (k : Nat) : Spec Nat Unit := ⟨fun i => i<k,fun _ _ => True,fun i _ j => j=i+1⟩
theorem finiteOnly (k n i : Nat) : layer (delay k) n i ↔ i+n<k := by
  induction n generalizing i with
  | zero => simp [layer,delay]
  | succ n ih =>
    rw [layer,pre]
    simp only [delay,exists_eq', exists_const, true_and, forall_eq]
    specialize ih (i+1)
    unfold delay at ih
    rw [ih]
    rw [show (∃ y : Nat, y = i + 1) ↔ True from iff_true_intro ⟨_,rfl⟩, true_and]
    omega

theorem late (n : Nat) : layer (delay (n+1)) n 0 ∧ ¬ runs (delay (n+1)) 0 := by
  refine ⟨(finiteOnly ..).mpr (by omega),fun h => ?_⟩
  have := (finiteOnly ..).mp (upper _ _ ((exact _ _).mp h) (n+1))
  omega
end Continuity
#print axioms Continuity.exact
#print axioms Continuity.upper
#print axioms Continuity.stable
#print axioms Continuity.bridge
#print axioms Continuity.finiteOnly
#print axioms Continuity.late
