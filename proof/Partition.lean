import Minimum
namespace Audit
open Info Gap
variable {X C A O S : Type}
variable (G : Game X C A O) (s : X → S) (W : Bel X → Prop) (c : C)
def good (B : Bel X) (a : A) :=
  localOK G B c a ∧ ∀ o,W (post G B c a o)
def slice (B : Bel X) (P : S → Prop) := fun x => B x ∧ P (s x)
def rest (B : Bel X) (P : S → Prop) := fun x => B x ∧ ¬P (s x)

-- Anchor the first block on an arbitrary active state. All its
-- sensor-equivalent states stay together. Decoder choices for this
-- block never constrain the tail; the receiver remembers the message.
theorem pivot (B : Bel X) (x : X) (hx : B x) (k : Nat) :
    feasible G s W B c (k+1) ↔
    ∃ P : S → Prop, P (s x) ∧ (∃ a,good G W c (slice s B P) a) ∧
      feasible G s W (rest s B P) c k := by
  classical
  constructor
  · rintro ⟨e,d,r,h⟩
    let j := e (s x)
    let drop := fun n : Nat => if n<j then n else n-1
    let undo := fun i : Nat => if i<j then i else i+1
    let P := fun t => e t=j
    refine ⟨P,rfl,⟨d j,h j⟩,fun t => drop (e t),fun i => d (undo i),?_,?_⟩
    · rintro y ⟨w,m⟩
      have := r _ w
      have inside : j<k+1 := r x hx
      change e (s y)≠j at m
      simp only [drop];split <;> omega
    intro i
    have z : part s (rest s B P) (fun t => drop (e t)) i=part s B e (undo i) := by
      funext y
      change ((B y ∧ e (s y)≠j) ∧ drop (e (s y))=i) = (B y ∧ e (s y)=undo i)
      unfold drop undo;apply propext;split <;> split <;> constructor
      all_goals first
        | rintro ⟨⟨a,b⟩,l⟩;exact ⟨a,by omega⟩
        | rintro ⟨a,b⟩;exact ⟨⟨a,by omega⟩,by omega⟩
    rw [z];exact h _
  rintro ⟨P,_,⟨a,m⟩,e,d,r,h⟩
  let join := fun y => if P y then 0 else e y+1
  refine ⟨join,fun i => if i=0 then a else d (i-1),?_,?_⟩
  · intro y u
    unfold join;split
    · omega
    next b => exact Nat.succ_lt_succ (r y ⟨u,b⟩)
  intro i
  cases i with
  | zero =>
    have z : part s B join 0=slice s B P := by
      funext y;by_cases b : P (s y) <;> simp [part,join,slice,b]
    rw [z];exact m
  | succ i =>
    have z : part s B join (i+1)=part s (rest s B P) e i := by
      funext y;by_cases b : P (s y) <;> simp [part,join,rest,b]
    rw [z]
    exact h i

theorem certificate (k r) (bad : Bel X → Prop)
    (lost : ∀ B,bad B → ¬Stage G s k r B) :
    ∀ B,bad B → B=G.init → ¬Live G s k := by
  rintro _ h rfl l
  exact lost _ h (neverLost _ _ _ l _)
end Audit
