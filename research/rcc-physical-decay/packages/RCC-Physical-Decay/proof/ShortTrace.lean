import Transient

namespace ShortTrace
open Transient
variable {S : Type} {g : Graph S} {p : S → Prop} {x y z : S} {a b n : Nat}

theorem split (w : Walk g p x y a b n) (v : S) :
    Walk g (fun s => p s ∧ s≠v) x y a b n ∨
    ∃ u c i e f j, Walk g p x v u c i ∧ Walk g p v y e f j ∧
      a=u+e ∧ b=c+f ∧ n=i+j := by
  induction w with
  | nil x h =>
    by_cases k : x=v
    · subst v;exact .inr ⟨0,0,0,0,0,0,.nil x h,.nil x h,rfl,rfl,rfl⟩
    exact .inl (.nil x ⟨h,k⟩)
  | @step x y z a b u c m h e tail ih =>
    by_cases k : x=v
    · subst v
      exact .inr ⟨0,0,0,_,_,_,.nil x h,.step h e tail,by omega,by omega,by omega⟩
    rcases ih with ok|⟨d,l,i,q,r,j,left,right,s,t,o⟩
    · exact .inl (.step ⟨h,k⟩ e ok)
    exact .inr ⟨_,_,_,_,_,_,.step h e left,right,by omega,by omega,by omega⟩

-- Delete repeated-vertex segments, preserving the end state and not
-- decreasing the gap actual - charged. No finiteness of edge values used.
theorem shorten {root : S} (balanced : Balanced g root) (start : Reach g root x)
    (w : Walk g p x y a b n) (pool : List S) (h : ∀ s, p s → s∈pool) :
    ∃ u v m, Run g x y u v m ∧ m<pool.length ∧ a+v≤u+b := by
  classical
  induction n using Nat.strongRecOn generalizing x a b p pool with
  | ind n ih =>
    have inside := h x (origin w)
    cases w with
    | nil =>
      have pos : 0<pool.length := by cases pool <;> simp_all
      exact ⟨0,0,0,.nil _ trivial,pos,Nat.le_refl _⟩
    | @step x z y a b u v m k e tail =>
      rcases split tail x with short|⟨l,r,i,j,s,q,onePart,last,hu,hv,hm⟩
      · obtain ⟨a',b',j,w',lt,ok⟩ := ih m (by omega) (reachStep start e)
          short (pool.erase x) (fun i z => (List.mem_erase_of_ne z.2).mpr (h i z.1))
        rw [List.length_erase_of_mem inside] at lt
        exact ⟨_,_,_,.step trivial e w',by omega,by omega⟩
      have loop := balanced x _ _ _ start
        (widen (.step k e onePart) (fun _ _ => trivial))
      obtain ⟨a',b',j',w',lt,ok⟩ := ih q (by omega) start last pool h
      exact ⟨a',b',j',w',lt,by omega⟩

def Short (g : Graph S) (r : S) (k N : Nat) :=
  ∀ y u v n, Run g r y u v n → n<N → u≤k+v

theorem exact (g : Graph S) (r : S) (pool : List S) (all : ∀ v, v∈pool) (k : Nat) :
    Bounded g r k ↔ Balanced g r ∧ Short g r k pool.length := by
  constructor
  · exact fun h => ⟨required g r k h,fun y u v i w _ => h y u v i w⟩
  rintro ⟨bal,short⟩ y u v n w
  obtain ⟨a,b,m,z,lt,e⟩ := shorten bal (atRoot g r) w pool (fun s _ => all s)
  have t := short _ _ _ _ z lt
  omega

theorem size (w : Run g x y a b n) (B : Nat) (edge : ∀ i j u v, g i u v j → u≤B) :
    a≤n*B := by
  induction w with
  | nil => simp
  | step _ e _ ih =>
    have t := edge _ _ _ _ e
    rw [Nat.succ_mul];omega

theorem finite (g : Graph S) (r : S) (pool : List S) (all : ∀ v, v∈pool)
    (B : Nat) (edge : ∀ i j u v, g i u v j → u≤B) :
    (∃ k, Bounded g r k) ↔ Balanced g r := by
  constructor
  · rintro ⟨k,h⟩;exact required g r k h
  intro bal
  refine ⟨(pool.length-1)*B,(exact g r pool all _).mpr ⟨bal,?_⟩⟩
  intro y u v n w l
  have b := Nat.le_trans (size w B edge)
    (Nat.mul_le_mul_right B (show n ≤ pool.length-1 by omega))
  omega

-- There are no positive loops here, but the single step is unbounded.
-- A finite set of vertices alone does not bound the size of the reserve.
def spike (x : Bool) (_ : Nat) (v : Nat) (y : Bool) := x=false ∧ y=true ∧ v=0

theorem stays {x y : Bool} (w : Run spike x y a b n) (t : x=true) : y=true := by
  cases w with
  | nil => exact t
  | step _ e _ => simp [spike,t] at e

theorem unboundedLabels : Balanced spike false ∧ ¬∃ k, Bounded spike false k := by
  constructor
  · intro x i j n _ w
    cases w with
    | nil => simp
    | step _ e rest =>
      have t := stays rest e.2.1
      rw [e.1] at t;contradiction
  rintro ⟨k,h⟩
  have v := h true (k+1) 0 1 (one ⟨rfl,rfl,rfl⟩)
  omega
end ShortTrace
