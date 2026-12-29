import Eliminate
namespace Audit
open Gap Info
structure Enum (X : Type) where
  elems : List X
  complete : ∀ x,x∈elems
variable {X Y S C A O : Type}
namespace Enum
variable (E : Enum X)
theorem every (p : X → Bool) : E.elems.all p=true ↔ ∀ x,p x=true :=
  List.all_eq_true.trans ⟨fun h x => h x (E.complete x),fun h x _ => h x⟩
theorem someVal (p : X → Bool) : E.elems.any p=true ↔ ∃ x,p x=true :=
  List.any_eq_true.trans ⟨fun ⟨x,_,h⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,E.complete x,h⟩⟩
end Enum

def tables [DecidableEq X] (vals : List Y) (d : Y) : List X → List (X → Y)
  | [] => [fun _ => d]
  | x::xs => vals.flatMap (fun y => (tables vals d xs).map
       (fun f i => if i=x then y else f i))

theorem tabulate [DecidableEq X] (vals : List Y) (d : Y)
    (f : X → Y) (xs : List X) (h : ∀ x,x∈xs → f x∈vals) :
    ∃ t,t∈tables vals d xs ∧ ∀ i,i∈xs → t i=f i := by
  induction xs with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons x xs ih =>
    obtain ⟨t,k,a⟩ := ih (fun i r => h _ (List.mem_cons_of_mem _ r))
    refine ⟨_,List.mem_flatMap.mpr ⟨_,h x (by simp),List.mem_map.mpr ⟨_,k,rfl⟩⟩,?_⟩
    intro i r
    by_cases l : i=x
    · simp [l]
    simpa [l] using a i ((List.mem_cons.mp r).resolve_left l)

def holds (b : X → Bool) : Bel X := fun x => b x=true
def beliefs [DecidableEq X] (E : Enum X) :=
  (tables [false,true] false E.elems).map holds

theorem everything [DecidableEq X] (E : Enum X) : ∀ B,B∈beliefs E := by
  classical
  intro B
  obtain ⟨t,k,a⟩ := tabulate [false,true] false (fun x => decide (B x)) E.elems
    (by intro x _;by_cases h : B x <;> simp [h])
  apply List.mem_map.mpr
  refine ⟨t,k,?_⟩
  funext i;simp [holds,a i (E.complete i)]

structure Table (X S C A O : Type) where
  xs : Enum X
  ss : Enum S
  cs : Enum C
  acts : Enum A
  obs : Enum O
  defaultA : A
  init : X → Bool
  safe : X → Bool
  read : X → S
  step : X → C → A → O → X → Bool
  ok : X → C → A → O → X → Bool

namespace Table
variable (M : Table X S C A O)
def game : Game X C A O :=
  ⟨holds M.init,holds M.safe,fun x c a o y => M.step x c a o y=true,
    fun x c a o y => M.ok x c a o y=true⟩
def enabled (b : X → Bool) (c : C) (a : A) :=
  M.xs.elems.all fun x => !(b x) ||
    ((M.obs.elems.any fun o => M.xs.elems.any (M.step x c a o)) &&
     (M.obs.elems.all fun o => M.xs.elems.all fun y => !(M.step x c a o y) || M.ok x c a o y))
def next (b : X → Bool) (c : C) (a : A) (o : O) (y : X) :=
  M.xs.elems.any fun x => b x && M.step x c a o y

theorem nextEq (b c a o) : holds (M.next b c a o)=post M.game (holds b) c a o := by
  funext y;simp only [holds,next,Enum.someVal,Bool.and_eq_true,post,game]

theorem implies (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by
  cases a <;> cases b <;> decide
theorem enabledEq (b c a) : M.enabled b c a=true ↔ localOK M.game (holds b) c a := by
  simp only [enabled,Enum.every,implies,Bool.and_eq_true,Enum.someVal,localOK,game,holds]

def block (b : X → Bool) (e : S → Nat) (i : Nat) (x : X) :=
  b x && decide (e (M.read x)=i)
theorem blockEq (b e i) : holds (M.block b e i)=part M.read (holds b) e i := by
  funext x;simp [holds,part,block]
end Table
end Audit
