import Finite
namespace Audit.Table
open Gap Info
variable {X S C A O : Type} (M : Table X S C A O) (k : Nat)
theorem vacant (n) (B : Bel X) (z : ∀ x,¬B x) : Stage M.game M.read k n B := by
  induction n generalizing B with
  | zero => exact fun x h => (z x h).elim
  | succ n ih =>
    refine ⟨ih B z,fun c => ⟨fun _ => 0,fun _ => M.defaultA,fun x h =>
      (z x h).elim,fun i => ⟨fun x h => (z x h.1).elim,?_⟩⟩⟩
    intro o;apply ih
    rintro _ ⟨x,h,_⟩;exact z x h.1

def allowed (b : X → Bool) (c : C) (W : (X → Bool) → Bool) (e : S → Nat) :=
  (M.xs.elems.all fun x => !(b x) || decide (e (M.read x)<k)) &&
  (List.range k).all fun i =>
    let z := M.block b e i
    M.acts.elems.any fun a =>
      M.enabled z c a && M.obs.elems.all fun o => W (M.next z c a o)

theorem reflect (n) (W : (X → Bool) → Bool)
    (ih : ∀ z,W z=true ↔ Stage M.game M.read k n (holds z)) (b c e) :
    M.allowed k b c W e=true ↔
      (∀ x,holds b x → e (M.read x)<k) ∧
      ∀ i,i<k → ∃ a,localOK M.game (part M.read (holds b) e i) c a ∧
        ∀ o,Stage M.game M.read k n (post M.game (part M.read (holds b) e i) c a o) := by
  simp only [allowed,Bool.and_eq_true,Enum.every,implies,decide_eq_true_eq,
    List.all_eq_true,Enum.complete,true_implies,List.mem_range,Enum.someVal,enabledEq,ih,nextEq,blockEq,holds]

variable [DecidableEq S]
def search (b : X → Bool) (c : C) (W : (X → Bool) → Bool) :=
  (tables (List.range k) 0 M.ss.elems).any (M.allowed k b c W)

theorem searchIff (pos : 0<k) (n) (W : (X → Bool) → Bool)
    (ih : ∀ z,W z=true ↔ Stage M.game M.read k n (holds z)) (b c) :
    M.search k b c W=true ↔ feasible M.game M.read (Stage M.game M.read k n) (holds b) c k := by
  classical
  rw [search,List.any_eq_true]
  constructor
  · rintro ⟨e,_,w⟩
    obtain ⟨ok,h⟩ := (M.reflect k n W ih b c e).mp w
    let d := fun i => if a : i<k then (h i a).choose else M.defaultA
    refine ⟨e,d,ok,?_⟩
    intro i
    by_cases v : i<k
    · unfold d;rw [dif_pos v];exact (h i v).choose_spec
    have q (x) (m : part M.read (holds b) e i x) : False :=
      v (m.2 ▸ ok x m.1)
    refine ⟨fun x r => (q x r).elim,?_⟩
    intro o;apply M.vacant
    rintro _ ⟨x,h,_⟩;exact q x h
  rintro ⟨e,d,h,v⟩
  let t : S → Nat := fun u => if e u<k then e u else 0
  obtain ⟨f,w,q⟩ := tabulate (List.range k) 0 t M.ss.elems (by
    intro u _;rw [List.mem_range];unfold t;split <;> omega)
  have eq (x) (p : holds b x) : f (M.read x)=e (M.read x) :=
    (q _ (M.ss.complete _)).trans (if_pos (h _ p))
  refine ⟨f,w,(M.reflect k n W ih b c f).mpr ⟨?_,?_⟩⟩
  · intro x a;rw [eq _ a];exact h x a
  intro i _
  have identical : part M.read (holds b) f i=part M.read (holds b) e i := by
    funext x;unfold part
    by_cases a : holds b x
    · rw [eq _ a]
    simp [a]
  rw [identical];exact ⟨d i,v i⟩

def survives : Nat → (X → Bool) → Bool
| 0 => fun b => M.xs.elems.all (fun x => !(b x) || M.safe x)
| n+1 => fun b => survives n b && M.cs.elems.all (fun c => M.search k b c (survives n))

theorem rounds (pos : 0<k) (n) (b) :
    M.survives k n b=true ↔ Stage M.game M.read k n (holds b) := by
  induction n generalizing b with
  | zero => simp only [survives,Enum.every,implies,game,holds,Stage]
  | succ n ih =>
    rw [survives,Bool.and_eq_true,ih,Enum.every,Stage]
    exact and_congr Iff.rfl (forall_congr' (fun c => M.searchIff k pos n _ ih b c))

variable [DecidableEq X]
def solve := M.survives k (beliefs M.xs).length M.init

theorem correct (pos : 0<k) :
    M.solve k=true ↔ Live M.game M.read k := by
  rw [solve,M.rounds k pos]
  exact liveIff _ _ _ _ (everything M.xs)
end Audit.Table
