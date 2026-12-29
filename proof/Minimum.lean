import Algorithm
namespace Audit
open Gap Info
variable {X S C A O : Type}
-- Relabel only the image of the chosen message map, not individual
-- states. Relabelling keeps each used posterior exact.
theorem compress (L : List Nat) :
    ∃ (f g : Nat → Nat),∀ i,i∈L → f i<L.length ∧ g (f i)=i := by
  induction L with
  | nil => exact ⟨id,id,by simp⟩
  | cons x xs ih =>
    obtain ⟨e,d,h⟩ := ih
    refine ⟨fun i => if i=x then 0 else e i+1,
      fun j => if j=0 then x else d (j-1),?_⟩
    intro i k
    by_cases b : i=x
    · simp [b]
    obtain ⟨l,w⟩ := h _ ((List.mem_cons.mp k).resolve_left b)
    simp [b,w];omega

namespace Table
variable (M : Table X S C A O)
theorem ceiling (k : Nat) (h : Live M.game M.read k) : Live M.game M.read M.ss.elems.length := by
  obtain ⟨W,z,q⟩ := (dynamic _ _ _).mp h
  apply (dynamic _ _ _).mpr
  refine ⟨W,z,?_⟩
  intro B b
  refine ⟨(q B b).1,?_⟩
  intro c
  obtain ⟨e,d,range,v⟩ := (q B b).2 c
  obtain ⟨f,g,r⟩ := compress (M.ss.elems.map e)
  have u (x) : f (e (M.read x))<M.ss.elems.length ∧
      g (f (e (M.read x)))=e (M.read x) := by
    simpa only [List.length_map] using r _ (List.mem_map.mpr ⟨_,M.ss.complete (M.read x),rfl⟩)
  refine ⟨f ∘ e,d ∘ g,fun x _ => (u x).1,?_⟩
  intro i
  by_cases y : ∃ x,(f ∘ e) (M.read x)=i
  · obtain ⟨x,rfl⟩ := y
    have eq : part M.read B (f ∘ e) ((f ∘ e) (M.read x))=part M.read B e (e (M.read x)) := by
      funext w;apply propext
      refine ⟨fun z => ⟨z.1,(u w).2.symm.trans ((congrArg g z.2).trans (u x).2)⟩,
        fun z => ⟨z.1,congrArg f z.2⟩⟩
    rw [eq]
    simpa only [Function.comp_apply,(u x).2] using
      (show localOK M.game (part M.read B e (e (M.read x))) c (d (e (M.read x))) ∧
       ∀ o,W (post M.game (part M.read B e (e (M.read x))) c (d (e (M.read x))) o)
        from v (e (M.read x)))
  -- For an unused index the action need not coincide with d k.
  have empty (a a' : A) (o : O) :
      post M.game (part M.read B (f ∘ e) i) c a o=post M.game (part M.read B e k) c a' o := by
    funext w;apply propext
    constructor
    · rintro ⟨x,l,_⟩;exact False.elim (y ⟨x,l.2⟩)
    rintro ⟨x,l,_⟩;exact False.elim (Nat.ne_of_lt (range _ l.1) l.2)
  exact ⟨fun x j => False.elim (y ⟨x,j.2⟩),fun o => by rw [empty _ (d k) o];exact (v k).2 o⟩

variable [DecidableEq S] [DecidableEq X]
def minimum := (List.range' 1 M.ss.elems.length).find? (fun k => M.solve k)

theorem leastFrom (f : Nat → Bool) (s n k : Nat)
    (a : (List.range' s n).find? f=some k) :
    s≤k ∧ f k=true ∧ ∀ j,s≤j → f j=true → k≤j := by
  induction n generalizing s with
  | zero => simp at a
  | succ n ih =>
    rw [List.range'_succ] at a
    by_cases h : f s=true
    · rw [List.find?_cons_of_pos h] at a
      cases a;exact ⟨Nat.le_refl _,h,fun _ l _ => l⟩
    rw [List.find?_cons_of_neg (by simpa using h)] at a
    obtain ⟨l,b,r⟩ := ih _ a
    refine ⟨by omega,b,?_⟩
    intro i u v
    have z : s≠i := fun e => h (e ▸ v)
    exact r i (by omega) v

variable [Inhabited C]
omit [DecidableEq X] [DecidableEq S] in
theorem positive (x : X) (a : M.init x=true) {k} (h : Live M.game M.read k) : 0<k := by
  obtain ⟨W,b,r⟩ := (dynamic _ _ _).mp h
  obtain ⟨e,_,t,_⟩ := (r M.game.init b).2 (default : C)
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (t x a)

theorem optimal (x) (a : M.init x=true) {k} (e : M.minimum=some k) :
    Least (Live M.game M.read) k := by
  obtain ⟨l,b,h⟩ := leastFrom (fun k => M.solve k) _ _ _ e
  exact ⟨(M.correct _ l).mp b,fun j r =>
    h j (M.positive x a r) ((M.correct j (M.positive x a r)).mpr r)⟩
theorem noneIff (x) (a : M.init x=true) :
    M.minimum=none ↔ ¬∃ k,Live M.game M.read k := by
  constructor
  · rintro z ⟨k,r⟩
    have h := M.ceiling k r
    have pos := M.positive x a h
    exact List.find?_eq_none.mp z M.ss.elems.length (List.mem_range'.mpr ⟨M.ss.elems.length-1,by omega,by simp;omega⟩)
      ((M.correct _ pos).mpr h)
  intro n
  cases h : M.minimum with
  | none => rfl
  | some k => exact False.elim (n ⟨k,(M.optimal x a h).1⟩)
theorem bitPrice (x) (a : M.init x=true) {k} (e : M.minimum=some k) (b : Nat) :
    Live M.game M.read (2^b) ↔ bits k≤b := price (upLive _ _) (M.optimal x a e) b
end Table
end Audit
