import BoundaryAdaptive
namespace Boundary.LTS
variable {S E T U : Type}
theorem trans (a : LTS S E) (b : LTS T E) (c : LTS U E)
    (ab : a.Cover b) (bc : b.Cover c) : a.Cover c :=
  ⟨fun w h => bc.1 w (ab.1 w h),fun f h => bc.2 f (ab.2 f h)⟩
theorem refl (a : LTS S E) : a.Cover a := ⟨fun _ h => h,fun _ h => h⟩
-- For every possible successor implementation (including the candidate itself),
-- preserving the reference language is exactly refinement of the residual.
def residual (m : LTS T E) (history : List E) : LTS T E :=
  {m with init:=m.front history}
theorem substitution (fixed : LTS T E) (history : List E) (new : LTS U E) :
    (∀ c : LTS U E, c.Cover new → c.Cover (fixed.residual history)) ↔
       new.Cover (fixed.residual history) :=
  ⟨fun h => h new new.refl,fun h c k => c.trans new _ k h⟩
theorem residualPrefix (m : LTS T E) (h w : List E) :
    (m.residual h).front w=m.front (w++h) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    funext t
    apply propext
    change (∃ s,(m.residual h).front w s ∧ m.step s a t) ↔ (∃ s,m.front (w++h) s ∧ m.step s a t)
    rw [ih]
def once : LTS Bool Unit := ⟨fun s => s=false,fun s _ t => s=false ∧ t=true⟩
theorem noReset : ¬once.Cover (once.residual [()]) := by
  intro h
  obtain ⟨t,x,l,r⟩ := h.1 [()] ⟨true,false,rfl,rfl,rfl⟩
  obtain ⟨_,_,_,e⟩ := l
  exact Bool.noConfusion (r.1.symm.trans e)
end Boundary.LTS
namespace Boundary.LTS
variable {E T : Type}
def Chain (m : LTS T E) (a : Nat → E) :=
  ∃ v : Nat → LTS T E,v 0=m ∧ (∀ n,∃ s,(v n).init s) ∧
    ∀ n,(v (n+1)).FiniteCover ((v n).residual [a n])

theorem chainPrefix {m : LTS T E} {a} (h : m.Chain a) :
    ∀ n,∃ t,m.front (revSeg a 0 n) t := by
  obtain ⟨v,rfl,b,z⟩ := h
  have aux (n i : Nat) : ∃ t,(v i).front (revSeg a i n) t := by
    induction n generalizing i with
    | zero => exact b i
    | succ n ih =>
      have r := z i _ (ih (i+1))
      rw [residualPrefix] at r
      have eq (k) : revSeg a (i+1) k ++ [a i]=revSeg a i (k+1) := by
        induction k with
        | zero => rfl
        | succ k pre =>
          simp only [revSeg,List.cons_append] at pre ⊢
          rw [show i+1+k=i+(k+1) by omega,pre]
      rw [eq] at r
      exact r
  exact fun n => aux n 0

theorem streamChain (m : LTS T E) (a) (b : m.compactBranch) :
    (∃ f,m.runs a f) ↔ m.Chain a := by
  constructor
  · rintro ⟨f,i,e⟩
    let v := fun n => m.residual (revSeg a 0 n)
    have l (n) : m.front (revSeg a 0 n) (f n) := by
      induction n with
      | zero => exact i
      | succ n ih => exact ⟨_,ih,by simpa using e n⟩
    refine ⟨v,rfl,fun n => ⟨_,l n⟩,fun n => ?_⟩
    have eq : v (n+1)=(v n).residual [a n] := by
      simp [v,residual,revSeg,front];rfl
    rw [eq];exact (refl _).1
  · intro h
    let c : LTS Nat E := ⟨fun n => n=0,fun n e t => e=a n ∧ t=n+1⟩
    have lc (w : List E) (n : Nat) (u : c.front w n) : w=revSeg a 0 n := by
      induction w generalizing n with
      | nil => change n=0 at u;subst n;rfl
      | cons e w ih =>
        obtain ⟨j,p,v,z⟩ := u
        change e=a j at v
        change n=j+1 at z
        subst e;subst n
        rw [ih j p,revSeg,Nat.zero_add]
    have sub : c.FiniteCover m := by
      rintro w ⟨n,z⟩;rw [lc w n z];exact chainPrefix h n
    exact c.compact m b sub a ⟨id,rfl,fun _ => ⟨rfl,rfl⟩⟩
end Boundary.LTS
