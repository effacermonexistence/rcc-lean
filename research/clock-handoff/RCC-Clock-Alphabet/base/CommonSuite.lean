import Streams
namespace Window.Common
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
variable {K : Type} (f : Nat → K) (C : Pool)

def suite : List Nat → Pool → Prop
  | [],P => ∀ t j,P t j → False
  | k::ks,P =>
    ∃ (W A O : Type) (M : Device K W A O) (s : W) (p : Controller O A),
      M.unique ∧
      (∀ i b,C i b → M.Safe (eye f) p s i b ∧ short M (eye f) (k+1) p s i b) ∧
      suite ks (fun t j => P t j ∧ ∃ a,M.Safe (eye f) a s t j)

theorem single (u h) (ks) (P) :
    suite f (ref u h) ks P ↔ Portfolio.can f u h ks P := by
  induction ks generalizing P with
  | nil => rfl
  | cons k ks ih =>
    rw [suite,Portfolio.can]
    constructor
    · rintro ⟨W,A,O,M,s,p,a,b,c⟩
      exact ⟨W,A,O,M,s,p,a,(b u h ⟨rfl,rfl⟩).1,(b u h ⟨rfl,rfl⟩).2,(ih _).mp c⟩
    rintro ⟨W,A,O,M,s,p,a,b,c,d⟩
    exact ⟨W,A,O,M,s,p,a,by rintro _ _ ⟨rfl,rfl⟩;exact ⟨b,c⟩,(ih _).mpr d⟩

theorem escape (ks P t h) (u : suite f C ks P) (v : P t h) :
    ∃ k,k∈ks ∧ ¬inherits f C t h k := by
  induction ks generalizing P with
  | nil => exact False.elim (u t h v)
  | cons k l ih =>
    obtain ⟨W,A,O,M,s,p,_,a,w⟩ := u
    by_cases y : inherits f C t h k
    · obtain ⟨m,b,c⟩ := ih _ w ⟨v,p,y _ _ _ M p s a⟩
      exact ⟨m,List.mem_cons_of_mem _ b,c⟩
    exact ⟨k,List.mem_cons_self,y⟩

-- One slot with enough depth can impose the full unbounded relation
-- on every target, using no target-specific state.
theorem probe (n k) (b : n≤k) (a : ∀ i j,C i j → i≤n+1) :
    ∃ s : Site,(∀ i j,C i j → (device f).Safe (eye f) idController s i j ∧
      short (device f) (eye f) (k+1) idController s i j) ∧
      ∀ t h,(∃ p,(device f).Safe (eye f) p s t h) → Good (eye f) C t h := by
  obtain ⟨L,l,w⟩ := arrange ((List.range n).map Nat.succ)
  rw [List.length_map,List.length_range] at l
  refine ⟨some (C,L),fun i j e => ⟨(legacy f L C i j e _).1,
    Report.relax _ _ (legacy f L C i j e _).2 (by omega)⟩,?_⟩
  rintro t h ⟨p,q⟩
  by_cases z : zero C
  · exact .settled z
  obtain ⟨u,i,v,j,x,y,_,r,d,c,m⟩ := recover f L C t h p q z
  have ub := a u i x
  have g (s) (e : s<u) := m s (by
    by_cases g : s=0
    · subst s;exact hitsZero _
    exact w s (List.mem_map.mpr ⟨s-1,List.mem_range.mpr (by omega),by omega⟩)) e
  exact fromPair f ⟨u,i,v,j,x,y,c,⟨r,fun s e => (g s e).1⟩,
    d,fun s e => (g s e).1.trans (g s e).2.symm⟩

theorem build (ks P n) (a : ∀ i j,C i j → i≤n+1)
    (v : ∀ t j,P t j → ¬Good (eye f) C t j)
    (enough : (∀ t j,P t j → False) ∨ ∃ k,k∈ks ∧ n≤k) :
    suite f C ks P := by
  induction ks generalizing P with
  | nil => exact enough.resolve_right (by simp)
  | cons k l ih =>
    by_cases g : n≤k
    · obtain ⟨s,r,w⟩ := probe f C n k g a
      exact ⟨_,_,_,_,s,_,deterministic f,r,ih _ (fun t j y => v t j y.1)
        (.inl (fun t j y => v t j y.1 (w t j y.2)))⟩
    refine ⟨_,_,_,_,some (C,[]),idController,deterministic f,?_,?_⟩
    · intro i j e
      have x := legacy f [] C i j e idController
      exact ⟨x.1,Report.relax _ _ x.2 (by simp)⟩
    apply ih _ (fun t j y => v t j y.1)
    rcases enough with h|⟨i,d,b⟩
    · exact .inl (fun t j y => h _ _ y.1)
    exact .inr ⟨i,(List.mem_cons.mp d).resolve_left (by omega),b⟩
end Window.Common
