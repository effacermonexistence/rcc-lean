import Swap
namespace Replace
open Team
namespace Plant
variable {S I : Type} (d : Plant S I) {D H : Nat}
theorem idleRun (h : d.Control D H) (s : S) (r : d.reach (s,false)) :
    ∃ f : Nat → S, f 0=s ∧ (∀ n,d.move (f n) .idle (f (n+1))) ∧
      (∀ n,d.off (f n)=false) ∧ Unbounded d.score f := by
  let B := {x : S // d.reach (x,false)}
  have step (x : B) : ∃ y : B, d.move x.val .idle y.val := by
    obtain ⟨t,e⟩ := (h.states _ x.property).2.2 .idle
    exact ⟨⟨t,.more x.property ⟨.idle,e,rfl⟩⟩,e⟩
  let u : Nat → B := Nat.rec ⟨s,r⟩ (fun _ x => (step x).choose)
  have e (i) : d.move (u i).val .idle (u (i+1)).val := (step (u i)).choose_spec
  exact ⟨fun i => (u i).val,rfl,e,fun i => (h.states _ (u i).property).2.1 rfl,
    h.progress (fun i => ((u i).val,false)) ⟨r,fun i => ⟨⟨.idle,e i,rfl⟩,rfl,rfl⟩⟩⟩

theorem distinguish (h : d.Control D H) (s : S) (r : d.reach (s,true))
    (f : Nat → S) (init : f 0=s) (idle : ∀ n, d.move (f n) .idle (f (n+1))) :
    ∃ i, i≤D ∧ d.off (f i)=true := by
  subst s
  obtain ⟨i,k,a,b,_,e⟩ := d.halt h (fun n => (f n,true)) r rfl
    (fun n => ⟨.idle,idle n,rfl⟩)
  exact ⟨i,Nat.le_trans a b,e⟩

theorem noMerge (h : d.Control D H) (s : S) :
    d.reach (s,false) → d.reach (s,true) → False := by
  intro a b
  obtain ⟨f,l,e,u,_⟩ := d.idleRun h s a
  obtain ⟨i,_,c⟩ := d.distinguish h s b f l e
  exact Bool.noConfusion ((u i).symm.trans c)

theorem recover (h : d.Control D H) :
    ∃ read : S → Bool, ∀ s b, d.reach (s,b) → read s=b := by
  classical
  refine ⟨fun s => decide (d.reach (s,true)),?_⟩
  intro s b a
  cases b
  · exact decide_eq_false (d.noMerge h s a)
  · exact decide_eq_true a

-- Even a command delivered exactly once must induce disjoint next-state supports.
theorem split (h : d.Control D H) (s t : S) (r : d.reach (s,false)) :
    d.move s .idle t → d.move s .stop t → False :=
  fun u v => d.noMerge h t (.more r ⟨.idle,u,rfl⟩) (.more r ⟨.stop,v,rfl⟩)

theorem two (h : d.Control D H) (s : S) (r : d.reach (s,false)) :
    ∃ t u,d.move s .idle t ∧ d.move s .stop u ∧ t≠u := by
  obtain ⟨t,a⟩ := (h.states _ r).2.2 .idle
  obtain ⟨u,b⟩ := (h.states _ r).2.2 .stop
  exact ⟨t,u,a,b,fun eq => d.split h s u r (eq ▸ a) b⟩
end Plant
namespace Swap
open Quorum
-- Once the successor format and generation are fixed, one raw bit suffices.
def firstUnit (k b : Bool) : UnitState := ⟨1,k,encode k b⟩
def ask (b : Bool) : Cmd := if b then .stop else .idle
theorem exactBit (k b : Bool) :
    ∀ t, model.move zero (ask b) t ∧ t.code=k ↔ t=firstUnit k b := by
  intro t
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨j,v,w,rfl⟩ := e
    have z : intent zero (ask b)=b := by cases b <;> rfl
    rw [z] at w; simp only [firstUnit,update,(gate _ _).mpr w,zero]
  · rintro rfl
    have z : intent zero (ask b)=b := by cases b <;> rfl
    let v := fun _ : Fin 3 => encode k b
    exact ⟨⟨k,v,by rw [z];exact .inl ⟨rfl,rfl⟩,by
      have a : physical v=encode k b := (gate _ _).mpr (.inl ⟨rfl,rfl⟩)
      simp [update,firstUnit,a,zero]⟩,rfl⟩
-- A cross-code transfer can erase the request once. Same-format steps are unchanged.
def broken := {model with move := fun s c t => transition s c t ∨
   (s=zero ∧ c=Cmd.stop ∧ t=firstUnit true false)}
theorem sameFormat (s t : UnitState) (c) (e : s.code=t.code) :
    broken.move s c t ↔ model.move s c t := by
  constructor
  · rintro (u|⟨rfl,rfl,rfl⟩)
    · exact u
    · cases e
  · exact Or.inl
theorem lostOnce (D H : Nat) : ¬broken.Control D H := by
  intro h
  have v := ((exactBit true false _).mpr rfl).1
  exact broken.split h zero _ (.start ⟨rfl,rfl⟩) (.inl v) (.inr ⟨rfl,rfl,rfl⟩)
end Swap
end Replace
