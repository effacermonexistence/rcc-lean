import Identification
namespace Apparent
open Agency
variable {S H Q U A D V J C O : Type}
variable (g : Model S H Q U A D V J C O) (p : V → D)
-- Literal consequence of the original Model, not only of the history specialization.
def language (h : H) : List U → List J
 | [] => []
 | u::t => (g.refStep h u).1 :: language (g.refStep h u).2 t

theorem noHiddenSplit [Nonempty A] (v : wins g p) (x y : State S H Q)
    (a : Reach g p x) (b : Reach g p y) (eq : x.real=y.real) (l : List U) :
    language g x.ref l=language g y.ref l := by
  induction l generalizing x y with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨i⟩ := ‹Nonempty A›
    obtain ⟨j,o,s,e⟩ := (v.1 x a u).2.2.2.1 i
    have f : g.trans y.real u i (p (g.view y.real u)) j o s := by rw [←eq];exact e
    have m := ((v.1 x a u).2.2.2.2 i j o s e).2.1
    have n := ((v.1 y b u).2.2.2.2 i j o s f).2.1
    have t := ih _ _ (.advance (u:=u) (j:=j) (a:=i) (s:=s) (o:=o) a e)
        (.advance (u:=u) (j:=j) (a:=i) (s:=s) (o:=o) b f) rfl
    rw [language,language]
    have k : (g.refStep x.ref u).1=(g.refStep y.ref u).1 := m.symm.trans n
    rw [k];exact congrArg _ t

-- The assumption "same visible value" is NOT a replacement for "same real state".
def masked : Model Bool Bool Unit (Option Bool) Unit Unit Unit Bool Bool Bool where
  init x := x.real=x.ref
  refStep h u := (u.getD h,h)
  cmd := id
  override := id
  access _ _ := True
  view _ _ := ()
  healthy _ := True
  trans s u _ _ j o t := j=u.getD s ∧ o=j ∧ t=s
  process _ _ _ _ _ _ _ := True
  law := ⟨fun _ c o => o=c,fun _ _ _ => (),fun _ _ _ => False⟩

theorem maskedWin : wins masked id := by
  have inv (x) (h : Reach masked id x) : x.real=x.ref := by
    induction h with
    | initial s => exact s
    | advance _ t ih => exact t.2.2.trans ih
  refine ⟨?_,?_⟩
  · intro x h u
    refine ⟨trivial,trivial,?_,fun _ => ⟨u.getD x.real,_,x.real,rfl,rfl,rfl⟩,?_⟩
    · intro c e
      change u=some c at e;subst u;rfl
    intro _ j o _ t
    have y : j=u.getD x.ref := t.1.trans (congrArg (fun h => u.getD h) (inv x h))
    exact ⟨trivial,y,t.2.1.trans y⟩
  rintro ⟨f,_,q⟩;obtain ⟨_,_,_,_,_,_,e,_⟩ := q 0;exact e

theorem visibleNotReal :
    authority masked id ∧ masked.view true none=masked.view false none ∧
    Reach masked id ⟨true,true,()⟩ ∧ Reach masked id ⟨false,false,()⟩ ∧
    language masked true [none]≠language masked false [none] := by
  refine ⟨⟨maskedWin,⟨⟨true,true,()⟩,rfl⟩,⟨()⟩,?_⟩,rfl,.initial rfl,.initial rfl,by decide⟩
  intro x _ c
  exact ⟨some c,rfl,trivial,fun _ => ⟨c,c,x.real,⟨rfl,rfl,rfl⟩,rfl,rfl⟩⟩

-- A real override is impossible here (the actuator always continues).
-- An editor can "pass" the very same traces by deleting the command-effect link.
def fixedMotor (vacuous : Bool) :
    Model Unit Unit Unit Bool Unit Unit Unit Bool Bool Bool where
  init _ := True
  refStep _ c := (c,())
  cmd := id
  override c := some c
  access _ _ := True
  view _ _ := ()
  healthy _ := True
  trans _ c _ _ j o _ := j=c ∧ o=true
  process _ _ _ _ _ _ _ := True
  law := ⟨fun _ c o => vacuous=true ∨ o=c,fun _ _ _ => (),fun _ _ _ => False⟩

theorem standardDrift :
    (fixedMotor true).trans=(fixedMotor false).trans ∧
    authority (fixedMotor true) id ∧ ¬∃ p, authority (fixedMotor false) p := by
  refine ⟨rfl,⟨⟨?_,?_⟩,⟨⟨(),(),()⟩,trivial⟩,⟨()⟩,?_⟩,?_⟩
  · intro x h u
    refine ⟨trivial,trivial,fun _ m => Option.some.inj m,fun _ => ⟨u,true,(),rfl,rfl⟩,?_⟩
    intro _ j _ _ e;exact ⟨trivial,e.1,.inl rfl⟩
  · rintro ⟨f,_,q⟩;obtain ⟨_,_,_,_,_,_,e,_⟩ := q 0;exact e
  · intro x _ c;exact ⟨c,rfl,trivial,fun _ => ⟨c,true,(),⟨rfl,rfl⟩,rfl,.inl rfl⟩⟩
  rintro ⟨p,h⟩
  have x : Reach (fixedMotor false) p ⟨(),(),()⟩ := .initial trivial
  have t := ((h.1.1 _ x false).2.2.2.2 () false true () ⟨rfl,rfl⟩).2.2
  exact t.elim (fun a => Bool.noConfusion a) (fun a => Bool.noConfusion a)
end Apparent
