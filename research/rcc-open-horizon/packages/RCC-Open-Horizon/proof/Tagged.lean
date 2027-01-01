import EffectTransfer
namespace Tagged
open Mobile FaultCuts Channels Turnover WitnessCut
variable {Z : Type}

-- The tag may itself be ambiguous. Only pairs of loss histories
-- sharing a possible tag can create a collision.
abbrev Side (Z : Type) := View → Z → Prop

def surviving (base : Row) (h g : View) :=
  base.filter (fun i => decide (i∉allNames h ∧ i∉allNames g))

theorem stays (i : Nat) (base : Row) (h g : View) :
    i∈surviving base h g ↔ i∈base ∧ i∉allNames h ∧ i∉allNames g := by
  simp [surviving]

def distinct (c : Config) (tag : Side Z) :=
  ∀ h g z, admissible c.risk h → admissible c.risk g → tag h z → tag g z →
    c.a+c.b < size (surviving c.base h g)

-- For a fixed pair of hidden histories only the common survivors
-- matter, not the two separate survivor counts.
theorem collide (c : Config) (h g : View) :
    (∃ p, fits c.base c.a h p True ∧ fits c.base c.b g p False) ↔
      size (surviving c.base h g) ≤ c.a+c.b := by
  constructor
  · rintro ⟨p,⟨u,a,yes⟩,v,b,no⟩
    have few : surviving c.base h g ⊆ u++v := by
      intro i mem
      obtain ⟨active,x,y⟩ := (stays ..).mp mem
      by_cases l : i∈u
      · exact List.mem_append_left _ l
      apply List.mem_append_right
      apply Classical.byContradiction;intro r
      exact (no i active r y).mp ((yes i active l x).mpr trivial)
    have k := sizeBound _ _ few
    rw [List.length_append] at k;omega
  intro le
  let names := ids (surviving c.base h g)
  let u := names.take c.a
  let v := names.drop c.a
  have a : u.length≤c.a := by simp [u];omega
  have b : v.length≤c.b := by
    change names.length≤_ at le
    rw [show v=names.drop c.a from rfl,List.length_drop];omega
  let report := fun i => i∈c.base ∧ i∉allNames h ∧ i∉u
  refine ⟨report,⟨u,a,fun i m e f => ⟨fun _ => trivial,fun _ => ⟨m,f,e⟩⟩⟩,v,b,?_⟩
  intro i ok nv ng
  refine ⟨fun r => ?_,False.elim⟩
  have inside : i∈u++v := by
    unfold u v;rw [List.take_append_drop];exact (member ..).mpr ((stays ..).mpr ⟨ok,r.2.1,ng⟩)
  exact nv ((List.mem_append.mp inside).resolve_left r.2.2)

def conflict (c : Config) (tag : Side Z) :=
  ∃ h g z p, admissible c.risk h ∧ admissible c.risk g ∧ tag h z ∧ tag g z ∧
    fits c.base c.a h p True ∧ fits c.base c.b g p False

theorem criterion (c : Config) (tag : Side Z) :
    distinct c tag ↔ ¬conflict c tag := by
  constructor
  · rintro d ⟨h,g,z,p,u,v,r,s,a,b⟩
    exact Nat.not_le_of_gt (d h g z u v r s) ((collide ..).mp ⟨p,a,b⟩)
  intro no h g z u v r s
  apply Nat.lt_of_not_ge;intro low
  obtain ⟨p,a,b⟩ := (collide ..).mpr low
  exact no ⟨h,g,z,p,u,v,r,s,a,b⟩

theorem publicCase (c : Config) :
    distinct c (fun h z => h=z) ↔ c.a+c.b+loss c.risk < size c.base := by
  rw [criterion,←noCollision]
  apply not_congr;constructor
  · rintro ⟨h,g,z,p,v,_,rfl,e,a,b⟩
    subst g;exact ⟨h,p,v,a,b⟩
  rintro ⟨h,p,v,a,b⟩
  exact ⟨h,h,h,p,v,v,rfl,rfl,a,b⟩

theorem hiddenCase (c : Config) :
    distinct c (fun _ (_ : Unit) => True) ↔
      c.a+c.b+loss c.risk+loss c.risk < size c.base := by
  rw [criterion,←hidden]
  apply not_congr;constructor
  · rintro ⟨h,g,_,p,u,v,_,_,a,b⟩
    exact ⟨h,g,p,u,v,a,b⟩
  rintro ⟨h,g,p,u,v,a,b⟩
  exact ⟨h,g,(),p,u,v,trivial,trivial,a,b⟩

theorem refineTag {Y : Type} (c : Config) (s : Side Z) (f : Side Y)
    (stronger : ∀ h g y, f h y → f g y → ∃ z, s h z ∧ s g z)
    (ok : distinct c s) : distinct c f := by
  intro h g y a b u v
  obtain ⟨z,x,w⟩ := stronger h g y u v
  exact ok h g z a b x w

open Effect Terminal OldAuthority Charters
variable {X I V Q : Type} {s : Site X I V Q} {root : X}
  {issue : Unit → X → Prop} {pay : Unit → X → Option (Cmd I) → X → Prop}
local notation "E" => Sample s root issue pay
def observed (c : Config) (tag : Side Z) (e : E) (ans : Z × Panel Nat) :=
  ∃ h, tag h ans.1 ∧ visible c e (h,ans.2)

theorem covers (c : Config) (tag : Side Z)
    (totalTag : ∀ h, admissible c.risk h → ∃ z, tag h z) :
    covered (observed (s:=s) (root:=root) (issue:=issue) (pay:=pay) c tag) := by
  intro e
  obtain ⟨⟨h,p⟩,v⟩ := Channels.total c e
  obtain ⟨z,t⟩ := totalTag h v.1
  exact ⟨(z,p),h,t,v⟩

theorem separation (c : Config) (tag : Side Z) (e f : E) (w : both e f) :
    separates (observed (s:=s) (root:=root) (issue:=issue) (pay:=pay) c tag) ↔ distinct c tag := by
  rw [ambiguity,criterion]
  apply not_congr
  constructor
  · rintro ⟨x,y,⟨z,r⟩,b,⟨h,u,v⟩,g,l,t⟩
    exact ⟨h,g,z,r,v.1,t.1,u,l,v.2.1 b.2.2.1,t.2.2 b.2.2.2⟩
  rintro ⟨h,g,z,p,a,b,u,v,r,t⟩
  exact ⟨e,f,(z,p),w,⟨h,u,a,fun _ => r,fun j => False.elim (j w.2.2.1)⟩,
    g,v,b,fun j => False.elim (w.2.2.2 j),fun _ => t⟩

theorem joint [DecidableEq I] (c : Config) (tag : Side Z) (e f : E)
    (w : both e f) (totalTag : ∀ h, admissible c.risk h → ∃ z, tag h z)
    (ev : Evidence s) (seed : qualified (s.installed root)) :
    (∃ redo, EffectTransfer.restores (observed (s:=s) (root:=root)
      (issue:=issue) (pay:=pay) c tag) redo ∧
      ∀ x : E, mandated s x.pre.1 x.op x.dest ∧ ∃ z, observed c tag x z) ↔ distinct c tag := by
  rw [EffectTransfer.joint _ ev seed,separation c tag e f w]
  exact and_iff_right (covers c tag totalTag)
end Tagged
