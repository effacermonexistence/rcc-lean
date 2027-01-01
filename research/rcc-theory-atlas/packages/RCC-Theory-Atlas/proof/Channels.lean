import Effect
namespace Channels
open Mobile Turnover FaultCuts WitnessCut
-- Base contains the informative identities for a fixed live question.
-- A report carries a publicly known erasure pattern h. Outside base no
-- evidence is guaranteed. Private errors may differ between worlds.
def fits (base : Row) (n : Nat) (h : View) (report : Panel Nat) (fact : Prop) :=
  ∃ l : Row, l.length ≤ n ∧ ∀ i, i ∈ base → i ∉ l → i ∉ allNames h → (report i ↔ fact)

def collision (base : Row) (a b : Nat) (r : Risk) :=
  ∃ h report, admissible r h ∧ fits base a h report True ∧ fits base b h report False

theorem noCollision (base : Row) (a b : Nat) (r : Risk) :
    ¬collision base a b r ↔ a+b+loss r < size base := by
  rw [←remainingIff]
  constructor
  · intro no l k u v h ok
    apply Classical.byContradiction
    intro absent
    let report := fun i => i ∈ base ∧ i ∉ l ∧ i ∉ allNames h
    apply no
    refine ⟨h,report,ok,⟨l,u,?_⟩,k,v,?_⟩
    · exact fun _ x y z => ⟨fun _ => trivial,fun _ => ⟨x,y,z⟩⟩
    · exact fun i x y z => ⟨fun q => absent ⟨i,x,q.2.1,y,z⟩,False.elim⟩
  · rintro yes ⟨h,p,ok,⟨l,u,j⟩,k,v,g⟩
    obtain ⟨i,x,y,z,w⟩ := yes l k u v h ok
    exact (g i x z w).mp ((j i x y w).mpr trivial)

def decodes (base : Row) (a b : Nat) (r : Risk) :=
  ∃ d : View → Panel Nat → Prop, ∀ h p, admissible r h →
    (fits base a h p True → d h p) ∧ (fits base b h p False → ¬ d h p)

theorem sharp (base : Row) (a b : Nat) (r : Risk) :
    decodes base a b r ↔ a+b+loss r < size base := by
  rw [←noCollision]
  constructor
  · rintro ⟨d,g⟩ ⟨h,p,w,u,v⟩
    exact (g h p w).2 v ((g h p w).1 u)
  · intro no
    exact ⟨fun h p => fits base a h p True,fun h p w =>
      ⟨id,fun u v => no ⟨h,p,w,v,u⟩⟩⟩

-- A public erasure pattern is stronger than knowing only a loss bound.
def hide (base : Row) (a b : Nat) (r : Risk) :=
  ∃ h g p, admissible r h ∧ admissible r g ∧
    fits base a h p True ∧ fits base b g p False

theorem hidden (base : Row) (a b : Nat) (r : Risk) :
    ¬hide base a b r ↔ a+b+loss r+loss r < size base := by
  constructor
  · intro no
    rw [show a+b+loss r+loss r=a+(b+loss r)+loss r by omega,←remainingIff]
    intro l k u v h ok
    apply Classical.byContradiction
    intro absent
    obtain ⟨g,sl,eq,pl⟩ := fill _ _ _ (k.drop b) r.positive (by rw [List.length_drop]; change k.length-b ≤ loss r; omega)
    have ad : admissible r g := ⟨sl,pl⟩
    have inc : k.drop b ⊆ allNames g := by rw [eq]; exact List.Subset.refl _
    apply no
    let p := fun i => i ∈ base ∧ i ∉ l ∧ i ∉ allNames h
    refine ⟨h,g,p,ok,ad,⟨l,u,fun _ x y z => ⟨fun _ => trivial,fun _ => ⟨x,y,z⟩⟩⟩,
      k.take b,by simp; omega,?_⟩
    intro i x y z
    refine ⟨fun q => absent ⟨i,x,q.2.1,?_,q.2.2⟩,False.elim⟩
    intro m
    rw [←List.take_append_drop b k,List.mem_append] at m
    exact z (inc (m.resolve_left y))
  · intro high
    rintro ⟨h,g,p,ok,ad,⟨l,u,j⟩,k,v,t⟩
    have r1 := limit r g ad
    have e := (remainingIff base a (b+loss r) r).mpr (by omega)
    obtain ⟨i,x,y,z,w⟩ := e l (k++ids (allNames g)) u (by
      unfold size at r1; rw [List.length_append];omega) h ok
    rw [List.mem_append,member] at z
    exact (t i x (fun k => z (.inl k)) (fun k => z (.inr k))).mp ((j i x y w).mpr trivial)
end Channels

namespace Channels
open Effect Mobile Turnover FaultCuts WitnessCut OldAuthority Charters Terminal
variable {X I V Q : Type} {s : Site X I V Q} {root : X}
  {issue : Unit → X → Prop} {pay : Unit → X → Option (Cmd I) → X → Prop}
local notation "E" => Sample s root issue pay
structure Config where
  base : Row
  a : Nat
  b : Nat
  risk : Risk

def visible (c : Config) (e : E) (z : View × Panel Nat) :=
  admissible c.risk z.1 ∧
  (doneAt e () → fits c.base c.a z.1 z.2 True) ∧
  (¬doneAt e () → fits c.base c.b z.1 z.2 False)
def masked (c : Config) (e : E) (p : Panel Nat) := ∃ h, visible c e (h,p)
def both (e f : E) := live e () ∧ live f () ∧ doneAt e () ∧ ¬doneAt f ()

theorem total (c : Config) : covered (visible (s:=s) (root:=root) (issue:=issue) (pay:=pay) c) := by
  intro e
  obtain ⟨h,u,_,v⟩ := fill _ _ _ [] c.risk.positive (Nat.zero_le _)
  exact ⟨(h,fun _ => doneAt e ()),⟨u,v⟩,
    fun t => ⟨[],Nat.zero_le _,fun _ _ _ _ => ⟨fun _ => trivial,fun _ => t⟩⟩,
    fun t => ⟨[],Nat.zero_le _,fun _ _ _ _ => ⟨t,False.elim⟩⟩⟩

theorem ambiguity {R : Type} (obs : E → R → Prop) :
    separates obs ↔ ¬∃ e f z, both e f ∧ obs e z ∧ obs f z := by
  constructor
  · rintro h ⟨e,f,z,⟨l,m,t,u⟩,a,b⟩
    have q : live e = live f := by funext k; cases k; exact propext ⟨fun _ => m,fun _ => l⟩
    exact u ((h e f z a b q () l).mp t)
  · intro no e f z a b eq k l
    cases k
    have m : live f () := eq ▸ l
    exact ⟨fun t => Classical.byContradiction (fun u => no ⟨e,f,z,⟨l,m,t,u⟩,a,b⟩),
      fun t => Classical.byContradiction (fun u => no ⟨f,e,z,⟨m,l,t,u⟩,b,a⟩)⟩

theorem visibleIff (c : Config) (e f : E) (w : both e f) :
    separates (visible (s:=s) (root:=root) (issue:=issue) (pay:=pay) c) ↔
    c.a+c.b+loss c.risk < size c.base := by
  rw [ambiguity,←noCollision]
  constructor
  · rintro h ⟨v,p,g,t,u⟩
    exact h ⟨e,f,(v,p),w,⟨g,fun _ => t,fun n => False.elim (n w.2.2.1)⟩,
      g,fun z => False.elim (w.2.2.2 z),fun _ => u⟩
  · rintro h ⟨_,_,⟨v,p⟩,d,a,b⟩
    exact h ⟨v,p,a.1,a.2.1 d.2.2.1,b.2.2 d.2.2.2⟩

theorem maskedIff (c : Config) (e f : E) (w : both e f) :
    separates (masked (s:=s) (root:=root) (issue:=issue) (pay:=pay) c) ↔
    c.a+c.b+loss c.risk+loss c.risk < size c.base := by
  rw [ambiguity,←hidden]
  constructor
  · rintro h ⟨v,g,p,i,j,t,u⟩
    exact h ⟨e,f,p,w,⟨v,i,fun _ => t,fun n => False.elim (n w.2.2.1)⟩,
      g,j,fun z => False.elim (w.2.2.2 z),fun _ => u⟩
  · rintro h ⟨_,_,p,d,⟨v,a⟩,g,b⟩
    exact h ⟨v,g,p,a.1,b.1,a.2.1 d.2.2.1,b.2.2 d.2.2.2⟩

theorem jointPrice [DecidableEq I] (c : Config) (e f : E) (w : both e f)
    (ev : Evidence s) (init : qualified (s.installed root)) :
    (∃ u, tracks (masked (s:=s) (root:=root) (issue:=issue) (pay:=pay) c) u ∧ ∀ x : E, mandated s x.pre.1 x.op x.dest ∧ ∃ z, masked c x z)
      ↔ c.a+c.b+loss c.risk+loss c.risk < size c.base := by
  rw [combined _ ev init,maskedIff c e f w]
  have h : covered (masked (s:=s) (root:=root) (issue:=issue) (pay:=pay) c) := by
    intro x
    obtain ⟨⟨v,p⟩,t⟩ := total c x
    exact ⟨p,v,t⟩
  exact and_iff_right h
end Channels
