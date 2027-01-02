import HiddenGame
namespace Hidden
open Charter
variable {S I A O Z : Type} (D : System S I A O Z) (H : Nat)
variable (U : S → Prop) (P : Policy I A Z)

def reached : Region S :=
  fun B => ∃ h, accepted P h ∧ B=belief D H U h ∧ inhabitedCell B

theorem offered (s : safe D H U P) {h} (ok : accepted P h) {i a} (choice : P h i a) :
    feasible D H (reached D H U P) (belief D H U h) i a := by
  constructor
  · intro x e
    exact ((s h x ((image ..).mpr ⟨ok,e⟩)).2 i).2 _ choice
  intro z t
  exact ⟨(i,a,z)::h,⟨ok,choice⟩,rfl,t⟩

theorem reachableClosed (s : safe D H U P) : closed D H (reached D H U P) := by
  rintro _ ⟨h,t,rfl,k⟩
  refine ⟨k,fun x v => (s h x ((image ..).mpr ⟨t,v⟩)).1,?_⟩
  intro i
  obtain ⟨x,v⟩ := k
  obtain ⟨a,p⟩ := ((s h x ((image ..).mpr ⟨t,v⟩)).2 i).1
  exact ⟨a,offered D H U P s t p⟩

theorem maximal (s : safe D H U P) {h x} (e : Path D H U P h x) :
    win D H (belief D H U h) ∧
    ∀ i a, P h i a → allow D H (belief D H U h) i a := by
  obtain ⟨ok,p⟩ := (image ..).mp e
  have k := reachableClosed D H U P s
  refine ⟨⟨reached D H U P,⟨h,ok,rfl,x,p⟩,k⟩,?_⟩
  intro i a v
  exact widen D H (X:=reached D H U P) (fun b z => ⟨_,z,k⟩) (offered D H U P s ok v)

def shield : Policy I A Z := fun h => allow D H (belief D H U h)

-- The condition below is needed only on histories of the proposed policy.
def contained :=
  ∀ h x, Path D H U P h x → ∀ i, (∃ a, P h i a) ∧
    ∀ a, P h i a → shield D H U h i a

theorem inductiveSafety (start : win D H (root H U)) (c : contained D H U P) :
    safe D H U P := by
  intro h x v
  obtain ⟨_,b⟩ := (image ..).mp v
  have k : win D H (belief D H U h) := by
    induction v with
    | start => exact start
    | @more h x i a o y t e u _ =>
      have q := (c h x t i).2 a e
      exact q.2 _ ⟨y,x,o,((image ..).mp t).2,u,rfl⟩
  exact ⟨((fixed ..).mp k).2.1 x b,fun i =>
    ⟨(c h x v i).1,fun a k => ((c h x v i).2 a k).1 x b⟩⟩

theorem admitsAll (start : win D H (root H U)) : safe D H U (shield D H U) := by
  intro h x v
  have k : win D H (belief D H U h) := by
    induction v with
    | start => exact start
    | @more h x i a o y t e u _ =>
      exact e.2 _ ⟨y,x,o,((image ..).mp t).2,u,rfl⟩
  have z := (fixed ..).mp k
  have b := ((image ..).mp v).2
  exact ⟨z.2.1 x b,fun i => ⟨z.2.2 i,fun _ e => e.1 x b⟩⟩

theorem implementationIff (nonempty : ∃ s, U s) :
    safe D H U P ↔ win D H (root H U) ∧ contained D H U P := by
  constructor
  · intro t
    obtain ⟨s,e⟩ := nonempty
    have f : Path D H U P [] (s,H) := .start ⟨e,rfl⟩
    exact ⟨(maximal D H U P t f).1,fun h x p i =>
      ⟨((t h x p).2 i).1,(maximal D H U P t p).2 i⟩⟩
  exact fun h => inductiveSafety D H U P h.1 h.2

theorem inverseIff (nonempty : ∃ s, U s) :
    (∃ Q, safe D H U Q) ↔ win D H (root H U) := by
  constructor
  · rintro ⟨Q,t⟩
    exact ((implementationIff D H U Q nonempty).mp t).1
  exact fun e => ⟨_,admitsAll D H U e⟩

theorem obstructed (B : Cell S) (i : I)
    (e : ∀ a, ∃ x, B x ∧ ¬localAction D H x i a) :
    ¬win D H B := by
  intro k
  obtain ⟨a,r⟩ := ((fixed ..).mp k).2.2 i
  obtain ⟨x,t,f⟩ := e a
  exact f (r.1 x t)

theorem decrease (s : safe D H U P) {h x i a o y}
    (v : Path D H U P h x) (c : P h i a) (t : edge D H x i a o y)
    (u : D.frame.debt x.1) (f : D.frame.debt y.1) :
    0 < y.2 ∧ y.2 < x.2 := by
  have b := (s _ _ (.more v c t)).1.2 f
  have eq := t.2
  rw [Clock.advance,if_pos ⟨u,f⟩] at eq
  omega
end Hidden
