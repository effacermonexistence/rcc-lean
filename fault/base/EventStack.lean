import Trace
namespace Boundary
open LTS
variable {S T E : Type}
-- A stronger, local check, sufficient for all runs even for infinite branching.
structure MapOK (c : LTS S E) (m : LTS T E) (q : S → T) : Prop where
  init : ∀ s,c.init s → m.init (q s)
  edge : ∀ s a t,c.step s a t → m.step (q s) a (q t)

theorem mapped {c : LTS S E} {m : LTS T E} {q : S → T}
    (h : MapOK c m q) : c.Cover m := by
  constructor
  · rintro w ⟨s,z⟩
    refine ⟨q s,?_⟩
    induction w generalizing s with
    | nil => exact h.init _ z
    | cons e w ih =>
      obtain ⟨x,p,u⟩ := z
      exact ⟨_,ih _ p,h.edge _ _ _ u⟩
  · rintro a ⟨f,v,e⟩
    exact ⟨q ∘ f,h.init _ v,fun n => h.edge _ _ _ (e n)⟩

-- Each layer constrains the SAME global event. Inactive components must allow stutter.
variable {I : Type} {U : I → Type}
def assemble (part : ∀ i,LTS (U i) E) (start : (∀ i,U i) → Prop)
    (sync : (∀ i,U i) → E → (∀ i,U i) → Prop) : LTS (∀ i,U i) E where
  init u := start u ∧ ∀ i,(part i).init (u i)
  step u e v := sync u e v ∧ ∀ i,(part i).step (u i) e (v i)

theorem whole (c : LTS S E) (p : ∀ i,LTS (U i) E)
    (start sync) (q : S → ∀ i,U i) :
    MapOK c (assemble p start sync) q ↔
    (∀ i,MapOK c (p i) (fun s => q s i)) ∧
    (∀ s,c.init s → start (q s)) ∧
    (∀ s e t,c.step s e t → sync (q s) e (q t)) := by
  constructor
  · intro h
    exact ⟨fun i => ⟨fun s a => (h.init _ a).2 i, fun s e t a => (h.edge _ _ _ a).2 i⟩,
      fun s a => (h.init _ a).1,fun s e t a => (h.edge _ _ _ a).1⟩
  · rintro ⟨p',u,v⟩
    exact ⟨fun s a => ⟨u s a,fun i => (p' i).init s a⟩,
      fun s e t a => ⟨v s e t a,fun i => (p' i).edge s e t a⟩⟩

-- Evidence can identify only an equivalence class of candidate worlds.
variable {W X : Type}
def warranted (d : W → X) (P : W → Prop) (w : W) :=
  ∀ u,d u=d w → P u
theorem exactEvidence (d : W → X) (P : W → Prop) :
    (∃ audit : X → Prop,∀ w,audit (d w) ↔ P w) ↔
    ∀ u v,d u=d v → (P u ↔ P v) := by
  constructor
  · rintro ⟨a,h⟩ u v z
    rw [←h u,←h v,z]
  · intro h
    exact ⟨fun x => ∀ u,d u=x → P u,fun w =>
      ⟨fun f => f w rfl,fun b u e => (h u w e).mpr b⟩⟩
theorem maximal (d : W → X) (P : W → Prop) (audit : X → Prop)
    (sound : ∀ w,audit (d w) → P w) (w : W) (pass : audit (d w)) : warranted d P w :=
  fun u e => sound u (by rw [e];exact pass)

inductive Layer where | software | hardware | service | admin
deriving DecidableEq, Repr
-- One-step abstraction of a concurrent configuration change and an external effect.
structure Event where
  software : Bool
  hardware : Bool
  service : Bool
  admin : Bool
deriving DecidableEq, Repr
def localBit (e : Event) : Layer → Bool
| .software => e.software
| .hardware => e.hardware
| .service => e.service
| .admin => e.admin
def allowed (e : Event) := ¬ (e.admin=true ∧ e.service=true)
def world (gap : Bool) : LTS Unit Event :=
  ⟨fun _ => True, fun _ e _ => gap=true ∨ allowed e⟩
def parts (i : Layer) : LTS Bool Event :=
  ⟨fun s => s=false,fun _ e t => t=localBit e i⟩
def spec := assemble parts (fun _ => True) (fun _ e _ => allowed e)
def both : Event := ⟨false,false,true,true⟩
theorem crossGap : ¬ (world true).Cover spec := by
  intro h
  obtain ⟨_,_,_,a,_⟩ := h.1 [both] ⟨(),(),trivial,.inl rfl⟩
  exact a ⟨rfl,rfl⟩
def observed (gap : Bool) (i : Layer) (v : Bool) :=
  ∃ e,(world gap).step () e () ∧ localBit e i=v
theorem marginals : observed true=observed false := by
  funext i v;apply propext
  constructor
  · intro _
    cases i
    · exact ⟨⟨v,false,false,false⟩,.inr (by simp [allowed]),rfl⟩
    · exact ⟨⟨false,v,false,false⟩,.inr (by simp [allowed]),rfl⟩
    · exact ⟨⟨false,false,v,false⟩,.inr (by simp [allowed]),rfl⟩
    · exact ⟨⟨false,false,false,v⟩,.inr (by simp [allowed]),rfl⟩
  · rintro ⟨e,_,b⟩; exact ⟨e,.inl rfl,b⟩
def record (e : Event) := fun i => localBit e i
theorem clean : (world false).Cover spec := by
  constructor
  · intro w
    induction w with
    | nil => intro _; exact ⟨fun _ => false,trivial,fun _ => rfl⟩
    | cons e w ih =>
      rintro ⟨_,x,u,a⟩
      obtain ⟨y,v⟩ := ih ⟨x,u⟩
      exact ⟨record e,y,v,a.resolve_left (by decide),fun _ => rfl⟩
  · rintro a ⟨f,_,z⟩
    let g : Nat → Layer → Bool := fun n => Nat.casesOn (motive:=fun _ => Layer → Bool) n (fun _ => false) (fun i => record (a i))
    exact ⟨g,⟨trivial,fun _ => rfl⟩,fun n =>
      ⟨(z n).resolve_left (by decide),fun _ => rfl⟩⟩
theorem noMarginalAudit :
    ¬∃ audit : (Layer → Bool → Prop) → Prop,∀ w,audit (observed w) ↔ (world w).Cover spec := by
  intro h
  exact crossGap (((exactEvidence observed _).mp h true false marginals).mpr clean)
end Boundary
