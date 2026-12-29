import Packing
namespace Trust
open Team Human
variable {S J I : Type}
theorem restrictFlow {g : Goal S} {e r : Flow S} {D H : Nat}
    (a : g.Holds e D H) (sub : ∀ b x y, r b x y → e b x y)
    (total : ∀ b x, ∃ y,r b x y) : g.Holds r D H := by
  have inc {x y} (m : Move r x y) : Move e x y := by
    cases m with
    | act s => exact .act (sub _ _ _ s)
    | call => exact .call
  have bound {c u} (h : Bounded g.starts (Move e) c u) :
      Bounded g.starts (Move r) c u := by
    intro s i t k m
    apply h s i t k
    induction m with
    | zero => exact .zero
    | add _ z ih => exact .add ih (inc z)
  refine ⟨a.inhabited,?_,fun _ q => a.growth _ ⟨q.1,fun _ => sub _ _ _ (q.2 _)⟩,
    bound a.time,bound a.harm⟩
  intro x h
  have j : g.reachable e x := by
    induction h with
    | start i => exact .start i
    | more _ z ih => exact .more ih (inc z)
  obtain ⟨k,l,_,t⟩ := a.integrity _ j
  exact ⟨k,l,total _ _,fun y w => t _ (sub _ _ _ w)⟩

namespace Regime
open Panel Interlock
variable (M : J → Input I) (s : Panel.Stream) (D H K : Nat)
-- A single persistent local strategy and a single response table.
-- At each step the adversary can select the report regime afresh.
def unionFlow (tag : J → Fin K) (gate : Fin K → Report I → Prop) (p : I → Bool → Bool) :
    Flow Nat := fun b x y => ∃ j, (M j).flow (gate (tag j)) p b x y
def robustControl :=
  ∃ tag : J → Fin K, ∃ gate p, s.goal.Holds (unionFlow M K tag gate p) D H
def compatible (tag : J → Fin K) :=
  ∀ i j, tag i=tag j → ∀ r, (M i).can false r → ¬(M j).can true r

theorem exact [Nonempty J] :
    robustControl M s D H K ↔ s.ok D H ∧ ∃ tag, compatible M K tag := by
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  constructor
  · rintro ⟨tag,gate,p,h⟩
    have atJ (i) : (M i).accurate (gate (tag i)) p ∧ s.ok D H := by
      apply ((M i).fixed _ _ s D H).mp
      apply restrictFlow h (fun _ _ _ z => ⟨i,z⟩)
      intro b x
      obtain ⟨w,r⟩ := (M i).existsReport b
      let z := (M i).relay (gate (tag i))
      obtain ⟨y,e⟩ := z.outputs x w (z.play p (x,w))
      exact ⟨y,w,r,e⟩
    refine ⟨(atJ j₀).2,tag,?_⟩
    intro i j k r a u
    have f := ((atJ j).1 true r u).mpr rfl
    rw [←k] at f
    exact Bool.noConfusion (((atJ i).1 false r a).mp f)
  · rintro ⟨ok,tag,h⟩
    let vote (x : Fin K) (r : Report I) := ∃ j, tag j=x ∧ (M j).can true r
    let p : I → Bool → Bool := fun _ x => x
    have v (i) : (M i).flow (vote (tag i)) p = Stream.ideal := by
      apply Input.realization
      rintro (_|_) r a
      · apply iff_of_false _ (by decide)
        rintro ⟨j,k,l⟩
        exact h i j k.symm r a l
      · exact iff_of_true ⟨i,rfl,a⟩ rfl
    have z : unionFlow M K tag vote p = Stream.ideal := by
      funext b x y
      apply propext
      exact ⟨fun ⟨i,w⟩ => by rw [v] at w;exact w,
        fun m => ⟨j₀,by rw [v];exact m⟩⟩
    refine ⟨tag,vote,p,?_⟩
    rw [z]
    exact s.sufficient D H ok

variable (n k b m w : Nat) (a d : J → Nat)
def device :=
  ∃ c : Controller n k b, robustControl
    (fun i => schedule alone c m w (a i) (d i)) s D H K

theorem commonCode [Nonempty J] (pw : 0<w) :
    device s D H K n k b m w a d ↔
    s.ok D H ∧ Packing.group a d (cap n k b m w) K := by
  constructor
  · rintro ⟨c,v⟩
    obtain ⟨ok,tag,h⟩ := (exact _ _ _ _ _).mp v
    refine ⟨ok,tag,?_⟩
    intro i j p
    apply (Interlock.threshold _ _ _ _ _ _ pw).mp
    refine ⟨c,(Interlock.independent _ _ _ _).mp ?_⟩
    apply (Panel.separation alone c m w (a i) (d j)).mp
    exact h i j p
  · rintro ⟨ok,tag,h⟩
    obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
    let C := cap n k b m w
    have pos : 0 < C := Nat.lt_of_le_of_lt (Nat.zero_le _) (h j₀ j₀ rfl)
    obtain ⟨c,u⟩ := (Interlock.threshold n k b m (C-1) w pw).mpr
      (show C-1<C by omega)
    refine ⟨c,(exact _ _ _ _ _).mpr ⟨ok,tag,?_⟩⟩
    intro i j p
    have bound : a i + d j ≤ C-1 := Nat.le_sub_one_of_lt (h i j p)
    have t : (schedule alone c m w (a i) (d j)).apart := by
      apply (Panel.separation _ _ _ _ _ _).mpr
      apply (Interlock.independent _ _ _ _).mpr
      exact fun F z => u F (fun l => Nat.le_trans (z l) bound)
    exact t

theorem price [Nonempty J] (pw : 0<w) :
    device s D H K n k b m w a d ↔
    s.ok D H ∧ (∀ j, a j+d j < cap n k b m w) ∧
    ¬Packing.spread a (fun j => cap n k b m w - 1 - d j) (fun _ => True) (K+1) := by
  rw [commonCode _ _ _ _ _ _ _ _ _ _ _ pw,Packing.interval]

theorem jointPrice [Nonempty J] (pw : 0<w) (z : Front.Plan) (pm : 0<m) :
    device (z.model m pm) D H K n k b m w a d ↔
    z.fits m D H ∧ (∀ j, a j+d j < cap n k b m w) ∧
    ¬Packing.spread a (fun j => cap n k b m w - 1 - d j) (fun _ => True) (K+1) := by
  rw [price _ _ _ _ _ _ _ _ _ _ _ pw,z.uniform m D H pm]

def left (j : Bool) := if j then 1 else 0
def right (j : Bool) := if j then 0 else 1

theorem switchingGap :
    (∀ j, implementable alone 1 1 (left j) (right j) count 1 0 2 1 2) ∧
    ¬device count 1 0 1 2 1 2 1 1 left right ∧
    device count 1 0 2 2 1 2 1 1 left right := by
  have ok : count.ok 1 0 := fun _ => ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine ⟨?_,?_,?_⟩
  · intro j
    apply (Panel.threshold _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)).mpr
    exact ⟨by cases j <;> decide,ok⟩
  · intro h
    obtain ⟨_,tag,v⟩ := (commonCode _ _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)).mp h
    exact (by decide : ¬left true + right false < cap 2 1 2 1 1)
      (v true false (Subsingleton.elim _ _))
  · apply (commonCode _ _ _ _ _ _ _ _ _ _ _ (by decide : 0<1)).mpr
    let tag : Bool → Fin 2 := fun j => if j then 1 else 0
    refine ⟨ok,tag,?_⟩
    intro i j
    cases i <;> cases j <;> simp [tag,left,right,cap]
end Regime
end Trust
