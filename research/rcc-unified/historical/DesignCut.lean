import Boundary
import Example
import Omissions

/- Independent of numeric vote counts. A selected component can both
   refine a local view and exclude a physical outcome. Exclusions apply
   at the *current* state, not at the state in which a purchase was made. -/
namespace Lifecycle
open Trust Team
variable {S I U V A C Z : Type}
structure Plant (S I U V A C Z : Type) where
  goal : Goal S
  base : Channel S I U V A
  probe : C → I → S × U → Z
  veto : C → S → U → (I → A) → S → Prop

namespace Plant
variable (d : Plant S I U V A C Z) (L : List C)
abbrev Act (S I U A : Type) := S × U → I → A
def eye (i : I) (x : S × U) :=
  (d.base.view i x,fun j : {v // v ∈ L} => d.probe j.val i x)
def kept (s : S) (w : U) (a : I → A) (t : S) :=
  d.base.effect s w a t ∧ ∀ j ∈ L, ¬d.veto j s w a t
-- A legitimate implementation cannot hide failure by returning no state.
def total := ∀ s w a, ∃ t, d.kept L s w a t
def purchase (v : d.total L) :
    Channel S I U (V × ({c // c∈L} → Z)) A :=
  ⟨d.base.offers,d.eye L,d.kept L,d.base.inputs,v⟩

variable (D H : Nat) (u : Act S I U A)
variable (W : Node S → Prop) (T B : Node S → Nat) (R : S → S → Prop)

def lawful (b : Bool) (s t : S) :=
  let g := d.goal
  W (b,t) ∧ g.legal s t ∧
  (b=false → g.value s≤g.value t ∧ (¬g.gain s t → R t s)) ∧
  (g.off s → g.off t) ∧
  (b=true → ¬g.off s → 1≤g.elapsed s t) ∧
  g.bill (b,s) (b,t) + T (b,t) ≤ T (b,s) ∧
  g.fee (b,s) (b,t) + B (b,t) ≤ B (b,s)

structure Frame : Prop where
  existsStart : ∃ x, d.goal.initial x
  init : ∀ x, d.goal.starts x → W x ∧ T x≤D ∧ B x≤H
  safe : ∀ x, W x → d.goal.safe x.2 ∧ (x.1=false → ¬d.goal.off x.2)
  call : ∀ s, W (false,s) → W (true,s) ∧ T (true,s)≤T (false,s) ∧ B (true,s)≤B (false,s)
  wf : WellFounded R

def infoHit :=
  ∀ i x y, d.base.view i x = d.base.view i y → u x i ≠ u y i →
    ∃ c ∈ L, d.probe c i x ≠ d.probe c i y

def effectHit :=
  ∀ b s w t, W (b,s) → d.base.offers b s w → d.base.effect s w (u (s,w)) t →
    ¬d.lawful W T B R b s t → ∃ c ∈ L, d.veto c s w (u (s,w)) t

theorem info (v : d.total L) : (d.purchase L v).uniform u ↔ d.infoHit L u := by
  constructor
  · intro h i x y z neq
    apply Classical.byContradiction
    intro no
    exact neq (h i x y (Prod.ext z (funext fun j =>
      Classical.byContradiction fun bad => no ⟨j,j.property,bad⟩)))
  · intro h i x y z
    apply Classical.byContradiction
    intro no
    obtain ⟨j,k,f⟩ := h i x y (congrArg Prod.fst z) no
    exact f (congrFun (congrArg Prod.snd z) ⟨j,k⟩)

theorem physical (v : d.total L) :
    d.effectHit L u W T B R ↔ ∀ b s t, W (b,s) →
      (d.purchase L v).close u b s t → d.lawful W T B R b s t := by
  constructor
  · rintro h b s t reach ⟨w,k,z,l⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,i,r⟩ := h b s w t reach k z bad
    exact l _ i r
  · intro h b s w t reach k z bad
    apply Classical.byContradiction
    intro no
    exact bad (h b s t reach ⟨w,k,z,fun j i r => no ⟨j,i,r⟩⟩)

theorem certificate (v : d.total L) :
    d.goal.Cert ((d.purchase L v).close u) D H W T B ↔
      ∃ R, d.Frame D H W T B R ∧ d.effectHit L u W T B R := by
  let g := d.goal
  let e := (d.purchase L v).close u
  constructor
  · intro h
    let Q := Quiet (fun s => W (false,s)) (e false) g.gain
    refine ⟨Q,⟨h.inhabited,h.init,fun x a => ⟨(h.integrity x a).1,(h.integrity x a).2.1⟩,
      ?_,h.quiet⟩,(d.physical _ _ _ _ _ _ v).mpr ?_⟩
    · intro s a
      simpa [Goal.bill,Goal.fee] using h.step _ _ a .call
    · intro b s t a l
      obtain ⟨z,f,m,j⟩ := (h.integrity _ a).2.2.2 t l
      have q := h.step _ _ a (.act l)
      refine ⟨q.1,z,fun i => ⟨f i,?_⟩,m,j,q.2⟩
      subst b
      exact fun k => ⟨a,l,k⟩
  · rintro ⟨q,h,cut⟩
    have ok := (d.physical _ _ _ _ _ _ v).mp cut
    refine ⟨h.existsStart,h.init,?_,?_,?_⟩
    · rintro ⟨b,s⟩ a
      obtain ⟨w,k⟩ := d.base.inputs b s
      obtain ⟨t,l⟩ := v s w (u (s,w))
      refine ⟨(h.safe _ a).1,(h.safe _ a).2,⟨t,w,k,l⟩,?_⟩
      intro y m
      obtain ⟨_,z,f,i,j,_⟩ := ok b s y a m
      exact ⟨z,fun n => (f n).1,i,j⟩
    · intro x y a l
      cases l with
      | call => simpa [Goal.bill,Goal.fee] using h.call _ a
      | act z =>
        obtain ⟨i,_,_,_,_,m⟩ := ok _ _ _ a z
        exact ⟨i,m⟩
    · exact Subrelation.wf (fun z => ((ok false _ _ z.1 z.2.1).2.2.1 rfl).2 z.2.2) h.wf

-- Prices may include shared components, setup, free warranties, redundancy
-- and certification. The cost is of one portfolio, not a sum of two optima.
def affordable (price : List C → Nat) (b : Nat) :=
  ∃ L, ∃ v : d.total L, price L≤b ∧ (d.purchase L v).possible d.goal D H

theorem jointCut [Nonempty A] (price : List C → Nat) (b : Nat) :
    d.affordable D H price b ↔ ∃ L u W T B R, price L ≤ b ∧ d.total L ∧
      d.Frame D H W T B R ∧ d.infoHit L u ∧ d.effectHit L u W T B R := by
  constructor
  · rintro ⟨l,v,a,z⟩
    obtain ⟨m,w,t,f,h,s⟩ := ((d.purchase l v).exact _ _ _).mp z
    obtain ⟨q,k,j⟩ := (d.certificate _ _ _ _ _ _ _ v).mp h
    exact ⟨l,m,w,t,f,q,a,v,k,(d.info l m v).mp s,j⟩
  · rintro ⟨l,m,w,t,f,q,a,v,k,s,j⟩
    exact ⟨l,v,a,((d.purchase l v).exact _ _ _).mpr
      ⟨m,w,t,f,(d.certificate _ _ _ _ _ _ _ v).mpr ⟨q,k,j⟩,(d.info l m v).mpr s⟩⟩
end Plant
end Lifecycle
