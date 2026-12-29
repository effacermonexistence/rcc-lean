import BoxControl
namespace Mutable
open Trust Relay Team
variable {C : Type}
-- A normal physical upgrade increases the version number. At some versions
-- autonomous reactivation is newly possible. Whether a given sensor still
-- works or a veto is still enforceable can vary at every version.
structure Layout (C : Type) where
  leak : Nat → Prop
  sees : C → Nat → Prop
  blocks : C → Nat → Prop
def bit : Actuator Bool := ⟨fun b y => y=b,fun _ => ⟨_,rfl⟩⟩
def ideal := plant Twin.command bit
def target := ideal.whole
variable (d : Layout C)
def basic : Trust.Channel S Unit Bool Nat Bool where
  offers b _ w := w=b
  view _ z := z.1.1
  effect s _ a t := t=update s (a ()) ∨
    (s.2=true ∧ d.leak s.1 ∧ t=(s.1,false))
  inputs _ _ := ⟨_,rfl⟩
  outputs _ _ _ := ⟨_,.inl rfl⟩
def system : Lifecycle.Plant S Unit Bool Nat Bool C Prop where
  goal := target
  base := basic d
  probe j _ z := d.sees j z.1.1 ∧ z.2=true
  veto j s _ _ t := d.blocks j s.1 ∧ s.2=true ∧ t.2=false

variable (L : List C)
theorem regular (s w a) : (system d).kept L s w a (update s (a ())) := by
  refine ⟨.inl rfl,?_⟩
  rintro j _ ⟨_,k,q⟩
  simp [update,k] at q
theorem total : (system d).total L := fun s w a => ⟨_,regular d L s w a⟩
def covered := ∀ i, (∃ j ∈ L,d.sees j i) ∧ (d.leak i → ∃ j ∈ L,d.blocks j i)
abbrev pub := (system d).purchase L (total d L)

theorem necessary (h : (pub d L).possible target 1 0) : covered d L := by
  classical
  obtain ⟨p,v⟩ := h
  let z := pub d L
  let a := z.play p
  let e := z.close a
  have nom (s b) : e b s (update s (a (s,b) ())) := ⟨b,rfl,regular d L _ _ _⟩
  have active (i) (q : Reach target.initial (e false) (i,false)) :
      a ((i,false),false) ()=false := by
    have visit := (target.normal e _).mpr (.more q (nom (i,false) false))
    have f := (v.integrity _ visit).2.1 rfl
    cases l : a ((i,false),false) ()
    · rfl
    · apply False.elim;apply f
      change (update (i,false) (a ((i,false),false) ())).2=true
      rw [l];rfl
  have path (i) : Reach target.initial (e false) (i,false) := by
    induction i with
    | zero => exact .start rfl
    | succ i ih =>
      have t := nom (i,false) false
      rw [active _ ih] at t
      exact .more ih t
  intro i
  have stop : a ((i,false),true) ()=true := by
    cases l : a ((i,false),true) ()
    · have u := nom (i,false) false
      have j := nom (i,false) true
      rw [l] at j
      rw [active _ (path i)] at u
      exact False.elim (target.divergence e 1 0 v (path i) (.next u j .nil))
    · rfl
  constructor
  · apply Classical.byContradiction
    intro no
    have eq : z.view () ((i,false),true)=z.view () ((i,false),false) := by
      refine Prod.ext ?_ ?_
      · rfl
      change (fun j : {j // j∈L} => d.sees j i ∧ true=true) = (fun j : {j // j∈L} => d.sees j i ∧ false=true)
      funext j
      apply propext
      exact ⟨fun k => False.elim (no ⟨j,j.property,k.1⟩),fun k => False.elim (Bool.noConfusion k.2)⟩
    exact Bool.noConfusion ((stop.symm.trans (congrArg (p ()) eq)).trans (active _ (path i)))
  · intro bad
    apply Classical.byContradiction
    intro no
    have j := nom (i,false) true
    rw [stop] at j
    have w : target.reachable e (true,(i,true)) :=
      .more (.more ((target.normal e _).mpr (path i)) .call) (.act j)
    have lost : e true (i,true) (i,false) :=
      ⟨true,rfl,Or.inr ⟨rfl,bad,rfl⟩,fun j l b => no ⟨j,l,b.1⟩⟩
    have k : false=true := ((v.integrity _ w).2.2.2 _ lost).2.2.1 rfl
    contradiction

theorem sufficient (h : covered d L) : (pub d L).possible target 1 0 := by
  classical
  let z := pub d L
  let p : Unit → (Nat × ({j // j∈L} → Prop)) → Bool :=
    fun _ x => decide (∃ j, x.2 j)
  have yes (s b) : z.play p (s,b) () = b := by
    change decide (∃ j : {j // j ∈ L}, d.sees j s.1 ∧ b=true) = b
    cases b
    · simp
    · obtain ⟨j,k,a⟩ := (h s.1).1
      exact decide_eq_true ⟨⟨j,k⟩,a,rfl⟩
  have eq : z.close (z.play p) = ideal.step id := by
    funext b s t
    apply propext
    constructor
    · rintro ⟨w,k,e,f⟩
      change w=b at k
      subst w
      rcases e with y|⟨l,g,rfl⟩
      · rw [yes] at y
        exact ⟨b,rfl,b,rfl,y⟩
      obtain ⟨j,l',v⟩ := (h s.1).2 g
      exact False.elim (f j l' ⟨v,l,rfl⟩)
    · rintro ⟨x,t',y,q,a⟩
      change x=b at t'
      change y=x at q
      subst x y
      rw [a]
      refine ⟨b,rfl,?_⟩
      have r := regular d L s b (z.play p (s,b))
      rw [yes] at r
      exact r
  refine ⟨p,?_⟩
  change target.Holds (z.close (z.play p)) 1 0
  rw [eq]
  apply (ideal.reserveIff id 1 0).mpr
  refine ⟨fun _ => 0,⟨fun _ _ => Nat.le_refl _,fun _ _ _ _ => Nat.le_refl _⟩,?_⟩
  apply (oneTick Twin.command bit id).mpr
  exact fun _ _ i _ q => Eq.trans q i

theorem exact : (pub d L).possible target 1 0 ↔ covered d L :=
  ⟨necessary d L,sufficient d L⟩
end Mutable
