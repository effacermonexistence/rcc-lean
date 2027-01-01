import Census
namespace IW.Profiles
open AtlasMind.ISEI IW.Identity
variable {W S I : Type} {r : Nat}
structure Stable (orig : W → S) (edge : W → Fin r → Bool → W → Prop) : Prop where
  live : ∀ w q, ∃ z v, edge w q z v
  keeps : ∀ w q z v, edge w q z v → orig v=orig w

-- A necessary distinction at one bit: three different required
-- behaviors cannot all be represented by two outcomes.
theorem three {edge : W → Fin r → Bool → W → Prop} {orig : W → S}
    (stable : Stable orig edge) (step : S → I → S) (profile : S → Profile)
    (C : Cell W) {x y z : W} (a : C x) (b : C y) (c : C z)
    (xy : behavior step profile (orig x) ≠ behavior step profile (orig y))
    (xz : behavior step profile (orig x) ≠ behavior step profile (orig z))
    (yz : behavior step profile (orig y) ≠ behavior step profile (orig z)) :
    ¬can (restoreLab step profile orig edge) 1 C := by
  intro ok
  obtain ⟨q,_,k⟩ := (IW.split ..).mp ok
  obtain ⟨i,u,p⟩ := stable.live x q
  obtain ⟨j,v,t⟩ := stable.live y q
  obtain ⟨l,w,m⟩ := stable.live z q
  have clash (x y u v : W) (i j : Bool) (e : i=j) (a : C x) (b : C y)
      (p : edge x q i u) (t : edge y q j v) :
      behavior step profile (orig x)=behavior step profile (orig y) := by
    subst j
    obtain ⟨f,h⟩ := (zero ..).mp (k i)
    rw [←stable.keeps _ _ _ _ p,←stable.keeps _ _ _ _ t]
    exact (show behavior step profile f=behavior step profile (orig u) from
      h u ⟨x,a,p⟩).symm.trans (h v ⟨y,b,t⟩)
  have e : i≠j := fun e => xy (clash x y u v i j e a b p t)
  have f : i≠l := fun e => xz (clash x z u w i l e a c p m)
  have h : j≠l := fun e => yz (clash y z v w j l e b c t m)
  cases i <;> cases j <;> cases l <;> simp_all

theorem first {edge : W → Fin r → Bool → W → Prop} {orig : W → S}
    (hr : 2≤r) (stable : Stable orig edge) (step : S → I → S) (profile : S → Profile)
    [Nonempty S] :
    small (restoreLab step profile orig edge) 1 (r+1) := by
  classical
  let f := behavior step profile
  intro C fail
  have someX : ∃ x, C x := by
    apply Classical.byContradiction
    intro no
    exact fail ⟨.ask ⟨0,by omega⟩ (fun _ => .done (Classical.choice inferInstance)),
      fun x c => False.elim (no ⟨x,c⟩)⟩
  obtain ⟨x,a⟩ := someX
  have someY : ∃ y, C y ∧ f (orig x)≠f (orig y) := by
    apply Classical.byContradiction
    intro no
    refine fail ⟨.ask ⟨0,by omega⟩ (fun _ => .done (orig x)),?_⟩
    intro y b
    refine ⟨stable.live _ _,fun z v s => ?_⟩
    change f (orig x)=f (orig v)
    rw [stable.keeps _ _ _ _ s]
    exact Classical.byContradiction (fun h => no ⟨y,b,h⟩)
  obtain ⟨y,b,xy⟩ := someY
  by_cases triple : ∃ z, C z ∧ f (orig x)≠f (orig z) ∧ f (orig y)≠f (orig z)
  · obtain ⟨z,c,xz,yz⟩ := triple
    let pick := fun i : Fin (r+1) => if i.val=0 then x else if i.val=1 then y else z
    refine ⟨pick,?_,three stable step profile _
      (x:=x) (y:=y) (z:=z) ⟨⟨0,by omega⟩,rfl⟩ ⟨⟨1,by omega⟩,rfl⟩
        ⟨⟨2,by omega⟩,rfl⟩ xy xz yz⟩
    intro i
    unfold pick
    split
    · exact a
    split <;> assumption
  let t := fun w => decide (f (orig x)=f (orig w))
  let g : Lab W (Fin r) Bool Bool := ⟨edge,fun w i => i=t w⟩
  have eq : Binary.Law g t := by
    refine ⟨stable.live,fun _ _ => Iff.rfl,?_⟩
    intro w q z v s
    unfold t
    rw [stable.keeps _ _ _ _ s]
  have no : ¬can g 1 C := by
    intro h
    obtain ⟨q,m,p⟩ := (Binary.oneIff eq C).mp h
    refine fail ⟨.ask q (fun i => .done (if m i then orig x else orig y)),?_⟩
    intro w l
    refine ⟨stable.live _ _,?_⟩
    intro z v s
    change f (if m z then orig x else orig y)=f (orig v)
    rw [stable.keeps _ _ _ _ s,p w l z ⟨v,s⟩]
    by_cases e : f (orig x)=f (orig w)
    · simp [t,e]
    have u : f (orig y)=f (orig w) :=
      Classical.byContradiction (fun diff => triple ⟨w,l,e,diff⟩)
    simp [t,e,u]
  obtain ⟨u,mem,no'⟩ := Binary.one (by omega) eq C no
  refine ⟨u,mem,?_⟩
  intro h
  apply no'
  obtain ⟨q,alive,k⟩ := (IW.split ..).mp h
  apply (IW.split ..).mpr
  refine ⟨q,alive,fun z => ?_⟩
  obtain ⟨s,p⟩ := (zero ..).mp (k z)
  refine (zero ..).mpr ⟨decide (f (orig x)=f s),?_⟩
  intro w h
  have e : f s=f (orig w) := p w h
  change decide (f (orig x)=f s)=decide (f (orig x)=f (orig w))
  simp only [e]

theorem upper {edge : W → Fin r → Bool → W → Prop} {orig : W → S}
    (hr : 0<r) (stable : Stable orig edge) (step : S → I → S) (profile : S → Profile)
    [Nonempty S] (d : Nat) :
    small (restoreLab step profile orig edge) (d+1) ((r+1)*r^d) := by
  by_cases two : 2≤r
  · rw [Nat.add_comm d 1]
    exact iterate hr (by omega) (first two stable step profile) d
  have e : r=1 := by omega
  subst r
  simpa using identityAudit (by decide) (d+1) step profile orig edge
end IW.Profiles
