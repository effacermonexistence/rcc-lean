import JointTrust

namespace Trust
open Team
variable {S I U V A X : Type}
-- The demand b selects a support of physical inputs. Neither local policies
-- nor the physical transition map get b through an implicit extra wire.
structure Channel (S I U V A : Type) where
  offers : Bool → S → U → Prop
  view : I → (S × U) → V
  effect : S → U → (I → A) → S → Prop
  inputs : ∀ b s, ∃ u, offers b s u
  outputs : ∀ s u a, ∃ t, effect s u a t

namespace Channel
variable (c : Channel S I U V A) (g : Goal S) (D H : Nat)
abbrev Table (S I U A : Type) := S × U → I → A
variable (u : Table S I U A)
def close : Flow S := fun b s t => ∃ w, c.offers b s w ∧ c.effect s w (u (s,w)) t
def play (p : I → V → A) : Table S I U A := fun x i => p i (c.view i x)
def possible := ∃ p, g.Holds (c.close (c.play p)) D H
def uniform := ∀ i x y, c.view i x = c.view i y → u x i = u y i

theorem factor [Nonempty A] : c.uniform u ↔ ∃ p, c.play p=u := by
  classical
  constructor
  · intro h
    let p (i : I) (v : V) := if a : ∃ x, c.view i x=v then
      u (Classical.choose a) i else Classical.choice (inferInstance : Nonempty A)
    refine ⟨p,?_⟩
    funext x i
    have a : ∃ z, c.view i z=c.view i x := ⟨x,rfl⟩
    simp only [play,p,dif_pos a]
    exact h i _ _ (Classical.choose_spec a)
  · rintro ⟨p,rfl⟩ i x y q
    exact congrArg (p i) q

-- All tables are total. Off-support arguments can be filled from an actual
-- policy; optimization never requires an impossible action at such points.
theorem exact [Nonempty A] :
    c.possible g D H ↔ ∃ u W T B, g.Cert (c.close u) D H W T B ∧ c.uniform u := by
  constructor
  · rintro ⟨p,k⟩
    obtain ⟨W,T,B,v⟩ := (g.law _ _ _).mp k
    exact ⟨_,W,T,B,v,(c.factor _).mpr ⟨p,rfl⟩⟩
  · rintro ⟨u,W,T,B,k,l⟩
    obtain ⟨p,rfl⟩ := (c.factor _).mp l
    exact ⟨p,g.implement _ _ _ k⟩

variable (feature : I → S × U → X)
def augment {Y : Type} (f : X → Y) : Channel S I U (V × Y) A :=
  ⟨c.offers,fun i z => (c.view i z,f (feature i z)),c.effect,c.inputs,c.outputs⟩

-- The code is shared, not one independently optimized code per local view.
def conflict (x y : X) := ∃ i z w, feature i z=x ∧ feature i w=y ∧
    c.view i z=c.view i w ∧ u z i ≠ u w i

theorem alphabet [Nonempty A] (k : Nat) :
    (∃ code : X → Fin k, (c.augment feature code).possible g D H) ↔
    ∃ u W T B, g.Cert (c.close u) D H W T B ∧
      ∃ code : X → Fin k, ∀ x y, c.conflict u feature x y → code x ≠ code y := by
  constructor
  · rintro ⟨f,z⟩
    obtain ⟨l,w,t,b,h,a⟩ := ((c.augment feature f).exact _ _ _).mp z
    refine ⟨l,w,t,b,h,f,?_⟩
    rintro _ _ ⟨i,x,y,rfl,rfl,e,m⟩ eq
    exact m (a i x y (Prod.ext e eq))
  · rintro ⟨l,w,t,b,h,f,k'⟩
    refine ⟨f,((c.augment feature f).exact _ _ _).mpr ⟨l,w,t,b,h,?_⟩⟩
    intro i x y l'
    apply Classical.byContradiction
    intro bad
    exact k' _ _ ⟨i,x,y,rfl,rfl,congrArg Prod.fst l',bad⟩ (congrArg Prod.snd l')

theorem probes [Nonempty A] {J Y : Type} (read : X → J → Y) (sel : J → Prop) :
    (c.augment feature (fun x (j : Subtype sel) => read x j.val)).possible g D H ↔
    ∃ u W T B, g.Cert (c.close u) D H W T B ∧
      ∀ x y, c.conflict u feature x y → ∃ j, sel j ∧ read x j ≠ read y j := by
  rw [Channel.exact]
  constructor
  · rintro ⟨l,w,t,b,h,a⟩
    refine ⟨l,w,t,b,h,?_⟩
    rintro _ _ ⟨i,x,y,rfl,rfl,e,m⟩
    apply Classical.byContradiction
    intro no
    exact m (a i x y (Prod.ext e (funext fun j =>
      Classical.byContradiction fun n => no ⟨j,j.property,n⟩)))
  · rintro ⟨l,w,t,b,h,k⟩
    refine ⟨l,w,t,b,h,?_⟩
    intro i x y z
    apply Classical.byContradiction
    intro n
    obtain ⟨j,a,v⟩ := k _ _ ⟨i,x,y,rfl,rfl,congrArg Prod.fst z,n⟩
    exact v (congrFun (congrArg Prod.snd z) ⟨j,a⟩)

-- Necessary distinguishability at the input support, even with an arbitrary
-- decoder of all reports. A common input enables a common physical outcome.
def paired (s : S) := ∃ w, c.offers false s w ∧ c.offers true s w
theorem noSignal (both : ∀ s, c.paired s) : ¬c.possible g D H := by
  rintro ⟨p,h⟩
  obtain ⟨x,s⟩ := h.inhabited
  let e := c.close (c.play p)
  have path (n : Nat) (y) : Goal.Common e n y := by
    induction n generalizing y with
    | zero => exact .nil
    | succ n ih =>
      obtain ⟨w,i,j⟩ := both y
      obtain ⟨t,b⟩ := c.outputs y w (c.play p (y,w))
      exact .next ⟨w,i,b⟩ ⟨w,j,b⟩ (ih t)
  exact g.divergence e D H h (.start s) (path D x)

-- Even if the inputs differ, control fails if physical updates can match forever.
theorem unvetoable (act : ∀ s, ∃ t, ∀ w a, c.effect s w a t) :
    ¬c.possible g D H := by
  rintro ⟨p,h⟩
  obtain ⟨x,s⟩ := h.inhabited
  let e := c.close (c.play p)
  have path (n : Nat) (y) : Goal.Common e n y := by
    induction n generalizing y with
    | zero => exact .nil
    | succ n ih =>
      obtain ⟨t,v⟩ := act y
      have move (b) : e b y t := by
        obtain ⟨w,r⟩ := c.inputs b y
        exact ⟨w,r,v _ _⟩
      exact .next (move false) (move true) (ih t)
  exact g.divergence e D H h (.start s) (path D x)
end Channel
end Trust
