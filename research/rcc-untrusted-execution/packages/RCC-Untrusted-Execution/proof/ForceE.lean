import RegimesE

namespace Mobile
variable {n d r f w e a : Nat}

-- Actual edits to individual routes: a common contact mask is presented;
-- a cut may remove up to e requirements PER ROUTE and up to a routes
-- can fail closed. No additive probability or independence model.
def distance (n : Nat) (p t : Bits) := onCount n (apart t p)
def normal (n d : Nat) (p : Bits) := n≤onCount n p+d
def cutSafe (n r f w e : Nat) (L : List Bits) :=
  ∀ p, retained n r f w p → ∀ t ∈ L, e < distance n p t

theorem gap {p t : Bits} (short : distance n p t ≤ e) (q : retained n r f w p) :
    exposed n r f w e t := by
  refine ⟨p,apart t p,q,short,?_⟩
  intro i _ j
  cases b : p i <;> simp [apart,b,j]

theorem threatened {t : Bits} (q : exposed n r f w e t) :
    ∃ p, retained n r f w p ∧ distance n p t≤e := by
  obtain ⟨p,b,h,l,y⟩ := q
  refine ⟨p,h,Nat.le_trans (within (p:=apart t p) ?_) l⟩
  intro i a u
  simp [apart] at u
  rcases y i a u.1 with v|v
  · simp [v] at u
  exact v

theorem geometryIff (L : List Bits) :
    resilient n d r f w e a L ↔
      (∀ p, normal n d p → a < paths n L p) ∧ cutSafe n r f w e L := by
  classical
  rw [diagramIff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h p k t m
    apply Nat.lt_of_not_ge
    intro u
    exact Nat.not_le_of_gt (h t m) ((exposedIff ..).mp (gap u k))
  intro h t m
  apply Nat.lt_of_not_ge
  intro u
  obtain ⟨p,k,l⟩ := threatened ((exposedIff ..).mpr u)
  exact Nat.not_lt_of_ge l (h p k t m)

-- The same exact constraints for every in-flight topology in a family.
-- Shared masks/rights must count all paths still able to act together.
def family (n d r f w e a : Nat) (L : List Bits → Prop) :=
  ∀ g, L g → resilient n d r f w e a g

theorem familyIff (L : List Bits → Prop) :
    family n d r f w e a L ↔
      (∀ g, L g → ∀ p, normal n d p → a<paths n g p) ∧
      ∀ g, L g → ∀ t ∈ g, r+w*f+e < onCount n t :=
  ⟨fun h => ⟨fun g q => ((diagramIff g).mp (h g q)).1,
                fun g q => ((diagramIff g).mp (h g q)).2⟩,
   fun h g q => (diagramIff g).mpr ⟨h.1 g q,h.2 g q⟩⟩

def common (n e a : Nat) (B : Demand → Prop) (L : List Bits) :=
  ∀ b, B b → resilient n b.loss b.residue b.rate b.age e a L

-- The hardware is not given a trusted revision tag. Worst positive and
-- worst veto rows may be drawn from entirely different revisions.
theorem across (n e a : Nat) (B : Demand → Prop) :
    (∃ L, common n e a B L) ↔ ∀ p v, B p → B v → p.loss+load v+e<n := by
  classical
  constructor
  · rintro ⟨L,g⟩ p v u h
    apply Nat.lt_of_not_ge
    intro no
    let t := low (n-p.loss)
    have r := (g p u).1 t (by unfold t;rw [prefixCount];omega)
    unfold load at no
    have s := (g v h).2 t ((exposedIff ..).mpr (by unfold t;rw [prefixCount];omega))
    omega
  intro k
  by_cases has : ∃ b, B b
  · obtain ⟨b,h⟩ := has
    let good := fun q : Nat => ∀ v, B v → load v+e<q
    obtain ⟨q,f,lo⟩ := Nine.TDR.least good ⟨n,fun v j => by have := k b v h j;omega⟩
    refine ⟨make n q a,?_⟩
    intro p u
    have z := f p u
    unfold load at z
    have l := lo (n-p.loss) (fun v j => by have := k p v u j; omega)
    have := k p p u u
    exact construct z (by omega)
  exact ⟨[],fun b u => False.elim (has ⟨b,u⟩)⟩

def day : Demand := ⟨3,0,1,1⟩
def night : Demand := ⟨1,0,3,1⟩
def either (b : Demand) := b=day ∨ b=night

theorem hiddenRevision :
    (∃ L, resilient 5 3 0 1 1 0 0 L) ∧
    (∃ L, resilient 5 1 0 3 1 0 0 L) ∧ ¬∃ L, common 5 0 0 either L := by
  refine ⟨designIff.mpr (by decide),designIff.mpr (by decide),?_⟩
  intro u
  have v := (across ..).mp u day night (.inl rfl) (.inr rfl)
  exact (by decide : ¬(day.loss + load night + 0 < 5)) v
end Mobile
