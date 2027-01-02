import Distrust
namespace Arrow.Trains
variable {n : Nat} {S : Nat → Prop}
abbrev Site (S : Mask) := {i // S i}
abbrev Frame (n : Nat) := Fin n → Bool

-- A single site's tape fixes the whole train given the direction.
theorem determines (g : 3≤n) (valid : ∀ i, S i → i<n)
    (r : Site S) (x y : Bits) (d : Bool) (a : Legal n x) (b : Legal n y)
    (h : view n S x d r=view n S y d r) : x=y := by
  let l := if d then n-r.val else r.val
  have same : Nine.Sep.skip x l = Nine.Sep.skip y l := by
    apply Nine.ISEI.block (Nine.Sep.translate a.cyc _) (Nine.Sep.translate b.cyc _) (by omega : 0<n)
    intro t ht
    have e := congrFun h ⟨t,ht⟩
    unfold view at e
    rw [tap g a d t _ (valid _ r.property),tap g b d t _ (valid _ r.property)] at e
    exact e
  exact Classical.byContradiction fun e =>
    Nine.Sep.shiftedNe a.cyc b.cyc (by omega) (by omega) e l same

def separatesAt (n : Nat) (S : Mask) (r j : Site S) (o : Frame n) :=
  ∀ x y, Legal n x → Legal n y → view n S x true r=o → view n S y false r=o →
    view n S x true j ≠ view n S y false j

theorem discriminator (g : 3≤n) (valid : ∀ i, S i → i<n) (r : Site S) (ok : solves n S)
    (o : Frame n) : ∃ j, separatesAt n S r j o := by
  classical
  by_cases both : ∃ x y, Legal n x ∧ Legal n y ∧
      view n S x true r=o ∧ view n S y false r=o
  · obtain ⟨x,y,a,b,u,v⟩ := both
    obtain ⟨f,h⟩ := ok
    have diff : ∃ j, view n S x true j ≠ view n S y false j := by
      apply Classical.byContradiction
      intro no
      have eq : view n S x true=view n S y false :=
        funext fun j => Classical.byContradiction (fun bad => no ⟨j,bad⟩)
      exact (by decide : true≠false) ((h x true a).symm.trans
        ((congrArg f eq).trans (h y false b)))
    obtain ⟨j,e⟩ := diff
    refine ⟨j,?_⟩
    intro z w l k u' v'
    rw [determines g valid r z x true l a (u'.trans u.symm),
        determines g valid r w y false k b (v'.trans v.symm)]
    exact e
  exact ⟨r,fun x y a b u v => False.elim (both ⟨x,y,a,b,u,v⟩)⟩

-- The choice function sees ONLY the first frame. Observation budgets
-- count site records, not elapsed time or communication.
def twoReads (n : Nat) (S : Mask) (r : Site S) :=
  ∃ (pick : Frame n → Site S) (f : Frame n → Frame n → Bool),
    ∀ x d, Legal n x →
      f (view n S x d r) (view n S x d (pick (view n S x d r)))=d

theorem adaptiveIff (g : 3≤n) (valid : ∀ i, S i → i<n) (r : Site S) :
    twoReads n S r ↔ solves n S := by
  classical
  constructor
  · rintro ⟨pick,f,h⟩
    exact ⟨fun v => f (v r) (v (pick (v r))),h⟩
  intro ok
  let pick := fun o => Classical.choose (discriminator g valid r ok o)
  let trial := fun o z => ∃ x, Legal n x ∧ view n S x true r=o ∧ view n S x true (pick o)=z
  refine ⟨pick,fun o z => decide (trial o z),?_⟩
  intro x d h
  cases d with
  | true => exact decide_eq_true ⟨x,h,rfl,rfl⟩
  | false =>
    simp only [decide_eq_false_iff_not]
    rintro ⟨y,a,u,v⟩
    exact Classical.choose_spec (discriminator g valid r ok (view n S x false r)) y x a h u rfl v

theorem oneReadFails (g : 3≤n) (valid : ∀ i, S i → i<n) (r : Site S) :
    ¬∃ f : Frame n → Bool, ∀ x d, Legal n x → f (view n S x d r)=d := by
  rintro ⟨f,q⟩
  have hi := valid r.val r.property
  have h := legalRegular g (Nat.dvd_refl n)
  have l := shifted (by omega : 0<n) h (2*(n-r.val))
  have eq : view n S (regular n) true r =
      view n S (Nine.Sep.skip (regular n) (2*(n-r.val))) false r := by
    funext t
    unfold view
    rw [tap g h true _ _ hi,tap g l false _ _ hi]
    simp only [Bool.false_eq_true, ↓reduceIte,Nine.Sep.skip]
    rw [show t.val+r.val+2*(n-r.val)=t.val+(n-r.val)+n by omega,h.cyc]
  exact (by decide : true≠false) ((q _ true h).symm.trans
    ((congrArg f eq).trans (q _ false l)))

theorem unboundedGap (k : Nat) :
    ∃ L : Higher.Layout (k+2),
      (∀ keep, solves L.n (Higher.roster L keep) ↔ ∀ i, keep i) ∧
      (∃ r, twoReads L.n (Higher.roster L (fun _ => True)) r) ∧
      (∀ r, twoReads L.n (Higher.roster L (fun _ => True)) r) := by
  let L := Higher.witness k
  have a := Higher.allWork L (by omega)
  have b := fun r => (adaptiveIff L.cells (Higher.located L _) r).mpr a
  exact ⟨L,Higher.irreducible L (by omega),⟨⟨_,⟨0,trivial,rfl⟩⟩,b _⟩,b⟩
-- No need to have recorded the other sites while choosing.
def later (n : Nat) (S : Mask) (x : Bits) (d : Bool) (j : Site S) : Frame n :=
  fun t => listen n (row n x d 0) j.val (t.val+n)

theorem online (g : 3≤n) (valid : ∀ i, S i → i<n) (r : Site S) :
    solves n S ↔
      ∃ (pick : Frame n → Site S) (f : Frame n → Frame n → Bool),
      ∀ x d, Legal n x →
        f (view n S x d r) (later n S x d (pick (view n S x d r)))=d := by
  have same (x d) (h : Legal n x) (j : Site S) : later n S x d j=view n S x d j := by
    funext t
    unfold later view
    rw [tap g h d _ _ (valid _ j.property),tap g h d _ _ (valid _ j.property),
      Nat.add_right_comm,h.cyc]
  rw [← adaptiveIff g valid r]
  constructor
  · rintro ⟨pick,f,e⟩
    exact ⟨pick,f,fun x d h => by rw [same _ _ h];exact e x d h⟩
  rintro ⟨pick,f,e⟩
  exact ⟨pick,f,fun x d h => by rw [← same _ _ h (pick _)];exact e x d h⟩
end Arrow.Trains
