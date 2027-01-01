import Coalition
namespace Arrow.Higher
open Trains

-- The layout and its arithmetic certificate contain no decoder.
structure Layout (k : Nat) where
  n : Nat
  cells : 3≤n
  site : Fin k → Nat
  inside : ∀ i, 0<site i ∧ site i<n
  span : ∀ p c : Nat, p∣c*n →
    (∀ i j, p∣c*(site j-site i)) → p∣c
  missing : ∀ i, ∃ p, 3≤p ∧ p∣n ∧ ∀ j, j≠i → p∣2*site j

variable {k : Nat}
def roster (L : Layout k) (keep : Fin k → Prop) : Nat → Prop :=
  fun x => ∃ i, keep i ∧ L.site i=x

theorem located (L : Layout k) (keep : Fin k → Prop) (x : Nat) (h : roster L keep x) :
    x<L.n := by
  obtain ⟨i,_,rfl⟩ := h
  exact (L.inside i).2

theorem allWork (L : Layout k) (pos : 0<k) : solves L.n (roster L (fun _ => True)) := by
  have mem (i) : roster L (fun _ => True) (L.site i) := ⟨i,trivial,rfl⟩
  apply (coalitionIff L.cells (located L _) ⟨_,mem ⟨0,pos⟩⟩).mpr
  rintro ⟨p,ge,dvd,h⟩
  have e : p∣2 := L.span p 2 (Nat.dvd_trans dvd (Nat.dvd_mul_left _ 2))
    (fun i j => h _ _ (mem i) (mem j))
  have := Nat.le_of_dvd (by decide : 0<2) e
  omega

theorem anyOmission (L : Layout k) (keep : Fin k → Prop) (omitOne : ∃ i, ¬keep i) :
    ∃ x y, Legal L.n x ∧ Legal L.n y ∧ ∀ i, roster L keep i → ∀ t,
      listen L.n (row L.n x true 0) i t=listen L.n (row L.n y false 0) i t := by
  obtain ⟨i,no⟩ := omitOne
  obtain ⟨p,h,dvd,w⟩ := L.missing i
  have ok := legalRegular h dvd
  refine ⟨_,_,ok,ok,?_⟩
  rintro _ ⟨j,u,rfl⟩ t
  have ne : j≠i := by rintro rfl;contradiction
  have lt := (L.inside j).2
  have d := scale (regularPeriod p) (w j ne)
  rw [tap L.cells ok true t _ lt,tap L.cells ok false t _ lt]
  change regular p (t+(L.n-L.site j))=regular p (t+L.site j)
  have eq := d (t+(L.n-L.site j))
  rw [show t+(L.n-L.site j)+2*L.site j=t+L.site j+L.n by omega,ok.cyc] at eq
  exact eq.symm

theorem irreducible (L : Layout k) (pos : 0<k) (keep : Fin k → Prop) :
    solves L.n (roster L keep) ↔ ∀ i, keep i := by
  classical
  constructor
  · rintro ⟨f,good⟩ i
    apply Classical.byContradiction
    intro no
    obtain ⟨x,y,h,v,k⟩ := anyOmission L keep ⟨i,no⟩
    have eq : view L.n (roster L keep) x true=view L.n (roster L keep) y false :=
      funext fun j => funext fun t => k _ j.property _
    exact (by decide : true≠false) ((good x true h).symm.trans
      ((congrArg f eq).trans (good y false v)))
  intro yes
  have e : keep=(fun _ => True) := funext fun i => propext ⟨fun _ => trivial,fun _ => yes i⟩
  rw [e]
  exact allWork L pos

theorem distinct (L : Layout k) (i j : Fin k) (same : L.site i=L.site j) : i=j := by
  by_cases eq : i=j
  · exact eq
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let keep := fun x => x≠i
  have full : roster L keep=roster L (fun _ => True) := by
    funext x
    apply propext
    constructor
    · rintro ⟨a,_,v⟩
      exact ⟨a,trivial,v⟩
    rintro ⟨a,_,rfl⟩
    by_cases t : a=i
    · subst a;exact ⟨j,Ne.symm eq,same.symm⟩
    exact ⟨a,t,rfl⟩
  have impossible := (irreducible L pos keep).mp (by rw [full];exact allWork L pos) i
  exact False.elim (impossible rfl)

def twin : Layout 2 where
  n := 12
  cells := by decide
  site i := if i.val=0 then 2 else 3
  inside i := by split <;> decide
  span p c _ d := by
    have k : p∣c*(3-2) := d 0 1
    simpa using k
  missing i := by
    by_cases e : i.val=0
    · refine ⟨3,by decide,by decide,?_⟩
      intro j ne
      have k : j.val≠0 := fun x => ne (Fin.ext (by omega))
      rw [if_neg k];decide
    refine ⟨4,by decide,by decide,?_⟩
    intro j ne
    have u : j.val=0 := by
      by_cases q : j.val=0
      · exact q
      exact False.elim (ne (Fin.ext (by omega)))
    rw [if_pos u];decide

-- The small triple 6,10,15 in 60: differences 4 and 5 already
-- force a common period to divide 2. Erasing one leaves a train
-- of spacing 5,3 or 4 compatible with both directions.
def triSite (i : Fin 3) := if i.val=0 then 6 else if i.val=1 then 10 else 15
def triad : Layout 3 where
  n := 60
  cells := by decide
  site := triSite
  inside i := by unfold triSite;split <;> first | decide | (split <;> decide)
  span p c _ d := by
    have x : p∣c*4 := d 0 1
    have y : p∣c*5 := d 1 2
    have t := Nat.dvd_sub y x
    rw [←Nat.mul_sub,show (5:Nat)-4=1 by decide,Nat.mul_one] at t
    exact t
  missing i := by
    have casesI : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
    rcases casesI with e|e|e
    · refine ⟨5,by decide,by decide,?_⟩
      intro j ne
      have k : j.val≠0 := fun x => ne (Fin.ext (by omega))
      unfold triSite
      rw [if_neg k];split <;> decide
    · refine ⟨3,by decide,by decide,?_⟩
      intro j ne
      have k : j.val≠1 := fun x => ne (Fin.ext (by omega))
      unfold triSite
      rw [if_neg k];split <;> decide
    refine ⟨4,by decide,by decide,?_⟩
    intro j ne
    have k : j.val≠2 := fun x => ne (Fin.ext (by omega))
    unfold triSite
    split
    · decide
    rw [if_pos (by omega : j.val=1)];decide

theorem threeWay (keep : Fin 3 → Prop) :
    solves 60 (roster triad keep) ↔ ∀ i, keep i := irreducible triad (by decide) keep

end Arrow.Higher
