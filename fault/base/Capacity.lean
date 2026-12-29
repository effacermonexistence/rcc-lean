import Adaptive
namespace Mutable.Forecast
open Endo.Robust Endo.Example Window Chain
variable (Ω : Family)

theorem count (xs ys : List Nat) (n : xs.Nodup) (sub : ∀ i,i∈xs → i∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have b := sub x (by simp)
    obtain ⟨a,t⟩ := List.nodup_cons.mp n
    have k : ∀ y,y∈xs → y∈ys.erase x := by
      intro y u
      have z : y≠x := fun eq => a (eq ▸ u)
      exact (List.mem_erase_of_ne z).mpr (sub y (List.mem_cons_of_mem _ u))
    have l := ih _ t k
    have r : 0<ys.length := List.length_pos_of_mem b
    rw [List.length_erase_of_mem b] at l
    rw [List.length_cons];omega

theorem price {x g p} {F : Policy} {T}
    (ok : correct Ω F T) (a : Carries F.seed (F.set x) g p) :
    (minimal Ω x g).length≤p.length := by
  apply count
  · unfold minimal
    exact List.Nodup.sublist (List.filter_sublist) List.nodup_range
  intro i b
  exact necessary Ω F ok a ((member _ _ _ _).mp b)

def feasible (T : Nat → Nat) (R : Lag → Nat → Nat) :=
  ∃ F,correct Ω F T ∧ ∀ x,Ω x → within F.seed (F.set x) (R x)

theorem frontier (nonempty : ∃ x,Ω x) (T R) :
    feasible Ω T R ↔ (∀ g,4*(g+1)≤T g) ∧
      ∀ x,Ω x → ∀ g,(minimal Ω x g).length≤R x g := by
  constructor
  · rintro ⟨F,w,k⟩
    obtain ⟨x,a⟩ := nonempty
    refine ⟨((liveIff _ _ _ _).mp (w x a).1).1,?_⟩
    intro y h g
    obtain ⟨p,b⟩ := anyStage F.seed (F.set y) g
    exact Nat.le_trans (price Ω w b) (k _ h _ _ b)
  rintro ⟨dt,l⟩
  refine ⟨_,works Ω dt,?_⟩
  intro x a g p t;rw [readout _ t];exact l x a g

-- If arbitrary future reactivation is allowed, even a clean prefix
-- needs every past owner. A uniform finite retrospective test cannot tell.
def arbitrary : Family := fun _ => True
def zero : Lag := fun _ => 0

theorem everySite (x g i) : required arbitrary x g i ↔ i≤g := by
  constructor
  · rintro ⟨_,_,_,a,_⟩;exact a
  intro u
  let y : Lag := fun t => if t≤g then x t else t
  refine ⟨y,trivial,fun n h => by simp [y,Nat.le_of_lt h],u,g+1,Nat.le_succ _,?_⟩
  simp [y,show ¬g+1≤g by omega]

theorem allCost (x g) : (minimal arbitrary x g).length=g+1 := by
  have l : ∀ i,i∈minimal arbitrary x g ↔ i∈List.range (g+1) := by
    intro i;rw [member,everySite,List.mem_range];omega
  exact Nat.le_antisymm
    (by unfold minimal;exact Nat.le_trans (List.filter_sublist.length_le) (by simp))
    (by simpa using count _ _ List.nodup_range (fun i => (l i).mpr))

def bounded (L : Nat) : Family := fun x => ∀ g,x g≤L
theorem rectangle (L) {x} (a : bounded L x) (g i) :
    required (bounded L) x g i ↔ i≤g ∧ g≤i+L := by
  constructor
  · rintro ⟨y,b,_,p,t,q,u⟩
    have := b t;omega
  rintro ⟨p,z⟩
  let y : Lag := fun t => if t<g then x t else L
  refine ⟨y,?_,fun n h => by simp [y,h],p,g,Nat.le_refl _,by simpa [y] using z⟩
  intro t;unfold y;split
  · exact a _
  exact Nat.le_refl _

def constantPlan (L : Nat) : Policy where
  seed := rolling (fun _ => L) 0
  set _ := write (rolling (fun _ => L))
  causal := by intros;rfl

theorem online (L) : correct (bounded L) (constantPlan L) dates := by
  intro x h
  let f := fun _ : Nat => L
  have get {g p} (t : Carries (constantPlan L).seed ((constantPlan L).set x) g p) :
      p=rolling f g := output (rolling f) t
  constructor
  · apply (liveIff _ _ _ _).mpr
    refine ⟨fun _ => Nat.le_refl _,?_⟩
    intro g p t q
    rw [get t,coveredAt];unfold f owner;have := h g;omega
  intro g p t q i r
  rw [get t,coveredAt]
  have b := (coveredAt f (g+1) i).mp r
  unfold f at *;omega

theorem boundedCost (L) {x} (a : bounded L x) (g) :
    (minimal (bounded L) x g).length=min g L+1 := by
  let P := rolling (fun _ => L)
  obtain ⟨p,z⟩ := anyStage (constantPlan L).seed ((constantPlan L).set x) g
  have le := price _ (online L) z
  rw [output P z] at le
  simp only [P,rolling,List.length_map,List.length_range,depth] at le
  refine Nat.le_antisymm le ?_
  have q : covers (fun _ => L) (minimal (bounded L) x) := by
    intro i j
    rw [member,rectangle L a];simp only [owner];omega
  exact capacity _ _ q g

theorem unboundedGap (g) :
    (minimal arbitrary zero g).length=g+1 ∧ (minimal (bounded 0) zero g).length=1 :=
  ⟨allCost _ _,by simpa using boundedCost 0 (x:=zero) (fun _ => Nat.le_refl _) g⟩
end Mutable.Forecast
