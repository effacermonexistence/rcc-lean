import RelayChain
namespace Mutable.Chain
open Rotation Window Endo.Example

variable (lag : Nat → Nat) (seed : List Nat) (R : Writer)
-- A new site may be commissioned at its own index. Once retired,
-- an older site cannot be commissioned again. No lookahead in a request.
def retires := ∀ g p,Carries seed R g p → ∀ q i,i ∈ R g p q → i=g+1 ∨ i ∈ p
def within (budget : Nat → Nat) := ∀ g p,Carries seed R g p → p.length≤budget g
def need (g i : Nat) := i≤g ∧ ∃ h,g≤h ∧ h≤i+lag h
def cutoff (g j : Nat) := ∃ h,g≤h ∧ h-lag h=j
theorem minCut (g) :
    ∃ j,cutoff lag g j ∧ ∀ i,cutoff lag g i → j≤i := by
  have pick (k) (a : cutoff lag g k) : ∃ j,cutoff lag g j ∧ ∀ i,cutoff lag g i → j≤i := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases l : ∃ i,i<k ∧ cutoff lag g i
      · obtain ⟨i,h,e⟩ := l;exact ih i h e
      exact ⟨k,a,fun i v => Nat.le_of_not_lt (fun h => l ⟨i,h,v⟩)⟩
  exact pick _ ⟨g,Nat.le_refl _,rfl⟩

noncomputable def first (g) := (minCut lag g).choose
noncomputable def span (g) := g-first lag g
noncomputable def live (g) := rolling (span lag) g

theorem earlier (g h) (a : g≤h) : first lag g≤h-lag h :=
  (minCut lag g).choose_spec.2 _ ⟨h,a,rfl⟩
theorem normal (g i) : need lag g i ↔ first lag g≤i ∧ i≤g := by
  constructor
  · rintro ⟨u,h,k,b⟩;have := earlier lag g h k;omega
  rintro ⟨u,v⟩
  have a : cutoff lag g (first lag g) := (minCut lag g).choose_spec.1
  obtain ⟨h,k,j⟩ := a
  exact ⟨v,h,k,by omega⟩

theorem membership (g i) : i ∈ live lag g ↔ need lag g i := by
  have := earlier lag g g (Nat.le_refl _)
  rw [live,coveredAt,normal,span]
  omega

theorem size (g) : (live lag g).length=span lag g+1 := by
  unfold live rolling depth span
  simp [Nat.min_eq_right (Nat.sub_le _ _)]

-- Any reachable state has a continuation to every later score index.
theorem forward {g p} (k : Carries seed R g p) {i} (a : i≤g) (n : i ∉ p)
    (r : retires seed R) {h} (z : g≤h) : ∃ w,Carries seed R h w ∧ i ∉ w := by
  induction z with
  | refl => exact ⟨p,k,n⟩
  | @step t l ih =>
    change g≤t at l
    obtain ⟨w,f,b⟩ := ih
    let q : Request := (0,false,0)
    refine ⟨_,.put f q,?_⟩
    intro d
    exact (r _ _ f q i d).elim (fun eq => by omega) b

theorem retention {T} (z : succeeds lag seed R T) (r : retires seed R)
    {g p} (k : Carries seed R g p) {i} (a : need lag g i) : i ∈ p := by
  obtain ⟨u,h,l,b⟩ := a
  apply Classical.byContradiction
  intro n
  obtain ⟨w,f,d⟩ := forward seed R k u n r l
  have v := ((liveIff _ _ _ _).mp z).2 _ _ f (h-i)
  rw [show owner lag h (h-i)=i by unfold owner;omega] at v
  exact d v

theorem necessary {T} (z : succeeds lag seed R T) (r : retires seed R)
    {g p} (k : Carries seed R g p) : span lag g+1≤p.length := by
  apply Nat.le_of_not_lt
  intro low
  obtain ⟨i,b⟩ := Drift.spare (d:=span lag g) (l:=p.map (fun j => g-j))
      (by rw [List.length_map];omega)
  have := earlier lag g g (Nat.le_refl _)
  have e := i.isLt
  unfold span at e
  have u : need lag g (g-i.val) := (normal lag _ _).mpr (by omega)
  exact b (List.mem_map.mpr ⟨_,retention lag seed R z r k u,by omega⟩)

def write (S : Supply) : Writer := fun g _ _ => S (g+1)
theorem output (S : Supply) {g p} (h : Carries (S 0) (write S) g p) : p=S g := by
  cases h <;> rfl

theorem attains :
    succeeds lag (live lag 0) (write (live lag)) dates ∧
    retires (live lag 0) (write (live lag)) := by
  constructor
  · apply (liveIff _ _ _ _).mpr
    refine ⟨fun _ => Nat.le_refl _,?_⟩
    intro g p t q
    rw [output _ t,membership]
    exact ⟨by unfold owner;omega,g,Nat.le_refl _,by unfold owner;omega⟩
  intro g p t q i a
  rw [output _ t,membership]
  obtain ⟨k,h,l,b⟩ := (membership lag (g+1) i).mp a
  by_cases m : i=g+1
  · exact .inl m
  exact .inr ⟨by omega,h,by omega,b⟩

theorem exactBudget (R₀ T : Nat → Nat) :
    (∃ s W,succeeds lag s W T ∧ retires s W ∧ within s W R₀) ↔
    (∀ g,4*(g+1)≤T g) ∧ ∀ g,span lag g+1≤R₀ g := by
  constructor
  · rintro ⟨s,W,a,b,u⟩
    refine ⟨((liveIff _ _ _ _).mp a).1,?_⟩
    intro g
    obtain ⟨p,k⟩ := anyStage s W g
    exact Nat.le_trans (necessary _ _ _ a b k) (u _ _ k)
  rintro ⟨t,k⟩
  obtain ⟨a,r⟩ := attains lag
  refine ⟨_,_,(liveIff _ _ _ _).mpr ⟨t,((liveIff _ _ _ _).mp a).2⟩,r,?_⟩
  intro g p l
  rw [output _ l,size];exact k g
end Mutable.Chain
