import WitnessCut
namespace FaultCuts
open Mobile Turnover WitnessCut

-- Availability omissions and accumulated loss of trustworthy memory
-- are not the same. A name surviving a loss window must never have
-- lost the relevant fact throughout that window.
structure Risk where
  fixed : Nat
  mobile : Nat
  spans : List Nat
  positive : ∀ j, j∈spans → 0<j

def loss (r : Risk) := budget r.fixed r.mobile r.spans
def admissible (r : Risk) (v : View) :=
  slots v=r.spans ∧ plausible r.fixed r.mobile v
def reliable (base : Row) (v : View) : Panel Nat :=
  fun i => i∈base ∧ i∉allNames v
def electorate (active : Row) (missing : Nat) (s : Panel Nat) :=
  (∀ i, s i → i∈active) ∧
  ∃ l : Row, l.length≤missing ∧ ∀ i, i∈active → i∉l → s i

def remaining (base : Row) (m n : Nat) (r : Risk) :=
  ∀ l k : Row, l.length≤m → k.length≤n →
    ∀ v, admissible r v →
    ∃ i, i∈base ∧ i∉l ∧ i∉k ∧ i∉allNames v

theorem limit (r : Risk) (v : View) (h : admissible r v) :
    size (allNames v) ≤ loss r := by
  have b := upper _ _ _ h.2
  rw [h.1] at b;exact b

theorem remainingIff (base : Row) (m n : Nat) (r : Risk) :
    remaining base m n r ↔ m+n+loss r<size base := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge;intro small
    let a := ids base
    let l := a.take m
    let k := (a.drop m).take n
    let names := (a.drop m).drop n
    have l1 : l.length≤m := by simp [l];omega
    have k1 : k.length≤n := by simp [k];omega
    have sz : names.length ≤ loss r := by
      change a.length≤_ at small
      simp only [names,List.length_drop];omega
    obtain ⟨v,s,f,ok⟩ := fill _ _ _ names r.positive sz
    obtain ⟨i,t,u,w,y⟩ := h l k l1 k1 v ⟨s,ok⟩
    have incl : i∈(l++(k++names)) := by
      unfold l k names
      rw [List.take_append_drop,List.take_append_drop]
      exact (member i base).mpr t
    rw [List.mem_append,List.mem_append,←f] at incl
    exact y ((incl.resolve_left u).resolve_left w)
  intro high l k a b v ok
  apply Classical.byContradiction;intro none
  have incl : base ⊆ (l++k++ids (allNames v)) := by
    intro i h
    rw [List.mem_append,List.mem_append,member]
    by_cases u : i∈l
    · exact Or.inl (Or.inl u)
    by_cases w : i∈k
    · exact Or.inl (Or.inr w)
    exact Or.inr (Classical.byContradiction (fun q => none ⟨i,h,u,w,q⟩))
  have low := sizeBound _ _ incl
  have e := limit r v ok
  rw [List.length_append,List.length_append] at low
  unfold size at low high e;omega

def voters (active leave : Row) : Panel Nat :=
  fun i => i∈active ∧ i∉leave
theorem available (a l : Row) (k : Nat) (ok : l.length≤k) :
    electorate a k (voters a l) :=
  ⟨fun _ t => t.1, l,ok,fun _ h v => ⟨h,v⟩⟩

theorem singleCut (a d : Row) (m : Nat) (r : Risk) (sub : d ⊆ a) :
    (∀ s, electorate a m s → ∀ v, admissible r v → hit s (reliable d v)) ↔
      m+loss r<size d := by
  have e := remainingIff d m 0 r
  rw [Nat.add_zero] at e
  rw [←e]
  constructor
  · intro yes l k lm kn v ok
    obtain ⟨i,u,e,y⟩ := yes _ (available a l m lm) v ok
    have empty : k=[] := by simpa using kn
    exact ⟨i,e,u.2,by simp [empty],y⟩
  rintro yes s ⟨_,l,lm,h⟩ v ok
  obtain ⟨i,t,u,_,w⟩ := yes l [] lm (by simp) v ok
  exact ⟨i,h i (sub t) u,t,w⟩

theorem doubleCut (a c d : Row) (m n : Nat) (r : Risk)
    (left : d ⊆ a) (right : d ⊆ c) :
    (∀ s t, electorate a m s → electorate c n t →
      ∀ v, admissible r v → shared s t (reliable d v)) ↔
      m+n+loss r<size d := by
  rw [←remainingIff]
  constructor
  · intro yes l k lm kn v ok
    obtain ⟨i,u,w,e,y⟩ := yes _ _ (available a l m lm) (available c k n kn) v ok
    exact ⟨i,e,u.2,w.2,y⟩
  rintro yes s t ⟨_,l,lm,h⟩ ⟨_,k,kn,g⟩ v ok
  obtain ⟨i,p,u,w,q⟩ := yes l k lm kn v ok
  exact ⟨i,h i (left p) u,g i (right p) w,p,q⟩

def oneWindow (b f w : Nat) (pos : 0<w) : Risk :=
  ⟨b,f,[w],by simp [pos]⟩

theorem stable (b f w : Nat) (pos : 0<w) :
    loss (oneWindow b f w pos)=b+w*f := by simp [loss,oneWindow,budget]

theorem totalReset (a c : Row) (m n : Nat) (r : Risk) :
    ¬(∀ s t, electorate a m s → electorate c n t →
      ∀ v, admissible r v → shared s t (reliable [] v)) := by
  rw [doubleCut a c [] m n r (by simp) (by simp)]
  simp [size,ids]
end FaultCuts
