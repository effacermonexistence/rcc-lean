import Tight
namespace Drain.Queue
open Endo Endo.Robust Endo.Deploy
variable {I V X A U E Z : Type} [DecidableEq I]
structure Work (I : Type) where
  load : I → Nat
def tailJob (L : List I) (F : Family V Z (Work I)) (D : Nat) :
    Tail V Z (Work I) (Word I) where
  spawn := F.spawn
  live := F.live
  nest := F.nest
  good p w b := p.length≤D ∧ serves L p w.load b
  mono := by
    rintro p w a b l ⟨t,u,v,z,i,h⟩
    exact ⟨t,u,v,z,Nat.le_trans i l,h⟩

variable (B : Arena V U E) (J : V → Plant X A) (r : X → A) (c H : Nat)
  (T : Nat → Nat) (d : Nat) (L : List I) (F : Family V Z (Work I)) (D : Nat)
def portfolio (W : Nat → V → Prop) (k : Nat → V → Nat) (z : Z) (w : Job I) :=
  ∃ g v,W g v ∧ F.spawn v g (d*(k g v+1)) z ⟨w.demand⟩ ∧
    w.reserve=H-c*(d*(k g v+1))
theorem joint [Nonempty E] (pos : 0<d)
    (weak : ∀ v,down (duty (J v) r c H)) (nd : L.Nodup) :
    survives B J r c H T d (tailJob L F D) ↔
    ∃ W k,region B J r c H T d W k ∧
    ∀ z,cells L (portfolio c H d F W k z) D := by
  rw [splice _ _ _ _ _ _ _ _ pos weak]
  apply exists_congr;intro W
  apply exists_congr;intro k
  apply and_congr_right;intro _
  apply forall_congr';intro z
  rw [←checkCells nd]
  constructor
  · rintro ⟨p,a⟩
    by_cases e : ∃ w,portfolio c H d F W k z w
    · obtain ⟨w,u⟩ := e
      refine ⟨p,(a ⟨w.demand⟩ w.reserve u).1,?_⟩
      exact fun j b => (a ⟨j.demand⟩ j.reserve b).2
    exact ⟨[],Nat.zero_le _,fun j h => False.elim (e ⟨j,h⟩)⟩
  rintro ⟨p,l,b⟩
  refine ⟨p,?_⟩
  rintro ⟨w⟩ a t
  exact ⟨l,b ⟨w,a⟩ t⟩

-- Both possible hidden loads have the full current work in one lane.
def load (i : Bool) (n : Nat) : Bool → Nat := fun j => if j=i then n else 0
abbrev lanes := [false,true]
def paired (n h : Nat) (w : Job Bool) := ∃ i,w=⟨load i n,h⟩
theorem price (n h t : Nat) :
    fits lanes (paired n h) t ↔ n≤t ∧ 2*n≤t+h := by
  let f := fun _ : Bool => n-h
  have s : floorAt lanes (paired n h) f := by
    constructor
    · rintro i _ _ ⟨j,rfl⟩
      simp only [mandatory,load,f];split <;> omega
    exact fun i _ => .inr ⟨_,⟨i,rfl⟩,by simp [mandatory,load,f]⟩
  rw [frontier (by decide) s]
  simp only [total,lanes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,f]
  constructor
  · rintro ⟨_,w⟩
    have := w false (by simp) _ ⟨false,rfl⟩
    simp [load] at this;omega
  rintro ⟨m,k⟩
  refine ⟨by omega,?_⟩
  rintro i _ _ ⟨j,rfl⟩;simp only [load];split <;> omega

theorem oneLane (n h t : Nat) (i : Bool) :
    fits lanes (fun w => w=⟨load i n,h⟩) t ↔ n≤t := by
  constructor
  · rintro ⟨p,a,k⟩
    obtain ⟨u,v,rfl,_,x⟩ := k _ rfl
    have e : i∈lanes := by cases i <;> simp [lanes]
    have g := x i e
    have y := coordinate e (solo u)
    have q := charged lanes (by decide) u
    simp only [load,if_pos] at g
    rw [List.length_append] at a;omega
  intro l
  refine ⟨List.replicate n (some i),by simpa,?_⟩
  rintro _ rfl
  refine ⟨_,[],by rw [List.append_nil],by simp [shared,List.count_replicate],?_⟩
  intro j _
  by_cases u : j=i
  · subst j;simp [load,solo]
  simp [load,u]
end Drain.Queue
