import JointTail
namespace Drain.Rate
open Endo Endo.Robust Endo.Deploy Endo.Change Queue

def fees : Params := ⟨0,1,1,4,by decide⟩
def arena : Arena Nat Unit Unit where
  G := {
    root := 0
    edge := fun g j => j=g+1
    cap := fees.rule.cap
    aging := fun _ {_ _} h => fees.rule.mono (Nat.le_refl _) h
    carries := by
      intro g j h m;subst j
      exact fees.rule.mono (Nat.le_succ _) (Nat.le_refl _) }
  apply v _ _ := v+1
  allowed := by intros;rfl
def port (_v : Nat) : Plant Bool Bool :=
  ⟨fun _ _ => ⟨fun b x => x=b,fun _ => ⟨_,rfl⟩⟩,
   fun _ _ => ⟨fun a y => y=a,fun _ => ⟨_,rfl⟩⟩,fun _ _ => True,fun _ _ => True⟩

-- r*g is a cumulative allowance for misses that leave NO external
-- obligation, not a claim about any work-conserving queue discipline.
def jobs (r : Nat) (tag : Bool) : Family Nat Bool (Work Bool) where
  spawn _ g m z w := ∃ i n,n≤m-r*g ∧ z=(tag && i) ∧ w.load=load i n
  live := fun _ g m => ⟨_,⟨load false 0⟩,false,0,Nat.zero_le _,rfl,rfl⟩
  nest := by
    rintro v g m n l z w ⟨i,j,k,a,b⟩
    exact ⟨i,j,by omega,a,b⟩
def dates (g : Nat) := 4*(g+1)
def service (r : Nat) (tag : Bool) (D H : Nat) (T : Nat → Nat) :=
  survives arena port id 0 H T 3 (tailJob lanes (jobs r tag) D)
theorem barrierTest (n k) : blocked arena.G 3 n k ↔ n≤k := by
  change barrier fees.rule 3 n k ↔ _
  rw [fees.test (by decide : 0<fees.net 3)]
  simp [Params.indexAt,Params.net,fees]
theorem expand (r tag D H T) :
    service r tag D H T ↔ ∃ W k,region arena port id 0 H T 3 W k ∧
      ∀ z,fits lanes (portfolio 0 H 3 (jobs r tag) W k z) D := by
  rw [service,Queue.joint _ _ _ _ _ _ _ _ _ _ (by decide) _ (by decide)]
  · simp only [checkCells (L:=lanes) (by decide)]
  intro v g m n _
  simp [duty,port]

theorem exactRate (r tag D H T) :
    service r tag D H T ↔ (∀ g,4*(g+1)≤T g) ∧ 3≤r ∧ 3≤D ∧
        (tag=true ∨ 6≤D+H) := by
  rw [expand]
  constructor
  · rintro ⟨W,k,⟨b,v⟩,q⟩
    have a (g) : W g g := by
      induction g with
      | zero => exact b
      | succ g ih =>
        obtain ⟨_,u⟩ := (v _ _ ih).2.2.2;exact u ()
    have n (g) := (barrierTest _ _).mp (v _ _ (a g)).1
    have raw (g l) (u : l≤3*(g+1)-r*g) (i) :
        portfolio 0 H 3 (jobs r tag) W k (tag && i) ⟨load i l,H⟩ := by
      have := n g
      exact ⟨g,g,a g,⟨i,l,by omega,rfl,rfl⟩,by simp⟩
    have bound (g) : 3*(g+1)-r*g≤D := by
      obtain ⟨p,y,h⟩ := q (tag && false)
      apply (oneLane _ H D false).mp
      exact ⟨p,y,by rintro _ rfl;exact h _ (raw g _ (Nat.le_refl _) false)⟩
    have start : 3≤D := by simpa using bound 0
    refine ⟨?_,?_,start,?_⟩
    · intro g;have := n g;have := (v _ _ (a g)).2.1;omega
    · by_cases z : 3≤r
      · exact z
      have := Nat.mul_le_mul_right D (show r≤2 by omega)
      have := bound D;omega
    cases tag
    · right
      apply (show fits lanes (paired 3 H) D → 6≤D+H from fun l => ((price 3 H D).mp l).2)
      obtain ⟨p,y,h⟩ := q false
      refine ⟨p,y,?_⟩
      rintro _ ⟨i,rfl⟩;exact h _ (raw 0 3 (by simp) i)
    exact .inl rfl
  rintro ⟨dt,cap,room,info⟩
  refine ⟨fun g v => v=g,fun g _ => g,⟨rfl,?_⟩,?_⟩
  · intro g v h;change v=g at h;subst v
    exact ⟨(barrierTest _ _).mpr (Nat.le_refl _),by change g+1+3*(g+1)≤T g;have := dt g;omega,
      ⟨trivial,trivial,by simp,fun _ _ x _ y => Eq.trans y x⟩,(),fun _ => rfl⟩
  intro z
  have make : ∃ p : Word Bool,p.length≤D ∧
      ∀ i,(tag && i)=z → serves lanes p (load i 3) H := by
    rcases info with l|l
    · subst tag
      obtain ⟨p,u,q⟩ := (oneLane 3 H D z).mpr room
      exact ⟨p,u,fun i h => by simp at h;subst i;exact q _ rfl⟩
    obtain ⟨p,u,q⟩ := (price 3 H D).mpr ⟨room,l⟩
    exact ⟨p,u,fun i _ => q _ ⟨i,rfl⟩⟩
  obtain ⟨p,t,w⟩ := make
  refine ⟨p,t,?_⟩
  rintro ⟨f,b⟩ ⟨g,v,_,⟨i,n,y,l,e⟩,u⟩
  obtain ⟨x,a,m,d,j⟩ := w i l.symm
  have lim : n≤3 := by
    have := Nat.mul_le_mul_right g cap
    change n≤3*(g+1)-r*g at y;omega
  change f=load i n at e
  change b=H-0*_ at u
  simp at u
  subst b f
  refine ⟨x,a,m,d,?_⟩
  intro q h
  have := j q h
  change load i n q≤_
  by_cases e : q=i <;> simp [load,e] at this ⊢ <;> omega
end Drain.Rate
