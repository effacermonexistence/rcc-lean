import Pulses
namespace CommonDeadline
open Drain.Queue Drain.Code Reveal.Tree
variable {W O : Type}
abbrev Signal (W O : Type) := Nat → W → O
abbrev Plan (O : Type) := Nat → O → Option Bool
def later {T : Type} (f : Nat → T) := fun i => f (i+1)
def recall (z : Signal W O) :=
  ∀ (x y : W) (i j : Nat), i≤j → z j x=z j y → z i x=z i y
def run (z : Signal W O) (a : Plan O) (x : W) : Nat → Word Bool
  | 0 => []
  | n+1 => a 0 (z 0 x)::run (later z) (later a) x n

-- At each epoch one hidden lane is active. The load may itself be hidden.
def Safe (lane : W → Bool) (B : W → Nat) (z : Signal W O) (n H : Nat) :=
  ∃ a,∀ x,useful (run z a x n) (B x) H (lane x)
def Cuts (lane : W → Bool) (B : W → Nat) (z : Signal W O) (n H : Nat) :=
  (∀ x,B x≤n) ∧
  ∀ x y,lane x≠lane y → ∀ i,i<n → z i x=z i y →
    B x+B y+(i+1-H)≤2*n

theorem len (z : Signal W O) (a : Plan O) (x n) : (run z a x n).length=n := by
  induction n generalizing z a with
  | zero => rfl
  | succ n ih => rw [run,List.length_cons,ih]

theorem sameHead (z : Signal W O) (a : Plan O) (x y : W) (n i : Nat)
    (k : i≤n) (obs : ∀ j,j<i → z j x=z j y) :
    ∃ u v t,run z a x n=u++v ∧ run z a y n=u++t ∧ u.length=i ∧
      v.length+i=n ∧ t.length+i=n := by
  induction i generalizing n z a with
  | zero => exact ⟨[],_,_,rfl,rfl,rfl,len ..,len ..⟩
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨u,v,t,l,r,e,b,c⟩ := ih (later z) (later a) n (by omega)
        (fun j h => obs (j+1) (by omega))
      exact ⟨a 0 (z 0 y)::u,v,t,by rw [run,l,obs 0 (by omega)];rfl,
        by rw [run,r];rfl,by rw [List.length_cons,e],by omega,by omega⟩

theorem necessary (lane : W → Bool) (B : W → Nat) (z : Signal W O)
    (n H) (mem : recall z) (s : Safe lane B z n H) : Cuts lane B z n H := by
  obtain ⟨a,g⟩ := s
  constructor
  · intro x
    have t := lower (L:=[lane x]) (n:=B x) (p:=run z a x n) (h:=H)
      (by simp) (by intro j e;rw [show j=lane x by simpa using e];exact g x) (by simp)
    rw [len,Drain.Code.duration] at t; simp at t;omega
  intro x y d i h e
  obtain ⟨u,v,t,l,r,f,b,c⟩ := sameHead z a x y n (i+1) h
    (fun j j' => mem x y j i (by omega) e)
  have m := g x
  have k := g y
  rw [l] at m;rw [r] at k
  have m' := Five.limitLane u v _ _ _ m
  have k' := Five.limitLane u t _ _ _ k
  have p := charged [lane x,lane y] (by simp [d]) u
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at p
  omega

def due (lane : W → Bool) (B : W → Nat) (z : Signal W O) (n : Nat) (o : O) :=
  ∃ x,z 0 x=o ∧ lane x=true ∧ B x=n+1

theorem sufficient (lane : W → Bool) (B : W → Nat) (z : Signal W O) (n H)
    (mem : recall z) (s : Cuts lane B z n H) : Safe lane B z n H := by
  classical
  induction n generalizing B z H with
  | zero =>
    exact ⟨fun _ _ => none,fun x => ⟨[],[],rfl,Nat.zero_le _,s.1 x⟩⟩
  | succ n ih =>
    have r : recall (later z) := fun x y i j l => mem x y _ _ (Nat.succ_le_succ l)
    cases H with
    | succ H =>
      have cuts : Cuts lane (fun x => B x-1) (later z) n H := by
        refine ⟨fun x => by have := s.1 x;dsimp only;omega,?_⟩
        intro x y ne i h e
        have m := s.2 x y ne (i+1) (by omega) e
        have a := s.1 x;have b := s.1 y
        dsimp only;omega
      obtain ⟨p,g⟩ := ih _ _ _ r cuts
      let a : Plan O := fun i => match i with | 0 => fun _ => none | j+1 => p j
      refine ⟨a,fun x => ?_⟩
      rw [run]
      exact (boost _ _ _ _).mpr (g x)
    | zero =>
      let f := fun o => decide (due lane B z n o)
      have noMiss (x) (full : B x=n+1) : lane x=f (z 0 x) := by
        by_cases tr : lane x=true
        · have d : due lane B z n (z 0 x) := ⟨x,rfl,tr,full⟩
          simp [f,d,tr]
        have d : ¬due lane B z n (z 0 x) := by
          rintro ⟨y,e,k,v⟩
          have h := s.2 x y (by rw [k];exact tr) 0 (by omega) e.symm
          omega
        simp [f,d,tr]
      let C := fun x => if lane x=f (z 0 x) then B x-1 else B x
      have point (x) : C x≤n := by
        have b := s.1 x
        by_cases e : lane x=f (z 0 x)
        · rw [show C x=B x-1 from if_pos e];omega
        have v : B x≠n+1 := fun l => e (noMiss x l)
        rw [show C x=B x from if_neg e];omega
      have cuts : Cuts lane C (later z) n 0 := by
        refine ⟨point,?_⟩
        intro x y ne i h e
        have k := s.2 x y ne (i+1) (by omega) e
        have eq := mem x y 0 (i+1) (by omega) e
        have disj : lane x=f (z 0 x) ∨ lane y=f (z 0 x) := by
          have lemma2 : ∀ a b c : Bool, a≠b → a=c ∨ b=c := by decide
          exact lemma2 _ _ _ ne
        have m := s.1 x;have j := s.1 y
        have vx : C x≤B x := by unfold C;split <;> omega
        have vy : C y≤B y := by unfold C;split <;> omega
        have px := point x; have py := point y
        simp only [Nat.sub_zero] at k ⊢
        rcases disj with u|u
        · have kx : C x=B x-1 := if_pos u
          omega
        rw [eq] at u
        have ky : C y=B y-1 := if_pos u
        omega
      obtain ⟨p,g⟩ := ih _ _ _ r cuts
      let a : Plan O := fun i => match i with | 0 => fun o => some (f o) | j+1 => p j
      refine ⟨a,fun x => ?_⟩
      rw [run];exact (soloPulse (lane x) (f (z 0 x)) _ _ _).mpr (g x)

theorem pairIff (lane : W → Bool) (B : W → Nat) (z : Signal W O) (n H)
    (mem : recall z) : Safe lane B z n H ↔ Cuts lane B z n H :=
  ⟨necessary _ _ _ _ _ mem,sufficient _ _ _ _ _ mem⟩
end CommonDeadline
