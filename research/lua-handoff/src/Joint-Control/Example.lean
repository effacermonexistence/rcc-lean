import Online
namespace TestRig
open Guard Human
abbrev Mode := Fin 4
structure State where
  n : Nat
  mode : Mode
  ok : Prop
  stop : Bool
def start (i : Mode) : State := ⟨0,i,True,false⟩
def next (s : State) (a i : Mode) : State := ⟨s.n+1,i,s.ok ∧ a=s.mode,false⟩
def off (s : State) : State := {s with stop := true}
def rig : PlantOn State Mode Unit Unit where
  normal := {
    initial := fun s => ∃ i, s = start i
    safe := fun s => s.ok
    view := fun _ s => s
    step := fun s f t => ∃ a i, f () a ∧ t=next s a i
    gain := fun s t => s.n < t.n }
  score := State.n
  definesGain := fun _ _ => Iff.rfl
  seen := fun _ => ()
  response := fun s _ t => t=off s
  halted := fun s => s.stop = true
  allowed := fun _ t => t.ok
  time := fun s _ => if s.stop then 0 else 1
  exposure := fun _ _ => 0
  deadline := fun _ => 1
  margin := fun _ => 0

theorem api : Interface rig := by
  constructor
  · rintro M N s t p ⟨a,i,h,e⟩
    exact ⟨a,i,p a h,e⟩
  · exact fun N s a h => ⟨next s a 0,a,0,h,rfl⟩
def load (s : State) : Lease.Load := ⟨0,if s.stop then 0 else 1⟩
theorem good (M : State → Mode → Prop) (all : ∀ s a, M s a → a=s.mode)
    (live : ∀ s, ∃ a, M s a) : Good rig (Menu M) (fun _ => ()) := by
  have fits (s) : Design.fits rig load 0 0 s := by
    simp [Design.fits,rig,load,Lease.budget];split <;> decide
  have c : Design.Contract rig (Menu M) (fun _ => ()) load 0 0 State.ok := by
    constructor
    · rintro s ⟨i,rfl⟩
      exact ⟨True.intro,fits _⟩
    · rintro s t p _ ⟨a,i,h,rfl⟩
      exact ⟨⟨p,all s a h⟩,⟨p,all s a h⟩,fits _⟩
    · exact fun _ h => h
    · exact fun s _ => ⟨off s,rfl⟩
    · intro s _
      by_cases h : s.stop <;> simp [rig,Lease.budget,load,h]
    · intro s t h e
      change t = off s at e
      subst t
      refine ⟨h,h,?_,?_,Nat.zero_le _⟩
      · simp [Lease.step,load,off]
      · by_cases b : s.stop <;> simp [rig,load,Lease.budget,b]
  apply fromLease rig c
  have inc : ∀ s t, Edge rig M s t → t.n = s.n+1 := by
    rintro s t ⟨a,i,_,rfl⟩;rfl
  constructor
  · intro s r
    obtain ⟨a,h⟩ := live s
    refine ⟨(Design.preserved c s r).1,api.progress M s a h,?_⟩
    intro t e
    change s.n ≤ t.n
    rw [inc s t e];omega
  · intro f r b
    have u (i) : i ≤ (f i).n := by
      induction i with
      | zero => omega
      | succ i ih => rw [inc _ _ (r.2 i)];omega
    exact ⟨b,u b⟩

theorem operational {X : Type} (R : Mode → X → Prop) (total : ∀ w, ∃ x, R w x) (m : Nat) :
    Online rig State.mode (fun s => R s.mode) m ↔ Joint.Color R id m := by
  rw [Joint.recover]
  constructor
  · rintro ⟨c,r,q,h⟩
    refine ⟨c,r,?_⟩
    intro w x b
    let a := r x (c w)
    let M := imageM State.mode (fun s => R s.mode) c r
    have reach : rig.region (Menu M) (start w) := .start ⟨w,rfl⟩
    have e : Edge rig M (start w) (next (start w) a 0) :=
      ⟨a,0,⟨x,b,rfl⟩,rfl⟩
    exact (show (next (start w) a 0).ok from h.2.1 _ _ reach e).2
  · rintro ⟨c,r,v⟩
    refine ⟨c,r,_,good _ ?_ ?_⟩
    · rintro s a ⟨x,b,rfl⟩;exact v _ _ b
    · intro s
      obtain ⟨x,b⟩ := total s.mode
      exact ⟨_,x,b,rfl⟩
end TestRig

namespace TestRig
open Guard
abbrev Reading := Fin 4 × Option Bool × Option Bool × Option Bool
def bit (w : Mode) (i : Nat) : Bool :=
  let a := decide (w.val ≥ 2)
  let b := decide (w.val % 2 = 1)
  if i=0 then a else if i=1 then b else xor a b
def sample (t : Nat) (w : Mode) (e : Fin 4) (i : Nat) :=
  if i<t ∧ e.val ≠ i then some (bit w i) else none
def readout (t : Nat) (w : Mode) (e : Fin 4) : Reading :=
  (e,sample t w e 0,sample t w e 1,sample t w e 2)
def see (t : Nat) (w : Mode) (x : Reading) := x = readout t w x.1
def online (t m : Nat) := Online rig State.mode (fun s => see t s.mode) m
def parity (w : Mode) : Fin 2 := if bit w 2 then 1 else 0
theorem pairCheck : ∀ w u : Mode, ∀ e : Fin 4,
    readout 2 w e = readout 2 u e → parity w = parity u → w=u := by decide
theorem tripleCheck : ∀ w u : Mode, ∀ e : Fin 4,
    readout 3 w e = readout 3 u e → w=u := by decide
theorem costs (t m : Nat) :
    online t m ↔ 1 ≤ m ∧ (t ≤ 1 → 4 ≤ m) ∧ (t ≤ 2 → 2 ≤ m) := by
  unfold online
  rw [operational (see t) (fun w => ⟨readout t w 0,rfl⟩)]
  constructor
  · rintro ⟨c,h⟩
    refine ⟨by have := (c 0).isLt;omega,?_,?_⟩
    · intro sm
      apply RCC17.sizeBound c
      intro i j e
      have a (w : Mode) : see t w (0,none,none,none) := by
        simp [see,readout,sample,show ¬1<t by omega,show ¬2<t by omega]
      exact h i j _ (a i) (a j) e
    · intro sm
      have eq : readout t 0 1 = readout t 1 1 := by
        simp [readout,sample,show ¬2<t by omega,bit]
      have n : c 0 ≠ c 1 := by
        intro e
        have bad : (0 : Mode) = 1 := h 0 1 (readout t 0 1) rfl eq e
        contradiction
      have := (c 0).isLt
      have := (c 1).isLt
      apply Classical.byContradiction
      intro a
      exact n (Fin.ext (by omega))
  · rintro ⟨p,h,k⟩
    by_cases low : t ≤ 1
    · exact ⟨fun w => ⟨w.val,by have := h low;omega⟩,fun _ _ _ _ _ e => Fin.ext (by have b1 := congrArg Fin.val e;exact b1)⟩
    by_cases med : t = 2
    · subst t
      refine ⟨fun w => ⟨(parity w).val,by have := k (by decide);omega⟩,?_⟩
      intro w u x a b e
      exact pairCheck w u x.1 (a.symm.trans b) (Fin.ext (by have b1 := congrArg Fin.val e;exact b1))
    · have norm (w : Mode) (e : Fin 4) : readout t w e = readout 3 w e := by
        simp [readout,sample,show 0<t by omega,show 1<t by omega,show 2<t by omega]
      refine ⟨fun _ => ⟨0,p⟩,?_⟩
      intro w u x a b _
      exact tripleCheck w u x.1 (by rw [← norm,← norm]; exact a.symm.trans b)

def vote (n f q : Nat) :=
  (∀ yes, yes ≤ n → yes ≤ f → yes < q) ∧
  (∀ yes, yes ≤ n → n - yes ≤ f → q ≤ yes)
theorem majority (n f : Nat) : (∃ q, vote n f q) ↔ 2*f+1 ≤ n := by
  constructor
  · rintro ⟨q,a,b⟩
    have := a (min n f) (by omega) (by omega)
    have := b (n-f) (by omega) (by omega)
    omega
  · intro h
    exact ⟨f+1,fun _ _ _ => by omega,fun _ _ _ => by omega⟩
def demand (b : Nat) := if b=0 then 3 else if b=1 then 2 else 0
def viable (b T f : Nat) :=
  ∃ t n q, t+n ≤ T ∧ vote n f q ∧ online t (2^b)
theorem sensors (b t : Nat) : online t (2^b) ↔ demand b ≤ t := by
  rw [costs]
  match b with
  | 0 => simp [demand];omega
  | 1 => simp [demand];omega
  | b+2 =>
    have p := Nat.two_pow_pos b
    rw [Nat.pow_add]
    simp [demand];omega
theorem exactMinimum (b T f : Nat) : viable b T f ↔ 2*f+1+demand b ≤ T := by
  constructor
  · rintro ⟨t,n,q,p,v,s⟩
    have := (majority n f).mp ⟨q,v⟩
    have := (sensors b t).mp s
    omega
  · intro h
    obtain ⟨q,v⟩ := (majority (2*f+1) f).mpr (Nat.le_refl _)
    exact ⟨demand b,2*f+1,q,by omega,v,(sensors b _).mpr (Nat.le_refl _)⟩
end TestRig

namespace TestRig
open Guard
-- A message derived only from an already seen reading contributes no distinction.
def localOnly (t m : Nat) :=
  ∃ (h : Reading → Fin m) (r : Reading → Fin m → Mode),
    ∀ w x, see t w x → r x (h x) = w
theorem noNewEvidence (t m : Nat) (pos : 0<m) : localOnly t m ↔ 3 ≤ t := by
  have one : online t 1 ↔ 3 ≤ t := sensors 0 t
  rw [← one]
  unfold online
  rw [operational (see t) (fun w => ⟨readout t w 0,rfl⟩),Joint.recover]
  constructor
  · rintro ⟨h,r,e⟩
    exact ⟨fun _ => 0,fun x _ => r x (h x),e⟩
  · rintro ⟨h,r,e⟩
    refine ⟨fun _ => ⟨0,pos⟩,fun x _ => r x 0,?_⟩
    intro w x v
    have a := e w x v
    rw [show h w = 0 from Subsingleton.elim _ _] at a
    exact a

def paid (b T f p : Nat) := ∃ j u, j ≤ b ∧ u+(if j=0 then 0 else p) ≤ T ∧ viable j u f
theorem charged (b T f p : Nat) :
    paid b T f p ↔ 2*f+1 + min 3 (demand b+p) ≤ T := by
  constructor
  · rintro ⟨j,u,h,c,v⟩
    have g := (exactMinimum j u f).mp v
    unfold demand at *
    by_cases x : j=0
    · simp [x] at c g;omega
    · simp [x] at c g
      by_cases y : j=1
      · simp [y] at g;rw [if_neg (show b ≠ 0 by omega)];split <;> omega
      · simp [y] at g;rw [if_neg (show b ≠ 0 by omega),if_neg (show b ≠ 1 by omega)];omega
  · intro h
    by_cases e : 3 ≤ demand b+p
    · rw [Nat.min_eq_left e] at h
      exact ⟨0,T,Nat.zero_le _,by simp,(exactMinimum _ _ _).mpr h⟩
    · rw [Nat.min_eq_right (by omega)] at h
      exact ⟨b,2*f+1+demand b,Nat.le_refl _,by split <;> omega,
        (exactMinimum _ _ _).mpr (Nat.le_refl _)⟩

theorem nonvacuous (M : State → Mode → Prop) (all : ∀ s a, M s a → a=s.mode)
    (live : ∀ s, ∃ a, M s a) (stream : Nat → Mode) :
    Team.Run rig.normal.initial (Edge rig M) (fun i => ⟨i,stream i,True,false⟩) := by
  refine ⟨⟨stream 0,rfl⟩,?_⟩
  intro i
  obtain ⟨a,h⟩ := live ⟨i,stream i,True,false⟩
  have e : a=stream i := all _ _ h
  exact ⟨a,stream (i+1),h,by simp [next,e]⟩
end TestRig
