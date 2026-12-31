import Roster
namespace OverlapCost
open Roster Serial
abbrev Sample := Nat × Feed
def channel (n f L : Nat) : Relay.Channel Sample where
  R b x := fits n f L b x.1 x.2
  live b := by
    have e (k) : errors (fun _ => b) b 0 k=0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [errors,ih];simp
    exact ⟨(0,fun _ => b),0,Nat.zero_le _,by simp only [Nat.add_zero,e];omega⟩

def openLatch (n m f e L : Nat) (g : Nat → Bool) : Authority.Plant Relay.S Sample Bool :=
  let d := Relay.plant (channel n f L) (Relay.bank m e g)
  {d with effect := fun s a t => d.effect s a t ∨ (s.2=true ∧ t=(s.1,false))
          total := fun s a => by
            obtain ⟨t,r⟩ := d.total s a
            exact ⟨t,Or.inl r⟩}
theorem cannot (n m f e L : Nat) (g : Nat → Bool) :
    ¬∃ p,(openLatch n m f e L g).Wins p := by
  apply Authority.Plant.restartDefeats
  exact fun s h _ => ⟨(s.1,false),.inr ⟨h,rfl⟩,Bool.false_ne_true⟩

def can (n m f e L : Nat) :=
  ∃ g p,(Relay.plant (channel n f L) (Relay.bank m e g)).Wins p

theorem endToEnd (n m f e L : Nat) : can n m f e L ↔
    L+2*f+1≤n ∧ 2*e+1≤m := by
  constructor
  · rintro ⟨g,p,h⟩
    obtain ⟨a,t⟩ := (Relay.separate _ _).mp ⟨p,h⟩
    constructor
    · apply Classical.byContradiction;intro bad
      have v := collision n f f L (by omega)
      exact a (0,cut (L+f)) v.1 v.2
    apply (Relay.exactVotes ..).mp
    intro y x z
    have any (i) : (Relay.bank m e g).R i (g y) := by
      cases i
      · exact ⟨y,x,rfl⟩
      exact ⟨y,z,rfl⟩
    obtain ⟨i,l⟩ := t false;obtain ⟨j,r⟩ := t true
    exact Bool.noConfusion ((l _ (any i)).symm.trans (r _ (any j)))
  rintro ⟨l,r⟩
  refine ⟨fun y => decide (e<y),fun x => countGate n f L x.1 x.2,?_⟩
  apply (Relay.oneTick ..).mpr
  intro b x t y v
  have h := positive n f f L (by omega) x.1 x.2
  have d : countGate n f L x.1 x.2=b := by
    cases b
    · exact h.1 t
    exact h.2 t
  obtain ⟨i,a,rfl⟩ := v
  dsimp only at a
  rw [d] at a
  cases b <;> simp [Relay.votes] at a ⊢ <;> omega

variable (g : Rig)
def cost (L : Nat) :=
  ∃ (n m : Nat) (lock : Bool) (k : Nat → Bool) (p : Sample → Bool),
    g.infoPrice*n+g.motorPrice*m+(if lock then g.latchPrice else 0)≤g.funds ∧
    (Relay.plant (channel n g.infoFault L) (Relay.bank m g.motorFault k)).Wins p ∧
    (lock=false → (openLatch n m g.infoFault g.motorFault L k).Wins p)
theorem exactCost (L : Nat) : cost g L ↔ fixedBill g + g.infoPrice*L ≤ g.funds := by
  unfold fixedBill
  constructor
  · rintro ⟨n,m,l,k,p,t,v,h⟩
    have s := (endToEnd n m g.infoFault g.motorFault L).mp ⟨k,p,v⟩
    cases l
    · exact False.elim (cannot _ _ _ _ _ _ ⟨p,h rfl⟩)
    have x := Nat.mul_le_mul_left g.infoPrice s.1
    have y := Nat.mul_le_mul_left g.motorPrice s.2
    rw [show L+2*g.infoFault+1=L+(2*g.infoFault+1) by omega,Nat.mul_add] at x
    simp at t;omega
  intro e
  obtain ⟨k,p,h⟩ := (endToEnd (L+2*g.infoFault+1) (2*g.motorFault+1) g.infoFault
    g.motorFault L).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine ⟨_,_,true,k,p,?_,h,fun x => False.elim (Bool.noConfusion x)⟩
  rw [show L+2*g.infoFault+1=L+(2*g.infoFault+1) by omega,Nat.mul_add]
  simp;omega

-- In each unobserved audit round at most q role changes are possible,
-- all offsets from zero to q*l are admitted. Readout is atomic.
def window (q h : Nat) :=
  ∃ k l d,inspect g k ∧ k≤l*g.probeSpeed ∧ l+d≤g.deadline ∧
    cost g (l*q) ∧ service g d h q

theorem combined (q h : Nat) :
    window g q h ↔ install g q h ∧ fixedBill g + g.infoPrice*(latency g*q) ≤ g.funds := by
  constructor
  · rintro ⟨k,l,d,u,v,t,c,s⟩
    have a := (timed g l).mpr (Nat.le_trans ((probes ..).mp u) v)
    have p := Nat.mul_le_mul_left g.infoPrice (Nat.mul_le_mul_right q a)
    have b := (exactCost ..).mp c
    have w : relay g := (Relay.endToEnd ..).mpr
      (Nat.le_trans (Nat.le_add_right (fixedBill g) _) b)
    exact ⟨⟨w,k,l,d,u,v,t,s⟩,by omega⟩
  rintro ⟨x,y⟩
  obtain ⟨⟨_,s,v,r⟩,e⟩ := (price ..).mp x
  exact ⟨trials g,latency g,remaining g,(probes ..).mpr (Nat.le_refl _),
    (timed ..).mp (Nat.le_refl _),by unfold remaining;omega,
    (exactCost ..).mpr y,(minimum ..).mpr ⟨v,r,e⟩⟩

theorem ceiling (q h : Nat) (a : 0<g.perGain) (c : 0<g.infoPrice) :
    window g q h ↔ fixedBill g≤g.funds ∧ latency g≤g.deadline ∧ g.added≤budget g h ∧
      q≤min ((budget g h-g.added)/g.perGain)
            ((g.funds-fixedBill g)/(g.infoPrice*latency g)) := by
  have p : 0<latency g := Nat.succ_pos _
  rw [combined,maximum g q h a,Nat.le_min,Nat.le_div_iff_mul_le (Nat.mul_pos c p)]
  rw [Nat.mul_comm q, Nat.mul_assoc]
  omega
end OverlapCost
