import Guard
import Physical
namespace Triplet
open Window Guard Separation

def vote (z : Bits) : Bool := decide (1 < count z 3)

theorem gateEquation (z : Bits) :
    vote z = ((z 0 && z 1) || (z 1 && z 2) || (z 0 && z 2)) := by
  cases a : z 0 <;> cases b : z 1 <;> cases c : z 2 <;> simp [vote,count,a,b,c]

-- Model of the post-retirement suffix. The host may choose arbitrary demands.
-- The reset input is excluded after the initial retirement of this epoch.
def bus (base : Nat → Input) (z : Feed) (t : Nat) : Input :=
  {base t with jointQuiet:=vote (z t),cold:=false}

def controller (W : Nat) (base : Nat → Input) : Policy :=
  fun t z => ack W (run W (.retired 0 false) (bus base z) t) (bus base z t)

theorem meaning (W : Nat) (base : Nat → Input) (z : Feed) (t : Nat) :
    controller W base t z=true ↔
    W≤t ∧ 0<t ∧ vote (z (t-1))=true ∧ vote (z t)=true := by
  unfold controller
  rw [retiredTrace W (bus base z) (fun _ => rfl)]
  cases t with
  | zero => simp [ack]
  | succ t => simp [ack,bus,Nat.le_min,and_assoc]

theorem pastOnly (W : Nat) (base : Nat → Input) : Causal 3 (controller W base) := by
  intro t a b e
  have v : ∀ j, j≤t → vote (a j)=vote (b j) := by
    intro j hj
    rw [vote,vote,countEq (e j hj)]
  apply Bool.eq_iff_iff.mpr
  rw [meaning,meaning,v (t-1) (by omega),v t (by omega)]

theorem within (i : Nat) : mixed i ≤ 1 := by
  unfold mixed
  split <;> omega

theorem goodVote {w : World} (h : Allowed 3 4 1 1 mixed w)
    (c : Terminal w.plant 0) (t : Nat) (ht : 1≤t) : vote (w.feed t)=true := by
  have d : ∀ i, i<3 → actual w t i=true := by
    intro i hi
    have a := h.clock t i hi
    have u := within i
    simp only [actual,sample,if_neg (show ¬t<w.age t i by omega),
      (c (t-w.age t i) (Nat.zero_le _)).1]
  have y : count (actual w t) 3 = 3 := by
    have k := countEq (b:=fun _ => true) d
    rw [k];rfl
  have j := census (actual w t) (w.feed t) 3
  have r := h.neg t
  unfold negative at r
  have x : count (yes (actual w t) (w.feed t)) 3 = count (w.feed t) 3 := by
    apply countEq;intro i hi;simp [yes,d i hi]
  unfold vote
  apply decide_eq_true
  omega

theorem safe (base : Nat → Input) :
    Sound 3 4 1 1 mixed (controller 5 base) := by
  intro w h t a
  obtain ⟨late,_,_,now⟩ := (meaning _ _ _ _).mp a
  have r : rule 3 4 1 mixed 5 t w.feed=true := by
    have e : count (yes (timely 4 5 mixed) (w.feed t)) 3=count (w.feed t) 3 := by
      apply countEq
      intro i _
      have v := within i
      simp [yes,timely,show 4+mixed i≤5 by omega]
    unfold rule
    rw [e]
    exact decide_eq_true ⟨late,of_decide_eq_true now⟩
  exact ruleSound 3 4 1 1 mixed 5 w h t r

theorem responsive (base : Nat → Input) :
    Responsive 3 4 1 1 mixed 5 (controller 5 base) := by
  intro w h c
  refine ⟨5,by decide,(meaning ..).mpr ?_⟩
  exact ⟨by decide,by decide,goodVote h c 4 (by decide),goodVote h c 5 (by decide)⟩

theorem optimal (base : Nat → Input) :
    (Causal 3 (controller 5 base) ∧ Sound 3 4 1 1 mixed (controller 5 base) ∧
      Responsive 3 4 1 1 mixed 5 (controller 5 base)) ∧
    ∀ W, W<5 → ¬Solves 3 4 1 1 mixed W := by
  refine ⟨⟨pastOnly 5 base,safe base,responsive base⟩,?_⟩
  intro W l
  apply impossible
  have h : W=0 ∨ W=1 ∨ W=2 ∨ W=3 ∨ W=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

-- Concrete admissible world with latent debt at ages 0..3, visible from 4.
-- Fast channel 0 lies, fast channel 1 and delayed channel 2 are honest.
def lagWitness : World :=
  ⟨hidden 4,fun _ => mixed,fun t i => decide (i=0 ∨ t<4+mixed i)⟩

theorem lagValid : Allowed 3 4 1 1 mixed lagWitness := by
  refine ⟨hiddenLegal _,fun _ _ _ => Nat.le_refl _,?_,?_⟩
  · intro t
    have p : count (positive lagWitness t) 3 ≤ count (fun i => decide (i<1)) 3 := by
      apply subcount
      intro i hi y
      by_cases j : i=0
      · simp [j]
      · have a : actual lagWitness t i=decide (t<4+mixed i) := delayed 4 t (mixed i)
        simp only [positive,no,a] at y
        simp [lagWitness,j] at y
    rw [cutSize] at p
    omega
  intro t
  have b : count (negative lagWitness t) 3=0 := by
    apply countZero
    intro i _
    have a : actual lagWitness t i=decide (t<4+mixed i) := delayed 4 t (mixed i)
    simp only [negative,no,a]
    by_cases h : t<4+mixed i <;> simp [lagWitness,h]
  omega

theorem premature (base : Nat → Input) :
    controller 4 base 4 lagWitness.feed=true ∧ ¬Terminal lagWitness.plant 4 := by
  rw [meaning]
  exact ⟨by decide,neverClear 4 4⟩

theorem notSound (base : Nat → Input) : ¬Sound 3 4 1 1 mixed (controller 4 base) := by
  intro a
  exact (premature base).2 (a _ lagValid 4 (premature base).1)

theorem controlUnderCut {V : Type} {G : Net V} {side : Signal V} (c : Cut G side)
    (base : Nat → Input) {x : Signal V} {w : World}
    (h : Physical G 3 4 1 1 mixed x w) :
    NoGrant G x ∧ Meets (controller 5 base) 5 w := by
  have a : NoGrant G x := (cutIff G).mpr ⟨side,c⟩ x h.cover
  have b := toAllowed a h
  exact ⟨a,safe base w b,responsive base w b⟩
end Triplet
