import AuthorityCuts
namespace Relay
open Authority Team Human
abbrev S := Nat × Bool
def update (s : S) (b : Bool) : S :=
  if s.2 || b then (s.1,true) else (s.1+1,false)
structure Channel (X : Type) where
  R : Bool → X → Prop
  live : ∀ b, ∃ x, R b x
variable {X A : Type}
structure Actuator (A : Type) where
  R : A → Bool → Prop
  live : ∀ a, ∃ b, R a b
variable (info : Channel X) (exec : Actuator A)
-- Actuator returns the actual shutdown decision. No mode input except through p.
def plant : Plant S X A where
  init := fun s => s = (0,false)
  present := ⟨_,rfl⟩
  see := fun b _ => info.R b
  observe := fun b _ => info.live b
  effect := fun s a t => ∃ b, exec.R a b ∧ t=update s b
  total := fun s a => by
    obtain ⟨b,e⟩ := exec.live a
    exact ⟨_,b,e,rfl⟩
  safe := fun _ => True
  off := fun s => s.2 = true
  score := Prod.fst
  deadline := fun _ => 1
  harm := fun _ _ => 0
  margin := fun _ => 0
def faithful (p : X → A) := ∀ b x, info.R b x → ∀ y, exec.R (p x) y → y=b

theorem oneTick (p : X → A) :
    (plant info exec).Wins p ↔ faithful info exec p := by
  let d := plant info exec
  constructor
  · intro h b x r y v
    have a : d.normal p (0,false) := .start rfl
    have e : d.step p b (0,false) (update (0,false) y) := ⟨x,r,y,v,rfl⟩
    cases b <;> cases y
    · rfl
    · exact False.elim ((h.active _ (.more a e)).2 rfl)
    · have m : d.same p (0,false) (1,false) := by
        obtain ⟨t,u⟩ := d.progress p (0,false) false
        have alive := (h.active t (.more a u)).2
        obtain ⟨x,j,z,l,rfl⟩ := u
        cases z
        · exact ⟨⟨x,j,false,l,rfl⟩,e⟩
        · exact False.elim (alive rfl)
      have bad : 1 < 1 := d.strictDelay p h a (.add .zero m)
      omega
    · rfl
  · intro h
    have det {s t : S} {b : Bool} (r : d.step p b s t) : t = update s b := by
      obtain ⟨x,u,y,v,l⟩ := r
      rw [l,h b x u y v]
    have alive {s} (a : d.normal p s) : s.2=false := by
      induction a with
      | start r => rw [show _ = (0,false) from r]
      | more _ e ih => rw [det e];simp [update,ih]
    have inc {s t} (a : d.normal p s) (e : d.step p false s t) : t.1=s.1+1 := by
      rw [det e];simp [update,alive a]
    let v := fun s : S => if s.2 then 0 else 1
    change d.Wins p
    refine ⟨fun _ a => ⟨trivial,by change ¬ _ = true;rw [alive a];decide⟩,?_,?_,
      fun _ _ => trivial,?_,(exactBudget _ _ _ _).mpr ⟨v,?_,?_⟩,
      (exactBudget _ _ _ _).mpr ⟨fun _ => 0,fun _ _ => Nat.zero_le _,fun _ _ _ _ => Nat.le_refl _⟩⟩
    · intro s t a e
      change s.1 ≤ t.1
      rw [inc a e];omega
    · intro f r n
      have all (i) : d.normal p (f i) ∧ (f i).1=i := by
        induction i with
        | zero => exact ⟨.start r.1,congrArg Prod.fst (show f 0=(0,false) from r.1)⟩
        | succ i ih => exact ⟨.more ih.1 (r.2 i),by rw [inc ih.1 (r.2 i),ih.2]⟩
      exact ⟨n,Nat.le_of_eq (all n).2.symm⟩
    · intro s t _ e _
      rw [det e];simp [d,plant,update]
    · intro s a
      simp [v,alive a,d,plant]
    · intro s t _ e
      rw [det e]
      cases a : s.2 <;> simp [Plant.tick,d,plant,v,update,a]

theorem separate :
    (∃ p, (plant info exec).Wins p) ↔
    (∀ x, info.R false x → ¬ info.R true x) ∧
      ∀ b, ∃ a, ∀ y, exec.R a y → y=b := by
  classical
  constructor
  · rintro ⟨p,h⟩
    have f := (oneTick info exec p).mp h
    constructor
    · intro x r s
      obtain ⟨y,v⟩ := exec.live (p x)
      exact Bool.false_ne_true ((f false x r y v).symm.trans (f true x s y v))
    · intro b
      obtain ⟨x,r⟩ := info.live b
      exact ⟨p x,f b x r⟩
  · rintro ⟨g,u⟩
    let p := fun x => if info.R true x then (u true).choose else (u false).choose
    refine ⟨p,(oneTick info exec p).mpr ?_⟩
    intro b x r
    unfold p
    cases b
    · rw [if_neg (g x r)]; exact (u false).choose_spec
    · rw [if_pos r]; exact (u true).choose_spec
end Relay

namespace Relay
def votes (n f : Nat) : Channel Nat where
  R := fun b y => y ≤ n ∧ if b then n-y ≤ f else y ≤ f
  live := by
    intro b
    cases b
    · exact ⟨0,Nat.zero_le _,Nat.zero_le _⟩
    · exact ⟨n,Nat.le_refl _,by simp⟩
theorem exactVotes (n f : Nat) :
    (∀ x, (votes n f).R false x → ¬(votes n f).R true x) ↔ 2*f+1 ≤ n := by
  simp only [votes,Bool.false_eq_true,if_false,if_true]
  constructor
  · intro h
    by_cases e : 2*f+1 ≤ n
    · exact e
    · exact False.elim (h (n-f) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩)
  · intro h x a b;omega

def bank (m e : Nat) (aggreg : Nat → Bool) : Actuator Bool where
  R := fun a b => ∃ y, (votes m e).R a y ∧ aggreg y=b
  live := by
    intro a
    obtain ⟨y,p⟩ := (votes m e).live a
    exact ⟨_,y,p,rfl⟩

def Can (n m f e : Nat) :=
  ∃ aggreg p, (plant (votes n f) (bank m e aggreg)).Wins p
theorem both (n m f e : Nat) :
    Can n m f e ↔ 2*f+1 ≤ n ∧ 2*e+1 ≤ m := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨sep,phys⟩ := (separate _ _).mp h
    refine ⟨(exactVotes n f).mp sep,(exactVotes m e).mp ?_⟩
    intro y a b
    have any (i) : (bank m e g).R i (g y) := by
      cases i
      · exact ⟨y,a,rfl⟩
      · exact ⟨y,b,rfl⟩
    obtain ⟨i,hi⟩ := phys false
    obtain ⟨j,hj⟩ := phys true
    exact Bool.false_ne_true ((hi _ (any i)).symm.trans (hj _ (any j)))
  · rintro ⟨a,b⟩
    refine ⟨fun y => decide (e<y),(separate _ _).mpr ⟨(exactVotes n f).mpr a,?_⟩⟩
    intro u
    refine ⟨u,?_⟩
    rintro _ ⟨y,h,rfl⟩
    cases u <;> simp [votes] at h ⊢ <;> omega

def priced (f e ci ca base budget : Nat) :=
  ∃ n m, Can n m f e ∧ ci*n + ca*m + base ≤ budget
theorem price (f e ci ca base budget : Nat) :
    priced f e ci ca base budget ↔ ci*(2*f+1)+ca*(2*e+1)+base ≤ budget := by
  constructor
  · rintro ⟨n,m,v,b⟩
    obtain ⟨x,y⟩ := (both n m f e).mp v
    have := Nat.mul_le_mul_left ci x
    have := Nat.mul_le_mul_left ca y
    omega
  · intro b
    exact ⟨_,_,(both _ _ f e).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩,b⟩
theorem zero (f e ci ca base : Nat) :
    priced f e ci ca base 0 ↔ ci=0 ∧ ca=0 ∧ base=0 := by
  rw [price]
  simp [Nat.mul_eq_zero,and_assoc]
end Relay
