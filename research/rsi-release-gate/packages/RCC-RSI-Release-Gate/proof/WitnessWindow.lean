import Frontier
/- Identifying a transient with a separate observer over a finite window.
Reports only at trusted sampling instants. Supports bound *identities* for the
whole observation period, not the number of erroneous report bits. -/
namespace WitnessWindow
open Window
abbrev Family := Bits → Prop
structure Scope where
  n : Nat
  last : Nat
  d : Nat
  sample : Feed
  silence : Family
  falseAlarm : Family

def At (s : Scope) (t i : Nat) :=
  t<s.last ∧ i<s.n ∧ s.sample t i=true
def Empty (s : Scope) (z : Feed) :=
  ∃ f, s.falseAlarm f ∧ ∀ t i, At s t i → z t i=true → f i=true
def Pulse (s : Scope) (z : Feed) :=
  ∃ a b, a+s.d≤s.last ∧ s.silence b ∧
    ∀ t i, At s t i → a≤t → t<a+s.d → b i=false → z t i=true

def Local (s : Scope) (p : Feed → Bool) :=
  ∀ x y, (∀ t i, At s t i → x t i=y t i) → p x=p y

def Detector (s : Scope) :=
  ∃ p : Feed → Bool, Local s p ∧ (∀ z, Empty s z → p z=false) ∧
    (∀ z, Pulse s z → p z=true)

def Coverage (s : Scope) :=
  ∀ a b f, a+s.d≤s.last → s.silence b → s.falseAlarm f →
    ∃ t i, At s t i ∧ a≤t ∧ t<a+s.d ∧ b i=false ∧ f i=false

-- Reject the all-clear hypothesis only when no allowed false-alarm
-- support explains the observations. Existence for abstract families.
noncomputable def alarm (s : Scope) (z : Feed) : Bool := by
  classical
  exact decide (¬Empty s z)

theorem localAlarm (s : Scope) : Local s (alarm s) := by
  intro x y eq
  have h : Empty s x ↔ Empty s y := by
    constructor
    · rintro ⟨f,g,k⟩
      exact ⟨f,g,fun t i p v => k t i p ((eq t i p).trans v)⟩
    rintro ⟨f,g,k⟩
    exact ⟨f,g,fun t i p v => k t i p ((eq t i p).symm.trans v)⟩
  classical
  simp [alarm,h]

theorem observable (s : Scope) : Detector s ↔ Coverage s := by
  classical
  constructor
  · rintro ⟨p,_,neg,pos⟩ a b f last down up
    apply Classical.byContradiction;intro no
    let z : Feed := fun t i => decide (a≤t ∧ t<a+s.d ∧ b i=false)
    have quiet : Empty s z := by
      refine ⟨f,up,?_⟩
      intro t i v h
      obtain ⟨r,w,x⟩ := of_decide_eq_true h
      cases e : f i with
      | true => rfl
      | false => exact False.elim (no ⟨t,i,v,r,w,x,e⟩)
    have pulse : Pulse s z :=
      ⟨a,b,last,down,fun _ _ _ r w x => decide_eq_true ⟨r,w,x⟩⟩
    exact Bool.noConfusion ((neg z quiet).symm.trans (pos z pulse))
  intro cov
  refine ⟨alarm s,localAlarm s,?_,?_⟩
  · intro z e;simp [alarm,e]
  rintro z ⟨a,b,last,down,p⟩
  unfold alarm;apply decide_eq_true
  rintro ⟨f,up,empty⟩
  obtain ⟨t,i,v,g,q,h,j⟩ := cov a b f last down up
  exact Bool.noConfusion (j.symm.trans (empty t i v (p t i v g q h)))

theorem commonLoss (s : Scope) (fits : s.d≤s.last)
    (all : s.silence (fun _ => true)) (f : Bits) (up : s.falseAlarm f) :
    ¬Detector s := by
  intro p
  obtain ⟨_,_,_,_,_,h,_⟩ := (observable s).mp p 0 _ _ (by omega) all up
  contradiction

def oddGap (d : Nat) : Scope :=
  ⟨1,8,d,fun t _ => decide (t%2=0),
    fun b => b=(fun _ => false),fun b => b=(fun _ => false)⟩

theorem oneMiss : ¬Detector (oddGap 1) := by
  intro p
  obtain ⟨t,i,a,b,c,_⟩ := (observable _).mp p 1 (fun _ => false) (fun _ => false)
    (by decide) rfl rfl
  change t<1+1 at c
  have even : t%2=0 := of_decide_eq_true a.2.2
  omega

theorem twoSeen : Detector (oddGap 2) := by
  apply (observable _).mpr
  rintro a _ _ e rfl rfl
  change a+2≤8 at e
  refine ⟨a+a%2,0,⟨?_,by decide,?_⟩,?_,?_,rfl,rfl⟩
  · change a+a%2<8;omega
  · exact decide_eq_true (by change (a+a%2)%2=0;omega)
  · omega
  change a+a%2<a+2;omega
end WitnessWindow
