import Local
namespace DriftBits
open LocalControl

/- Two private Boolean registers, fixed XOR b. Between consecutive
   reads, both may flip together. Their initial orientation is unknown.
   A read may apply any Boolean map to one register. -/
abbrev Prev := Option (Bool × Bool)
abbrev Protocol := Talk Bool Bool

def expect (b i j x : Bool) := if i=j then x else xor x b
def toll (b : Bool) (last : Prev) (j y : Bool) : Nat :=
  match last with
  | none => 0
  | some (i,x) => if expect b i j x = y then 0 else 1

def path (b : Bool) : Protocol → Prev → Nat → List Bool → Prop
  | .halt,_,_,l => l=[]
  | .ask j f k,r,z,l =>
     ∃ y tail,toll b r j y ≤ z ∧ l=f y::tail ∧
       path b (k (f y)) (some (j,y)) (z-toll b r j y) tail

theorem canRead (b j : Bool) (r) : ∃ y,toll b r j y = 0 := by
  rcases r with _|⟨i,x⟩
  · exact ⟨false,rfl⟩
  exact ⟨expect b i j x,by simp [toll]⟩

theorem atMostOne (b j y : Bool) (r) : toll b r j y ≤ 1 := by
  rcases r with _|⟨i,x⟩
  · exact Nat.zero_le _
  simp only [toll];split <;> omega

theorem existsPath (b : Bool) (d : Protocol) (r z) : ∃ l,path b d r z l := by
  induction d generalizing r z with
  | halt => exact ⟨[],rfl⟩
  | ask j f k ih =>
    obtain ⟨y,e⟩ := canRead b j r
    obtain ⟨l,h⟩ := ih (f y) (some (j,y)) (z-toll b r j y)
    exact ⟨_,y,l,by omega,rfl,h⟩

theorem lengthBound {b d r z l} (h : path b d r z l) : l.length ≤ depth d := by
  induction d generalizing r z l with
  | halt => rw [path] at h;subst l;exact Nat.le_refl _
  | ask j f k ih =>
    obtain ⟨y,t,_,rfl,q⟩ := h
    have e := ih (f y) q
    rw [depth,List.length_cons];cases m : f y <;> rw [m] at e <;> omega

-- Complete transcripts may differ later, but a common prefix is possible.
theorem collide (d : Protocol) (r : Prev) (a b n : Nat) (bound : n≤a+b) :
    ∃ l m,path false d r a l ∧ path true d r b m ∧ l.take n=m.take n := by
  induction n generalizing r a b d with
  | zero =>
    obtain ⟨l,h⟩ := existsPath false d r a
    obtain ⟨m,g⟩ := existsPath true d r b
    exact ⟨l,m,h,g,by simp⟩
  | succ n ih =>
    cases d with
    | halt => exact ⟨[],[],rfl,rfl,rfl⟩
    | ask j f k =>
      have pick : ∃ y,toll false r j y ≤ a ∧ toll true r j y ≤ b ∧
          n ≤ (a-toll false r j y)+(b-toll true r j y) := by
        by_cases e : a=0
        · obtain ⟨y,m⟩ := canRead false j r
          have := atMostOne true j y r
          exact ⟨y,by omega,by omega,by omega⟩
        obtain ⟨y,m⟩ := canRead true j r
        have := atMostOne false j y r
        exact ⟨y,by omega,by omega,by omega⟩
      obtain ⟨y,l,m,p⟩ := pick
      obtain ⟨x,t,h,g,u⟩ := ih (k (f y)) (some (j,y)) _ _ p
      exact ⟨_,_,⟨y,x,l,rfl,h⟩,⟨y,t,m,rfl,g⟩,by simp [u]⟩

theorem common (d : Protocol) (a b : Nat) :
    ∃ l m,path false d none a l ∧ path true d none b m ∧
      l.take (a+b+1)=m.take (a+b+1) := by
  cases d with
  | halt => exact ⟨[],[],rfl,rfl,rfl⟩
  | ask j f k =>
    obtain ⟨x,t,h,g,u⟩ := collide (k (f false)) (some (j,false)) a b (a+b) (Nat.le_refl _)
    exact ⟨_,_,⟨false,x,Nat.zero_le _,rfl,h⟩,⟨false,t,Nat.zero_le _,rfl,g⟩,by simp [u]⟩

def alternate (j : Bool) : Nat → Protocol
  | 0 => .halt
  | n+1 => .ask j id (fun _ => alternate (!j) n)
theorem height (j : Bool) (n) : depth (alternate j n)=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [alternate,depth,ih]

-- The number of changes of the reported bit, not the number of physical flips.
def changes (x : Bool) : List Bool → Nat
  | [] => 0
  | y::l => (if x=y then 0 else 1) + changes y l
def score : List Bool → Nat
  | [] => 0
  | x::l => changes x l

theorem errorBound (i b x : Bool) (n h : Nat) (l : List Bool)
    (p : path b (alternate (!i) n) (some (i,x)) h l) :
    l.length=n ∧ (if b then n-changes x l else changes x l)≤h ∧ changes x l≤n := by
  induction n generalizing i x h l with
  | zero =>
    change l=[] at p;subst l;cases b <;> simp [changes]
  | succ n ih =>
    rw [alternate,path] at p
    obtain ⟨y,z,m,rfl,r⟩ := p
    have v := ih (!i) y _ z r
    simp only [id_eq,changes,List.length_cons]
    cases i <;> cases b <;> cases x <;> cases y <;>
      simp [toll,expect] at m v ⊢ <;> omega

def need (a b : Nat) := a+b+2
def readout (a : Nat) (l : List Bool) : Bool := decide (a < score l)
def reserve (a b : Nat) (z : Bool) := if z then b else a

theorem decode (a b : Nat) (z : Bool) (l : List Bool)
    (p : path z (alternate false (need a b)) none (reserve a b z) l) :
    l.length=need a b ∧ readout a l=z := by
  unfold need at p
  rw [alternate,path] at p
  obtain ⟨y,u,_,rfl,m⟩ := p
  have v := errorBound false z y (a+b+1) (reserve a b z) u m
  cases z <;> simp [readout,score,need,reserve] at v ⊢ <;> omega

def identifies (a b k : Nat) :=
  ∃ d : Protocol,depth d≤k ∧ ∃ f : List Bool → Bool,
    ∀ z l,path z d none (reserve a b z) l → f l=z

theorem thresholdIff (a b k : Nat) : identifies a b k ↔ need a b ≤ k := by
  constructor
  · rintro ⟨d,t,f,h⟩
    obtain ⟨l,m,x,y,e⟩ := common d a b
    have u := lengthBound x
    have v := lengthBound y
    by_cases w : need a b≤k
    · exact w
    unfold need at w
    rw [List.take_of_length_le (by omega : l.length≤a+b+1),
        List.take_of_length_le (by omega : m.length≤a+b+1)] at e
    subst m
    exact False.elim (Bool.noConfusion ((h _ _ x).symm.trans (h _ _ y)))
  intro w
  exact ⟨alternate false (need a b),by rw [height];exact w,readout a,
    fun z l e => (decode a b z l e).2⟩
end DriftBits
