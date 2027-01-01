import Mutation
namespace IW.Census

/- The input to the concept class is an entire response table, but
   a hypothesis may follow only one causal path through that table. -/
variable {X Q O : Type} {r : Nat}
abbrev Table (Q O : Type) := List Q → Q → O
abbrev Example (Q O : Type) := Table Q O × Bool
def shift (x : Table Q O) (q : Q) : Table Q O := fun past j => x (q::past) j
def reader (Q O : Type) : Lab (Example Q O) Q O Bool :=
  ⟨fun x q z y => z=x.1 [] q ∧ y=(shift x.1 q,x.2), fun x a => a=x.2⟩

def eval : {d : Nat} → Plan Q O Bool d → Table Q O → Bool
  | _, .done a, _ => a
  | _, .ask q b, x => eval (b (x [] q)) (shift x q)

theorem reads {d} (p : Plan Q O Bool d) (x : Example Q O) :
    succeeds (reader Q O) p x ↔ eval p x.1=x.2 := by
  induction p generalizing x with
  | done _ => rfl
  | ask q b ih =>
    constructor
    · intro ok
      exact (ih (x.1 [] q) (shift x.1 q,x.2)).mp (ok.2 _ _ ⟨rfl,rfl⟩)
    intro h
    refine ⟨⟨_,_,rfl,rfl⟩,?_⟩
    rintro z y ⟨rfl,rfl⟩
    exact (ih _ _).mpr h

def fits (d : Nat) (C : Cell (Example Q O)) :=
  ∃ p : Plan Q O Bool d, ∀ x, C x → eval p x.1=x.2

def helly (Q O : Type) (d m : Nat) :=
  ∀ C : Cell (Example Q O), ¬fits d C →
    ∃ f : Fin m → Example Q O, (∀ i, C (f i)) ∧ ¬fits d (image f)

theorem sameWidth (Q O : Type) (d m : Nat) :
    helly Q O d m ↔ small (reader Q O) d m := by
  simp only [helly,small,fits,can,reads]

-- Pull a finite obstruction from a larger observational model back
-- along any exact policy-preserving map. Injectivity is unnecessary.
theorem pull {g : Lab X Q O Bool} {d m : Nat} (v : X → Example Q O)
    (agrees : ∀ p : Plan Q O Bool d, ∀ x, succeeds g p x ↔ succeeds (reader Q O) p (v x))
    (h : helly Q O d m) : small g d m := by
  intro C bad
  let D : Cell (Example Q O) := fun y => ∃ x, C x ∧ v x=y
  have fail : ¬can (reader Q O) d D := by
    rintro ⟨p,ok⟩
    exact bad ⟨p,fun x c => (agrees p x).mpr (ok _ ⟨x,c,rfl⟩)⟩
  obtain ⟨f,mem,no⟩ := (sameWidth ..).mp h D fail
  let a := fun i => Classical.choose (mem i)
  have k (i) : C (a i) ∧ v (a i)=f i := Classical.choose_spec (mem i)
  refine ⟨a,fun i => (k i).1,?_⟩
  rintro ⟨p,ok⟩
  apply no
  refine ⟨p,?_⟩
  rintro y ⟨i,rfl⟩
  rw [←(k i).2]
  exact (agrees ..).mp (ok _ ⟨i,rfl⟩)

def history (next : X → Q → X) (emit : X → Q → O) (x : X) : Table Q O :=
  fun past => emit (past.foldl next x)
def record (next : X → Q → X) (emit : X → Q → O) (t : X → Bool) (x : X) :
    Example Q O := (history next emit x,t x)

theorem simulate (next : X → Q → X) (emit : X → Q → O) (t : X → Bool)
    (fixed : ∀ x q, t (next x q)=t x)
    {d : Nat} (p : Plan Q O Bool d) (x : X) :
    succeeds (Lab.mk (fun x q z y => z=emit x q ∧ y=next x q) (fun x a => a=t x)) p x ↔
      succeeds (reader Q O) p (record next emit t x) := by
  rw [reads]
  induction p generalizing x with
  | done _ => rfl
  | ask q b ih =>
    have eq : eval (b (emit x q)) (history next emit (next x q))=t (next x q) ↔
        eval (.ask q b) (history next emit x)=t x := by
      rw [fixed];rfl
    constructor
    · intro h
      exact eq.mp ((ih (emit x q) (next x q)).mp (h.2 _ _ ⟨rfl,rfl⟩))
    intro h
    refine ⟨⟨_,_,rfl,rfl⟩,?_⟩
    rintro z y ⟨rfl,rfl⟩
    exact (ih _ _).mpr (eq.mpr h)

theorem sharpTwo (hr : 0<r) (d : Nat) :
    helly (Fin r) Bool (d+1) ((r+1)*r^d) ∧
    ∀ m, helly (Fin r) Bool (d+1) m → (r+1)*r^d ≤ m := by
  have h : Binary.Law (reader (Fin r) Bool) Prod.snd :=
    ⟨fun _ _ => ⟨_,_,rfl,rfl⟩,fun _ _ => Iff.rfl,by rintro _ _ _ _ ⟨rfl,rfl⟩;rfl⟩
  refine ⟨(sameWidth ..).mpr (Binary.upperBits hr h _),?_⟩
  intro m lim
  apply (TwoReply.sharp hr d).2
  exact pull _ (simulate (fun x q => TwoReply.move q x) (fun x q => TwoReply.test q x)
    TwoReply.value (fun x q => (TwoReply.law _).keeps x q _ _ ⟨rfl,rfl⟩)) lim

theorem sharpThree (hr : 0<r) (d : Nat) :
    helly (Fin r) (Option Bool) d (2*r^d) ∧
    ∀ m, helly (Fin r) (Option Bool) d m → 2*r^d ≤ m := by
  refine ⟨(sameWidth ..).mpr (upper hr (by decide) (leafExact _ Prod.snd (fun _ _ => Iff.rfl)) d),?_⟩
  intro m lim
  apply (Shadow.sharpBinary hr d).2
  exact pull _ (simulate (fun x _ => Shadow.next x) (fun x q => Shadow.answer q x)
    Prod.snd (by intros;rfl)) lim

-- A single output symbol collapses the concept class to constants.
theorem singleton {d : Nat} (p : Plan Q Unit Bool d) (x y : Table Q Unit) :
    eval p x=eval p y := by
  have eq : x=y := funext fun _ => funext fun _ => Subsingleton.elim _ _
  rw [eq]
end IW.Census
