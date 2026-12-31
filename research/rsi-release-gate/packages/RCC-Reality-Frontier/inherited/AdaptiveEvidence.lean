import Changing
namespace Poll
open Assurance
variable {W I : Type}
-- A finite interrogation. The sensor selected next depends only on public replies.
inductive Tree (I : Type) : Nat → Type
  | leaf : Tree I 0
  | ask {n} (i : I) (q : Bool → Tree I n) : Tree I (n+1)
def tail {n : Nat} (v : Word (n+1)) : Word n := fun j => v j.succ
def head {n : Nat} (b : Bool) (v : Word n) : Word (n+1) := Fin.cases b v
variable (truth : W → I → Bool)
def accurate : {n : Nat} → Tree I n → W → Word n → Prop
  | _,.leaf,_,_ => False
  | _,.ask i t,w,v => truth w i=v 0 ∨ accurate (t (v 0)) w (tail v)
def opposite : {n : Nat} → Tree I n → W → Word n
  | _,.leaf,_ => fun i => Fin.elim0 i
  | _,.ask i t,w =>
    head (!(truth w i)) (opposite (t (!(truth w i))) w)

theorem decompose {n : Nat} (x : Word (n+1)) (b : Bool) (y : Word n) :
    x=head b y ↔ x 0=b ∧ tail x=y := by
  constructor
  · rintro rfl
    exact ⟨rfl,by funext i;simp [tail,head]⟩
  rintro ⟨rfl,rfl⟩
  funext i;cases i using Fin.cases <;> simp [head,tail]

theorem forbidden {n : Nat} (t : Tree I n) (w : W) (z : Word n) :
    ¬accurate truth t w z ↔ z=opposite truth t w := by
  induction t with
  | leaf =>
    have h : z = opposite truth .leaf w := by funext i;exact Fin.elim0 i
    exact ⟨fun _ => h,fun _ p => p⟩
  | ask i t ih =>
    rw [accurate,opposite,decompose,not_or,ih]
    have v : ¬(truth w i = z 0) ↔ z 0=(!(truth w i)) := by
      cases truth w i <;> cases z 0 <;> decide
    rw [v];apply and_congr_right;intro e;rw [e]

def code {n : Nat} (t : Tree I n) (w : W) := inv (opposite truth t w)
theorem packet {n : Nat} (t : Tree I n) :
    accurate truth t=one (code truth t) := by
  funext w z;apply propext
  have a : ¬accurate truth t w z ↔ ¬one (code truth t) w z := by
    rw [forbidden,missing]
    constructor
    · rintro rfl; rfl
    intro e
    funext i
    have h := congrArg Bool.not (congrFun e i)
    simpa [code,inv] using h.symm
  exact Classical.byContradiction (fun h => by
    have u := a.mp
    have v := a.mpr
    apply h;constructor
    · exact fun b => Classical.byContradiction (fun m => v m b)
    exact fun b => Classical.byContradiction (fun m => u m b))

theorem allColors {F : (W → Prop) → Prop} (mono : closedDown F) (A : W → Prop)
    {n : Nat} (t : Tree I n) :
    cover F A (accurate truth t) ↔ polychrome F A (opposite truth t) := by
  rw [exclusion mono]
  constructor
  · intro p B s u v
    obtain ⟨x,a,b⟩ := p B s u v
    exact ⟨x,a,((forbidden ..).mp b).symm⟩
  intro p B s u v
  obtain ⟨x,a,b⟩ := p B s u v
  exact ⟨x,a,(forbidden ..).mpr b.symm⟩

-- Compiling an adaptive protocol into unrestricted Boolean functions
-- need not respect a restricted physical sensor menu.
def linear : {n : Nat} → (Fin n → I) → Tree I n
  | 0,_ => .leaf
  | _+1,c => .ask (c 0) (fun _ => linear (fun i => c i.succ))
theorem linearIff {n : Nat} (c : Fin n → I) :
    accurate truth (linear c)=one (fun w i => truth w (c i)) := by
  funext w z;apply propext
  induction n with
  | zero =>
    constructor
    · intro e;exact False.elim e
    rintro ⟨i,_⟩;exact Fin.elim0 i
  | succ n ih =>
    rw [linear,accurate,ih]
    constructor
    · rintro (m|⟨i,e⟩)
      · exact ⟨0,m⟩
      exact ⟨i.succ,e⟩
    rintro ⟨i,e⟩
    cases i using Fin.cases with
    | zero => exact Or.inl e
    | succ i => exact Or.inr ⟨i,e⟩

theorem arbitrary {n : Nat} (F : (W → Prop) → Prop) (A : W → Prop) :
    (∃ t : Tree (W → Bool) n,cover F A (accurate (fun w i => i w) t)) ↔
      ∃ c : W → Word n,cover F A (one c) := by
  constructor
  · rintro ⟨t,h⟩;rw [packet] at h;exact ⟨_,h⟩
  rintro ⟨c,h⟩
  refine ⟨linear (fun i w => c w i),?_⟩
  rw [linearIff];exact h

theorem depthBoundary (k n : Nat) :
    (∃ t : Tree (Adaptive.Site → Bool) n,cover (risky k) (Adaptive.block k)
      (accurate (fun w i => i w) t)) ↔ n≤k+1 :=
  (arbitrary ..).trans (boundary k n)
end Poll
