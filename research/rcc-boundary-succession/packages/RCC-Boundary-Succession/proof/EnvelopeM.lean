import KernelM
namespace Mutable
open Blueprint
variable {S W I R A J : Type} (D : Plant S W I R A J) (P : Pool I)
abbrev Menu (S I R A : Type) := S → Plan I R A → Prop

inductive Seen (F : Menu S I R A) (s : S) : S → Prop where
  | start : Seen F s s
  | next {x y p} : Seen F s x → F x p → jump D x p y → Seen F s y

-- Universal, adversarial implementation choice; the empty menu loses.
def robust (s : S) (F : Menu S I R A) :=
  ∀ x, Seen D F s x → (∃ p, F x p) ∧ ∀ p, F x p → localOK D P x p

def hull (F : Menu S I R A) (X : S → Prop) :=
  ∀ x, X x → (∃ p, F x p) ∧ ∀ p, F x p → stepOK D P X x p

theorem allChanges (s : S) (F : Menu S I R A) :
    robust D P s F ↔ ∃ X, X s ∧ hull D P F X := by
  constructor
  · intro g
    refine ⟨Seen D F s,.start,?_⟩
    intro x h
    exact ⟨(g _ h).1,fun p k => ⟨(g _ h).2 p k,fun _ e => .next h k e⟩⟩
  rintro ⟨X,v,k⟩ x h
  have u : X x := by
    induction h with
    | start => exact v
    | next _ a b ih => exact ((k _ ih).2 _ a).2 _ b
  exact ⟨(k _ u).1,fun p e => ((k _ u).2 p e).1⟩

def gate : Menu S I R A := fun x p => stepOK D P (kernel D P) x p

theorem freeSwitch (s : S) (h : kernel D P s) : robust D P s (gate D P) := by
  refine (allChanges ..).mpr ⟨kernel D P,h,?_⟩
  intro x e
  exact ⟨(preIff ..).mp ((unfoldKernel ..).mp e),fun _ g => g⟩

theorem maximal (s : S) (F : Menu S I R A) (h : robust D P s F)
    {x : S} (e : Seen D F s x) :
    kernel D P x ∧ ∀ p, F x p → gate D P x p := by
  have inside (y) (u : Seen D F s y) : kernel D P y := by
    refine ⟨Seen D F s,u,?_⟩
    intro t v
    obtain ⟨p,a⟩ := (h _ v).1
    exact (preIff ..).mpr ⟨p,(h _ v).2 p a,fun _ b => .next v a b⟩
  exact ⟨inside _ e,fun p a => ⟨(h _ e).2 _ a,fun _ b => inside _ (.next e a b)⟩⟩

-- Exact one-change extension: the future may use ANY certified continuation.
def offer (s : S) (p : Plan I R A) :=
  ∃ F, robust D P s F ∧ F s p

theorem offerIff (s : S) (p : Plan I R A) :
    offer D P s p ↔ gate D P s p := by
  constructor
  · rintro ⟨F,h,e⟩;exact (maximal D P s F h .start).2 p e
  intro h
  have u := (unfoldKernel ..).mpr ((preIff ..).mpr ⟨p,h⟩)
  exact ⟨gate D P,freeSwitch D P s u,h⟩

-- If the successor may arbitrarily replace even the final verdict,
-- constant declarations of opposite values cannot both be admitted.
theorem noUnrestricted (s : S) (a : A) :
    ¬robust D P s (fun _ _ => True) := by
  intro h
  obtain ⟨w,e⟩ := D.begins s
  let b := (!D.truth w,a)
  have g := (h _ .start).2 (.leaf b) trivial
  have j : reaches D (root D s) (.leaf b) (w,false) b := ⟨_,⟨e,rfl⟩,.finish ..⟩
  have k : (!D.truth w)=D.truth w := (g.2 _ _ j).2.2.1
  cases t : D.truth w <;> simp [t] at k

def horizon : Nat → S → Prop
  | 0 => fun _ => True
  | n+1 => pre D P (horizon n)

theorem downward (n : Nat) (x : S) : horizon D P (n+1) x → horizon D P n x := by
  induction n generalizing x with
  | zero => exact fun _ => trivial
  | succ n ih => exact enlarge D P ih

theorem boundedTest (n : Nat) (x : S) : kernel D P x → horizon D P n x := by
  induction n generalizing x with
  | zero => exact fun _ => trivial
  | succ n ih => exact fun h => enlarge D P ih ((unfoldKernel ..).mp h)

theorem stable (n : Nat) (h : ∀ x, horizon D P n x → horizon D P (n+1) x)
    (s : S) : kernel D P s ↔ horizon D P n s :=
  ⟨boundedTest D P n s,fun a => ⟨_,a,h⟩⟩

-- A public announcement of an edit need not be a sufficient signal.
-- Identical *actual transcripts* force a common answer and instruction.
theorem clash {s : S} {p : Plan I R A} {z v : W × Bool} {a b : Bool × A}
    (h : localOK D P s p) (e : reaches D (root D s) p z a)
    (t : reaches D (root D s) p v b) (eq : a.1=b.1) : D.truth z.1=D.truth v.1 :=
  ((h.2 _ _ e).2.2.1.symm.trans eq).trans (h.2 _ _ t).2.2.1
end Mutable
