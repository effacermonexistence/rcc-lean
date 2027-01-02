import RotationB
namespace Wire
variable {S C I O : Type}

abbrev Machine (S I O : Type) := S → I → O × S
def play (T : Machine S I O) (s : S) : List I → List O × S
  | [] => ([],s)
  | i::r =>
    let a := T s i
    let b := play T a.2 r
    (a.1::b.1,b.2)

structure Iso (T : Machine S I O) (U : Machine C I O) where
  enc : S → C
  dec : C → S
  back : ∀ s, dec (enc s)=s
  forth : ∀ c, enc (dec c)=c
  square : ∀ s i, U (enc s) i=((T s i).1,enc (T s i).2)

namespace Iso
variable {T : Machine S I O} {U : Machine C I O} (q : Iso T U)

theorem unique (x y : S) (e : q.enc x=q.enc y) : x=y :=
  ((q.back x).symm.trans (congrArg q.dec e)).trans (q.back y)

theorem reverse : ∀ c i, T (q.dec c) i=((U c i).1,q.dec (U c i).2) := by
  intro c i
  have h := q.square (q.dec c) i
  rw [q.forth] at h
  rw [h]
  simp [q.back]

def invert : Iso U T := ⟨q.dec,q.enc,q.forth,q.back,q.reverse⟩

theorem trace (s : S) (l : List I) :
    play U (q.enc s) l = ((play T s l).1,q.enc (play T s l).2) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [play,q.square,ih]

theorem traceBack (c : C) (l : List I) :
    play T (q.dec c) l = ((play U c l).1,q.dec (play U c l).2) :=
  q.invert.trace c l

theorem edgeIff (x y : S) (i : I) (o : O) :
    T x i=(o,y) ↔ U (q.enc x) i=(o,q.enc y) := by
  rw [q.square]
  constructor
  · intro e;rw [e]
  intro e
  have a := congrArg Prod.fst e
  have b := q.unique _ _ (congrArg Prod.snd e)
  exact Prod.ext a b
end Iso

-- A projection is a deterministic abstraction exactly under this condition.
-- This is strictly weaker than an isomorphism: hidden state may be invisible.
def coherent (U : Machine C I O) (d : C → S) :=
  ∀ c v, d c=d v → ∀ i, (U c i).1=(U v i).1 ∧ d (U c i).2=d (U v i).2
def covers (U : Machine C I O) (d : C → S) (T : Machine S I O) :=
  ∀ c i, T (d c) i=((U c i).1,d (U c i).2)

theorem quotientIff (U : Machine C I O) (d : C → S) (onto : ∀ s, ∃ c, d c=s) :
    (∃ T, covers U d T) ↔ coherent U d := by
  classical
  constructor
  · rintro ⟨T,h⟩ c v e i
    have f := h c i
    rw [e,h v i] at f
    exact Prod.mk.inj f.symm
  intro u
  let e := fun s => Classical.choose (onto s)
  refine ⟨fun x i => ((U (e x) i).1,d (U (e x) i).2),?_⟩
  intro c i
  have q := u (e (d c)) c (Classical.choose_spec (onto (d c))) i
  exact Prod.ext q.1 q.2

theorem hiddenObstruction (U : Machine C I O) (d : C → S) (onto : ∀ s, ∃ c, d c=s)
    {c v} (e : d c=d v) {i} (bad : (U c i).1 ≠ (U v i).1) :
    ¬∃ T, covers U d T :=
  fun h => bad (((quotientIff U d onto).mp h _ _ e i).1)
end Wire
