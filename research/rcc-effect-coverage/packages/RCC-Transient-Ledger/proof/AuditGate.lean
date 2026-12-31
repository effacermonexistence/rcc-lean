import Checkable
namespace AuditGate
open Anchor Checkable Ingredients Admission RecheckMap
variable {m n l : Nat}

def joinBit (v : Bool) (x : Sites n) : Sites (n+1) :=
  fun i => Fin.cases (motive:=fun _ => Bool) v x i
def inputs : (m : Nat) → List (Sites m)
  | 0 => [fun _ => false]
  | k+1 => (inputs k).flatMap fun s => [joinBit false s,joinBit true s]

theorem enumerated (x : Sites m) : x∈inputs m := by
  induction m with
  | zero =>
    have e : x=(fun _ => false) := funext (fun a => Fin.elim0 a)
    simp [inputs,e]
  | succ m ih =>
    let tail : Sites m := fun i => x i.succ
    have e : x=joinBit (x 0) tail := by
      funext i;cases i using Fin.cases <;> rfl
    rw [inputs,List.mem_flatMap]
    refine ⟨tail,ih tail,?_⟩
    cases b : x 0 <;> simp [b] at e <;> simp only [List.mem_cons]
    · exact Or.inl e
    exact Or.inr (Or.inl e)

def keys (m n l : Nat) : List (Key m n l) :=
  .outside :: ((List.finRange n).map Key.right ++
    (List.finRange m).flatMap (fun i => (List.finRange l).map (Key.outlet i)))
theorem keyTotal (e : Key m n l) : e∈keys m n l := by
  cases e <;> simp [keys,List.mem_flatMap,listed]

def space (m n l : Nat) : Space (Sites m) (Key m n l) :=
  ⟨order m,Admission.inside,fun _ _ => insideIff ..,inputs m,keys m n l,enumerated,keyTotal⟩
def declared (p : Extension.Map m n) (rs : Book m) (z : Labels m l)
    (x : Sites m) : Key m n l → Bool :=
  let y := DenseEval.table rs x m
  fun e => match e with
   | .right b => Extension.project p (DenseEval.view y) b
   | .outlet i j => DenseEval.view y i && z i j
   | .outside => false

theorem decode (p : Extension.Map m n) (rs : Book m) (z : Labels m l) :
    asProp (declared p rs z)=report p rs z := by
  funext x e;apply propext
  cases e <;> simp [asProp,declared,report,DenseEval.row,close]

def gate (c : Contract n l) (p : Extension.Map m n) (rs : Book m)
    (x : Sites m) (z : Labels m l) (actual : Bits (Sites m) (Key m n l)) :=
  accept c p rs x z && pass (space m n l) (declared p rs z) actual

theorem exact (c : Contract n l) (p : Extension.Map m n) (rs : Book m)
    (x : Sites m) (z : Labels m l) (actual : Bits (Sites m) (Key m n l))
    (up : ProbeBasis.mono (order m) (asProp actual)) :
    gate c p rs x z actual=true ↔
      accept c p rs x z=true ∧ internal p rs z (asProp actual) := by
  rw [gate,Bool.and_eq_true,sharp _ _ _ up,decode];rfl

theorem clean (c : Contract n l) (p : Extension.Map m n) (rs : Book m)
    (x : Sites m) (z : Labels m l) (actual : Bits (Sites m) (Key m n l))
    (base : harmless c.base c.bound c.effects)
    (up : ProbeBasis.mono (order m) (asProp actual)) (ok : gate c p rs x z actual=true) :
    noRaw (asProp actual) x ∧
    ∀ b, actual x (.right b)=true → close c.base c.bound b=true := by
  obtain ⟨v,w⟩ := (exact _ _ _ _ _ _ up).mp ok
  exact RecheckMap.transfer c p rs z x base v _ w

-- The previously passing NovelSurface.hidden pair. The implementation
-- has a reachable extra outlet at index 4 whose label is not in the report.
open NovelSurface
theorem oldOmission :
    accept base p helpers seed known=true ∧
    gate base p helpers seed known (declared p helpers known)=true ∧
    gate base p helpers seed known (declared p helpers newLabel)=false := by
  have a : ∀ e : Labels 5 2, ProbeBasis.mono (order 5) (asProp (declared p helpers e)) :=
    fun e => by rw [decode];exact increases _ _ _
  refine ⟨useful.1,(exact _ _ _ _ _ _ (a known)).mpr ⟨useful.1,?_⟩,?_⟩
  · rw [decode];exact fun _ _ h => h
  apply Bool.eq_false_iff.mpr;intro yes
  have bad := (clean _ _ _ _ _ _ trusted (a newLabel) yes).1.1 4 1
  rw [decode] at bad
  exact bad ⟨useful.2.2,by decide⟩

theorem noSelfProof :
    gate base p helpers seed known (declared p helpers known)=true ∧
    ¬harmless helpers seed newLabel :=
  ⟨oldOmission.2.1,NovelSurface.novelty.2.2⟩
end AuditGate
