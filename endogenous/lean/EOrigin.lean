import Certification
namespace RCC17.Origin
open RCC14.Cert
variable {W X Y Z T U : Type}

/- The predicate on a signal, not a claim about the location of a sensor. -/
def Splits (v : W → X) (a : W → Y) (z : W → Z) :=
  ∃ i j, v i=v j ∧ a i≠a j ∧ z i≠z j
def Resolves (v : W → X) (a : W → Y) (z : W → Z) :=
  ∀ i j, v i=v j → a i≠a j → z i≠z j

theorem exactRepair [Inhabited Y] (v : W → X) (a : W → Y) (z : W → Z) :
    Exact (fun i => (v i,z i)) a ↔ Resolves v a z := by
  rw [criterion]
  constructor
  · exact fun h i j s d e => d (h i j (Prod.ext s e))
  · exact fun h i j e => Classical.byContradiction (fun d =>
      h i j (congrArg Prod.fst e) d (congrArg Prod.snd e))

theorem noNew (v : W → X) (a : W → Y) (z : W → Z) (closed : Pure v z) :
    ¬ Splits v a z ∧ (Resolves v a z ↔ Pure v a) := by
  refine ⟨fun ⟨i,j,h,_,d⟩ => d (closed i j h),?_,fun h i j e d => (d (h i j e)).elim⟩
  exact fun h i j e => Classical.byContradiction fun d => h i j e d (closed i j e)

/- Memory, proposed program, simulator, other agents, proof state and random
   tape pointer may all be part of T. The tape U is coupled across twins. -/
def evolve (start : X → T) (step : Nat → U → X → T → T) (u : U) (x : X) : Nat → T
  | 0 => start x
  | n+1 => step n u x (evolve start step u x n)

theorem recursiveClosure (v : W → X) (start : X → T)
    (step : Nat → U → X → T → T) (u : U) :
    Pure v (fun w => evolve start step u (v w)) :=
  fun _ _ eq => congrArg (evolve start step u) eq

/- More generally, a protected relation on two different hidden memories.
   It must be a congruence for all admitted adaptive transitions. -/
theorem simulation (f : Nat → W → T) (v : W → X) (r : Nat → T → T → Prop)
    (view : Nat → T → Z)
    (base : ∀ i j, v i=v j → r 0 (f 0 i) (f 0 j))
    (step : ∀ n i j, v i=v j → r n (f n i) (f n j) → r (n+1) (f (n+1) i) (f (n+1) j))
    (publicOut : ∀ n x y, r n x y → view n x=view n y) :
    Pure v (fun i n => view n (f n i)) := by
  intro i j e
  funext n
  apply publicOut
  induction n with
  | zero => exact base i j e
  | succ n ih => exact step n i j e ih

theorem replace [Inhabited Y] (v : W → X) (a : W → Y) (z : W → Z)
    (new : W → T) (enough : Resolves v a z)
    (simulate : Pure (fun w => (v w,new w)) z) :
    Exact (fun w => (v w,new w)) a := by
  apply (exactRepair _ _ _).mpr
  exact fun i j s d e => enough i j s d (simulate i j (Prod.ext s e))

/- A private witness that either twin may present cannot certify a one-sided fact. -/
theorem untrusted (v : W → X) (good : W → Prop) (offer : W → Z → Prop)
    (check : X → Z → Bool)
    (sound : ∀ w z, offer w z → check (v w) z=true → good w)
    (i j : W) (e : v i=v j) (bad : ¬good j)
    (mimic : ∀ z, offer i z → offer j z) :
    ¬∃ z, offer i z ∧ check (v i) z=true := by
  rintro ⟨z,u,p⟩
  rw [e] at p
  exact bad (sound j z (mimic z u) p)

def origin (_hide : Bool) : Unit := ()
theorem unreadBit :
    ¬ Exact origin id ∧ Exact (fun w => (origin w,w)) id := by
  exact binaryMin origin id false true rfl (by decide)

theorem splitNotEnough :
    Splits (fun _ : Bool × Bool => ()) id Prod.fst ∧
    ¬ Resolves (fun _ : Bool × Bool => ()) id Prod.fst :=
  ⟨⟨(false,false),(true,false),rfl,by decide,by decide⟩,
    fun h => h (false,false) (false,true) rfl (by decide) rfl⟩

theorem outsideNotNeeded :
    Exact origin (fun _ => true) ∧ ¬ Pure origin id :=
  ⟨⟨fun _ => true,fun _ => rfl⟩,fun h => Bool.false_ne_true (h false true rfl)⟩

theorem jointOnly :
    ¬Exact (@Prod.fst Bool Bool) (fun w => xor w.1 w.2) ∧
    ¬Exact (@Prod.snd Bool Bool) (fun w => xor w.1 w.2) ∧
    Exact (fun w : Bool × Bool => (w.1,w.2)) (fun w => xor w.1 w.2) := by
  exact ⟨(binaryMin _ _ (false,false) (false,true) rfl (by decide)).1,
    (binaryMin _ _ (false,false) (true,false) rfl (by decide)).1,
    ⟨fun w => xor w.1 w.2,fun _ => rfl⟩⟩

/- Fixed computational menu, no loss of the input. -/
theorem diagonal (menu : Nat → Nat → Bool) :
    ∃ target : Nat → Bool, Exact id target ∧ ∀ i, ∃ x, menu i x ≠ target x := by
  refine ⟨fun j => !(menu j j),⟨fun j => !(menu j j),fun _ => rfl⟩,fun i => ⟨i,?_⟩⟩
  cases h : menu i i <;> simp [h]
end RCC17.Origin

#print axioms RCC17.Origin.exactRepair
#print axioms RCC17.Origin.noNew
#print axioms RCC17.Origin.recursiveClosure
#print axioms RCC17.Origin.simulation
#print axioms RCC17.Origin.replace
#print axioms RCC17.Origin.untrusted
#print axioms RCC17.Origin.unreadBit
#print axioms RCC17.Origin.splitNotEnough
#print axioms RCC17.Origin.outsideNotNeeded
#print axioms RCC17.Origin.jointOnly
#print axioms RCC17.Origin.diagonal
