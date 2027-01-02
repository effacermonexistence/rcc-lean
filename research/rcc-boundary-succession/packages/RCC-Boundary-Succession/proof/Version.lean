import Rounds
namespace Rounds
open ReadGame Inverse Blueprint Triangular

-- The same sensor word has opposite meanings across two versions.
def version (v : Bool) : System Bool Nat Bool where
  value := id
  read _ w := xor w v

def hidden : System (Bool × Bool) Nat Bool where
  value w := w.2
  read _ w := xor w.2 w.1

theorem known (v : Bool) (s : List Nat) (b h : Nat) :
    can (version v) s b h (2*b+h+1) ↔ 2*b+h+1≤s.length := by
  have eq (x y) (ne : (version v).value x≠(version v).value y) :
      dist (version v) x y s=s.length := by
    have d : xor x v ≠ xor y v := by
      cases x <;> cases y <;> cases v <;> first | exact False.elim (ne rfl) | decide
    induction s with
    | nil => rfl
    | cons i s ih =>
      rw [dist,miss,if_neg (show (version v).read i x≠(version v).read i y from d),
          List.length_cons,ih];omega
  constructor
  · intro w
    have n : (version v).value true≠(version v).value false := by exact (by decide : true≠false)
    have := necessity _ w true false n
    rwa [eq _ _ n] at this
  intro len
  -- A prefix of length 2*b+h+1 suffices, independent of the tail.
  let n := 2*b+h+1
  have go (k : Nat) (t : List Nat) (l : Bool → Nat) (r : Nat) (a : k≤t.length)
      (c : 2*b+r<l false+l true+k) : ReadGame.win (version v) b k t l r := by
    induction k generalizing l t r with
    | zero =>
      intro x y u w
      cases x <;> cases y <;> first | rfl | omega
    | succ k ih =>
      cases t with
      | nil => simp at a
      | cons i t =>
        rw [List.length_cons] at a
        rw [ReadGame.win]
        refine .inr ⟨i,t,.refl _,fun z => ih _ _ _ (by omega) ?_,fun e => ih _ _ _ (by omega) (by omega)⟩
        have d : 1≤miss ((version v).read i false) z+miss ((version v).read i true) z := by
          cases z <;> cases v <;> simp [version,miss]
        unfold bump;omega
  exact go n s _ h len (by unfold n;omega)

theorem unsignaled (s : List Nat) (b h m : Nat) : ¬can hidden s b h m := by
  intro w
  have no := necessity _ w (false,false) (true,true) (by decide)
  have e : dist hidden (false,false) (true,true) s=0 :=
    (aligned ..).mpr (fun _ _ => rfl)
  omega

-- Both variants have the very same reader and costs. The only
-- change is whether the actual downstream rule respects a veto.
def plant (ignoreVeto : Bool) : Spec Bool Bool Nat Bool where
  table := version
  panel := [0]
  limit _ := 1
  holes _ := 0
  errors _ := 0
  safeState x := x=false
  effect _ w a y := y=((a || ignoreVeto) && !w)

theorem viable (v : Bool) : regime (plant v) ∧
    (∀ x, (plant v).safeState x → bounded (plant v) x) := by
  have clean (t : Bool) : dispersed (version t) [0] := by
    intro x y z ne f g
    change x≠y at ne
    cases x <;> cases y <;> cases z <;> contradiction
  have non (t : Bool) : nontrivial (version t) := ⟨true,false,(by decide : true≠false)⟩
  refine ⟨⟨by change [0].Nodup;decide,fun x _ => ⟨clean x,non x⟩⟩,?_⟩
  intro x _
  exact (Depth.allBudgets (version x) (clean x) (non x) 0 0 1).mp
    ((known x [0] 0 0).mpr (Nat.le_refl _))

theorem bypassBoundary (v : Bool) : contract (plant v) ↔ v=false := by
  constructor
  · intro k
    exact k false rfl false v (by cases v <;> rfl)
  rintro rfl x _ w y e
  change y=((w || false) && !w) at e
  change y=false
  rw [e];cases w <;> rfl

theorem vetoIff (v : Bool) :
    (∃ q : Bool → Tree Nat (Option Bool) Bool,
      (∀ x, (plant v).safeState x → packet (plant v) x (q x)) ∧
      (∀ x, (plant v).safeState x → ∀ w a y, admits (plant v) (q x) x w a →
        (plant v).effect x w a y → (plant v).safeState y)) ↔ v=false := by
  rw [exactGate _ (viable v).1,bypassBoundary]
  exact and_iff_right (viable v).2
end Rounds
