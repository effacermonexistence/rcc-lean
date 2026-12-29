import Design
import Decode
namespace Joint
open RCC17 (Path Full blank)
open RCC18.Raw
open RCC18.Time (inc)
variable {W X Z : Type}
-- A report can be any value compatible with the fault model.
-- The helper knows the world but cannot adapt its message to the fault.
def Color {Y : Type} (R : W → X → Prop) (a : W → Y) (m : Nat) :=
  ∃ h : W → Fin m, ∀ w u x, R w x → R u x → h w = h u → a w = a u

theorem recover {Y : Type} [Nonempty Y] (R : W → X → Prop) (a : W → Y) (m : Nat) :
    Color R a m ↔ ∃ (h : W → Fin m) (read : X → Fin m → Y),
      ∀ w x, R w x → read x (h w) = a w := by
  classical
  constructor
  · rintro ⟨h,c⟩
    let P := fun x i w => R w x ∧ h w = i
    let read := fun x i => if e : ∃ w, P x i w then a e.choose else Classical.ofNonempty
    refine ⟨h,read,?_⟩
    intro w x r
    have e : ∃ u, P x (h w) u := ⟨w,r,rfl⟩
    unfold read
    rw [dif_pos e]
    exact c _ _ x e.choose_spec.1 r e.choose_spec.2
  · rintro ⟨h,d,p⟩
    exact ⟨h,fun w u x r s e => by rw [← p w x r,← p u x s,e]⟩

theorem deterministic {Y : Type} (v : W → X) (a : W → Y) (m : Nat) :
    Color (fun w x => v w = x) a m ↔
      ∀ x, ¬ RCC17.Pack (fun w => v w=x) a (m+1) := by
  rw [← RCC17.hintIff]
  exact ⟨fun ⟨h,c⟩ => ⟨h,fun w u e => c w u _ e rfl⟩,
    fun ⟨h,c⟩ => ⟨h,fun w u _ r s => c w u (r.trans s.symm)⟩⟩

abbrev Packet (g : Nat → Nat) (k : Nat) := Fin k × Sent g
def same {g k} (p q : Packet g k) (i : Nat) :=
  p.1 = q.1 ∧ ∀ j, j ≤ i → p.2 j = q.2 j
theorem equalRec {g k} (p : W → Packet g k) (x y : W) (i : Nat) :
    recordAt (fun w => (p w).1) (fun w => (p w).2) (i+1) x =
    recordAt (fun w => (p w).1) (fun w => (p w).2) (i+1) y ↔ same (p x) (p y) i := by
  constructor
  · intro h
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    exact ⟨a,fun j l => congrFun b ⟨j,by omega⟩⟩
  · intro h
    exact Prod.ext h.1 (funext fun j => h.2 j.val (by omega))

def Wire (a : W → Path) (g : Nat → Nat) (k : Nat) :=
  ∃ p : W → Packet g k, ∀ i w u, same (p w) (p u) i → a w i = a u i
def Protocol (R : W → X → Prop) (a : W → Path) (g : Nat → Nat) (m k : Nat) :=
  ∃ (h : W → Fin m) (send : X → Fin m → Packet g k),
   ∀ i w u x y, R w x → R u y →
    same (send x (h w)) (send y (h u)) i → a w i = a u i

theorem splitCost [Nonempty W] (R : W → X → Prop) (live : ∀ w, ∃ x, R w x)
    (a : W → Path) (g : Nat → Nat) (m k : Nat) :
    Protocol R a g m k ↔ Color R a m ∧ Wire a g k := by
  classical
  constructor
  · rintro ⟨h,p,c⟩
    let obs := fun w => (live w).choose
    have ok (w) : R w (obs w) := (live w).choose_spec
    refine ⟨⟨h,?_⟩,⟨fun w => p (obs w) (h w),fun i w u => c i w u _ _ (ok w) (ok u)⟩⟩
    intro w u x r s e
    exact funext fun i => c i w u x x r s (by rw [e];exact ⟨rfl,fun _ _ => rfl⟩)
  · rintro ⟨⟨h,c⟩,p,t⟩
    let P := fun x j w => R w x ∧ h w=j
    let rep := fun x j => if e : ∃ w, P x j w then e.choose else Classical.ofNonempty
    have eq (w x) (r : R w x) : a (rep x (h w)) = a w := by
      have e : ∃ u, P x (h w) u := ⟨w,r,rfl⟩
      unfold rep
      rw [dif_pos e]
      exact c _ _ x e.choose_spec.1 r e.choose_spec.2
    refine ⟨h,fun x j => p (rep x j),?_⟩
    intro i w u x y r s b
    rw [← eq w x r,← eq u y s]
    exact t i _ _ b

theorem wireFull (a : W → Path) (rich : Full a) (g : Nat → Nat) (k : Nat) :
    Wire a g k ↔ ∀ h, messages g h ≤ k := by
  have law := infiniteLaw id a g 1 k rich
  constructor
  · rintro ⟨p,c⟩
    apply fun d => (law.mp d).2
    refine ⟨fun _ => 0,fun w _ => p w,?_⟩
    exact fun _ _ i _ x y h => c i x y ((equalRec p x y i).mp h)
  · intro b
    obtain ⟨h,f,t⟩ := law.mpr ⟨⟨fun _ => 0,fun x y e _ => congrArg a e⟩,b⟩
    let p := fun w => f w (h w)
    exact ⟨p,fun i x y e => t (i+1) trivial i (Nat.lt_succ_self _) x y
      ((equalRec p x y i).mpr e)⟩

theorem executablePath (d : Nat → Nat) (md : RCC16.Mono d) (z : d 0=0) (k : Nat)
    (b : ∀ h, messages (inc d) h ≤ k) :
    ∀ x : Path, Challenge.Selector.incoming d k 0 x < k ∧
      Challenge.Decode.decode d k (Challenge.Selector.incoming d k 0 x)
        (Challenge.Selector.wire d k x) = x := by
  apply Challenge.Decode.exactReleased md z
  exact (infiniteLaw id id _ _ _ (fun x => ⟨x,rfl⟩)).mpr
    ⟨⟨fun _ => 0,fun _ _ e _ => e⟩,b⟩
end Joint
