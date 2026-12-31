import BridgeLive
import BlackBox
namespace Handoff
open Drain Drain.Machine JointUniversal
variable {W S A O I V Y : Type}
-- Policy fixed before monitoring; internal state stores only its suffix.
-- A check tick is a proof instrument, not progress or a real actuator tick.
abbrev Trip (W A O : Type) := Node W × Controller O A
variable (m : Machine W A O)
def monitor (e : S → W) (B : Belief S) (p : Controller O A) :
    Reality.Plant Unit (Trip W A O) Unit Unit Unit where
  initial _ x := ∃ u,B u ∧ x=(⟨e u.s,u.ticks,u.harm⟩,p)
  view _ _ := ()
  step _ x _ _ y := y=x ∨ ∃ z,m.branch x.1 (x.2 []) z y.1 ∧ y.2=tail x.2 z
  permit _ x _ _ := m.ok x.1 (x.2 [])
theorem fromRun (x : Trip W A O) :
    (∃ k,m.run x.2 x.1 k) → m.ok x.1 (x.2 []) := by
  rintro ⟨_|k,h⟩
  · rw [run] at h;exact ⟨fun _ => h.2,fun a => False.elim (a h.1)⟩
  rw [run] at h;exact h.1

theorem forward (e : S → W) (B : Belief S) (p : Controller O A)
    (b : ∀ u,B u → m.behavior p ⟨e u.s,u.ticks,u.harm⟩) :
    Reality.Safe (monitor m e B p) id () := by
  intro x r j z g
  apply fromRun m x
  clear g z j
  induction r with
  | @root x u =>
    obtain ⟨v,h,rfl⟩ := u
    exact ⟨v.ticks,m.complete _ (Nat.le_refl _) (b v h)⟩
  | @next x _ y _ z ih =>
    rcases z with q|⟨o,h,q⟩
    · rw [q];exact ih
    obtain ⟨_|k,s⟩ := ih
    · rw [run] at s;exact False.elim (h.1 s.1)
    rw [run] at s
    exact ⟨k,by rw [q];exact s.2 o y.1 h⟩

theorem backward (e : S → W) (B : Belief S) (p : Controller O A)
    (h : Reality.Safe (monitor m e B p) id ()) :
    ∀ u,B u → m.behavior p ⟨e u.s,u.ticks,u.harm⟩ := by
  have aux (k) (x : Trip W A O) (r : Reality.Reach (monitor m e B p) id () x)
      (bound : x.1.ticks≤k) : m.run x.2 x.1 k := by
    induction k generalizing x with
    | zero =>
      have ok : m.ok x.1 (x.2 []) := h _ r () x (.inl rfl)
      have quiet : m.quiet x.1.s := by
        apply Classical.byContradiction;intro a
        obtain ⟨o,t,d,c,f⟩ := (ok.2 a).1
        have v := (ok.2 a).2 o t d c f;omega
      rw [run];exact ⟨quiet,ok.1 quiet⟩
    | succ k ih =>
      have ok : m.ok x.1 (x.2 []) := h _ r () x (.inl rfl)
      rw [run];refine ⟨ok,?_⟩
      intro z v t
      have a : Reality.Reach (monitor m e B p) id () (v,tail x.2 z) :=
        .next (e:=()) r (.inr ⟨z,t,rfl⟩)
      obtain ⟨no,d,c,u,j,_⟩ := t
      have w := (ok.2 no).2 z v.s d c u
      exact ih _ a (by dsimp only;omega)
  intro u k
  let x : Trip W A O := (⟨e u.s,u.ticks,u.harm⟩,p)
  exact m.sound (aux u.ticks x (.root ⟨u,k,rfl⟩) (Nat.le_refl _))

def covered (e : S → W) (B : Belief S) :=
  ∃ p,Nonempty (Coverage.Certificate (monitor m e B p) () id Bool)

theorem lift (e : S → W) (B : Belief S) :
    covered m e B ↔ pass m e B := by
  unfold covered pass
  apply exists_congr;intro p
  rw [←Fibers.twoTags]
  exact ⟨backward m e B p,forward m e B p⟩

-- A label on a model is not a guarantee for a different unmodeled world.
-- Same machines, mappings and channel as in movingTransfer.
theorem transfer [Nonempty Y] (ch : BridgeLive.Channel I V S)
    (P : Y → Belief S) (Q : Belief S) (k : Nat) :
    (∀ (T B C : Type) (M : Machine T B C) (e : S → T),
     (∀ y,covered M e (P y)) →
      ∃ t,LocalControl.depth t≤k ∧ BridgeLive.run ch (covered M e) t Q) ↔
    (∃ t,LocalControl.depth t≤k ∧ BridgeLive.run ch (LocalControl.cover P) t Q) := by
  have eq (T B C : Type) (M : Machine T B C) (e : S → T) :
      covered M e = pass M e := funext (fun v => propext (lift M e v))
  simp only [eq]
  exact BridgeLive.movingTransfer ch P Q k
end Handoff
