import Results
/- Endogenous first pulse, then any fixed revelation tree. Pulses have exactly
   the inherited service and harm semantics. The chosen pulse also selects
   the future signal structure. The controller cannot see the hot lane. -/
namespace JointSwitch
open Reveal Reveal.Tree
variable {I : Type} [DecidableEq I]

def Alone (P : Tree I) (n : I → Nat) (h : Nat) :=
  ∃ i p, P.protects (give i n) (h+1) p
def Shared (S : Tree I) (n : I → Nat) (h : Nat) :=
  ∃ p,S.protects (trim 1 n) h p

-- Link the residual parameterization back to full words, including the first action.
theorem firstPrivate (P : Tree I) (n : I → Nat) (h : Nat) :
    Alone P n h ↔ ∃ j p,∀ i z,P.Route i z →
      Drain.Code.useful (some j :: play p z) (n i) (h+1) i := by
  simp only [Alone,protects,soloPulse,give]
theorem firstShared (S : Tree I) (n : I → Nat) (h : Nat) :
    Shared S n h ↔ ∃ p,∀ i z,S.Route i z →
      Drain.Code.useful (none :: play p z) (n i) (h+1) i := by
  simp only [Shared,protects,boost,trim]

theorem perChoice (P : I → Tree I) (n : I → Nat) (h : Nat)
    (un : ∀ i,(P i).simple) (time : ∀ i,h+1 ≤ (P i).room) :
    (∃ i p,(P i).protects (give i n) (h+1) p) ↔
    ∃ i,((P i).drop (h+1)).debt (give i (trim (h+1) n)) = 0 := by
  apply exists_congr
  intro i
  have e : ((P i).drop (h+1)).simple := fun j => by rw [dropOcc];exact un i j
  have comm : trim (h+1) (give i n) = give i (trim (h+1) n) := by
    funext j;simp only [trim,give];split <;> omega
  rw [physical,normalize _ _ _ (time i),exactSolo e,comm]

theorem credit (P : Tree I) (n : I → Nat) :
    (∃ i,P.debt (give i n)=0) → P.simple → P.debt n ≤ 1 := by
  rintro ⟨i,d⟩ s
  have := loss P n i
  have := s i
  omega
theorem aloneIff [Nonempty I] {P : Tree I} (n : I → Nat) (h : Nat)
    (un : P.simple) (time : h+1 ≤ P.room) :
    Alone P n h ↔ (P.drop (h+1)).debt (trim (h+1) n) ≤ 1 := by
  unfold Alone
  rw [perChoice (fun _ => P) n h (fun _ => un) (fun _ => time)]
  constructor
  · exact fun v => credit _ _ v (fun j => by rw [dropOcc];exact un j)
  intro v
  by_cases a : 0 < (P.drop (h+1)).debt (trim (h+1) n)
  · obtain ⟨i,b⟩ := settle _ _ a
    exact ⟨i,by omega⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨i,by have := lessDebt (P.drop (h+1)) (trim (h+1) n) i;omega⟩

theorem sharedIff {S : Tree I} (n : I → Nat) (h : Nat)
    (un : S.simple) (time : h ≤ S.room) :
    Shared S n h ↔ (S.drop h).debt (trim (h+1) n) = 0 := by
  have e : (S.drop h).simple := fun j => by rw [dropOcc];exact un j
  have comm : trim h (trim 1 n) = trim (h+1) n := by funext j;unfold trim;omega
  rw [Shared,physical,normalize _ _ _ time,exactSolo e,comm]

theorem exchangeFails [Nonempty I] {P S : Tree I} (n : I → Nat) (h : Nat)
    (a : P.simple) (b : S.simple) (c : h+1 ≤ P.room) (d : h ≤ S.room) :
    (Alone P n h ∧ ¬Shared S n h) ↔
      (P.drop (h+1)).debt (trim (h+1) n) ≤ 1 ∧
      0 < (S.drop h).debt (trim (h+1) n) := by
  rw [aloneIff n h a c,sharedIff n h b d];omega

-- S can emulate every post-private pulse word on the same latent lane.
-- Sufficient not necessary. In particular equality restores the old exchange.
omit [DecidableEq I] in
def Emulates (S P : Tree I) := ∀ p : Policy I,∃ q : Policy I,
    ∀ i z,S.Route i z → ∃ y,P.Route i y ∧ play p y = play q z

theorem exchangeOfEmulation {S P : Tree I} (m : Emulates S P)
    (n : I → Nat) (h : Nat) (a : Alone P n h) : Shared S n h := by
  obtain ⟨i,p,e⟩ := a
  obtain ⟨r,u⟩ := (physical _ _ _).mpr (swap P n i h ((physical _ _ _).mp ⟨p,e⟩))
  obtain ⟨q,f⟩ := m r
  refine ⟨q,?_⟩
  intro j z h
  obtain ⟨y,rte,k⟩ := f j z h
  rw [←k];exact u j y rte

theorem fixed (P : Tree I) (n : I → Nat) (h : Nat) :
    Alone P n h → Shared P n h := by
  apply exchangeOfEmulation
  exact fun p => ⟨p,fun _ z r => ⟨z,r,rfl⟩⟩

open Reveal.Delay
-- Explicit physical family: indexed private first pulse keeps the sensor alive.
-- A shared first pulse blinds it until AFTER every usable slot.
def early (p : Nat) : Nat → Tree Nat
  | 0 => slots p (.tip 0)
  | n+1 => .fork (early p n) (slots p (.tip (n+1)))
def late (p n : Nat) : Tree Nat := slots p (block 0 n)

theorem earlySupport (n p i : Nat) :
    (early p n).occ i = if i≤n then 1 else 0 := by
  induction n with
  | zero => rw [early,liftOcc,occ];split <;> split <;> omega
  | succ n ih =>
    rw [early,occ,ih,liftOcc,occ];split <;> split <;> split <;> omega
theorem sameSupport (n p i : Nat) : (early p n).occ i = (late p n).occ i := by
  rw [earlySupport,late,liftOcc,interval];simp
theorem earlySimple (n p : Nat) : (early p n).simple := by
  intro i;rw [earlySupport];split <;> omega
theorem lateSimple (n p : Nat) : (late p n).simple := by
  intro i;rw [←sameSupport];exact earlySimple _ _ i
theorem earlyFacts (n p h R : Nat) (e : h≤p) :
    (early p n).room=p ∧
    ((early p n).drop h).debt (fun _ => R)=(n+1)*(R-(p-h)) := by
  induction n with
  | zero =>
    rw [early,slotRoom,room,slotDrop _ _ _ e,slotDebt,debt]
    simp
  | succ n ih =>
    rw [early,room,ih.1,slotRoom,room,drop,debt,ih.2,slotDrop _ _ _ e,slotDebt,debt,
        Nat.succ_mul (n+1)]
    simp

theorem fast (n p b h : Nat) (hp : h+1≤p) :
    Alone (early p (n+1)) (fun _ => b) h ↔ b≤p := by
  rw [aloneIff _ _ (earlySimple _ _) (by rw [(earlyFacts _ _ _ 0 hp).1];exact hp)]
  unfold trim
  rw [(earlyFacts (n+1) p (h+1) (b-(h+1)) hp).2,Nat.succ_mul,Nat.succ_mul]
  constructor
  · omega
  intro m;rw [show b-(h+1)-(p-(h+1))=0 by omega];simp

theorem slow (n p b h : Nat) (hp : h≤p) :
    Shared (late p n) (fun _ => b) h ↔ (n+1)*(b-(h+1))≤p-h := by
  have t : h≤(late p n).room := by rw [late,slotRoom,(blockFacts 0 n 0 0).1];omega
  rw [sharedIff _ _ (lateSimple _ _) t,late,slotDrop _ _ _ hp,slotDebt]
  unfold trim
  rw [(blockFacts 0 n (b-(h+1)) 0).2.2];omega

theorem strictExample :
    Alone (early 2 2) (fun _ => 2) 0 ∧ ¬Shared (late 2 2) (fun _ => 2) 0 := by
  rw [fast 1 2 2 0 (by decide),slow 2 2 2 0 (by decide)];decide

-- Same timing, no report before any remaining action: exchange is restored.
-- One can make the penalty unbounded by scaling the number of hidden lanes.
theorem arbitraryGap (k : Nat) :
    Alone (early 2 (k+2)) (fun _ => 2) 0 ∧
    ¬Shared (late (k+2) (k+2)) (fun _ => 2) 0 ∧
    Shared (late (k+3) (k+2)) (fun _ => 2) 0 := by
  rw [fast (k+1) 2 2 0 (by omega),slow (k+2) (k+2) 2 0 (by omega),
    slow (k+2) (k+3) 2 0 (by omega)]
  simp
end JointSwitch
