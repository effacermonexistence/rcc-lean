import ScopeCut
namespace LongCycle
open BlindFleet ScopeCut SegmentRule VersionRead

-- Each mode works by itself in one slot. The two possible schedules
-- are cycles of lengths h and h+1. One orientation of the hidden pair
-- separates only when both cycles reach their special state.
def left (h k : Nat) := (k+1)%h
def right (h k : Nat) := h+(k+1)%(h+1)
def next (h s : Nat) := if s<h then (s+1)%h else h+(s-h+1)%(h+1)
def profile (h s : Nat) :=
  if s<h then minimal (if s=0 then 2 else 1) 0
  else minimal 5 (if s=h then 1 else 2)
def cycles (h : Nat) : Graph where
  count := h+(h+1)
  starts s := s=left h 0 ∨ s=right h 0
  edge i j := j=next h i
  mode := profile h
  width := 1

theorem rings (h : Nat) (p : 0<h) :
    valid (cycles h) (left h) ∧ valid (cycles h) (right h) := by
  constructor
  · refine ⟨Or.inl rfl,?_⟩
    intro k
    have t : left h k < h := Nat.mod_lt _ p
    refine ⟨show left h k<h+(h+1) by omega,?_⟩
    change left h (k+1)=next h (left h k)
    rw [next,if_pos t];unfold left;rw [Nat.mod_add_mod]
  refine ⟨Or.inr rfl,?_⟩
  intro k
  have t : (k+1)%(h+1)<h+1 := Nat.mod_lt _ (by omega)
  have u : ¬right h k<h := by unfold right;omega
  refine ⟨show right h k<h+(h+1) by unfold right;omega,?_⟩
  change right h (k+1)=next h (right h k)
  rw [next,if_neg u];unfold right;rw [Nat.add_sub_cancel_left,Nat.mod_add_mod]

theorem only (h : Nat) (p : 0<h) (w : Walk) (v : valid (cycles h) w) :
    w=left h ∨ w=right h := by
  have uniq (q : Walk) (u : valid (cycles h) q) (eq : w 0=q 0) : w=q := by
    funext k
    induction k with
    | zero => exact eq
    | succ k ih =>
      have a : w (k+1)=next h (w k) := (v.2 k).2
      have b : q (k+1)=next h (q k) := (u.2 k).2
      rw [a,b,ih]
  exact Or.imp (uniq _ (rings h p).1) (uniq _ (rings h p).2) v.1

theorem meeting (h k : Nat) (p : 0<h) :
    test (cycles h) (left h) (right h) k ↔ h∣k+1 ∧ h+1∣k+1 := by
  have t : left h k < h := Nat.mod_lt _ p
  have u : ¬right h k<h := by unfold right;omega
  change distinguishes (profile h (left h k)) (profile h (right h k)) 1 ↔ _
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  have e : ((k+1)%(h+1)=0) ↔ right h k=h := by unfold right;omega
  rw [e]
  change _ ↔ left h k=0 ∧ _
  simp only [profile,if_pos t,if_neg u]
  by_cases a : left h k=0 <;> by_cases b : right h k=h <;>
    simp only [a,b,if_true,if_false,not_false_eq_true,and_self,false_and,true_and,and_false] <;>
    unfold distinguishes gap <;> decide

theorem firstMeeting (h t : Nat) (s : 0<t) (a : h∣t) (b : h+1∣t) :
    h*(h+1)≤t := by
  obtain ⟨n,rfl⟩ := b
  have z : 0<n := by
    apply Nat.pos_of_ne_zero;intro y;rw [y,Nat.mul_zero] at s;omega
  rw [Nat.succ_mul] at a
  have v : h∣n := (Nat.dvd_add_iff_right (Nat.dvd_mul_right h n)).mpr a
  rw [Nat.mul_comm h]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd z v)

theorem delay (h n : Nat) (p : 0<h) :
    works (fun _ => 1) (initial (cycles h) n) ↔ h*(h+1)≤n := by
  change works (fun _ => (cycles h).width) (initial (cycles h) n) ↔ _
  rw [atN]
  constructor
  · intro good
    obtain ⟨k,u,v⟩ := good _ _ (rings h p).1 (rings h p).2
    obtain ⟨a,b⟩ := (meeting h k p).mp v
    exact Nat.le_trans (firstMeeting h _ (by omega) a b) u
  intro high x y a b
  have live : 0<h*(h+1) := Nat.mul_pos p (by omega)
  let k := h*(h+1)-1
  have eq : k+1=h*(h+1) := by unfold k;omega
  have t : left h k = 0 := (Nat.dvd_iff_mod_eq_zero.mp
      (show h∣k+1 by rw [eq];exact Nat.dvd_mul_right ..))
  have u : right h k=h := by
    have z := Nat.dvd_iff_mod_eq_zero.mp (show h+1∣k+1 by rw [eq];exact Nat.dvd_mul_left ..)
    unfold right;rw [z,Nat.add_zero]
  refine ⟨k,by omega,?_⟩
  have l : profile h (left h k)=minimal 2 0 := by simp [t,profile,p]
  have r : profile h (right h k)=minimal 5 1 := by simp [u,profile]
  change distinguishes (profile h (x k)) (profile h (y k)) 1
  rcases only h p x a with rfl|rfl <;> rcases only h p y b with rfl|rfl <;>
    simp only [l,r] <;> unfold distinguishes gap <;> decide
end LongCycle
