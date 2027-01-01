import DesignLaw
namespace Limits
open ReadGame

-- No within-answer condition: a true background and one indistinguishable
-- alternative per unread address. The unrestricted lower bound grows with k.
def needles (k : Nat) : System (Option (Fin k)) (Fin k) Bool where
  value x := x.isNone
  read i x := decide (some i=x)

variable {k b h m : Nat}
theorem everyBit {s : List (Fin k)} {l : Option (Fin k) → Nat}
    (w : win (needles k) 0 m s l 0) (bg : l none=0) (r : List (Fin k))
    (uniq : r.Nodup) (live : ∀ i ∈ r, l (some i)=0) : r.length≤m := by
  have closed {a : Option (Fin k) → Nat} (z : close (needles k) 0 a) (e : a none=0)
      (t : List (Fin k)) (u : ∀ i ∈ t, a (some i)=0) : t=[] := by
    cases t with
    | nil => rfl
    | cons i t =>
      have v : true=false := z none (some i) (Nat.le_of_eq e) (Nat.le_of_eq (u i (by simp)))
      contradiction
  induction m generalizing r s l with
  | zero =>
    rw [closed w bg r live];exact Nat.le_refl _
  | succ m ih =>
    rw [win] at w
    rcases w with done'|⟨i,u,_,step,_⟩
    · rw [closed done' bg r live];simp
    have stay (j) (ne : j≠i) (a : j ∈ r) :
        bump (needles k) l i false (some j)=0 := by
      simp [bump,miss,needles,live j a,Ne.symm ne]
    have off : bump (needles k) l i false none=0 := by simp [bump,miss,needles,bg]
    by_cases h : i ∈ r
    · obtain ⟨a,c,e⟩ := List.mem_iff_append.mp h
      have p : r.Perm (i::(a++c)) := e.symm ▸ List.perm_middle
      have v := List.nodup_cons.mp (p.nodup_iff.mp uniq)
      have bound := ih (step false) off (a++c) v.2 (by
        intro j t
        exact stay j (by rintro rfl;exact v.1 t) (p.mem_iff.mpr (by simp [t])))
      rw [p.length_eq,List.length_cons];omega
    have bound := ih (step false) off r uniq (fun j t => stay j (by rintro rfl;contradiction) t)
    omega

theorem noConstant (k : Nat) :
    ∃ s, fixed (needles k) s 0 0 ∧ ∀ m, can (needles k) s 0 0 m → k≤m := by
  let s := Panel.block (fun i : Fin k => i)
  have u : s.Nodup := Panel.separate _ (fun _ _ e => e)
  have mem (i) : i ∈ s := (Panel.member ..).mpr ⟨i,rfl⟩
  refine ⟨s,(fixedIff ..).mpr ?_,?_⟩
  · intro x y d
    apply Nat.pos_of_ne_zero
    intro e
    have z := (aligned ..).mp e
    cases x with
    | none =>
      cases y with
      | none => contradiction
      | some j => simpa [needles] using z j (mem j)
    | some j =>
      cases y with
      | none => simpa [needles] using z j (mem j)
      | some a => exact d rfl
  intro m w
  have e := everyBit w rfl s u (fun _ _ => rfl)
  rwa [Panel.size] at e

-- Without a fork, every query may reveal the answer directly.
def clear : System Bool Nat Bool where
  value x := x
  read _ x := x

theorem plainIff (s : List Nat) (b h m : Nat) :
    can clear s b h m ↔ 2*b+h<min m s.length := by
  have exactDist (x y) (u : List Nat) (ne : clear.value x≠clear.value y) :
      dist clear x y u=u.length := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      have v : clear.read i x≠clear.read i y := ne
      rw [dist,miss,if_neg v,ih,List.length_cons];omega
  constructor
  · intro w
    have e : clear.value false≠clear.value true := by exact Bool.false_ne_true
    have j := noConfusion clear w false true e (Nat.zero_le _) (Nat.zero_le _)
    rw [exactDist _ _ _ e] at j
    simp at j;omega
  intro d
  suffices ∀ t (u : List Nat) (l : Bool → Nat) holes,
      t≤u.length → ∀ v, t≤v → 2*b+holes<l false+l true+t → win clear b v u l holes by
    exact this (min m s.length) s _ h (by omega) m (by omega) (by simpa)
  intro t
  induction t with
  | zero =>
    intro u l k _ v _ r
    have c : close clear b l := by
      intro x y a e
      cases x <;> cases y <;> first | rfl | omega
    cases v with
    | zero => exact c
    | succ _ => exact Or.inl c
  | succ t ih =>
    rintro (_|⟨i,u⟩) l k e (_|v) a r
    all_goals try simp at a e
    all_goals try omega
    rw [win]
    refine Or.inr ⟨i,u,.refl _,?_,?_⟩
    · intro z
      apply ih _ _ _ e _ a
      cases z <;> simp [bump,clear,miss] <;> omega
    exact fun j => ih _ _ _ e _ a (by omega)
end Limits
