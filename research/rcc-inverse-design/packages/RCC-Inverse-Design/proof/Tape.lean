import Sight
namespace Arrow
open Nine.Sep Nine.Bridge Nine.ISEI
abbrev Marks := Nat → Option Bool
abbrev Pair := Bits × Bits
def weave (p : Pair) : Bits :=
  fun t => if t%2=0 then p.1 (t/2) else p.2 (t/2)
def distance (n : Nat) (p q : Pair) := dist (weave p) (weave q) (2*n)

theorem even (p : Pair) (j : Nat) : weave p (2*j)=p.1 j := by
  simp [weave]
theorem odd (p : Pair) (j : Nat) : weave p (2*j+1)=p.2 j := by
  unfold weave
  rw [show (2*j+1)/2=j by omega,if_neg (by omega : (2*j+1)%2≠0)]

theorem decompose (m : Nat) (p q : Pair) :
    distance m p q=dist p.1 q.1 m + dist p.2 q.2 m := by
  unfold distance
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,dist,dist,ih,dist.eq_2 p.1 q.1 m,dist.eq_2 p.2 q.2 m]
    simp only [err,odd,even]
    omega

def seen (r t : Nat) := if r<t then 1 else 0
def cost (k t x y : Nat) := if x=y then 0 else 2*k+seen x t+seen y t

theorem prefixCost {n x y : Nat} (ne : x≠y) (t : Nat) (lt : t≤n) :
    dist (lamp n x) (lamp n y) t=seen x t+seen y t := by
  induction t with
  | zero => simp [dist,seen]
  | succ t ih =>
    rw [dist,ih (by omega)]
    unfold err
    simp only [lamp,Nat.mod_eq_of_lt (by omega : t<n)]
    by_cases a : t=x
    · subst x
      simp [ne,seen]
      split <;> first | omega | (split <;> omega)
    by_cases b : t=y
    · subst y
      simp [a,seen]
      split <;> first | omega | (split <;> omega)
    simp [a,b,seen]
    split <;> split <;> split <;> split <;> omega

theorem window {n x y : Nat} (hx : x<n) (hy : y<n) (k t : Nat) (ht : t<n) :
    dist (lamp n x) (lamp n y) (k*n+t)=cost k t x y := by
  by_cases e : x=y
  · subst y
    unfold cost
    rw [if_pos rfl]
    suffices ∀ j, dist (lamp n x) (lamp n x) j=0 from this _
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [dist,err,ih]
  rw [cost,if_neg e]
  induction k with
  | zero => simpa using prefixCost e t (by omega : t≤n)
  | succ k ih =>
    have eq (r) : skip (lamp n r) n=lamp n r := by
      funext j;simp [skip,lamp,Nat.add_mod_right]
    rw [show (k+1)*n+t=n+(k*n+t) by rw [Nat.succ_mul];omega,join,eq,eq,
        prefixCost e _ (Nat.le_refl n),ih]
    simp only [seen,if_pos hx,if_pos hy];omega

-- One output bit is required even on damaged tapes. A visible hole
-- is not a substitution. Budgets apply to both channels together.
def selects (pos neg : Pair → Prop) (L e s : Nat) :=
  ∃ dec : (Fin (2*L) → Option Bool) → Bool,
    (∀ x z, pos x → faithful (weave x) z (2*L) e s → dec (cue z (2*L))=true) ∧
    (∀ x z, neg x → faithful (weave x) z (2*L) e s → dec (cue z (2*L))=false)

theorem correctIff (pos neg : Pair → Prop) (L e s : Nat) :
    selects pos neg L e s ↔
      ∀ x y, pos x → neg y → 2*e+s<distance L x y := by
  classical
  constructor
  · rintro ⟨dec,p,q⟩ x y a b
    apply Nat.lt_of_not_ge
    intro h
    unfold distance at h
    obtain ⟨z,ix,iy,v⟩ := (overlapIff (weave x) (weave y) (2*L) e e s).mpr (by omega)
    exact Bool.false_ne_true ((q y z b ⟨iy,v⟩).symm.trans (p x z a ⟨ix,v⟩))
  intro sep
  let ok := fun o => ∃ x z, pos x ∧ faithful (weave x) z (2*L) e s ∧ cue z (2*L)=o
  refine ⟨fun o => decide (ok o),fun x z a h => decide_eq_true ⟨x,z,a,h,rfl⟩,?_⟩
  intro y z b k
  simp only [decide_eq_false_iff_not]
  rintro ⟨x,v,a,h,p⟩
  have l := locality (weave x) v z (2*L) p
  have d := (overlapIff (weave x) (weave y) (2*L) e e s).mp
    ⟨z,l.1 ▸ h.1,k.1,k.2⟩
  have m := sep x y a b
  unfold distance at m
  omega
end Arrow
