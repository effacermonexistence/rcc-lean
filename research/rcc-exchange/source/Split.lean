import Combine
namespace Routes
-- One surviving route w. Each attempt is idempotent and addresses one
-- route. A clean probe can distinguish membership in any subset.
inductive Tree
 | run (xs : List Nat)
 | probe (q : Nat → Bool) (yes no : Tree)
def budget : Tree → Nat → Nat → Prop
 | .run xs,_,n => xs.length ≤ n
 | .probe ..,0,_ => False
 | .probe _ l r,m+1,n => budget l m n ∧ budget r m n
def execute : Tree → Nat → List Nat
 | .run xs,_ => xs
 | .probe q l r,w => if q w then execute l w else execute r w
def flat : Tree → List Nat
 | .run xs => xs
 | .probe _ l r => flat l ++ flat r
def solve (S : List Nat) (m n : Nat) :=
  ∃ t, budget t m n ∧ ∀ w ∈ S, w ∈ execute t w

theorem cover (t : Tree) (w : Nat) (h : w ∈ execute t w) : w ∈ flat t := by
  induction t with
  | run _ => exact h
  | probe q l r a b =>
    rw [flat,List.mem_append]
    rw [execute] at h
    split at h
    · exact .inl (a h)
    · exact .inr (b h)

theorem capacity (t : Tree) (m n : Nat) (h : budget t m n) :
    (flat t).length ≤ 2^m*n := by
  induction t generalizing m with
  | run xs =>
    exact Nat.le_trans (show xs.length ≤ n from h) (Nat.le_mul_of_pos_left n (by exact Nat.two_pow_pos _))
  | probe q l r a b =>
    cases m with
    | zero => exact False.elim h
    | succ m =>
      have u := a m h.1
      have v := b m h.2
      rw [flat,List.length_append,Nat.pow_succ,Nat.mul_comm (2^m) 2,Nat.mul_assoc]
      omega

theorem build (S : List Nat) (m n : Nat) (h : S.length ≤ 2^m*n) : solve S m n := by
  induction m generalizing S with
  | zero =>
    simp at h
    exact ⟨.run S,h,fun _ a => a⟩
  | succ m ih =>
    let k := 2^m*n
    rw [Nat.pow_succ,Nat.mul_comm (2^m) 2,Nat.mul_assoc] at h
    obtain ⟨l,a,x⟩ := ih (S.take k) (by rw [List.length_take]; exact Nat.min_le_left _ _)
    obtain ⟨r,b,y⟩ := ih (S.drop k) (by rw [List.length_drop];unfold k;omega)
    refine ⟨.probe (fun w => decide (w ∈ S.take k)) l r,⟨a,b⟩,?_⟩
    intro w u
    rw [execute]
    split
    · next v => exact x w (of_decide_eq_true v)
    · next v =>
      apply y
      rw [←List.take_append_drop k S,List.mem_append] at u
      exact u.resolve_left (fun t => v (decide_eq_true t))

theorem frontier (S : List Nat) (d : S.Nodup) (m n : Nat) :
    solve S m n ↔ S.length ≤ 2^m*n := by
  constructor
  · rintro ⟨t,b,h⟩
    have sub : S ⊆ flat t := fun {w} k => cover t w (h w k)
    exact Nat.le_trans (Mobile.shorter d sub) (capacity t m n b)
  exact build S m n

-- The physical interpretation of a leaf: all but w are persistently failed.
def broken (S : List Nat) (w : Nat) := S.filter (fun j => decide (j ≠ w))
def issued (S xs : List Nat) := (xs.filter (fun j => decide (j ∈ S))).map (fun j => [j])
theorem physical (S xs : List Nat) (w : Nat) (h : w ∈ S) :
    (∀ y, Causal.Latch (broken S w) 0 (issued S xs) false y → y=true) ↔ w∈xs := by
  have fails : Mobile.fits (broken S w) 0 (issued S xs) ↔ w ∉ xs := by
    constructor
    · intro f m
      have mem : [w] ∈ issued S xs := List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨m,decide_eq_true h⟩,rfl⟩
      obtain ⟨l,t,c⟩ := f _ mem
      have e : l=[] := List.eq_nil_of_length_eq_zero (by omega)
      have u := c (List.mem_cons_self ..)
      simp [e,broken] at u
    · intro no r u
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp u
      obtain ⟨x,v⟩ := List.mem_filter.mp m
      have q : i≠w := fun a => no (a ▸ x)
      refine ⟨[],by decide,?_⟩
      intro j z
      simp at z
      subst j
      simp [broken,q,of_decide_eq_true v]
  constructor
  · intro k
    exact Classical.byContradiction (fun b => Bool.false_ne_true (k _ ((Causal.fails ..).mpr (fails.mpr b))))
  · rintro m (_|_) u
    · exact False.elim ((fails.mp ((Causal.fails ..).mp u)) m)
    · rfl

theorem actual (S : List Nat) (d : S.Nodup) (m n : Nat) :
    (∃ t, budget t m n ∧ ∀ w ∈ S, ∀ y,
      Causal.Latch (broken S w) 0 (issued S (execute t w)) false y → y=true) ↔ S.length ≤ 2^m*n := by
  rw [←frontier S d]
  exact ⟨fun ⟨t,u,h⟩ => ⟨t,u,fun w x => (physical _ _ _ x).mp (h w x)⟩,
    fun ⟨t,u,h⟩ => ⟨t,u,fun w x => (physical _ _ _ x).mpr (h w x)⟩⟩

def afford (S : List Nat) (u v c : Nat) :=
  ∃ m n, solve S m n ∧ u*m + v*n ≤ c

theorem price (S : List Nat) (d : S.Nodup) (u v c : Nat) :
    afford S u v c ↔ ∃ m, u*m+v*((S.length+2^m-1)/2^m) ≤ c := by
  have eq (m n : Nat) : (S.length+2^m-1)/2^m ≤ n ↔ S.length ≤ 2^m*n := by
    have hp := Nat.two_pow_pos m
    rw [Nat.div_le_iff_le_mul hp,Nat.mul_comm n]
    omega
  constructor
  · rintro ⟨m,n,f,e⟩
    exact ⟨m,Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left v
      ((eq m n).mpr ((frontier _ d m n).mp f))) _) e⟩
  · rintro ⟨m,h⟩
    exact ⟨m,_,(frontier _ d m _).mpr ((eq m _).mp (Nat.le_refl _)),h⟩

theorem example16 (c : Nat) : afford (List.range 16) 3 2 c ↔ 13≤c := by
  constructor
  · rintro ⟨m,n,s,h⟩
    have l := (frontier _ List.nodup_range m n).mp s
    rw [List.length_range] at l
    by_cases b : m≤4
    · have t : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl <;> (simp at l <;> omega)
    omega
  · intro h
    exact ⟨3,2,(frontier _ List.nodup_range ..).mpr (by decide),h⟩
end Routes
