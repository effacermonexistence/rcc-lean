import Frontier
namespace Reduction
open ReadGame Panel
variable {W I Y : Type} [DecidableEq Y] (C : System W I Y)
abbrev Word (I Y : Type) := I → Option Y
abbrev Catalog (W I Y : Type) := W → Word I Y → Prop

-- Cost of one location for a fixed answer sheet.
def err (x : W) (v : Word I Y) (j : I) :=
  match v j with
  | none => 0
  | some a => miss (C.read j x) a
def hole (v : Word I Y) (j : I) : Nat := if (v j).isSome then 0 else 1

def expand (b h : Nat) (s : List I) (l : W → Nat) : Catalog W I Y :=
  fun x v => l x + weight (err C x v) s ≤ b ∧ weight (hole v) s ≤ h

-- A clean deterministic lookup on complete words, with no damage budget
-- in the recursion. Repeated lookups would return the same symbol.
def slice (D : Catalog W I Y) (i : I) (r : Option Y) : Catalog W I Y :=
  fun w v => D w v ∧ v i=r
def uniform (D : Catalog W I Y) :=
  ∀ x y v w, D x v → D y w → C.value x=C.value y
def lookup : Nat → List I → Catalog W I Y → Prop
  | 0,_,D => uniform C D
  | m+1,s,D => uniform C D ∨
    ∃ i u, s.Perm (i::u) ∧ ∀ r, lookup m u (slice D i r)

def projects (b h : Nat) (s : List I) (l : W → Nat) (D : Catalog W I Y) :=
  ∀ x v, (∃ w, D x w ∧ ∀ i ∈ s, w i=v i) ↔ expand C b h s l x v

variable {D : Catalog W I Y} {s u : List I} {i : I} {l : W → Nat} {b h m : Nat}

theorem agree {v w : Word I Y} (x : W) (a : ∀ i ∈ s, w i=v i) :
    weight (err C x w) s=weight (err C x v) s ∧ weight (hole w) s=weight (hole v) s := by
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons j t ih =>
    have r := a j (by simp)
    have e : err C x w j=err C x v j := by unfold err;rw [r]
    have f : hole w j=hole v j := by unfold hole;rw [r]
    obtain ⟨k,z⟩ := ih (fun i m => a i (by simp [m]))
    simp only [weight,e,f,k,z,and_self]

theorem start (b h : Nat) (s : List I) (l : W → Nat) :
    projects C b h s l (expand C b h s l) := by
  intro x v
  constructor
  · rintro ⟨w,k,p⟩
    obtain ⟨a,t⟩ := agree C x p
    unfold expand at k ⊢
    rwa [a,t] at k
  exact fun r => ⟨v,r,fun _ _ => rfl⟩

theorem existsWord (r : projects C b h s l D) (x : W) :
    (∃ v, D x v) ↔ l x≤b := by
  constructor
  · rintro ⟨w,k⟩
    have a := ((r x w).mp ⟨_,k,fun _ _ => rfl⟩).1
    omega
  intro a
  let v := fun i => some (C.read i x)
  have truth (t : List I) : weight (err C x v) t=0 ∧ weight (hole v) t=0 := by
    induction t with
    | nil => exact ⟨rfl,rfl⟩
    | cons i t ih =>
      rw [weight,weight,ih.1,ih.2]
      simp [err,miss,hole,v]
  obtain ⟨w,k,_⟩ := (r x v).mpr (by simp [expand,(truth s).1,(truth s).2,a])
  exact ⟨w,k⟩

theorem terminal (r : projects C b h s l D) :
    uniform C D ↔ close C b l := by
  constructor
  · intro f x y hx hy
    obtain ⟨w,p⟩ := (existsWord C r x).mpr hx
    obtain ⟨z,q⟩ := (existsWord C r y).mpr hy
    exact f x y w z p q
  exact fun k x y v w a e => k x y ((existsWord C r x).mp ⟨_,a⟩)
    ((existsWord C r y).mp ⟨_,e⟩)

theorem update (r : projects C b h s l D) (nd : s.Nodup) (p : s.Perm (i::u))
    (a : Option Y) (valid : a=none → 0<h) :
    projects C b (if a.isSome then h else h-1) u
      (match a with | none => l | some y => bump C l i y) (slice D i a) := by
  classical
  intro x v
  let w := fun j => if j=i then a else v j
  have hd : w i=a := if_pos rfl
  have eq : ∀ j ∈ u, w j=v j := by
    intro j m
    exact if_neg (by rintro rfl;exact (List.nodup_cons.mp (p.nodup_iff.mp nd)).1 m)
  have co : (∃ z, slice D i a x z ∧ ∀ j ∈ u, z j=v j) ↔
      ∃ z, D x z ∧ ∀ j ∈ s, z j=w j := by
    constructor
    · rintro ⟨z,⟨k,e⟩,f⟩
      refine ⟨z,k,?_⟩
      intro j m
      rcases List.mem_cons.mp (p.mem_iff.mp m) with rfl|m
      · exact e.trans hd.symm
      exact (f j m).trans (eq j m).symm
    rintro ⟨z,k,f⟩
    exact ⟨z,⟨k,(f i (p.mem_iff.mpr (by simp))).trans hd⟩,
      fun j m => (f j (p.mem_iff.mpr (by simp [m]))).trans (eq j m)⟩
  rw [co,r]
  obtain ⟨a1,a2⟩ := agree C x eq
  unfold expand
  rw [weightPerm _ p,weightPerm (hole w) p,weight,weight,a1,a2]
  cases a with
  | none =>
    have := valid rfl
    have k : err C x w i=0 := by simp [err,hd]
    have j : hole w i=1 := by simp [hole,hd]
    rw [k,j];simp;omega
  | some y =>
    have k : err C x w i=miss (C.read i x) y := by simp [err,hd]
    have j : hole w i=0 := by simp [hole,hd]
    rw [k,j];simp [bump];omega

theorem emptyErase (r : projects C b 0 s l D) (p : s.Perm (i::u)) (m : Nat) :
    lookup C m u (slice D i none) := by
  have z : uniform C (slice D i none) := by
    rintro x y v w ⟨a,e⟩ _
    have k := ((r x v).mp ⟨_,a,fun _ _ => rfl⟩).2
    rw [weightPerm _ p,weight] at k
    have : hole v i=1 := by simp [hole,e]
    omega
  cases m with
  | zero => exact z
  | succ _ => exact .inl z

theorem preservation (r : projects C b h s l D) (nd : s.Nodup) (m : Nat) :
    lookup C m s D ↔ win C b m s l h := by
  induction m generalizing s l h D with
  | zero => exact terminal C r
  | succ m ih =>
    rw [lookup,win,terminal C r]
    apply or_congr_right
    constructor
    · rintro ⟨i,u,p,f⟩
      have nt := (List.nodup_cons.mp (p.nodup_iff.mp nd)).2
      exact ⟨i,u,p,fun y => (ih (update C r nd p (some y) (fun k => Option.noConfusion k)) nt).mp (f _),
        fun h => (ih (update C r nd p none (fun _ => h)) nt).mp (f _)⟩
    rintro ⟨i,u,p,f,g⟩
    have nt := (List.nodup_cons.mp (p.nodup_iff.mp nd)).2
    refine ⟨i,u,p,?_⟩
    rintro (_|y)
    · by_cases a : 0<h
      · exact (ih (update C r nd p none (fun _ => a)) nt).mpr (g a)
      rw [show h=0 by omega] at r
      exact emptyErase C r p m
    exact (ih (update C r nd p (some y) (fun k => Option.noConfusion k)) nt).mpr (f y)

theorem toDFEP (s : List I) (nd : s.Nodup) (b h m : Nat) :
    can C s b h m ↔ lookup C m s (expand C b h s (fun _ => 0)) :=
  (preservation C (start C b h s (fun _ => 0)) nd m).symm
end Reduction
