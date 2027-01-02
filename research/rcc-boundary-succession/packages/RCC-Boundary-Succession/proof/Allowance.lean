import Recharter

namespace Charter
namespace Clock
variable {S I A O : Type} (D : Frame S I A O) (H : Nat)

noncomputable def advance (x : S) (k : Nat) (y : S) : Nat := by
  classical
  exact if D.debt x ∧ D.debt y then k-1 else H

def legal (x : S) (k : Nat) := k≤H ∧ (D.debt x → 0<k)
def moves (X : S → Nat → Prop) (x : S) (k : Nat) (i : I) (a : A) :=
  (∃ o y, D.env x i a o y) ∧ ∀ o y, D.env x i a o y →
    D.duty x i a o y ∧ X y (advance D H x k y)

-- A clock-indexed controller may use different rules at the same nominal
-- state when the outstanding human request has a different residual budget.
def closed (X : S → Nat → Prop) (M : S → Nat → I → A → Prop) :=
  ∀ x k, X x k → legal D H x k ∧ ∀ i, (∃ a, M x k i a) ∧
    ∀ a, M x k i a → moves D H X x k i a

def viable (x : S) (k : Nat) := ∃ X M, X x k ∧ closed D H X M
def permit (x : S) (k : Nat) (i : I) (a : A) :=
  moves D H (viable D H) x k i a

theorem dominant {X M} (b : closed D H X M) {x k} (v : X x k) (i a)
    (w : M x k i a) : permit D H x k i a := by
  obtain ⟨e,t⟩ := ((b _ _ v).2 i).2 a w
  exact ⟨e,fun o y h => ⟨(t _ _ h).1,X,M,(t _ _ h).2,b⟩⟩

theorem greatest : closed D H (viable D H) (permit D H) := by
  rintro x k ⟨X,M,v,b⟩
  refine ⟨(b _ _ v).1,?_⟩
  intro i
  obtain ⟨a,e⟩ := ((b _ _ v).2 i).1
  exact ⟨⟨_,dominant D H b v i a e⟩,fun _ h => h⟩

theorem inherits {X M} (b : closed D H X M) {x k i a o y}
    (v : X x k) (e : M x k i a) (t : D.env x i a o y)
    (dx : D.debt x) (dy : D.debt y) :
    X y (k-1) ∧ 0<k-1 ∧ k-1<k := by
  have q := ((((b _ _ v).2 i).2 a e).2 o y t).2
  rw [advance,if_pos ⟨dx,dy⟩] at q
  have u := (b _ _ q).1.2 dy
  exact ⟨q,u,by omega⟩

-- There is no need to pay for a larger clock to get a first winning rule.
-- Take the LEAST available credit at each state, not a fresh H on each visit.
theorem pick {X M s} (b : closed D H X M) (v : X s H) :
    ∃ r : S → Nat, cert D (fun x => M x (r x)) s H (fun x => ∃ k, X x k) r := by
  classical
  have choose (x) : ∃ n, (∃ k, X x k) → X x n ∧ ∀ k, X x k → n≤k := by
    by_cases p : ∃ k, X x k
    · obtain ⟨j,h⟩ := Nine.TDR.least _ p
      exact ⟨j,fun _ => h⟩
    exact ⟨0,fun e => False.elim (p e)⟩
  let r := fun x => Classical.choose (choose x)
  refine ⟨r,⟨_,v⟩,?_⟩
  intro x p
  have u : X x (r x) := (Classical.choose_spec (choose x) p).1
  obtain ⟨g,d⟩ := b x _ u
  refine ⟨?_,g.1,g.2,?_⟩
  · intro i
    refine ⟨(d i).1,?_⟩
    intro a h
    obtain ⟨l,q⟩ := (d i).2 a h
    exact ⟨l,fun o y e => (q o y e).1⟩
  rintro y ⟨i,a,o,e,t⟩
  have k := (((d i).2 a e).2 o y t).2
  refine ⟨⟨_,k⟩,?_⟩
  intro dx dy
  obtain ⟨c,_,l⟩ := inherits D H b u e t dx dy
  exact Nat.lt_of_le_of_lt ((Classical.choose_spec (choose y) ⟨_,c⟩).2 _ c) l

theorem embed {X F s r} (b : cert D F s H X r) :
    closed D H (fun x k => X x ∧ r x≤k ∧ k≤H) (fun x _ => F x) := by
  rintro x k ⟨v,l,n⟩
  obtain ⟨c,_,g,f⟩ := b.2 x v
  refine ⟨⟨n,fun t => Nat.lt_of_lt_of_le (g t) l⟩,?_⟩
  intro i
  refine ⟨(c i).1,?_⟩
  intro a e
  obtain ⟨t,q⟩ := (c i).2 a e
  refine ⟨t,?_⟩
  intro o y h
  obtain ⟨vy,d⟩ := f y ⟨_,_,_,e,h⟩
  have cap := (b.2 y vy).2.1
  refine ⟨q _ _ h,vy,?_⟩
  rw [advance]
  split
  · rename_i a'
    have := d a'.1 a'.2
    omega
  exact ⟨cap,Nat.le_refl _⟩

theorem fixedIff (s : S) (F : Menu S I A) :
    control D F s H ↔ ∃ X, X s H ∧ closed D H X (fun x _ => F x) := by
  constructor
  · intro t
    obtain ⟨X,r,b⟩ := (successionIff ..).mp t
    exact ⟨_,⟨b.1,(b.2 _ b.1).2.1,Nat.le_refl _⟩,embed D H b⟩
  rintro ⟨X,v,b⟩
  obtain ⟨r,k⟩ := pick D H b v
  exact sound D F k

theorem existsIff (s : S) :
    (∃ F, control D F s H) ↔ viable D H s H := by
  constructor
  · rintro ⟨F,t⟩
    obtain ⟨X,v,b⟩ := (fixedIff D H s F).mp t
    exact ⟨X,_,v,b⟩
  rintro ⟨X,M,v,b⟩
  obtain ⟨r,k⟩ := pick D H b v
  exact ⟨_,sound D _ k⟩
end Clock
end Charter
