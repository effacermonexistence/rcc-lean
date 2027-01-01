import Limits
namespace IW.Census
variable {Q O P : Type} {r : Nat}

-- The dual Helly number concerns all Boolean-labeled causal response
-- tables. Relabel the replies by a split injection, not the answers.
def embed (i : O → P) (x : Table Q O) : Table Q P := fun qs q => i (x qs q)
def relabel (i : O → P) : {d : Nat} → Plan Q P Bool d → Plan Q O Bool d
  | _, .done a => .done a
  | _, .ask q k => .ask q (fun z => relabel i (k (i z)))

theorem commute (i : O → P) {d} (p : Plan Q P Bool d) (x : Table Q O) :
    eval (relabel i p) x=eval p (embed i x) := by
  induction p generalizing x with
  | done _ => rfl
  | ask q b ih => exact ih _ (shift x q)

theorem mono (i : O → P) (j : P → O) (rev : ∀ z, j (i z)=z)
    {d m : Nat} (h : helly Q P d m) : helly Q O d m := by
  intro C bad
  let lift := fun x : Example Q O => (embed i x.1,x.2)
  let D := fun y => ∃ x, C x ∧ lift x=y
  have fail : ¬fits d D := by
    rintro ⟨p,ok⟩
    exact bad ⟨relabel i p,fun x a => (commute i p x.1).trans (ok _ ⟨x,a,rfl⟩)⟩
  obtain ⟨f,mem,no⟩ := h _ fail
  let u := fun k => Classical.choose (mem k)
  have e (k) : C (u k) ∧ lift (u k)=f k := Classical.choose_spec (mem k)
  refine ⟨u,fun k => (e k).1,?_⟩
  rintro ⟨p,ok⟩
  apply no
  refine ⟨relabel j p,?_⟩
  rintro y ⟨k,rfl⟩
  rw [←(e k).2,commute]
  have z : embed j (embed i (u k).1)=(u k).1 := funext fun _ => funext fun _ => rev _
  change eval p (embed j (embed i (u k).1))=(u k).2
  rw [z]
  exact ok _ ⟨k,rfl⟩

def sharp (Q O : Type) (d m : Nat) :=
  helly Q O d m ∧ ∀ n, helly Q O d n → m≤n

theorem large (hr : 0<r) (d : Nat) (i : Option Bool → O) (j : O → Option Bool)
    (rev : ∀ z, j (i z)=z) : sharp (Fin r) O d (2*r^d) :=
  ⟨(sameWidth ..).mpr (upper hr (by decide) (leafExact _ Prod.snd (fun _ _ => Iff.rfl)) d),
    fun _ h => (sharpThree hr d).2 _ (mono i j rev h)⟩

-- Even repeated observations of a single possible answer cannot
-- separate conflicting labels. Likewise at zero depth for any alphabet.
theorem constantClass (hr : 0<r) [Nonempty O] (d : Nat)
    (constant : ∀ p : Plan (Fin r) O Bool d, ∀ x y, eval p x=eval p y) :
    sharp (Fin r) O d 2 := by
  have fixed (v : Bool) (n : Nat) :
      ∃ p : Plan (Fin r) O Bool n, ∀ x, eval p x=v := by
    induction n with
    | zero => exact ⟨.done v,fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨p,h⟩ := ih
      exact ⟨.ask ⟨0,hr⟩ (fun _ => p),fun _ => h _⟩
  constructor
  · intro C fail
    have each (v : Bool) : ∃ x, C x ∧ x.2≠v := by
      apply Classical.byContradiction
      intro no
      obtain ⟨p,h⟩ := fixed v d
      apply fail
      refine ⟨p,?_⟩
      intro x hx
      rw [h]
      exact Eq.symm (Classical.byContradiction (fun t => no ⟨x,hx,t⟩))
    obtain ⟨x,a,tx⟩ := each true
    obtain ⟨y,b,ty⟩ := each false
    let f := fun i : Fin 2 => if i.val=0 then x else y
    refine ⟨f,?_,?_⟩
    · intro i
      unfold f
      split <;> assumption
    rintro ⟨p,ok⟩
    have eq := (ok x ⟨0,rfl⟩).symm.trans ((constant p x.1 y.1).trans (ok y ⟨1,rfl⟩))
    cases h : x.2 <;> simp_all
  intro n h
  let t : Table (Fin r) O := fun _ _ => Classical.choice inferInstance
  have fail : ¬fits d (fun _ : Example (Fin r) O => True) := by
    rintro ⟨p,k⟩
    exact Bool.false_ne_true ((k (t,false) trivial).symm.trans (k (t,true) trivial))
  obtain ⟨f,_,bad⟩ := h _ fail
  apply Nat.le_of_not_gt
  intro small
  let b := if a : 0<n then (f ⟨0,a⟩).2 else false
  obtain ⟨p,k⟩ := fixed b d
  apply bad
  refine ⟨p,?_⟩
  rintro _ ⟨z,rfl⟩
  have pos : 0<n := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have ez : (⟨0,pos⟩ : Fin n)=z := Fin.ext (by omega)
  rw [k]
  simp only [b,dif_pos pos,ez]

theorem exactAlphabet (hr : 0<r) (d : Nat) (m : Nat) (hm : 0<m) :
    sharp (Fin r) (Fin m) (d+1)
      (if m=1 then 2 else if m=2 then (r+1)*r^d else 2*r^(d+1)) := by
  by_cases one : m=1
  · subst m
    apply constantClass hr
    intro p x y
    rw [show x=y by exact funext fun _ => funext fun _ => Subsingleton.elim _ _]
  by_cases two : m=2
  · subst m
    let i := fun b : Bool => (if b then 1 else 0 : Fin 2)
    let j := fun v : Fin 2 => decide (v.val=1)
    have a (b) : j (i b)=b := by cases b <;> rfl
    have c (v) : i (j v)=v := by
      by_cases e : v.val=1 <;> simp [i,j,e] <;> exact Fin.ext (by omega)
    exact ⟨mono j i c (sharpTwo hr d).1,fun _ h => (sharpTwo hr d).2 _ (mono i j a h)⟩
  rw [if_neg one,if_neg two]
  let i : Option Bool → Fin m
    | none => ⟨0,by omega⟩
    | some false => ⟨1,by omega⟩
    | some true => ⟨2,by omega⟩
  let j := fun v : Fin m => if v.val=0 then none else some (decide (v.val=2))
  exact large hr _ i j (by intro v;cases v with
    | none => rfl
    | some b => cases b <;> rfl)

theorem depthZero (hr : 0<r) (O : Type) [Nonempty O] :
    sharp (Fin r) O 0 2 := by
  apply constantClass hr
  intro p x y
  cases p;rfl
end IW.Census
