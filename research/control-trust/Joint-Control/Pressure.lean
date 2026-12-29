/- Finite obstruction by counting residual words. Independent of logarithm
bounds, and of the historical no-waste lemma. -/
namespace RCC15.Pressure

def fan (bit : Bool) : Nat := if bit then 3 else 1
def digit (bit : Bool) : Nat := if bit then 1 else 0

inductive Chain : Nat → Nat → List Bool → List Bool → Prop where
  | nil (u) : Chain u u [] []
  | step (x y z b e bs es) : 2*x = fan b*y + digit e →
        Chain y z bs es → Chain x z (b::bs) (e::es)

private theorem strip (n x : Nat) (e : 2^n ∣ 3*x) : 2^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y,eq⟩ := e
    rw [Nat.pow_succ, Nat.mul_right_comm] at eq
    have x2 : x = (x/2)*2 := by omega
    have key : 2^n ∣ 3*(x/2) := ⟨y,by omega⟩
    obtain ⟨z,hz⟩ := ih (x/2) key
    exact ⟨z,by rw [Nat.pow_succ,Nat.mul_right_comm,←hz,←x2]⟩

theorem residue {x y bs es} (a : Chain x y bs es) (x' y' n)
    (b : Chain x' y' bs es) (h : 2^n ∣ x-x') : 2^(n+es.length) ∣ y-y' := by
  induction a generalizing x' y' n with
  | nil => cases b;exact h
  | step x r y bit e bs es he _ ih =>
    cases b with
    | step _ r' _ _ _ _ _ he' _ =>
      have d : 2^(n+1) ∣ fan bit*(r-r') := by
        rw [Nat.mul_sub,show fan bit*r - fan bit*r' = 2*(x-x') by omega,
          Nat.pow_succ,Nat.mul_comm 2]
        exact Nat.mul_dvd_mul_right h _
      have p : 2^(n+1) ∣ r-r' := by
        cases bit
        · simpa [fan] using d
        · exact strip _ _ d
      rw [List.length_cons,show n+(es.length+1)=n+1+es.length by omega]
      exact ih _ _ _ (by assumption) p

theorem sameEnd {x x' y y' bs es} (a : Chain x y bs es) (b : Chain x' y' bs es)
    (l : y < 2^es.length) (r : y' < 2^es.length) : y=y' := by
  have p := residue a _ _ 0 b (by simp)
  have q := residue b _ _ 0 a (by simp)
  rw [Nat.zero_add] at p q
  by_cases t : y < y'
  · have := Nat.le_of_dvd (show 0 < y'-y by omega) q;omega
  by_cases z : y' < y
  · have := Nat.le_of_dvd (show 0 < y-y' by omega) p;omega
  omega

abbrev Key := List Bool × List Bool
def strings : Nat → List (List Bool)
  | 0 => [[]]
  | l+1 => (strings l).map (false::·) ++ (strings l).map (true::·)
def table (fans : List (List Bool)) (l : Nat) : List Key :=
  fans.flatMap (fun b => (strings l).map (fun w => (b,w)))
def mass (p : Nat) : List Bool → Nat
  | [] => 1
  | b::w => (if b then 1 else p)*mass p w
def ones : List Bool → Nat
  | [] => 0
  | b::w => digit b + ones w
def sum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => f x + sum f xs

private theorem append {α} (f : α → Nat) (a b : List α) :
    sum f (a++b) = sum f a + sum f b := by
  induction a <;> simp_all [sum,Nat.add_assoc]

private theorem mulMap {α β} (f : α → Nat) (g : β → Nat) (h : β → α)
    (v : Nat) (hyp : ∀ i, f (h i)=v*g i) (xs : List β) :
    sum f (xs.map h)=v*sum g xs := by
  induction xs <;> simp_all [sum,Nat.mul_add]

theorem massAll (p l : Nat) :
    sum (mass p) (strings l) = (p+1)^l := by
  induction l with
  | zero => rfl
  | succ n ih =>
    rw [strings,append,mulMap (mass p) (mass p) (false::·) p (fun _ => rfl),
      mulMap (mass p) (mass p) (true::·) 1 (fun _ => rfl),ih,←Nat.add_mul,Nat.pow_succ,Nat.mul_comm]

def weight (p : Nat) (x : Key) := mass p x.2

theorem total (p l : Nat) (fans : List (List Bool)) :
    sum (weight p) (table fans l) = fans.length*(p+1)^l := by
  induction fans with
  | nil => simp [table,sum]
  | cons x xs ih =>
    unfold table at *
    rw [List.flatMap_cons,append,ih,mulMap (weight p) (mass p) (fun w => (x,w)) 1 (fun _ => (Nat.one_mul _).symm),
      massAll,Nat.one_mul,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem erase (f : Key → Nat) (x : Key) (xs : List Key) (m : x ∈ xs) :
    sum f xs = f x + sum f (xs.erase x) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases e : a=x
    · subst a;rw [List.erase_cons_head,sum]
    · rw [List.erase_cons_tail (by simpa using e),sum,sum,
          ih ((List.mem_cons.mp m).resolve_left (Ne.symm e)),Nat.add_left_comm]

theorem subset (f : Key → Nat) (xs ys : List Key) (n : xs.Nodup)
    (h : ∀ x ∈ xs, x ∈ ys) : sum f xs ≤ sum f ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    rw [erase f x ys (h _ (.head _)),sum]
    exact Nat.add_le_add_left (ih _ b (fun z hz =>
      (List.mem_erase_of_ne (show z ≠ x from fun eq => a (eq ▸ hz))).mpr
        (h _ (List.mem_cons_of_mem _ hz)))) _

private theorem expMass (p : Nat) (w : List Bool) :
    mass p w = p^(w.length-ones w) ∧ ones w ≤ w.length := by
  induction w with
  | nil => simp [ones,mass]
  | cons b w ih =>
    cases b
    · simp only [mass,ones,digit,Bool.false_eq_true,↓reduceIte, List.length_cons,
        Nat.zero_add,ih.1]
      rw [show w.length+1-ones w = w.length-ones w+1 by omega,Nat.pow_succ,Nat.mul_comm]
      omega
    · simp [mass,ones,digit,ih.1,Nat.add_comm 1,ih.2]

def paid (k : Key) := ones k.2

private theorem charge (p l s : Nat) (hp : 0 < p) (xs : List Key)
    (le : ∀ x ∈ xs, x.2.length = l) :
    xs.length*s*p^(l-s) ≤ s*sum (weight p) xs + sum paid xs*p^(l-s) := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih =>
    have rest := ih (fun x h => le _ (.tail _ h))
    have step : s*p^(l-s) ≤ s*weight p a + paid a*p^(l-s) := by
      by_cases z : ones a.2 ≤ s
      · have q : p^(l-s) ≤ weight p a := by
          unfold weight
          rw [(expMass p a.2).1,le _ (.head _)]
          exact Nat.pow_le_pow_right hp (by omega)
        exact Nat.le_trans (Nat.mul_le_mul_left s q) (Nat.le_add_right _ _)
      · exact Nat.le_trans (Nat.mul_le_mul_right _ (show s ≤ paid a by unfold paid;omega))
          (Nat.le_add_left _ _)
    rw [List.length_cons,Nat.succ_mul,Nat.add_mul,sum,sum,Nat.mul_add,Nat.add_mul]
    omega

private theorem memWords (w : List Bool) : w ∈ strings w.length := by
  induction w with
  | nil => simp [strings]
  | cons b w ih =>
    rw [List.length_cons,strings,List.mem_append]
    cases b
    · exact .inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

structure Block where
  start : Nat
  finish : Nat
  key : Key
  relation : Chain start finish key.1 key.2

theorem pressure (p l s : Nat) (hp : 0 < p) (fans : List (List Bool)) (xs : List Block)
    (len : ∀ x ∈ xs, x.key.2.length = l)
    (small : ∀ x ∈ xs, x.finish < 2^l)
    (allowed : ∀ x ∈ xs, x.key.1 ∈ fans)
    (diff : xs.Pairwise fun x y => x.finish ≠ y.finish)
    (enough : 2*(fans.length*(p+1)^l) ≤ xs.length*p^(l-s)) :
    xs.length*s ≤ 2*sum paid (xs.map Block.key) := by
  have nd : (xs.map Block.key).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ diff
    intro a b ha hb ne eq
    apply ne
    have d := a.relation
    rw [eq] at d
    exact sameEnd d b.relation (by rw [len _ hb];exact small _ ha)
      (by rw [len _ hb];exact small _ hb)
  have l' (x) (h : x ∈ xs.map Block.key) : x.2.length = l := by
    obtain ⟨z,e,rfl⟩ := List.mem_map.mp h
    exact len _ e
  have sub (x) (h : x ∈ xs.map Block.key) : x ∈ table fans l := by
    obtain ⟨z,e,rfl⟩ := List.mem_map.mp h
    exact List.mem_flatMap.mpr ⟨_,allowed _ e,List.mem_map.mpr
      ⟨z.key.2,by rw [←len _ e];exact memWords _,rfl⟩⟩
  have a := charge p l s hp (xs.map Block.key) l'
  rw [List.length_map] at a
  have c := subset (weight p) _ _ nd sub
  rw [total] at c
  have d := Nat.mul_le_mul_left s (show 2*sum (weight p) (xs.map Block.key) ≤
    xs.length*p^(l-s) by omega)
  rw [Nat.mul_left_comm s 2,←Nat.mul_assoc s,Nat.mul_comm s xs.length] at d
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=l-s) hp)
  rw [Nat.mul_assoc 2]
  omega
end RCC15.Pressure

#print axioms RCC15.Pressure.residue
#print axioms RCC15.Pressure.sameEnd
#print axioms RCC15.Pressure.massAll
#print axioms RCC15.Pressure.total
#print axioms RCC15.Pressure.subset
#print axioms RCC15.Pressure.pressure
