import ProbeTree
namespace ProbeTree
open Poll Assurance BoundedPoll
variable {W Q : Type}
variable (hit : W → Q → Bool)
def fixed : (l : List Q) → Tree Q l.length
 | [] => .leaf
 | i::s => .ask i (fun _ => fixed s)

theorem sumLoss (l : List Q) (w : W) (z : Word l.length) :
    hits hit w l≤errors calm (fixed l) () z + errors hit (fixed l) w z := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    change Word (l.length+1) at z
    have := ih (tail z)
    rw [fixed,errors,errors,hits]
    cases b : hit w i <;> cases z 0 <;> simp [calm,charge] <;> omega

theorem splitLoss (l : List Q) (w : W) (a b : Nat) (h : hits hit w l≤a+b) :
    ∃ z,errors calm (fixed l) () z≤a ∧ errors hit (fixed l) w z≤b := by
  induction l generalizing a b with
  | nil => exact ⟨fun _ => false,Nat.zero_le _,Nat.zero_le _⟩
  | cons i l ih =>
    rw [hits] at h
    let c := hit w i && decide (0<a)
    let x := charge c
    let y := charge (hit w i) - x
    have s : x≤a ∧ y≤b ∧ hits hit w l ≤ a-x+(b-y) := by
      by_cases e : 0<a <;> cases q : hit w i <;> simp [y,x,c,e,q,charge] at h ⊢ <;> omega
    obtain ⟨z,p,r⟩ := ih _ _ s.2.2
    refine ⟨head c z,?_⟩
    have u : tail (head c z)=z := by funext j;simp [head,tail]
    rw [fixed,errors,errors,u,show head c z 0=c from rfl]
    by_cases e : 0<a <;> cases q : hit w i <;>
      simp [y,x,c,e,q,charge,calm] at p r h ⊢ <;> omega

theorem staticIff (a : Nat) (b : W → Nat) (l : List Q) :
    exact hit a b (fixed l) ↔ covers hit (fun w => a+b w) l := by
  rw [criterion]
  constructor
  · intro h w
    apply Nat.lt_of_not_ge;intro v
    obtain ⟨z,s,u⟩ := splitLoss hit l w a (b w) v
    exact Nat.not_lt_of_ge u (h w z s)
  intro g w z p
  have := sumLoss hit l w z;have t := g w;dsimp only at t;omega

def point (w i : Nat) := decide (i=w)
-- No finite tree can positively certify the intact unbounded delayed
-- family by point probes; unsafe alternatives can be as late as desired.
theorem noBound (n a : Nat) (b : Nat → Nat) :
    ¬∃ t : Tree Nat n,exact point a b t := by
  rw [adaptive]
  rintro ⟨l,h,_⟩
  have zero (m : List Nat) (w) (k : m.sum<w) : hits point w m=0 := by
    induction m with
    | nil => rfl
    | cons i m ih =>
      rw [List.sum_cons] at k
      rw [hits,ih (by omega)]
      simp [point,charge,show i≠w by omega]
  have j := h (l.sum+1)
  rw [zero l _ (by omega)] at j
  omega

-- Separate proof for a verifier accepting at a finite but data-dependent time.
def flag (u : Option Nat) (i : Nat) := decide (u=some i)
def finiteYes (accept : Option Nat → Prop) :=
  ∀ x,accept x → ∃ n,∀ y,(∀ i,i<n → flag x i=flag y i) → accept y

theorem noPositive (f : Nat → Bool) (accept : Option Nat → Prop)
    (fin : finiteYes accept) (sound : ∀ w,accept w → Reality.Safe Boundary.delayed f w) :
    ∀ w,¬accept w := by
  intro w h
  have eq := (Boundary.delayedIff f w).mp (sound w h)
  subst w
  obtain ⟨n,k⟩ := fin none h
  have q := k (some n) (by intro i e;simp [flag,Nat.ne_of_gt e])
  exact Option.noConfusion ((Boundary.delayedIff f _).mp (sound _ q))

-- Constant cost per sensor; repeated probes permitted.
def detects {l : Nat} (w i : Fin l) := decide (i=w)
theorem asCount {n : Nat} (w : Fin n) (l : List (Fin n)) :
    hits detects w l=l.count w := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [hits,ih,List.count_cons]
    by_cases e : j=w <;> simp [charge,detects,e,Nat.add_comm]
theorem boundList {n : Nat} (l : List (Fin n)) (b : Nat)
    (c : covers detects (fun _ => b) l) : n*(b+1)≤l.length := by
  have f : ∀ i : Fin n,i ∈ List.finRange n := by intro i;simp [List.finRange]
  have k : (List.finRange n).Nodup := by
    clear c l f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ,List.nodup_cons]
      exact ⟨by simp;intro i _ eq;exact Nat.noConfusion (congrArg Fin.val eq),List.Pairwise.map Fin.succ (fun _ _ ne h => ne (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))) ih⟩
  have bal (m : List (Fin n)) (d : m.Nodup) :
      m.length*(b+1)≤l.length := by
    suffices ∀ r : List (Fin n), (∀ i,i∈m → b<r.count i) → m.length*(b+1)≤r.length by
      apply this;intro i _
      simpa [asCount] using c i
    clear c k f
    induction m with
    | nil => simp
    | cons i m ih =>
      obtain ⟨h,d⟩ := List.nodup_cons.mp d
      intro r u
      have v := u i (by simp)
      have p : ∀ j,j∈m → b<(r.filter (fun a => a != i)).count j := by
        intro j e
        have ne : j≠i := fun t => h (t ▸ e)
        simpa [List.count_filter,ne] using u j (by simp [e])
      have z := ih d _ p
      have t : (r.filter (fun a => a != i)).length + r.count i=r.length := by
        clear z p v u
        induction r with
        | nil => rfl
        | cons j r ih =>
          by_cases eq : j=i <;> simp [List.count_cons,eq] <;> omega
      rw [List.length_cons,Nat.succ_mul];omega
  simpa using bal _ k

def rounds (n : Nat) : Nat → List (Fin n)
 | 0 => []
 | r+1 => List.finRange n ++ rounds n r

theorem batch (n r : Nat) :
    (rounds n r).length=n*r ∧ ∀ i,(rounds n r).count i ≥ r := by
  induction r with
  | zero => simp [rounds]
  | succ r ih =>
    rw [rounds,List.length_append,List.length_finRange,ih.1,Nat.mul_succ,Nat.add_comm]
    refine ⟨rfl,fun i => ?_⟩
    rw [List.count_append]
    have h : i ∈ List.finRange n := by simp [List.finRange]
    have := List.count_pos_iff.mpr h;have := ih.2 i;omega

theorem pointPrice (n a b t : Nat) (pos : 0<n) :
    (∃ q : Tree (Fin n) t, exact detects a (fun _ => b) q) ↔ n*(b+1)+a≤t := by
  letI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  rw [adaptive]
  constructor
  · rintro ⟨l,h,r⟩;exact Nat.le_trans (Nat.add_le_add_right (boundList l b h) a) r
  intro s
  obtain ⟨l,k⟩ := batch n (b+1)
  exact ⟨rounds n (b+1),fun i => by rw [asCount];exact k i,by rw [l];exact s⟩

theorem fixedPrice (n a b t : Nat) :
    (∃ l : List (Fin n),l.length≤t ∧ exact detects a (fun _ => b) (fixed l)) ↔
      n*(a+b+1)≤t := by
  constructor
  · rintro ⟨l,h,s⟩;exact Nat.le_trans (boundList l _ ((staticIff ..).mp s)) h
  intro h
  obtain ⟨l,k⟩ := batch n (a+b+1)
  exact ⟨rounds n (a+b+1),by rw [l];exact h,
    (staticIff ..).mpr (fun i => by dsimp only;rw [asCount];exact k i)⟩
end ProbeTree
