import Merge
namespace WordBudget
open Terminal Slot Futures

def radix (stop : Bool) (h : Nat) := if stop then h+2 else h+3
def val (stop : Bool) : Slot → Nat
  | spent => 0
  | free => if stop then 0 else 1
  | due d => if stop then d+1 else d+2

def unpack (stop : Bool) (k : Nat) : Slot :=
  if k=0 then spent else if stop then due (k-1) else if k=1 then free else due (k-2)

def fits (h : Nat) : Slot → Prop
  | due d => d≤h
  | _ => True

theorem small (s : Bool) (h : Nat) (a : Slot) (ok : fits h a) :
    val s a < radix s h := by
  cases s <;> cases a <;> simp [fits,val,radix] at * <;> omega

theorem number (s : Bool) (i : Nat) : val s (unpack s i)=i := by
  cases s <;> cases i with
  | zero => rfl
  | succ j => cases j <;> simp [unpack,val]

theorem finiteSlot (s : Bool) (h i : Nat) (ok : i<radix s h) :
    fits h (unpack s i) := by
  cases s <;> cases i with
  | zero => trivial
  | succ j => cases j <;> simp [unpack,fits,radix] at * <;> omega

def pack (b : Nat) : (n : Nat) → (Fin n → Nat) → Nat
  | 0,_ => 0
  | n+1,f => f 0 + b*pack b n (fun i => f i.succ)
def read (b : Nat) : (n : Nat) → Nat → Fin n → Nat
  | 0,_ => Fin.elim0
  | n+1,x => Fin.cases (motive:=fun _ => Nat) (x%b) (read b n (x/b))

theorem smallWord (b n : Nat) (f : Fin n → Nat) (ok : ∀ i, f i < b) :
    pack b n f < b^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    have t := ih (fun i => f i.succ) (fun i => ok _)
    have next := Nat.mul_le_mul_left b t
    rw [Nat.mul_succ] at next
    have q := ok 0
    rw [pack,Nat.pow_succ,Nat.mul_comm (b^n)];omega

theorem readSmall (b n x : Nat) (p : 0<b) : ∀ i, read b n x i < b := by
  induction n generalizing x with
  | zero => intro i;exact Fin.elim0 i
  | succ n ih =>
    rw [Fin.forall_fin_succ];simp only [read,Fin.cases_zero,Fin.cases_succ]
    exact ⟨Nat.mod_lt x p,ih (x/b)⟩

theorem round (b n : Nat) (p : 0<b) (f : Fin n → Nat) (ok : ∀ i, f i < b) :
    read b n (pack b n f)=f := by
  induction n with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    have t := ih (fun i => f i.succ) (fun i => ok _)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [read,pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ok 0)]
    simp only [read,pack,Fin.cases_succ,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (ok 0),
      Nat.zero_add,t]

theorem back (b n x : Nat) (p : 0<b) (ok : x<b^n) :
    pack b n (read b n x)=x := by
  induction n generalizing x with
  | zero => simp [pack] at *;omega
  | succ n ih =>
    rw [Nat.pow_succ] at ok
    have k := ih (x/b) ((Nat.div_lt_iff_lt_mul p).mpr ok)
    simp only [pack,read,Fin.cases_zero,Fin.cases_succ,k]
    exact Nat.mod_add_div x b

abbrev Ledger (n : Nat) := State (Fin n)
def bounded {n : Nat} (h : Nat) (s : Ledger n) := ∀ i, fits h (s.atId i)
def words (h n : Nat) := (h+3)^n+(h+2)^n
def save {n : Nat} (h : Nat) (s : Ledger n) :=
  (if s.stopped then (h+3)^n else 0) +
    pack (radix s.stopped h) n (fun i => val s.stopped (s.atId i))

def chunk (h n : Nat) (z : Bool) (x : Nat) : Ledger n :=
  ⟨z,fun i => unpack z (read (radix z h) n x i)⟩
def load (h n x : Nat) : Ledger n :=
  if x<(h+3)^n then chunk h n false x else chunk h n true (x-(h+3)^n)

theorem inRange {n h : Nat} {s : Ledger n} (g : bounded h s) :
    save h s < words h n := by
  have v := smallWord (radix s.stopped h) n (fun i => val s.stopped (s.atId i))
    (fun i => small _ _ _ (g i))
  cases a : s.stopped <;> simp only [words,save,a,radix,if_false,if_true,
    Bool.false_eq_true,eq_self_iff_true] at v ⊢ <;> omega

theorem loaded (h n x : Nat) : bounded h (load h n x) := by
  have each (z : Bool) (m : Nat) : bounded h (chunk h n z m) :=
    fun i => finiteSlot _ _ _ (readSmall _ _ _ (by unfold radix;split <;> omega) i)
  unfold load;split <;> apply each

theorem decode {h n : Nat} (s : Ledger n) (g : bounded h s) :
    load h n (save h s)=canonical s := by
  have d := round (radix s.stopped h) n (by unfold radix;split <;> omega)
    (fun i => val s.stopped (s.atId i)) (fun i => small _ _ _ (g i))
  have k := smallWord (radix s.stopped h) n (fun i => val s.stopped (s.atId i))
    (fun i => small _ _ _ (g i))
  have un (z : Bool) (a : Slot) : unpack z (val z a)=
      (match a with | due n => due n | free => if z then spent else free | spent => spent) := by
    cases a <;> cases z <;> simp [unpack,val]
  cases b : s.stopped
  · rw [b] at d k
    simp only [load,save,b,Bool.false_eq_true,if_false,Nat.zero_add]
    rw [if_pos (show pack (radix false h) n (fun i => val false (s.atId i)) < (h+3)^n from k)]
    simp only [chunk,d,canonical,b,un] <;> rfl
  · rw [b] at d
    simp only [load,save,b,if_true,eq_self_iff_true]
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
    simp only [chunk,d,canonical,b,un] <;> rfl

theorem rerank (h n i : Nat) (ok : i<words h n) : save h (load h n i)=i := by
  have a (z : Bool) (j : Nat) (q : j<(radix z h)^n) :
      save h (chunk h n z j)=(if z then (h+3)^n else 0)+j := by
    have u := back (radix z h) n j (by unfold radix;split <;> omega) q
    simp only [save,chunk,number,u]
  unfold load
  split
  · next e => rw [a false _ e];simp
  · next e =>
      unfold words at ok
      rw [a true _ (by simp [radix];omega)]
      simp;omega

theorem unchanged {n : Nat} (s : Ledger n) (h : Nat) :
    save h (canonical s)=save h s := by
  have v : (fun i => val (canonical s).stopped ((canonical s).atId i)) =
      (fun i => val s.stopped (s.atId i)) := by
    funext i;cases f : s.atId i <;> cases e : s.stopped <;> simp [canonical,f,e,val]
  unfold save;rw [v];rfl

theorem full (n : Nat) (i : Fin n) : i∈List.finRange n := by
  apply List.mem_iff_get.mpr
  refine ⟨⟨i.val,by simp⟩,?_⟩
  simp [List.get_eq_getElem,List.getElem_finRange]

-- Any one-message encoder whose receiver can reproduce ALL continuations.
-- No external memory, follow-up queries or fallback oracle.
def faithful (n h m : Nat) (enc : Ledger n → Nat) :=
  (∀ s, bounded h s → enc s<m) ∧ ∀ a b, bounded h a → bounded h b →
    enc a=enc b → equivalent a b

theorem minimum (n h m : Nat) :
    (∃ enc, faithful n h m enc) ↔ words h n ≤ m := by
  constructor
  · rintro ⟨enc,small,uni⟩
    let v := fun i => enc (load h n i)
    let l := List.range (words h n)
    have distinct : (l.map v).Nodup := by
      unfold List.Nodup;rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (show l.Nodup from List.nodup_range)
      intro i j u w ne eq
      have t := (quotient _ (full n) _ _).mp (uni _ _ (loaded h n i) (loaded h n j) eq)
      have a := congrArg (save h) t
      rw [unchanged,unchanged,rerank _ _ _ (List.mem_range.mp u),
        rerank _ _ _ (List.mem_range.mp w)] at a
      exact ne a
    have within : l.map v ⊆ List.range m := by
      intro a z
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
      exact List.mem_range.mpr (small _ (loaded h n i))
    have b := Mobile.shorter distinct within
    simpa [l] using b
  intro le
  refine ⟨save h,fun _ g => Nat.lt_of_lt_of_le (inRange g) le,?_⟩
  intro a b ga gb e
  apply (quotient _ (full n) ..).mpr
  rw [←decode a ga,←decode b gb,e]
end WordBudget
