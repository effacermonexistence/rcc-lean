import TransferCheck
/- Only require an implementable conservative ledger. It can surrender
   all unused grants and force urgent service of every pending item.
   Not the same as arbitrary deadlock, where even the status and quiet
   operations may be absent. -/
namespace Conservative
open Terminal Slot WordBudget TransferCheck
def bits (n : Nat) := 2^n+2^n
def shadow {n : Nat} (x : Ledger n) : Ledger n :=
  ⟨x.stopped,fun i => if kind (x.atId i) then due 0 else spent⟩

theorem safe {n : Nat} (x : Ledger n) : refines x (shadow x) := by
  apply sufficient
  refine ⟨rfl,?_,?_⟩
  · intro i h
    have a := h.2
    cases e : x.atId i <;> simp [shadow,e,kind] at a
  intro i
  cases e : x.atId i <;> simp [shadow,e,kind,matchSlot]

def code {n : Nat} (x : Ledger n) :=
  (if x.stopped then 2^n else 0)+pack 2 n (fun i => (kind (x.atId i)).toNat)

def construct (n i : Nat) : Ledger n :=
  ⟨decide (2^n≤i),fun j => if read 2 n i j=1 then due 0 else spent⟩

theorem limited (h n i : Nat) : bounded h (construct n i) := by
  intro j;simp only [construct];split <;> simp [fits]

theorem bitLt (z : Bool) : z.toNat < 2 := by cases z <;> decide

theorem codeRange {n : Nat} (x : Ledger n) : code x<bits n := by
  have h := smallWord 2 n (fun i => (kind (x.atId i)).toNat) (fun _ => bitLt _)
  unfold code bits;split <;> omega

theorem plusWord (n i : Nat) : read 2 n (2^n+i)=read 2 n i := by
  induction n generalizing i with
  | zero => funext j;exact Fin.elim0 j
  | succ n ih =>
    rw [Nat.pow_succ]
    funext j;refine Fin.cases ?_ (fun k => ?_) j
    · simp only [WordBudget.read,Fin.cases_zero];omega
    simp only [WordBudget.read,Fin.cases_succ]
    rw [show (2^n*2+i)/2=2^n+i/2 by omega,ih]

theorem recover {n : Nat} (x : Ledger n) : construct n (code x)=shadow x := by
  let f := fun i => (kind (x.atId i)).toNat
  have a := smallWord 2 n f (fun _ => bitLt _)
  have z := round 2 n (by decide) f (fun _ => bitLt _)
  have t : (2^n≤code x) ↔ x.stopped=true := by
    change (2^n ≤ (if x.stopped then 2^n else 0)+pack 2 n f) ↔ _
    cases x.stopped <;> simp <;> omega
  have r : read 2 n (code x)=f := by
    change read 2 n ((if x.stopped then 2^n else 0)+pack 2 n f)=f
    split
    · rw [plusWord];exact z
    rw [Nat.zero_add];exact z
  unfold construct shadow
  congr 1
  · apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq];exact t
  funext j;rw [r];unfold f;cases kind (x.atId j) <;> rfl

theorem inverse (n i : Nat) (limit : i<bits n) : code (construct n i)=i := by
  have u : (fun j => (kind ((construct n i).atId j)).toNat) = read 2 n i := by
    funext j
    have q := readSmall 2 n i (by decide) j
    simp only [construct];split
    · next e => simp [kind,e]
    simp [kind];omega
  unfold code;rw [u]
  simp only [construct,decide_eq_true_eq]
  unfold bits at limit
  split
  · next e =>
      have q : read 2 n i = read 2 n (i-2^n) := by
        have r := plusWord n (i-2^n)
        rw [Nat.add_sub_of_le e] at r;exact r
      rw [q,back _ _ _ (by decide) (by omega)];omega
  · next e => rw [back _ _ _ (by decide) (by omega)];omega

theorem agree {n : Nat} {x y : Ledger n} (h : Merge.compatible x y) :
    code x=code y := by
  have f : (fun i => (kind (x.atId i)).toNat) =
      (fun i => (kind (y.atId i)).toNat) := by
    funext i
    have e : kind (x.atId i)=kind (y.atId i) :=
      Bool.eq_iff_iff.mpr (by rw [kindSpec,kindSpec];exact h.2 i)
    rw [e]
  unfold code;rw [f,h.1]

def sufficientCode (n h m : Nat) (enc : Ledger n → Nat) (dec : Nat → Ledger n) :=
  ∀ x, bounded h x → enc x<m ∧ refines x (dec (enc x))

theorem minimum (n h m : Nat) :
    (∃ enc dec, sufficientCode n h m enc dec) ↔ bits n≤m := by
  constructor
  · rintro ⟨enc,dec,ok⟩
    let v := fun i => enc (construct n i)
    let l := List.range (bits n)
    have inj : (l.map v).Nodup := by
      unfold List.Nodup;rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (show l.Nodup from List.nodup_range)
      intro i j a b ne e
      have left := (ok _ (limited h n i)).2
      have right := (ok _ (limited h n j)).2
      change enc (construct n i)=enc (construct n j) at e
      rw [e] at left
      have g := (Merge.iffCommon _ (full n) _ _).mp ⟨_,left,right⟩
      have fin := agree g
      rw [inverse _ _ (List.mem_range.mp a),inverse _ _ (List.mem_range.mp b)] at fin
      exact ne fin
    have pool : l.map v ⊆ List.range m := by
      intro u h1;obtain ⟨i,_,rfl⟩ := List.mem_map.mp h1
      exact List.mem_range.mpr (ok _ (limited h n i)).1
    have c := Mobile.shorter inj pool
    simpa [l] using c
  intro cap
  refine ⟨code,construct n,fun x _ => ⟨Nat.lt_of_lt_of_le (codeRange x) cap,?_⟩⟩
  rw [recover];exact safe x
end Conservative
