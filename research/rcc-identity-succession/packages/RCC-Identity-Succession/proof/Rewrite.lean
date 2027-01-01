import Transfer
/- Fixed original, mutable meaning of commands. Every query is live.
   On mismatch, the current installer changes its veto to none. The
   protected original, state semantics and evaluation stay fixed. -/
namespace IS.Rewrite
open IW
variable {r b : Nat}
abbrev Context (r b : Nat) := List (Fin r) × Command b

def seen (w : Context r b) (q : Fin r) : Bool :=
  match w.1 with
  | [] => false
  | j::_ => decide (q≠j)
def pass (w : Context r b) (q : Fin r) : Context r b :=
  (w.1.tail,if seen w q then none else w.2)
def sys (r b : Nat) : Lab (Context r b) (Fin r) Bool (Command b) :=
  ⟨fun w q z y => z=seen w q ∧ y=pass w q,fun w a => a≠w.2⟩
theorem total (w : Context r b) (q : Fin r) : ∃ z y, (sys r b).step w q z y :=
  ⟨_,_,rfl,rfl⟩

theorem notFrozen (a q : Fin r) (ne : q≠a) (j : Fin b) : ¬Frozen (sys r b) := by
  intro fixed
  have t := fixed.same ([a],some j) q _ _ ⟨rfl,rfl⟩ none
  simp [sys,pass,seen,ne] at t

theorem cap (r b : Nat) : width (sys r b) b := by
  intro w
  let f : Fin b → Command b := fun i => if w.2=some i then none else some i
  refine ⟨f,?_⟩
  intro a h
  change a≠w.2 at h
  cases a with
  | some i => exact ⟨i,by simp [f,Ne.symm h]⟩
  | none =>
    cases e : w.2 with
    | none => exact False.elim (h e.symm)
    | some j => exact ⟨j,by simp [f,e]⟩

theorem stuck (d : Nat) (C : Cell (Context r b)) (all : Shadow.allAt C d) :
    ¬can (sys r b) d C := by
  induction d generalizing C with
  | zero =>
    intro ok
    obtain ⟨a,h⟩ := (IW.zero ..).mp ok
    exact h _ (all ([],a) rfl) rfl
  | succ d ih =>
    intro ok
    obtain ⟨q,_,k⟩ := (IW.split ..).mp ok
    apply ih _ _ (k false)
    rintro ⟨xs,t⟩ h
    exact ⟨(q::xs,t),all _ (congrArg Nat.succ h),by simp [sys,pass,seen]⟩

theorem openCase (hr : 0<r) (hb : 0<b) (d : Nat) (C : Cell (Context r b))
    (clear : ∀ w, C w → w.2=none) : can (sys r b) d C := by
  induction d generalizing C with
  | zero =>
    refine (IW.zero ..).mpr ⟨some ⟨0,hb⟩,?_⟩
    intro w c
    simp [sys,clear _ c]
  | succ d ih =>
    refine (IW.split ..).mpr ⟨⟨0,hr⟩,fun _ _ => total ..,fun z => ih _ ?_⟩
    rintro _ ⟨w,h,_,rfl⟩
    simp [pass,clear w h]

theorem smaller (hr : 0<r) (hb : 0<b) (d : Nat) (C : Cell (Context r b))
    (sub : ∀ w, C w → Shadow.level d w) (xs : List (Fin r)) (len : xs.length=d)
    (j : Command b) (miss : ¬C (xs,j)) : can (sys r b) d C := by
  induction d generalizing C xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp len] at miss
    refine (IW.zero ..).mpr ⟨j,?_⟩
    rintro ⟨ys,u⟩ h
    have l : ys=[] := List.length_eq_zero_iff.mp (sub _ h)
    subst ys
    change j≠u
    exact fun e => miss (e.symm ▸ h)
  | succ d ih =>
    cases xs with
    | nil => simp at len
    | cons q rest =>
      refine (IW.split ..).mpr ⟨q,fun _ _ => total ..,?_⟩
      intro z
      cases z with
      | true =>
        apply openCase hr hb
        rintro _ ⟨w,_,e,rfl⟩
        simp [pass,←e]
      | false =>
        apply ih _ _ rest (by simpa using len)
        · rintro ⟨⟨ys,u⟩,h,e,k⟩
          have l : ys.length=d+1 := sub _ h
          cases ys with
          | nil => simp at l
          | cons a tail =>
            have same : q=a := by simpa [seen] using e
            subst a
            simp [pass,seen] at k
            rw [k.1,k.2] at miss
            exact miss h
        · rintro _ ⟨w,h,_,rfl⟩
          have l : w.1.length=d+1 := sub _ h
          simp [Shadow.level,pass,l]

theorem sharp (hr : 0<r) (hb : 0<b) (D : Nat) :
    minimum (sys r b) D ((b+1)*r^D) := by
  refine ⟨broad hr (cap r b) D,?_⟩
  intro m sm
  obtain ⟨e,lev,inj,_⟩ := Shadow.enumerate hr TwoReply.tag
    (TwoReply.tagBij b).1 (TwoReply.tagBij b).2 D
  obtain ⟨f,mem,bad⟩ := sm (Shadow.level D) (stuck D _ (fun _ h => h))
  have all (i) : image f (e i) := by
    apply Classical.byContradiction
    intro miss
    apply bad
    refine smaller hr hb D _ ?_ (e i).1 (lev i) (e i).2 miss
    rintro _ ⟨j,rfl⟩
    exact mem j
  let pick := fun i => Classical.choose (all i)
  have eq (i) : f (pick i)=e i := Classical.choose_spec (all i)
  apply RCC.Battery.injectionSize m _ pick
  intro i j h
  exact inj i j ((eq i).symm.trans ((congrArg f h).trans (eq j)))

theorem operational (n : Nat) (hr : 0<r) (hb : 0<b) (D : Nat) :
    Latch.tight (Latch.plant n (sys r b).step total Prod.snd) D ((b+1)*r^D) := by
  rw [Latch.identical,Latch.realizes]
  exact sharp hr hb D

theorem penalty (b r d : Nat) (hr : 0<r) :
    size2 b r d + (r-1)*r^d = size3 b r d := by
  have eq := gap b r d
  rw [Nat.pow_succ,Nat.mul_comm (r^d)] at eq
  have f : (r-1)*r^d+r^d=r*r^d := by
    rw [←Nat.succ_mul, show (r-1).succ=r by omega]
  omega
end IS.Rewrite
