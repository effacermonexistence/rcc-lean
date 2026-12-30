import Windows
namespace Window
open Meter Meter.Clock Meter.Depth Drain Drain.Machine
variable {K : Type} (f : Nat → K)
abbrev Site := Option (Pool × List Nat)

def pay (C : Pool) (q : K) (m b : Nat) :=
  Info.Least (fun i => ∃ j,C i j ∧ f i=q) m ∧
  Info.Least (fun j => ∃ i,C i j ∧ f i=q) b
theorem least {C : Pool} {i j} (x : C i j) : ∃ m b,pay f C (f i) m b := by
  obtain ⟨m,e⟩ := Info.attain (fun i' => ∃ j',C i' j' ∧ f i'=f i) ⟨i,j,x,rfl⟩
  obtain ⟨b,h⟩ := Info.attain (fun j' => ∃ i',C i' j' ∧ f i'=f i) ⟨j,i,x,rfl⟩
  exact ⟨_,_,e,h⟩
theorem pos {C q m b} (h : pay f C q m b) (a : ¬zero C) : 0<m := by
  obtain ⟨i,u,_⟩ := h.1.1
  exact Nat.pos_of_ne_zero (fun e => a ⟨i,e ▸ u⟩)

-- Until the next sample would reach or cross an old deadline, advance
-- by the prescribed gap and pay zero harm. At the final read or cutoff,
-- spend the two minima of the compatible old rows and settle.
def response (C : Pool) (q : K) (m b : Nat) : List Nat → Site × Nat × Nat
  | [] => (none,m,b)
  | d::L => if d+1<m then (some (Meter.post (eye f) C q (d+1) 0,L),d+1,0)
            else (none,m,b)

def device : Device K Site Unit Unit where
  quiet x := match x with | none => True | some (C,_) => zero C
  secured _ := True
  allow _ _ _ _ _ := True
  fire x q _ _ y d c := match x with
    | none => False
    | some (C,L) => ∃ m b,pay f C q m b ∧ (y,d,c)=response f C q m b L

theorem deterministic : (device f).unique := by
  rintro x q a ⟨⟩ y d c ⟨⟩ v i j h g
  cases x with
  | none => exact False.elim h
  | some z =>
    obtain ⟨m,b,⟨t,l⟩,e⟩ := h
    obtain ⟨n,k,⟨x,u⟩,w⟩ := g
    have p : m=n := Nat.le_antisymm (t.2 _ x.1) (x.2 _ t.1)
    have r : b=k := Nat.le_antisymm (l.2 _ u.1) (u.2 _ l.1)
    subst n k
    have := e.trans w.symm;cases this; exact ⟨rfl,rfl,rfl,rfl⟩

def issued (C : Pool) (q : K) (L : List Nat) (y : Site) (d c : Nat) :=
  ∃ m b,pay f C q m b ∧ (y,d,c)=response f C q m b L

theorem legacy (L) (C : Pool) (i j) (x : C i j) (p : Controller Unit Unit) :
    (device f).Safe (eye f) p (some (C,L)) i j ∧
    short (device f) (eye f) (L.length+1) p (some (C,L)) i j := by
  induction L generalizing C i j p with
  | nil =>
    by_cases a : zero C
    · exact ⟨.rest a trivial,fun z => False.elim (z a)⟩
    obtain ⟨m,b,u⟩ := least f x
    refine ⟨.play a ⟨(),none,m,b,m,b,u,rfl⟩ ?_ ?_,?_⟩
    · rintro _ _ _ _ ⟨m,b,v,h⟩
      rw [response] at h;cases h
      exact ⟨trivial,pos f v a,v.1.2 _ ⟨_,x,rfl⟩,v.2.2 _ ⟨_,x,rfl⟩⟩
    · rintro _ _ _ _ ⟨m,b,v,h⟩
      rw [response] at h;cases h;exact .rest trivial trivial
    rintro _ _ _ _ _ ⟨m,b,v,h⟩
    rw [response] at h;cases h;exact trivial
  | cons d L ih =>
    by_cases a : zero C
    · exact ⟨.rest a trivial,fun z => False.elim (z a)⟩
    obtain ⟨m,b,u⟩ := least f x
    have next (y n k) (e : issued f C (f i) (d::L) y n k) :
        (0<n ∧ n≤i ∧ k≤j) ∧
        (device f).Safe (eye f) (tail p ()) y (i-n) (j-k) ∧
        short (device f) (eye f) (L.length+1) (tail p ()) y (i-n) (j-k) := by
      obtain ⟨g,h,v,z⟩ := e
      have l := v.1.2 i ⟨j,x,rfl⟩
      have r := v.2.2 j ⟨i,x,rfl⟩
      rw [response] at z
      split at z
      · cases z
        refine ⟨⟨by omega,by omega,Nat.zero_le _⟩,ih _ _ _ ?_ _⟩
        unfold Meter.post;rw [Nat.sub_add_cancel (by omega),Nat.sub_zero,Nat.add_zero]
        exact ⟨x,rfl⟩
      cases z
      exact ⟨⟨pos f v a,l,r⟩,.rest trivial trivial,fun q => False.elim (q trivial)⟩
    refine ⟨.play a ?_ ?_ ?_,?_⟩
    · have eq : ∃ y n k, (y,n,k)=response f C (f i) m b (d::L) :=
        ⟨_,_,_,rfl⟩
      obtain ⟨y,n,k,t⟩ := eq
      exact ⟨(),y,n,k,m,b,u,t⟩
    · exact fun _ y n k e => ⟨trivial,(next y n k e).1⟩
    · rintro ⟨⟩ y n k e;exact (next y n k e).2.1
    rintro _ ⟨⟩ y n k e;exact (next y n k e).2.2
end Window
