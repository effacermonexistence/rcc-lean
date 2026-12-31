import Tight
namespace Drain.Queue
open Machine
variable {I : Type} [DecidableEq I] (L : List I)
def done (w : I → Nat) := ∀ i,i∈L → w i=0
def cost (a : Option I) := if a=none then 1 else 0
def amount (a : Option I) (i : I) := if a=some i then 1 else 0
def reduce (w : I → Nat) (a : Option I) : I → Nat :=
  fun i => w i-(amount a i+cost a)
def rig : Machine (I → Nat) (Option I) Unit where
  quiet := done L
  idle s t := s=t
  benign _ _ := True
  out s a _ t d c := t=reduce s a ∧ d=1 ∧ c=cost a
  authorized _ _ _ _ := True

theorem lock {s : I → Nat} (q : done L s) : (rig L).locked s := by
  intro t h
  have e : t=s := by
    induction h with
    | start z => exact z
    | more _ a ih => exact (show _ = _ from a).symm.trans ih
  subst t;exact ⟨q,fun _ _ => trivial⟩

theorem terminal {w} (b) : serves L [] w b ↔ done L w := by
  constructor
  · rintro ⟨u,v,l,_,e⟩
    have m : u=[] := (List.append_eq_nil_iff.mp l.symm).1
    subst u
    intro i h;simpa [solo,shared] using e _ h
  intro q;exact ⟨[],[],rfl,Nat.zero_le _,fun i h => by rw [q i h];omega⟩

theorem adds (a : Option I) (u) : shared (a::u)=shared u+cost a ∧
    ∀ i,solo (a::u) i=solo u i+amount a i := by
  simp [shared,solo,List.count_cons,cost,amount]
theorem prepend (a : Option I) (p : Word I) (w b) :
    serves L (a::p) w b ↔ done L w ∨
      (cost a≤b ∧ serves L p (reduce w a) (b-cost a)) := by
  constructor
  · rintro ⟨u,v,l,c,e⟩
    cases u with
    | nil =>
      left;intro i h;simpa [solo,shared] using e _ h
    | cons x u =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj l
      rw [(adds _ _).1] at c
      right
      refine ⟨by omega,u,_,rfl,by omega,?_⟩
      intro i h
      have r := e i h
      rw [(adds _ _).1,(adds _ _).2] at r
      unfold reduce;omega
  rintro (q|⟨m,u,v,rfl,c,e⟩)
  · exact ⟨[],_,rfl,Nat.zero_le _,fun i h => by rw [q i h];omega⟩
  refine ⟨a::u,v,rfl,by rw [(adds _ _).1];omega,?_⟩
  intro i h
  have z := e i h
  unfold reduce at z
  rw [(adds _ _).2,(adds _ _).1];omega

def tape (p : Controller Unit (Option I)) : Nat → Word I
  | 0 => []
  | n+1 => p [] :: tape (tail p ()) n
omit [DecidableEq I] in
theorem length (p : Controller Unit (Option I)) (n) : (tape p n).length=n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [tape,List.length_cons,ih]

theorem executes (p : Controller Unit (Option I)) (w n b) :
    (rig L).run p ⟨w,n,b⟩ n ↔ serves L (tape p n) w b := by
  induction n generalizing p w b with
  | zero =>
    rw [Machine.run,tape,terminal]
    exact ⟨And.left,fun a => ⟨a,lock _ a⟩⟩
  | succ n ih =>
    rw [Machine.run,tape,prepend,←ih]
    constructor
    · rintro ⟨r,z⟩
      by_cases q : done L w
      · exact .inl q
      have e : (rig L).out w (p []) () (reduce w (p [])) 1 (cost (p [])) :=
        ⟨rfl,rfl,rfl⟩
      exact .inr ⟨((r.2 q).2 _ _ _ _ e).2.2.2,z () _ ⟨q,1,cost (p []),e,rfl,rfl⟩⟩
    intro y
    have k (q : ¬done L w) := y.resolve_left q
    constructor
    · refine ⟨lock _,fun q => ⟨⟨(),_,_,_,rfl,rfl,rfl⟩,?_⟩⟩
      rintro _ _ _ _ ⟨rfl,rfl,rfl⟩
      exact ⟨trivial,Nat.le_refl _,Nat.succ_le_succ (Nat.zero_le _),(k q).1⟩
    rintro ⟨⟩ ⟨t,d,j⟩ ⟨q,_,_,⟨rfl,rfl,rfl⟩,r₁,r₂⟩
    change d=n at r₁;change j=b-cost (p []) at r₂; subst d j
    exact (k q).2

def schedule (u : Word I) : Controller Unit (Option I) :=
  fun h => u[h.length]?.getD none
omit [DecidableEq I] in
theorem emit (u : Word I) (n) (a : u.length≤n) :
    ∃ v,tape (schedule u) n=u++v := by
  induction u generalizing n with
  | nil => exact ⟨_,rfl⟩
  | cons b u ih =>
    cases n with
    | zero => simp at a
    | succ n =>
      obtain ⟨v,w⟩ := ih n (Nat.le_of_succ_le_succ a)
      have z : tail (schedule (b::u)) ()=schedule u := by funext h;simp [tail,schedule]
      rw [tape,z,w]
      exact ⟨v,rfl⟩

def start (B : Job I → Prop) (D : Nat) : Belief (I → Nat) :=
  fun u => u.ticks=D ∧ B ⟨u.s,u.harm⟩
theorem machineLaw (B : Job I → Prop) (D) :
    (rig L).game (start B D) D ↔ fits L B D := by
  rw [←(rig L).exact]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨_,Nat.le_of_eq (length p D),fun w k =>
      (executes L _ _ _ _).mp (h ⟨_,D,_⟩ ⟨rfl,k⟩)⟩
  rintro ⟨u,k,f⟩
  obtain ⟨v,a⟩ := emit u D k
  refine ⟨schedule u,?_⟩
  rintro ⟨w,t,b⟩ ⟨z,h⟩
  change t=D at z;subst t
  rw [executes,a]
  obtain ⟨i,j,r,c,y⟩ := f _ h
  exact ⟨i,j++v,by rw [r,List.append_assoc],c,y⟩
end Drain.Queue
