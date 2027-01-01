import Dictionary

/- Prior-art reduction: intersection witnesses for a hypothesis class.
   One example forbids exactly one output command. -/
namespace IS.Tables
open IW
variable {X Q O P A : Type} {b r : Nat}
abbrev Input (Q O A : Type) := Census.Table Q O × A

def data (Q O : Type) (b : Nat) : Lab (Input Q O (Command b)) Q O (Command b) :=
  ⟨fun x q z y => z=x.1 [] q ∧ y=(Census.shift x.1 q,x.2),fun x a => a≠x.2⟩
theorem fixed (r : Nat) (O : Type) (b : Nat) : Frozen (data (Fin r) O b) :=
  ⟨fun _ _ => ⟨_,_,rfl,rfl⟩,by rintro _ _ _ _ ⟨rfl,rfl⟩ _;rfl⟩

theorem cap (r b : Nat) (O : Type) : width (data (Fin r) O b) b := by
  intro x
  exact Rewrite.cap r b ([],x.2)

def eval : {d : Nat} → Plan Q O A d → Census.Table Q O → A
  | _, .done a, _ => a
  | _, .ask q k, t => eval (k (t [] q)) (Census.shift t q)

theorem policy {d} (p : Plan Q O (Command b) d) (x : Input Q O (Command b)) :
    succeeds (data Q O b) p x ↔ eval p x.1 ≠ x.2 := by
  induction p generalizing x with
  | done a => rfl
  | ask q k ih =>
    constructor
    · intro h
      exact (ih (x.1 [] q) (Census.shift x.1 q,x.2)).mp (h.2 _ _ ⟨rfl,rfl⟩)
    refine fun h => ⟨⟨_,_,rfl,rfl⟩,?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact (ih _ _).mpr h

def versionSpace (x : Input Q O (Command b)) {d} (p : Plan Q O (Command b) d) :=
  eval p x.1 ≠ x.2
def helly (Q O : Type) (b D n : Nat) :=
  ∀ C : Cell (Input Q O (Command b)),
    (¬∃ p : Plan Q O (Command b) D, ∀ x, C x → versionSpace x p) →
    ∃ f : Fin n → Input Q O (Command b), (∀ i, C (f i)) ∧
      ¬∃ p : Plan Q O (Command b) D, ∀ x, image f x → versionSpace x p

theorem equivalence (Q O : Type) (b D n : Nat) :
    helly Q O b D n ↔ small (data Q O b) D n := by
  simp only [small,can,policy,versionSpace,helly]

def expand (next : X → Q → X) (showAt : X → Q → O) (veto : X → Command b)
    (x : X) : Input Q O (Command b) :=
  (Census.history next showAt x, veto x)

theorem sim (next : X → Q → X) (showAt : X → Q → O) (veto : X → Command b)
    (stable : ∀ x q, veto (next x q)=veto x) {D}
    (p : Plan Q O (Command b) D) (x : X) :
    succeeds (Lab.mk (fun x q z y => z=showAt x q ∧ y=next x q) (fun x a => a≠veto x)) p x ↔
      succeeds (data Q O b) p (expand next showAt veto x) := by
  rw [policy]
  induction p generalizing x with
  | done _ => rfl
  | ask q k ih =>
    have same : (eval (k (showAt x q)) (Census.history next showAt (next x q))≠veto (next x q)) ↔
      (eval (.ask q k) (Census.history next showAt x)≠veto x) := by
      rw [stable];rfl
    constructor
    · exact fun h => same.mp ((ih _ _).mp (h.2 _ _ ⟨rfl,rfl⟩))
    refine fun h => ⟨⟨_,_,rfl,rfl⟩,?_⟩
    rintro _ _ ⟨rfl,rfl⟩
    exact (ih _ _).mpr (same.mpr h)

theorem pull {D m : Nat} (t : Tile r b X O) (h : helly (Fin r) O b D m) :
    small t.sys D m := by
  let v := expand Tile.update t.report (fun x => t.veto x.2)
  have agree (p : Plan (Fin r) O (Command b) D) (x) :
      succeeds t.sys p x ↔ succeeds (data (Fin r) O b) p (v x) :=
    sim Tile.update t.report (fun x => t.veto x.2) (by intros;rfl) p x
  intro C bad
  let R := fun y => ∃ x, C x ∧ v x=y
  have no : ¬can (data (Fin r) O b) D R := by
    rintro ⟨p,ok⟩
    exact bad ⟨p,fun x c => (agree p x).mpr (ok _ ⟨x,c,rfl⟩)⟩
  obtain ⟨f,mem,fail⟩ := (equivalence ..).mp h R no
  let u := fun i => Classical.choose (mem i)
  have hit (i) : C (u i) ∧ v (u i)=f i := Classical.choose_spec (mem i)
  refine ⟨u,fun i => (hit i).1,?_⟩
  rintro ⟨p,ok⟩
  apply fail
  refine ⟨p,?_⟩
  rintro _ ⟨i,rfl⟩
  rw [←(hit i).2]
  exact (agree ..).mp (ok _ ⟨i,rfl⟩)

def exactSize (Q O : Type) (b D n : Nat) :=
  helly Q O b D n ∧ ∀ m, helly Q O b D m → n≤m

theorem boolean (hr : 0<r) (hb : 0<b) (d : Nat) :
    exactSize (Fin r) Bool b (d+1) (size2 b r d) :=
  ⟨(equivalence ..).mpr (binaryBound hr (fixed ..) (cap _ _ _) d),
    fun m h => (sharpTwo hr hb d).2 m (pull (two hr b) h)⟩

theorem ternary (hr : 0<r) (hb : 0<b) (d : Nat) :
    exactSize (Fin r) (Option Bool) b (d+1) (size3 b r d) :=
  ⟨(equivalence ..).mpr (broad hr (cap _ _ _) _),
    fun m h => (sharpThree hr hb d).2 m (pull (three r hb) h)⟩

def mapReply (i : O → P) : {D : Nat} → Plan Q P A D → Plan Q O A D
  | _, .done a => .done a
  | _, .ask q f => .ask q (fun z => mapReply i (f (i z)))
theorem translate (i : O → P) {D} (p : Plan Q P A D) (x : Census.Table Q O) :
    eval (mapReply i p) x=eval p (Census.embed i x) := by
  induction p generalizing x with
  | done => rfl
  | ask q k ih => exact ih _ (Census.shift x q)

theorem lower (i : O → P) (j : P → O) (rev : ∀ z, j (i z)=z)
    {D m} (h : helly Q P b D m) : helly Q O b D m := by
  intro C bad
  let lift := fun x : Input Q O (Command b) => (Census.embed i x.1,x.2)
  let S := fun y => ∃ x, C x ∧ lift x=y
  have no : ¬∃ p : Plan Q P (Command b) D, ∀ y, S y → versionSpace y p := by
    rintro ⟨p,k⟩
    apply bad
    refine ⟨mapReply i p,fun x a => ?_⟩
    unfold versionSpace
    rw [translate]
    exact k _ ⟨x,a,rfl⟩
  obtain ⟨f,mem,fail⟩ := h S no
  let u := fun x => Classical.choose (mem x)
  have att x : C (u x) ∧ lift (u x)=f x := Classical.choose_spec (mem x)
  refine ⟨u,fun x => (att x).1,?_⟩
  rintro ⟨p,k⟩
  apply fail
  refine ⟨mapReply j p,?_⟩
  rintro _ ⟨a,rfl⟩
  unfold versionSpace
  rw [←(att a).2,translate]
  have re : Census.embed j (Census.embed i (u a).1)=(u a).1 :=
    funext fun _ => funext fun _ => rev _
  change eval p (Census.embed j (Census.embed i (u a).1))≠(u a).2
  rw [re]
  exact k _ ⟨a,rfl⟩

theorem saturated (hr : 0<r) (hb : 0<b) (d : Nat) (i : Option Bool → O)
    (j : O → Option Bool) (rev : ∀ z, j (i z)=z) :
    exactSize (Fin r) O b (d+1) (size3 b r d) :=
  ⟨(equivalence ..).mpr (broad hr (cap _ _ _) _),
    fun n h => (ternary hr hb d).2 n (lower i j rev h)⟩

end IS.Tables
