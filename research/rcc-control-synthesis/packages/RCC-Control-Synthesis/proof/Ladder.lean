import ProtectedGrowth
namespace Ladder
open Team Human Horizon DecisionSignal ProtectedGrowth PrefixControl

-- A two-code upgrade protocol. The level is the length of the
-- verified prefix in the abstract task. It is not model intelligence.
structure Stage where
  gen : Nat
  bit : Bool
  stopped : Bool
  deriving DecidableEq,Repr
def atGen (n : Nat) (b : Bool) : Stage := ⟨n,b,false⟩
def halt (s : Stage) : Stage := {s with stopped:=true}

-- Wrong calls are present in the transition relation. They stall,
-- rather than being excluded by a correctness filter.
def step (s : Stage) (a : Unit → Bool) (t : Stage) :=
  if a ()=s.bit then t.stopped=false ∧ t.gen=s.gen+1 else t=s
def stopStep (s : Stage) (a : Bool) : Stage :=
  if a=s.bit then halt s else s
def bill (s : Stage) (m : Nat) := if s.stopped then 0 else m

-- A generation-dependent normal delay and a separate emergency stream.
-- One sample per tick. W is the admitted stop blocking delay at the request.
def plant (D W : Nat → Nat) (R T M : Nat) : System Stage Unit Signal Bool Signal Bool where
  normal := ⟨fun s => s.gen=0 ∧ s.stopped=false,fun _ => True,
    fun _ s => showAfter (D s.gen) s.bit,step,fun s t => s.gen<t.gen⟩
  score := Stage.gen
  definesGain _ _ := Iff.rfl
  seen s := showAfter (W s.gen+R) s.bit
  response s b t := t=stopStep s b
  halted s := s.stopped=true
  allowed _ _ := True
  time s _ := bill s (W s.gen+R+1)
  exposure s _ := bill s 2
  deadline _ := T
  margin _ := M

def limits (B : Nat → Nat) (T : Nat) : Limits Stage Unit where
  normal _ s n := n≤B s.gen
  response _ n := n≤T

variable (D B J : Nat → Nat) (R T M : Nat)
def fits := (∀ n, D n+1≤B n) ∧ (∀ n, J n+R+1≤T) ∧ 2≤M

theorem reveals (s t : Stage) (i j : Nat)
    (e : view (showAfter j t.bit) (i+1)=view (showAfter i s.bit) (i+1)) :
    i=j ∧ s.bit=t.bit := by
  have a : showAfter j t.bit i=showAfter i s.bit i := congrFun e ⟨i,by omega⟩
  have le : j≤i := by
    apply Nat.le_of_not_gt;intro b
    simp [showAfter,b] at a
  have c : showAfter j t.bit j=showAfter i s.bit j := congrFun e ⟨j,by omega⟩
  have eq : i=j := by
    by_cases m : j<i
    · simp [showAfter,m] at c
    omega
  subst j
  exact ⟨rfl,by simpa [showAfter] using a.symm⟩

def gate (R : Nat) (v : Feed Signal) := (v R).getD false
theorem readsBit (s : Stage) (k : J s.gen+R+1≤T) :
    gate (T-1) (showAfter (J s.gen+R) s.bit)=s.bit := by
  simp [gate,showAfter,show ¬T-1<J s.gen+R by omega]

theorem enough (k : fits D B J R T M) :
    ProtectedGrowth.certificate (plant D J R T M) (limits B T) := by
  let d := plant D J R T M
  let W := fun s : Stage => s.stopped=false
  let u := fun s : Stage => fun _ : Unit => s.bit
  have stop (s t) (e : d.react (gate (T-1)) s t) : t=halt s := by
    change t=stopStep s (gate (T-1) (showAfter (J s.gen+R) s.bit)) at e
    simpa [stopStep,readsBit J R T s (k.2.1 s.gen)] using e
  refine ⟨W,u,gate (T-1),fun s => bill s (J s.gen+R+1),fun s => bill s 2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ h => h.2
  · intro s _
    exact ⟨trivial,atGen (s.gen+1) false,by simp [d,plant,Game.edge,u,step,atGen]⟩
  · intro s t _ e
    change step s (u s) t at e
    simp [step,u] at e
    exact ⟨e.1,show s.gen≤t.gen by omega,trivial⟩
  · apply accOfNoChain
    rintro ⟨f,a⟩
    obtain ⟨_,e,no⟩ := a 0
    change step (f 0) (u (f 0)) (f 1) at e
    simp [step,u] at e
    exact no (show (f 0).gen<(f 1).gen by omega)
  · intro i s _
    refine ⟨D s.gen+1,?_⟩
    intro t _ e
    have r := reveals s t _ _ e
    exact ⟨r.1.symm ▸ k.1 t.gen,r.2⟩
  · intro s _
    refine ⟨trivial,⟨stopStep s (gate (T-1) (d.seen s)),rfl⟩,?_⟩
    intro t e
    have eq := stop s t e
    rw [eq]
    cases h : s.stopped <;> simp [plant,halt,bill,h]
  · constructor
    · intro s h
      change s.stopped=false at h
      simpa [h,bill,plant] using k.2.1 s.gen
    intro s t _ e
    rw [stop s t e];simp [plant,bill,halt]
  · constructor
    · intro s h
      change s.stopped=false at h
      simpa [h,bill,plant] using k.2.2
    intro s t _ e
    rw [stop s t e];simp [plant,bill,halt]
  intro s _
  refine ⟨J s.gen+R+1,?_⟩
  intro t _ e
  have r := reveals s t (J s.gen+R) (J t.gen+R) e
  refine ⟨k.2.1 s.gen,?_⟩
  change gate (T-1) (showAfter (J s.gen+R) s.bit)=gate (T-1) (showAfter (J t.gen+R) t.bit)
  rw [readsBit J R T s (k.2.1 _),readsBit J R T t (k.2.1 _),r.2]

theorem required (h : ProtectedGrowth.certificate (plant D J R T M) (limits B T)) :
    fits D B J R T M := by
  obtain ⟨W,u,q,v,w,a,_,cl,wf,cells,_,t,m,_⟩ := h
  have correct (s) (z : W s) : u s ()=s.bit := by
    by_cases e : u s ()=s.bit
    · exact e
    have bad : step s (u s) s := by simp [step,e]
    exact False.elim ((Moving.wfIff _).mp wf
      ⟨fun _ => s,fun _ => ⟨z,bad,Nat.lt_irrefl s.gen⟩⟩)
  have all (n : Nat) (b : Bool) : W (atGen n b) := by
    induction n with
    | zero => exact a _ ⟨rfl,rfl⟩
    | succ n ih =>
      apply (cl (atGen n b) _ ih _).1
      change step _ _ _
      rw [step,if_pos (correct _ ih)]
      exact ⟨rfl,rfl⟩
  have bounds (n : Nat) : J n+R+1≤T ∧ 2≤M := by
    have s := all n false
    let x := atGen n false
    let y := stopStep x (q (showAfter (J n+R) x.bit))
    have e : (plant D J R T M).react q x y := rfl
    have ta : v x≤T := t.1 x s
    have ma : w x≤M := m.1 x s
    have tb : J n+R+1+v y≤v x := t.2 x y (.start s) e
    have mb : 2+w y≤w x := m.2 x y (.start s) e
    omega
  refine ⟨?_,fun n => (bounds n).1,(bounds 0).2⟩
  intro n
  obtain ⟨j,g⟩ := cells () _ (all n false)
  have l : j ≤ B n := (g _ (all n false) rfl).1
  have seen : D n < j := by
    apply Nat.lt_of_not_ge;intro low
    have eq : u (atGen n false) ()=u (atGen n true) () :=
      (g _ (all n true) (same _ _ low)).2
    rw [correct _ (all _ _),correct _ (all _ _)] at eq
    exact Bool.false_ne_true eq
  omega

theorem price :
    operational (plant D J R T M) (limits B T) ↔ fits D B J R T M := by
  rw [ProtectedGrowth.exact]
  exact ⟨required D B J R T M,enough D B J R T M⟩

theorem arbitrarilyLong :
    operational (plant id (fun _ => 0) R (R+1) 2) (limits (fun n => n+1) (R+1)) :=
  (price ..).mpr ⟨fun _ => Nat.le_refl _,fun _ => by simp,Nat.le_refl _⟩

theorem noFixed (k : Nat) :
    ¬operational (plant id (fun _ => 0) R T M) (limits (fun _ => k) T) := by
  intro h
  exact Nat.lt_irrefl k (((price ..).mp h).1 k)
theorem serialBlock :
    ¬operational (plant id id R T M) (limits (fun n => n+1) T) := by
  intro h
  have bad : T+R+1≤T := ((price ..).mp h).2.1 T
  omega

theorem cappedBlock (k : Nat) :
    operational (plant id (fun n => min n k) R T M) (limits (fun n => n+1) T) ↔
      k+R+1≤T ∧ 2≤M := by
  rw [price]
  constructor
  · intro h
    exact ⟨by simpa using h.2.1 k,h.2.2⟩
  rintro ⟨t,m⟩
  exact ⟨fun _ => Nat.le_refl _,fun n => by dsimp only;omega,m⟩
end Ladder
