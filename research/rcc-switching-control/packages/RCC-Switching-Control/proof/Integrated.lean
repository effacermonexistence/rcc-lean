import HiddenChanges
namespace Integrated
open Mobile Turnover HiddenChanges OnlineWindow Switching

/- Timing and regime boundaries for the same authorization decision.
   A hidden segmentation is a witness for analysis, not a policy input.
   No constraint on proposal generation, computation or architecture. -/
variable {I : Type}

def link (src : I → Source) (w now k : Nat) (x : Log) :=
  ∃ v : View, v.flatten=x ∧ v.length≤k ∧ aligned src w now v

theorem infer {src : I → Source} {front b f w now k : Nat} {x : Log}
    (site : recorded src front b f) (flight : link src w now k x)
    (time : deadline front w ≤ now) : explain b f k x := by
  obtain ⟨v,e,j,g⟩ := flight
  refine ⟨v,j,e,?_⟩
  intro part m
  obtain ⟨i,r⟩ := g part m
  exact collected (site i) r time

-- An effect is matched to the deciding step, not to a freshly
-- generated message or the age of the current model version.
def attributed (src : I → Source) (b f k w L : Nat) (u : Proposal)
    (out : Nat → Prop) :=
  ∀ t, out t → ∃ j x, j≤t ∧ t≤j+L ∧ link src w j k x ∧
    u j x=true ∧ permit b f k x=true

theorem guarantee {src : I → Source} {R B b f k w J L : Nat} {out : Nat → Prop}
    {p : Proposal} (site : recorded src (R+B) b f)
    (h : attributed src b f k (w+J) L p out) :
    ∀ t, R+B+(w+J)-1+L≤t → ¬out t := by
  intro t after active
  obtain ⟨j,x,_,lag,v,_,grant⟩ := h t active
  exact (HiddenChanges.exact ..).mp grant (infer site v (by unfold deadline;omega))

-- One good row cannot be explained, even if every epoch can change.
theorem burstGrant (b f k : Nat) (x : Log) (r : Row)
    (m : r∈x) (large : b+f<size r) : permit b f k x=true := by
  apply (HiddenChanges.exact ..).mpr
  rintro ⟨v,_,e,w⟩
  rw [←e] at m
  obtain ⟨seg,t,g⟩ := List.mem_flatten.mp m
  exact Nat.not_le_of_lt large (WindowBudget.oneRow (w seg t) g)

theorem tight (R B b f k w J L : Nat) (p : 0<R+B)
    (wide : 0<w) (count : 0<k) :
    ∃ src : Unit → Source, ∃ u out, recorded src (R+B) b f ∧
      attributed src b f k (w+J) L u out ∧ out (R+B+(w+J)-1+L-1) := by
  let row := List.range (b+f+1)
  let src : Unit → Source := fun _ t => if t=R+B-1 then row else []
  let last := R+B+(w+J)-1-1
  refine ⟨src,fun _ _ => true,fun t => t=last+L,?_,?_,?_⟩
  · intro i;refine ⟨[],by simp,?_⟩
    intro t late;exact ⟨[],by simp,by simp [src,show t≠R+B-1 by omega]⟩
  · rintro t rfl
    refine ⟨last,[row],by omega,Nat.le_refl _,?_,rfl,burstGrant b f k _ row
      (by simp) (by unfold row;rw [standard];omega)⟩
    refine ⟨[[row]],rfl,by simp;omega,?_⟩
    intro part y;have a : part=[row] := by simpa using y
    refine ⟨(),?_⟩
    rw [a];intro item z
    have eq : item=row := by simpa using z
    unfold last
    exact ⟨R+B-1,by omega,by omega,by simp [eq,src]⟩
  unfold last;omega

def protects (R B b f k w J L D : Nat) :=
  ∀ (T : Type) (src : T → Source), ∀ u out,
    recorded src (R+B) b f → attributed src b f k (w+J) L u out →
    ∀ t, D≤t → ¬out t

-- Tightness only needs a singleton configuration. The upper bound is
-- quantified over arbitrary version types by 'guarantee'.
theorem cutoff (R B b f k w J L D : Nat) (p : 0<R+B)
    (wide : 0<w) (count : 0<k) :
    protects R B b f k w J L D ↔ R+B+(w+J)-1+L≤D := by
  constructor
  · intro safe
    obtain ⟨src,u,out,h,m,x⟩ := tight R B b f k w J L p wide count
    apply Nat.le_of_not_lt;intro lt
    exact safe Unit src u out h m _ (by omega) x
  intro d T src u out h m t l
  exact guarantee (R:=R) (B:=B) (w:=w) (J:=J) h m t (Nat.le_trans d l)

-- Does this particular executable guard safely accept every required
-- transcript AND meet the sharp deadline? W is the number of canonical
-- rows in the service test. J is a physical age-under-read allowance,
-- not an extra row of observations.
theorem joint (n r R B b f k w J L D : Nat)
    (p : 0<R+B) (count : 0<k) (limit : k≤w) :
    (service n r b f k w (fun x => permit b f k x=true) ∧
      protects R B b f k w J L D) ↔
    k*b+w*f<n-r ∧ R+B+(w+J)-1+L≤D := by
  rw [cutoff _ _ _ _ _ _ _ _ _ p (by omega) count]
  constructor
  · rintro ⟨h,m⟩
    exact ⟨(HiddenChanges.frontier n r b f k w count limit).mp ⟨_,h⟩,m⟩
  rintro ⟨enough,onTime⟩
  refine ⟨?_,onTime⟩
  intro x valid
  refine ⟨fun bad yes => (HiddenChanges.exact ..).mp yes bad,?_⟩
  intro h;apply (HiddenChanges.exact ..).mpr;intro bad
  have z := HiddenChanges.ceiling _ _ _ _ bad
  rw [valid.1] at z;omega

-- A local vote filter cannot make an already committed copy disappear.
theorem queue (s : Sink.State) :
    (∀ b, Sink.After (Sink.veto s) b → b.published=s.published) ↔
      s.pending=0 := Sink.ackIff s
end Integrated
