import Optimal

/- An epoch of m rounds. The entire row of b replies can select the next
   controller state. Emissions depend on the current state alone. Replaceable
   components can send arbitrary, even inconsistent, bits. -/
namespace Trust.Feedback
open Panel Interlock
abbrev Tape (m b : Nat) := Report (Slot m b)
structure Probe (n k b : Nat) where
  start : Fin k
  advance : Fin k → (Fin b → Bool) → Fin k
  emit : Fin k → Fin b → Fin n

variable {n k b m : Nat}
namespace Probe
variable (c : Probe n k b) (m : Nat)
def visit (r : Tape m b) : Nat → Fin k
  | 0 => c.start
  | i+1 => c.advance (visit r i) (fun j => if h : i<m then r (⟨i,h⟩,j) else false)
def target (r : Tape m b) (z : Slot m b) :=
  (c.emit (c.visit m r z.1.val) z.2).val

theorem interaction (f : Nat → Fin k → Fin b → Bool) :
    ∃ r : Tape m b, ∀ z, r z=f z.1.val (c.visit m r z.1.val) z.2 := by
  let x := Nat.rec (motive:=fun _ => Fin k) c.start (fun i s => c.advance s (f i s))
  let r : Tape m b := fun z => f z.1.val (x z.1.val) z.2
  have eq (i) (l : i≤m) : c.visit m r i=x i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      rw [visit,ih (by omega)]
      change c.advance _ _ = c.advance (x j) (f j (x j))
      apply congrArg
      funext y
      rw [dif_pos (show j<m by omega)]
  exact ⟨r,fun z => by rw [eq _ (Nat.le_of_lt z.1.isLt)]⟩

variable (w a d : Nat)
def channel : Input (Slot m b) where
  can v r := ∃ F, admissible (mask a d v) w F ∧
     ∀ z, c.target m r z ∉ F z.1.val → r z=v
  existsReport v := ⟨fun _ => v,fun _ => [],⟨fun _ => Nat.zero_le _,fun _ _ => rfl⟩,fun _ _ => rfl⟩

-- A short slot address (not a report code) allows construction of a
-- common transcript. Address decoding may use the transcript itself;
-- address *selection* must be possible before receiving the current row.
theorem clash (addr : Nat → Fin k → Fin b → Nat)
    (restore : Tape m b → Nat → Nat → Nat)
    (stays : ∀ r i, i<w → restore r i=restore r 0)
    (short : ∀ r (z : Slot m b), addr z.1.val (c.visit m r z.1.val) z.2 < a+d)
    (decode : ∀ r (z : Slot m b),
      restore r z.1.val (addr z.1.val (c.visit m r z.1.val) z.2)=c.target m r z) :
    ¬(c.channel m w a d).apart := by
  obtain ⟨r,h⟩ := c.interaction m (fun i x j => decide (addr i x j<a))
  let L i := (List.range a).map (restore r i)
  let R i := (List.range d).map (fun y => restore r i (y+a))
  intro sep
  apply sep r
  · refine ⟨L,⟨fun i => by simp [L,mask],fun i g => by simp [L,stays r i g]⟩,?_⟩
    intro z clear
    rw [h]
    apply decide_eq_false
    intro low
    exact clear (List.mem_map.mpr ⟨_,List.mem_range.mpr low,decode r z⟩)
  · refine ⟨R,⟨fun i => by simp [R,mask],fun i g => by simp [R,stays r i g]⟩,?_⟩
    intro z clear
    rw [h]
    apply decide_eq_true
    apply Classical.byContradiction
    intro large
    let i := addr z.1.val (c.visit m r z.1.val) z.2
    have hi : i<a+d := short r z
    have lo : a≤i := Nat.le_of_not_lt large
    apply clear
    exact List.mem_map.mpr ⟨i-a,List.mem_range.mpr (by omega),
      by rw [Nat.sub_add_cancel lo]; exact decode r z⟩

def atAddr (x j : Nat) :=
  if h : x<k then if l : j<b then (c.emit ⟨x,h⟩ ⟨j,l⟩).val else 0 else 0

theorem unpair (i : Nat) (j : Fin b) :
    (i*b+j.val)/b=i ∧ (i*b+j.val)%b=j.val := by
  have pos := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt j.isLt,Nat.zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl,rfl⟩

theorem size {x t} (l : x<t) (j : Fin b) : x*b+j.val<t*b := by
  have h := Nat.mul_le_mul_right b (show x+1≤t from l)
  rw [Nat.succ_mul] at h
  omega

theorem upper (pw : 0<w) (sep : (c.channel m w a d).apart) :
    a+d < cap n k b m w := by
  simp only [cap,Nat.lt_min]
  constructor
  · apply Nat.lt_of_not_ge
    intro bad
    exact c.clash m w a d (fun _ x j => (c.emit x j).val) (fun _ _ l => l)
      (fun _ _ _ => rfl) (fun _ _ => Nat.lt_of_lt_of_le (Fin.isLt _) bad)
      (fun _ _ => rfl) sep
  constructor
  · apply Nat.lt_of_not_ge
    intro bad
    apply c.clash m w a d (fun _ x j => x.val*b+j.val)
      (fun _ _ l => c.atAddr (l/b) (l%b)) (fun _ _ _ => rfl)
      (fun _ z => Nat.lt_of_lt_of_le (size (Fin.isLt _) _) bad) _ sep
    intro r z
    dsimp only
    rw [(unpair _ _).1,(unpair _ _).2]
    simp [atAddr,target]
  have time : a+d<min m w*b := by
    apply Nat.lt_of_not_ge
    intro bad
    apply c.clash m w a d (fun i _ j => (if i<w then i else 0)*b+j.val)
      (fun r i l => c.atAddr (c.visit m r (if i<w then l/b else i)).val (l%b)) _ _ _ sep
    · intro r i v
      funext t
      simp [v,pw]
    · intro r z
      have l : (if z.1.val<w then z.1.val else 0)< min m w := by split <;> omega
      exact Nat.lt_of_lt_of_le (size l z.2) bad
    · intro r z
      dsimp only
      rw [(unpair _ _).1,(unpair _ _).2]
      by_cases low : z.1.val<w <;> simp [low,atAddr,target]
  exact ⟨Nat.lt_of_lt_of_le time (Nat.mul_le_mul_right b (Nat.min_le_left _ _)),
    Nat.lt_of_lt_of_le time (Nat.mul_le_mul_right b (Nat.min_le_right _ _))⟩
def forget (x : Controller n k b) : Probe n k b where
  start := ⟨x.start,x.legal⟩
  advance i _ := ⟨x.next i.val,x.stays i.val i.isLt⟩
  emit i j := ⟨_,x.valid i.val j.val i.isLt j.isLt⟩

theorem frozen (x : Controller n k b) :
    (forget x).channel m w a d = schedule alone x m w a d := by
  have eq (r : Tape m b) (i) : ((forget x).visit m r i).val=x.atTick i := by
    induction i with
    | zero => rfl
    | succ j ih =>
      change x.next ((forget x).visit m r j).val = x.next (x.atTick j)
      rw [ih]
  have same (r : Tape m b) (z : Slot m b) :
      (forget x).target m r z=route x m z := congrArg (fun i => x.emit i z.2.val) (eq r z.1.val)
  have C (i : Nat) (F : List Nat) : clear alone i F ↔ i ∉ F :=
    ⟨fun h => h i rfl,fun h _ e => e ▸ h⟩
  simp only [channel,schedule,same,C]
end Probe

variable {J : Type} [Nonempty J]
variable (s : Panel.Stream) (D H K n k b m w : Nat) (a d : J → Nat)

def adaptive :=
  ∃ c : Probe n k b, Regime.robustControl
    (fun i => c.channel m w (a i) (d i)) s D H K

theorem noGain (pw : 0<w) :
    adaptive s D H K n k b m w a d ↔ Regime.device s D H K n k b m w a d := by
  constructor
  · rintro ⟨x,t⟩
    obtain ⟨ok,tag,h⟩ := (Regime.exact _ _ _ _ _).mp t
    apply (Regime.commonCode _ _ _ _ _ _ _ _ _ _ _ pw).mpr
    refine ⟨ok,tag,?_⟩
    intro i j e
    apply x.upper m w (a i) (d j) pw
    exact h i j e
  · rintro ⟨x,t⟩
    exact ⟨Probe.forget x,by simp only [Probe.frozen];exact t⟩

theorem price (pw : 0<w) (z : Front.Plan) (pm : 0<m) :
    adaptive (z.model m pm) D H K n k b m w a d ↔
      z.fits m D H ∧ (∀ j, a j+d j < cap n k b m w) ∧
      ¬Packing.spread a (fun j => cap n k b m w - 1 - d j) (fun _ => True) (K+1) := by
  rw [noGain _ _ _ _ _ _ _ _ _ _ _ pw]
  exact Regime.jointPrice _ _ _ _ _ _ _ _ _ _ pw z pm
end Trust.Feedback
