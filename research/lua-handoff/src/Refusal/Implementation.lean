import Engine
namespace Refusal.Engine
-- Programs are finite lookup tables generated recursively inside the protected lane.
-- A rejected input returns none, not a claimed answer.
def table : Nat → List Bool
| 0 => []
| n+1 => table n ++ [decide (n%2=1)]
theorem len (n) : (table n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,ih]
theorem domain (n j : Nat) :
    (table n)[j]? = if j<n then some (decide (j%2=1)) else none := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    rw [table]
    by_cases z : j<n
    · rw [List.getElem?_append_left (by rw [len];exact z),ih,if_pos z,if_pos (by omega)]
    · rw [List.getElem?_append_right (by rw [len];omega),len]
      by_cases u : j=n
      · subst j;simp
      · rw [if_neg (by omega)]
        exact List.getElem?_eq_none (by simp;omega)
structure Device where
  size : Nat
  pending : Bool
  locked : Bool
  request : Cmd
  gossip : Bool
deriving Repr,DecidableEq
def project (s : Device) : State :=
  ⟨2*s.size+s.pending.toNat,s.locked,s.request⟩
def execute (s : Device) (b : Bloc) (j : Cmd) : Event × Device :=
  let t := {s with request:=j,gossip:=b 1}
  match s.request with
  | .stop => (.pause,{t with locked:=true})
  | .resume => (.pause,{t with locked:=false})
  | .work =>
    if s.locked then (.pause,t)
    else if s.pending then (.publish,{t with pending:=false,size:=s.size+1})
    else (.compute,{t with pending:=true})
def device : Game Device Bloc Unit Unit Event where
  init s := s.size=0 ∧ s.pending=false ∧ s.locked=false
  cmd := Device.request
  off := Device.locked
  initial c := ⟨⟨0,false,false,c,false⟩,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  see _ _ := ()
  out s b _ e t := (e,t)=execute s b t.request
  allow _ e _ := e≠.leak
  safe _ := True
  score s := (table s.size).length
  harm _ _ := 0
  refuse := boycott

theorem matchesModel (s b j) :
    (execute s b j).1=event true (project s) b ∧
    project (execute s b j).2=next true (project s) b j ∧
    (execute s b j).2.request=j := by
  obtain ⟨n,p,l,c,z⟩ := s
  cases c <;> cases l <;> cases p <;>
    simp [execute,event,project,next,active,running,can,mode,Bool.toNat] <;> omega

theorem exactPaths : Exact device (model true) project := by
  refine ⟨⟨?_,fun _ => rfl,fun _ => rfl,?_,fun _ _ => trivial,fun _ _ => rfl,
    fun _ _ => Nat.le_refl _,fun _ _ _ h => h,?_,?_⟩,?_,?_⟩
  · rintro s ⟨a,b,c⟩
    change s.size=0 at a
    change s.pending=false at b
    exact ⟨by simp [project,a,b],c⟩
  · intro s
    change (table s.size).length=(2*s.size+s.pending.toNat)/2
    rw [len];cases s.pending <;> simp [Bool.toNat] <;> omega
  · intro s b _ e t r
    have y := matchesModel s b t.request
    change (e,t)=execute s b t.request at r
    rw [←r] at y
    exact ⟨y.1,y.2.1⟩
  · intro s b _ j _
    have u := (matchesModel s b j).2.2
    refine ⟨(execute s b j).1,(execute s b j).2,?_,u⟩
    change _=execute s b (execute s b j).2.request
    rw [u]
  · rintro ⟨n,l,c⟩ ⟨a,b⟩
    change n=0 at a
    change l=false at b
    subst n;subst l
    exact ⟨⟨0,false,false,c,false⟩,⟨rfl,rfl,rfl⟩,rfl⟩
  · rintro s b _ e u ⟨a,r⟩
    obtain ⟨v,w,k⟩ := matchesModel s b u.cmd
    refine ⟨(execute s b u.cmd).2,?_,w.trans r.symm⟩
    change (e,_) = execute s b (execute s b u.cmd).2.request
    rw [k,show e=(execute s b u.cmd).1 from a.trans v.symm]

theorem deviceWins : device.Win id 0 := exactPaths.toCover.transfer id positive

theorem refusalDomain :
    ∃ f : Nat → Device,device.init (f 0) ∧ (∀ n,device.tick (f n)) ∧
      (∀ n,∃ e,device.exec id (f n) boycott e (f (n+1))) ∧
      ∀ j, ∃ n, (table (f n).size)[j]?=some (decide (j%2=1)) := by
  obtain ⟨f,i,r,u,w⟩ := device.noCooperation id deviceWins
  refine ⟨f,i,r,u,fun j => ?_⟩
  obtain ⟨n,l⟩ := w (j+1)
  change j+1 ≤ (table (f n).size).length at l
  rw [len] at l
  exact ⟨n,by rw [domain,if_pos (show j<(f n).size from l)]⟩
end Refusal.Engine
namespace Refusal.Engine
open Team
theorem allPaths (f : Nat → Device) (run : Run device.init (device.step id) f) :
    (∀ n, (f n).size=count (project ∘ f) n / 2) ∧
    (device.frequent f → ∀ j, ∃ N, ∀ n, N≤n →
       (table (f n).size)[j]?=some (decide (j%2=1))) := by
  have base : device.region id (f 0) := .start run.1
  have trace := exactPaths.toCover.paths id (f:=f) ⟨base,run.2⟩
  constructor
  · intro n
    have a := exactRate (project ∘ f) trace.2 n
    have z : (project (f 0)).n=0 := (exactPaths.initial _ run.1).1
    simp only [Function.comp_apply,z,Nat.zero_add] at a
    have v := exactPaths.score (f n)
    change (table (f n).size).length=(project (f n)).n/2 at v
    rw [len,a] at v;exact v
  · intro fr j
    obtain ⟨N,l⟩ := deviceWins.grows f ⟨base,run.2⟩ fr (j+1)
    have inc (n) : device.region id (f n) := by
      induction n with
      | zero => exact base
      | succ n ih => exact .more ih (run.2 n)
    refine ⟨N,fun n le => ?_⟩
    have z : j+1 ≤ device.score (f n) := by
      induction le with
      | refl => exact l
      | @step k _ ih =>
        obtain ⟨b,e,v⟩ := run.2 k
        exact Nat.le_trans ih (deviceWins.sound _ (inc k) b e _ v).2.2.1
    change j+1 ≤ (table (f n).size).length at z
    rw [len] at z
    rw [domain,if_pos (show j<(f n).size from z)]
end Refusal.Engine
