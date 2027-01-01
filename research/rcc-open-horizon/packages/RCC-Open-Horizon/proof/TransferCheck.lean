import Pause
namespace TransferCheck
open Terminal Slot WordBudget
def kind : Slot → Bool
  | due _ => true
  | _ => false

def pairing : Slot → Slot → Bool
  | due a,due b => decide (b≤a)
  | due _, _ => false
  | _,due _ => false
  | _,_ => true

def allowance (duration : Nat) : Slot → Bool
  | due d => decide (duration≤d)
  | _ => true

theorem pairingSpec (a b : Slot) : pairing a b=true ↔ matchSlot a b := by
  cases a <;> cases b <;> simp [pairing,matchSlot]
theorem kindSpec (a : Slot) : kind a=true ↔ debt a := by
  cases a <;> simp [kind,debt]
theorem timeSpec (r : Nat) (a : Slot) : allowance r a=true ↔
    ∀ d, a=due d → r≤d := by
  cases a <;> simp [allowance]

variable {n : Nat}
def grants (s : Ledger n) (i : Fin n) := !s.stopped && decide (s.atId i=free)
theorem grantsSpec (s : Ledger n) (i : Fin n) :
    grants s i=true ↔ capable s i := by simp [grants,capable]

def check (x y : Ledger n) :=
  decide (y.stopped=x.stopped) &&
  (List.finRange n).all (fun i =>
    (!grants y i || grants x i) && pairing (x.atId i) (y.atId i))

def delay (r : Nat) (x y : Ledger n) :=
  (List.finRange n).all (fun i => allowance r (x.atId i)) &&
    check (Pause.age r x) y

def common (x y : Ledger n) :=
  decide (x.stopped=y.stopped) &&
    (List.finRange n).all (fun i => decide (kind (x.atId i)=kind (y.atId i)))

theorem logical (a b : Bool) :
    (!a || b)=true ↔ (a=true → b=true) := by cases a <;> cases b <;> decide

theorem reflects (x y : Ledger n) :
    check x y=true ↔ carry x y := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,full,
    forall_const,logical,grantsSpec,pairingSpec,carry]
  exact and_congr_right (fun _ => ⟨fun f => ⟨fun i => (f i).1,fun i => (f i).2⟩,
    fun h i => ⟨h.1 i,h.2 i⟩⟩)

theorem audit (x y : Ledger n) :
    check x y=true ↔ refines x y :=
  (reflects x y).trans (Futures.exact _ (full n) x y).symm

theorem timing (r : Nat) (x y : Ledger n) :
    delay r x y=true ↔ Pause.preserves x y r := by
  rw [Pause.exact _ (full n)]
  simp only [delay,Bool.and_eq_true,List.all_eq_true,full,forall_const,timeSpec,
    reflects,Pause.enough]

theorem agreement (x y : Ledger n) :
    common x y=true ↔ ∃ t, refines x t ∧ refines y t := by
  rw [Merge.iffCommon _ (full n)]
  simp only [common,Bool.and_eq_true,List.all_eq_true,full,forall_const,
    decide_eq_true_eq,Merge.compatible]
  apply and_congr_right;intro _
  apply forall_congr';intro i
  rw [← kindSpec,← kindSpec]
  exact Bool.eq_iff_iff

def oldTicket : Ledger 1 := ⟨false,fun _ => due 1⟩
def repriced : Ledger 1 := ⟨false,fun _ => due 2⟩
def now : Ledger 1 := ⟨false,fun _ => due 0⟩
def gone : Ledger 1 := ⟨false,fun _ => spent⟩

theorem deadlines :
    check oldTicket repriced=false ∧ delay 1 oldTicket oldTicket=false ∧
    delay 1 oldTicket now=true ∧ delay 2 oldTicket now=false := by decide +kernel

theorem dropped :
    check oldTicket gone=false ∧ common oldTicket gone=false ∧
    common oldTicket repriced=true := by decide +kernel

theorem bits : words 2 3=189 ∧ words 1 2=25 ∧ words 0 1=5 := by decide +kernel
end TransferCheck
