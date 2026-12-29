import Minimum
namespace Audit.Run
def bools : Enum Bool := ⟨[false,true],by intro b;cases b <;> simp⟩
def one : Enum Unit := ⟨[()],by simp⟩
def switch (visible : Bool) : Table Bool Bool Unit Bool Unit where
  xs := bools
  ss := bools
  cs := one
  acts := bools
  obs := one
  defaultA := false
  init _ := true
  safe _ := true
  read x := visible && x
  step _ _ _ _ _ := true
  ok x _ a _ _ := decide (x=a)
def plain := {switch false with ok := fun _ _ _ _ _ => true}

theorem visible : (switch true).minimum=some 2 := by decide +kernel
theorem blind : (switch false).minimum=none := by decide +kernel
theorem free : plain.minimum=some 1 := by decide +kernel
theorem optimum :
    Info.Least (Info.Live (switch true).game (switch true).read) 2 :=
  (switch true).optimal false rfl visible
theorem impossible : ¬∃ k,Info.Live (switch false).game (switch false).read k :=
  ((switch false).noneIff false rfl).mp blind

#eval (switch true).minimum
#eval (switch false).minimum
#eval plain.minimum
end Audit.Run
