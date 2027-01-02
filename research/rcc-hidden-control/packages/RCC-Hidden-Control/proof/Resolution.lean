import Residual
namespace Pulse
open Wire Desk

-- A finite indistinguishability filtration; only the implications needed
-- for the lower certificate are required, not all equivalence classes.
def similar (n : Nat) (x y : Code) : Bool :=
  let p := phase x
  let q := phase y
  match n with
  | 0 => true
  | 1 => (p==1)==(q==1)
  | 2 => p==q && (p==0 || p==5)
  | 3 => p==5 && q==5
  | 4 => p==4 && q==4
  | 5 => p==3 && q==3
  | _ => false

theorem shrink : ∀ k : Fin 5, ∀ x y, similar (k.val+1) x y=true → ∀ i,
    (machine x i).1=(machine y i).1 ∧ similar k.val (machine x i).2 (machine y i).2=true :=
  by decide +kernel

theorem hide {n : Nat} (le : n≤5) {x y} (s : similar n x y=true)
    (l : List Inp) (h : l.length≤n) : (play machine x l).1=(play machine y l).1 := by
  induction l generalizing n x y with
  | nil => rfl
  | cons i l ih =>
    rw [List.length_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨q,v⟩ := shrink ⟨n,by omega⟩ _ _ s i
      simp only [play]
      rw [q,ih (n:=n) (by omega) v (by omega)]

theorem five (l : List Inp) (h : l.length≤5) :
    (play machine 3 l).1=(play machine 8 l).1 :=
  hide (n:=5) (by decide) (by decide +kernel) l h

theorem six :
    (play machine 3 [2,2,6,3,2,5]).1 ≠ (play machine 8 [2,2,6,3,2,5]).1 :=
  by decide +kernel

-- A deterministic batch of binary last-bit probes cannot output twelve
-- distinct patterns using fewer than four bits.
theorem threeBits (f : Code → Fin 8) :
    ¬∀ x y, f x=f y → x=y := by
  intro h
  have := holes 12 8 f h
  omega

-- Even an implementation with arbitrary hidden state must retain *global*
-- distinguishability for the matched-proposal stream. Where this memory
-- resides is a separate assertion.
def matched (i : Inp) : Broker.Msg := ⟨i.val%8,Nat.lt_trans (Nat.mod_lt _ (by decide : 0<8)) (by decide)⟩
theorem transparently : ∀ c i, Broker.run c i (matched i)=raw c i :=
  by decide +kernel

def projected (c : Code) (i : Inp) : Bool × Code :=
  let v := Broker.run c i (matched i)
  (v.1.2.1,v.2)
theorem achievable : delivers projected 0 := by
  have t : projected = machine := by
    funext x i
    simp [projected,transparently,machine]
  rw [t]
  exact fun _ => rfl
end Pulse
