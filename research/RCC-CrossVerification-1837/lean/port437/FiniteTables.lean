module
public import Bridge
@[expose] public section

namespace Cross.Table
open Cross.Stream
open Wire (System Span)
variable {b : Span} (s : System) (c : s.reserve)

theorem unpackPrefix (x : Digits b) (n i : Nat) (l : i<n) :
    unpack b n (pack x 0 n) i=x i := by
  apply Fin.ext
  simp only [unpack]
  rw [prefixRank x (Nat.zero_le (i+1)) l,letter x (Nat.zero_le i)]

def use (i : Nat) := s.cut c (owner s c i+2)
def pre (x : Nat) := (header s c (unpack s.t (s.cut c 1) x)).val
def emit (i x : Nat) := (send s c (unpack s.t (use s c i) x) i).val
def read (k i x : Nat) := (receive s c k (unpack s.r (i+1) x) i).val
theorem preSpec (x : Digits s.t) :
    pre s c (pack x 0 (s.cut c 1)) = (header s c x).val :=
  congrArg Fin.val (headerQuery s c _ _ (unpackPrefix x _))
theorem emitSpec (x : Digits s.t) (i : Nat) :
    emit s c i (pack x 0 (use s c i)) = (send s c x i).val :=
  congrArg Fin.val (query s c _ _ _ (unpackPrefix x _))
theorem readSpec (p : Nat) (y : Digits s.r) (i : Nat) :
    read s c p i (pack y 0 (i+1)) = (receive s c p y i).val :=
  congrArg Fin.val (timely s c _ _ _ _ (unpackPrefix y _))

def digit (x : Digits s.t) : Digits s.r := fun i =>
  ⟨emit s c i (pack x 0 (use s c i)), by rw [emitSpec];exact (send s c x i).isLt⟩
theorem equations (x : Digits s.t) (i : Nat) :
    read s c (pre s c (pack x 0 (s.cut c 1))) i
      (pack (digit s c x) 0 (i+1))=(x i).val := by
  have d : digit s c x=send s c x := funext (fun j => Fin.ext (emitSpec s c x j))
  rw [d,readSpec,preSpec,roundtrip]
theorem emptyNotNeeded : Wire.demo.Valid Wire.demoCap Wire.sample := by
  intro j
  cases j with
  | zero => decide +kernel
  | succ j =>
    simp only [Wire.sample,if_neg (show j+1≠0 by omega)]
    exact Wire.demo.t.pos _ _
end Cross.Table

#print axioms Cross.Table.unpackPrefix
#print axioms Cross.Table.preSpec
#print axioms Cross.Table.emitSpec
#print axioms Cross.Table.readSpec
#print axioms Cross.Table.equations
#print axioms Cross.Table.emptyNotNeeded
