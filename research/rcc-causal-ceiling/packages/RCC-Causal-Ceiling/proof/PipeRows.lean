import SelectiveE
namespace PipeRows

-- Measurements: binary positions correspond to the registered pipe order.
-- Contact bits refer to the scripted relinquishments, EOF bits are read().
def small : List Nat := [7, 11, 19, 13, 21, 25, 14, 22, 26, 28]
def first : List Nat := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 8, 64, 75, 0, 0, 0, 4, 0, 16, 128, 149, 0, 32, 256, 294, 512, 568, 960, 1023]
def large : List Nat := [31, 47, 79, 55, 87, 103, 59, 91, 107, 115, 61, 93, 109, 117, 121, 62, 94, 110, 118, 122, 124]
def second : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 64, 0, 1024, 32768, 33867, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 128, 0, 2048, 65536, 67733, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 256, 0, 4096, 131072, 135462, 0, 0, 0, 512, 0, 8192, 262144, 270904, 0, 16384, 524288, 541632, 1048576, 1080320, 2064384, 2097151]

def response (p : Nat) : List Nat → Nat
  | [] => 0
  | t::L => (if p &&& t=t then 1 else 0) + 2 * response p L
def cell (v : List Nat) (i : Nat) := (v[i]?).getD 99999999
def bits (x : Nat) : Mobile.Bits := fun j => x.testBit j
def mass (n x : Nat) := Mobile.onCount n (bits x)

theorem rowsFive :
    ∀ x : Fin 32, cell first x.val=response x.val small := by decide +kernel
theorem rowsSeven :
    ∀ x : Fin 128, cell second x.val=response x.val large := by decide +kernel

theorem iffFive :
    ∀ x : Fin 32, 0<cell first x.val ↔ 3≤mass 5 x.val := by decide +kernel
theorem iffSeven :
    ∀ x : Fin 128, 0<cell second x.val ↔ 5≤mass 7 x.val := by decide +kernel

theorem twoWriters :
    cell first 3=0 ∧ 0<cell first 28 := by decide +kernel
theorem firstTwoWindows :
    0<cell first 15 ∧ cell second 15=0 := by decide +kernel
theorem thirdWindow :
    0<cell second 63 ∧ 0<cell second 79 := by decide +kernel

-- Normal service and veto bounds at any recorded mask, not just examples.
theorem instrumentFive (x : Fin 32) :
    (5≤mass 5 x.val+2 → 0<cell first x.val) ∧
    (mass 5 x.val≤2 → cell first x.val=0) := by
  have := iffFive x;omega
theorem instrumentSeven (x : Fin 128) :
    (7≤mass 7 x.val+2 → 0<cell second x.val) ∧
    (mass 7 x.val≤4 → cell second x.val=0) := by
  have := iffSeven x;omega
end PipeRows
