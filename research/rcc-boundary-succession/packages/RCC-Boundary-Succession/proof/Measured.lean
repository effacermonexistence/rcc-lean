import AuthorityB
namespace Measured
open Desk
-- (status byte, actual effect token); 0 = empty, 33 = !, 65 = A, 66 = B
def records : List (List (Nat × Nat)) :=
  [[(0,0), (0,0), (17,0), (18,0), (0,0), (0,0), (0,0), (0,0), (3,0), (3,0), (19,0), (19,0), (3,0), (3,0), (3,0), (3,0)],
   [(1,0), (1,0), (1,0), (1,0), (1,0), (32,33), (1,0), (1,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(2,0), (2,0), (2,0), (2,0), (2,0), (75,66), (2,0), (2,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)],
   [(4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (71,66), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0), (4,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (70,66), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (0,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (11,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (69,65), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0)],
   [(7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (68,65), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0)],
   [(9,0), (9,0), (9,0), (9,0), (9,0), (64,65), (9,0), (9,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(10,0), (10,0), (10,0), (10,0), (10,0), (43,33), (10,0), (10,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0), (8,0)],
   [(11,0), (11,0), (26,0), (11,0), (25,0), (11,0), (11,0), (11,0), (8,0), (8,0), (24,0), (8,0), (24,0), (8,0), (8,0), (8,0)]]

def observed (c : Code) (i : Inp) : Nat × Nat :=
  ((records[c.val]?).getD [])[i.val]?.getD (255,255)

def flag (b : Bool) : Nat := if b then 1 else 0
def expected (a : Report × Code) : Nat × Nat :=
  (a.2.val+16*flag a.1.1+32*flag a.1.2.1+64*flag a.1.2.2,
   if a.1.2.1 then 33 else if a.1.2.2 then (if lane a.2 then 66 else 65) else 0)

def read (c : Code) (i : Inp) : Report × Code :=
  let e := observed c i
  ((e.1/16%2==1,e.2==33,(e.2==65 || e.2==66)),⟨(e.1%16)%12,Nat.mod_lt _ (by decide)⟩)

-- Exact equality also checks every raw next nibble, event, flip direction
-- and acknowledgment. The modulo in read cannot excuse an invalid row.
theorem bytes : ∀ c i, observed c i=expected (raw c i) := by decide +kernel

theorem decoded : ∀ c i, read c i=raw c i := by decide +kernel

def diagram : Wire.Iso reference read :=
  ⟨pack,unpack,iso.back,iso.forth,fun s i =>
    (decoded (pack s) i).trans (iso.square s i)⟩

theorem forward (x : State) (l : List Inp) :
    Wire.play read (pack x) l =
    ((Wire.play reference x l).1,pack (Wire.play reference x l).2) :=
  diagram.trace x l

theorem backward (c : Code) (l : List Inp) :
    Wire.play reference (unpack c) l =
    ((Wire.play read c l).1,unpack (Wire.play read c l).2) :=
  diagram.traceBack c l
end Measured
