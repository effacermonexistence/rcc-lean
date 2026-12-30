import Std
namespace Example
-- Three older modes prohibit actions a, b, c respectively. A fourth mode
-- needs an audit-backed isolation action. Ordinary modes are indistinguishable
-- without the attested channel. The fourth has a separate checked reading.
def oneCommon (r : Nat) : Bool :=
 ([0,1,2] : List Nat).any fun a => a != 0 && a != 1 && (r == 0 || a != 2)
def twoCommon (r : Nat) : Bool :=
 ([0,1,2] : List Nat).any fun a =>
 ([0,1,2] : List Nat).any fun b =>
 ([0,1,2] : List Nat).all fun i => (r == 0 && i == 2) || a != i || b != i
def opt (r width : Nat) : Nat :=
 [false,true].foldl (fun best sensor =>
 [false,true].foldl (fun z audit =>
 [false,true].foldl (fun y relay =>
 [false,true].foldl (fun x spare =>
 if (relay || spare) && r < 3 && (r < 2 || audit) &&
   (sensor || oneCommon r || (width >= 2 && twoCommon r)) then
   min x ((if relay then 1 else 0)+(if spare then 2 else 0)+
     (if sensor then 3 else 0)+(if audit then 7 else 0))
 else x) y) z) best) 99
theorem costs : ([0,1,2,3,4].map (fun r => (opt r 1,opt r 2))) =
 [(1,1),(4,1),(11,8),(99,99),(99,99)] := by decide
end Example
