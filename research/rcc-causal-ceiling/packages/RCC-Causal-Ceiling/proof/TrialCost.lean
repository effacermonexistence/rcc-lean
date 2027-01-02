import ArbitraryCore
import ScopeGrowth
namespace TrialCost
open Workshop Workshop.Kind TraceBudget Lineage

theorem maximumPath : Walk (Rewrite rules) [root] 4 [] :=
    (.step (a:=0) (b:=4) (Rewrite.issue (R:=rules) [] [] (x:=root) (u:=[pair,pair]) (c:=0) (by decide +kernel))
    (.step (a:=0) (b:=4) (Rewrite.issue (R:=rules) [] [pair] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=3) (Rewrite.issue (R:=rules) [] [leaf,pair] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=2) (Rewrite.issue (R:=rules) [] [pair] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=0) (b:=2) (Rewrite.issue (R:=rules) [] [] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=1) (Rewrite.issue (R:=rules) [] [leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=0) (Rewrite.issue (R:=rules) [] [] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.nil []))))))))

theorem omissionPath : Walk (Rewrite rules) [pair] 2 [] :=
    (.step (a:=0) (b:=2) (Rewrite.issue (R:=rules) [] [] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=1) (Rewrite.issue (R:=rules) [] [leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=0) (Rewrite.issue (R:=rules) [] [] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.nil []))))

theorem racePath : Walk (Rewrite rules) [root] 4 [] :=
    (.step (a:=0) (b:=4) (Rewrite.issue (R:=rules) [] [] (x:=root) (u:=[pair,pair]) (c:=0) (by decide +kernel))
    (.step (a:=0) (b:=4) (Rewrite.issue (R:=rules) [] [pair] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=3) (Rewrite.issue (R:=rules) [] [leaf,pair] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=2) (Rewrite.issue (R:=rules) [] [pair] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=0) (b:=2) (Rewrite.issue (R:=rules) [] [] (x:=pair) (u:=[leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=1) (Rewrite.issue (R:=rules) [] [leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=0) (Rewrite.issue (R:=rules) [] [] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.nil []))))))))

theorem alternatePath : Walk (Rewrite rules) [root] 3 [] :=
    (.step (a:=0) (b:=3) (Rewrite.issue (R:=rules) [] [] (x:=root) (u:=[leaf,leaf,leaf]) (c:=0) (by decide +kernel))
    (.step (a:=1) (b:=2) (Rewrite.issue (R:=rules) [] [leaf,leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=1) (Rewrite.issue (R:=rules) [] [leaf] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.step (a:=1) (b:=0) (Rewrite.issue (R:=rules) [] [] (x:=leaf) (u:=[]) (c:=1) (by decide +kernel))
    (.nil [])))))

def fresh5 : List Nat := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 8, 64, 75, 0, 0, 0, 4, 0, 16, 128, 149, 0, 32, 256, 294, 512, 568, 960, 1023]
theorem recorded5 : fresh5=PipeRows.first := by decide +kernel

def fresh7 : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 64, 0, 1024, 32768, 33867, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 128, 0, 2048, 65536, 67733, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 256, 0, 4096, 131072, 135462, 0, 0, 0, 512, 0, 8192, 262144, 270904, 0, 16384, 524288, 541632, 1048576, 1080320, 2064384, 2097151]
theorem recorded7 : fresh7=PipeRows.second := by decide +kernel

def decisions : List (Nat × Nat × Nat) := [(7, 15, 0), (7, 124, 1048576), (6, 60, 0), (6, 15, 1), (7, 127, 2097151)]

theorem handoff :
    decisions=[(7,15,0),(7,124,1048576),(6,60,0),(6,15,1),(7,127,2097151)] := by decide +kernel

theorem joint (i : Fin 128) :
    (Coupling.afford (Rewrite rules) [root] (PipeRows.mass 7 i.val) →
      PipeRows.cell fresh7 i.val=0) ∧
    (Coupling.afford (Rewrite rules) [pair] (7-PipeRows.mass 7 i.val) →
      0<PipeRows.cell fresh7 i.val) := by
  rw [recorded7]
  exact previousBoard i
end TrialCost
