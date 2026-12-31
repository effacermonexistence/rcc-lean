import Integrated
open Counterviews
example : Mobile.allow 0 1 [[0],[1]]=true := by decide +kernel
example : Mobile.allow 0 1 [[1,0]]=false := by decide +kernel
example : Mobile.allow 0 1 [[0,0,0]]=true := by decide +kernel
example : Mobile.allow 1 1 yesRows=false := by decide +kernel
example : Mobile.allow 1 1 noRows=true := by decide +kernel
example : view yesRows≠view noRows := by decide +kernel
example : Turnover.grant 1 1 [[[0,1],[2,3]]]=false := by decide +kernel
example : Turnover.grant 1 1 [[[0,1]],[[2,3]]]=true := by decide +kernel
example : HiddenChanges.permit 1 1 2 [[0,1],[2,3],[0,1]]=false := by decide +kernel
example : HiddenChanges.permit 1 1 3 [[0,1],[2,3],[0,1]]=true := by decide +kernel
example : HiddenChanges.permit 1 1 2 [[0,1],[0,1],[2,3]]=true := by decide +kernel
example : HiddenChanges.permit 1 1 1 [[0],[2],[3]]=true := by decide +kernel
example : HiddenChanges.permit 1 1 3 [[0,1,2],[],[]]=false := by decide +kernel
example : HiddenChanges.permit 0 0 1 [[],[]]=true := by decide +kernel
example : OnlineWindow.deadline 12 4 + 2 = 16 := by decide +kernel
example : OnlineWindow.deadline 12 4 + 2 = 18 := by decide +kernel
example : OnlineWindow.passes 0 1 (fun _ _ => true) 0 [[0],[1]]=true := by decide +kernel
example : OnlineWindow.passes 0 1 (fun _ _ => false) 0 [[0,1]]=true := by decide +kernel
example : Sink.emitted (Sink.veto ⟨0,1,0,false⟩) 0=0 := by decide +kernel
example : Sink.emitted (Sink.veto ⟨0,0,2,false⟩) 1≠0 := by decide +kernel
