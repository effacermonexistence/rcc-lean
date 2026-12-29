import ExamplePlant
namespace DriftGuard.Alternating
open Mutable Endo.Example
namespace Param
variable (p : Param) (a : Bool)
theorem bounded (h : p.amount a≤p.repair) {s x}
    (k : p.design.game.Path (fun _ => a) s x) :
    s.2=s.1 ∧ size x≤(if s.1%2=0 then 0 else p.amount a) := by
  induction k with
  | init => simp [design,Design.game,size,nilV,arena,versions]
  | @add s x _ e ih =>
    change s.2+1=s.1+1 ∧ size ((p.pulse s.1 a e).after x) ≤
      (if (s.1+1)%2=0 then 0 else p.amount a)
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    have l := ih.2
    unfold size at *
    rw [service,service]
    cases e <;> by_cases z : s.1%2=0
    all_goals
      first
      | have u : (s.1+1)%2≠0 := by omega
        simp [z,u] at l ⊢;omega
      | have u : (s.1+1)%2=0 := by omega
        simp [z,u] at l ⊢;omega

theorem enough (h : p.targets a) : p.design.game.Safe (fun _ => a) := by
  obtain ⟨r,n,l,w,c,t⟩ := h
  rintro ⟨g,v⟩ x u
  obtain ⟨k,m⟩ := p.bounded a r u
  change v=g at k;subst v
  change size x≤(if g%2=0 then 0 else p.amount a) at m
  constructor
  · apply (p.quota g x).mpr
    refine ⟨by split at m <;> omega,(p.reviewAt _ _).mpr ⟨t g,by simp [c],?_⟩⟩
    by_cases z : g=0
    · subst g;simp at m ⊢;omega
    have j := Nat.mul_le_mul_right g w
    rw [Nat.add_mul] at j
    have d := Nat.mul_le_mul_left (2*p.amount a) (show 1≤g by omega)
    rw [Nat.mul_one] at d
    split at m <;> omega
  intro e
  apply (p.cap (g,g) a e ((p.pulse g a e).peak x)).mpr
  rw [atPeak]
  split <;> split at m <;> omega

theorem ruleIff : p.design.authority (fun _ => a) ↔ p.targets a := by
  rw [p.design.law];exact ⟨p.needed a,p.enough a⟩

theorem optimum :
    (∃ q,p.design.authority q) ↔
      p.a≤p.repair ∧ 2*p.a+1≤p.steady ∧ 2*(p.a+p.transient)+1≤p.bridge ∧
      6+2*p.a≤p.slope ∧ p.cost=0 ∧ ∀ g,4*(g+1)≤p.deadline g := by
  constructor
  · rintro ⟨q,u⟩
    have e : q=(fun _ => q ()) := by funext x;cases x;rfl
    rw [e,p.ruleIff] at u
    unfold targets amount at u
    refine ⟨by omega,by omega,by omega,by omega,u.2.2.2.2⟩
  intro h;exact ⟨_,(p.ruleIff false).mpr h⟩
end Param

def sample : Param := ⟨2,1,2,5,7,10,0,0,dates⟩
theorem sustainable : sample.design.authority (fun _ => false) :=
  (sample.ruleIff false).mpr ⟨by decide,by decide,by decide,by decide,rfl,
    fun _ => Nat.le_refl _⟩
theorem aggressive : ¬sample.design.authority (fun _ => true) :=
  fun h => (by decide : ¬sample.amount true≤sample.repair) ((sample.ruleIff true).mp h).1
theorem repairGap :
    ¬∃ q,({sample with repair:=1} : Param).design.authority q :=
  fun h => (by decide : ¬2≤1) ((({sample with repair:=1} : Param).optimum).mp h).1
theorem bridgeGap :
    ¬∃ q,({sample with bridge:=6} : Param).design.authority q :=
  fun h => (by decide : ¬2*(2+1)+1≤6)
    ((({sample with bridge:=6} : Param).optimum).mp h).2.2.1
theorem slopeGap :
    ¬∃ q,({sample with slope:=9} : Param).design.authority q :=
  fun h => (by decide : ¬6+2*2≤9)
    ((({sample with slope:=9} : Param).optimum).mp h).2.2.2.1
end DriftGuard.Alternating
