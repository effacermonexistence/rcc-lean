import UCB
import UnifiedRates
namespace UCB
open FiveRates JointRate
variable {S K : Type}
structure Plan (S K : Type) where
 g : Game S K
 initial : ∃ x,g.seed x
 ready : ∀ s, g.ok s → ∃ t,g.edge s t
 fee : Nat
 charge : S → S → Nat
 history : S → History
 unitCost : Nat
 clock : Trace
 mono : Rising clock
 slots : Nat

variable (p : Plan S K)
abbrev World := {s : S // Reach p.g s}
def past (x : World p) := p.history x.val
def bill (x : World p) := load p.unitCost (past p x)
def clash (x y : World p) (i : Nat) :=
 (past p x).target ≠ (past p y).target ∧ i < p.slots ∧
 p.clock i ≤ (past p x).drift+(past p y).drift+1
def need (x y : World p) (i : Nat) :=
 bill p x + bill p y + (i+1) - 2*p.slots

def stop (h : Nat) := viable p.unitCost (past p) p.clock p.slots h
theorem stopping (h) :
 stop p h ↔ (∀ x,bill p x ≤ p.slots) ∧
 (∀ x y i,clash p x y i → need p x y i ≤ h) := by
 unfold stop
 rw [twoWitness _ _ _ p.mono]
 unfold clash need bill
 constructor
 · rintro ⟨u,v⟩
   refine ⟨u,?_⟩
   rintro x y i ⟨a,b,c⟩
   have := v x y a i b c
   omega
 · rintro ⟨u,v⟩
   refine ⟨u,?_⟩
   intro x y a i b c
   have := v x y i ⟨a,b,c⟩
   have := u x
   have := u y
   omega

-- A single reserve is allocated before learning the interruption history.
def funded (b : Nat) :=
 wins p.g ∧ ∃ r h,p.fee+r+h ≤ b ∧
   (∀ s n,Spend p.g p.charge s n → n ≤ r) ∧ stop p h

def cut (b : Nat) :=
 cert p.g ∧ (∀ x,bill p x ≤ p.slots) ∧
 ∀ s n,Spend p.g p.charge s n →
  p.fee+n ≤ b ∧ ∀ x y i,clash p x y i → p.fee+n+need p x y i ≤ b

theorem joint (b) : funded p b ↔ cut p b := by
 constructor
 · rintro ⟨w,r,h,t,a,z⟩
   obtain ⟨u,v⟩ := (stopping p h).mp z
   refine ⟨(boundary _).mp w,u,?_⟩
   intro s n j
   have := a s n j
   exact ⟨by omega,fun x y i k => by have := v x y i k; omega⟩
 · rintro ⟨w,u,v⟩
   let P := fun r => ∀ s n,Spend p.g p.charge s n → n ≤ r
   have h : ∃ r, P r := ⟨b,fun s n j => by have := (v s n j).1; omega⟩
   obtain ⟨r,a,m⟩ := leastNat P h
   have att : ∃ s,Spend p.g p.charge s r := by
     by_cases z : r=0
     · obtain ⟨s,q⟩ := p.initial
       exact ⟨s,z.symm ▸ Spend.zero q⟩
     · apply Classical.byContradiction
       intro no
       have h' : P (r-1) := by
         intro s n j
         have ne : n ≠ r := fun e => no ⟨s,e ▸ j⟩
         have := a s n j
         omega
       have := m _ h'
       omega
   obtain ⟨s,j⟩ := att
   obtain ⟨l,t⟩ := v s r j
   refine ⟨(boundary _).mpr w,r,b-(p.fee+r),by omega,a,(stopping p _).mpr ⟨u,?_⟩⟩
   intro x y i k
   have := t x y i k
   omega

theorem price (b) : funded p b ↔
 cert p.g ∧ ∃ r h,p.fee+r+h ≤ b ∧
 (∃ M : S → Nat,(∀ x,p.g.seed x → M x ≤ r) ∧
   ∀ x y,Reach p.g x → p.g.edge x y → p.charge x y + M y ≤ M x) ∧
 windowsOK p.unitCost (past p) p.clock p.slots h := by
 unfold funded stop
 simp only [boundary,reserve,frontier _ _ _ p.mono]

theorem globalMin {D : Type} (set : D → Plan S K) (allow : D → Prop) :
 (∀ d,allow d → ∀ b, ¬cut (set d) b) ∨
 ∃ d b, allow d ∧ cut (set d) b ∧
    ∀ n, (∃ e,allow e ∧ funded (set e) n) ↔ b ≤ n := by
 let P := fun n => ∃ e,allow e ∧ funded (set e) n
 by_cases a : ∃ n,P n
 · obtain ⟨b,⟨d,h,w⟩,m⟩ := leastNat P a
   refine .inr ⟨d,b,h,(joint _ _).mp w,fun n => ⟨m n,fun t => ⟨d,h,?_⟩⟩⟩
   obtain ⟨v,r,c,u,z⟩ := w
   exact ⟨v,r,c,Nat.le_trans u t,z⟩
 · exact .inl (fun d h b c => a ⟨b,d,h,(joint _ _).mpr c⟩)
end UCB
