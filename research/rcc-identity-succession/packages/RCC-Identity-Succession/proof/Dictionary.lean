import Rewrite

namespace IS
open IW IW.Identity
namespace Interface
variable {S I W Q O A : Type} (m : Interface S I W Q O A)

-- Compare using a common codebook of behaviors. A command can have
-- different internal effects but must denote the same protected behavior
-- across all terminal contexts. Every command raises the separate rank.
structure Common (meaning : A → S) : Prop where
  advance : ∀ w a, m.core.rank (m.original w)<m.core.rank (m.install w a)
  shared : ∀ w a, m.core.B (m.install w a)=m.core.B (meaning a)
  covers : ∀ s, ∃ a, m.core.B (meaning a)=m.core.B s

def reference := restoreLab m.core.step m.core.read m.original m.edge

theorem noAliasCost {meaning : A → S} (k : m.Common meaning) (D : Nat) (C : Cell W) :
    can m.test D C ↔ can m.reference D C := by
  induction D generalizing C with
  | zero =>
    rw [IW.zero,IW.zero]
    constructor
    · rintro ⟨a,f⟩
      exact ⟨meaning a,fun w p => (k.shared w a).symm.trans (Eq.symm (f w p).2)⟩
    rintro ⟨s,h⟩
    obtain ⟨a,rep⟩ := k.covers s
    exact ⟨a,fun w p => ⟨k.advance w a,Eq.symm ((k.shared w a).trans (rep.trans (h w p)))⟩⟩
  | succ d ih =>
    rw [IW.split,IW.split]
    constructor
    · rintro ⟨q,valid,all⟩
      exact ⟨q,valid,fun z => (ih _).mp (all z)⟩
    rintro ⟨q,valid,all⟩
    exact ⟨q,valid,fun z => (ih _).mpr (all z)⟩

theorem sameCertificates {meaning : A → S} (k : m.Common meaning) (D n : Nat) :
    small m.test D n ↔ small m.reference D n := by
  simp only [small,m.noAliasCost k]

theorem arbitraryMenu {r : Nat} [Nonempty S] (hr : 0<r)
    (s : Interface S I W (Fin r) Bool A) {meaning : A → S}
    (common : s.Common meaning) (d : Nat) :
    small s.test (d+1) ((r+1)*r^d) := by
  rw [s.sameCertificates common]
  exact Profiles.upper hr ⟨s.total,s.immutable⟩ s.core.step s.core.read d

theorem anyReply {r : Nat} [Nonempty S] (hr : 0<r)
    (s : Interface S I W (Fin r) O A) {meaning : A → S}
    (common : s.Common meaning) (d : Nat) :
    small s.test d (2*r^d) := by
  rw [s.sameCertificates common]
  exact identityAudit hr d s.core.step s.core.read s.original s.edge
end Interface

namespace Replica
variable {W Q O : Type} {b r : Nat}
-- Same exact task using any number b of distinct implementations.
-- A public bit and the rank are separate coordinates.
def atLevel (n : Nat) (x : Bool) : Core.Device := Core.pack x false n
def replica (n : Nat) (g : Lab W Q O Bool) (t : W → Bool)
    (total : ∀ w q, ∃ z v, g.step w q z v)
    (keep : ∀ w q z v, g.step w q z v → t v=t w)
    (b : Nat) : Interface Core.Device Bool W Q O (Bool × Fin b) where
  core := Core.live
  original w := atLevel n (t w)
  install _ a := Core.pack a.1 true (n+1+a.2.val)
  edge := g.step
  total := total
  immutable w q z v e := congrArg _ (keep w q z v e)

theorem dictionary (n : Nat) (g : Lab W Q O Bool) (t : W → Bool)
    (total : ∀ w q, ∃ z v, g.step w q z v)
    (keep : ∀ w q z v, g.step w q z v → t v=t w)
    (hb : 0<b) : (replica n g t total keep b).Common (fun a => atLevel 0 a.1) := by
  constructor
  · intro w a
    change n<n+1+a.2.val
    omega
  · intro w a
    apply (Core.liveIff ..).mpr
    simp [replica,atLevel,Core.unpack]
  intro s
  refine ⟨(Core.visible s,⟨0,hb⟩),?_⟩
  exact (Core.liveIff ..).mpr (Core.unpack ..)

theorem collapse (n : Nat) (g : Lab W Q O Bool) (t : W → Bool)
    (ok : ∀ w a, g.ok w a ↔ a=t w)
    (total : ∀ w q, ∃ z v, g.step w q z v)
    (keep : ∀ w q z v, g.step w q z v → t v=t w)
    (hb : 0<b) (D : Nat) (C : Cell W) :
    can (replica n g t total keep b).test D C ↔ can g D C := by
  induction D generalizing C with
  | zero =>
    rw [IW.zero,IW.zero]
    constructor
    · rintro ⟨a,h⟩
      refine ⟨a.1,fun w c => (ok w a.1).mpr ?_⟩
      have e := (Core.liveIff ..).mp (h w c).2
      simpa [replica,atLevel,Core.unpack] using e.symm
    rintro ⟨a,h⟩
    refine ⟨(a,⟨0,hb⟩),fun w c => ⟨by exact Nat.lt_succ_self n,?_⟩⟩
    apply (Core.liveIff ..).mpr
    simp [replica,atLevel,Core.unpack,(ok w a).mp (h w c)]
  | succ d ih =>
    rw [IW.split,IW.split]
    constructor
    · rintro ⟨q,valid,all⟩
      exact ⟨q,valid,fun z => (ih _).mp (all z)⟩
    rintro ⟨q,valid,all⟩
    exact ⟨q,valid,fun z => (ih _).mpr (all z)⟩

theorem sharedSharp (n : Nat) (hr : 0<r) (hb : 0<b) (d : Nat) :
    let l := TwoReply.law r
    minimum (replica n (TwoReply.sys r) TwoReply.value l.total l.keeps b).test
      (d+1) ((r+1)*r^d) := by
  dsimp only
  simp only [minimum,small,collapse n _ _ (TwoReply.law r).fixed _ _ hb]
  exact TwoReply.sharp hr d

theorem extra (hr : 0<r) (hb : 1<b) (d : Nat) :
    (r+1)*r^d < size2 b r d := by
  apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos hr)
  have := Nat.mul_le_mul_right r hb
  omega
end Replica
end IS
