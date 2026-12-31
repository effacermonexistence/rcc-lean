import Agency
namespace Joint
open Agency Continuity
variable {S H Q U A D V J C O : Type}
variable (g : Model S H Q U A D V J C O) (p : V → D)
-- Instrumented product for an external proof. No new online channel to p.
def productPlant : System (S × H) (U × A) (C × O) where
 healthy y := g.healthy y.1 ∧ ∀ u,g.access y.1 u ∧
   (∀ c,g.override u=some c → g.cmd (g.refStep y.2 u).1=c) ∧
   ∀ a j o s,g.trans y.1 u a (p (g.view y.1 u)) j o s →
     g.process y.1 u a (p (g.view y.1 u)) j o s ∧ j=(g.refStep y.2 u).1
 out y i z t := z.1=g.cmd (g.refStep y.2 i.1).1 ∧ t.2=(g.refStep y.2 i.1).2 ∧
   ∃ j,g.trans y.1 i.1 i.2 (p (g.view y.1 i.1)) j z.2 t.1

def referenceLaw : Spec Q (U × A) (C × O) where
 ok q _ z := g.law.ok q z.1 z.2
 next q _ z := g.law.next q z.1 z.2
 wait q _ z := g.law.wait q z.1 z.2

def start (y : S × H) (q : Q) := g.init ⟨y.1,y.2,q⟩
def pack (x : State S H Q) := ((x.real,x.ref),x.duty)
def unpack (x : (S × H) × Q) : State S H Q := ⟨x.1.1,x.1.2,x.2⟩

theorem reaches (x : State S H Q) : Agency.Reach g p x ↔
 Continuity.Reach (referenceLaw g) (productPlant g p) (start g) (x.real,x.ref) x.duty := by
 constructor
 · intro h
   induction h with
   | initial a => exact .start a
   | @advance x u a j o s _ e ih =>
     exact Continuity.Reach.step (c:=(u,a)) (o:=(target g x u,o)) (t:=(s,(g.refStep x.ref u).2))
       ih ⟨rfl,rfl,j,e⟩
 · have aux (y q) (h : Continuity.Reach (referenceLaw g) (productPlant g p) (start g) y q) :
     Agency.Reach g p ⟨y.1,y.2,q⟩ := by
     induction h with
     | start a => exact .initial a
     | @step y q i z t _ e ih =>
       rcases z with ⟨c,o⟩
       rcases t with ⟨s,h⟩
       rcases e with ⟨rfl,rfl,j,a⟩
       exact Agency.Reach.advance (u:=i.1) (a:=i.2) (o:=o) (s:=s) (j:=j) ih a
   exact aux _ _

theorem stalls (x y : State S H Q) : Agency.pending g p x y ↔
 lag (referenceLaw g) (productPlant g p) (pack x) (pack y) := by
 constructor
 · rintro ⟨u,a,j,o,s,t,l,rfl⟩
   exact ⟨(u,a),(target g x u,o),⟨rfl,rfl,j,t⟩,rfl,l⟩
 · rcases y with ⟨s,h,q⟩
   rintro ⟨⟨u,a⟩,⟨c,o⟩,⟨rfl,rfl,j,e⟩,rfl,l⟩
   exact ⟨u,a,j,o,s,e,l,rfl⟩

theorem bridge [Nonempty U] (x : State S H Q) :
 (∀ u,good g x u (p (g.view x.real u))) ↔
 ready (referenceLaw g) (productPlant g p) (x.real,x.ref) x.duty := by
 constructor
 · intro k
   refine ⟨⟨(k (Classical.choice inferInstance)).1,fun u => ⟨(k u).2.1,(k u).2.2.1,?_⟩⟩,?_,?_⟩
   · intro a j o s t
     have l := (k _).2.2.2.2 a j o s t
     exact ⟨l.1,l.2.1⟩
   · rintro ⟨u,a⟩
     obtain ⟨j,o,s,h⟩ := (k u).2.2.2.1 a
     exact ⟨(target g x u,o),(s,(g.refStep x.ref u).2),rfl,rfl,j,h⟩
   · rintro ⟨u,a⟩ ⟨c,o⟩ t ⟨rfl,_,j,b⟩
     exact ((k u).2.2.2.2 a j o _ b).2.2
 · rintro ⟨⟨h,r⟩,l,t⟩ u
   refine ⟨h,(r u).1,(r u).2.1,?_,?_⟩
   · intro a
     obtain ⟨z,y,_,_,j,e⟩ := l (u,a)
     exact ⟨j,z.2,y.1,e⟩
   · intro a j o s e
     have b := (r u).2.2 a j o s e
     exact ⟨b.1,b.2,t (u,a) (target g x u,o) (s,(g.refStep x.ref u).2) ⟨rfl,rfl,j,e⟩⟩

theorem controlIff [Nonempty U] : wins g p ↔
 control (referenceLaw g) (productPlant g p) (start g) := by
 constructor
 · rintro ⟨h,t⟩
   constructor
   · rintro ⟨s,k⟩ q a
     exact (bridge g p ⟨s,k,q⟩).mp (h _ ((reaches g p _).mpr a))
   · rintro ⟨f,e,j⟩
     exact t ⟨fun n => unpack (f n),(reaches g p _).mpr e,fun n =>
       (stalls g p _ _).mpr (j n)⟩
 · rintro ⟨h,t⟩
   constructor
   · intro x a
     exact (bridge g p x).mpr (h _ _ ((reaches g p x).mp a))
   · rintro ⟨f,e,j⟩
     exact t ⟨fun n => pack (f n),(reaches g p _).mp e,fun n =>
       (stalls g p _ _).mp (j n)⟩
#print axioms reaches
#print axioms stalls
#print axioms bridge
#print axioms controlIff
end Joint
