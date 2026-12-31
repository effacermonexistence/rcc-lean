import Logic
namespace Plane
-- Temporal model of the second, normally-locked contact. Only three bits
-- are stored. Unused output coordinates are always zero. Out.clear here is
-- the physical rearm pulse, NOT a drained acknowledgement.
def keep : Circuit := fun o r i cold =>
  let z := o.lo
  let healthy := o.land (o.land i.n i.c) (o.land (o.inv i.e) (o.inv cold))
  let live := o.lor r.m r.n
  let fire := o.land (o.land healthy live) i.m
  let release := o.land (o.land healthy i.h)
    (o.land (o.land (o.inv live) r.c) (o.land i.d i.b))
  let put := o.lor release (o.land live i.a)
  let low := o.lor put (o.land live (o.inv r.m))
  let high := o.lor put (o.land r.m r.n)
  let prime := o.land (o.inv live) (o.land i.b (o.inv i.d))
  let save := fun v old => o.mux cold z (o.mux i.h (o.land healthy v) old)
  ⟨⟨save low r.m,save high r.n,save prime r.c,z,z,z,z,z⟩,fire,release⟩

theorem keepFaithful : Faithful keep := by
  intro r i x; exact ⟨rfl,rfl⟩
def firmRef : Circuit := fun o r i x =>
  keep o r i (o.lor (o.lor (o.lor (o.lor x (o.inv i.h)) (o.inv i.n)) (o.inv i.c)) i.e)

theorem firmRefFaithful : Faithful firmRef := by
  intro r i x; exact ⟨rfl,rfl⟩
end Plane
