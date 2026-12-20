module

public import Novikov.OrbitCategory

@[expose] public section

noncomputable section

namespace Novikov

variable {G S : Type} [Group G] [MulAction G S]

abbrev TransportOrbit := MulAction.orbitRel.Quotient G S

abbrev transportOrbitQuotient (q : TransportOrbit (G:=G) (S:=S)) := G ⧸ MulAction.stabilizer G q.out

abbrev transportOrbitInclusion (q : TransportOrbit (G:=G) (S:=S)) :
    transportOrbitQuotient q →[G] S :=
  (OrbitOver.orbitInclusion (G:=G) q.out).map

theorem orbitInclusion_image (q : TransportOrbit (G:=G) (S:=S)) (x : transportOrbitQuotient q) :
    (⟦transportOrbitInclusion q x⟧ : TransportOrbit (G:=G) (S:=S))=q := by
  apply MulAction.orbitRel.Quotient.mem_orbit.mp
  rw [MulAction.orbitRel.Quotient.orbit_eq_orbit_out q Quotient.out_eq']
  exact MulAction.ofQuotientStabilizer_mem_orbit G q.out x

theorem transportOrbitInclusion_injective (q : TransportOrbit (G:=G) (S:=S)) :
    Function.Injective (transportOrbitInclusion q) :=
  MulAction.injective_ofQuotientStabilizer G q.out

section Restrict

variable {T : Type} [MulAction G T] (H : Subgroup G)

def restrictTransportObjectMap (f : S →[G] T) : S →[H] T where
  toFun := f
  map_smul' h x := map_smul f (h:G) x

end Restrict

end Novikov
