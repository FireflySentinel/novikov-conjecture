module

public import Novikov.GroupRingCapCycleHomotopy
public import Novikov.ChainClassNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T : SSet.{u}} {A : SimplicialGroupAction G S} {f : S ⟶ T}
    (P : FreeSimplicialOrbit A f)

set_option backward.isDefEq.respectTransparency false in
theorem freeSimplicialCycle_boundary_zero (n : ℕ)
    (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) n).g.hom) :
    ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z.1) = 0 := by
  intro k h
  subst n
  have hz := LinearMap.mem_ker.mp z.2
  change (freeSimplicialComplex T).d (k+1) ((k+1)-1) z.1 = 0 at hz
  rw [Nat.add_sub_cancel,freeSimplicialComplex_d] at hz
  exact hz

set_option backward.isDefEq.respectTransparency false in
theorem groupRingCapComplexMap_homotopyOfSameClass (n : ℕ)
    (z z' : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) n).g.hom)
    (h : chainClass (freeSimplicialComplex T) n z = chainClass (freeSimplicialComplex T) n z') :
    Nonempty (Homotopy
      (groupRingCapComplexMap P n z.1 (freeSimplicialCycle_boundary_zero n z))
      (groupRingCapComplexMap P n z'.1 (freeSimplicialCycle_boundary_zero n z'))) := by
  obtain ⟨w,hw⟩ := (chainClass_eq_iff_boundary (freeSimplicialComplex T) n z z').mp h
  rw [freeSimplicialComplex_d] at hw
  exact ⟨groupRingCapComplexMap_homotopy P n z.1 z'.1 (freeSimplicialCycle_boundary_zero n z)
    (freeSimplicialCycle_boundary_zero n z') w hw⟩

end Novikov
