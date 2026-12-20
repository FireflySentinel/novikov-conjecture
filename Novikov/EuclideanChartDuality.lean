module

public import Novikov.EuclideanCompactCap
public import Novikov.CompactCapHomeomorph
public import Novikov.ManifoldCompactOrientation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportCap_euclideanHomeomorph_bijective {d : ℕ} {X : TopCat.{0}}
    (e : euclideanSpace d ≃ₜ X) (z : CompactHomologyClasses X d) (hz : z.value ({e 0} : Compacts X) ≠ 0)
    (p q : ℕ) (h : p+q=d) : Function.Bijective (compactSupportCap z p q h) := by
  let K : Compacts (euclideanSpace d) := {0}
  let eK := supportedHomologyHomeomorphIso e K d
  have hlocal : (z.homeomorphPullback e).value K ≠ 0 := by
    intro hzero
    have he : eK.inv (z.value (Compacts.equiv e K)) = 0 := hzero
    have h' : z.value (Compacts.equiv e K) = 0 := eK.symm.toLinearEquiv.injective (he.trans (map_zero eK.symm.toLinearEquiv).symm)
    have hk : Compacts.equiv e K = ({e 0} : Compacts X) := Compacts.map_singleton e.continuous 0
    rw [hk] at h'
    exact hz h'
  let eH := rationalHomologyEquivOfHomotopy e.toHomotopyEquiv p
  let eC := compactSupportCohomologyHomeomorphEquiv e q
  have he : compactSupportCap z p q h = eH.toLinearMap.comp ((compactSupportCap (z.homeomorphPullback e) p q h).comp eC.toLinearMap) := by
    apply LinearMap.ext
    intro a
    exact (compactSupportCap_homeomorph_natural z e p q h a).symm
  rw [he]
  exact eH.bijective.comp ((euclideanCompactSupportCap_bijective d (z.homeomorphPullback e) hlocal p q h).comp eC.bijective)

set_option backward.isDefEq.respectTransparency false in
attribute [local instance] ClosedOrientedManifold.hausdorff in
theorem ClosedOrientedManifold.compactSupportCap_chart_bijective {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (U : Set M.space) (hU : IsOpen U) (e : euclideanSpace d ≃ₜ U) (p q : ℕ) (h : p+q=d) :
    Function.Bijective (compactSupportCap (M.compactRationalOrientation.restrict U hU) p q h) :=
  compactSupportCap_euclideanHomeomorph_bijective e _ (M.compactRationalOrientation_open_nonzero U hU (e 0)) p q h

end Novikov
