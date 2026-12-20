module

public import Novikov.EuclideanChartDuality
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

def openBoundedConvexHomeomorph {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) (hU : IsOpen U)
    (hc : Convex ℝ U) (hb : Bornology.IsBounded U) (hne : U.Nonempty) : E ≃ₜ U := by
  have hi : (interior U).Nonempty := hU.interior_eq.symm ▸ hne
  let e := (exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb).choose
  have he : e '' U = Metric.ball 0 1 := by
    rw [←hU.interior_eq]
    exact (exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb).choose_spec.1
  exact Homeomorph.unitBall.trans ((e.image U).trans (Homeomorph.setCongr he)).symm

set_option backward.isDefEq.respectTransparency false in
theorem compactSupportCap_euclidean_convex_open_bijective {d : ℕ} (U : Set (euclideanSpace d)) (hU : IsOpen U) (hc : Convex ℝ U)
    (hb : Bornology.IsBounded U) (hne : U.Nonempty) (z : CompactHomologyClasses (TopCat.of U) d)
    (hz : ∀ x : U, z.value ({x} : Compacts U) ≠ 0) (p q : ℕ) (h : p+q=d) : Function.Bijective (compactSupportCap z p q h) := by
  let e : euclideanSpace d ≃ₜ U := openBoundedConvexHomeomorph U hU hc hb hne
  exact compactSupportCap_euclideanHomeomorph_bijective e z (hz (e 0)) p q h

end Novikov
