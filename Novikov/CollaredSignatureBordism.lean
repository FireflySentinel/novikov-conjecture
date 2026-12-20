module

public import Novikov.SignatureBordism
public import Novikov.SignatureDisjointCover

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HomologicalComplex
open scoped Classical Topology

namespace Novikov

theorem ordinarySignature_collaredBordism {k : ℕ} (M M₁ M₂ : ClosedOrientedManifold.{0} (4*k))
    {X : TopCat.{0}} [CompactSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
    (C : ManifoldCollar X A) [ChartedSpace (Fin (4*k+1) → ℝ) (↥(Aᶜ))]
    (e : M.space ≃ₜ A) (z : (relativeSingularComplex A).homology (4*k+1))
    (hz : ∀ x : ↥(Aᶜ), (relativeOrientationOnInterior A hA z).value ({x} : Compacts (↥(Aᶜ))) ≠ 0)
    (hboundary : relativeBoundaryHomology A (4*k) z = rationalHomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (4*k) M.rationalFundamentalClass)
    (U V : Set M.space) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ) (hdisj : Disjoint U V)
    (e₁ : M₁.space ≃ₜ U) (e₂ : M₂.space ≃ₜ V)
    (hfund : M.rationalFundamentalClass = rationalHomologyMap (disjointComponentInclusion M M₁ U e₁) (4*k) M₁.rationalFundamentalClass -
      rationalHomologyMap (disjointComponentInclusion M M₂ V e₂) (4*k) M₂.rationalFundamentalClass) :
    ordinarySignature M₁ = ordinarySignature M₂ := by
  have hzero := ordinarySignature_boundary M hA C e z hz hboundary
  have hsum := ordinarySignature_signedCover M M₁ M₂ U V hU hV hcov hdisj e₁ e₂ hfund
  exact sub_eq_zero.mp (hsum.symm.trans hzero)

end Novikov
