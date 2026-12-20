module

public import Novikov.CompactCohomologyMayerVietoris

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
theorem compactCohomologyMVConnecting_of (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ) (n : ℕ)
    (i : coverCompacts U V) (a : relativeCohomology (((coverAmbientLeft U V i ⊔ coverAmbientRight U V i : Compacts X) : Set X)ᶜ) n)
    (b : relativeCohomology (((coverAmbientLeft U V i ⊓ coverAmbientRight U V i : Compacts X) : Set X)ᶜ) (n+1))
    (h : (relativeCohomologyMayerVietorisShortExact ((coverAmbientLeft U V i : Set X)ᶜ) ((coverAmbientRight U V i : Set X)ᶜ)).δ n (n+1) (by simp)
        (HomologicalComplex.homologyMap (compactMV₃Comparison (coverAmbientLeft U V) (coverAmbientRight U V) i) n a) =
      HomologicalComplex.homologyMap (compactMV₁Comparison (coverAmbientLeft U V) (coverAmbientRight U V) i) (n+1) b) :
    let W := U∩V
    let K := intersectCompactSupports U V i.1 i.2
    let J := coverAmbientLeft U V i ⊔ coverAmbientRight U V i
    let e := eqToIso (congrArg (fun J' : Compacts X => relativeCohomology ((J' : Set X)ᶜ) (n+1)) (congrFun (coverAmbientMeet_eq U V) i))
    compactCohomologyMVConnecting U V hU hV hcov n (compactRelativeCohomologyMap (X := X) (J : Set X) J.isCompact n a) =
      compactRelativeCohomologyMap (X := TopCat.of W) (K : Set W) K.isCompact (n+1) ((openCompactCohomologyIso W (hU.inter hV) K (n+1)).hom (e.hom b)) := by
  dsimp only
  rw [←compactCoverMV₃Equiv_of U V hU hV hcov n i a]
  simp only [compactCohomologyMVConnecting,exactTransportMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [compactMVConnectingMap_of (coverAmbientLeft U V) (coverAmbientRight U V) (coverAmbientLeft_mono U V) (coverAmbientRight_mono U V) n i,
    h,compactCoverMV₁Equiv_of U V hU hV (n+1) i b]

end Novikov
