module

public import Novikov.TransportCoefficientNaturality

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G S T A : Type} [Group G] [MulAction G S] [MulAction G T] [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem transportUnitizationAugmentation_equivariant (g : G) (a : Unitization ℂ A) :
    transportUnitizationAugmentation (cstarUnitizationAction α g a) =
      AlgebraicTransport.trivialAction (G:=G) g (transportUnitizationAugmentation a) :=
  cstarUnitizationActionHom_fst α g a

theorem transportUnitizationScalar_equivariant (g : G) (z : ℂ) :
    transportUnitizationScalar (A:=A) (AlgebraicTransport.trivialAction (G:=G) g z) =
      cstarUnitizationAction α g (transportUnitizationScalar (A:=A) z) := by
  change algebraMap ℂ (Unitization ℂ A) z = cstarUnitizationActionHom α g (algebraMap ℂ (Unitization ℂ A) z)
  exact ((cstarUnitizationActionHom α g).commutes z).symm

def transportAugmentationLMap (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction α) n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (AlgebraicTransport.trivialAction (G:=G)) n) :=
  rationalTransportCoefficientLMap (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G))
    transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) n

abbrev ReducedTransportRationalL (n : ℤ) := LinearMap.ker (transportAugmentationLMap (S:=S) α n)

def transportAugmentationSectionLMap (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (AlgebraicTransport.trivialAction (G:=G)) n) →ₗ[ℤ]
      (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) (cstarUnitizationAction α) n) :=
  rationalTransportCoefficientLMap (AlgebraicTransport.trivialAction (G:=G)) (cstarUnitizationAction α)
    transportUnitizationScalar (transportUnitizationScalar_equivariant α) n

theorem transportAugmentationLMap_natural (m : S →[G] T) (n : ℤ) :
    (rationalTransportLMap (AlgebraicTransport.trivialAction (G:=G)) m n).comp
      (transportAugmentationLMap (S:=S) α n) =
    (transportAugmentationLMap (S:=T) α n).comp (rationalTransportLMap (cstarUnitizationAction α) m n) :=
  rationalTransportCoefficientLMap_natural (cstarUnitizationAction α) (AlgebraicTransport.trivialAction (G:=G))
    transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant α) m n

def reducedTransportLMap (m : S →[G] T) (n : ℤ) :
    ReducedTransportRationalL (S:=S) α n →ₗ[ℤ] ReducedTransportRationalL (S:=T) α n :=
  (rationalTransportLMap (cstarUnitizationAction α) m n).restrict (fun x hx => by
    change transportAugmentationLMap (S:=T) α n (rationalTransportLMap (cstarUnitizationAction α) m n x)=0
    change transportAugmentationLMap (S:=S) α n x=0 at hx
    have h := DFunLike.congr_fun (transportAugmentationLMap_natural α m n) x
    change rationalTransportLMap (AlgebraicTransport.trivialAction (G:=G)) m n (transportAugmentationLMap (S:=S) α n x)=
      transportAugmentationLMap (S:=T) α n (rationalTransportLMap (cstarUnitizationAction α) m n x) at h
    rw [← h,hx,map_zero])

end Novikov
