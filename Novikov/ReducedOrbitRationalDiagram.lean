module

public import Novikov.ReducedOrbitLDiagram
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

variable {G A B S T : Type} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [MulAction G S] [MulAction G T] (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)
    [α.PreservesStar] [β.PreservesStar]

abbrev ReducedTransportLQ (n : ℤ) :=
  (transportAugmentationLMap (S:=S) α n).toAddMonoidHom.toRatLinearMap.ker

def reducedTransportLQMap (m : S →[G] T) (n : ℤ) :
    ReducedTransportLQ (S:=S) α n →ₗ[ℚ] ReducedTransportLQ (S:=T) α n :=
  (show ReducedTransportLQ (S:=S) α n →+ ReducedTransportLQ (S:=T) α n from
    (reducedTransportLMap α m n).toAddMonoidHom).toRatLinearMap

def reducedOrbitLQDiagram (n : ℤ) : Orbit G ⥤ ModuleCat ℚ where
  obj K := ModuleCat.of ℚ (ReducedTransportLQ (S:=G ⧸ K.subgroup) α n)
  map f := ModuleCat.ofHom (reducedTransportLQMap α f n)
  map_id K := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (reducedTransportLMap_id (S:=G ⧸ K.subgroup) α n) x
  map_comp {K L M} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (reducedTransportLMap_comp α f g n) x

variable (f : A →⋆ₙₐ[ℂ] B) (hf : ∀ g x, f (α g x) = β g (f x))

def reducedTransportLQCoefficientMap (n : ℤ) :
    ReducedTransportLQ (S:=S) α n →ₗ[ℚ] ReducedTransportLQ (S:=S) β n :=
  (show ReducedTransportLQ (S:=S) α n →+ ReducedTransportLQ (S:=S) β n from
    (reducedTransportCoefficientLMap (S:=S) α β f hf n).toAddMonoidHom).toRatLinearMap

def reducedOrbitLQCoefficientNatural (n : ℤ) :
    reducedOrbitLQDiagram α n ⟶ reducedOrbitLQDiagram β n where
  app K := ModuleCat.ofHom (reducedTransportLQCoefficientMap (S:=G ⧸ K.subgroup) α β f hf n)
  naturality K L m := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (DFunLike.congr_fun (reducedTransportCoefficientLMap_natural α β f hf m n) x).symm

end Novikov
