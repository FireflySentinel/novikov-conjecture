module

public import Novikov.KKC0Witt
public import Novikov.KKFunctor
public import Novikov.C0Postcomposition
public import Bost.KK.Suspension

@[expose] public section

noncomputable section

open Bost Filter Topology
open scoped ZeroAtInfty

namespace Novikov.KK

section Naturality

variable {G A B T : Type*} [Group G] [TopologicalSpace T]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  [α.PreservesStar] [β.PreservesStar]
  (f : A →⋆ₙₐ[ℂ] B) (hb : ∀ a, ‖f a‖ ≤ ‖a‖)
  (he : ∀ g a, f (α g a) = β g (f a))

theorem crossedC0Comparison_natural :
    (postcomposeC0 (T := T) (CrossedProduct.mapStarCoefficients f hb he)
      (CrossedProduct.continuous_coefficientLinearMap f.toNonUnitalAlgHom hb)).comp
      (crossedC0Comparison α) =
    (crossedC0Comparison β).comp
      (CrossedProduct.mapStarCoefficients (α := c0Action (X := T) α) (β := c0Action (X := T) β)
        (postcomposeC0 f (continuous_of_norm_le f hb))
        (postcomposeC0_norm_le f (continuous_of_norm_le f hb) hb)
        (fun g a => ZeroAtInftyContinuousMap.ext fun x => he g (a x))) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro x
  apply CrossedProduct.ext
  intro g
  rfl

variable [T2Space T] [LocallyCompactSpace T]

theorem crossedC0ReducedWittEquiv_natural
    (a : ReducedRationalWitt (CrossedProduct (c0Action (X := T) α))) :
    reducedRationalWittMap
      (postcomposeC0 (CrossedProduct.mapStarCoefficients f hb he)
        (CrossedProduct.continuous_coefficientLinearMap f.toNonUnitalAlgHom hb))
      (crossedC0ReducedWittEquiv α a) =
    crossedC0ReducedWittEquiv β
      (reducedRationalWittMap
        (CrossedProduct.mapStarCoefficients (α := c0Action (X := T) α) (β := c0Action (X := T) β)
          (postcomposeC0 f (continuous_of_norm_le f hb))
          (postcomposeC0_norm_le f (continuous_of_norm_le f hb) hb)
          (fun g b => ZeroAtInftyContinuousMap.ext fun x => he g (b x))) a) := by
  have h := congrArg (fun k => reducedRationalWittMap k a) (crossedC0Comparison_natural (T := T) f hb he)
  simpa only [crossedC0ReducedWittEquiv, AddEquiv.ofBijective_apply, reducedRationalWittMap_comp,
    AddMonoidHom.comp_apply] using h

end Naturality

section KK

open Bost.KK Bost.Statement Bost.Criterion

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

def F0SuspensionEquiv (m : ℕ) (X : Obj.{u} ℂ G) :
    (F0 (G := G)).obj (X.suspN m : StarObj ℂ G) ≃+
      ReducedRationalWitt (Susp m (representative (X : StarObj ℂ G))) :=
  crossedC0ReducedWittEquiv (Y := openCube m) X.alg.action

theorem F0SuspensionEquiv_natural (m : ℕ) {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    (a : (F0 (G := G)).obj (X.suspN m : StarObj ℂ G)) :
    F0SuspensionEquiv m Y ((F0 (G := G)).map (X := (X.suspN m : StarObj ℂ G))
      (Y := (Y.suspN m : StarObj ℂ G)) (f.suspN m) a) =
    reducedRationalWittMap (postcomposeC0 (crossedMap (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f)
      (CrossedProduct.continuous_coefficientLinearMap f.toHom.toNonUnitalAlgHom f.norm_le))
      (F0SuspensionEquiv m X a) :=
  (crossedC0ReducedWittEquiv_natural f.toHom f.norm_le f.equivariant a).symm

end KK

end Novikov.KK
