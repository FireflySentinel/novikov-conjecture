module

public import Novikov.ReducedFormationHomotopy
public import Novikov.KKProjective

@[expose] public section

noncomputable section

namespace Bost.CrossedProduct

open Novikov

variable {G A B : Type} {X : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [CStarRing B] [StarModule ℂ B]
  [CompleteSpace A] [CompleteSpace B] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} [α.PreservesStar] [β.PreservesStar]
  [TopologicalSpace X] [PreconnectedSpace X]

theorem reducedCrossedProjectiveOddMap_eq_of_homotopy (f : X → A →⋆ₙₐ[ℂ] B)
    (hc : Continuous fun z : X×A => f z.1 z.2) (hf : ∀ x a, ‖f x a‖≤‖a‖)
    (he : ∀ x g a, f x (α g a)=β g (f x a)) (x y : X) (k : ℤ) :
    reducedProjectiveRationalLMap (mapStarCoefficients (f x) (hf x) (he x)) (2*k+1) =
      reducedProjectiveRationalLMap (mapStarCoefficients (f y) (hf y) (he y)) (2*k+1) := by
  apply reducedProjectiveRationalLMap_odd_eq_of_homotopy
    (fun x => mapStarCoefficients (f x) (hf x) (he x)) _ x y k
  intro a
  exact (continuous_mapCoefficients_family (fun x => (f x).toNonUnitalAlgHom) hc hf he).comp
    (continuous_id.prodMk continuous_const)

end Bost.CrossedProduct

namespace Novikov.KK

open CategoryTheory Bost.KK Bost.Criterion Bost

variable {G : Type} [Group G] [TopologicalSpace G]

theorem projectiveF_odd_homotopyInvariant (k : ℤ) : HomotopyInvariant (projectiveF (G:=G) (2*k+1)) := by
  intro X Y H hc he
  change AddCommGrpCat.ofHom
    (reducedProjectiveRationalLMap (crossedMap (EquivHom.mk (H 0) (he 0) : X ⟶ Y)) (2*k+1)).toAddMonoidHom =
    AddCommGrpCat.ofHom
      (reducedProjectiveRationalLMap (crossedMap (EquivHom.mk (H 1) (he 1) : X ⟶ Y)) (2*k+1)).toAddMonoidHom
  congr 1
  exact congrArg LinearMap.toAddMonoidHom
    (CrossedProduct.reducedCrossedProjectiveOddMap_eq_of_homotopy H hc
      (fun t=>EquivHom.norm_le (EquivHom.mk (H t) (he t))) he 0 1 k)

end Novikov.KK
