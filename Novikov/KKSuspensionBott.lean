module

public import Novikov.BottReducedSuspensionNaturality
public import Novikov.KKSuspensionCoordinates

@[expose] public section

noncomputable section

open Bost Bost.KK Bost.Statement Bost.Criterion
open scoped ZeroAtInfty

namespace Novikov.KK

open BottPeriodicity

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

def addEquivThrough {P Q R S : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R]
    [AddCommGroup S] (e₁ : P ≃+ Q) (e₂ : Q ≃+ R) (e₃ : S ≃+ R) : P ≃+ S :=
  e₁.trans (e₂.trans e₃.symm)

theorem apply_addEquivThrough {P Q R S : Type*} [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup R] [AddCommGroup S] (e₁ : P ≃+ Q) (e₂ : Q ≃+ R) (e₃ : S ≃+ R) (a : P) :
    e₃ (addEquivThrough e₁ e₂ e₃ a) = e₂ (e₁ a) :=
  e₃.apply_symm_apply _

def bottPlaneEquivOf {A : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A] {δ : ℝ} (hδ : 0 < δ) :
    ReducedRationalWitt A ≃+ ReducedRationalWitt C₀(Fin 2 → ℝ, A) :=
  (reducedBottSuspensionEquiv hδ).trans
    (reducedRationalWittEquiv (reparametrizeC0 (Homeomorph.finTwoArrow (X := ℝ))))

theorem bottPlaneEquivOf_natural {A B : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [StarRing B] [StarModule ℂ B] [ContinuousStar B] [CompleteSpace B]
    (k : A →⋆ₙₐ[ℂ] B) (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ) (x : ReducedRationalWitt A) :
    reducedRationalWittMap (postcomposeC0 (T := Fin 2 → ℝ) k hk) (bottPlaneEquivOf hδ x) =
      bottPlaneEquivOf hδ (reducedRationalWittMap k x) := by
  change reducedRationalWittMap (postcomposeC0 (T := Fin 2 → ℝ) k hk)
      (reducedRationalWittEquiv (reparametrizeC0 (Homeomorph.finTwoArrow (X := ℝ)))
        (reducedBottSuspensionEquiv hδ x)) =
    reducedRationalWittEquiv (reparametrizeC0 (Homeomorph.finTwoArrow (X := ℝ)))
      (reducedBottSuspensionEquiv hδ (reducedRationalWittMap k x))
  rw [← reducedBottSuspensionEquiv_natural k hk hδ x, reducedRationalWittEquiv_apply,
    reducedRationalWittEquiv_apply, ← reducedWittMap_comp_apply, ← reducedWittMap_comp_apply,
    reparametrizeC0_postcompose _ k hk]

def bottPlaneEquiv {δ : ℝ} (hδ : 0 < δ) (X : Obj.{u} ℂ G) :
    ReducedRationalWitt (representative (X : StarObj ℂ G)) ≃+
      ReducedRationalWitt C₀(Fin 2 → ℝ, representative (X : StarObj ℂ G)) :=
  bottPlaneEquivOf (A := representative (X : StarObj ℂ G)) hδ

def F0BottEquiv {δ : ℝ} (hδ : 0 < δ) (X : Obj.{u} ℂ G) :
    (F0 (G := G)).obj (X : StarObj ℂ G) ≃+ (F0 (G := G)).obj (X.suspN 2 : StarObj ℂ G) :=
  (bottPlaneEquiv hδ X).trans (F0EuclideanSuspensionEquiv 2 X).symm

theorem F0EuclideanSuspension_BottEquiv {δ : ℝ} (hδ : 0 < δ) (X : Obj.{u} ℂ G)
    (a : (F0 (G := G)).obj (X : StarObj ℂ G)) :
    F0EuclideanSuspensionEquiv 2 X (F0BottEquiv hδ X a) = bottPlaneEquiv hδ X a :=
  (F0EuclideanSuspensionEquiv 2 X).apply_symm_apply _

def euclideanSuspMapOf {A B : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [StarRing B] [StarModule ℂ B] [ContinuousStar B] [CompleteSpace B]
    (k : A →⋆ₙₐ[ℂ] B) (hk : Continuous k) (y : ReducedRationalWitt C₀(Fin 2 → ℝ, A)) :
    ReducedRationalWitt C₀(Fin 2 → ℝ, B) :=
  reducedRationalWittMap (postcomposeC0 (T := Fin 2 → ℝ) k hk) y

theorem euclideanSusp_bridge {X Y : Obj.{u} ℂ G}
    (k : representative (X : StarObj ℂ G) →⋆ₙₐ[ℂ] representative (Y : StarObj ℂ G))
    (hk : Continuous k)
    (y : ReducedRationalWitt C₀(Fin 2 → ℝ, representative (X : StarObj ℂ G))) :
    reducedRationalWittMap (postcomposeC0 (T := Fin 2 → ℝ) k hk) y =
      euclideanSuspMapOf (A := representative (X : StarObj ℂ G))
        (B := representative (Y : StarObj ℂ G)) k hk y := rfl

theorem euclideanSuspMapOf_bottPlane {A B : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [StarRing B] [StarModule ℂ B] [ContinuousStar B] [CompleteSpace B]
    (k : A →⋆ₙₐ[ℂ] B) (hk : Continuous k) {δ : ℝ} (hδ : 0 < δ) (x : ReducedRationalWitt A) :
    euclideanSuspMapOf k hk (bottPlaneEquivOf hδ x) = bottPlaneEquivOf hδ (reducedRationalWittMap k x) :=
  bottPlaneEquivOf_natural k hk hδ x

theorem bottPlaneEquiv_eq {δ : ℝ} (hδ : 0 < δ) (X : Obj.{u} ℂ G) :
    bottPlaneEquiv hδ X = bottPlaneEquivOf (A := representative (X : StarObj ℂ G)) hδ := rfl

theorem F0_map_apply {X Y : StarObj.{u} ℂ G} (f : X ⟶ Y) (a : (F0 (G := G)).obj X) :
    (F0 (G := G)).map f a = reducedRationalWittMap (crossedMap f) a := rfl

theorem F0BottEquiv_natural {δ : ℝ} (hδ : 0 < δ) {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    (a : (F0 (G := G)).obj (X : StarObj ℂ G)) :
    (F0 (G := G)).map (X := (X.suspN 2 : StarObj ℂ G)) (Y := (Y.suspN 2 : StarObj ℂ G))
      (f.suspN 2) (F0BottEquiv hδ X a) =
    F0BottEquiv hδ Y ((F0 (G := G)).map (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f a) := by
  apply (F0EuclideanSuspensionEquiv 2 Y).injective
  rw [F0EuclideanSuspensionEquiv_natural]
  rw [F0EuclideanSuspension_BottEquiv, F0EuclideanSuspension_BottEquiv]
  refine (euclideanSusp_bridge (X := X) (Y := Y) _ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (bottPlaneEquiv hδ Y)
    (F0_map_apply (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f a).symm)
  rw [bottPlaneEquiv_eq, bottPlaneEquiv_eq]
  exact euclideanSuspMapOf_bottPlane (A := representative (X : StarObj ℂ G))
    (B := representative (Y : StarObj ℂ G))
    (crossedMap (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f)
    (CrossedProduct.continuous_coefficientLinearMap f.toHom.toNonUnitalAlgHom f.norm_le) hδ a

end Novikov.KK
