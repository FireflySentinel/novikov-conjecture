module

public import Novikov.ReducedWittContinuity
public import Bost.Analytic.UnitizedAlgebraMap

@[expose] public section

noncomputable section

open Bost.Analytic WithLp

namespace Novikov.BottPeriodicity

open Cut

section ScalarMaps

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]

local notation "U" => BanachUnitization A

def banachScalarProjection : U →⋆ₐ[ℂ] ℂ where
  toFun a := (ofLp a).fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

theorem continuous_banachScalarProjection : Continuous (banachScalarProjection (A := A)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun a => by
    change ‖(ofLp a).fst‖ ≤ 1 * ‖a‖
    rw [one_mul, WithLp.unitization_norm_def]
    exact le_add_of_nonneg_right (norm_nonneg _)

def banachScalarSection : ℂ →⋆ₐ[ℂ] U := StarAlgHom.ofId ℂ U

theorem continuous_banachScalarSection : Continuous (banachScalarSection (A := A)) :=
  continuous_algebraMap ℂ U

@[simp] theorem banachScalarProjection_section (c : ℂ) :
    banachScalarProjection (A := A) (banachScalarSection c) = c := rfl

def banachUnitizationInclusion : A →⋆ₙₐ[ℂ] U :=
  { Bost.Analytic.includeIdeal ℂ with
    map_star' := fun a => by
      apply ofLp_injective 1
      rw [unitizationStar_apply]
      exact Unitization.inr_star a }

@[simp] theorem banachUnitizationInclusion_apply (a : A) :
    ofLp (banachUnitizationInclusion a) = Unitization.inr a := rfl

theorem continuous_banachUnitizationInclusion : Continuous (banachUnitizationInclusion (A := A)) :=
  AddMonoidHomClass.continuous_of_bound (banachUnitizationInclusion (A := A)) 1 fun a => by
    change ‖Bost.Analytic.includeIdeal ℂ a‖ ≤ 1 * ‖a‖
    rw [Bost.Analytic.includeIdeal_norm, one_mul]

end ScalarMaps

variable {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  (f : A →⋆ₙₐ[ℂ] B)

def unitizedBanachStarMap : Novikov.BanachUnitization A →⋆ₐ[ℂ] Novikov.BanachUnitization B :=
  { unitizedComparison f.toNonUnitalAlgHom with
    map_star' a := by
      apply ofLp_injective 1
      change ofLp (unitizedComparison f.toNonUnitalAlgHom (star a)) =
        ofLp (star (unitizedComparison f.toNonUnitalAlgHom a))
      rw [unitizedComparison_apply, unitizationStar_apply, unitizationStar_apply, unitizedComparison_apply]
      exact Unitization.ext rfl (map_star f _) }

def banachUnitizationCoordinates (E : Type*) [NonUnitalNormedRing E] [NormedSpace ℂ E] :
    Novikov.BanachUnitization E ≃ₜ ℂ × E :=
  (uniformEquiv_unitization_addEquiv_prod ℂ E).toHomeomorph.trans (homeomorphProd 1 ℂ E)

theorem continuous_unitizedBanachStarMap (hf : Continuous f) : Continuous (unitizedBanachStarMap f) := by
  have hc : (banachUnitizationCoordinates B) ∘ unitizedBanachStarMap f =
      fun x => ((banachUnitizationCoordinates A x).1,f (banachUnitizationCoordinates A x).2) := by
    funext x
    exact congrArg Unitization.toProd (unitizedComparison_apply f.toNonUnitalAlgHom x)
  apply (banachUnitizationCoordinates B).isEmbedding.continuous_iff.mpr
  rw [hc]
  exact (banachUnitizationCoordinates A).continuous.fst.prodMk (hf.comp (banachUnitizationCoordinates A).continuous.snd)

theorem unitizedBanachStarMap_inclusion (a : A) :
    unitizedBanachStarMap f (banachUnitizationInclusion a) = banachUnitizationInclusion (f a) :=
  unitizedComparison_include f.toNonUnitalAlgHom a

theorem unitizedBanachStarMap_square :
    (banachUnitizationEquiv (A:=B)).symm.toNonUnitalStarRingHom.comp (unitizationStarMap f)=
      (NonUnitalStarRingHom.ofClass (unitizedBanachStarMap f)).comp
        (banachUnitizationEquiv (A:=A)).symm.toNonUnitalStarRingHom := by
  apply NonUnitalStarRingHom.ext
  intro z
  apply ofLp_injective 1
  change Unitization.starMap f z=ofLp (unitizedComparison f.toNonUnitalAlgHom (toLp 1 z))
  calc
    Unitization.starMap f z = (⟨z.fst,f z.snd⟩ : Unitization ℂ B) := by
      induction z using Unitization.ind with
      | inl_add_inr r a =>
        rw [map_add,Unitization.starMap_inl,Unitization.starMap_inr,Unitization.algebraMap_eq_inl]
        change Unitization.inl r+Unitization.inr (f a)=Unitization.mk (r+0,f (0+a))
        rw [add_zero,zero_add]
        exact Unitization.inl_fst_add_inr_snd_eq (Unitization.mk (r,f a))
    _ = _ := (unitizedComparison_apply f.toNonUnitalAlgHom (toLp 1 z)).symm

end Novikov.BottPeriodicity
