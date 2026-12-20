module

public import Novikov.CosetStage
public import Novikov.Induced
public import Bost.KK.Pullback

@[expose] public section

noncomputable section

open Bost Bost.KK Bost.Statement Bost.LocallyCompact CategoryTheory Filter
open scoped ZeroAtInfty Topology Classical

namespace Novikov.KK

universe u

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

attribute [local instance] cosetCountable cosetDiscrete

section Coefficients

variable (H : Subgroup G) {A : Type u} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A)

def inducedToDiagonal (f : InducedAlgebra H (A := A)) : C₀(G ⧸ H, A) where
  toFun q := α (Novikov.representative H q) (f q)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero, cocompact_eq_cofinite]
    simp only [α.norm_apply]
    have hf := tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty'
    rw [cocompact_eq_cofinite] at hf
    exact hf

def diagonalToInduced (f : C₀(G ⧸ H, A)) : InducedAlgebra H (A := A) where
  toFun q := α (Novikov.representative H q)⁻¹ (f q)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [tendsto_zero_iff_norm_tendsto_zero, cocompact_eq_cofinite]
    simp only [α.norm_apply]
    have hf := tendsto_zero_iff_norm_tendsto_zero.mp f.zero_at_infty'
    rw [cocompact_eq_cofinite] at hf
    exact hf

@[simp] theorem inducedToDiagonal_apply (f : InducedAlgebra H (A := A)) (q : G ⧸ H) :
    inducedToDiagonal H α f q = α (Novikov.representative H q) (f q) := rfl

@[simp] theorem diagonalToInduced_apply (f : C₀(G ⧸ H, A)) (q : DiscreteCosets H) :
    diagonalToInduced H α f q = α (Novikov.representative H q)⁻¹ (f q) := rfl

theorem diagonalToInduced_inducedToDiagonal (f : InducedAlgebra H (A := A)) :
    diagonalToInduced H α (inducedToDiagonal H α f) = f := by
  apply ZeroAtInftyContinuousMap.ext
  intro q
  change α (Novikov.representative H q)⁻¹ (α (Novikov.representative H q) (f q)) = f q
  rw [← α.mul_apply, inv_mul_cancel, α.one_apply]

theorem inducedToDiagonal_diagonalToInduced (f : C₀(G ⧸ H, A)) :
    inducedToDiagonal H α (diagonalToInduced H α f) = f := by
  apply ZeroAtInftyContinuousMap.ext
  intro q
  change α (Novikov.representative H q) (α (Novikov.representative H q)⁻¹ (f q)) = f q
  rw [← α.mul_apply, mul_inv_cancel, α.one_apply]

variable [α.PreservesStar]

def inducedDiagonalEquiv : InducedAlgebra H (A := A) ≃⋆ₐ[ℂ] C₀(G ⧸ H, A) where
  toFun := inducedToDiagonal H α
  invFun := diagonalToInduced H α
  left_inv := diagonalToInduced_inducedToDiagonal H α
  right_inv := inducedToDiagonal_diagonalToInduced H α
  map_mul' f h := ZeroAtInftyContinuousMap.ext fun q => map_mul (α (Novikov.representative H q)) (f q) (h q)
  map_add' f h := ZeroAtInftyContinuousMap.ext fun q => map_add (α (Novikov.representative H q)) (f q) (h q)
  map_smul' c f := ZeroAtInftyContinuousMap.ext fun q => α.map_smul _ c (f q)
  map_star' f := ZeroAtInftyContinuousMap.ext fun q => IsometricAction.PreservesStar.map_star (α := α) _ (f q)

theorem inducedDiagonalEquiv_norm (f : InducedAlgebra H (A := A)) :
    ‖inducedDiagonalEquiv H α f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
    intro q
    change ‖α (Novikov.representative H q) (f q)‖ ≤ ‖f‖
    rw [α.norm_apply]
    exact f.toBCF.norm_coe_le_norm q
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg (inducedDiagonalEquiv H α f))).2
    intro q
    calc
      ‖f q‖ = ‖α (Novikov.representative H q) (f q)‖ := (α.norm_apply _ _).symm
      _ ≤ ‖inducedDiagonalEquiv H α f‖ := (inducedDiagonalEquiv H α f).toBCF.norm_coe_le_norm q

theorem inducedDiagonalEquiv_equivariant (g : G) (f : InducedAlgebra H (A := A)) :
    inducedDiagonalEquiv H α (inducedAction H (α.restrict H.subtype) g f) =
      diagonalC0Action (X := G ⧸ H) α g (inducedDiagonalEquiv H α f) := by
  apply ZeroAtInftyContinuousMap.ext
  intro q
  change α (Novikov.representative H q)
    (α ((cocycle H g (g⁻¹ • q) : H) : G) (f (g⁻¹ • q))) =
      α g (α (Novikov.representative H (g⁻¹ • q)) (f (g⁻¹ • q)))
  rw [← α.mul_apply, ← α.mul_apply]
  congr 1
  apply congrArg α.toMonoidHom
  change Novikov.representative H q *
    ((Novikov.representative H (g • (g⁻¹ • q)))⁻¹ * g * Novikov.representative H (g⁻¹ • q)) =
      g * Novikov.representative H (g⁻¹ • q)
  rw [smul_inv_smul]
  group

end Coefficients

variable [Countable G]

local instance inducedCosetsCountable (H : Subgroup G) : Countable (DiscreteCosets H) :=
  Function.Surjective.countable (QuotientGroup.mk_surjective (s := H))

local instance coefficientCStarForInduction {K : Type} [Group K] [TopologicalSpace K]
    (Y : Obj.{u} ℂ K) : NonUnitalCStarAlgebra Y.alg.carrier where

def compactInducedAlgebra (H : FiniteSubgroup G) (Y : Obj.{u} ℂ H.1) : GAlgebra.{u} ℂ G where
  carrier := InducedAlgebra H.1 (A := Y.alg.carrier)
  action := inducedAction H.1 Y.alg.action

def compactInduced (H : FiniteSubgroup G) (Y : Obj.{u} ℂ H.1) : Obj.{u} ℂ G where
  alg := compactInducedAlgebra H Y
  admissible := by
    have := UniformSpace.secondCountable_of_separable Y.alg.carrier
    exact ⟨inferInstanceAs (inducedAction H.1 Y.alg.action).PreservesStar,
      Bost.KK.Suspension.isCStar_c0 Y.admissible.2.1,
      inferInstanceAs (TopologicalSpace.SeparableSpace (InducedAlgebra H.1 (A := Y.alg.carrier)))⟩
  continuous := ⟨fun _ => continuous_of_discreteTopology⟩

variable (X : Obj.{u} ℂ G) (H : FiniteSubgroup G)

def inducedStageAlgebra : GAlgebra.{u} ℂ G := compactInducedAlgebra H (X.res H.1)

def inducedStage : Obj.{u} ℂ G := compactInduced H (X.res H.1)

theorem inducedStage_eq_compactInduced : inducedStage X H = compactInduced H (X.res H.1) := rfl

def inducedStageCovariantEquiv :
    (inducedStage X H).alg.carrier ≃ CovariantFunctions H.1 (X.alg.action.restrict H.1.subtype) :=
  inducedFunctionEquiv H.1 (X.alg.action.restrict H.1.subtype)

theorem inducedStageCovariantEquiv_translate (g k : G) (f : (inducedStage X H).alg.carrier) :
    (inducedStageCovariantEquiv X H ((inducedStage X H).alg.action g f)).val k =
      (inducedStageCovariantEquiv X H f).val (g⁻¹ * k) :=
  inducedFunction_translate H.1 (X.alg.action.restrict H.1.subtype) f g k

def inducedStageToCoset : EquivHom (inducedStage X H) (cosetStage X H) where
  toHom := (inducedDiagonalEquiv H.1 X.alg.action).toNonUnitalStarAlgHom
  equivariant := inducedDiagonalEquiv_equivariant H.1 X.alg.action

def cosetToInducedStage : EquivHom (cosetStage X H) (inducedStage X H) where
  toHom := (inducedDiagonalEquiv H.1 X.alg.action).symm.toNonUnitalStarAlgHom
  equivariant g f := by
    apply (inducedDiagonalEquiv H.1 X.alg.action).injective
    exact ((inducedDiagonalEquiv H.1 X.alg.action).apply_symm_apply _).trans
      ((inducedDiagonalEquiv_equivariant H.1 X.alg.action g ((inducedDiagonalEquiv H.1 X.alg.action).symm f)).trans
        (congrArg (diagonalC0Action (X := G ⧸ H.1) X.alg.action g)
          ((inducedDiagonalEquiv H.1 X.alg.action).apply_symm_apply f))).symm

theorem inducedStageToCoset_comp (X : Obj.{u} ℂ G) (H : FiniteSubgroup G) :
    (inducedStageToCoset X H).comp (cosetToInducedStage X H) = EquivHom.id (inducedStage X H) := by
  ext f
  exact (inducedDiagonalEquiv H.1 X.alg.action).symm_apply_apply f

theorem cosetToInducedStage_comp (X : Obj.{u} ℂ G) (H : FiniteSubgroup G) :
    (cosetToInducedStage X H).comp (inducedStageToCoset X H) = EquivHom.id (cosetStage X H) := by
  ext f
  exact (inducedDiagonalEquiv H.1 X.alg.action).apply_symm_apply f

def cosetStageInducedStarIso : @Iso (StarObj.{u} ℂ G) _ (cosetStage X H) (inducedStage X H) where
  hom := cosetToInducedStage X H
  inv := inducedStageToCoset X H
  hom_inv_id := cosetToInducedStage_comp X H
  inv_hom_id := inducedStageToCoset_comp X H

def cosetStageInducedIso : cosetStage X H ≅ inducedStage X H :=
  (toKK (𝕜 := ℂ) (G := G)).mapIso (cosetStageInducedStarIso X H)

end Novikov.KK
