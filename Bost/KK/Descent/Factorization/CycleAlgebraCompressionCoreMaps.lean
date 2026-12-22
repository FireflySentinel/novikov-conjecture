module

public import Bost.KK.Descent.Factorization.CycleAlgebraCompressionCoreQuotient

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c

set_option backward.isDefEq.respectTransparency false

attribute [local instance] cycleCompressionCoreFactIsCStar cycleCompressionCoreNormedAlgebraReal
  cycleCompressionCoreStarModuleReal

def cycleLeft (a : A) : A := ⟨(Matrix2.leftProjection X a.val.1,P*a.val.2), by
  change q c (P*a.val.2)=q c (liftMatrix c (Matrix2.leftProjection X a.val.1))
  have ha : q c a.val.2 = q c (liftMatrix c a.val.1) := a.property
  rw [map_mul,ha,q_liftMatrix_left c hc]⟩

def cycleRight (a : A) : A := ⟨(Matrix2.rightProjection X a.val.1,a.val.2*P), by
  change q c (a.val.2*P)=q c (liftMatrix c (Matrix2.rightProjection X a.val.1))
  have ha : q c a.val.2 = q c (liftMatrix c a.val.1) := a.property
  rw [map_mul,ha,q_liftMatrix_right c hc]⟩

theorem cycleLeft_norm (a : A) : ‖cycleLeft c hc a‖ ≤ ‖a‖ := by
  change max ‖(Matrix2.projection X)*(a.val.1).val‖ ‖P*a.val.2‖ ≤ max ‖a.val.1‖ ‖a.val.2‖
  apply max_le
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (Matrix2.projection_norm_le X))).trans (le_max_left _ _)
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (evenProjection_norm_le c))).trans (le_max_right _ _)

theorem cycleRight_norm (a : A) : ‖cycleRight c hc a‖ ≤ ‖a‖ := by
  change max ‖(a.val.1).val*(Matrix2.projection X)‖ ‖a.val.2*P‖ ≤ max ‖a.val.1‖ ‖a.val.2‖
  apply max_le
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (Matrix2.projection_norm_le X))).trans (le_max_left _ _)
  · exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (evenProjection_norm_le c))).trans (le_max_right _ _)

def cycleLeftCLM : A →L[𝕜] A where
  toFun := cycleLeft c hc
  map_add' a b := Subtype.ext (Prod.ext (Subtype.ext (mul_add _ _ _)) (mul_add _ _ _))
  map_smul' r a := Subtype.ext (Prod.ext (Subtype.ext (mul_smul_comm _ _ _)) (mul_smul_comm _ _ _))
  cont := by
    have h₀ : Continuous fun a : A => a.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h₁ : Continuous fun a : A => Matrix2.leftProjection X a.val.1 :=
      (continuous_const.mul h₀).subtype_mk _
    have h₂ : Continuous fun a : A => P * a.val.2 :=
      continuous_const.mul (continuous_snd.comp continuous_subtype_val)
    exact (h₁.prodMk h₂).subtype_mk _

def cycleRightCLM : A →L[𝕜] A where
  toFun := cycleRight c hc
  map_add' a b := Subtype.ext (Prod.ext (Subtype.ext (add_mul _ _ _)) (add_mul _ _ _))
  map_smul' r a := Subtype.ext (Prod.ext (Subtype.ext (smul_mul_assoc _ _ _)) (smul_mul_assoc _ _ _))
  cont := by
    have h₀ : Continuous fun a : A => a.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h₁ : Continuous fun a : A => Matrix2.rightProjection X a.val.1 :=
      (h₀.mul continuous_const).subtype_mk _
    have h₂ : Continuous fun a : A => a.val.2 * P :=
      (continuous_snd.comp continuous_subtype_val).mul continuous_const
    exact (h₁.prodMk h₂).subtype_mk _

def graphLift (a : B) : A := ⟨(a,liftMatrix c a),rfl⟩

def compactGraph (T : compact c.E) : A := ⟨(0,T.val),by
  change q c T.val=q c (liftMatrix c 0)
  rw [map_zero,map_zero]
  exact quotient_compact_zero c _ T.property⟩

theorem graphLift_continuous : Continuous (graphLift c hc) :=
  (continuous_id.prodMk (liftMatrix c).continuous).subtype_mk _

theorem compactGraph_continuous : Continuous (compactGraph c hc) :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

end Bost.KK.Factorization
