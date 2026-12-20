module
public import Bost.KK.BottOscillatorPointwisePositive
public import Bost.KK.BottOscillatorResolvent
public import Bost.KK.BottResolventPositive
@[expose] public section
noncomputable section
open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter MeasureTheory
namespace Bost.KK.BottOscillator
variable (𝕜 : Type) [RCLike 𝕜]
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

section Correction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

local notation "T" => H →L[𝕜] H
local instance : NormedSpace ℝ T := NormedSpace.restrictScalars ℝ 𝕜 T

def integralCorrection (Q : ℝ → T) : T :=
  ((128:ℝ):𝕜) • (((2/Real.pi:ℝ):𝕜) • ∫ t in Set.Ioi 0, Q t)

private theorem corrected_transform_positive (P : T) (Q R : ℝ → T) (F : T)
    (hQ : Continuous Q) (hR : Continuous R) (hiQ : Integrable Q)
    (hF : ∀ x, Tendsto (fun b : ℝ => BottResolvent.cutoff R b x) atTop (𝓝 (F x)))
    (hpos : ∀ t, (P*R t+R t*P+((128:ℝ):𝕜) • Q t).IsPositive) :
    (P*F+F*P+integralCorrection 𝕜 Q).IsPositive :=
  BottResolvent.bounded_transform_positive P Q R F 128 hQ hR hiQ hF hpos

end Correction

local notation "Op" => ActualSpace 𝕜 →L[𝕜] ActualSpace 𝕜
local instance : NormedSpace ℝ Op := NormedSpace.restrictScalars ℝ 𝕜 Op

theorem actualQFamily_integrable : Integrable (actualQFamily 𝕜) := by
  let : SecondCountableTopologyEither ℝ Op := secondCountableTopologyEither_of_left ℝ Op
  refine integrable_inv_one_add_sq.mono' (continuous_actualQFamily 𝕜).aestronglyMeasurable ?_
  apply ae_of_all
  intro t
  exact (actualQ_norm 𝕜 (lam t) (lam_pos t)).trans_eq (by rw [lam_sq])

def radialCorrection : Op := integralCorrection 𝕜 (actualQFamily 𝕜)

theorem radialCorrection_compact : IsCompactOperator (radialCorrection 𝕜) := by
  have h := BottResolvent.integral_compact (actualQFamily 𝕜) (actualQFamily_integrable 𝕜)
    (continuous_actualQFamily 𝕜) (fun t => actualQ_compact 𝕜 (lam t) (lam_pos t))
  exact (h.smul ((2/Real.pi:ℝ):𝕜)).smul ((128:ℝ):𝕜)

private theorem actual_family_resolvent_positive (t : ℝ) :
    (radialActual 𝕜 * actualRFamily 𝕜 t + actualRFamily 𝕜 t * radialActual 𝕜 +
      ((128:ℝ):𝕜) • actualQFamily 𝕜 t).IsPositive := by
  unfold actualRFamily actualQFamily
  exact actual_resolvent_positive 𝕜 (lam t) (lam_pos t)

theorem actual_transform_positive :
    (radialActual 𝕜 * actualTransform 𝕜+actualTransform 𝕜 * radialActual 𝕜+radialCorrection 𝕜).IsPositive := by
  let P : Op := radialActual 𝕜
  let Q : ℝ → Op := actualQFamily 𝕜
  let R : ℝ → Op := actualRFamily 𝕜
  let F : Op := actualTransform 𝕜
  change (P*F+F*P+integralCorrection 𝕜 Q).IsPositive
  refine corrected_transform_positive 𝕜 (H := ActualSpace 𝕜) P Q R F
    (continuous_actualQFamily 𝕜) (continuous_actualRFamily 𝕜) (actualQFamily_integrable 𝕜)
    (cutoff_strong_actual 𝕜) ?_
  intro t
  exact actual_family_resolvent_positive 𝕜 t

end Bost.KK.BottOscillator
