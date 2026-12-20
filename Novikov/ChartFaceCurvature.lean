module

public import Novikov.ChartFaceMotion

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function MeasureTheory
open scoped NNReal ContDiff

def integralCoefficients (u : ℝ) (F : ℝ→Gr ℝ) : Gr ℝ :=
  ⟨fun I => ∫ t in (0:ℝ)..u, F t I⟩

theorem integralCoefficients_apply (u : ℝ) (F : ℝ→Gr ℝ) (I : Finset ℤ) :
    integralCoefficients u F I = ∫ t in (0:ℝ)..u, F t I := rfl

theorem push_integralCoefficients (π : Gr.Reidx) (u : ℝ) (F : ℝ→Gr ℝ)
    (hF : ∀ I, IntervalIntegrable (fun t => F t I) volume 0 u) :
    Gr.push π (integralCoefficients u F) = integralCoefficients u (fun t => Gr.push π (F t)) := by
  ext I
  simp only [Gr.push_apply,integralCoefficients_apply]
  rw [intervalIntegral.integral_finsetSum]
  exact fun i _ => hF i

theorem omit_integralCoefficients (j : ℤ) (u : ℝ) (F : ℝ→Gr ℝ) :
    Gr.omitAxis j (integralCoefficients u F) = integralCoefficients u (fun t => Gr.omitAxis j (F t)) := by
  ext I
  by_cases hi : j∈I <;> simp [integralCoefficients_apply,Gr.omitAxis_apply,hi]

theorem ChartFace.integralCoefficients {n : ℕ} (s : ChartFace n) (u : ℝ) (F : ℝ→Gr ℝ)
    (hF : ∀ I, IntervalIntegrable (fun t => F t I) volume 0 u) :
    s.hom (Novikov.PathCalculus.integralCoefficients u F) =
      Novikov.PathCalculus.integralCoefficients u (fun t => s.hom (F t)) := by
  cases s with
  | duplicate j => exact push_integralCoefficients _ u F hF
  | terminal =>
    change Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n (Novikov.PathCalculus.integralCoefficients u F)) =
      Novikov.PathCalculus.integralCoefficients u (fun t => Gr.push (Gr.Reidx.degen n) (Gr.omitAxis n (F t)))
    rw [omit_integralCoefficients,push_integralCoefficients]
    intro I
    by_cases hi : (n:ℤ)∈I
    · simp [Gr.omitAxis_apply,hi]
    · simpa [Gr.omitAxis_apply,hi] using hF I

theorem integralCoefficients_support {S : Finset ℤ} (u : ℝ≥0) (F : ℝ→Gr ℝ)
    (hF : ∀ t ∈ Set.Icc (0:ℝ) u, supportedOn S (F t)) :
    supportedOn S (integralCoefficients u F) := by
  intro I hI
  rw [integralCoefficients_apply]
  have he : (∫ t in (0:ℝ)..(u:ℝ), F t I) = ∫ t in (0:ℝ)..(u:ℝ), (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) u := by
      rcases Set.mem_uIcc.mp ht with hh | hh
      · exact hh
      · exact ⟨u.property.trans hh.1,hh.2.trans u.property⟩
    exact hF t ht' I hI
  rw [he,intervalIntegral.integral_zero]

variable {G : Type*} [Group G] {n : ℕ}

def curvatureRelative (C : ChartConnection G) (labels : Fin (n+2)→G) (v : Fin n→ℝ) (t : ℝ) : Gr ℝ :=
  motionVertical (chartAxes n) n (Gr.d (C.form (n+1) labels))
    (Function.update (cutCoordinates v) n t)

theorem curvatureRelative_integrable (C : ChartConnection G) (labels : Fin (n+2)→G) (v : Fin n→ℝ) (u : ℝ) (I : Finset ℤ) :
    IntervalIntegrable (fun t => curvatureRelative C labels v t I) volume 0 u := by
  have hS : Gr.GCD ∞ (motionVertical (chartAxes n) n (Gr.d (C.form (n+1) labels))) :=
    motion_vertical_smooth _ _ ((Gr.GCD.oneForm (C.smooth (n+1) labels)).d (by simp))
  exact (((hS I).differentiable_update (by simp) n (cutCoordinates v)).continuous).intervalIntegrable _ _

theorem curvatureIntegral_eq_relative (C : ChartConnection G) (labels : Fin (n+2)→G) (v : Fin n→ℝ) (u : ℝ≥0) :
    curvatureIntegral n (pulledConnectionCoeff (chartAxes n) n (C.coeff (n+1) labels)) (relativeCoordinates v u) =
      integralCoefficients u (curvatureRelative C labels v) := by
  rw [curvatureIntegral_motionVertical _ _ _ (C.smooth (n+1) labels)]
  ext I
  change (∫ t in (0:ℝ)..(relativeCoordinates v u) n,
    motionVertical (chartAxes n) n (Gr.d (C.form (n+1) labels)) (update (relativeCoordinates v u) n t) I) = _
  simp [relativeCoordinates,integralCoefficients_apply,curvatureRelative,Function.update_idem]

theorem ChartFace.curvatureIntegralValue (s : ChartFace n) (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    s.hom (curvatureIntegral (n+1:ℕ) (pulledConnectionCoeff (chartAxes (n+1)) (n+1:ℕ)
      ((R.connection τ).coeff (n+2) (Fin.snoc (s.labels labels g) 1))) (relativeCoordinates (s.cuts v) u)) =
    curvatureIntegral n (pulledConnectionCoeff (chartAxes n) n
      ((R.connection τ).coeff (n+1) (Fin.snoc labels 1))) (relativeCoordinates v u) := by
  rw [curvatureIntegral_eq_relative,curvatureIntegral_eq_relative]
  rw [s.integralCoefficients _ _ (curvatureRelative_integrable _ _ _ _)]
  ext I
  rw [integralCoefficients_apply,integralCoefficients_apply]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (0:ℝ) u := by
    rcases Set.mem_uIcc.mp ht with hh | hh
    · exact hh
    · exact ⟨u.property.trans hh.1,hh.2.trans u.property⟩
  let z : ℝ≥0 := ⟨t,ht'.1⟩
  have he := s.motionVerticalValue (R.faceCompatible_curvature τ)
    (ValidAxisSupport.of_finiteAxes (chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ))) labels g 1 v hv z
  exact congrArg (fun F : Gr ℝ => F I) he

theorem curvatureIntegral_axes (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (labels : Fin (n+2)→G) (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    supportedOn (chartAxes n) (curvatureIntegral n
      (pulledConnectionCoeff (chartAxes n) n ((R.connection τ).coeff (n+1) labels)) (relativeCoordinates v u)) := by
  rw [curvatureIntegral_eq_relative]
  apply integralCoefficients_support
  intro t ht
  exact motionVertical_axes (ValidAxisSupport.of_finiteAxes (chartFiniteAxes_d (R.finiteAxes τ) (R.finiteDependence τ))) labels v hv ⟨t,ht.1⟩

theorem supportedOn_smul {S : Finset ℤ} {f : Gr ℝ} (hf : supportedOn S f) (c : ℝ) :
    supportedOn S (c • f) := by
  intro I hI
  simp [Gr.smul_apply,hf I hI]

theorem ChartFace.weightedValue (s : ChartFace n) (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f)
    (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    s.hom (weightedPullback (chartAxes (n+1)) (n+1:ℕ)
      ((R.connection τ).coeff (n+2) (Fin.snoc (s.labels labels g) 1))
      (f (n+2) (Fin.snoc (s.labels labels g) 1)) (relativeCoordinates (s.cuts v) u)) =
    weightedPullback (chartAxes n) n ((R.connection τ).coeff (n+1) (Fin.snoc labels 1))
      (f (n+1) (Fin.snoc labels 1)) (relativeCoordinates v u) := by
  unfold weightedPullback
  rw [s.smul,s.transportWeightValue R τ labels g v hv u,s.motionValue hf hAxes labels g 1 v hv u]

theorem weightedPullback_axes (C : ChartConnection G) {f : ChartFamily G} (hf : ValidAxisSupport f)
    (labels : Fin (n+2)→G) (v : Fin n→ℝ) (hv : validCutCoordinates v) (u : ℝ≥0) :
    supportedOn (chartAxes (n+1))
      (weightedPullback (chartAxes n) n (C.coeff (n+1) labels) (f (n+1) labels) (relativeCoordinates v u)) := by
  unfold weightedPullback
  exact supportedOn_smul (motionValue_axes hf labels v hv u) _

theorem FaceCompatible.K (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f) (u : ℝ≥0) :
    FaceCompatible ((R.connection τ).K u f) := by
  intro n s labels g v hv
  simp only [ChartConnection.K,evalAtTime,weightedK,horizontal]
  rw [s.omit_append]
  congr 1
  exact s.weightedValue R τ hf hAxes labels g v hv u

theorem FaceCompatible.H (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f) (u : ℝ≥0) :
    FaceCompatible ((R.connection τ).H u f) := by
  intro n s labels g v hv
  simp only [ChartConnection.H,evalAtTime,weightedH,vertical]
  have he := s.ins_append _ _ (weightedPullback_axes (R.connection τ) hAxes (Fin.snoc (s.labels labels g) 1) _ (s.valid v hv) u)
  exact he.trans (congrArg (Gr.ins (n:ℤ)) (s.weightedValue R τ hf hAxes labels g v hv u))

theorem FaceCompatible.Y (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f) (u : ℝ≥0) :
    FaceCompatible ((R.connection τ).Y u f) := by
  intro n s labels g v hv
  simp only [ChartConnection.Y,evalAtTime,weightedY,map_neg,map_mul]
  change -(s.hom (curvatureIntegral _ _ (relativeCoordinates (s.cuts v) u)) *
    s.hom ((R.connection τ).H u f (n+1) (s.labels labels g) (cutCoordinates (s.cuts v)))) =
    -(curvatureIntegral _ _ (relativeCoordinates v u) * (R.connection τ).H u f n labels (cutCoordinates v))
  rw [s.curvatureIntegralValue R τ labels g v hv u,(hf.H R τ hAxes u) n s labels g v hv]

theorem FaceCompatible.L (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {f : ChartFamily G} (hf : FaceCompatible f) (hAxes : ValidAxisSupport f) (u : ℝ≥0) :
    FaceCompatible ((R.connection τ).L u f) := by
  intro n s labels g v hv
  simp only [ChartConnection.L,evalAtTime,weightedL,map_mul]
  change s.hom (curvatureIntegral _ _ (relativeCoordinates (s.cuts v) u)) *
    s.hom ((R.connection τ).K u f (n+1) (s.labels labels g) (cutCoordinates (s.cuts v))) =
    curvatureIntegral _ _ (relativeCoordinates v u) * (R.connection τ).K u f n labels (cutCoordinates v)
  rw [s.curvatureIntegralValue R τ labels g v hv u,(hf.K R τ hAxes u) n s labels g v hv]

theorem ValidAxisSupport.K (C : ChartConnection G) {f : ChartFamily G} (hf : ValidAxisSupport f) (u : ℝ≥0) :
    ValidAxisSupport (C.K u f) := by
  intro n labels v hv
  exact omitAxis_chart_support n _ (weightedPullback_axes C hf (Fin.snoc labels 1) v hv u)

theorem ValidAxisSupport.H (C : ChartConnection G) {f : ChartFamily G} (hf : ValidAxisSupport f) (u : ℝ≥0) :
    ValidAxisSupport (C.H u f) := by
  intro n labels v hv
  exact insAxis_chart_support n _ (weightedPullback_axes C hf (Fin.snoc labels 1) v hv u)

theorem ValidAxisSupport.Y (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {f : ChartFamily G}
    (hf : ValidAxisSupport f) (u : ℝ≥0) : ValidAxisSupport ((R.connection τ).Y u f) := by
  intro n labels v hv
  exact ((curvatureIntegral_axes R τ (Fin.snoc labels 1) v hv u).mul (hf.H (R.connection τ) u n labels v hv)).neg

theorem ValidAxisSupport.L (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) {f : ChartFamily G}
    (hf : ValidAxisSupport f) (u : ℝ≥0) : ValidAxisSupport ((R.connection τ).L u f) := by
  intro n labels v hv
  exact (curvatureIntegral_axes R τ (Fin.snoc labels 1) v hv u).mul (hf.K (R.connection τ) u n labels v hv)

end Novikov.PathCalculus
