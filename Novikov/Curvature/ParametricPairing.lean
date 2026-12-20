module

public import Novikov.Curvature.WeightedKernelMeasure
public import Novikov.Curvature.ExteriorDerivative

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  {μ : Measure Z}

theorem compactWeightedProduct_integrable (K : Z → ℝ) (hKm : Measurable K)
    {S : Set Z} (hS : IsCompact S) (hSm : MeasurableSet S) (hSμ : μ S ≠ ⊤)
    (hKs : ∀ z ∉ S, K z = 0) {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ z, |K z| ≤ B)
    (f : Z → ℝ) (hf : Continuous f) : Integrable (fun z => K z*f z) μ := by
  obtain ⟨D,hD⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine integrable_bounded_support μ _ (hKm.mul hf.measurable).aestronglyMeasurable hSm hSμ (B*max D 0) (by positivity) ?_ ?_
  · intro z
    by_cases hz : z∈S
    · rw [abs_mul]
      exact mul_le_mul (hKb z) (le_trans (by simpa only [Real.norm_eq_abs] using hD z hz) (le_max_left _ _)) (abs_nonneg _) hB
    · rw [hKs z hz,zero_mul,abs_zero]; positivity
  · intro z hz; rw [hKs z hz,zero_mul]

theorem compactWeightedIntegral_deriv (K : Z → ℝ) (hKm : Measurable K)
    {S : Set Z} (hS : IsCompact S) (hSm : MeasurableSet S) (hSμ : μ S ≠ ⊤)
    (hKs : ∀ z ∉ S, K z = 0) {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ z, |K z| ≤ B)
    (F F' : ℝ → Z → ℝ) (hF : Continuous (Function.uncurry F)) (hF' : Continuous (Function.uncurry F'))
    (hder : ∀ q z, HasDerivAt (fun q' => F q' z) (F' q z) q) (q : ℝ) :
    HasDerivAt (fun q' => ∫ z, K z * F q' z ∂μ) (∫ z, K z * F' q z ∂μ) q := by
  have hc (s : ℝ) : Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  have hcm (s : ℝ) : Measurable (fun z => K z * F s z) := hKm.mul (hc s).measurable
  have hc' (s : ℝ) : Continuous (F' s) := hF'.comp (continuous_const.prodMk continuous_id)
  have hc'm (s : ℝ) : Measurable (fun z => K z * F' s z) := hKm.mul (hc' s).measurable
  have hFint := compactWeightedProduct_integrable K hKm hS hSm hSμ hKs hB hKb (F q) (hc q)
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a:=q-1) (b:=q+1)).prod hS).exists_bound_of_continuousOn hF'.continuousOn
  let bound := S.indicator (fun _ => B*max A 0)
  have hi : Integrable bound μ := (integrable_indicator_iff hSm).2 (integrableOn_const hSμ)
  have h_bd : ∀ᵐ z ∂μ, ∀ q' ∈ Ioo (q-1) (q+1), ‖K z*F' q' z‖ ≤ bound z := by
    refine Eventually.of_forall fun z q' hq => ?_
    by_cases hz : z∈S
    · rw [show bound z=B*max A 0 from indicator_of_mem hz _,Real.norm_eq_abs,abs_mul]
      have hh := hA (q',z) ⟨⟨hq.1.le,hq.2.le⟩,hz⟩
      exact mul_le_mul (hKb z) ((show |F' q' z|≤A by simpa only [Real.norm_eq_abs,Function.uncurry_apply_pair] using hh).trans (le_max_left _ _)) (abs_nonneg _) hB
    · rw [hKs z hz,zero_mul,norm_zero,show bound z=0 from indicator_of_notMem hz _]
  have hd : ∀ᵐ z ∂μ, ∀ q' ∈ Ioo (q-1) (q+1), HasDerivAt (fun s => K z*F s z) (K z*F' q' z) q' :=
    Eventually.of_forall fun z q' _ => (hder q' z).const_mul (K z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun q' => (hcm q').aestronglyMeasurable)
    hFint (hc'm q).aestronglyMeasurable h_bd hi hd).2

section JointPairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Fintype G]

def jointCutDerivative (f : E×ℝ → ℝ) (x : E) (t : ℝ) (v : E) : ℝ :=
  fderiv ℝ f (x,t) (v,0)

theorem jointCutDerivative_eq (f : E×ℝ → ℝ) (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    jointCutDerivative f x t v = cutDerivative (fun q => f (q,t)) x v := by
  have h := (hf (x,t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x t)
  unfold jointCutDerivative cutDerivative
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv
  exact he.symm

def jointThetaIntegrand (M : G → G → ℝ) (Y : G → E×ℝ → ℝ) (v : E) (z : E×(ℝ×ℝ)) : ℝ :=
    ∑ g, ∑ h, M g h * (jointCutDerivative (Y g) z.1 z.2.1 v * Y h (z.1,z.2.2))

theorem jointThetaIntegrand_smooth (M : G → G → ℝ) (Y : G → E×ℝ → ℝ)
    (hY : ∀ g, ContDiff ℝ 2 (Y g)) (v : E) : ContDiff ℝ 1 (jointThetaIntegrand M Y v) := by
  apply ContDiff.sum
  intro g _
  apply ContDiff.sum
  intro h _
  have hg : ContDiff ℝ 1 (fun z : E×(ℝ×ℝ) => fderiv ℝ (Y g) (z.1,z.2.1) (v,0)) :=
    (((hY g).fderiv_right (m:=1) (by norm_num)).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply contDiff_const
  have hh : ContDiff ℝ 1 (fun z : E×(ℝ×ℝ) => Y h (z.1,z.2.2)) :=
    ((hY h).of_le (by norm_num)).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  exact contDiff_const.mul (hg.mul hh)

def jointTheta (μ : Measure (ℝ×ℝ)) (K : ℝ×ℝ → ℝ) (M : G → G → ℝ) (Y : G → E×ℝ → ℝ)
    (x v : E) : ℝ := -∫ z, K z * jointThetaIntegrand M Y v (x,z) ∂μ

theorem jointTheta_line_derivative (μ : Measure (ℝ×ℝ)) (K : ℝ×ℝ → ℝ) (hKm : Measurable K)
    {S : Set (ℝ×ℝ)} (hS : IsCompact S) (hSm : MeasurableSet S) (hSμ : μ S ≠ ⊤)
    (hKs : ∀ z ∉ S, K z=0) {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ z, |K z| ≤ B)
    (M : G → G → ℝ) (Y : G → E×ℝ → ℝ) (hY : ∀ g, ContDiff ℝ 2 (Y g)) (x v w : E) :
    HasDerivAt (fun q : ℝ => jointTheta μ K M Y (x+q•v) w)
      (-∫ z, K z * fderiv ℝ (jointThetaIntegrand M Y w) (x,z) (v,0) ∂μ) 0 := by
  let f := jointThetaIntegrand M Y w
  have hf := jointThetaIntegrand_smooth M Y hY w
  let F (q : ℝ) (z : ℝ×ℝ) := f (x+q•v,z)
  let F' (q : ℝ) (z : ℝ×ℝ) := fderiv ℝ f (x+q•v,z) (v,0)
  have hp : Continuous (fun z : ℝ×(ℝ×ℝ) => (x+z.1•v,z.2)) :=
    (continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd
  have hFc : Continuous (Function.uncurry F) := hf.continuous.comp hp
  have hF'c : Continuous (Function.uncurry F') :=
    ((hf.continuous_fderiv (by norm_num)).comp hp).clm_apply continuous_const
  have hd (q : ℝ) (z : ℝ×ℝ) : HasDerivAt (fun q' => F q' z) (F' q z) q := by
    have hq : HasDerivAt (fun q' : ℝ => x+q'•v) v q := by
      have h := (hasDerivAt_const q x).add ((hasDerivAt_id q).smul_const v)
      simp only [id_eq,one_smul,zero_add] at h
      have he : ((fun _ : ℝ => x) + fun y => y•v) = fun q' => x+q'•v := by funext t; rfl
      rwa [he] at h
    have hq' : HasDerivAt (fun q' : ℝ => (x+q'•v,z)) (v,0) q := by
      simpa using hq.prodMk (hasDerivAt_const q z)
    exact ((hf.differentiable (by norm_num) (x+q•v,z)).hasFDerivAt.comp_hasDerivAt q hq')
  have h := (compactWeightedIntegral_deriv K hKm hS hSm hSμ hKs hB hKb F F' hFc hF'c hd 0).neg
  change HasDerivAt (fun q' : ℝ => -(∫ z, K z * F q' z ∂μ)) _ 0 at h
  simpa only [F,F',f,jointTheta,zero_smul,add_zero] using h

theorem jointTheta_exteriorDerivative (μ : Measure (ℝ×ℝ)) (K : ℝ×ℝ → ℝ) (hKm : Measurable K)
    {S : Set (ℝ×ℝ)} (hS : IsCompact S) (hSm : MeasurableSet S) (hSμ : μ S ≠ ⊤)
    (hKs : ∀ z ∉ S, K z=0) {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ z, |K z| ≤ B)
    (M : G → G → ℝ) (Y : G → E×ℝ → ℝ) (hY : ∀ g, ContDiff ℝ 2 (Y g)) (x v w : E) :
    deriv (fun q : ℝ => jointTheta μ K M Y (x+q•v) w) 0 - deriv (fun q : ℝ => jointTheta μ K M Y (x+q•w) v) 0 =
      ∫ z, K z * (∑ g, ∑ h, M g h * (jointCutDerivative (Y g) x z.1 v * jointCutDerivative (Y h) x z.2 w -
        jointCutDerivative (Y g) x z.1 w * jointCutDerivative (Y h) x z.2 v)) ∂μ := by
  have hi (a b : E) : Integrable (fun z : ℝ×ℝ => K z * fderiv ℝ (jointThetaIntegrand M Y b) (x,z) (a,0)) μ := by
    have hc : Continuous (fun z : ℝ×ℝ => fderiv ℝ (jointThetaIntegrand M Y b) (x,z) (a,0)) :=
      (((jointThetaIntegrand_smooth M Y hY b).continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    exact compactWeightedProduct_integrable K hKm hS hSm hSμ hKs hB hKb _ hc
  have h1 := (jointTheta_line_derivative μ K hKm hS hSm hSμ hKs hB hKb M Y hY x v w).deriv
  have h2 := (jointTheta_line_derivative μ K hKm hS hSm hSμ hKs hB hKb M Y hY x w v).deriv
  rw [h1,h2,neg_sub_neg,← integral_sub (hi w v) (hi v w)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hh (a b : E) : fderiv ℝ (jointThetaIntegrand M Y b) (x,z) (a,0) =
      fderiv ℝ (fun y => curvatureOneFormAtTimes M (fun g q => Y g (q,z.1)) (fun h q => Y h (q,z.2)) y b) x a := by
    have hd := ((jointThetaIntegrand_smooth M Y hY b).differentiable (by norm_num) (x,z)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x z)
    have he : (fun q => jointThetaIntegrand M Y b (q,z)) = fun y => curvatureOneFormAtTimes M (fun g q => Y g (q,z.1)) (fun h q => Y h (q,z.2)) y b := by
      funext y
      unfold jointThetaIntegrand curvatureOneFormAtTimes
      simp_rw [jointCutDerivative_eq _ (fun g => (hY _).differentiable (by norm_num) g)]
    rw [← he]
    exact (congrArg (fun L : E →L[ℝ] ℝ => L a) hd.fderiv).symm
  dsimp only
  rw [hh w v,hh v w,← mul_sub]
  have hs₁ (g : G) : ContDiff ℝ 2 (fun q : E => Y g (q,z.1)) := (hY g).comp (contDiff_id.prodMk contDiff_const)
  have hs₂ (g : G) : Differentiable ℝ (fun q : E => Y g (q,z.2)) := ((hY g).comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  rw [exteriorDerivative_pairing (M:=M) hs₁ hs₂ x w v]
  simp_rw [← jointCutDerivative_eq _ (fun g => (hY _).differentiable (by norm_num) g)]

end JointPairing

end
end Novikov
