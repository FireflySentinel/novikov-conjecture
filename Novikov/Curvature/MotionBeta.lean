module

public import Novikov.Curvature.ChartPairing

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ContDiff BigOperators

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

def cutMotion {d : ℕ} : Fin d → ℝ := fun _ => -1

omit [Fintype G] [PseudoMetricSpace G] in
theorem smoothedProbability_shift {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (q t : ℝ) :
    smoothedProbability F b (v+q•cutMotion) t = smoothedProbability F b v (t+q) := by
  funext g
  unfold smoothedProbability
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : t - ((v+q • (cutMotion : Fin d → ℝ)) i) = t+q-v i := by simp [cutMotion];ring
  rw [he]

theorem chartCurvatureFields_shift {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (g : G) (q t : ℝ) :
    chartCurvatureFields b r L n CG ηstar J hη hlam j g (v+q•cutMotion,t) =
      chartCurvatureFields b r L n CG ηstar J hη hlam j g (v,t+q) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [chartCurvatureFields,Fin.lastCases_last]
    rw [smoothedProbability_shift]
  · simp only [chartCurvatureFields,Fin.lastCases_castSucc,chartScoreField]
    rw [smoothedProbability_shift]

theorem chartCurvatureVelocity_jointDerivative {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (g : G) (t : ℝ) :
    chartCurvatureVelocity b v r L n CG ηstar J hη hlam j t g =
      jointCutDerivative (chartCurvatureFields b r L n CG ηstar J hη hlam j g) v t cutMotion := by
  let f := chartCurvatureFields b r L n CG ηstar J hη hlam j g
  have hf := chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j g
  have hd (k : ℕ) : 0 < dyadicRadius L n k := by unfold dyadicRadius; positivity
  have hline : HasDerivAt (fun q : ℝ => v+q•cutMotion) (cutMotion : Fin d→ℝ) 0 := by
    have h := (hasDerivAt_const (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const (cutMotion : Fin d→ℝ))
    simp only [id_eq,one_smul,zero_add] at h
    have he : ((fun _ : ℝ => v) + fun q => q•(cutMotion : Fin d → ℝ)) = fun q => v+q•cutMotion := by funext q; rfl
    rwa [he] at h
  have hp : HasDerivAt (fun q : ℝ => (v+q•cutMotion,t)) ((cutMotion : Fin d → ℝ),0) 0 := by
    simpa using hline.prodMk (hasDerivAt_const (0:ℝ) t)
  have ha := ((hf.differentiable (by simp) (v,t)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)).deriv
  have hshift : (fun q : ℝ => f (v+q•cutMotion,t)) = fun q => f (v,t+q) := funext (fun q => chartCurvatureFields_shift b v r L n CG ηstar J hη hlam j g q t)
  change deriv (fun q : ℝ => f (v+q•cutMotion,t)) 0 = jointCutDerivative f v t cutMotion at ha
  rw [hshift] at ha
  have ht : Differentiable ℝ (fun s : ℝ => f (v,s)) := (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hs : HasDerivAt (fun q : ℝ => f (v,t+q)) (deriv (fun s : ℝ => f (v,s)) t) 0 := by
    have h := (ht t).hasDerivAt.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)
    simpa only [Function.comp_def,id_eq,mul_one] using h
  rw [← ha,hs.deriv]
  dsimp only [f]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [chartCurvatureVelocity,chartCurvatureFields,Fin.lastCases_last]
    have h := ((terminalVector_smooth r).comp (smoothedProbability_smooth_time _ (Cdf.cdf_smooth hd J) b v)).differentiable (by simp)
    exact (hasDerivAt_pi.mp (h t).hasDerivAt g).deriv.symm
  · simp only [chartCurvatureVelocity,chartCurvatureFields,Fin.lastCases_castSucc]
    have hS : ContDiff ℝ ∞ (scorePair r _ _ (hη k.val) (hlam k.val).le : (G → ℝ) → ((G → ℝ) × (G → ℝ))) :=
      scoreSolutionMap_smooth (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) (hη _) (hlam _).le
    have h := (hS.fst.comp (smoothedProbability_smooth_time _ (Cdf.cdf_smooth hd k.val) b v)).differentiable (by simp)
    exact (hasDerivAt_pi.mp (h t).hasDerivAt g).deriv.symm

private theorem chartCurvatureDirection_continuous {d : ℕ} (b : Fin (d+1)→G) (v a : Fin d→ℝ)
    (r L n CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) : Continuous (fun t g => jointCutDerivative
      (chartCurvatureFields b r L n CG ηstar J hη hlam j g) v t a) := by
  apply continuous_pi
  intro g
  unfold jointCutDerivative
  exact (((chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j g).continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

theorem chartCurvatureColumns_continuous {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (i : Fin d) : Continuous (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i) := by
  have he : chartCurvatureColumns b v r L n CG ηstar J hη hlam j i = fun t g => jointCutDerivative
      (chartCurvatureFields b r L n CG ηstar J hη hlam j g) v t (cutBasis i) :=
    funext fun t => funext fun g => chartCurvatureColumns_jointDerivative b v r L n CG ηstar hL hn J hη hlam j i t g
  rw [he]
  exact chartCurvatureDirection_continuous b v (cutBasis i) r L n CG ηstar hL hn J hη hlam j

private theorem chartCurvatureVelocity_continuous {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (j : Fin (J+1)) : Continuous (chartCurvatureVelocity b v r L n CG ηstar J hη hlam j) := by
  have he : chartCurvatureVelocity b v r L n CG ηstar J hη hlam j = fun t g => jointCutDerivative
      (chartCurvatureFields b r L n CG ηstar J hη hlam j g) v t cutMotion :=
    funext fun t => funext fun g => chartCurvatureVelocity_jointDerivative b v r L n CG ηstar hL hn J hη hlam j g t
  rw [he]
  exact chartCurvatureDirection_continuous b v cutMotion r L n CG ηstar hL hn J hη hlam j

omit [Fintype G] in
theorem chartCurvatureMatrices_abs_le_one (r : ℝ) (J : ℕ) (j : Fin (J+1)) (g h : G) :
    |chartCurvatureMatrices r J j g h| ≤ 1 := by
  unfold chartCurvatureMatrices
  split_ifs
  · rw [abs_of_nonneg (scoreMatrix_nonneg _ _ _)]
    exact scoreMatrix_le_one _ _ _
  · norm_num
  · norm_num

variable [MeasurableSpace G] [MeasurableSingletonClass G]

omit [DecidableEq G] [PseudoMetricSpace G] [MeasurableSingletonClass G] in
theorem cutPairIntegral_swap (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (X Y : ℝ → G → ℝ) :
    cutPairIntegral K M Y X = cutPairIntegral (fun t u => K u t) (fun g h => M h g) X Y := by
  unfold cutPairIntegral
  rw [← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp
  ring

omit [DecidableEq G] [PseudoMetricSpace G] [MeasurableSpace G] [MeasurableSingletonClass G] in
private theorem curvatureKernelIntegral_scale (q : ℝ) (K : ℝ→ℝ→ℝ) (M : G→G→ℝ) (X Y : ℝ→G→ℝ) :
    curvatureKernelIntegral (fun t u => q*K t u) M X Y = q*curvatureKernelIntegral K M X Y := by
  unfold curvatureKernelIntegral
  simp only [mul_assoc,integral_const_mul]

omit [DecidableEq G] [PseudoMetricSpace G] [MeasurableSpace G] [MeasurableSingletonClass G] in
private theorem curvatureBetaPair_scale (q : ℝ) (K : ℝ→ℝ→ℝ) (M : G→G→ℝ) (X Y : ℝ→G→ℝ) :
    curvatureBetaPair (fun t u => q*K t u) M X Y = q*curvatureBetaPair K M X Y := by
  unfold curvatureBetaPair
  rw [curvatureKernelIntegral_scale,curvatureKernelIntegral_scale,mul_sub]

omit [DecidableEq G] [PseudoMetricSpace G] in
private theorem curvatureBetaPair_eq_cutPair (K : ℝ→ℝ→ℝ) (hKm : Measurable (Function.uncurry K))
    (M : G→G→ℝ) (hM : ∀ g h, |M g h|≤1) (X Y : ℝ→G→ℝ) (hX : Continuous X) (hY : Continuous Y)
    (a b c d : ℝ) {B : ℝ} (hB : 0≤B) (hKb : ∀ t u, |K t u|≤B)
    (hKs : ∀ t u, t∉Icc a b ∨ u∉Icc c d → K t u=0) :
    curvatureBetaPair K M X Y = cutPairIntegral K M Y X - cutPairIntegral K M X Y := by
  have h₁ := cutPairIntegral_iterated K hKm M hM X Y hX hY a b c d hB hKb hKs
  have hKm' : Measurable (Function.uncurry fun t u => K u t) := hKm.comp measurable_swap
  have h₂ := cutPairIntegral_iterated (fun t u => K u t) hKm' (fun g h => M h g) (fun g h => hM h g)
    X Y hX hY c d a b hB (fun t u => hKb u t) (fun t u hh => hKs u t (Or.comm.mp hh))
  unfold curvatureBetaPair
  exact congrArg₂ (·-·) ((cutPairIntegral_swap K M X Y).trans h₂).symm h₁.symm

theorem chartCurvatureBeta_entry {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n ρ CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (hρ : 0 < ρ) (hρ' : ρ≤1/32)
    (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (s τ : ℝ) (hτ : |τ| ≤ 1) (i : Fin d) :
    chartCurvatureBeta b v r L n ρ CG ηstar J hη hlam s τ i =
      ∑ j : Fin (J+1), (cutPairIntegral (chartCurvatureKernels L n ρ J s τ j) (chartCurvatureMatrices r J j)
         (chartCurvatureVelocity b v r L n CG ηstar J hη hlam j) (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i) -
        cutPairIntegral (chartCurvatureKernels L n ρ J s τ j) (chartCurvatureMatrices r J j)
         (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i) (chartCurvatureVelocity b v r L n CG ηstar J hη hlam j)) := by
  unfold chartCurvatureBeta
  refine Finset.sum_congr rfl fun j _ => ?_
  let q : ℝ := Fin.lastCases (n^(9/8:ℝ)) (fun _ => n) j
  let K0 := shiftedScaledCurvatureKernel (chartWindowRadius L n ρ J) (J+1) j.val s τ 1
  let K := chartCurvatureKernels L n ρ J s τ j
  let M := chartCurvatureMatrices (G:=G) r J j
  let X := chartCurvatureColumns b v r L n CG ηstar J hη hlam j i
  let Y := chartCurvatureVelocity b v r L n CG ηstar J hη hlam j
  have hK : K = fun t u => q*K0 t u := by
    dsimp only [K,K0,q]
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [chartCurvatureKernels]
  obtain ⟨B,hB,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ s τ hτ j
  have hM : ∀ g h, |M g h|≤1 := chartCurvatureMatrices_abs_le_one r J j
  have hX : Continuous X := chartCurvatureColumns_continuous b v r L n CG ηstar hL hn J hη hlam j i
  have hY : Continuous Y := chartCurvatureVelocity_continuous b v r L n CG ηstar hL hn J hη hlam j
  change q*curvatureBetaPair K0 M X Y = cutPairIntegral K M Y X - cutPairIntegral K M X Y
  rw [← curvatureBetaPair_scale,← hK]
  exact curvatureBetaPair_eq_cutPair K hKm M hM X Y hX hY (s-1) s (s-2) (s+1) hB hKb hKs

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem chartCurvatureVelocity_sum {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (j : Fin (J+1)) (t : ℝ) :
    chartCurvatureVelocity b v r L n CG ηstar J hη hlam j t =
      -∑ i : Fin d, chartCurvatureColumns b v r L n CG ηstar J hη hlam j i t := by
  funext g
  have h : (cutMotion : Fin d → ℝ) = -∑ i : Fin d, cutBasis i := by
    funext i
    simp [cutMotion,cutBasis,Pi.single_apply,Finset.sum_apply]
  rw [chartCurvatureVelocity_jointDerivative b v r L n CG ηstar hL hn J hη hlam j g t]
  unfold jointCutDerivative
  have he : ((cutMotion : Fin d → ℝ), (0:ℝ)) = -∑ i : Fin d, (cutBasis i,(0:ℝ)) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,h]
  rw [he,map_neg,map_sum]
  simp only [Pi.neg_apply,Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (chartCurvatureColumns_jointDerivative b v r L n CG ηstar hL hn J hη hlam j i t g).symm

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem compactCutPairIntegral_linear (K : ℝ → ℝ → ℝ) (hKm : Measurable (Function.uncurry K))
    (M : G → G → ℝ) (hM : ∀ g h, |M g h| ≤ 1) {A : Type*} [Fintype A]
    (X : A → ℝ → G → ℝ) (Y : ℝ → G → ℝ) (hX : ∀ a, Continuous (X a)) (hY : Continuous Y)
    (a b c d : ℝ) {B : ℝ} (hB : 0≤B) (hKb : ∀ t u, |K t u| ≤ B)
    (hKs : ∀ t u, t∉Icc a b ∨ u∉Icc c d → K t u=0) :
    cutPairIntegral K M (fun t g => -∑ i, X i t g) Y = -∑ i,cutPairIntegral K M (X i) Y := by
  let S := Icc a b ×ˢ Icc c d
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSμ : (volume.prod volume : Measure (ℝ×ℝ)) S ≠ ⊤ := by unfold S; rw [Measure.prod_prod]; simp only [Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hzero (z : ℝ×ℝ) (hz : z∉S) : K z.1 z.2=0 := by
    apply hKs
    by_cases ht : z.1∈Icc a b
    · exact Or.inr (fun hu => hz ⟨ht,hu⟩)
    · exact Or.inl ht
  have hc : Continuous (fun t g => -∑ i, X i t g) := by
    apply continuous_pi
    intro g
    exact (continuous_finsetSum _ fun i _ => (continuous_apply g).comp (hX i)).neg
  have he (i : A) : cutPairIntegral K M (X i) Y = ∫ z : ℝ×ℝ, K z.1 z.2 * curvaturePairing M (X i z.1) (Y z.2) ∂(volume.prod volume) :=
    cutPairIntegral_joint K hKm M hM (X i) Y (hX i) hY a b c d hB hKb hKs
  have hi (i : A) : Integrable (fun z : ℝ×ℝ => K z.1 z.2 * curvaturePairing M (X i z.1) (Y z.2)) (volume.prod volume) := by
    have hcont : Continuous (fun z : ℝ×ℝ => curvaturePairing M (X i z.1) (Y z.2)) := by
      unfold curvaturePairing
      refine continuous_finsetSum _ (fun g _ => continuous_finsetSum _ (fun h _ => ?_))
      exact (((continuous_apply g).comp ((hX i).comp continuous_fst)).mul continuous_const).mul ((continuous_apply h).comp (hY.comp continuous_snd))
    exact compactWeightedProduct_integrable (Function.uncurry K) hKm hS hSm hSμ hzero hB (fun z => hKb z.1 z.2) _ hcont
  rw [cutPairIntegral_joint K hKm M hM _ Y hc hY a b c d hB hKb hKs]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun i _ => hi i),← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  unfold curvaturePairing
  let f (g h : G) (i : A) := K z.1 z.2*(X i z.1 g*M g h*Y z.2 h)
  calc _ = -∑ g,∑ h,∑ i,f g h i := by
          simp [f,Finset.sum_mul,Finset.mul_sum,neg_mul,mul_neg,Finset.sum_neg_distrib]
    _ = -∑ g,∑ i,∑ h,f g h i := by
          congr 1
          exact Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = -∑ i,∑ g,∑ h,f g h i := by rw [Finset.sum_comm]
    _ = _ := by simp [f,Finset.mul_sum]


omit [DecidableEq G] [PseudoMetricSpace G] in
theorem compactCutPairIntegral_linear_right (K : ℝ → ℝ → ℝ) (hKm : Measurable (Function.uncurry K))
    (M : G → G → ℝ) (hM : ∀ g h, |M g h| ≤ 1) {A : Type*} [Fintype A]
    (X : A → ℝ → G → ℝ) (Y : ℝ → G → ℝ) (hX : ∀ a, Continuous (X a)) (hY : Continuous Y)
    (a b c d : ℝ) {B : ℝ} (hB : 0≤B) (hKb : ∀ t u, |K t u| ≤ B)
    (hKs : ∀ t u, t∉Icc a b ∨ u∉Icc c d → K t u=0) :
    cutPairIntegral K M Y (fun t g => -∑ i, X i t g) = -∑ i,cutPairIntegral K M Y (X i) := by
  rw [cutPairIntegral_swap K M _ Y]
  rw [compactCutPairIntegral_linear (fun t u => K u t) (hKm.comp measurable_swap) (fun g h => M h g)
    (fun g h => hM h g) X Y hX hY c d a b hB (fun t u=>hKb u t) (fun t u hz=>hKs u t (Or.comm.mp hz))]
  simp_rw [← cutPairIntegral_swap K M]

theorem chartCurvatureBeta_sum_entry {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n ρ CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (hρ : 0 < ρ) (hρ' : ρ≤1/32)
    (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (s τ : ℝ) (hτ : |τ| ≤ 1) (l : Fin d) :
    chartCurvatureBeta b v r L n ρ CG ηstar J hη hlam s τ l =
      -∑ i : Fin d, ∑ j : Fin (J+1), (cutPairIntegral (chartCurvatureKernels L n ρ J s τ j) (chartCurvatureMatrices r J j)
         (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i) (chartCurvatureColumns b v r L n CG ηstar J hη hlam j l) -
        cutPairIntegral (chartCurvatureKernels L n ρ J s τ j) (chartCurvatureMatrices r J j)
         (chartCurvatureColumns b v r L n CG ηstar J hη hlam j l) (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i)) := by
  rw [chartCurvatureBeta_entry b v r L n ρ CG ηstar hL hn hρ hρ' J hJ hη hlam s τ hτ l,Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let K := chartCurvatureKernels L n ρ J s τ j
  let M := chartCurvatureMatrices (G:=G) r J j
  let X := chartCurvatureColumns b v r L n CG ηstar J hη hlam j
  have hY : chartCurvatureVelocity b v r L n CG ηstar J hη hlam j = fun t g => -∑ i,X i t g := by
    funext t g
    rw [chartCurvatureVelocity_sum b v r L n CG ηstar hL hn J hη hlam j t]
    simp [X,Finset.sum_apply]
  have hX (a : Fin d) : Continuous (X a) := chartCurvatureColumns_continuous b v r L n CG ηstar hL hn J hη hlam j a
  have hM : ∀ g h, |M g h|≤1 := chartCurvatureMatrices_abs_le_one r J j
  obtain ⟨B,hB,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ s τ hτ j
  rw [hY,compactCutPairIntegral_linear K hKm M hM X (X l) hX (hX l) (s-1) s (s-2) (s+1) hB hKb hKs,
    compactCutPairIntegral_linear_right K hKm M hM X (X l) hX (hX l) (s-1) s (s-2) (s+1) hB hKb hKs,Finset.sum_sub_distrib]
  ring

end
end Novikov
