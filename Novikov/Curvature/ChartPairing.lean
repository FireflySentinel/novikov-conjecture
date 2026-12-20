module

public import Novikov.Curvature
public import Novikov.Curvature.ParametricPairing
public import Novikov.Curvature.ParametricSmooth

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Matrix

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

omit [PseudoMetricSpace G] in
theorem smoothedProbability_smooth_joint {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (b : Fin (d+1) → G) : ContDiff ℝ ∞ (fun z : (Fin d → ℝ)×ℝ => smoothedProbability F b z.1 z.2) := by
  apply contDiff_pi.mpr
  intro g
  unfold smoothedProbability
  refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
  have hi : ContDiff ℝ ∞ (fun z : (Fin d → ℝ)×ℝ => z.1 i) := contDiff_pi.mp contDiff_fst i
  exact contDiff_const.mul (hF.comp (contDiff_snd.sub hi))

def chartCurvatureFields {d : ℕ} (b : Fin (d+1) → G)
    (r L n CG ηstar : ℝ) (J : ℕ) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) : Fin (J+1) → G → ((Fin d → ℝ)×ℝ) → ℝ :=
  Fin.lastCases (fun g z => terminalVector r (smoothedProbability (Cdf.cdf (dyadicRadius L n) J) b z.1 z.2) g)
    (fun j g z => chartScoreField (Cdf.cdf (dyadicRadius L n) j.val) b z.1 r _ _ (hη j.val) (hlam j.val).le z.2 g)

theorem chartCurvatureFields_smooth {d : ℕ} (b : Fin (d+1) → G)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (j : Fin (J+1)) (g : G) :
    ContDiff ℝ ∞ (chartCurvatureFields b r L n CG ηstar J hη hlam j g) := by
  have hd (j : ℕ) : 0 < dyadicRadius L n j := by unfold dyadicRadius; positivity
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [chartCurvatureFields,Fin.lastCases_last]
    exact (contDiff_pi.mp ((terminalVector_smooth r).comp
      (smoothedProbability_smooth_joint _ (Cdf.cdf_smooth hd J) b)) g)
  · simp only [chartCurvatureFields,Fin.lastCases_castSucc]
    have hS : ContDiff ℝ ∞ (scorePair r _ _ (hη k.val) (hlam k.val).le : (G → ℝ) → ((G → ℝ) × (G → ℝ))) :=
      scoreSolutionMap_smooth (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r) (hη _) (hlam _).le
    exact contDiff_pi.mp (hS.fst.comp (smoothedProbability_smooth_joint _ (Cdf.cdf_smooth hd k.val) b)) g

def cutBasis {d : ℕ} (i : Fin d) : Fin d → ℝ := Pi.single i 1

theorem cutUpdate_deriv_eq {d : ℕ} (f : ((Fin d → ℝ)×ℝ) → ℝ) (hf : Differentiable ℝ f)
    (v : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    deriv (fun s => f (Function.update v i s,t)) (v i) = jointCutDerivative f v t (cutBasis i) := by
  have he : (fun s : ℝ => Function.update v i s) = fun s => v+(s-v i)•cutBasis i := by
    funext s a
    by_cases h : a=i
    · subst a; simp [cutBasis,Pi.single_eq_same]
    · simp [Function.update_of_ne h,cutBasis,Pi.single_eq_of_ne h]
  have hd : HasDerivAt (fun s : ℝ => Function.update v i s) (cutBasis i) (v i) := by
    rw [he]
    have h := (hasDerivAt_const (v i) v).add (((hasDerivAt_id (v i)).sub_const (v i)).smul_const (cutBasis i))
    have hh : ((fun _ : ℝ => v) + fun y => (id y-v i)•cutBasis i) = fun s => v+(s-v i)•cutBasis i := by funext s; rfl
    rw [hh] at h
    simpa only [one_smul,zero_add] using h
  have hd' : HasDerivAt (fun s => (Function.update v i s,t)) (cutBasis i,0) (v i) := by
    simpa using hd.prodMk (hasDerivAt_const (v i) t)
  have h := ((hf (v,t)).hasFDerivAt).comp_hasDerivAt_of_eq (v i) hd' (by simp)
  exact h.deriv

theorem chartCurvatureColumns_jointDerivative {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (j : Fin (J+1)) (i : Fin d) (t : ℝ) (g : G) :
    chartCurvatureColumns b v r L n CG ηstar J hη hlam j i t g =
      jointCutDerivative (chartCurvatureFields b r L n CG ηstar J hη hlam j g) v t (cutBasis i) := by
  have hd (j : ℕ) : 0 < dyadicRadius L n j := by unfold dyadicRadius; positivity
  have hF := chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j g
  rw [← cutUpdate_deriv_eq _ (hF.differentiable (by simp))]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [chartCurvatureColumns,chartCurvatureFields,Fin.lastCases_last,terminalChartColumn]
    let F := Cdf.cdf (dyadicRadius L n) J
    have hμ : HasDerivAt (fun z => smoothedProbability F b (Function.update v i z) t)
        (scoreJumpVector (b i.castSucc) (b i.succ) (deriv F (t-v i))) (v i) :=
      hasDerivAt_pi.mpr fun g => smoothedProbability_jump F (deriv F) b v t g i (((Cdf.cdf_smooth hd J).differentiable (by simp)) _).hasDerivAt
    have hh := terminalVector_hasDerivAt r _ hμ
    rw [hh.deriv]
    exact (hasDerivAt_pi.mp hh g).deriv.symm
  · simp only [chartCurvatureColumns,chartCurvatureFields,Fin.lastCases_castSucc,chartScoreColumn]
    have hh := chartScoreField_jump (Cdf.cdf (dyadicRadius L n) k.val) (deriv (Cdf.cdf (dyadicRadius L n) k.val)) b v r (ηstar/(2+(k.val:ℝ))^2) (scoreLambda CG r (ηstar/(2+(k.val:ℝ))^2)) (hη k.val) (hlam k.val).le t i
      (((Cdf.cdf_smooth hd k.val).differentiable (by simp)) _).hasDerivAt
    rw [hh.deriv]
    exact (hasDerivAt_pi.mp hh g).deriv.symm

theorem dyadicRadius_mono {L n : ℝ} (hL : 0 < L) (hn : 0 < n) : Monotone (dyadicRadius L n) := by
  intro a b hab
  unfold dyadicRadius
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) hL.le) hn.le

def chartKernelBound (n ρ : ℝ) (J : ℕ) (j : Fin (J+1)) : ℝ :=
  Fin.lastCases (n^(9/8:ℝ)) (fun _=>n) j * (ρ*Cdf.bumpSquareMass)⁻¹

theorem chartCurvatureKernel_supportBound_fixed {L n ρ : ℝ} (hL : 0 < L) (hn : 0 < n)
    (hρ : 0 < ρ) (hρ' : ρ≤1/32) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (s τ : ℝ) (hτ : |τ| ≤ 1) (j : Fin (J+1)) :
    let K := chartCurvatureKernels L n ρ J s τ j
    let B := chartKernelBound n ρ J j; 0≤B ∧ Measurable (Function.uncurry K) ∧ (∀ t u, |K t u| ≤ B) ∧
      ∀ t u, t∉Icc (s-1) s ∨ u∉Icc (s-2) (s+1) → K t u=0 := by
  let Δ := chartWindowRadius L n ρ J
  let A := (ρ*Cdf.bumpSquareMass)⁻¹
  let K0 := shiftedScaledCurvatureKernel Δ (J+1) j.val s τ 1
  let W : ℝ := Fin.lastCases (n^(9/8:ℝ)) (fun _ => n) j
  have hW : 0≤W := by
    dsimp only [W]
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [hn.le,Real.rpow_nonneg hn.le]
  have hA : 0≤A := inv_nonneg.mpr (mul_nonneg hρ.le Cdf.bumpSquareMass_pos.le)
  have he : (chartCurvatureKernels L n ρ J s τ j) = fun t u => W*K0 t u := by
    dsimp only [W,K0]
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [chartCurvatureKernels,Δ]
  have hΔ (j : ℕ) : 0 < Δ j := chartWindowRadius_pos hL hn hρ J j
  have hΔlast : Δ (J+1)=ρ := by simp [Δ,chartWindowRadius]
  have hΔsmall : Δ (j.val+1)≤1/32 := by
    by_cases hj : j.val+1≤J
    · simp only [Δ,chartWindowRadius,ite_eq_left hj]
      exact (dyadicRadius_mono hL hn hj).trans hJ
    · simp only [Δ,chartWindowRadius,ite_eq_right hj]
      exact hρ'
  have hKb (t u : ℝ) : |K0 t u| ≤ A := by
    have h := shiftedCurvatureKernel_bound hΔ j.isLt s τ hτ t u
    rwa [hΔlast] at h
  have hKt (t u : ℝ) (ht : t∉Icc (s-1) s) : K0 t u=0 := by
    have h : (1/2:ℝ) < |t-s-(-1/2)| := by
      by_contra! hh
      have hh' := abs_le.mp hh
      exact ht ⟨by linarith [hh'.1],by linarith [hh'.2]⟩
    have hw := chartWindowRadius_window hL hn hρ hρ' J hJ j.val (by omega : j.val≤J)
    simp [K0,shiftedScaledCurvatureKernel,curvatureTimeKernel_window_support hΔ _ _ (hw.trans_lt h)]
  have hKs (t u : ℝ) (hz : t∉Icc (s-1) s ∨ u∉Icc (s-2) (s+1)) : K0 t u=0 := by
    by_cases ht : t∈Icc (s-1) s
    · have hu := hz.resolve_left (not_not_intro ht)
      have h : 2*Δ (j.val+1) < |u-t| := by
        by_contra! hh
        have hh' := abs_le.mp hh
        exact hu ⟨by linarith [ht.1,hh'.1],by linarith [ht.2,hh'.2]⟩
      exact shiftedCurvatureKernel_support hΔ _ _ _ _ _ _ h
    · exact hKt t u ht
  have hm : Measurable (Function.uncurry K0) := by
    unfold K0 shiftedScaledCurvatureKernel Function.uncurry
    have h : Measurable (fun z : ℝ×ℝ => curvatureTimeKernel Δ (J+1) j.val (z.1-s) (z.2-s)) :=
      (curvatureTimeKernel_measurable hΔ (J+1) j.val).comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
    exact (measurable_const.mul h).div_const 1
  refine ⟨mul_nonneg hW hA,?_,?_,?_⟩
  · rw [he]
    exact measurable_const.mul hm
  · intro t u; rw [he,abs_mul,abs_of_nonneg hW]; exact mul_le_mul_of_nonneg_left (hKb _ _) hW
  · intro t u h; rw [he]; change W*K0 t u=0; rw [hKs _ _ h,mul_zero]

theorem chartCurvatureKernel_supportBound {L n ρ : ℝ} (hL : 0 < L) (hn : 0 < n)
    (hρ : 0 < ρ) (hρ' : ρ≤1/32) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (s τ : ℝ) (hτ : |τ| ≤ 1) (j : Fin (J+1)) :
    let K := chartCurvatureKernels L n ρ J s τ j
    ∃ B : ℝ, 0≤B ∧ Measurable (Function.uncurry K) ∧ (∀ t u, |K t u| ≤ B) ∧
      ∀ t u, t∉Icc (s-1) s ∨ u∉Icc (s-2) (s+1) → K t u=0 := by
  exact ⟨chartKernelBound n ρ J j,chartCurvatureKernel_supportBound_fixed hL hn hρ hρ' J hJ s τ hτ j⟩


theorem chartCurvatureKernels_interior_support {L n ρ : ℝ} (hL : 0 < L) (hn : 0 < n)
    (hρ : 0 < ρ) (hρ' : ρ≤1/32) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (s τ t u : ℝ) (ht : t∉Icc (s-3/4) (s-1/4) ∨ u∉Icc (s-3/4) (s-1/4)) (j : Fin (J+1)) :
    chartCurvatureKernels L n ρ J s τ j t u=0 := by
  let Δ := chartWindowRadius L n ρ J
  have hΔ (k : ℕ) : 0 < Δ k := chartWindowRadius_pos hL hn hρ J k
  have hzero (k : ℕ) (hk : k≤J) : curvatureTimeKernel Δ (J+1) k (t-s) (u-s)=0 := by
    have hw := chartWindowRadius_window_small hL hn hρ hρ' J hJ k hk
    have hΔsmall : Δ (k+1) ≤ 1/32 := by
      by_cases h : k+1≤J
      · simp only [Δ,chartWindowRadius,ite_eq_left h]
        exact (dyadicRadius_mono hL hn h).trans hJ
      · simp only [Δ,chartWindowRadius,ite_eq_right h]
        exact hρ'
    by_cases ht' : t ∈ Icc (s-5/8) (s-3/8)
    · have hu : u∉Icc (s-3/4) (s-1/4) := ht.resolve_left (not_not_intro ⟨by linarith [ht'.1],by linarith [ht'.2]⟩)
      have hh : 2*Δ (k+1) < |u-t| := by
        by_contra! hh
        have hab := abs_le.mp hh
        exact hu ⟨by linarith [ht'.1,hab.1],by linarith [ht'.2,hab.2]⟩
      exact curvatureTimeKernel_support hΔ _ _ (by simpa only [show u-s-(t-s)=u-t by ring] using hh)
    · have hh : (1/8:ℝ) < |t-s-(-1/2)| := by
        by_contra! hh
        have hab := abs_le.mp hh
        exact ht' ⟨by linarith [hab.1],by linarith [hab.2]⟩
      exact curvatureTimeKernel_window_support hΔ _ _ (hw.trans_lt hh)
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [chartCurvatureKernels,shiftedScaledCurvatureKernel,show curvatureTimeKernel (chartWindowRadius L n ρ J) (J+1) J (t-s) (u-s)=0 from hzero J le_rfl]
  · simp [chartCurvatureKernels,shiftedScaledCurvatureKernel,show curvatureTimeKernel (chartWindowRadius L n ρ J) (J+1) k.val (t-s) (u-s)=0 from hzero k.val k.isLt.le]

def chartThetaCoefficient {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n ρ CG ηstar : ℝ) (J : ℕ) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (s τ : ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin (J+1), jointTheta (volume.prod volume) (Function.uncurry (chartCurvatureKernels L n ρ J s τ j))
      (chartCurvatureMatrices r J j) (chartCurvatureFields b r L n CG ηstar J hη hlam j) v (cutBasis i)

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem jointThetaIntegrand_smooth_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : G → G → ℝ) (Y : G → E×ℝ → ℝ) (hY : ∀ g, ContDiff ℝ ∞ (Y g)) (v : E) :
    ContDiff ℝ ∞ (jointThetaIntegrand M Y v) := by
  apply ContDiff.sum
  intro g _
  apply ContDiff.sum
  intro h _
  exact contDiff_const.mul (((((hY g).fderiv_right (m:=∞) (by simp)).comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply contDiff_const).mul
    ((hY h).comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))

theorem chartThetaCoefficient_smooth {d : ℕ} (b : Fin (d+1) → G)
    (r L n ρ CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (hρ : 0 < ρ) (hρ' : ρ≤1/32)
    (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (s τ : ℝ) (hτ : |τ| ≤ 1) (i : Fin d) :
    ContDiff ℝ ∞ (fun v : Fin d → ℝ => chartThetaCoefficient b v r L n ρ CG ηstar J hη hlam s τ i) := by
  unfold chartThetaCoefficient
  apply ContDiff.sum
  intro j _
  obtain ⟨B,hB,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ s τ hτ j
  let K := Function.uncurry (chartCurvatureKernels L n ρ J s τ j)
  let S := Icc (s-1) s ×ˢ Icc (s-2) (s+1)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSμ : (volume.prod volume : Measure (ℝ×ℝ)) S ≠ ⊤ := by unfold S; rw [Measure.prod_prod]; simp only [Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hS0 (z : ℝ×ℝ) (hz : z∉S) : K z=0 := by
    apply hKs
    by_cases ht : z.1∈Icc (s-1) s
    · exact Or.inr (fun hu => hz ⟨ht,hu⟩)
    · exact Or.inl ht
  have hF := jointThetaIntegrand_smooth_top (chartCurvatureMatrices (G:=G) r J j)
    (chartCurvatureFields b r L n CG ηstar J hη hlam j) (chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j) (cutBasis i)
  exact (compactWeightedIntegral_smooth K hKm hS hSm hSμ hS0 hB (fun z => hKb z.1 z.2) _ hF).neg

variable [MeasurableSpace G] [MeasurableSingletonClass G]

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem cutPairIntegral_joint (K : ℝ → ℝ → ℝ) (hKm : Measurable (Function.uncurry K))
    (M : G → G → ℝ) (hM : ∀ g h, |M g h| ≤ 1) (X Y : ℝ → G → ℝ) (hX : Continuous X) (hY : Continuous Y)
    (a b c d : ℝ) {B : ℝ} (hB : 0 ≤ B) (hKb : ∀ t u, |K t u| ≤ B)
    (hKs : ∀ t u, t∉Icc a b ∨ u∉Icc c d → K t u=0) :
    cutPairIntegral K M X Y = ∫ z : ℝ×ℝ, K z.1 z.2 * curvaturePairing M (X z.1) (Y z.2) ∂(volume.prod volume) := by
  rw [cutPairIntegral_iterated K hKm M hM X Y hX hY a b c d hB hKb hKs]
  let S := Icc a b ×ˢ Icc c d
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSμ : (volume.prod volume : Measure (ℝ×ℝ)) S ≠ ⊤ := by unfold S; rw [Measure.prod_prod]; simp only [Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hzero (z : ℝ×ℝ) (hz : z∉S) : K z.1 z.2=0 := by
    apply hKs
    by_cases ht : z.1∈Icc a b
    · exact Or.inr (fun hu => hz ⟨ht,hu⟩)
    · exact Or.inl ht
  have hc : Continuous (fun z : ℝ×ℝ => curvaturePairing M (X z.1) (Y z.2)) := by
    unfold curvaturePairing
    refine continuous_finsetSum _ (fun g _ => continuous_finsetSum _ (fun h _ => ?_))
    exact (((continuous_apply g).comp (hX.comp continuous_fst)).mul continuous_const).mul ((continuous_apply h).comp (hY.comp continuous_snd))
  have h := compactWeightedProduct_integrable (Function.uncurry K) hKm hS hSm hSμ hzero hB (fun z => hKb z.1 z.2) _ hc
  unfold curvatureKernelIntegral
  exact (integral_prod _ h).symm

theorem chartThetaCoefficient_exterior {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n ρ CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (hρ : 0 < ρ) (hρ' : ρ≤1/32)
    (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (s τ : ℝ) (hτ : |τ| ≤ 1) (i l : Fin d) :
    deriv (fun q : ℝ => chartThetaCoefficient b (v+q•cutBasis i) r L n ρ CG ηstar J hη hlam s τ l) 0 -
      deriv (fun q : ℝ => chartThetaCoefficient b (v+q•cutBasis l) r L n ρ CG ηstar J hη hlam s τ i) 0 =
      ∑ j : Fin (J+1), (cutPairIntegral (chartCurvatureKernels L n ρ J s τ j) (chartCurvatureMatrices r J j)
        (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i) (chartCurvatureColumns b v r L n CG ηstar J hη hlam j l) -
        cutPairIntegral (chartCurvatureKernels L n ρ J s τ j) (chartCurvatureMatrices r J j)
        (chartCurvatureColumns b v r L n CG ηstar J hη hlam j l) (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i)) := by
  let K := chartCurvatureKernels L n ρ J s τ
  let M := chartCurvatureMatrices (G:=G) r J
  let Y := chartCurvatureFields b r L n CG ηstar J hη hlam
  let X := chartCurvatureColumns b v r L n CG ηstar J hη hlam
  let S := Icc (s-1) s ×ˢ Icc (s-2) (s+1)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSμ : (volume.prod volume : Measure (ℝ×ℝ)) S ≠ ⊤ := by unfold S; rw [Measure.prod_prod]; simp only [Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hdata (j : Fin (J+1)) := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ s τ hτ j
  have hS0 (j : Fin (J+1)) : ∀ z∉S, Function.uncurry (K j) z=0 := by
    intro z hz
    obtain ⟨B,hB,hKm,hKb,hKs⟩ := hdata j
    apply hKs
    by_cases ht : z.1∈Icc (s-1) s
    · exact Or.inr (fun hu => hz ⟨ht,hu⟩)
    · exact Or.inl ht
  have hY (j g) : ContDiff ℝ 2 (Y j g) := (chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j g).of_le (by simp)
  have hj (a p : Fin d) (j : Fin (J+1)) : DifferentiableAt ℝ (fun q : ℝ => jointTheta (volume.prod volume)
      (Function.uncurry (K j)) (M j) (Y j) (v+q•cutBasis a) (cutBasis p)) 0 := by
    obtain ⟨B,hB,hKm,hKb,hKs⟩ := hdata j
    exact (jointTheta_line_derivative (volume.prod volume) (Function.uncurry (K j)) hKm hS hSm hSμ (hS0 j) hB
      (fun z => hKb z.1 z.2) (M j) (Y j) (hY j) v (cutBasis a) (cutBasis p)).differentiableAt
  unfold chartThetaCoefficient
  rw [deriv_fun_sum (fun j _ => hj i l j),deriv_fun_sum (fun j _ => hj l i j),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨B,hB,hKm,hKb,hKs⟩ := hdata j
  have hm (g h : G) : |M j g h| ≤ 1 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [M,chartCurvatureMatrices]
      split_ifs <;> norm_num
    · simp [M,chartCurvatureMatrices,show k.val<J from k.isLt,abs_of_nonneg (scoreMatrix_nonneg _ _ _),scoreMatrix_le_one]
  have hX (i : Fin d) : Continuous (X j i) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [X,chartCurvatureColumns,Fin.lastCases_last]
      exact terminalChartColumn_continuous _ ((Cdf.cdf_smooth (fun k => by unfold dyadicRadius; positivity) J).of_le (by simp)) b v r i
    · simp only [X,chartCurvatureColumns,Fin.lastCases_castSucc]
      exact chartScoreColumn_continuous _ ((Cdf.cdf_smooth (fun k => by unfold dyadicRadius; positivity) k.val).of_le (by simp)) b v r _ _ (hη _) (hlam _).le i
  have hder (a : Fin d) (t : ℝ) (g : G) : jointCutDerivative (Y j g) v t (cutBasis a) = X j a t g :=
    (chartCurvatureColumns_jointDerivative b v r L n CG ηstar hL hn J hη hlam j a t g).symm
  have h := jointTheta_exteriorDerivative (volume.prod volume) (Function.uncurry (K j)) hKm hS hSm hSμ (hS0 j) hB
    (fun z => hKb z.1 z.2) (M j) (Y j) (hY j) v (cutBasis i) (cutBasis l)
  change deriv (fun q : ℝ => jointTheta _ _ _ _ (v+q•cutBasis i) (cutBasis l)) 0 -
    deriv (fun q : ℝ => jointTheta _ _ _ _ (v+q•cutBasis l) (cutBasis i)) 0 = _
  rw [h]
  simp_rw [hder]
  rw [cutPairIntegral_joint (K j) hKm (M j) hm (X j i) (X j l) (hX i) (hX l) _ _ _ _ hB hKb hKs,
    cutPairIntegral_joint (K j) hKm (M j) hm (X j l) (X j i) (hX l) (hX i) _ _ _ _ hB hKb hKs]
  have hi (p q : Fin d) : Integrable (fun z : ℝ×ℝ => K j z.1 z.2 * curvaturePairing (M j) (X j p z.1) (X j q z.2)) (volume.prod volume) := by
    have hc : Continuous (fun z : ℝ×ℝ => curvaturePairing (M j) (X j p z.1) (X j q z.2)) := by
      unfold curvaturePairing
      refine continuous_finsetSum _ (fun g _ => continuous_finsetSum _ (fun h _ => ?_))
      exact (((continuous_apply g).comp ((hX p).comp continuous_fst)).mul continuous_const).mul ((continuous_apply h).comp ((hX q).comp continuous_snd))
    exact compactWeightedProduct_integrable (Function.uncurry (K j)) hKm hS hSm hSμ (hS0 j) hB (fun z => hKb z.1 z.2) _ hc
  rw [← integral_sub (hi i l) (hi l i)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp [Function.uncurry]
  unfold curvaturePairing
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun h _ => by ring

end
end Novikov
