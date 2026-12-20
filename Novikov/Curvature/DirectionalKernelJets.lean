module

public import Novikov.Curvature.IntegralJets
public import Novikov.Curvature.FieldDirectionalJets
public import Novikov.Curvature.ConnectionContinuity

@[expose] public section

open Finset Set Filter MeasureTheory
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directionalJets_sum {ι : Type*} (l : List E) (s : Finset ι) (f : ι→E→ℝ) (hf : ∀ i∈s,ContDiff ℝ ∞ (f i)) (x : E) :
    directionalJets l (fun x=>∑ i∈s,f i x) x = ∑ i∈s,directionalJets l (f i) x := by
  rw [directionalJets_eq_iterated _ _ (ContDiff.sum hf),iteratedFDeriv_fun_sum_apply (fun i hi=>((hf i hi).of_le (by simp)).contDiffAt),_root_.sum_apply]
  exact Finset.sum_congr rfl fun i hi => (directionalJets_eq_iterated l (f i) (hf i hi) x).symm

theorem directionalJets_const_mul (l : List E) (a : ℝ) (f : E→ℝ) (hf : ContDiff ℝ ∞ f) (x : E) :
    directionalJets l (fun x=>a*f x) x = a*directionalJets l f x := by
  rw [directionalJets_eq_iterated _ _ (contDiff_const.mul hf),directionalJets_eq_iterated _ _ hf]
  have h := iteratedFDeriv_const_smul_apply' (a:=a) ((hf.of_le (by simp)).contDiffAt : ContDiffAt ℝ l.length f x)
  change iteratedFDeriv ℝ l.length (fun x=>a*f x) x = a•iteratedFDeriv ℝ l.length f x at h
  rw [h,smul_apply,smul_eq_mul]

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

def optionalFieldDerivative {d : ℕ} (Y : ((Fin d→ℝ)×ℝ)→G→ℝ) (a : Option (Fin d→ℝ)) (t : ℝ) (v : Fin d→ℝ) : G→ℝ :=
  match a with
  | none => Y (v,t)
  | some u => fderiv ℝ Y (v,t) (u,0)

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem optionalFieldDerivative_eq {d : ℕ} (Y : ((Fin d→ℝ)×ℝ)→G→ℝ) (hY : ContDiff ℝ ∞ Y) (a : Fin d→ℝ) (t : ℝ) :
    optionalFieldDerivative Y (some a) t = directionalDerivative a (fun v=>Y (v,t)) := by
  funext v
  have h := ((hY.differentiable (by simp)) (v,t)).hasFDerivAt.comp v (hasFDerivAt_prodMk_left (𝕜:=ℝ) v t)
  exact (congrArg (fun L : (Fin d→ℝ)→L[ℝ](G→ℝ)=>L a) h.fderiv).symm

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem optionalFieldDerivative_smooth {d : ℕ} (Y : ((Fin d→ℝ)×ℝ)→G→ℝ) (hY : ContDiff ℝ ∞ Y) (a : Option (Fin d→ℝ)) :
    ContDiff ℝ ∞ (fun z : (Fin d→ℝ)×ℝ => optionalFieldDerivative Y a z.2 z.1) := by
  cases a with
  | none => exact hY
  | some a => exact (hY.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

def chartDirectionalPairIntegral {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n ρ CG ηstar : ℝ) (J : ℕ) (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) (τ : ℝ) (a b' : Option (Fin d→ℝ)) : ℝ :=
  ∑ j : Fin (J+1), ∫ z : ℝ×ℝ, chartCurvatureKernels L n ρ J 0 τ j z.1 z.2 *
    curvaturePairing (chartCurvatureMatrices r J j)
      (optionalFieldDerivative (fun x g=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x) a z.1 v)
      (optionalFieldDerivative (fun x g=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x) b' z.2 v) ∂(volume.prod volume)

def chartDirectionalPairJetBound (c r L n ρ ηstar : ℝ) (J N k : ℕ) : ℝ :=
  let D := chartDirectionalFieldJetBound c r L n ηstar J N (k+1)
  ∑ j : Fin (J+1), 3*chartKernelBound n ρ J j*(2^k*D^2)

theorem chartDirectionalPairIntegral_jet_fixed
    (c r L n ρ ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32)
    (hηs : 0<ηstar) (hηmax : ηstar≤1/1000) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda (scoreCG c) r (ηstar/(2+(j:ℝ))^2)) (N k : ℕ) :
    let C := chartDirectionalPairJetBound c r L n ρ ηstar J N k; 0≤C ∧ ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    (∀ i : G,∑ h,scoreMatrix r i h≤Real.exp (c*r)) →
    (∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) →
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ τ : ℝ, |τ|≤1 →
    ∀ (a b' : Option (Fin d→ℝ)), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) →
    (∀ x∈b',x∈Set.range (@chartMotionDirection d)) → ∀ (l : List (Fin d→ℝ)), l.length≤k →
    (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
    |directionalJets l (fun v=>chartDirectionalPairIntegral b v r L n ρ (scoreCG c) ηstar J hη hlam τ a b') v|≤C := by
  let D := chartDirectionalFieldJetBound c r L n ηstar J N (k+1)
  have hD : 0≤D := (chartCurvatureField_directionalJets_fixed.{0} c r L n ηstar hr hL hn hηs hηmax J hη hlam N (k+1)).1
  let B := chartKernelBound n ρ J
  have hK (j : Fin (J+1)) := chartCurvatureKernel_supportBound_fixed hL hn hρ hρ' J hJ 0 1 (by norm_num) j
  have hB (j : Fin (J+1)) := (hK j).1
  have hKm (j : Fin (J+1)) := (hK j).2.1
  have hKb (j : Fin (J+1)) := (hK j).2.2.1
  have hKs (j : Fin (J+1)) := (hK j).2.2.2
  refine ⟨Finset.sum_nonneg fun j _=>by have h:=hB j; positivity,?_⟩
  intro G _ _ _ hrow hball d b v hv τ hτ a b' ha hb l hl hdir
  let Y (j : Fin (J+1)) := fun x : (Fin d→ℝ)×ℝ => fun g : G=>chartCurvatureFields b r L n (scoreCG c) ηstar J hη hlam j g x
  have hY (j : Fin (J+1)) : ContDiff ℝ ∞ (Y j) := contDiff_pi.mpr fun g=>chartCurvatureFields_smooth b r L n (scoreCG c) ηstar hL hn J hη hlam j g
  let S := Icc (-1:ℝ) 0 ×ˢ Icc (-2:ℝ) 1
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSμ : (volume.prod volume : Measure (ℝ×ℝ)) S = ENNReal.ofReal 3 := by unfold S; rw [Measure.prod_prod]; norm_num [Real.volume_Icc]
  have hSfin : (volume.prod volume : Measure (ℝ×ℝ)) S≠⊤ := by rw [hSμ]; exact ENNReal.ofReal_ne_top
  let K (j : Fin (J+1)) (z : ℝ×ℝ) := chartCurvatureKernels L n ρ J 0 τ j z.1 z.2
  have hKτ (j : Fin (J+1)) (z : ℝ×ℝ) : K j z=τ*chartCurvatureKernels L n ρ J 0 1 j z.1 z.2 := chartCurvatureKernels_tau L n ρ J 0 τ j z.1 z.2
  have hKm' (j : Fin (J+1)) : Measurable (K j) := by
    rw [show K j = fun z=>τ*chartCurvatureKernels L n ρ J 0 1 j z.1 z.2 from funext (hKτ j)]
    exact measurable_const.mul (hKm j)
  have hKb' (j : Fin (J+1)) (z : ℝ×ℝ) : |K j z|≤B j := by
    rw [hKτ,abs_mul]
    exact (mul_le_mul hτ (hKb j z.1 z.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hKs' (j : Fin (J+1)) (z : ℝ×ℝ) (hz : z∉S) : K j z=0 := by
    have h : z.1∉Icc ((0:ℝ)-1) 0 ∨ z.2∉Icc ((0:ℝ)-2) (0+1) := by
      rw [zero_sub,zero_sub,zero_add,←not_and_or]; exact hz
    rw [hKτ,hKs j z.1 z.2 h,mul_zero]
  let M (j : Fin (J+1)) := chartCurvatureMatrices (G:=G) r J j
  have hM (j : Fin (J+1)) (g h : G) : |M j g h|≤1 := by
    dsimp only [M]
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp [chartCurvatureMatrices]; split_ifs <;> norm_num
    · simp [chartCurvatureMatrices,show k.val<J from k.isLt,abs_of_nonneg (scoreMatrix_nonneg _ _ _),scoreMatrix_le_one]
  let f (j : Fin (J+1)) (q : (Fin d→ℝ)×(ℝ×ℝ)) := curvaturePairing (M j)
    (optionalFieldDerivative (Y j) a q.2.1 q.1) (optionalFieldDerivative (Y j) b' q.2.2 q.1)
  have hf (j : Fin (J+1)) : ContDiff ℝ ∞ (f j) := curvaturePairing_smooth _ _ _
    ((optionalFieldDerivative_smooth (Y j) (hY j) a).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
    ((optionalFieldDerivative_smooth (Y j) (hY j) b').comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  let F (j : Fin (J+1)) (x : Fin d→ℝ) := ∫ z,K j z•f j (x,z) ∂(volume.prod volume)
  have hF (j : Fin (J+1)) : ContDiff ℝ ∞ (F j) := compactWeightedIntegral_smooth (K j) (hKm' j) hS hSm hSfin (hKs' j) (hB j) (hKb' j) (f j) (hf j)
  change |directionalJets l (fun x=>∑ j,F j x) v|≤_
  rw [directionalJets_sum l _ F (fun j _=>hF j)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _=>?_)
  rw [directionalJets_integral (K j) (hKm' j) hS hSm hSfin (hKs' j) (hB j) (hKb' j) l (f j) (hf j)]
  have hd (a : Option (Fin d→ℝ)) (ha : ∀ x∈a,x∈Set.range (@chartMotionDirection d)) (t : ℝ) (m : List (Fin d→ℝ)) (hm : m.length≤k) (hmotion : ∀ x∈m,x∈Set.range (@chartMotionDirection d)) :
      scoreMass (directionalJets m (optionalFieldDerivative (Y j) a t) v)≤D := by
    cases a with
    | none => exact (chartCurvatureField_directionalJets_fixed c r L n ηstar hr hL hn hηs hηmax J hη hlam N (k+1)).2 G hrow hball b v hv j t m (by omega) hmotion
    | some a =>
      rw [optionalFieldDerivative_eq (Y j) (hY j)]
      exact (chartCurvatureField_directionalJets_fixed c r L n ηstar hr hL hn hηs hηmax J hη hlam N (k+1)).2 G hrow hball b v hv j t (a::m) (by simp; omega) (fun x hx=>by
        rcases List.mem_cons.mp hx with h|h
        · subst x; exact ha a (by simp)
        · exact hmotion _ h)
  have hbound (z : ℝ×ℝ) : |directionalJets l (fun x=>f j (x,z)) v|≤2^k*D^2 := by
    have hsa : ContDiff ℝ ∞ (optionalFieldDerivative (Y j) a z.1) := (optionalFieldDerivative_smooth (Y j) (hY j) a).comp (contDiff_id.prodMk contDiff_const)
    have hsb : ContDiff ℝ ∞ (optionalFieldDerivative (Y j) b' z.2) := (optionalFieldDerivative_smooth (Y j) (hY j) b').comp (contDiff_id.prodMk contDiff_const)
    refine (directionalJets_curvaturePairing_bound (M j) (hM j) _ _ hsa hsb v _ l hdir D hD
      (fun m hm hdir=>hd a ha z.1 m (hm.trans hl) hdir) (fun m hm hdir=>hd b' hb z.2 m (hm.trans hl) hdir)).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hl) (sq_nonneg _)
  let U := B j*(2^k*D^2)
  have hU : 0≤U := by dsimp [U]; have h:=hB j; positivity
  have hi : Integrable (S.indicator (fun _ : ℝ×ℝ=>U)) (volume.prod volume) := (integrable_indicator_iff hSm).2 (integrableOn_const hSfin)
  have hpoint (z : ℝ×ℝ) : ‖K j z • directionalJets l (fun x=>f j (x,z)) v‖≤S.indicator (fun _ : ℝ×ℝ=>U) z := by
    rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases hz : z∈S
    · rw [indicator_of_mem hz]; exact mul_le_mul (hKb' j z) (hbound z) (abs_nonneg _) (hB j)
    · rw [hKs' j z hz,abs_zero,zero_mul,indicator_of_notMem hz]
  calc _ ≤ ∫ z, ‖K j z • directionalJets l (fun x=>f j (x,z)) v‖ ∂(volume.prod volume) := norm_integral_le_integral_norm _
    _ ≤ ∫ z,S.indicator (fun _ : ℝ×ℝ=>U) z ∂(volume.prod volume) := integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) hi (Eventually.of_forall hpoint)
    _ = _ := by rw [integral_indicator hSm,integral_const,measureReal_def,Measure.restrict_apply_univ,hSμ]; simp only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3),smul_eq_mul,U]; ring

theorem chartDirectionalPairIntegral_jet_uniform
    (c r L n ρ ηstar : ℝ) (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32)
    (hηs : 0<ηstar) (hηmax : ηstar≤1/1000) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda (scoreCG c) r (ηstar/(2+(j:ℝ))^2)) (N k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    (∀ i : G,∑ h,scoreMatrix r i h≤Real.exp (c*r)) →
    (∀ g : G,(Finset.univ.filter fun h : G => dist g h < 4*r).card≤N) →
    ∀ {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ), Monotone v → ∀ τ : ℝ, |τ|≤1 →
    ∀ (a b' : Option (Fin d→ℝ)), (∀ x∈a,x∈Set.range (@chartMotionDirection d)) →
    (∀ x∈b',x∈Set.range (@chartMotionDirection d)) → ∀ (l : List (Fin d→ℝ)), l.length≤k →
    (∀ x∈l,x∈Set.range (@chartMotionDirection d)) →
    |directionalJets l (fun v=>chartDirectionalPairIntegral b v r L n ρ (scoreCG c) ηstar J hη hlam τ a b') v|≤C := by
  exact ⟨chartDirectionalPairJetBound c r L n ρ ηstar J N k,chartDirectionalPairIntegral_jet_fixed c r L n ρ ηstar hr hL hn hρ hρ' hηs hηmax J hJ hη hlam N k⟩


theorem chartDirectionalPairIntegral_smooth {d : ℕ} (b : Fin (d+1)→G)
    (r L n ρ CG ηstar : ℝ) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hη : ∀ j : ℕ,0<ηstar/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0<scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (τ : ℝ) (hτ : |τ|≤1) (a b' : Option (Fin d→ℝ)) :
    ContDiff ℝ ∞ (fun v=>chartDirectionalPairIntegral b v r L n ρ CG ηstar J hη hlam τ a b') := by
  unfold chartDirectionalPairIntegral
  refine ContDiff.sum fun j _=>?_ 
  let K := Function.uncurry (chartCurvatureKernels L n ρ J 0 τ j)
  let S := Icc (-1:ℝ) 0 ×ˢ Icc (-2:ℝ) 1
  obtain ⟨B,hB,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ 0 τ hτ j
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSfin : (volume.prod volume : Measure (ℝ×ℝ)) S≠⊤ := by unfold S; rw [Measure.prod_prod]; simp only [Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hKs' (z : ℝ×ℝ) (hz : z∉S) : K z=0 := by
    have h : z.1∉Icc ((0:ℝ)-1) 0 ∨ z.2∉Icc ((0:ℝ)-2) (0+1) := by rw [zero_sub,zero_sub,zero_add,←not_and_or]; exact hz
    exact hKs z.1 z.2 h
  let Y := fun x : (Fin d→ℝ)×ℝ => fun g : G=>chartCurvatureFields b r L n CG ηstar J hη hlam j g x
  have hY : ContDiff ℝ ∞ Y := contDiff_pi.mpr fun g=>chartCurvatureFields_smooth b r L n CG ηstar hL hn J hη hlam j g
  let f (q : (Fin d→ℝ)×(ℝ×ℝ)) := curvaturePairing (chartCurvatureMatrices r J j)
    (optionalFieldDerivative Y a q.2.1 q.1) (optionalFieldDerivative Y b' q.2.2 q.1)
  have hf : ContDiff ℝ ∞ f := curvaturePairing_smooth _ _ _
    ((optionalFieldDerivative_smooth Y hY a).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
    ((optionalFieldDerivative_smooth Y hY b').comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
  exact compactWeightedIntegral_smooth K hKm hS hSm hSfin hKs' hB (fun z=>hKb z.1 z.2) f hf

end
end Novikov
