module

public import Novikov.Curvature.ChartPairing

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped BigOperators ContDiff

namespace Novikov

noncomputable section

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

def cutTimeLinear {d : ℕ} (i : Fin d) : ((Fin d → ℝ)×ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ - (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)

@[simp] theorem cutTimeLinear_apply {d : ℕ} (i : Fin d) (z : (Fin d → ℝ)×ℝ) : cutTimeLinear i z = z.2-z.1 i := rfl

def elementaryChartDirection {d : ℕ} (timeAxis : (Fin d→ℝ)×ℝ) : Sum (Fin d) Unit → ((Fin d → ℝ)×ℝ)
  | .inl i => (cutBasis i,0)
  | .inr _ => timeAxis

omit [Fintype G] [PseudoMetricSpace G] in
theorem chartProbability_componentJet {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (b : Fin (d+1) → G)
    (g : G) (k : ℕ) (hk : 0 < k) (z : (Fin d → ℝ)×ℝ) (w : Fin k → ((Fin d→ℝ)×ℝ)) :
    iteratedFDeriv ℝ k (fun z : (Fin d→ℝ)×ℝ => smoothedProbability F b z.1 z.2 g) z w =
      ∑ i, (labelDelta (b i.succ) g-labelDelta (b i.castSucc) g) *
        ((∏ a, cutTimeLinear i (w a))*iteratedDeriv k F (z.2-z.1 i)) := by
  let c (i : Fin d) := labelDelta (b i.succ) g-labelDelta (b i.castSucc) g
  let f (i : Fin d) (z : (Fin d→ℝ)×ℝ) := c i * F (cutTimeLinear i z)
  have hs (i : Fin d) : ContDiff ℝ ∞ (f i) := contDiff_const.mul (hF.comp (cutTimeLinear i).contDiff)
  have hsum : ContDiff ℝ ∞ (fun z => ∑ i,f i z) := ContDiff.sum fun i _ => hs i
  have he : (fun z : (Fin d→ℝ)×ℝ => smoothedProbability F b z.1 z.2 g) = fun z => labelDelta (b 0) g+∑ i,f i z := by
    funext z
    rfl
  rw [he]
  have hAdd := iteratedFDeriv_add_apply (f:=(fun _ : (Fin d→ℝ)×ℝ => labelDelta (b 0) g)) (g:=(fun z => ∑ i,f i z))
    (contDiff_const.contDiffAt : ContDiffAt ℝ k (fun _ : (Fin d→ℝ)×ℝ => labelDelta (b 0) g) z) ((hsum.of_le (by simp)).contDiffAt)
  have hAdd' : iteratedFDeriv ℝ k (fun z => labelDelta (b 0) g+∑ i,f i z) z = iteratedFDeriv ℝ k (fun _ : (Fin d→ℝ)×ℝ => labelDelta (b 0) g) z + iteratedFDeriv ℝ k (fun z=>∑ i,f i z) z := hAdd
  rw [hAdd',iteratedFDeriv_const_of_ne hk.ne']
  simp only [Pi.zero_apply,zero_add]
  rw [iteratedFDeriv_fun_sum_apply (fun i _ => ((hs i).of_le (by simp)).contDiffAt),_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : ContDiffAt ℝ k (fun z : (Fin d→ℝ)×ℝ => F (cutTimeLinear i z)) z := ((hF.comp (cutTimeLinear i).contDiff).of_le (by simp)).contDiffAt
  have h : iteratedFDeriv ℝ k (f i) z = c i • iteratedFDeriv ℝ k (F ∘ cutTimeLinear i) z :=
    by simpa only [f,smul_eq_mul,Function.comp_def] using (iteratedFDeriv_const_smul_apply' (a:=c i) hf)
  rw [h,smul_apply,(cutTimeLinear i).iteratedFDeriv_comp_right hF z (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  rfl

omit [Fintype G] [PseudoMetricSpace G] in
theorem chartProbability_componentTimeJet {d : ℕ} (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (b : Fin (d+1) → G)
    (v : Fin d → ℝ) (g : G) (k : ℕ) (hk : 0 < k) (t : ℝ) :
    iteratedDeriv k (fun t => smoothedProbability F b v t g) t =
      ∑ i, (labelDelta (b i.succ) g-labelDelta (b i.castSucc) g)*iteratedDeriv k F (t-v i) := by
  let c (i : Fin d) := labelDelta (b i.succ) g-labelDelta (b i.castSucc) g
  let f (i : Fin d) (t : ℝ) := c i * F (t-v i)
  have hs (i : Fin d) : ContDiff ℝ ∞ (f i) := contDiff_const.mul (hF.comp (contDiff_id.sub contDiff_const))
  have hsum : ContDiff ℝ ∞ (fun t=>∑ i,f i t) := ContDiff.sum fun i _ => hs i
  have he : (fun t => smoothedProbability F b v t g) = fun t => labelDelta (b 0) g+∑ i,f i t := rfl
  rw [he]
  have ha := iteratedDeriv_fun_add (contDiff_const.contDiffAt : ContDiffAt ℝ k (fun _ : ℝ => labelDelta (b 0) g) t) ((hsum.of_le (by simp)).contDiffAt)
  rw [ha,iteratedDeriv_const,ite_eq_right hk.ne',zero_add,iteratedDeriv_fun_sum (fun i _ => ((hs i).of_le (by simp)).contDiffAt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_comp_sub_const]

omit [PseudoMetricSpace G] in
theorem chartProbability_mixedJet {d : ℕ} (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)
    (b : Fin (d+1) → G) (v : Fin d → ℝ) (hv : Monotone v) (j k : ℕ) (hk : 0 < k) (t : ℝ)
    (timeAxis : (Fin d→ℝ)×ℝ) (htime : ∀ i,cutTimeLinear i timeAxis=1)
    (w : Fin k → Sum (Fin d) Unit) :
    ‖iteratedFDeriv ℝ k (fun z : (Fin d→ℝ)×ℝ => smoothedProbability (Cdf.cdf δ j) b z.1 z.2) (v,t)
      (fun a => elementaryChartDirection timeAxis (w a))‖ ≤ 2*((δ j)⁻¹)^k*Cdf.Cmu k := by
  let F := Cdf.cdf δ j
  let μ := fun z : (Fin d→ℝ)×ℝ => smoothedProbability F b z.1 z.2
  let u := fun a => elementaryChartDirection timeAxis (w a)
  have hF := Cdf.cdf_smooth hδ j
  have hμ := smoothedProbability_smooth_joint F hF b
  have hbound : 0 ≤ ((δ j)⁻¹)^k*Cdf.Cmu k := mul_nonneg (pow_nonneg (inv_nonneg.mpr (hδ j).le) k) (Cdf.Cmu_nonneg k)
  apply (pi_norm_le_iff_of_nonneg (show 0≤2*((δ j)⁻¹)^k*Cdf.Cmu k by nlinarith)).mpr
  intro g
  let P := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : G => ℝ) g
  have hproj := P.iteratedFDeriv_comp_left ((hμ.of_le (by simp)).contDiffAt) (x:=(v,t)) (i:=k) le_rfl
  have he : (iteratedFDeriv ℝ k μ (v,t) u) g =
      iteratedFDeriv ℝ k (fun z : (Fin d→ℝ)×ℝ => smoothedProbability F b z.1 z.2 g) (v,t) u := by
    exact (congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin k => (Fin d→ℝ)×ℝ) ℝ => D u) hproj).symm
  change |(iteratedFDeriv ℝ k μ (v,t) u) g|≤_
  rw [he,chartProbability_componentJet F hF b g k hk (v,t) u]
  by_cases hall : ∀ a, ∃ p : Unit, w a = Sum.inr p
  · have hprod (i : Fin d) : ∏ a,cutTimeLinear i (u a)=1 := by
      refine Finset.prod_eq_one fun a _ => ?_
      obtain ⟨p,hp⟩ := hall a
      simp [u,hp,elementaryChartDirection,htime]
    simp_rw [hprod,one_mul]
    rw [← chartProbability_componentTimeJet F hF b v g k hk]
    have h := Finset.single_le_sum (f:=fun g => |iteratedDeriv k (fun t=>smoothedProbability F b v t g) t|)
      (fun g _=>abs_nonneg _) (Finset.mem_univ g)
    exact h.trans ((smoothedProbability_cdf_timeJetMass hδ b v hv j k t).trans (by linarith))
  · push Not at hall
    obtain ⟨a,ha⟩ := hall
    obtain ⟨i,hi⟩ : ∃ i : Fin d,w a=Sum.inl i := by
      cases h:w a with
      | inl i => exact ⟨i,rfl⟩
      | inr p => exact False.elim (ha p h)
    have hzero (i' : Fin d) (h : i'≠i) : cutTimeLinear i' (u a)=0 := by
      simp [u,hi,elementaryChartDirection,cutBasis,Pi.single_eq_of_ne h]
    rw [Finset.sum_eq_single i (fun i' _ h=>by rw [Finset.prod_eq_zero (Finset.mem_univ a) (hzero i' h),zero_mul,mul_zero]) (by simp)]
    have hu (a : Fin k) : |cutTimeLinear i (u a)|≤1 := by
      rcases h:w a with i'|p
      · simp [u,h,elementaryChartDirection,cutBasis,Pi.single_apply]; split_ifs <;> norm_num
      · simp [u,h,elementaryChartDirection,htime]
    have hp : |∏ a,cutTimeLinear i (u a)|≤1 := by
      rw [Finset.abs_prod]
      have h := Finset.prod_le_prod₀ (s:=Finset.univ) (f:=fun a => |cutTimeLinear i (u a)|) (g:=fun _=> (1:ℝ)) (fun _ _=>abs_nonneg _) (fun a _=>hu a)
      simpa using h
    have hc : |labelDelta (b i.succ) g-labelDelta (b i.castSucc) g|≤2 := by
      unfold labelDelta
      split_ifs <;> norm_num
    simp only [abs_mul]
    have hd := Cdf.cdf_iter_bound hδ j k (t-v i)
    exact (mul_le_mul hc (mul_le_mul hp hd (abs_nonneg _) zero_le_one) (by positivity) (by norm_num)).trans_eq (by ring)

end
end Novikov
