module

public import NovikovDefinitions.Curvature

public import Novikov.Curvature.ChartPairing

@[expose] public section

open MeasureTheory Set Filter Finset
open scoped BigOperators ContDiff Matrix

namespace Novikov

noncomputable section

variable {G : Type*} [DecidableEq G] [PseudoMetricSpace G]

omit [PseudoMetricSpace G] in
theorem chartGlobalProbability_apply {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ) (t : ℝ) (g : G) :
    chartGlobalProbability F b v t g = smoothedProbability F b v t g := by
  rw [smoothedProbability_segmentSum]
  unfold chartGlobalProbability
  simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,labelDelta]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

omit [PseudoMetricSpace G] in
theorem chartGlobalProbability_support {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ) (t : ℝ) :
    (chartGlobalProbability F b v t).support ⊆ Finset.univ.image b := by
  intro g hg
  by_contra! hh
  have he : ∀ i, b i ≠ g := fun i hi => hh (Finset.mem_image.2 ⟨i,Finset.mem_univ _,hi⟩)
  have hz : chartGlobalProbability F b v t g=0 := by simp [chartGlobalProbability,he]
  exact (Finsupp.mem_support_iff.mp hg) hz

theorem labelNeighbourhood_mem {d : ℕ} (r : ℝ) (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite)
    (b : Fin (d+1) → G) (i : Fin (d+1)) {g : G} (hg : dist g (b i)<6*r) : g∈labelNeighbourhood r hballs b :=
  Finset.mem_biUnion.2 ⟨b i,Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩,(hballs (b i)).mem_toFinset.2 hg⟩

def restrictedChartLabels {d : ℕ} (S : Finset G) (b : Fin (d+1) → G) (hb : ∀ i, b i∈S) : Fin (d+1) → S :=
  fun i => ⟨b i,hb i⟩

omit [PseudoMetricSpace G] in
theorem chartGlobalProbability_restrict {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ) (t : ℝ)
    (S : Finset G) (hb : ∀ i, b i∈S) (g : S) :
    chartGlobalProbability F b v t g = smoothedProbability F (restrictedChartLabels S b hb) v t g := by
  rw [chartGlobalProbability_apply]
  unfold smoothedProbability restrictedChartLabels labelDelta
  simp only [Subtype.ext_iff]

theorem chartGlobalScoreField_restrict {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ)
    {r η lam : ℝ} (hr : 0 < r) (hη : 0 < η) (hlam : 0 ≤ lam)
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G)
    (hS : ∀ i : Fin (d+1), ∀ g, dist g (b i)<6*r → g∈S) (t : ℝ) :
    let hb : ∀ i, b i∈S := fun i => hS i (b i) (by rw [dist_self]; positivity)
    scoreGlobalMapSigned hr hη hlam hballs (chartGlobalProbability F b v t) =
      scoreFiniteExtend S (chartScoreField F (restrictedChartLabels S b hb) v r η lam hη hlam t) := by
  let μ := chartGlobalProbability F b v t
  have hμ (g k : G) (hk : μ k ≠ 0) (hd : dist g k<6*r) : g ∈ S := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 (chartGlobalProbability_support F b v t (Finsupp.mem_support_iff.2 hk))
    exact hS i g hd
  have hb (i : Fin (d+1)) : b i∈S := hS i (b i) (by rw [dist_self]; positivity)
  have h := scoreGlobalMap_restrict_of_contains hr hη hlam hballs μ S hμ
  dsimp only at h ⊢
  rw [h]
  have he : (fun i : S => μ i) = smoothedProbability F (restrictedChartLabels S b hb) v t :=
    funext (chartGlobalProbability_restrict F b v t S hb)
  rw [he]
  rfl

theorem globalTerminalNumerator_apply (r : ℝ) (hr : 0 < r)
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (μ : G→₀ℝ) (i : G) :
    globalTerminalNumerator r hballs μ i = finalCutoff (scoreGlobalAction r μ i) := by
  let S := μ.support.biUnion (fun k => (hballs k).toFinset)
  unfold globalTerminalNumerator
  change scoreFiniteExtend S (fun j => finalCutoff (scoreGlobalAction r μ j)) i = _
  by_cases hi : i∈S
  · exact scoreFiniteExtend_in S _ ⟨i,hi⟩
  · rw [scoreFiniteExtend_out S _ hi]
    have hz : scoreGlobalAction r μ i = 0 := by
      unfold scoreGlobalAction Finsupp.sum
      refine Finset.sum_eq_zero fun j hj => ?_
      have hd : 2*r ≤ dist i j := by
        by_contra! hd
        exact hi (Finset.mem_biUnion.2 ⟨j,hj,(hballs j).mem_toFinset.2 (by change dist i j < 6*r; linarith)⟩)
      change scoreKernel r i j * μ j=0
      rw [scoreKernel_eq_zero hr hd,zero_mul]
    rw [hz,finalCutoff_zero (by norm_num)]

theorem globalTerminalVector_restrict (r : ℝ) (hr : 0 < r)
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (μ : G→₀ℝ) (S : Finset G)
    (hS : ∀ i k, μ k≠0 → dist i k<6*r → i∈S) :
    globalTerminalVector r hballs μ = scoreFiniteExtend S (terminalVector r (fun i : S => μ i)) := by
  let χ := globalTerminalNumerator r hballs μ
  have hμS : μ.support⊆S := fun i hi => hS i i (Finsupp.mem_support_iff.1 hi) (by simp; positivity)
  have hχS : χ.support⊆S := by
    intro i hi
    have h : i∈ μ.support.biUnion (fun k => (hballs k).toFinset) := by
      by_contra h
      have hz : χ i=0 := by
        change scoreFiniteExtend (μ.support.biUnion (fun k => (hballs k).toFinset)) (fun j => finalCutoff (scoreGlobalAction r μ j)) i=0
        exact scoreFiniteExtend_out _ _ h
      exact (Finsupp.mem_support_iff.mp hi) hz
    obtain ⟨k,hk,hd⟩ := Finset.mem_biUnion.1 h
    exact hS i k (Finsupp.mem_support_iff.1 hk) ((hballs k).mem_toFinset.1 hd)
  have he (i : S) : χ i = finalCutoff ((scoreMatrix r *ᵥ (fun i : S => μ i)) i) := by
    rw [globalTerminalNumerator_apply r hr hballs μ,scoreGlobalAction_restrict r μ S hμS i]
    rfl
  have hsum : χ.sum (fun _ a => a) = ∑ i : S, finalCutoff ((scoreMatrix r *ᵥ (fun j : S => μ j)) i) := by
    rw [Finsupp.sum_of_support_subset χ hχS _ (by intros; rfl),← Finset.sum_attach]
    exact Finset.sum_congr rfl (fun i _ => he i)
  ext i
  unfold globalTerminalVector
  change ((finalNormalizer (χ.sum fun _ a => a))⁻¹ • χ) i = _
  rw [Finsupp.smul_apply,smul_eq_mul,hsum]
  by_cases hi : i∈S
  · rw [scoreFiniteExtend_in S _ ⟨i,hi⟩,he ⟨i,hi⟩]
    unfold terminalVector
    ring
  · rw [scoreFiniteExtend_out S _ hi,Finsupp.notMem_support_iff.1 (fun h => hi (hχS h)),mul_zero]

theorem chartGlobalField_restrict {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G)
    (hS : ∀ i : Fin (d+1), ∀ g, dist g (b i)<6*r → g∈S) (j : Fin (J+1)) (t : ℝ) :
    let hb : ∀ i, b i∈S := fun i => hS i (b i) (by rw [dist_self]; positivity)
    chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t =
      scoreFiniteExtend S (fun g : S => chartCurvatureFields (restrictedChartLabels S b hb) r L n CG ηstar J hη hlam j g (v,t)) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [chartGlobalField,chartCurvatureFields,Fin.lastCases_last]
    let F := Cdf.cdf (dyadicRadius L n) J
    let μ := chartGlobalProbability F b v t
    have hμ (g k : G) (hk : μ k ≠ 0) (hd : dist g k<6*r) : g∈S := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 (chartGlobalProbability_support F b v t (Finsupp.mem_support_iff.2 hk))
      exact hS i g hd
    let hb (i : Fin (d+1)) : b i∈S := hS i (b i) (by rw [dist_self]; positivity)
    rw [globalTerminalVector_restrict r hr hballs μ S hμ]
    have h : (fun i : S => μ i) = smoothedProbability F (restrictedChartLabels S b hb) v t :=
      funext (chartGlobalProbability_restrict F b v t S hb)
    rw [h]
  · simp only [chartGlobalField,chartCurvatureFields,Fin.lastCases_castSucc]
    exact chartGlobalScoreField_restrict _ b v hr (hη k.val) (hlam k.val).le hballs S hS t

theorem globalCurvatureMatrix_restrict (r : ℝ) (J : ℕ) (j : Fin (J+1)) (S : Finset G) (g h : S) :
    globalCurvatureMatrix r J j (g:G) h = chartCurvatureMatrices r J j g h := by
  unfold globalCurvatureMatrix chartCurvatureMatrices
  simp only [Subtype.ext_iff,scoreMatrix,Matrix.of_apply,scoreKernel,Subtype.dist_eq]

theorem chartGlobalFieldDerivative_restrict {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G)
    (hS : ∀ i : Fin (d+1), ∀ g, dist g (b i)<6*r → g∈S) (j : Fin (J+1)) (i : Fin d) (t : ℝ) (g : S) :
    let hb : ∀ i, b i∈S := fun i => hS i (b i) (by rw [dist_self]; positivity)
    chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g =
      jointCutDerivative (chartCurvatureFields (restrictedChartLabels S b hb) r L n CG ηstar J hη hlam j g) v t (cutBasis i) := by
  let hb (i : Fin (d+1)) : b i∈S := hS i (b i) (by rw [dist_self]; positivity)
  let bS := restrictedChartLabels S b hb
  have he : (fun q => chartGlobalField b (Function.update v i q) r L n CG ηstar J hr hη hlam hballs j t g) =
      fun q => chartCurvatureFields bS r L n CG ηstar J hη hlam j g (Function.update v i q,t) := by
    funext q
    have h := chartGlobalField_restrict b (Function.update v i q) r L n CG ηstar J hr hη hlam hballs S hS j t
    rw [h,scoreFiniteExtend_in S _ g]
  unfold chartGlobalFieldDerivative
  rw [he]
  exact cutUpdate_deriv_eq _ ((chartCurvatureFields_smooth bS r L n CG ηstar hL hn J hη hlam j g).differentiable (by simp)) v t i

theorem chartGlobalField_outside {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G)
    (hS : ∀ i : Fin (d+1), ∀ g, dist g (b i)<6*r → g∈S) (j : Fin (J+1)) (t : ℝ) {g : G} (hg : g∉S) :
    chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t g=0 := by
  rw [chartGlobalField_restrict b v r L n CG ηstar J hr hη hlam hballs S hS j t,scoreFiniteExtend_out S _ hg]

theorem chartGlobalFieldDerivative_outside {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G)
    (hS : ∀ i : Fin (d+1), ∀ g, dist g (b i)<6*r → g∈S) (j : Fin (J+1)) (i : Fin d) (t : ℝ) {g : G} (hg : g∉S) :
    chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g=0 := by
  unfold chartGlobalFieldDerivative
  rw [show (fun q => chartGlobalField b (Function.update v i q) r L n CG ηstar J hr hη hlam hballs j t g) =
    fun _ => 0 from funext (fun q => chartGlobalField_outside b (Function.update v i q) r L n CG ηstar J hr hη hlam hballs S hS j t hg),deriv_const]

theorem globalThetaIntegrand_restrict {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G)
    (hS : ∀ i : Fin (d+1), ∀ g, dist g (b i)<6*r → g∈S) (j : Fin (J+1)) (i : Fin d) (t u : ℝ) :
    let hb : ∀ i, b i∈S := fun i => hS i (b i) (by rw [dist_self]; positivity)
    globalThetaIntegrand b v r L n CG ηstar J hr hη hlam hballs S j i t u =
      jointThetaIntegrand (chartCurvatureMatrices r J j) (chartCurvatureFields (restrictedChartLabels S b hb) r L n CG ηstar J hη hlam j) (cutBasis i) (v,(t,u)) := by
  let hb (i : Fin (d+1)) : b i∈S := hS i (b i) (by rw [dist_self]; positivity)
  let bS := restrictedChartLabels S b hb
  unfold globalThetaIntegrand jointThetaIntegrand
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [globalCurvatureMatrix_restrict r J j S g h,
    chartGlobalFieldDerivative_restrict b v r L n CG ηstar hL hn J hr hη hlam hballs S hS j i t g,
    chartGlobalField_restrict b v r L n CG ηstar J hr hη hlam hballs S hS j u,scoreFiniteExtend_in S _ h]

theorem globalThetaIntegrand_enlarge {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S T : Finset G) (hST : S⊆T)
    (hS : ∀ i : Fin (d+1), ∀ g, dist g (b i)<6*r → g∈S) (j : Fin (J+1)) (i : Fin d) (t u : ℝ) :
    globalThetaIntegrand b v r L n CG ηstar J hr hη hlam hballs S j i t u =
      globalThetaIntegrand b v r L n CG ηstar J hr hη hlam hballs T j i t u := by
  unfold globalThetaIntegrand
  calc _ = ∑ g∈S, ∑ h∈T, globalCurvatureMatrix r J j g h *
      (chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g * chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j u h) := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_subset hST fun h _ hneg => ?_
        rw [chartGlobalField_outside b v r L n CG ηstar J hr hη hlam hballs S hS j u hneg,mul_zero,mul_zero]
    _ = _ := by
      refine Finset.sum_subset hST fun g _ hneg => Finset.sum_eq_zero fun h _ => ?_
      rw [chartGlobalFieldDerivative_outside b v r L n CG ηstar J hr hη hlam hballs S hS j i t hneg,zero_mul,mul_zero]

theorem chartGlobalThetaCoefficient_restrict {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n ρ CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G)
    (hS : ∀ i : Fin (d+1), ∀ g, dist g (b i)<6*r → g∈S) (s τ : ℝ) (i : Fin d) :
    let hb : ∀ i, b i∈S := fun i => hS i (b i) (by rw [dist_self]; positivity)
    chartGlobalThetaCoefficient b v r L n ρ CG ηstar J hr hη hlam hballs s τ i =
      chartThetaCoefficient (restrictedChartLabels S b hb) v r L n ρ CG ηstar J hη hlam s τ i := by
  let T := labelNeighbourhood r hballs b
  have hT (i : Fin (d+1)) (g : G) (h : dist g (b i)<6*r) : g∈T := labelNeighbourhood_mem r hballs b i h
  have hTS : T⊆S := by
    intro g hg
    obtain ⟨k,hk,hd⟩ := Finset.mem_biUnion.1 hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hk
    exact hS i g ((hballs (b i)).mem_toFinset.1 hd)
  unfold chartGlobalThetaCoefficient chartThetaCoefficient jointTheta
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only [Function.uncurry]
  rw [globalThetaIntegrand_enlarge b v r L n CG ηstar J hr hη hlam hballs T S hTS hT j i z.1 z.2,
    globalThetaIntegrand_restrict b v r L n CG ηstar hL hn J hr hη hlam hballs S hS j i z.1 z.2]

omit [PseudoMetricSpace G] in
theorem chartGlobalProbability_snoc {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ) (g : G)
    (u t : ℝ) (h : F (t-u)=0) :
    chartGlobalProbability F (Fin.snoc b g) (Fin.snoc v u) t = chartGlobalProbability F b v t := by
  ext x
  rw [chartGlobalProbability_apply,chartGlobalProbability_apply]
  unfold smoothedProbability
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.succ_last]
  have he (i : Fin d) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  simp_rw [he,Fin.snoc_castSucc]
  simp [h]

theorem chartGlobalField_snoc_zero {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ) (g : G)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (t : ℝ) (ht : t≤ -1/4) :
    chartGlobalField (Fin.snoc b g) (Fin.snoc v 0) r L n CG ηstar J hr hη hlam hballs j t =
      chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t := by
  let δ := dyadicRadius L n
  have hδ (k : ℕ) : 0 < δ k := by unfold δ dyadicRadius; positivity
  have hδ2 (k : ℕ) : 2*δ k≤δ (k+1) := le_of_eq (dyadicRadius_succ L n k).symm
  have hF (k : ℕ) (hk : k≤J) : Cdf.cdf δ k (t-0)=0 := by
    have h := (dyadicRadius_mono hL hn hk).trans hJ
    exact (Cdf.cdf_dist hδ hδ2 k).zero _ (by dsimp [δ]; linarith)
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [chartGlobalField,Fin.lastCases_last]
    rw [chartGlobalProbability_snoc _ b v g 0 t (hF J le_rfl)]
  · simp only [chartGlobalField,Fin.lastCases_castSucc]
    rw [chartGlobalProbability_snoc _ b v g 0 t (hF k.val k.isLt.le)]

theorem chartGlobalFieldDerivative_snoc_zero {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ) (g : G)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (i : Fin d) (t : ℝ) (ht : t≤ -1/4) (x : G) :
    chartGlobalFieldDerivative (Fin.snoc b g) (Fin.snoc v 0) r L n CG ηstar J hr hη hlam hballs j i.castSucc t x =
      chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t x := by
  unfold chartGlobalFieldDerivative
  rw [Fin.snoc_castSucc]
  congr 1
  funext q
  rw [← Fin.snoc_update]
  exact congrArg (fun y : G→₀ℝ => y x) (chartGlobalField_snoc_zero b (Function.update v i q) g r L n CG ηstar hL hn J hJ hr hη hlam hballs j t ht)

theorem globalThetaIntegrand_snoc_equal {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ) (g : G)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n)
    (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (T : Finset G) (j : Fin (J+1)) (i : Fin d) (t u : ℝ) (ht : t ≤ -1/4) (hu : u ≤ -1/4) :
    globalThetaIntegrand (Fin.snoc b g) (Fin.snoc v 0) r L n CG ηstar J hr hη hlam hballs T j i.castSucc t u =
      globalThetaIntegrand b v r L n CG ηstar J hr hη hlam hballs T j i t u := by
  unfold globalThetaIntegrand
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hd := chartGlobalFieldDerivative_snoc_zero b v g r L n CG ηstar hL hn J hJ hr hη hlam hballs j i t ht x
  have hy := congrArg (fun f : G→₀ℝ => f y) (chartGlobalField_snoc_zero b v g r L n CG ηstar hL hn J hJ hr hη hlam hballs j u hu)
  exact congrArg (fun z : ℝ => globalCurvatureMatrix r J j x y * z) (congrArg₂ (·*·) hd hy)

theorem chartGlobalThetaCoefficient_snoc_zero {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ) (g : G)
    (r L n ρ CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (hρ : 0 < ρ) (hρ' : ρ≤1/32)
    (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (τ : ℝ) (i : Fin d) :
    chartGlobalThetaCoefficient (Fin.snoc b g) (Fin.snoc v 0) r L n ρ CG ηstar J hr hη hlam hballs 0 τ i.castSucc =
      chartGlobalThetaCoefficient b v r L n ρ CG ηstar J hr hη hlam hballs 0 τ i := by
  let S := labelNeighbourhood r hballs b
  let T := labelNeighbourhood r hballs (Fin.snoc b g)
  have hS (i : Fin (d+1)) (x : G) (hx : dist x (b i)<6*r) : x∈S := labelNeighbourhood_mem r hballs b i hx
  have hST : S⊆T := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.1 hk
    have hd : dist x (b a)<6*r := Metric.mem_ball.mp ((hballs (b a)).mem_toFinset.1 hx)
    exact labelNeighbourhood_mem r hballs (Fin.snoc b g) a.castSucc (by simpa only [Fin.snoc_castSucc] using hd)
  unfold chartGlobalThetaCoefficient
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg Neg.neg
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change chartCurvatureKernels L n ρ J 0 τ j z.1 z.2 *
      globalThetaIntegrand (Fin.snoc b g) (Fin.snoc v 0) r L n CG ηstar J hr hη hlam hballs T j i.castSucc z.1 z.2 =
    chartCurvatureKernels L n ρ J 0 τ j z.1 z.2 *
      globalThetaIntegrand b v r L n CG ηstar J hr hη hlam hballs S j i z.1 z.2
  by_cases hz : z.1∈Icc (-(3/4):ℝ) (-1/4) ∧ z.2∈Icc (-(3/4):ℝ) (-1/4)
  · apply congrArg (fun x : ℝ => chartCurvatureKernels L n ρ J 0 τ j z.1 z.2 * x)
    exact (globalThetaIntegrand_snoc_equal b v g r L n CG ηstar hL hn J hJ hr hη hlam hballs T j i z.1 z.2 hz.1.2 hz.2.2).trans
      (globalThetaIntegrand_enlarge b v r L n CG ηstar J hr hη hlam hballs S T hST hS j i z.1 z.2).symm
  · have hh : z.1∉Icc ((0:ℝ)-3/4) (0-1/4) ∨ z.2∉Icc ((0:ℝ)-3/4) (0-1/4) := by
      rw [zero_sub,zero_sub,← not_and_or]
      simpa only [neg_div] using hz
    have hk := chartCurvatureKernels_interior_support hL hn hρ hρ' J hJ 0 τ z.1 z.2 hh j
    exact (by rw [hk,zero_mul] : chartCurvatureKernels L n ρ J 0 τ j z.1 z.2 * _ = 0).trans (by rw [hk,zero_mul])

end
end Novikov
