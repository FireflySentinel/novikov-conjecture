module

public import Novikov.Curvature.ConnectionExterior
public import Novikov.ChartMonomials
public import Novikov.CurvatureTransportBridge

@[expose] public section

open MeasureTheory Set Filter Finset Novikov.PathCalculus
open scoped BigOperators ContDiff Topology

namespace Novikov

noncomputable section

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem evaluateOneForm_zero {n k : ℕ} (c : ℤ → ℝ) (v : Fin k → (Fin n → ℝ)) (h : k≠1) :
    evaluateDifferentialForm (Gr.oneForm c) v=0 := by
  unfold evaluateDifferentialForm
  refine Finset.sum_eq_zero fun I _ => ?_
  split_ifs with hk
  · rw [Gr.oneForm_of_card_ne _ (hk.trans_ne h),zero_mul]
  · rfl

theorem evaluateOneForm_one {n : ℕ} (c : ℤ → ℝ) (v : Fin 1 → (Fin n → ℝ)) :
    evaluateDifferentialForm (Gr.oneForm c) v = ∑ i : Fin n, c (i.val:ℤ)*v 0 i := by
  classical
  let f (I : Finset ℤ) : ℝ := if h : I.card=1 then Gr.oneForm c I * Matrix.det (fun i j : Fin 1 => cutCoordinates (v j) ((I.orderEmbOfFin h) i)) else 0
  change (∑ I∈(chartAxes n).powerset, f I)=_
  have hs : (∑ I∈(chartAxes n).powersetCard 1,f I) = ∑ I∈(chartAxes n).powerset,f I := by
    refine Finset.sum_subset (fun I hI => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hI).1) fun I hI hcard => ?_
    have h : I.card≠1 := fun h=>hcard (Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 hI,h⟩)
    simp [f,h]
  have hf (a : ℤ) : f {a} = c a*cutCoordinates (v 0) a := by
    dsimp only [f]
    rw [dite_eq_left (Finset.card_singleton a),Gr.oneForm_singleton]
    have he : ({a} : Finset ℤ).orderEmbOfFin (Finset.card_singleton a) (0:Fin 1) = a := by
      have h := Finset.orderEmbOfFin_mem ({a} : Finset ℤ) (Finset.card_singleton a) (0:Fin 1)
      simpa only [Finset.mem_singleton] using h
    change c a * Matrix.det (Matrix.of (fun i j : Fin 1 => cutCoordinates (v j) (({a} : Finset ℤ).orderEmbOfFin (Finset.card_singleton a) i))) = _
    rw [Matrix.det_fin_one]
    change c a * cutCoordinates (v 0) (({a} : Finset ℤ).orderEmbOfFin (Finset.card_singleton a) (0:Fin 1)) = _
    rw [he]
  rw [← hs,Finset.powersetCard_one,Finset.sum_map]
  change (∑ a∈chartAxes n,f {a}) = _
  simp_rw [hf]
  rw [axes_range,Finset.sum_image (fun _ _ _ _ h => Fin.ext (by exact_mod_cast h))]
  simp only [cutCoordinates_axis]

omit [Group G] in
theorem chartGlobalField_smooth_coordinate {d : ℕ} (b : Fin (d+1) → G)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (t : ℝ) (g : G) :
    ContDiff ℝ ∞ (fun v : Fin d → ℝ => chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t g) := by
  let S := labelNeighbourhood r hballs b
  have hS (i : Fin (d+1)) (g : G) (hx : dist g (b i)<6*r) : g∈S := labelNeighbourhood_mem r hballs b i hx
  let hb (i : Fin (d+1)) : b i∈S := hS i (b i) (by rw [dist_self]; positivity)
  by_cases hg : g∈S
  · let x : S := ⟨g,hg⟩
    let bS := restrictedChartLabels S b hb
    have he : (fun v : Fin d → ℝ => chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t g) =
        fun v => chartCurvatureFields bS r L n CG ηstar J hη hlam j x (v,t) := by
      funext v
      have h := chartGlobalField_restrict b v r L n CG ηstar J hr hη hlam hballs S hS j t
      change chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t x = _
      rw [h,scoreFiniteExtend_in S _ x]
    rw [he]
    exact (chartCurvatureFields_smooth bS r L n CG ηstar hL hn J hη hlam j x).comp (contDiff_id.prodMk contDiff_const)
  · rw [show (fun v : Fin d → ℝ => chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t g) = fun _=>0 from
        funext (fun v => chartGlobalField_outside b v r L n CG ηstar J hr hη hlam hballs S hS j t hg)]
    exact contDiff_const

def chartGlobalDirectionalDerivative {d : ℕ} (b : Fin (d+1) → G) (v a : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (t : ℝ) (g : G) : ℝ :=
  fderiv ℝ (fun v => chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t g) v a

omit [Group G] in
theorem chartGlobalDirectionalDerivative_basis {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ) (i : Fin d)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (t : ℝ) (g : G) :
    chartGlobalDirectionalDerivative b v (cutBasis i) r L n CG ηstar J hr hη hlam hballs j t g =
      chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g := by
  let f := fun v : Fin d→ℝ => chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t g
  have hf := chartGlobalField_smooth_coordinate b r L n CG ηstar hL hn J hr hη hlam hballs j t g
  have hline : HasDerivAt (fun q : ℝ => v+q•cutBasis i) (cutBasis i) 0 := by
    have h := (hasDerivAt_const (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const (cutBasis i))
    simp only [id_eq,one_smul,zero_add] at h
    have he : ((fun _ : ℝ => v)+fun q=>q•cutBasis i) = fun q=>v+q•cutBasis i := by funext q; rfl
    rwa [he] at h
  have h := ((hf.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).deriv
  change deriv (fun q : ℝ => f (v+q•cutBasis i)) 0 = _ at h
  unfold chartGlobalDirectionalDerivative chartGlobalFieldDerivative
  exact h.symm.trans (CurvatureParameters.deriv_update_line f v i).symm

omit [Group G] in
theorem chartGlobalDirectionalDerivative_sum {d : ℕ} (b : Fin (d+1) → G) (v a : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (t : ℝ) (g : G) :
    chartGlobalDirectionalDerivative b v a r L n CG ηstar J hr hη hlam hballs j t g =
      ∑ i,a i*chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g := by
  have he : a = ∑ i,a i • cutBasis i := by funext k; simp [Finset.sum_apply,cutBasis,Pi.single_apply,mul_ite]
  let D := fderiv ℝ (fun v => chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t g) v
  calc D a = D (∑ i,a i • cutBasis i) := congrArg D he
    _ = ∑ i,a i*D (cutBasis i) := by simp [map_sum,map_smul,smul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun i _ => congrArg (a i*·)
      (chartGlobalDirectionalDerivative_basis b v i r L n CG ηstar hL hn J hr hη hlam hballs j t g)

def globalDirectionalIntegrand {d : ℕ} (b : Fin (d+1) → G) (v a : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G) (j : Fin (J+1)) (t u : ℝ) : ℝ :=
  ∑ g∈S, ∑ h∈S, globalCurvatureMatrix r J j g h *
    (chartGlobalDirectionalDerivative b v a r L n CG ηstar J hr hη hlam hballs j t g *
      chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j u h)

omit [Group G] in
theorem globalDirectionalIntegrand_sum {d : ℕ} (b : Fin (d+1) → G) (v a : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S : Finset G) (j : Fin (J+1)) (t u : ℝ) :
    globalDirectionalIntegrand b v a r L n CG ηstar J hr hη hlam hballs S j t u =
      ∑ i,a i*globalThetaIntegrand b v r L n CG ηstar J hr hη hlam hballs S j i t u := by
  unfold globalDirectionalIntegrand globalThetaIntegrand
  simp_rw [chartGlobalDirectionalDerivative_sum b v a r L n CG ηstar hL hn J hr hη hlam hballs j t]
  calc _ = ∑ g∈S, ∑ h∈S, ∑ i : Fin d, a i*(globalCurvatureMatrix r J j g h *
      (chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g * chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j u h)) := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin d, ∑ g∈S, ∑ h∈S, a i*(globalCurvatureMatrix r J j g h *
      (chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g * chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j u h)) := by
        simp_rw [Finset.sum_comm (s:=S) (t:=(Finset.univ : Finset (Fin d)))]
    _ = _ := by simp_rw [← Finset.mul_sum]

omit [Group G] in
theorem globalDirectionalIntegrand_enlarge {d : ℕ} (b : Fin (d+1) → G) (v a : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (hL : 0 < L) (hn : 0 < n) (J : ℕ) (hr : 0 < r)
    (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (S T : Finset G) (hST : S⊆T)
    (hS : ∀ i : Fin (d+1),∀ g : G, dist g (b i) < 6*r → g ∈ S) (j : Fin (J+1)) (t u : ℝ) :
    globalDirectionalIntegrand b v a r L n CG ηstar J hr hη hlam hballs S j t u =
      globalDirectionalIntegrand b v a r L n CG ηstar J hr hη hlam hballs T j t u := by
  rw [globalDirectionalIntegrand_sum b v a r L n CG ηstar hL hn J hr hη hlam hballs S j t u,
    globalDirectionalIntegrand_sum b v a r L n CG ηstar hL hn J hr hη hlam hballs T j t u]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i*·) (globalThetaIntegrand_enlarge b v r L n CG ηstar J hr hη hlam hballs S T hST hS j i t u)

omit [Group G] in
theorem CurvatureParameters.theta_directional (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1) → G) (v a : Fin d → ℝ)
    (τ : ℝ) (hτ : |τ| ≤ 1) (T : Finset G) (hT : ∀ i : Fin (d+1),∀ g : G, dist g (b i) < 6*p.r → g ∈ T) :
    ∑ i,a i*p.theta b v τ i =
      ∑ j : Fin (p.J+1), -∫ z : ℝ×ℝ, chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j z.1 z.2 *
        globalDirectionalIntegrand b v a p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls T j z.1 z.2 ∂(volume.prod volume) := by
  let S := labelNeighbourhood p.r p.balls b
  have hS (i : Fin (d+1)) (g : G) (h : dist g (b i)<6*p.r) : g∈S := labelNeighbourhood_mem p.r p.balls b i h
  have hST : S⊆T := by
    intro g hg
    obtain ⟨k,hk,hd⟩ := Finset.mem_biUnion.1 hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hk
    exact hT i g (Metric.mem_ball.mp ((p.balls (b i)).mem_toFinset.1 hd))
  let K := chartCurvatureKernels p.L p.n p.ρ p.J 0 τ
  let f (j : Fin (p.J+1)) (i : Fin d) (z : ℝ×ℝ) := K j z.1 z.2 * globalThetaIntegrand b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls S j i z.1 z.2
  have hi (j : Fin (p.J+1)) (i : Fin d) : Integrable (f j i) (volume.prod volume) := by
    obtain ⟨B,hB,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound 0 τ hτ j
    let R := Icc ((0:ℝ)-1) 0 ×ˢ Icc ((0:ℝ)-2) (0+1)
    have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hRμ : (volume.prod volume : Measure (ℝ×ℝ)) R ≠ ⊤ := by unfold R; rw [Measure.prod_prod]; simp only [Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hR0 (z : ℝ×ℝ) (hz : z∉R) : K j z.1 z.2=0 := by
      apply hKs
      by_cases ht : z.1∈Icc ((0:ℝ)-1) 0
      · exact Or.inr (fun hu => hz ⟨ht,hu⟩)
      · exact Or.inl ht
    have hcont : Continuous (fun z : ℝ×ℝ => globalThetaIntegrand b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls S j i z.1 z.2) := by
      have he : (fun z : ℝ×ℝ => globalThetaIntegrand b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls S j i z.1 z.2) =
          fun z => jointThetaIntegrand (chartCurvatureMatrices p.r p.J j) (chartCurvatureFields (p.siteLabels b) p.r p.L p.n p.CG p.ηstar p.J p.eta_pos p.lambda_pos j) (cutBasis i) (v,z) := by
        funext z
        exact globalThetaIntegrand_restrict b v p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.r_pos p.eta_pos p.lambda_pos p.balls S hS j i z.1 z.2
      rw [he]
      exact (jointThetaIntegrand_smooth_top _ _ (chartCurvatureFields_smooth (p.siteLabels b) p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.eta_pos p.lambda_pos j) (cutBasis i)).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact compactWeightedProduct_integrable (Function.uncurry (K j)) hKm hR hRm hRμ hR0 hB (fun z => hKb z.1 z.2) _ hcont
  change (∑ i,a i*(∑ j : Fin (p.J+1),-∫ z,f j i z ∂(volume.prod volume))) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_neg]
  rw [Finset.sum_neg_distrib]
  congr 1
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi j i).const_mul (a i))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change ∑ i,a i*(K j z.1 z.2 * globalThetaIntegrand b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls S j i z.1 z.2) =
    K j z.1 z.2*globalDirectionalIntegrand b v a p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls T j z.1 z.2
  rw [← globalDirectionalIntegrand_enlarge b v a p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.r_pos p.eta_pos p.lambda_pos p.balls S T hST hS j z.1 z.2,
    globalDirectionalIntegrand_sum b v a p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.r_pos p.eta_pos p.lambda_pos p.balls S j z.1 z.2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

namespace CurvatureParameters

omit [Group G] in
theorem globalField_plot_local (p : CurvatureParameters G) {r : ℕ} (P Q : ChartPlot G r)
    (U : Set (Fin r → ℝ)) (hvalid : ∀ z∈U,P.validAt z ∧ Q.validAt z)
    (heq : ∀ z (_hz : z∈U) (hp : P.validAt z) (hq : Q.validAt z) (t : UnitTime),
       -(7/8:ℝ) ≤ (t:ℝ) → (t:ℝ)< -(1/8:ℝ) → (P.valueAt z hp).value t=(Q.valueAt z hq).value t)
    (z : Fin r → ℝ) (hz : z∈U) (j : Fin (p.J+1)) (t : ℝ) (ht : t∈Icc (-(3/4):ℝ) (-(1/4))) :
    chartGlobalField P.labels (P.cutMap z) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t =
    chartGlobalField Q.labels (Q.cutMap z) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t := by
  have hp := (hvalid z hz).1
  have hq := (hvalid z hz).2
  have hprob (k : ℕ) (hk : k≤p.J) : chartGlobalProbability (Cdf.cdf (dyadicRadius p.L p.n) k) P.labels (P.cutMap z) t =
      chartGlobalProbability (Cdf.cdf (dyadicRadius p.L p.n) k) Q.labels (Q.cutMap z) t := by
    have hδ := (dyadicRadius_mono p.L_pos p.n_pos hk).trans p.last_bound
    apply chartGlobalProbability_local_eq_cutIndex P.labels (P.cutMap z) hp.1 Q.labels (Q.cutMap z) hq.1 p.L p.n p.L_pos p.n_pos k t (-(7/8)) (-(1/8))
    · linarith [ht.1,hδ]
    · linarith [ht.2,hδ]
    · intro u hu
      let ut : UnitTime := ⟨u,⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
      have h := heq z hz hp hq ut hu.1.le hu.2
      exact h
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simp only [chartGlobalField,Fin.lastCases_last]
    rw [hprob p.J le_rfl]
  · simp only [chartGlobalField,Fin.lastCases_castSucc]
    rw [hprob k.val k.isLt.le]

omit [Group G] in
theorem globalFieldDerivative_plot_local (p : CurvatureParameters G) {r : ℕ} (P Q : ChartPlot G r)
    (U : Set (Fin r → ℝ)) (hU : IsOpen U) (hvalid : ∀ z∈U,P.validAt z ∧ Q.validAt z)
    (heq : ∀ z (_hz : z∈U) (hp : P.validAt z) (hq : Q.validAt z) (t : UnitTime),
       -(7/8:ℝ) ≤ (t:ℝ) → (t:ℝ)< -(1/8:ℝ) → (P.valueAt z hp).value t=(Q.valueAt z hq).value t)
    (z : Fin r → ℝ) (hz : z∈U) (a : Fin r→ℝ) (j : Fin (p.J+1)) (t : ℝ) (ht : t∈Icc (-(3/4):ℝ) (-(1/4))) (g : G) :
    chartGlobalDirectionalDerivative P.labels (P.cutMap z) (fderiv ℝ P.cutMap z a) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t g =
    chartGlobalDirectionalDerivative Q.labels (Q.cutMap z) (fderiv ℝ Q.cutMap z a) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t g := by
  let fp := fun v : Fin P.cuts→ℝ => chartGlobalField P.labels v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t g
  let fq := fun v : Fin Q.cuts→ℝ => chartGlobalField Q.labels v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t g
  have hEv : ∀ᶠ x in 𝓝 z, x∈U := hU.mem_nhds hz
  have he : (fp ∘ P.cutMap) =ᶠ[𝓝 z] (fq ∘ Q.cutMap) := hEv.mono fun x hx =>
    congrArg (fun f : G→₀ℝ => f g) (p.globalField_plot_local P Q U hvalid heq x hx j t ht)
  have hp := chartGlobalField_smooth_coordinate P.labels p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t g
  have hq := chartGlobalField_smooth_coordinate Q.labels p.r p.L p.n p.CG p.ηstar p.L_pos p.n_pos p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t g
  have hdp : fderiv ℝ (fp ∘ P.cutMap) z = (fderiv ℝ fp (P.cutMap z)).comp (fderiv ℝ P.cutMap z) :=
    (((hp.differentiable (by simp)) (P.cutMap z)).hasFDerivAt.comp z ((P.smooth.differentiable (by simp)) z).hasFDerivAt).fderiv
  have hdq : fderiv ℝ (fq ∘ Q.cutMap) z = (fderiv ℝ fq (Q.cutMap z)).comp (fderiv ℝ Q.cutMap z) :=
    (((hq.differentiable (by simp)) (Q.cutMap z)).hasFDerivAt.comp z ((Q.smooth.differentiable (by simp)) z).hasFDerivAt).fderiv
  exact congrArg (fun L : (Fin r→ℝ)→L[ℝ]ℝ => L a) (hdp.symm.trans ((he.fderiv_eq (𝕜:=ℝ)).trans hdq))

theorem connection_interiorSupport (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1) :
    chartCompatibleOn (-(7/8)) (-(1/8)) (fun d b => (p.connection τ).form d b) := by
  intro r P Q U hU hvalid heq z hz k vectors
  by_cases hk : k=1
  · subst k
    let a := fderiv ℝ P.cutMap z (vectors 0)
    let b := fderiv ℝ Q.cutMap z (vectors 0)
    let S := labelNeighbourhood p.r p.balls P.labels ∪ labelNeighbourhood p.r p.balls Q.labels
    have hSP (i : Fin (P.cuts+1)) (g : G) (h : dist g (P.labels i)<6*p.r) : g∈S := Finset.mem_union_left _ (labelNeighbourhood_mem p.r p.balls P.labels i h)
    have hSQ (i : Fin (Q.cuts+1)) (g : G) (h : dist g (Q.labels i)<6*p.r) : g∈S := Finset.mem_union_right _ (labelNeighbourhood_mem p.r p.balls Q.labels i h)
    have hτ : |(τ:ℝ)| ≤ 1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
    unfold ChartPlot.pullbackValue ChartConnection.form
    rw [evaluateOneForm_one,evaluateOneForm_one]
    have hc {d : ℕ} (l : Fin (d+1) → G) (v : Fin d→ℝ) (i : Fin d) :
        (p.connection τ).coeff d l (cutCoordinates v) (i.val:ℤ) = p.theta l v τ i := by
      change p.coeff τ d l (cutCoordinates v) (i.val:ℤ) = _
      unfold coeff
      rw [dite_eq_left (show 0 ≤ (i.val:ℤ) ∧ (i.val:ℤ) < (d:ℤ) from ⟨by positivity,by exact_mod_cast i.isLt⟩)]
      have hi : (⟨(i.val:ℤ).toNat,by omega⟩ : Fin d) = i := Fin.ext (by simp)
      rw [hi]
      congr 1
      funext l
      exact cutCoordinates_axis v l
    change (∑ i : Fin P.cuts, (p.connection τ).coeff P.cuts P.labels (cutCoordinates (P.cutMap z)) (i.val:ℤ)*a i) =
      ∑ i : Fin Q.cuts, (p.connection τ).coeff Q.cuts Q.labels (cutCoordinates (Q.cutMap z)) (i.val:ℤ)*b i
    simp_rw [hc]
    change (∑ i : Fin P.cuts, p.theta P.labels (P.cutMap z) τ i * a i) = ∑ i : Fin Q.cuts,p.theta Q.labels (Q.cutMap z) τ i * b i
    have hPA : (∑ i : Fin P.cuts,p.theta P.labels (P.cutMap z) τ i * a i) = ∑ i,a i*p.theta P.labels (P.cutMap z) τ i := Finset.sum_congr rfl fun i _=>mul_comm _ _
    have hQB : (∑ i : Fin Q.cuts,p.theta Q.labels (Q.cutMap z) τ i * b i) = ∑ i,b i*p.theta Q.labels (Q.cutMap z) τ i := Finset.sum_congr rfl fun i _=>mul_comm _ _
    rw [hPA,hQB,p.theta_directional P.labels (P.cutMap z) a τ hτ S hSP,p.theta_directional Q.labels (Q.cutMap z) b τ hτ S hSQ]
    refine Finset.sum_congr rfl fun j _ => ?_
    apply congrArg Neg.neg
    refine integral_congr_ae (Eventually.of_forall fun tu => ?_)
    dsimp only
    by_cases ht : tu.1∈Icc (-(3/4):ℝ) (-(1/4)) ∧ tu.2∈Icc (-(3/4):ℝ) (-(1/4))
    · apply congrArg (fun q : ℝ => chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j tu.1 tu.2*q)
      unfold globalDirectionalIntegrand
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      have hd := p.globalFieldDerivative_plot_local P Q U hU hvalid heq z hz (vectors 0) j tu.1 ht.1 g
      have hy := congrArg (fun y:G→₀ℝ=>y h) (p.globalField_plot_local P Q U hvalid heq z hz j tu.2 ht.2)
      exact congrArg (fun q : ℝ => globalCurvatureMatrix p.r p.J j g h*q) (congrArg₂ (·*·) hd hy)
    · have hh : tu.1∉Icc ((0:ℝ)-3/4) (0-1/4) ∨ tu.2∉Icc ((0:ℝ)-3/4) (0-1/4) := by
        rw [zero_sub,zero_sub,← not_and_or]
        exact ht
      have hk := chartCurvatureKernels_interior_support p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound 0 τ tu.1 tu.2 hh j
      rw [hk,zero_mul,zero_mul]
  · unfold ChartPlot.pullbackValue ChartConnection.form
    rw [evaluateOneForm_zero _ _ hk,evaluateOneForm_zero _ _ hk]

end CurvatureParameters

end
end Novikov
