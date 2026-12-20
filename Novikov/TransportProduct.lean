module

public import Novikov.ScorePositionField
public import Novikov.Curvature.Connection
public import Novikov.Curvature.Equivariance
public import Novikov.PathTransportBound

@[expose] public section

open MeasureTheory Set Filter Finset Function Novikov.PathCalculus
open scoped BigOperators ContDiff NNReal Topology

namespace Novikov

noncomputable section

variable {G : Type*} [DecidableEq G] [PseudoMetricSpace G]

omit [PseudoMetricSpace G] [DecidableEq G] in
theorem chartGlobalProbability_shift {d : ℕ} (F : ℝ→ℝ) (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (s t : ℝ) :
    chartGlobalProbability F b (fun i=>v i-s) t=chartGlobalProbability F b v (t+s) := by
  unfold chartGlobalProbability
  congr 1
  funext i
  unfold smoothedSegmentWeight
  simp only [show ∀ k,t-(v k-s)=t+s-v k by intro; ring]

namespace CurvatureParameters

theorem globalField_shift (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (s t : ℝ) (j : Fin (p.J+1)) :
    chartGlobalField b (fun i=>v i-s) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t=
      chartGlobalField b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j (t+s) := by
  refine Fin.lastCases ?_ (fun k=>?_) j <;>
    simp only [chartGlobalField,Fin.lastCases_last,Fin.lastCases_castSucc,chartGlobalProbability_shift]

theorem globalFieldDerivative_shift (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (s t : ℝ) (j : Fin (p.J+1)) (i : Fin d) (g : G) :
    chartGlobalFieldDerivative b (fun i=>v i-s) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j i t g=
      chartGlobalFieldDerivative b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j i (t+s) g := by
  unfold chartGlobalFieldDerivative
  let f := fun q=>chartGlobalField b (Function.update v i q) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j (t+s) g
  have he : (fun q=>chartGlobalField b (Function.update (fun i=>v i-s) i q) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t g)=
      fun q=>f (q+s) := by
    funext q
    have h : Function.update (fun i=>v i-s) i q=fun k=>Function.update v i (q+s) k-s := by
      funext k
      by_cases hk : k=i
      · subst k; simp
      · simp [Function.update_of_ne hk]
    rw [h,p.globalField_shift]
  rw [he,deriv_comp_add_const,sub_add_cancel]

theorem theta_shift (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (s τ : ℝ) (i : Fin d) :
    p.theta b (fun i=>v i-s) τ i=
      chartGlobalThetaCoefficient b v p.r p.L p.n p.ρ p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls s τ i := by
  unfold theta chartGlobalThetaCoefficient
  refine Finset.sum_congr rfl fun j _=>?_
  apply congrArg Neg.neg
  let S := labelNeighbourhood p.r p.balls b
  let f := fun z : ℝ×ℝ=>chartCurvatureKernels p.L p.n p.ρ p.J s τ j z.1 z.2 *
    globalThetaIntegrand b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls S j i z.1 z.2
  have hK (t u : ℝ) : chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j t u=
      chartCurvatureKernels p.L p.n p.ρ p.J s τ j (t+s) (u+s) := by
    refine Fin.lastCases ?_ (fun k=>?_) j <;>
      simp [chartCurvatureKernels,shiftedScaledCurvatureKernel]
  have he (z : ℝ×ℝ) : chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j z.1 z.2 *
      globalThetaIntegrand b (fun i=>v i-s) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls S j i z.1 z.2=
      f (z+(s,s)) := by
    rw [hK]
    unfold f globalThetaIntegrand
    simp only [Prod.fst_add,Prod.snd_add,p.globalFieldDerivative_shift,p.globalField_shift]
  change (∫ z : ℝ×ℝ,chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j z.1 z.2 *
    globalThetaIntegrand b (fun i=>v i-s) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls S j i z.1 z.2 ∂(volume.prod volume))=∫ z,f z ∂(volume.prod volume)
  simp_rw [he]
  exact integral_add_right_eq_self f (s,s)

theorem globalField_snoc_future (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (g : G) (a t : ℝ) (ha : -(1/8:ℝ)≤ a) (ht : t≤ -(1/4:ℝ))
    (j : Fin (p.J+1)) :
    chartGlobalField (Fin.snoc b g) (Fin.snoc v a) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t=
      chartGlobalField b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t := by
  let δ := dyadicRadius p.L p.n
  have hδ (k : ℕ) : 0<δ k := by
    unfold δ dyadicRadius
    exact div_pos (mul_pos (pow_pos (by norm_num) _) p.L_pos) p.n_pos
  have hδ2 (k : ℕ) : 2*δ k≤δ (k+1) := le_of_eq (dyadicRadius_succ p.L p.n k).symm
  have hF (k : ℕ) (hk : k≤p.J) : Cdf.cdf δ k (t-a)=0 := by
    have h := (dyadicRadius_mono p.L_pos p.n_pos hk).trans p.last_bound
    exact (Cdf.cdf_dist hδ hδ2 k).zero _ (by dsimp [δ]; linarith)
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simp only [chartGlobalField,Fin.lastCases_last]
    rw [chartGlobalProbability_snoc _ b v g a t (hF p.J le_rfl)]
  · simp only [chartGlobalField,Fin.lastCases_castSucc]
    rw [chartGlobalProbability_snoc _ b v g a t (hF k.val k.isLt.le)]

theorem globalFieldDerivative_snoc_future (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (g : G) (a t : ℝ)
    (ha : -(1/8:ℝ)≤ a) (ht : t≤ -(1/4:ℝ)) (j : Fin (p.J+1)) (i : Fin d) (x : G) :
    chartGlobalFieldDerivative (Fin.snoc b g) (Fin.snoc v a) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j i.castSucc t x=
      chartGlobalFieldDerivative b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j i t x := by
  unfold chartGlobalFieldDerivative
  rw [Fin.snoc_castSucc]
  congr 1
  funext q
  rw [←Fin.snoc_update]
  exact congrArg (fun y : G→₀ℝ=>y x) (p.globalField_snoc_future b (Function.update v i q) g a t ha ht j)

theorem globalFieldDerivative_snoc_far_last (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (g : G) (a t : ℝ)
    (ha : -(1/8:ℝ)<a) (ht : t≤ -(1/4:ℝ)) (j : Fin (p.J+1)) (x : G) :
    chartGlobalFieldDerivative (Fin.snoc b g) (Fin.snoc v a) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j (Fin.last d) t x=0 := by
  unfold chartGlobalFieldDerivative
  rw [Fin.snoc_last]
  let f := fun q=>chartGlobalField (Fin.snoc b g) (Function.update (Fin.snoc v a) (Fin.last d) q)
    p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t x
  let c := chartGlobalField b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j t x
  have he : f=ᶠ[𝓝 a] fun _=>c := by
    filter_upwards [Ioi_mem_nhds ha] with q hq
    have h : Function.update (Fin.snoc v a) (Fin.last d) q=Fin.snoc (α := fun _=>ℝ) v q := by
      funext k
      refine Fin.lastCases ?_ (fun i=>?_) k <;> simp [Function.update,Fin.castSucc_ne_last]
    unfold f c
    rw [h,p.globalField_snoc_future b v g q t hq.le ht j]
  change deriv f a=0
  rw [he.deriv_eq,deriv_const]

theorem theta_snoc_far (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (g : G) (a τ : ℝ) (ha : -(1/8:ℝ)≤a) (i : Fin d) :
    p.theta (Fin.snoc b g) (Fin.snoc v a) τ i.castSucc=p.theta b v τ i := by
  let S := labelNeighbourhood p.r p.balls b
  let T := labelNeighbourhood p.r p.balls (Fin.snoc b g)
  have hS (i : Fin (d+1)) (x : G) (hx : dist x (b i)<6*p.r) : x∈S := labelNeighbourhood_mem p.r p.balls b i hx
  have hST : S⊆T := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    have hd : dist x (b i)<6*p.r := Metric.mem_ball.mp ((p.balls (b i)).mem_toFinset.mp hx)
    exact labelNeighbourhood_mem p.r p.balls (Fin.snoc b g) i.castSucc (by simpa only [Fin.snoc_castSucc] using hd)
  unfold theta chartGlobalThetaCoefficient
  refine Finset.sum_congr rfl fun j _=>?_
  apply congrArg Neg.neg
  refine integral_congr_ae (Eventually.of_forall fun z=>?_)
  dsimp only
  by_cases hz : z.1∈Icc (-(3/4):ℝ) (-(1/4)) ∧ z.2∈Icc (-(3/4):ℝ) (-(1/4))
  · apply congrArg (fun x : ℝ=>chartCurvatureKernels p.L p.n p.ρ p.J 0 τ j z.1 z.2*x)
    calc _ = globalThetaIntegrand b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls T j i z.1 z.2 := by
          unfold globalThetaIntegrand
          refine Finset.sum_congr rfl fun x _=>Finset.sum_congr rfl fun y _=>?_
          rw [p.globalFieldDerivative_snoc_future b v g a z.1 ha hz.1.2,
            p.globalField_snoc_future b v g a z.2 ha hz.2.2]
      _ = _ := (globalThetaIntegrand_enlarge b v p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls S T hST hS j i z.1 z.2).symm
  · have hh : z.1∉Icc ((0:ℝ)-3/4) (0-1/4) ∨ z.2∉Icc ((0:ℝ)-3/4) (0-1/4) := by
      rw [zero_sub,zero_sub,←not_and_or]
      simpa only [neg_div] using hz
    have hk := chartCurvatureKernels_interior_support p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound 0 τ z.1 z.2 hh j
    rw [hk,zero_mul,zero_mul]

theorem theta_snoc_far_last (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (g : G) (a τ : ℝ) (ha : -(1/8:ℝ)<a) :
    p.theta (Fin.snoc b g) (Fin.snoc v a) τ (Fin.last d)=0 := by
  unfold theta chartGlobalThetaCoefficient
  refine Finset.sum_eq_zero fun j _=>?_
  rw [neg_eq_zero]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun z=>?_
  dsimp only
  by_cases hz : z.1∈Icc (-(3/4):ℝ) (-(1/4)) ∧ z.2∈Icc (-(3/4):ℝ) (-(1/4))
  · unfold globalThetaIntegrand
    simp_rw [p.globalFieldDerivative_snoc_far_last b v g a z.1 ha hz.1.2,zero_mul,mul_zero,Finset.sum_const_zero,mul_zero]
    rfl
  · have hh : z.1∉Icc ((0:ℝ)-3/4) (0-1/4) ∨ z.2∉Icc ((0:ℝ)-3/4) (0-1/4) := by
      rw [zero_sub,zero_sub,←not_and_or]
      simpa only [neg_div] using hz
    rw [chartCurvatureKernels_interior_support p.L_pos p.n_pos p.rho_pos p.rho_bound p.J p.last_bound 0 τ z.1 z.2 hh j,zero_mul]
    rfl


theorem globalFieldDerivative_snoc_future_last (p : CurvatureParameters G) {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (g : G) (a t : ℝ)
    (ha : 0≤a) (ht : t≤ -(1/4:ℝ)) (j : Fin (p.J+1)) (x : G) :
    chartGlobalFieldDerivative (Fin.snoc b g) (Fin.snoc v a) p.r p.L p.n p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls j (Fin.last d) t x=0 :=
  p.globalFieldDerivative_snoc_far_last b v g a t (by linarith) ht j x

theorem theta_snoc_future (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (g : G) (a τ : ℝ) (ha : 0≤a) (i : Fin d) :
    p.theta (Fin.snoc b g) (Fin.snoc v a) τ i.castSucc=p.theta b v τ i :=
  p.theta_snoc_far b v g a τ (by linarith) i

theorem theta_snoc_future_last (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (g : G) (a τ : ℝ) (ha : 0≤a) :
    p.theta (Fin.snoc b g) (Fin.snoc v a) τ (Fin.last d)=0 :=
  p.theta_snoc_far_last b v g a τ (by linarith)

def motionRate (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (τ : ℝ) : ℝ :=
  -(∑ i,p.theta b v τ i)

theorem motionRate_snoc_future (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (g : G) (a τ : ℝ) (ha : 0≤a) :
    p.motionRate (Fin.snoc b g) (Fin.snoc v a) τ=p.motionRate b v τ := by
  unfold motionRate
  rw [Fin.sum_univ_castSucc,p.theta_snoc_future_last b v g a τ ha,add_zero]
  simp_rw [p.theta_snoc_future b v g a τ ha]


theorem motionRate_continuous (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (τ : ℝ) (hτ : |τ|≤1) : Continuous (fun v : Fin d→ℝ=>p.motionRate b v τ) := by
  unfold motionRate
  exact (continuous_finsetSum _ fun i _=>(p.theta_smooth b hτ i).continuous).neg

variable [Group G]

theorem motionRate_translate (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y)
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (g : G) (τ : ℝ) :
    p.motionRate (fun i=>g*b i) v τ=p.motionRate b v τ := by
  unfold motionRate theta
  apply congrArg Neg.neg
  exact Finset.sum_congr rfl fun i _=>chartGlobalThetaCoefficient_relabel b v p.r p.L p.n p.ρ p.CG p.ηstar p.J p.r_pos p.eta_pos p.lambda_pos p.balls 0 τ i (Equiv.mulLeft g) (hdist g)

omit [Group G] in
theorem coeff_axis (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (τ : ℝ) (w : ℤ→ℝ) (i : Fin d) :
    p.coeff τ d b w (i.val:ℤ)=p.theta b (fun k=>w (k.val:ℤ)) τ i := by
  unfold coeff
  rw [dite_eq_left (show 0≤(i.val:ℤ) ∧ (i.val:ℤ)<(d:ℤ) from ⟨by positivity,by exact_mod_cast i.isLt⟩)]
  congr 1

omit [Group G] in
theorem interval_motionRate (p : CurvatureParameters G) {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (g : G) (τ s : ℝ) :
    pulledConnectionCoeff (chartAxes d) (d:ℤ) (p.coeff τ (d+1) (Fin.snoc b g))
        (update (cutCoordinates v) (d:ℤ) s) (d:ℤ)=
      p.motionRate (Fin.snoc b g) (Fin.snoc (fun i=>v i-s) (-s)) τ := by
  unfold pulledConnectionCoeff motionRate
  rw [ite_eq_left rfl]
  have haxes : insert (d:ℤ) (chartAxes d)=chartAxes (d+1) := by
    ext i
    simp [chartAxes,Finset.mem_Ico]
  rw [haxes,axes_range,Finset.sum_image (fun i _ j _ h=>Fin.ext (by exact_mod_cast h))]
  simp_rw [p.coeff_axis]
  have hcoords : (fun i : Fin (d+1)=>moveCuts (chartAxes d) (d:ℤ) (update (cutCoordinates v) (d:ℤ) s) (i.val:ℤ))=
      Fin.snoc (α := fun _=>ℝ) (fun i=>v i-s) (-s) := by
    funext i
    refine Fin.lastCases ?_ (fun k=>?_) i
    · simp [moveCuts]
    · have hk : (k.val:ℤ)≠d := by exact_mod_cast k.isLt.ne
      have hmem : (k.val:ℤ)∈chartAxes d := by simp [chartAxes,Finset.mem_Ico,show (k.val:ℤ)<(d:ℤ) by exact_mod_cast k.isLt]
      simp only [Fin.val_castSucc,Fin.snoc_castSucc,moveCuts,ite_eq_right hk,ite_eq_left hmem,
        update_of_ne hk,update_self,cutCoordinates_axis]
  rw [hcoords]

theorem transportStep_interval_eq (p : CurvatureParameters G) (τ : Set.Icc (0:ℝ) 1)
    (c : FullChart G) (k : IntervalKind) (u : ℝ≥0) :
    c.transportStep (p.connection τ) (.interval k u)=Real.exp (∫ s in (0:ℝ)..(u:ℝ),
      p.motionRate (Fin.snoc c.2.labels 1) (Fin.snoc (fun i=>c.2.cuts i-s) (-s)) τ) := by
  simp only [FullChart.transportStep,transportWeight,logarithmicTransport,timeIntegral,update_self]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [update_idem]
  exact p.interval_motionRate c.2.labels c.2.cuts 1 τ s


def terminalMotionRate (p : CurvatureParameters G) (c : FullChart G) (T τ s : ℝ) : ℝ :=
  p.motionRate c.2.labels (fun i=>c.2.cuts i+T-s) τ

omit [Group G] in
theorem terminalMotionRate_continuous (p : CurvatureParameters G) (c : FullChart G)
    (T τ : ℝ) (hτ : |τ|≤1) : Continuous (p.terminalMotionRate c T τ) :=
  (p.motionRate_continuous c.2.labels τ hτ).comp (continuous_pi fun _=>continuous_const.sub continuous_id)

omit [Group G] in
theorem terminalMotionRate_append (p : CurvatureParameters G) (c : FullChart G)
    (g : G) (u : ℝ≥0) (T τ s : ℝ) :
    p.terminalMotionRate ⟨c.1+1,c.2.append g u⟩ (T+(u:ℝ)) τ s=
      p.motionRate (Fin.snoc c.2.labels g) (Fin.snoc (fun i=>c.2.cuts i+T-s) (T-s)) τ := by
  unfold terminalMotionRate
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun k=>?_) i <;> simp [Chart.append]

end CurvatureParameters

namespace PathCalculus

variable [Group G]

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem FullChart.transportProduct_append (C : ChartConnection G) (c : FullChart G) (l l' : List (SingleLetter G)) :
    c.transportProduct C (l++l')=c.transportProduct C l*((c.terminal l).transportProduct C l') := by
  induction l generalizing c with
  | nil => simp [FullChart.transportProduct,FullChart.terminal]
  | cons a l ih =>
      rw [List.cons_append,FullChart.transportProduct,ih,FullChart.transportProduct,FullChart.terminal_cons,mul_assoc]

omit [Group G] [DecidableEq G] [PseudoMetricSpace G] in
theorem elapsed_nonnegative (l : List (SingleLetter G)) : 0≤elapsed l := by
  induction l with
  | nil => simp [elapsed]
  | cons a l ih =>
    have ha : 0≤a.duration := by cases a <;> simp [SingleLetter.duration]
    exact add_nonneg ha ih

omit [Group G] [DecidableEq G] [PseudoMetricSpace G] in
theorem elapsed_append_singleton (l : List (SingleLetter G)) (a : SingleLetter G) :
    elapsed (l++[a])=elapsed l+a.duration := by simp [elapsed]

end PathCalculus

namespace CurvatureParameters

variable [Group G]

private theorem terminalMotionRate_interval_append (p : CurvatureParameters G)
    (τ : Set.Icc (0:ℝ) 1) (c : FullChart G) (T : ℝ) (hT : 0 ≤ T) (k : IntervalKind) (u : ℝ≥0) :
    (∫ s in (0:ℝ)..T,p.terminalMotionRate c T τ s)+
      (∫ s in (0:ℝ)..(u:ℝ),p.motionRate (Fin.snoc c.2.labels 1) (Fin.snoc (fun i=>c.2.cuts i-s) (-s)) τ)=
    ∫ s in (0:ℝ)..(T+(u:ℝ)),p.terminalMotionRate (c.next (.interval k u)) (T+(u:ℝ)) τ s := by
  have hτ : |(τ:ℝ)|≤1 := by rw [abs_of_nonneg τ.property.1]; exact τ.property.2
  let R := p.terminalMotionRate (c.next (.interval k u)) (T+(u:ℝ)) τ
  change (∫ s in (0:ℝ)..T,p.terminalMotionRate c T τ s)+
    (∫ s in (0:ℝ)..(u:ℝ),p.motionRate (Fin.snoc c.2.labels 1) (Fin.snoc (fun i=>c.2.cuts i-s) (-s)) τ)=
    ∫ s in (0:ℝ)..(T+(u:ℝ)),R s
  have hR : Continuous R := p.terminalMotionRate_continuous _ _ _ hτ
  have h₀ : (∫ s in (0:ℝ)..T,p.terminalMotionRate c T τ s)=∫ s in (0:ℝ)..T,R s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hT] at hs
    unfold R
    change _=p.terminalMotionRate ⟨c.1+1,c.2.append 1 u⟩ (T+(u:ℝ)) τ s
    rw [p.terminalMotionRate_append,p.motionRate_snoc_future _ _ _ _ _ (sub_nonneg.mpr hs.2)]
    rfl
  have h₁ : (∫ s in (0:ℝ)..(u:ℝ),p.motionRate (Fin.snoc c.2.labels 1) (Fin.snoc (fun i=>c.2.cuts i-s) (-s)) τ)=
    ∫ s in T..(T+(u:ℝ)),R s := by
    have hshift := intervalIntegral.integral_comp_add_right (f:=R) (a:=0) (b:=(u:ℝ)) T
    rw [zero_add] at hshift
    rw [show T+(u:ℝ)=(u:ℝ)+T by ring,←hshift]
    apply intervalIntegral.integral_congr
    intro s _
    unfold R
    change _=p.terminalMotionRate ⟨c.1+1,c.2.append 1 u⟩ (T+(u:ℝ)) τ (s+T)
    rw [p.terminalMotionRate_append]
    apply congrArg (fun w : Fin (c.1+1)→ℝ=>p.motionRate (Fin.snoc c.2.labels 1) w τ)
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i <;> simp
  rw [h₀,h₁,intervalIntegral.integral_add_adjacent_intervals (hR.intervalIntegrable _ _) (hR.intervalIntegrable _ _)]

theorem transportProduct_eq_exp (p : CurvatureParameters G)
    (hdist : ∀ g x y : G,dist (g*x) (g*y)=dist x y) (τ : Set.Icc (0:ℝ) 1)
    (c : FullChart G) (l : List (SingleLetter G)) :
    c.transportProduct (p.connection τ) l=
      Real.exp (∫ s in (0:ℝ)..elapsed l,p.terminalMotionRate (c.terminal l) (elapsed l) τ s) := by
  induction l using List.reverseRecOn with
  | nil => simp [FullChart.transportProduct,elapsed]
  | append_singleton l a ih =>
    rw [FullChart.transportProduct_append,ih,FullChart.terminal_append,elapsed_append_singleton]
    let c₀ := c.terminal l
    let T := elapsed l
    have hT : 0≤T := elapsed_nonnegative _
    change Real.exp (∫ s in (0:ℝ)..T,p.terminalMotionRate c₀ T τ s)*
        (c₀.transportStep (p.connection τ) a*1)=
      Real.exp (∫ s in (0:ℝ)..(T+a.duration),p.terminalMotionRate (c₀.next a) (T+a.duration) τ s)
    rw [mul_one]
    cases a with
    | curvature => simp [FullChart.next,FullChart.transportStep,SingleLetter.duration]
    | translate g =>
      simp only [FullChart.transportStep,mul_one,SingleLetter.duration,add_zero]
      apply congrArg Real.exp
      apply intervalIntegral.integral_congr
      intro s _
      exact (p.motionRate_translate hdist c₀.2.labels (fun i=>c₀.2.cuts i+T-s) g⁻¹ τ).symm
    | interval k u =>
      rw [p.transportStep_interval_eq,←Real.exp_add]
      apply congrArg Real.exp
      exact p.terminalMotionRate_interval_append τ c₀ T hT k u

end CurvatureParameters

end
end Novikov
