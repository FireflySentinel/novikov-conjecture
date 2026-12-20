module

public import NovikovDefinitions.Transport

public import NovikovDefinitions.Curvature

public import Novikov.ScoresTransport
public import Novikov.Curvature.Density
public import Novikov.Curvature.TimeKernel
public import Novikov.Curvature.WindowMeasure
public import Novikov.Curvature.GlobalChart
public import Novikov.PathCore

@[expose] public section

open scoped BigOperators ContDiff Matrix
open MeasureTheory Finset Filter

namespace Novikov

noncomputable section

theorem transportBump_square (t : ℝ) : (transportBump t)^2=Cdf.mu t := by
  unfold transportBump Cdf.mu
  rw [div_pow,Real.sq_sqrt Cdf.bumpSquareMass_pos.le]

theorem transportBump_smooth : ContDiff ℝ ∞ transportBump := Cdf.muB.contDiff.div_const _

theorem transportBump_support (t : ℝ) (ht : 1< |t|) : transportBump t=0 := by
  have h : (transportBump t)^2=0 := (transportBump_square t).trans (Cdf.mu_zero ht.le)
  nlinarith

theorem transportBump_mass : ∫ t,(transportBump t)^2=1 := by
  simp_rw [transportBump_square]
  exact Cdf.mu_int

theorem transportBump_scale_square {d : ℝ} (hd : 0<d) (t : ℝ) :
    (scoreScaleSquareRoot transportBump d t)^2=Cdf.mo d t := by
  unfold scoreScaleSquareRoot Cdf.mo
  rw [div_pow,Real.sq_sqrt hd.le,transportBump_square,div_eq_mul_inv,mul_comm]

theorem scoreScalarConvolve_transportBump {d : ℝ} (hd : 0<d) (F : ℝ→ℝ) (t : ℝ) :
    scoreScalarConvolve (scoreSquareDensity (scoreScaleSquareRoot transportBump d) 0) F t =
      Cdf.cv d F t := by
  unfold scoreScalarConvolve scoreSquareDensity
  have hψ : Continuous (scoreScaleSquareRoot transportBump d) :=
    (scoreScaleSquareRoot_smooth _ transportBump_smooth d).continuous
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop : Measurable (fun a : ℝ=>ENNReal.ofReal ((scoreScaleSquareRoot transportBump d (0-a))^2)))]
  · simp only [smul_eq_mul,transportBump_scale_square hd,ENNReal.toReal_ofReal (Cdf.mo_nonneg hd _)]
    rw [Cdf.cv_eq]
    let f := fun w=>Cdf.mo d (t-w)*F w
    have h := (measurePreserving_add_left volume t).integral_comp (measurableEmbedding_addLeft t) f
    have he : (fun a=>Cdf.mo d (0-a)*F (t+a))=fun a=>f (t+a) := by
      funext a
      dsimp [f]
      rw [show t-(t+a)=0-a by ring]
    rw [he]
    exact h
  · exact Eventually.of_forall fun _=>ENNReal.ofReal_lt_top



theorem scoreChartCuts_sorted {G : Type*} {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (hv : Monotone v) : (scoreChartCuts b v).Pairwise (fun a b=>a.1≤b.1) := by
  unfold scoreChartCuts
  rw [List.pairwise_ofFn]
  exact fun _ _ h=>hv h.le

theorem scoreChart_indicator {G : Type*} [DecidableEq G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v) (t : ℝ) (g : G)
    (hne : ∀ i,v i≠t) :
    labelDelta (scorePathValue t (b 0) (scoreChartCuts b v)) g=
      smoothedProbability Cdf.heav b v t g := by
  induction d with
  | zero => simp [scoreChartCuts,scorePathValue,smoothedProbability]
  | succ d ih =>
    let b' : Fin (d+1)→G := fun i=>b i.succ
    let v' : Fin d→ℝ := fun i=>v i.succ
    have htail := ih b' v' (fun i j hij=>hv (Fin.succ_le_succ_iff.mpr hij)) (fun i=>hne i.succ)
    have he : scoreChartCuts b v=(v 0,b 1)::scoreChartCuts b' v' := by
      unfold scoreChartCuts b' v'
      rw [List.ofFn_succ]
      rfl
    rw [he]
    simp only [scorePathValue]
    by_cases h : v 0≤t
    · have ht : v 0<t := lt_of_le_of_ne h (hne 0)
      simp only [ite_eq_left h]
      have hfirst : Cdf.heav (t-v 0)=1 := by simp [Cdf.heav,sub_pos.mpr ht]
      rw [show b 1=b' 0 by rfl,htail]
      unfold smoothedProbability
      rw [Fin.sum_univ_succ]
      simp only [hfirst,mul_one,b',v',Fin.castSucc_zero,Fin.succ_castSucc]
      ring
    · have hfirst : ∀ i, Cdf.heav (t-v i)=0 := by
        intro i
        have hle : v 0≤v i := hv (Fin.zero_le i)
        simp [Cdf.heav,show ¬0<t-v i by linarith]
      simp [h,smoothedProbability,hfirst]

theorem scoreChart_smoothedProbability_cv {G : Type*} [DecidableEq G] {d : ℕ} (b : Fin (d+1)→G)
    (v : Fin d→ℝ) (F : ℝ→ℝ) {a ρ : ℝ} (hF : Cdf.Dist F a) (hρ : 0<ρ) (t : ℝ) (g : G) :
    Cdf.cv ρ (fun t=>smoothedProbability F b v t g) t =
      smoothedProbability (Cdf.cv ρ F) b v t g := by
  let D := fun i : Fin d=>labelDelta (b i.succ) g-labelDelta (b i.castSucc) g
  let z := labelDelta (b 0) g
  have hf (i : Fin d) : Integrable (fun w=>Cdf.mo ρ w * F (t-v i-w)) :=
    hF.mul_int (Cdf.mo_integrable hρ) _
  have hInt (i : Fin d) : Integrable (fun w=>Cdf.mo ρ w * (D i*F (t-w-v i))) := by
    convert (hf i).const_mul (D i) using 1
    funext w
    rw [show t-w-v i=t-v i-w by ring]
    ring
  have hconst : Integrable (fun w=>Cdf.mo ρ w*z) := (Cdf.mo_integrable hρ).mul_const _
  unfold Cdf.cv smoothedProbability
  change (∫ w,Cdf.mo ρ w*(z+∑ i,D i*F (t-w-v i)))=
    z+∑ i,D i*(∫ w,Cdf.mo ρ w*F (t-v i-w))
  simp_rw [mul_add,Finset.mul_sum]
  rw [integral_add hconst (integrable_finsetSum _ (fun i _=>hInt i)),integral_mul_const,
    Cdf.mo_int hρ,one_mul,integral_finsetSum _ (fun i _=>hInt i)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←integral_const_mul]
  congr 1
  funext w
  rw [show t-w-v i=t-v i-w by ring]
  ring

theorem scoreChartProbability_zero {G : Type*} [DecidableEq G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (δ : ℕ→ℝ) (hδ : ∀ j,0<δ j) (t : ℝ) (g : G) :
    scorePathProbability (b 0) (scoreChartCuts b v)
      (scoreSquareDensity (scoreScaleSquareRoot transportBump (δ 0)) 0) t g=
        smoothedProbability (Cdf.cdf δ 0) b v t g := by
  have he : scorePathProbability (b 0) (scoreChartCuts b v)
      (scoreSquareDensity (scoreScaleSquareRoot transportBump (δ 0)) 0) t g=
      Cdf.cv (δ 0) (fun w=>labelDelta (scorePathValue w (b 0) (scoreChartCuts b v)) g) t :=
    scoreScalarConvolve_transportBump (hδ 0)
      (fun w=>labelDelta (scorePathValue w (b 0) (scoreChartCuts b v)) g) t
  rw [he]
  have ha : ∀ᵐ w ∂(volume : Measure ℝ),∀ i,v i≠t-w := by
    rw [ae_all_iff]
    intro i
    filter_upwards [volume.ae_ne (t-v i)] with w hw
    exact fun h=>hw (by linarith)
  have heq : Cdf.cv (δ 0) (fun w=>labelDelta (scorePathValue w (b 0) (scoreChartCuts b v)) g) t =
      Cdf.cv (δ 0) (fun w=>smoothedProbability Cdf.heav b v w g) t := by
    unfold Cdf.cv
    apply integral_congr_ae
    filter_upwards [ha] with w hw
    rw [scoreChart_indicator b v hv (t-w) g hw]
  rw [heq,scoreChart_smoothedProbability_cv b v Cdf.heav Cdf.heav_dist (hδ 0),←Cdf.cdf_zero]

theorem scoreChartProbability_all {G : Type*} [DecidableEq G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (δ : ℕ→ℝ) (hδ : ∀ j,0<δ j) (j : ℕ) (t : ℝ) (g : G) :
    scoreAverages (scoreScaleMeasures transportBump δ)
      (scorePathProbability (b 0) (scoreChartCuts b v) (scoreSquareDensity
        (scoreScaleSquareRoot transportBump (δ 0)) 0)) j t g =
      smoothedProbability (Cdf.cdf δ j) b v t g := by
  induction j generalizing t with
  | zero => exact scoreChartProbability_zero b v hv δ hδ t g
  | succ j ih =>
    simp only [scoreAverages,scoreVectorConvolve,scoreScaleMeasures]
    have he : (fun t=>scoreAverages (scoreScaleMeasures transportBump δ)
        (scorePathProbability (b 0) (scoreChartCuts b v) (scoreSquareDensity
          (scoreScaleSquareRoot transportBump (δ 0)) 0)) j t g)
          =fun t=>smoothedProbability (Cdf.cdf δ j) b v t g := funext ih
    rw [he,scoreScalarConvolve_transportBump (hδ (j+1)),scoreChart_smoothedProbability_cv b v (Cdf.cdf δ j)
      (Cdf.cdf_dist' hδ j) (hδ (j+1)),←Cdf.cdf_succ]

theorem scoreSquareDensity_transportBump_eq_window {d : ℝ} (hd : 0<d) :
    scoreSquareDensity (scoreScaleSquareRoot transportBump d) 0=windowDensity d := by
  unfold scoreSquareDensity windowDensity
  congr 1
  funext t
  rw [transportBump_scale_square hd,zero_sub,Cdf.mo_even]

theorem scoreScaleMeasures_transportBump_eq_window (δ : ℕ→ℝ) (hδ : ∀ j,0<δ j) (j : ℕ) :
    scoreScaleMeasures transportBump δ j=windowDensity (δ j) :=
  scoreSquareDensity_transportBump_eq_window (hδ j)

theorem curvatureWindowAux_eq_score (δ : ℕ→ℝ) (hδ : ∀ j,0<δ j)
    (J : ℕ) {ρ : ℝ} (hρ : 0<ρ) (k : ℕ) (hk : k≤J) :
    let δ' := fun j=>if j≤J then δ j else ρ
    let Q := scoreScaleMeasures transportBump δ
    let Pstar := scoreSquareDensity (scoreScaleSquareRoot transportBump ρ) 0
    curvatureWindowAux δ' (J+1) (k+1)=
      scoreTimeTranslate (scoreWindowAux Q J Pstar k) (-1/2) := by
  intro δ' Q Pstar
  induction k with
  | zero =>
    let : IsProbabilityMeasure (scoreSquareDensity (scoreScaleSquareRoot transportBump ρ) 0) :=
      scoreScaleMeasures_probability transportBump transportBump_smooth transportBump_support
        transportBump_mass (fun _=>ρ) (fun _=>hρ) 0
    simp only [curvatureWindowAux,scoreWindowAux,Nat.sub_zero,δ',show ¬J+1≤J by omega,ite_false]
    rw [←scoreSquareDensity_transportBump_eq_window hρ,Measure.dirac_conv]
    rfl
  | succ k ih =>
    let : IsProbabilityMeasure (Q (J-k)) := scoreScaleMeasures_probability transportBump
      transportBump_smooth transportBump_support transportBump_mass δ hδ (J-k)
    rw [curvatureWindowAux,ih (by omega),scoreWindowAux,scoreTimeTranslate_convolution]
    · have he : δ' (J+1-(k+1))=δ (J-k) := by
        dsimp [δ']; rw [show J+1-(k+1)=J-k by omega,ite_eq_left (by omega)]
      rw [he,←scoreScaleMeasures_transportBump_eq_window δ hδ]
      rfl

theorem curvatureWindows_eq_score (δ : ℕ→ℝ) (hδ : ∀ j,0<δ j)
    (J : ℕ) {ρ : ℝ} (hρ : 0<ρ) (j : ℕ) (hj : j<J) :
    let δ' := fun j=>if j≤J then δ j else ρ
    let Q := scoreScaleMeasures transportBump δ
    let Pstar := scoreSquareDensity (scoreScaleSquareRoot transportBump ρ) 0
    curvatureWindows δ' (J+1) (j+1)=scoreTimeTranslate (scoreWindows Q J Pstar (j+1)) (-1/2) := by
  unfold curvatureWindows scoreWindows
  rw [show J+1-(j+1)=J-(j+1)+1 by omega]
  exact curvatureWindowAux_eq_score δ hδ J hρ (J-(j+1)) (Nat.sub_le _ _)

theorem timeKernel_translate (P : Measure ℝ) (φ : ℝ→ℝ) (hφ : Continuous φ)
    (s t u : ℝ) :
    timeKernel (scoreTimeTranslate P s) φ t u=timeKernel P φ (t-s) (u-s) := by
  let F := fun a v : ℝ=>((if v<t ∧ t<u then (1:ℝ) else 0) -
    (if u<t ∧ t<v then 1 else 0))*φ (a-u)*φ (a-v)
  have hF : Measurable (Function.uncurry F) := by
    unfold F Function.uncurry
    have h1 : MeasurableSet {p : ℝ×ℝ | p.2<t ∧ t<u} := by
      by_cases h : t<u
      · simpa [h] using (measurableSet_lt (measurable_snd : Measurable (Prod.snd : ℝ×ℝ→ℝ)) measurable_const :
          MeasurableSet {p : ℝ×ℝ | p.2<t})
      · simp [h]
    have h2 : MeasurableSet {p : ℝ×ℝ | u<t ∧ t<p.2} := by
      by_cases h : u<t
      · simpa [h] using (measurableSet_lt measurable_const (measurable_snd : Measurable (Prod.snd : ℝ×ℝ→ℝ)) :
          MeasurableSet {p : ℝ×ℝ | t<p.2})
      · simp [h]
    apply Measurable.mul _ (hφ.measurable.comp (measurable_fst.sub measurable_snd))
    apply Measurable.mul _ (hφ.measurable.comp (measurable_fst.sub measurable_const))
    exact (measurable_const.piecewise h1 measurable_const).sub (measurable_const.piecewise h2 measurable_const)
  have hF' : Measurable (fun a=>∫ v,F a v) := hF.stronglyMeasurable.integral_prod_right'.measurable
  unfold timeKernel scoreTimeTranslate
  change (∫ a,(∫ v,F a v) ∂P.map (fun t=>s+t))=_
  rw [integral_map (by fun_prop : AEMeasurable (fun t : ℝ=>s+t) P) hF'.aestronglyMeasurable]
  congr 1
  funext a
  let f := fun v=>((if v<t-s ∧ t-s<u-s then (1:ℝ) else 0)-
    (if u-s<t-s ∧ t-s<v then 1 else 0))*φ (a-(u-s))*φ (a-v)
  have he : (fun v=>F (s+a) (s+v))=f := by
    funext v
    unfold F f
    rw [show s+a-u=a-(u-s) by ring,show s+a-(s+v)=a-v by ring]
    have h1 : (s+v<t ∧ t<u)↔(v<t-s∧t-s<u-s) := by constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    have h2 : (u<t ∧ t<s+v)↔(u-s<t-s∧t-s<v) := by constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    simp [h1,h2]
  change (∫ v,F (s+a) v)=∫ v,f v
  rw [←he]
  exact ((measurePreserving_add_left volume s).integral_comp (measurableEmbedding_addLeft s) (F (s+a))).symm

theorem chartGlobalProbability_eq_scoreGlobalAverages {G : Type*} [DecidableEq G] [PseudoMetricSpace G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (δ : ℕ→ℝ) (hδ : ∀ j,0<δ j) (j : ℕ) (t : ℝ) :
    chartGlobalProbability (Cdf.cdf δ j) b v t=
      scoreGlobalAverages (b 0) (scoreChartCuts b v) (scoreScaleMeasures transportBump δ)
        (scoreSquareDensity (scoreScaleSquareRoot transportBump (δ 0)) 0) j t := by
  ext g
  rw [chartGlobalProbability_apply,scoreGlobalAverages_apply]
  exact (scoreChartProbability_all b v hv δ hδ j t g).symm

theorem scoreChartLabels_eq_image {G : Type*} [DecidableEq G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) :
    scorePathLabels (b 0) (scoreChartCuts b v)=univ.image b := by
  ext g
  simp only [scorePathLabels,mem_insert,List.mem_toFinset,List.mem_map,scoreChartCuts,List.mem_ofFn,
    mem_image,mem_univ,true_and]
  constructor
  · rintro (h|⟨p,⟨i,rfl⟩,rfl⟩)
    · exact ⟨0,h.symm⟩
    · exact ⟨i.succ,rfl⟩
  · rintro ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i => exact Or.inr ⟨(v i,b i.succ),⟨i,rfl⟩,rfl⟩

theorem chartGlobalField_early_eq_score {G : Type*} [DecidableEq G] [PseudoMetricSpace G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {r L n CG η : ℝ} (hL : 0<L) (hn : 0<n) (hr : 0<r) (hη : 0<η)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (J : ℕ)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2)) (j : Fin J) (t : ℝ) :
    let μ := scoreGlobalAverages (b 0) (scoreChartCuts b v)
      (scoreScaleMeasures transportBump (scoreDyadicScale L n))
      (scoreSquareDensity (scoreScaleSquareRoot transportBump (L/n)) 0)
    let hLam : ∀ j,0≤ scoreScheduledLambda CG r η j := fun j=>by
      simpa only [scoreScheduledLambda,add_comm (j:ℝ) 2] using (hlam j).le
    chartGlobalField b v r L n CG η J hr (fun _=>by positivity) hlam hballs j.castSucc t=
      scoreGlobalEarlyVector hr hη (scoreScheduledLambda CG r η) hLam hballs μ j.val t := by
  intro μ hLam
  have hd (j : ℕ) : 0<dyadicRadius L n j := by unfold dyadicRadius; positivity
  simp only [chartGlobalField,Fin.lastCases_castSucc,scoreGlobalEarlyVector]
  have he := chartGlobalProbability_eq_scoreGlobalAverages b v hv (dyadicRadius L n) hd j.val t
  have hzero : dyadicRadius L n 0=L/n := by simp [dyadicRadius]
  rw [hzero] at he
  rw [he]
  unfold scoreScheduledLambda
  simp only [add_comm (2:ℝ) (j.val:ℝ)]
  rfl

theorem chartGlobalField_final_eq_score {G : Type*} [DecidableEq G] [PseudoMetricSpace G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {r L n CG η : ℝ} (hL : 0<L) (hn : 0<n) (hr : 0<r) (hη : 0<η)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (J : ℕ)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2)) (t : ℝ) :
    let μ := scoreGlobalAverages (b 0) (scoreChartCuts b v)
      (scoreScaleMeasures transportBump (scoreDyadicScale L n))
      (scoreSquareDensity (scoreScaleSquareRoot transportBump (L/n)) 0)
    let S := scorePathCentres r hballs (b 0) (scoreChartCuts b v)
    chartGlobalField b v r L n CG η J hr (fun _=>by positivity) hlam hballs (Fin.last J) t=
      scoreGlobalFinalVector r S (μ J t) := by
  intro μ S
  have hd (j : ℕ) : 0<dyadicRadius L n j := by unfold dyadicRadius; positivity
  simp only [chartGlobalField,Fin.lastCases_last]
  have he := chartGlobalProbability_eq_scoreGlobalAverages b v hv (dyadicRadius L n) hd J t
  have hzero : dyadicRadius L n 0=L/n := by simp [dyadicRadius]
  rw [hzero] at he
  rw [he]
  have hS (i k : G) (hk : μ J t k≠0) (hi : dist i k<6*r) : i∈S :=
    scorePathCentres_contains hballs _ _ i k
      (scoreGlobalAverages_support _ _ _ _ _ _ (Finsupp.mem_support_iff.mpr hk)) hi
  have hμS (t : ℝ) : (μ J t).support⊆S :=
    (scoreGlobalAverages_support _ _ _ _ _ _).trans (scorePathCentres_labels hr hballs _ _)
  change globalTerminalVector r hballs (μ J t)=_
  rw [globalTerminalVector_restrict r hr hballs (μ J t) S hS,
    scoreGlobalFinalVector_restrict r S (μ J) hμS]
  rfl

theorem chartProbability_shift {G : Type*} [DecidableEq G] {d : ℕ}
    (F : ℝ→ℝ) (b : Fin (d+1)→G) (v : Fin d→ℝ) (s t : ℝ) :
    smoothedProbability F b (fun i=>v i-s) t=smoothedProbability F b v (t+s) := by
  funext g
  unfold smoothedProbability
  simp only [show ∀ i,t-(v i-s)=t+s-v i by intro; ring]

theorem chartCurvatureFields_sub_shift {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (r L n CG η : ℝ) (J : ℕ)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2) (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (g : G) (s t : ℝ) :
    chartCurvatureFields b r L n CG η J hη hlam j g ((fun i=>v i-s),t)=
      chartCurvatureFields b r L n CG η J hη hlam j g (v,t+s) := by
  refine Fin.lastCases ?_ (fun k=>?_) j
  · simp only [chartCurvatureFields,Fin.lastCases_last,chartProbability_shift]
  · simp only [chartCurvatureFields,Fin.lastCases_castSucc,chartScoreField,chartProbability_shift]

theorem jointCutDerivative_motion {d : ℕ} (Y : ((Fin d→ℝ)×ℝ)→ℝ)
    (hY : ContDiff ℝ 1 Y) (v : Fin d→ℝ) (t : ℝ)
    (hshift : ∀ s,Y ((fun i=>v i-s),t)=Y (v,t+s)) :
    (∑ i,jointCutDerivative Y v t (cutBasis i))=
      -deriv (fun s=>Y (v,s)) t := by
  let e : Fin d→ℝ := fun _=>1
  have hsum : ∑ i : Fin d,cutBasis i=e := by
    funext j
    simp [cutBasis,e,Finset.sum_apply,Pi.single_apply]
  let D := fderiv ℝ Y (v,t)
  have hline : HasDerivAt (fun s : ℝ=>((fun i=>v i-s),t)) (-e,0) 0 := by
    apply HasDerivAt.prodMk
    · apply hasDerivAt_pi.mpr
      intro i
      have h := (hasDerivAt_const (0:ℝ) (v i)).sub (hasDerivAt_id 0)
      convert h using 1
      · funext x; rfl
      · simp [e,Pi.neg_apply]
    · exact hasDerivAt_const _ _
  have hleft := (hY.differentiable (by simp) (v,t)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hh : (fun s : ℝ=>Y ((fun i=>v i-s),t))=fun s=>Y (v,t+s) := funext hshift
  have htime : HasDerivAt (fun s=>Y (v,s)) (D (0,1)) t := by
    have hd : HasDerivAt (fun s : ℝ=>(v,s)) (0,1) t :=
      (hasDerivAt_const t v).prodMk (hasDerivAt_id t)
    exact (hY.differentiable (by simp) (v,t)).hasFDerivAt.comp_hasDerivAt t hd
  have hright := htime.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add t) (by simp)
  have he : D (-e,0)=D (0,1) := by
    have hleft' : HasDerivAt (fun s=>Y (v,t+s)) (D (-e,0)) 0 := by
      simpa only [Function.comp_def,sub_zero] using (hh ▸ hleft)
    have hright' : HasDerivAt (fun s=>Y (v,t+s)) (D (0,1)) 0 := by
      simpa only [Function.comp_def,id_eq,add_zero,zero_add,mul_one] using hright
    exact hleft'.unique hright'
  unfold jointCutDerivative
  change (∑ i,D (cutBasis i,0))=_
  have hs : (∑ i : Fin d,(cutBasis i,(0:ℝ)))=(e,0) := by
    apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum,hsum]
  rw [←map_sum,hs,htime.deriv,←he]
  rw [show (-e,(0:ℝ))=-(e,(0:ℝ)) by simp,map_neg,neg_neg]

def motionSign (t u v : ℝ) : ℝ :=
  (if v<t∧t<u then 1 else 0)-(if u<t∧t<v then 1 else 0)

theorem motionSign_abs (t u v : ℝ) : |motionSign t u v|≤1 := by
  unfold motionSign
  split_ifs <;> norm_num

theorem motionSign_integral (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) (u v : ℝ) :
    (∫ t,motionSign t u v*deriv f t)=f u-f v := by
  have hFTC (a b : ℝ) : (∫ t in a..b,deriv f t)=f b-f a :=
    intervalIntegral.integral_deriv_eq_sub
      (fun t _=>(hf.differentiable (by simp)).differentiableAt)
      ((hf.continuous_deriv le_rfl).intervalIntegrable _ _)
  rcases le_total v u with h|h
  · have he : (fun t=>motionSign t u v*deriv f t)=
        (Set.Ioo v u).indicator (deriv f) := by
      funext t
      unfold motionSign
      by_cases ht : t∈Set.Ioo v u
      · simp [ht.1,ht.2,show ¬(u<t∧t<v) by intro H; linarith [ht.1,ht.2,H.1,H.2]]
      · have h' : ¬(v<t∧t<u) := ht
        simp [h',show ¬(u<t∧t<v) by intro H; linarith [H.1,H.2]]
    rw [he,integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le h,hFTC]
  · have he : (fun t=>motionSign t u v*deriv f t)=
        fun t=>-((Set.Ioo u v).indicator (deriv f) t) := by
      funext t
      unfold motionSign
      by_cases ht : t∈Set.Ioo u v
      · simp [ht.1,ht.2,show ¬(v<t∧t<u) by intro H; linarith [ht.1,ht.2,H.1,H.2]]
      · have h' : ¬(u<t∧t<v) := ht
        simp [h',show ¬(v<t∧t<u) by intro H; linarith [H.1,H.2]]
    rw [he,integral_neg,integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,
      ←intervalIntegral.integral_of_le h,hFTC]
    ring

def motionKernelIntegrand (φ f g : ℝ→ℝ) (p : (ℝ×ℝ)×(ℝ×ℝ)) : ℝ :=
  motionSign p.1.1 p.1.2 p.2.2*φ (p.2.1-p.1.2)*φ (p.2.1-p.2.2)*deriv f p.1.1*g p.1.2

theorem motionKernelIntegrand_integrable (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ f g : ℝ→ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) {R ρ : ℝ}
    (_hR : 0≤R) (_hρ : 0≤ρ) (hP : ∀ᵐ a ∂P,|a|≤R) (hφs : ∀ a,ρ< |a|→φ a=0) :
    Integrable (motionKernelIntegrand φ f g) ((volume.prod volume).prod (P.prod volume)) := by
  let B := R+ρ
  let I := Set.Icc (-B) B
  let E : Set ((ℝ×ℝ)×(ℝ×ℝ)) := (I ×ˢ I) ×ˢ ((Set.univ : Set ℝ) ×ˢ I)
  let m : Measure ((ℝ×ℝ)×(ℝ×ℝ)) := (volume.prod volume).prod (P.prod volume)
  have hI : MeasurableSet I := measurableSet_Icc
  have hE : MeasurableSet E := (hI.prod hI).prod (MeasurableSet.univ.prod hI)
  have hIvol : volume I≠⊤ := isCompact_Icc.measure_lt_top.ne
  have hEvol : m E≠⊤ := by
    unfold m E
    rw [Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,measure_univ,one_mul]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hIvol hIvol) hIvol
  obtain ⟨Cφ,hCφ⟩ := hφc.exists_bound_of_continuous hφ
  obtain ⟨Cf,hCf⟩ := (isCompact_Icc (a:=-B) (b:=B)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  obtain ⟨Cg,hCg⟩ := (isCompact_Icc (a:=-B) (b:=B)).exists_bound_of_continuousOn hg.continuousOn
  let C := 1*(max 0 Cφ)*(max 0 Cφ)*(max 0 Cf)*(max 0 Cg)
  have hC : 0≤C := by dsimp [C]; positivity
  have hdom : Integrable (E.indicator (fun _=>C)) m :=
    (integrable_indicator_iff hE).2 (integrableOn_const hEvol)
  have hm : Measurable (motionKernelIntegrand φ f g) := by
    unfold motionKernelIntegrand motionSign
    have h1 : MeasurableSet {p : (ℝ×ℝ)×(ℝ×ℝ) | p.2.2<p.1.1∧p.1.1<p.1.2} :=
      (measurableSet_lt measurable_snd.snd measurable_fst.fst).inter
        (measurableSet_lt measurable_fst.fst measurable_fst.snd)
    have h2 : MeasurableSet {p : (ℝ×ℝ)×(ℝ×ℝ) | p.1.2<p.1.1∧p.1.1<p.2.2} :=
      (measurableSet_lt measurable_fst.snd measurable_fst.fst).inter
        (measurableSet_lt measurable_fst.fst measurable_snd.snd)
    have hs : Measurable (fun p : (ℝ×ℝ)×(ℝ×ℝ)=>
        ((if p.2.2<p.1.1∧p.1.1<p.1.2 then (1:ℝ) else 0)-
          (if p.1.2<p.1.1∧p.1.1<p.2.2 then 1 else 0))) :=
      (measurable_const.piecewise h1 measurable_const).sub
        (measurable_const.piecewise h2 measurable_const)
    exact (((hs.mul (hφ.measurable.comp (measurable_snd.fst.sub measurable_fst.snd))).mul
      (hφ.measurable.comp (measurable_snd.fst.sub measurable_snd.snd))).mul
      ((hf.continuous_deriv le_rfl).measurable.comp measurable_fst.fst)).mul
      (hg.measurable.comp measurable_fst.snd)
  apply hdom.mono' hm.aestronglyMeasurable
  have ha : ∀ᵐ p ∂m,|p.2.1|≤R := by
    unfold m
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    refine Eventually.of_forall fun _=>?_
    rw [Measure.ae_prod_iff_ae_ae (by measurability)]
    filter_upwards [hP] with a ha
    exact Eventually.of_forall fun _=>ha
  filter_upwards [ha] with p hp
  have hbound : ‖motionKernelIntegrand φ f g p‖≤ E.indicator (fun _=>C) p := by
    by_cases hz : motionKernelIntegrand φ f g p=0
    · rw [hz,norm_zero]
      exact Set.indicator_nonneg (fun _ _=>hC) _
    · have hpφu : φ (p.2.1-p.1.2)≠0 := by
        intro h
        apply hz
        simp [motionKernelIntegrand,h]
      have hpφv : φ (p.2.1-p.2.2)≠0 := by
        intro h
        apply hz
        simp [motionKernelIntegrand,h]
      have hu' : |p.2.1-p.1.2|≤ρ := le_of_not_gt fun h=>hpφu (hφs _ h)
      have hv' : |p.2.1-p.2.2|≤ρ := le_of_not_gt fun h=>hpφv (hφs _ h)
      have hu : p.1.2∈I := by
        have hh := (abs_le.mp hp) 
        have hh' := abs_le.mp hu'
        exact ⟨by dsimp [I,B]; linarith,by dsimp [I,B]; linarith⟩
      have hv : p.2.2∈I := by
        have hh := abs_le.mp hp
        have hh' := abs_le.mp hv'
        exact ⟨by dsimp [I,B]; linarith,by dsimp [I,B]; linarith⟩
      have hsign : motionSign p.1.1 p.1.2 p.2.2≠0 := by
        intro h
        apply hz
        simp [motionKernelIntegrand,h]
      have ht : p.1.1∈I := by
        unfold motionSign at hsign
        by_cases h : p.2.2<p.1.1∧p.1.1<p.1.2
        · exact ⟨by linarith [hv.1,h.1],by linarith [hu.2,h.2]⟩
        · by_cases h' : p.1.2<p.1.1∧p.1.1<p.2.2
          · exact ⟨by linarith [hu.1,h'.1],by linarith [hv.2,h'.2]⟩
          · simp [h,h'] at hsign
      have hmem : p∈E := ⟨⟨ht,hu⟩,⟨Set.mem_univ _,hv⟩⟩
      rw [Set.indicator_of_mem hmem]
      unfold motionKernelIntegrand
      simp only [Real.norm_eq_abs,abs_mul]
      dsimp [C]
      gcongr
      · exact motionSign_abs _ _ _
      · exact (hCφ _).trans (le_max_right _ _)
      · exact (hCφ _).trans (le_max_right _ _)
      · exact (hCf _ ht).trans (le_max_right _ _)
      · exact (hCg _ hu).trans (le_max_right _ _)
  exact hbound

theorem timeKernel_motion_pairing_data (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ f g : ℝ→ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) {R ρ : ℝ}
    (hR : 0≤R) (hρ : 0≤ρ) (hP : ∀ᵐ a ∂P,|a|≤R) (hφs : ∀ a,ρ< |a|→φ a=0) :
    Integrable (fun p : ℝ×ℝ=>timeKernel P φ p.1 p.2*deriv f p.1*g p.2) (volume.prod volume) ∧
    Integrable (fun a=>∫ v,(∫ u,(f u-f v)*g u*φ (a-u)*φ (a-v))) P ∧
    (∫ p : ℝ×ℝ,timeKernel P φ p.1 p.2*deriv f p.1*g p.2 ∂(volume.prod volume))=
      ∫ a,(∫ v,(∫ u,(f u-f v)*g u*φ (a-u)*φ (a-v))) ∂P := by
  let K := motionKernelIntegrand φ f g
  have hK := motionKernelIntegrand_integrable P φ f g hφ hφc hf hg hR hρ hP hφs
  have hL : (fun p : ℝ×ℝ=>timeKernel P φ p.1 p.2*deriv f p.1*g p.2)=ᵐ[volume.prod volume]
      (fun p : ℝ×ℝ=>∫ q : ℝ×ℝ,K (p,q) ∂(P.prod volume)) := by
    filter_upwards [hK.prod_right_ae] with p hp
    rw [integral_prod _ hp]
    unfold timeKernel
    rw [←integral_mul_const,←integral_mul_const]
    congr 1
    funext a
    rw [←integral_mul_const,←integral_mul_const]
    rfl
  have hK' : Integrable (Function.uncurry (fun (p : ℝ×ℝ) (q : ℝ×ℝ)=>K (p,q)))
      ((volume.prod volume).prod (P.prod volume)) := hK
  have hR : (fun q : ℝ×ℝ=>∫ p : ℝ×ℝ,K (p,q) ∂(volume.prod volume))=ᵐ[P.prod volume]
      fun q=>∫ u,(f u-f q.2)*g u*φ (q.1-u)*φ (q.1-q.2) := by
    filter_upwards [hK.prod_left_ae] with q hq
    rw [integral_prod_symm _ hq]
    congr 1
    funext u
    have he : (fun t=>K ((t,u),q))=
        fun t=>(motionSign t u q.2*deriv f t)*(g u*φ (q.1-u)*φ (q.1-q.2)) := by
      funext t
      unfold K motionKernelIntegrand
      ring
    rw [he,integral_mul_const,motionSign_integral f hf]
    ring
  have hIntR := hK.integral_prod_right.congr hR
  refine ⟨hK.integral_prod_left.congr hL.symm,hIntR.integral_prod_left,?_⟩
  rw [integral_congr_ae hL,integral_integral_swap hK',integral_congr_ae hR]
  exact integral_prod _ hIntR

theorem timeKernel_motion_pairing (P : Measure ℝ) [IsProbabilityMeasure P]
    (φ f g : ℝ→ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) {R ρ : ℝ}
    (hR : 0≤R) (hρ : 0≤ρ) (hP : ∀ᵐ a ∂P,|a|≤R) (hφs : ∀ a,ρ< |a|→φ a=0) :
    (∫ p : ℝ×ℝ,timeKernel P φ p.1 p.2*deriv f p.1*g p.2 ∂(volume.prod volume))=
      ∫ a,(∫ v,(∫ u,(f u-f v)*g u*φ (a-u)*φ (a-v))) ∂P :=
  (timeKernel_motion_pairing_data P φ f g hφ hφc hf hg hR hρ hP hφs).2.2

theorem scalarScoreConditional_integrable (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) {B : ℝ}
    (hB : 0≤B) (hfb : ∀ t,|f t|≤B) (hgb : ∀ t,|g t|≤B) :
    Integrable (fun p : ℝ×ℝ=>(f p.1-f p.2)*g p.1) (Q.prod Q) := by
  apply (integrable_const (2*B^2)).mono'
  · exact ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).mul
      (hg.comp continuous_fst) |>.aestronglyMeasurable
  · exact Eventually.of_forall fun p=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul ((abs_sub _ _).trans (add_le_add (hfb _) (hfb _))) (hgb _)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem scalarScoreConditional_density (ψ f g : ℝ→ℝ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hmψ : ∫ t,(ψ t)^2=1)
    (hf : Continuous f) (hg : Continuous g) {B : ℝ}
    (hB : 0≤B) (hfb : ∀ t,|f t|≤B) (hgb : ∀ t,|g t|≤B) (a : ℝ) :
    (∫ v,(∫ u,(f u-f v)*g u*(ψ (a-u))^2*(ψ (a-v))^2))=
      ∫ u,(∫ v,(f u-f v)*g u ∂scoreSquareDensity ψ a) ∂scoreSquareDensity ψ a := by
  let Q := scoreSquareDensity ψ a
  let : IsProbabilityMeasure Q := scoreSquareDensity_probability ψ hψ hψc hmψ a
  have hmeas : Measurable (fun t : ℝ=>ENNReal.ofReal ((ψ (a-t))^2)) := by fun_prop
  have hden (F : ℝ→ℝ) :
      (∫ t,F t*(ψ (a-t))^2)=∫ t,F t ∂Q := by
    unfold Q scoreSquareDensity
    rw [integral_withDensity_eq_integral_toReal_smul hmeas (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    congr 1
    funext t
    ring
  have hinner (v : ℝ) : (∫ u,(f u-f v)*g u*(ψ (a-u))^2*(ψ (a-v))^2)=
      (∫ u,(f u-f v)*g u ∂Q)*(ψ (a-v))^2 := by
    rw [integral_mul_const,hden]
  simp_rw [hinner]
  rw [hden]
  have hI := scalarScoreConditional_integrable Q f g hf hg hB hfb hgb
  have hI' : Integrable (Function.uncurry (fun (v u : ℝ)=>(f u-f v)*g u)) (Q.prod Q) := hI.swap
  exact integral_integral_swap hI'

theorem timeKernel_motion_pairing_square (P : Measure ℝ) [IsProbabilityMeasure P]
    (ψ f g : ℝ→ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hmψ : ∫ t,(ψ t)^2=1)
    (hf : ContDiff ℝ 1 f) (hg : Continuous g) {R ρ B : ℝ}
    (hR : 0≤R) (hρ : 0≤ρ) (hP : ∀ᵐ a ∂P,|a|≤R) (hψs : ∀ a,ρ< |a|→ψ a=0)
    (hB : 0≤B) (hfb : ∀ t,|f t|≤B) (hgb : ∀ t,|g t|≤B) :
    let φ := fun t=>(ψ t)^2
    Integrable (fun p : ℝ×ℝ=>timeKernel P φ p.1 p.2*deriv f p.1*g p.2) (volume.prod volume) ∧
    Integrable (fun a=>∫ u,(∫ v,(f u-f v)*g u ∂scoreSquareDensity ψ a) ∂scoreSquareDensity ψ a) P ∧
    (∫ p : ℝ×ℝ,timeKernel P φ p.1 p.2*deriv f p.1*g p.2 ∂(volume.prod volume))=
      ∫ a,(∫ u,(∫ v,(f u-f v)*g u ∂scoreSquareDensity ψ a) ∂scoreSquareDensity ψ a) ∂P := by
  intro φ
  have hφc : HasCompactSupport φ := by
    change HasCompactSupport (fun t=>(ψ t)^2)
    convert hψc.mul_right (f':=ψ) using 1
    funext t
    rw [pow_two]
    rfl
  have hφs (a : ℝ) (ha : ρ< |a|) : φ a=0 := by simp [φ,hψs a ha]
  obtain ⟨hL,hR,hEq⟩ := timeKernel_motion_pairing_data P φ f g (hψ.pow 2) hφc
    hf hg hR hρ hP hφs
  have h := fun a=>scalarScoreConditional_density ψ f g hψ hψc hmψ hf.continuous hg hB hfb hgb a
  refine ⟨hL,hR.congr (Eventually.of_forall h),?_⟩
  rw [hEq]
  exact integral_congr_ae (Eventually.of_forall h)

theorem integral_matrix_sum {G X : Type*} [Fintype G] [MeasurableSpace X]
    (P : Measure X) (M : Matrix G G ℝ) (H : G→G→X→ℝ)
    (hH : ∀ i j,Integrable (H i j) P) :
    (∫ t,∑ i,∑ j,M i j*H i j t ∂P)=∑ i,∑ j,M i j*∫ t,H i j t ∂P := by
  have hI (i j : G) : Integrable (fun t=>M i j*H i j t) P := (hH i j).const_mul (M i j)
  have hJ (i : G) : Integrable (fun t=>∑ j,M i j*H i j t) P :=
    integrable_finsetSum _ (fun j _=>hI i j)
  rw [integral_finsetSum univ (fun i _=>hJ i)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum univ (fun j _=>hI i j)]
  exact sum_congr rfl fun j _=>integral_const_mul _ _

theorem scoreTransportConditional_scalar_sum {G : Type*} [Fintype G] (Q : Measure ℝ)
    [IsProbabilityMeasure Q] (M : Matrix G G ℝ) (y : ℝ→G→ℝ) (hy : Continuous y)
    {B : ℝ} (hB : 0≤B) (hby : ∀ t i,|y t i|≤B) :
    scoreTransportConditional Q M y=
      ∑ i,∑ j,M i j*∫ u,(∫ v,(y u i-y v i)*y u j ∂Q) ∂Q := by
  let H := fun i j u v=>(y u i-y v i)*y u j
  have hc (i : G) : Continuous (fun t=>y t i) := (continuous_apply i).comp hy
  have hi (i j : G) (u : ℝ) : Integrable (H i j u) Q := by
    apply (integrable_const (2*B^2)).mono'
    · exact ((continuous_const.sub (hc i)).mul continuous_const).aestronglyMeasurable
    · refine Eventually.of_forall fun v=>?_
      unfold H
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul ((abs_sub _ _).trans (add_le_add (hby u i) (hby v i))) (hby u j)
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ho (i j : G) : Integrable (fun u=>∫ v,H i j u v ∂Q) Q :=
    (scalarScoreConditional_integrable Q (fun t=>y t i) (fun t=>y t j) (hc i) (hc j) hB
      (fun t=>hby t i) (fun t=>hby t j)).integral_prod_left
  have he (u v : ℝ) : (y u-y v) ⬝ᵥ (M *ᵥ y u)=∑ i,∑ j,M i j*H i j u v := by
    unfold dotProduct Matrix.mulVec
    simp only [Pi.sub_apply]
    apply sum_congr rfl
    intro i _
    simp only [dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold H
    ring
  unfold scoreTransportConditional
  simp_rw [he]
  have hinner (u : ℝ) : (∫ v,∑ i,∑ j,M i j*H i j u v ∂Q)=
      ∑ i,∑ j,M i j*∫ v,H i j u v ∂Q :=
    integral_matrix_sum Q M (fun i j=>H i j u) (fun i j=>hi i j u)
  simp_rw [hinner]
  exact integral_matrix_sum Q M (fun i j u=>∫ v,H i j u v ∂Q) ho

theorem timeKernel_motion_scoreConditional {G : Type*} [Fintype G]
    (P : Measure ℝ) [IsProbabilityMeasure P] (M : Matrix G G ℝ)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hmψ : ∫ t,(ψ t)^2=1)
    (y : ℝ→G→ℝ) (hy : ContDiff ℝ 1 y) {R ρ B : ℝ}
    (hR : 0≤R) (hρ : 0≤ρ) (hP : ∀ᵐ a ∂P,|a|≤R) (hψs : ∀ a,ρ< |a|→ψ a=0)
    (hB : 0≤B) (hby : ∀ t i,|y t i|≤B) :
    let φ := fun t=>(ψ t)^2
    (∫ p : ℝ×ℝ,timeKernel P φ p.1 p.2*
      ((fun i=>deriv (fun t=>y t i) p.1) ⬝ᵥ (M *ᵥ y p.2)) ∂(volume.prod volume))=
      ∫ a,scoreTransportConditional (scoreSquareDensity ψ a) M y ∂P := by
  intro φ
  have hcy (i : G) : ContDiff ℝ 1 (fun t=>y t i) := contDiff_pi.mp hy i
  let L := fun (i j : G) (p : ℝ×ℝ)=>timeKernel P φ p.1 p.2*deriv (fun t=>y t i) p.1*y p.2 j
  let R' := fun (i j : G) (a : ℝ)=>∫ u,(∫ v,(y u i-y v i)*y u j ∂scoreSquareDensity ψ a)
    ∂scoreSquareDensity ψ a
  have hd (i j : G) := timeKernel_motion_pairing_square P ψ (fun t=>y t i) (fun t=>y t j)
    hψ hψc hmψ (hcy i) (hcy j).continuous hR hρ hP hψs hB (fun t=>hby t i) (fun t=>hby t j)
  have he (p : ℝ×ℝ) : timeKernel P φ p.1 p.2*
      ((fun i=>deriv (fun t=>y t i) p.1) ⬝ᵥ (M *ᵥ y p.2))=∑ i,∑ j,M i j*L i j p := by
    unfold dotProduct Matrix.mulVec
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold L
    ring
  simp_rw [he]
  rw [integral_matrix_sum _ _ L (fun i j=>(hd i j).1)]
  have hEq (i j : G) : ∫ p,L i j p ∂(volume.prod volume)=∫ a,R' i j a ∂P := (hd i j).2.2
  simp_rw [hEq]
  rw [←integral_matrix_sum P M R' (fun i j=>(hd i j).2.1)]
  congr 1
  funext a
  let : IsProbabilityMeasure (scoreSquareDensity ψ a) := scoreSquareDensity_probability ψ hψ hψc hmψ a
  exact (scoreTransportConditional_scalar_sum (scoreSquareDensity ψ a) M y hy.continuous hB hby).symm

theorem scoreAverages_local_eq {G : Type*} [DecidableEq G]
    (x x' : G) (l l' : List (ℝ×G)) (δ : ℕ→ℝ) (hδ : ∀ j,0<δ j)
    (j : ℕ) (t : ℝ)
    (h : ∀ u,|u-t|≤∑ k∈range (j+1),δ k → scorePathValue u x l=scorePathValue u x' l') :
    scoreAverages (scoreScaleMeasures transportBump δ)
      (scorePathProbability x l (scoreSquareDensity (scoreScaleSquareRoot transportBump (δ 0)) 0)) j t=
    scoreAverages (scoreScaleMeasures transportBump δ)
      (scorePathProbability x' l' (scoreSquareDensity (scoreScaleSquareRoot transportBump (δ 0)) 0)) j t := by
  induction j generalizing t with
  | zero =>
    funext i
    simp only [scoreAverages,scorePathProbability]
    apply integral_congr_ae
    have hQ := scoreSquareDensity_support (scoreScaleSquareRoot transportBump (δ 0))
      (scoreScaleSquareRoot_smooth _ transportBump_smooth _).continuous
      (scoreScaleSquareRoot_support _ transportBump_support (hδ 0))
    filter_upwards [hQ] with a ha
    have ht : |t+a-t|≤∑ k∈range (0+1),δ k := by simpa [show t+a-t=a by ring] using ha
    rw [h _ ht]
  | succ j ih =>
    funext i
    simp only [scoreAverages,scoreVectorConvolve,scoreScalarConvolve]
    apply integral_congr_ae
    have hQ : ∀ᵐ a ∂scoreScaleMeasures transportBump δ (j+1),|a|≤δ (j+1) :=
      scoreSquareDensity_support _ (scoreScaleSquareRoot_smooth _ transportBump_smooth _).continuous
        (scoreScaleSquareRoot_support _ transportBump_support (hδ (j+1)))
    filter_upwards [hQ] with a ha
    have h' (u : ℝ) (hu : |u-(t+a)|≤∑ k∈range (j+1),δ k) :
        scorePathValue u x l=scorePathValue u x' l' := by
      apply h u
      rw [Finset.sum_range_succ]
      calc
        |u-t| = |(u-(t+a))+a| := by congr 1; ring
        _ ≤ |u-(t+a)|+|a| := abs_add_le _ _
        _ ≤ _ := add_le_add hu ha
    exact congrFun (ih (t+a) h') i

theorem chartGlobalProbability_local_eq {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {d d' : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (b' : Fin (d'+1)→G) (v' : Fin d'→ℝ) (hv' : Monotone v')
    (δ : ℕ→ℝ) (hδ : ∀ j,0<δ j) (j : ℕ) (t : ℝ)
    (h : ∀ u,|u-t|≤∑ k∈range (j+1),δ k →
      scorePathValue u (b 0) (scoreChartCuts b v)=scorePathValue u (b' 0) (scoreChartCuts b' v')) :
    chartGlobalProbability (Cdf.cdf δ j) b v t=chartGlobalProbability (Cdf.cdf δ j) b' v' t := by
  rw [chartGlobalProbability_eq_scoreGlobalAverages b v hv δ hδ,
    chartGlobalProbability_eq_scoreGlobalAverages b' v' hv' δ hδ]
  ext i
  simp only [scoreGlobalAverages_apply]
  exact congrFun (scoreAverages_local_eq (b 0) (b' 0) _ _ δ hδ j t h) i

theorem chartGlobalProbability_local_eq_dyadic {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {d d' : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (b' : Fin (d'+1)→G) (v' : Fin d'→ℝ) (hv' : Monotone v')
    (L n : ℝ) (hL : 0<L) (hn : 0<n) (j : ℕ) (t a c : ℝ)
    (ha : a<t-2*dyadicRadius L n j) (hc : t+2*dyadicRadius L n j<c)
    (h : ∀ u∈Set.Ioo a c,
      scorePathValue u (b 0) (scoreChartCuts b v)=scorePathValue u (b' 0) (scoreChartCuts b' v')) :
    chartGlobalProbability (Cdf.cdf (dyadicRadius L n) j) b v t=
      chartGlobalProbability (Cdf.cdf (dyadicRadius L n) j) b' v' t := by
  have hd (k : ℕ) : 0<dyadicRadius L n k := by unfold dyadicRadius; positivity
  have hsum : ∑ k∈range (j+1),dyadicRadius L n k =2*dyadicRadius L n j-dyadicRadius L n 0 := by
    clear ha hc
    induction j with
    | zero => simp; ring
    | succ j ih =>
      rw [Finset.sum_range_succ,ih,dyadicRadius_succ]
      ring
  apply chartGlobalProbability_local_eq b v hv b' v' hv' (dyadicRadius L n) hd j t
  intro u hu
  rw [hsum] at hu
  have hu' := abs_le.mp hu
  exact h u ⟨by linarith [hd 0],by linarith [hd 0]⟩

theorem scoreChart_cutIndex_eq {G : Type*} {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v) (t : ℝ) :
    scorePathValue t (b 0) (scoreChartCuts b v)=b (PathCalculus.Chart.cutIndex v t) := by
  classical
  induction d with
  | zero =>
    have he : PathCalculus.Chart.cutIndex v t=0 := by
      apply Fin.ext
      have h := (PathCalculus.Chart.cutIndex v t).isLt
      change (PathCalculus.Chart.cutIndex v t).val=0
      omega
    simp [scoreChartCuts,scorePathValue,he]
  | succ d ih =>
    let b' : Fin (d+1)→G := fun i=>b i.succ
    let v' : Fin d→ℝ := fun i=>v i.succ
    have he : scoreChartCuts b v=(v 0,b 1)::scoreChartCuts b' v' := by
      unfold scoreChartCuts b' v'
      rw [List.ofFn_succ]
      rfl
    have hcard : (univ.filter fun i=>v i≤t).card=(univ.filter fun i=>v' i≤t).card+
        (if v 0≤t then 1 else 0) := by
      rw [Fin.univ_succAbove d (0:Fin (d+1)),Finset.cons_eq_insert,Finset.filter_insert,Finset.filter_map]
      by_cases h : v 0≤t
      · simp only [h,ite_true]
        rw [Finset.card_insert_of_notMem]
        · simp [v',Fin.succAbove_zero,Function.comp_def]; congr 1
        · simp [Fin.succAbove_zero]
      · simp [h,v',Fin.succAbove_zero,Function.comp_def]; congr 1
    rw [he]
    by_cases h : v 0≤t
    · have hi : PathCalculus.Chart.cutIndex v t=(PathCalculus.Chart.cutIndex v' t).succ := by
        apply Fin.ext
        change (univ.filter fun i=>v i≤t).card=(univ.filter fun i=>v' i≤t).card+1
        rw [hcard,ite_eq_left h]
      simp only [scorePathValue,ite_eq_left h,hi]
      exact ih b' v' (fun i j hij=>hv (Fin.succ_le_succ_iff.mpr hij))
    · have hz : (univ.filter fun i=>v i≤t)=∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _
        exact fun hi=>h ((hv (Fin.zero_le i)).trans hi)
      have hi : PathCalculus.Chart.cutIndex v t=0 := by
        apply Fin.ext
        change (univ.filter fun i=>v i≤t).card=0
        rw [hz,card_empty]
      simp [scorePathValue,h,hi]

theorem chartGlobalProbability_local_eq_cutIndex {G : Type*} [DecidableEq G] [PseudoMetricSpace G]
    {d d' : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (b' : Fin (d'+1)→G) (v' : Fin d'→ℝ) (hv' : Monotone v')
    (L n : ℝ) (hL : 0<L) (hn : 0<n) (j : ℕ) (t a c : ℝ)
    (ha : a<t-2*dyadicRadius L n j) (hc : t+2*dyadicRadius L n j<c)
    (h : ∀ u∈Set.Ioo a c,b (PathCalculus.Chart.cutIndex v u)=b' (PathCalculus.Chart.cutIndex v' u)) :
    chartGlobalProbability (Cdf.cdf (dyadicRadius L n) j) b v t=
      chartGlobalProbability (Cdf.cdf (dyadicRadius L n) j) b' v' t := by
  apply chartGlobalProbability_local_eq_dyadic b v hv b' v' hv' L n hL hn j t a c ha hc
  intro u hu
  rw [scoreChart_cutIndex_eq b v hv,scoreChart_cutIndex_eq b' v' hv']
  exact h u hu

theorem chartThetaCoefficient_motion_kernel {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (r L n ρ CG η : ℝ) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32)
    (J : ℕ) (hJ : dyadicRadius L n J≤1/32) (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2))
    (s τ : ℝ) (hτ : |τ|≤1) :
    let Y := chartCurvatureFields b r L n CG η J hη hlam
    let M := fun j=>(Matrix.of (chartCurvatureMatrices r J j) : Matrix G G ℝ)
    (-(∑ i,chartThetaCoefficient b v r L n ρ CG η J hη hlam s τ i))=
      -(∑ j : Fin (J+1),∫ p : ℝ×ℝ,chartCurvatureKernels L n ρ J s τ j p.1 p.2 *
        ((fun g=>deriv (fun t=>Y j g (v,t)) p.1) ⬝ᵥ (M j *ᵥ (fun g=>Y j g (v,p.2))))
          ∂(volume.prod volume)) := by
  intro Y M
  let K := fun j (p : ℝ×ℝ)=>chartCurvatureKernels L n ρ J s τ j p.1 p.2
  let A := fun j i (p : ℝ×ℝ)=>jointThetaIntegrand (chartCurvatureMatrices r J j) (Y j)
    (cutBasis i) (v,p)
  let B := fun j (p : ℝ×ℝ)=>
    (fun g=>deriv (fun t=>Y j g (v,t)) p.1) ⬝ᵥ (M j *ᵥ (fun g=>Y j g (v,p.2)))
  have hY (j : Fin (J+1)) (g : G) : ContDiff ℝ ∞ (Y j g) :=
    chartCurvatureFields_smooth b r L n CG η hL hn J hη hlam j g
  have hInt (j : Fin (J+1)) (i : Fin d) : Integrable (fun p=>K j p*A j i p) (volume.prod volume) := by
    obtain ⟨D,hD,hKm,hKb,hKs⟩ := chartCurvatureKernel_supportBound hL hn hρ hρ' J hJ s τ hτ j
    let S := Set.Icc (s-1) s ×ˢ Set.Icc (s-2) (s+1)
    have hsμ : (volume.prod volume : Measure (ℝ×ℝ)) S≠⊤ := by
      unfold S; rw [Measure.prod_prod]; simp [Real.volume_Icc]
    have hKs' (p : ℝ×ℝ) (hp : p∉S) : K j p=0 := by
      apply hKs
      by_cases ht : p.1∈Set.Icc (s-1) s
      · exact Or.inr (fun hu=>hp ⟨ht,hu⟩)
      · exact Or.inl ht
    have hA : Continuous (A j i) :=
      (jointThetaIntegrand_smooth_top _ _ (hY j) (cutBasis i)).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact compactWeightedProduct_integrable (K j) hKm (isCompact_Icc.prod isCompact_Icc)
      (measurableSet_Icc.prod measurableSet_Icc) hsμ hKs' hD (fun p=>hKb p.1 p.2) (A j i) hA
  have hsum (j : Fin (J+1)) (p : ℝ×ℝ) : ∑ i,A j i p= -B j p := by
    unfold A B jointThetaIntegrand dotProduct Matrix.mulVec
    rw [sum_comm,←sum_neg_distrib]
    apply sum_congr rfl
    intro g _
    rw [sum_comm]
    simp only [dotProduct,Finset.mul_sum,←sum_neg_distrib]
    apply sum_congr rfl
    intro h _
    rw [←Finset.mul_sum,←Finset.sum_mul]
    have hd := jointCutDerivative_motion (Y j g) ((hY j g).of_le (by simp)) v p.1
      (fun s=>chartCurvatureFields_sub_shift b v r L n CG η J hη hlam j g s p.1)
    rw [hd]
    change chartCurvatureMatrices r J j g h *
      (-deriv (fun t=>Y j g (v,t)) p.1*Y j h (v,p.2))=
      -(deriv (fun t=>Y j g (v,t)) p.1*(M j g h*Y j h (v,p.2)))
    dsimp only [M,Matrix.of_apply]
    ring
  unfold chartThetaCoefficient jointTheta
  change -(∑ i : Fin d,∑ j : Fin (J+1),-(∫ p : ℝ×ℝ,K j p*A j i p ∂(volume.prod volume))) =
    -(∑ j : Fin (J+1),∫ p : ℝ×ℝ,K j p*B j p ∂(volume.prod volume))
  rw [sum_comm]
  simp_rw [sum_neg_distrib,neg_neg]
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rw [←integral_finsetSum _ (fun i _=>hInt j i)]
  simp_rw [←mul_sum,hsum,mul_neg,integral_neg]

theorem chartCurvatureField_bound {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {r L n CG η : ℝ} (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hCG : 4≤CG)
    (hη0 : 0<η) (hη1 : η≤1) (J : ℕ)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2))
    (j : Fin (J+1)) (t : ℝ) (g : G) :
    |chartCurvatureFields b r L n CG η J hη hlam j g (v,t)|≤4 := by
  have hd (j : ℕ) : 0<dyadicRadius L n j := by unfold dyadicRadius; positivity
  have hP (j : ℕ) : Cdf.Dist (Cdf.cdf (dyadicRadius L n) j)
      (∑ i∈range (j+1),dyadicRadius L n i) := Cdf.cdf_dist' hd j
  have hp (j : ℕ) : ∀ i,0≤ smoothedProbability (Cdf.cdf (dyadicRadius L n) j) b v t i :=
    smoothedProbability_nonneg _ (hP j).mono (hP j).nonneg (hP j).le_one b v hv t
  have hm (j : ℕ) : ∑ i,smoothedProbability (Cdf.cdf (dyadicRadius L n) j) b v t i=1 :=
    smoothedProbability_mass _ b v t
  refine Fin.lastCases ?_ (fun j=>?_) j
  · simp only [chartCurvatureFields,Fin.lastCases_last]
    let μ := smoothedProbability (Cdf.cdf (dyadicRadius L n) J) b v t
    let y := terminalVector r μ
    have hmass := scoreFinalVector_mass (scoreMatrix r) finalCutoff finalNormalizer (fun _=>μ)
      finalCutoff_nonneg finalNormalizer_pos finalNormalizer_ge 0
    change |y g|≤4
    exact (show |y g|≤ scoreMass y from single_le_sum (f:=fun i=>|y i|) (fun _ _=>abs_nonneg _) (mem_univ g)).trans
      (hmass.2.trans (by norm_num))
  · simp only [chartCurvatureFields,Fin.lastCases_castSucc,chartScoreField]
    let ε := η/(2+(j.val:ℝ))^2
    let μ := smoothedProbability (Cdf.cdf (dyadicRadius L n) j.val) b v t
    let a := scoreSolutionMap (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r)
      (hη j.val) (hlam j.val).le μ
    have h4 : 4≤ scoreLambda CG r ε*ε := by
      simpa [ε,scoreScheduledLambda,add_comm (2:ℝ)] using
        scoreScheduledLambda_lower hCG hr hη0 hη1 j.val
    have hmass := scoreSolution_mass_score (scoreMatrix_symm r) (hη j.val) h4 (hp j.val) (hm j.val) a
    have hv : 0≤ scoreMass a.v := sum_nonneg fun _ _=>abs_nonneg _
    change |a.y g|≤4
    exact (show |a.y g|≤ scoreMass a.y from single_le_sum (f:=fun i=>|a.y i|)
      (fun _ _=>abs_nonneg _) (mem_univ g)).trans ((le_add_of_nonneg_right hv).trans hmass.1)

theorem chartCurvatureKernel_motion_conditional {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {r L n ρ CG η : ℝ} (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hCG : 4≤CG)
    (hη0 : 0<η) (hη1 : η≤1) (J : ℕ)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2))
    (s τ : ℝ) (j : Fin (J+1)) :
    let Δ := chartWindowRadius L n ρ J
    let W := if j.val<J then n else n^(9/8:ℝ)
    let Y := fun t g=>chartCurvatureFields b r L n CG η J hη hlam j g (v,t)
    let M : Matrix G G ℝ := Matrix.of (chartCurvatureMatrices r J j)
    let P := scoreTimeTranslate (curvatureWindows Δ (J+1) (j.val+1)) s
    let ψ := scoreScaleSquareRoot transportBump (Δ (j.val+1))
    (∫ p : ℝ×ℝ,chartCurvatureKernels L n ρ J s τ j p.1 p.2*
      ((fun g=>deriv (fun t=>Y t g) p.1) ⬝ᵥ (M *ᵥ Y p.2)) ∂(volume.prod volume)) =
      W*τ*∫ a,scoreTransportConditional (scoreSquareDensity ψ a) M Y ∂P := by
  intro Δ W Y M P ψ
  have hΔ : ∀ j,0<Δ j := chartWindowRadius_pos hL hn hρ J
  have hP0 : IsProbabilityMeasure (curvatureWindows Δ (J+1) (j.val+1)) :=
    curvatureWindowAux_probability hΔ _ _
  let := hP0
  let : IsProbabilityMeasure P := scoreTimeTranslate_probability _ _
  let R0 : ℝ := ∑ i∈range (J+1-(j.val+1)),Δ (J+1-i)
  let R := |s|+R0+1/2
  have hR0 : 0≤R0 := sum_nonneg fun i _=>(hΔ _).le
  have hR : 0≤R := by dsimp [R]; positivity
  have hP0supp : ∀ᵐ a ∂curvatureWindows Δ (J+1) (j.val+1),|a-(-1/2:ℝ)|≤R0 :=
    curvatureWindowAux_support hΔ _ _
  have hPsupp : ∀ᵐ a ∂P,|a|≤R := by
    unfold P scoreTimeTranslate
    rw [ae_map_iff (by fun_prop : AEMeasurable (fun a : ℝ=>s+a) _) (by measurability)]
    filter_upwards [hP0supp] with a ha
    have ha' := abs_le.mp ha
    have hA : |a|≤R0+1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (abs_add_le s a).trans (by dsimp [R]; linarith)
  have hY : ContDiff ℝ 1 Y := by
    apply contDiff_pi.mpr
    intro g
    exact ((chartCurvatureFields_smooth b r L n CG η hL hn J hη hlam j g).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hYb (t : ℝ) (g : G) : |Y t g|≤4 :=
    chartCurvatureField_bound b v hv hr hL hn hCG hη0 hη1 J hη hlam j t g
  have hψ : ContDiff ℝ ∞ ψ := scoreScaleSquareRoot_smooth _ transportBump_smooth _
  have hψc : HasCompactSupport ψ := scoreScaleSquareRoot_compact _ transportBump_support (hΔ _)
  have hmψ : ∫ t,(ψ t)^2=1 := scoreScaleSquareRoot_mass _ transportBump_mass (hΔ _)
  have hψs : ∀ a,Δ (j.val+1)< |a|→ψ a=0 :=
    scoreScaleSquareRoot_support _ transportBump_support (hΔ _)
  let φ := fun t=>(ψ t)^2
  have hφ : φ=Cdf.mo (Δ (j.val+1)) := funext (transportBump_scale_square (hΔ _))
  have hK : (chartCurvatureKernels L n ρ J s τ j)=fun t u=>W*
      shiftedScaledCurvatureKernel Δ (J+1) j.val s τ 1 t u := by
    dsimp only [Δ,W]
    refine Fin.lastCases ?_ (fun k=>?_) j <;> simp [chartCurvatureKernels]
  have hK' (t u : ℝ) : chartCurvatureKernels L n ρ J s τ j t u=
      W*τ*timeKernel P φ t u := by
    rw [hK]
    unfold shiftedScaledCurvatureKernel curvatureTimeKernel
    dsimp only
    rw [div_one,←hφ]
    rw [←timeKernel_translate _ φ (hψ.continuous.pow 2)]
    unfold P
    ring
  simp_rw [hK']
  have he : (fun p : ℝ×ℝ=>W*τ*timeKernel P φ p.1 p.2*
      ((fun g=>deriv (fun t=>Y t g) p.1) ⬝ᵥ (M *ᵥ Y p.2)))=
      fun p=>W*τ*(timeKernel P φ p.1 p.2*((fun g=>deriv (fun t=>Y t g) p.1) ⬝ᵥ (M *ᵥ Y p.2))) := by
    funext p
    ring
  rw [he,integral_const_mul,timeKernel_motion_scoreConditional P M ψ hψ.continuous hψc hmψ
    Y hY hR (hΔ _).le hPsupp hψs (by norm_num : (0:ℝ)≤4) hYb]

theorem chartThetaCoefficient_motion_conditional {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {r L n ρ CG η : ℝ} (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32)
    (hCG : 4≤CG) (hη0 : 0<η) (hη1 : η≤1) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2))
    (s τ : ℝ) (hτ : |τ|≤1) :
    let Δ := chartWindowRadius L n ρ J
    let Y := fun j t g=>chartCurvatureFields b r L n CG η J hη hlam j g (v,t)
    let M := fun j=>(Matrix.of (chartCurvatureMatrices r J j) : Matrix G G ℝ)
    let W := fun j : Fin (J+1)=>if j.val<J then n else n^(9/8:ℝ)
    let P := fun j : Fin (J+1)=>scoreTimeTranslate (curvatureWindows Δ (J+1) (j.val+1)) s
    let ψ := fun j : Fin (J+1)=>scoreScaleSquareRoot transportBump (Δ (j.val+1));
    -(∑ i,chartThetaCoefficient b v r L n ρ CG η J hη hlam s τ i)=
      -(∑ j : Fin (J+1),W j*τ*MeasureTheory.integral (P j) (fun a=>scoreTransportConditional (scoreSquareDensity (ψ j) a) (M j) (Y j))) := by
  intro Δ Y M W P ψ
  rw [chartThetaCoefficient_motion_kernel b v r L n ρ CG η hL hn hρ hρ' J hJ hη hlam s τ hτ]
  congr 1
  apply sum_congr rfl
  intro j _
  exact chartCurvatureKernel_motion_conditional b v hv hr hL hn hρ hCG hη0 hη1 J hη hlam s τ j

theorem scoreTimeTranslate_add (P : Measure ℝ) (a b : ℝ) :
    scoreTimeTranslate (scoreTimeTranslate P a) b=scoreTimeTranslate P (a+b) := by
  unfold scoreTimeTranslate
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  simp only [Function.comp_apply]
  ring

theorem scoreConditional_shift_field {G : Type*} [Fintype G] (M : Matrix G G ℝ)
    (hM : M.IsSymm) (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hmψ : ∫ t,(ψ t)^2=1) (Y : ℝ→G→ℝ) (hY : Continuous Y)
    {B : ℝ} (hB : 0≤B) (hb : ∀ t i,|Y t i|≤B) (a c : ℝ) :
    scoreTransportConditional (scoreSquareDensity ψ a) M (fun t=>Y (t+c))=
      scoreTransportConditional (scoreSquareDensity ψ (a+c)) M Y := by
  let Q := scoreSquareDensity ψ 0
  let : IsProbabilityMeasure Q := scoreSquareDensity_probability ψ hψ hψc hmψ 0
  have hY' : Continuous (fun t=>Y (t+c)) := hY.comp (by fun_prop)
  rw [←scoreSquareDensity_translate ψ hψ a,←scoreSquareDensity_translate ψ hψ (a+c)]
  rw [scoreTransportConditional_moving_eq Q hM _ hY' hB (fun t=>hb (t+c)),
    scoreTransportConditional_moving_eq Q hM Y hY hB hb]
  have hsc (F : ℝ→ℝ) : scoreScalarConvolve Q (fun t=>F (t+c)) a=scoreScalarConvolve Q F (a+c) := by
    unfold scoreScalarConvolve
    congr 1
    funext t
    change F (a+t+c)=F (a+c+t)
    rw [show a+t+c=a+c+t by ring]
  rw [hsc (fun t=>scoreEnergy M (Y t))]
  have hv : scoreVectorConvolve Q (fun t=>Y (t+c)) a=scoreVectorConvolve Q Y (a+c) := by
    funext i
    exact hsc (fun t=>Y t i)
  rw [hv]

theorem scoreConditional_window_translate {G : Type*} [Fintype G] (M : Matrix G G ℝ)
    (hM : M.IsSymm) (hMabs : ∀ i j,|M i j|≤1)
    (ψ : ℝ→ℝ) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hmψ : ∫ t,(ψ t)^2=1) (Y : ℝ→G→ℝ) (hY : Continuous Y)
    {B : ℝ} (hB : 0≤B) (hb : ∀ t i,|Y t i|≤B) (P : Measure ℝ) (s c : ℝ) :
    (∫ a,scoreTransportConditional (scoreSquareDensity ψ a) M Y ∂
      scoreTimeTranslate (scoreTimeTranslate P c) s)=
      ∫ a,scoreTransportConditional (scoreSquareDensity ψ a) M (fun t=>Y (t+c)) ∂scoreTimeTranslate P s := by
  let Q := scoreSquareDensity ψ 0
  let : IsProbabilityMeasure Q := scoreSquareDensity_probability ψ hψ hψc hmψ 0
  have hC : Continuous (fun a=>scoreTransportConditional (scoreSquareDensity ψ a) M Y) := by
    have he : (fun a=>scoreTransportConditional (scoreSquareDensity ψ a) M Y)=
        fun a=>scoreTransportConditional (scoreTimeTranslate Q a) M Y := by
      funext a
      rw [show scoreTimeTranslate Q a=scoreSquareDensity ψ a from scoreSquareDensity_translate ψ hψ a]
    rw [he]
    exact scoreTransportConditional_moving_continuous Q hM hMabs Y hY hB hb
  have he : scoreTimeTranslate (scoreTimeTranslate P c) s=
      scoreTimeTranslate (scoreTimeTranslate P s) c := by
    rw [scoreTimeTranslate_add,scoreTimeTranslate_add,add_comm]
  rw [he]
  unfold scoreTimeTranslate
  rw [integral_map (by fun_prop : AEMeasurable (fun t : ℝ=>c+t) _) hC.aestronglyMeasurable]
  congr 1
  funext a
  rw [add_comm c a]
  exact (scoreConditional_shift_field M hM ψ hψ hψc hmψ Y hY hB hb a c).symm

theorem scorePathShift_sorted {G : Type*} (l : List (ℝ×G))
    (hl : l.Pairwise (fun a b=>a.1≤b.1)) (s : ℝ) :
    (scorePathShift s l).Pairwise (fun a b=>a.1≤b.1) := by
  unfold scorePathShift
  rw [List.pairwise_map]
  exact hl.imp (fun h=>sub_le_sub_right h s)

theorem scorePathShift_jumps {G : Type*} [PseudoMetricSpace G] (x : G) (l : List (ℝ×G)) (s : ℝ) :
    scorePathJumps x (scorePathShift s l)=(scorePathJumps x l).map (fun p=>(p.1-s,p.2)) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨t,g⟩
    simp only [scorePathShift,List.map_cons,scorePathJumps]
    rw [←scorePathShift,ih]

theorem scorePathShift_totalJump {G : Type*} [PseudoMetricSpace G] (x : G) (l : List (ℝ×G)) (s : ℝ) :
    scorePathTotalJump x (scorePathShift s l)=scorePathTotalJump x l := by
  unfold scorePathTotalJump
  rw [scorePathShift_jumps]
  have h (a : List (ℝ×ℝ)) : (∑ i : Fin a.length,(a.get i).2)=(a.map Prod.snd).sum := by
    rw [←List.sum_ofFn]
    congr 1
    simp only [List.get_eq_getElem,List.ofFn_getElem_eq_map]
  rw [h,h,List.map_map]
  rfl

def scoreChartAveragesShift {G : Type*} [DecidableEq G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (L n : ℝ) : ℕ→ℝ→G→ℝ :=
  scoreAverages (scoreScaleMeasures transportBump (scoreDyadicScale L n))
    (scorePathProbability (b 0) (scorePathShift (-1/2) (scoreChartCuts b v))
      (scoreSquareDensity (scoreScaleSquareRoot transportBump (L/n)) 0))

theorem scoreChartAveragesShift_eq {G : Type*} [DecidableEq G] {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (j : ℕ) (t : ℝ) :
    scoreChartAveragesShift b v L n j t=smoothedProbability (Cdf.cdf (dyadicRadius L n) j) b v (t+(-1/2)) := by
  unfold scoreChartAveragesShift
  rw [scorePathShift_averages]
  funext g
  have hd (k : ℕ) : 0<dyadicRadius L n k := by unfold dyadicRadius; positivity
  have h := scoreChartProbability_all b v hv (dyadicRadius L n) hd j ((-1/2)+t) g
  have h0 : dyadicRadius L n 0=L/n := by simp [dyadicRadius]
  rw [h0] at h
  rw [show t+(-1/2)=(-1/2)+t by ring]
  exact h

theorem scoreMap_eta_congr {G : Type*} [Fintype G] {M : Matrix G G ℝ}
    (hM : M.IsSymm) (hM₀ : ∀ i j,0≤M i j) (hM₁ : ∀ i j,M i j≤1)
    {η₁ η₂ CG r : ℝ} (he : η₁=η₂) (h₁ : 0<η₁) (h₂ : 0<η₂)
    (hlam₁ : 0≤ scoreLambda CG r η₁) (hlam₂ : 0≤ scoreLambda CG r η₂) (μ : G→ℝ) :
    scoreMap hM hM₀ hM₁ h₁ hlam₁ μ=scoreMap hM hM₀ hM₁ h₂ hlam₂ μ := by
  subst η₂
  rfl

theorem chartCurvatureFields_early_shift_eq {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {r L n CG η : ℝ} (hL : 0<L) (hn : 0<n) (hη0 : 0<η) (J : ℕ)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2))
    (hLam : ∀ j,0≤ scoreScheduledLambda CG r η j) (j : Fin J) :
    (fun t g=>chartCurvatureFields b r L n CG η J hη hlam j.castSucc g (v,t+(-1/2)))=
      scoreEarlyVector (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r)
        hη0 (scoreScheduledLambda CG r η) hLam (scoreChartAveragesShift b v L n) j.val := by
  funext t g
  simp only [chartCurvatureFields,Fin.lastCases_castSucc,chartScoreField,scoreEarlyVector,scoreScheduledLambda]
  rw [scoreChartAveragesShift_eq b v hv hL hn]
  have he : η/(2+(j.val:ℝ))^2=η/((j.val:ℝ)+2)^2 := by rw [add_comm (2:ℝ)]
  exact congrFun (scoreMap_eta_congr (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r)
    he (hη j.val) (by positivity) (hlam j.val).le (hLam j.val) _) g

theorem chartCurvatureFields_final_shift_eq {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {r L n CG η : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2)) :
    (fun t g=>chartCurvatureFields b r L n CG η J hη hlam (Fin.last J) g (v,t+(-1/2)))=
      scoreFinalVector (scoreMatrix r) finalCutoff finalNormalizer (scoreChartAveragesShift b v L n J) := by
  funext t g
  simp only [chartCurvatureFields,Fin.lastCases_last,scoreFinalVector]
  rw [scoreChartAveragesShift_eq b v hv hL hn]
  rfl

theorem chartThetaCoefficient_motion_score {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {r L n ρ CG η : ℝ} (hr : 1≤r) (hL : 0<L) (hn : 0<n) (hρ : 0<ρ) (hρ' : ρ≤1/32)
    (hCG : 4≤CG) (hη0 : 0<η) (hη1 : η≤1) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG r (η/(2+(j:ℝ))^2))
    (hLam : ∀ j,0≤ scoreScheduledLambda CG r η j) (s τ : ℝ) (hτ : |τ|≤1) :
    let M := scoreMatrix (G:=G) r
    let μ := scoreChartAveragesShift b v L n
    let y := scoreEarlyVector (scoreMatrix_symm r) (scoreMatrix_nonneg r) (scoreMatrix_le_one r)
      hη0 (scoreScheduledLambda CG r η) hLam μ
    let ystar := scoreFinalVector M finalCutoff finalNormalizer (μ J)
    let Q := scoreScaleMeasures transportBump (scoreDyadicScale L n)
    let ψstar := scoreScaleSquareRoot transportBump ρ
    let P := scoreWindows Q J (scoreSquareDensity ψstar 0);
    -(∑ i,chartThetaCoefficient b v r L n ρ CG η J hη hlam s τ i)=
      -τ*(n*scoreEarlyLoss P Q J M y s+n^(9/8:ℝ)*
        scoreTransportConditional (scoreSquareDensity ψstar s) (1:Matrix G G ℝ) ystar) := by
  intro M μ y ystar Q ψstar P
  let Δ := chartWindowRadius L n ρ J
  let Y := fun j t g=>chartCurvatureFields b r L n CG η J hη hlam j g (v,t)
  let A := fun j : Fin (J+1)=>scoreTimeTranslate (curvatureWindows Δ (J+1) (j.val+1)) s
  let ψ := fun j : Fin (J+1)=>scoreScaleSquareRoot transportBump (Δ (j.val+1))
  let MM := fun j=>(Matrix.of (chartCurvatureMatrices r J j) : Matrix G G ℝ)
  let W := fun j : Fin (J+1)=>if j.val<J then n else n^(9/8:ℝ)
  have hd (k : ℕ) : 0<dyadicRadius L n k := by unfold dyadicRadius; positivity
  have hΔ := chartWindowRadius_pos hL hn hρ J
  have hY (j : Fin (J+1)) : Continuous (Y j) := by
    apply continuous_pi
    intro g
    exact (chartCurvatureFields_smooth b r L n CG η hL hn J hη hlam j g).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hYb (j : Fin (J+1)) (t : ℝ) (g : G) : |Y j t g|≤4 :=
    chartCurvatureField_bound b v hv hr hL hn hCG hη0 hη1 J hη hlam j t g
  have hMabs (i j : G) : |M i j|≤1 := by
    rw [abs_of_nonneg (scoreMatrix_nonneg _ _ _)]
    exact scoreMatrix_le_one _ _ _
  have hθ := chartThetaCoefficient_motion_conditional b v hv hr hL hn hρ hρ' hCG hη0 hη1 J hJ hη hlam s τ hτ
  change -(∑ i,chartThetaCoefficient b v r L n ρ CG η J hη hlam s τ i)=
    -(∑ j : Fin (J+1),W j*τ*(∫ a,scoreTransportConditional (scoreSquareDensity (ψ j) a) (MM j) (Y j) ∂(A j))) at hθ
  rw [hθ,Fin.sum_univ_castSucc]
  have hearly (j : Fin J) :
      W j.castSucc*τ*(∫ a,scoreTransportConditional (scoreSquareDensity (ψ j.castSucc) a)
        (MM j.castSucc) (Y j.castSucc) ∂(A j.castSucc))=
      n*τ*scoreTransportScale (scoreTimeTranslate (P (j.val+1)) s) (Q (j.val+1)) M (y j.val) := by
    have hW : W j.castSucc=n := by simp [W,j.isLt]
    have hMM : MM j.castSucc=M := by ext g h; simp [MM,M,chartCurvatureMatrices,j.isLt]
    have hψeq : ψ j.castSucc=scoreScaleSquareRoot transportBump (dyadicRadius L n (j.val+1)) := by
      simp [ψ,Δ,chartWindowRadius]
    have hA : A j.castSucc=scoreTimeTranslate (scoreTimeTranslate (P (j.val+1)) (-1/2)) s := by
      change scoreTimeTranslate (curvatureWindows (fun k=>if k≤J then dyadicRadius L n k else ρ)
        (J+1) (j.val+1)) s=scoreTimeTranslate (scoreTimeTranslate (P (j.val+1)) (-1/2)) s
      rw [curvatureWindows_eq_score (dyadicRadius L n) hd J hρ j.val j.isLt]
      rfl
    let ψ' := ψ j.castSucc
    have hψc : HasCompactSupport ψ' := scoreScaleSquareRoot_compact _ transportBump_support (hΔ (j.val+1))
    have hψcont : Continuous ψ' := (scoreScaleSquareRoot_smooth _ transportBump_smooth _).continuous
    have hψm : ∫ t,(ψ' t)^2=1 := scoreScaleSquareRoot_mass _ transportBump_mass (hΔ (j.val+1))
    rw [hW,hMM,hA]
    have hwin := scoreConditional_window_translate M (scoreMatrix_symm r) hMabs
      ψ' hψcont hψc hψm (Y j.castSucc) (hY _) (by norm_num : (0:ℝ)≤4) (hYb _) (P (j.val+1)) s (-1/2)
    rw [hwin]
    have hyEq : (fun t=>Y j.castSucc (t+(-1/2)))=y j.val :=
      chartCurvatureFields_early_shift_eq b v hv hL hn hη0 J hη hlam hLam j
    rw [hyEq]
    have hD (a : ℝ) : scoreSquareDensity (ψ j.castSucc) a=scoreTimeTranslate (Q (j.val+1)) a := by
      rw [hψeq]
      exact (scoreSquareDensity_translate (scoreScaleSquareRoot transportBump (dyadicRadius L n (j.val+1)))
        (scoreScaleSquareRoot_smooth _ transportBump_smooth _).continuous a).symm
    unfold scoreTransportScale
    change n*τ*(∫ a,scoreTransportConditional (scoreSquareDensity ψ' a) M (y j.val) ∂
      scoreTimeTranslate (P (j.val+1)) s)=
      n*τ*(∫ a,scoreTransportConditional (scoreTimeTranslate (Q (j.val+1)) a) M (y j.val) ∂
      scoreTimeTranslate (P (j.val+1)) s)
    congr 1
    congr 1
    funext a
    rw [show scoreSquareDensity ψ' a=scoreTimeTranslate (Q (j.val+1)) a from hD a]
  have hfinal :
      W (Fin.last J)*τ*(∫ a,scoreTransportConditional (scoreSquareDensity (ψ (Fin.last J)) a)
        (MM (Fin.last J)) (Y (Fin.last J)) ∂(A (Fin.last J)))=
      n^(9/8:ℝ)*τ*scoreTransportConditional (scoreSquareDensity ψstar s) (1:Matrix G G ℝ) ystar := by
    have hW : W (Fin.last J)=n^(9/8:ℝ) := by simp [W]
    have hMM : MM (Fin.last J)=1 := by ext g h; simp [MM,chartCurvatureMatrices,Matrix.one_apply]
    have hψeq : ψ (Fin.last J)=ψstar := by simp [ψ,ψstar,Δ,chartWindowRadius]
    have hA : A (Fin.last J)=Measure.dirac (s+(-1/2)) := by
      unfold A curvatureWindows
      simp [curvatureWindowAux,scoreTimeTranslate]
    rw [hW,hMM,hψeq,hA,integral_dirac]
    have hcont : Continuous ψstar := (scoreScaleSquareRoot_smooth _ transportBump_smooth _).continuous
    have hc : HasCompactSupport ψstar := scoreScaleSquareRoot_compact _ transportBump_support hρ
    have hm : ∫ t,(ψstar t)^2=1 := scoreScaleSquareRoot_mass _ transportBump_mass hρ
    have hshift := scoreConditional_shift_field (1:Matrix G G ℝ) Matrix.isSymm_one ψstar hcont hc hm
      (Y (Fin.last J)) (hY _) (by norm_num : (0:ℝ)≤4) (hYb _) s (-1/2)
    rw [←hshift]
    have he : (fun t=>Y (Fin.last J) (t+(-1/2)))=ystar :=
      chartCurvatureFields_final_shift_eq b v hv hL hn J hη hlam
    rw [he]
  simp_rw [hearly,hfinal]
  rw [←mul_sum]
  unfold scoreEarlyLoss
  have hs := Fin.sum_univ_eq_sum_range (fun k=>scoreTransportScale (scoreTimeTranslate (P (k+1)) s)
    (Q (k+1)) M (y k))
  rw [hs]
  ring

theorem scorePosition_shift_time {G : Type*} (ψ : ℝ→ℝ) (y : ℝ→G→ℝ) (s c : ℝ) :
    scorePosition ψ (fun t=>y (t+c)) s=scorePosition ψ y (s+c) := by
  funext i
  unfold scorePosition
  let f := fun t=>(ψ (s+c-t))^2*y t i
  have h := (measurePreserving_add_left volume c).integral_comp (measurableEmbedding_addLeft c) f
  have he : (fun t=>(ψ (s-t))^2*y (t+c) i)=fun t=>f (c+t) := by
    funext t
    unfold f
    rw [show s+c-(c+t)=s-t by ring,add_comm t c]
  rw [he]
  exact h

theorem chartTheta_transport_bound {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
    {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {L n CG η T Tstar τ Vstar : ℝ} (hL : 1≤L) (hn : 0<n) (hCG : 4≤CG)
    (hη0 : 0<η) (hη1 : η≤1/1000) (J : ℕ) (hJ : 0<J)
    (hJmin : dyadicRadius L n J≤1/32) (hJmax : 1/32<dyadicRadius L n (J+1))
    (hT : 2≤T) (hTT : T≤Tstar) (hτ0 : 0≤ τ) (hτ1 : τ≤1)
    (hV : scorePathTotalJump (b 0) (scoreChartCuts b v)≤Vstar)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG (L^2) (η/(2+(j:ℝ))^2)) :
    let r := L^2
    let ρ := scoreFinalRadius transportBump (1/100)
    let ψstar := scoreScaleSquareRoot transportBump ρ
    let M := scoreMatrix (G:=G) r
    let μ := smoothedProbability (Cdf.cdf (dyadicRadius L n) J) b v
    let ystar := fun t=>terminalVector r (μ t)
    let q := fun s=>scoreConcentration M (μ (s+(-1/2)))
    let π := fun s=>scorePosition ψstar ystar (s+(-1/2))
    let logRho := ∫ s in Set.Icc 0 T,-(∑ i,chartThetaCoefficient b v r L n ρ CG η J hη hlam s τ i)
    logRho≤ τ*(20*Tstar*η*n+2*Vstar/L-
      (ρ/5)*n*(if min (q 0) (q T)≤72/100 then 1 else 0)-
      scoreTransportConstant ψstar Tstar*n^(9/8:ℝ)*(∑ i,(π T i-π 0 i)^2)) := by
  intro r ρ ψstar M μ ystar q π logRho
  have hη1' : η≤1 := by linarith
  have hr : 1≤r := by dsimp [r]; nlinarith
  have hρ := scoreFinalRadius_properties transportBump (by norm_num : 0<(1/100:ℝ))
  have hτ : |τ|≤1 := by rw [abs_of_nonneg hτ0]; exact hτ1
  let l := scorePathShift (-1/2) (scoreChartCuts b v)
  let Q := scoreScaleMeasures transportBump (scoreDyadicScale L n)
  let P := scoreWindows Q J (scoreSquareDensity ψstar 0)
  let μ' := scoreChartAveragesShift b v L n
  let hM := scoreMatrix_symm (G:=G) r
  let hLam := scoreScheduledLambda_nonneg hCG hr hη0 hη1'
  let y := scoreEarlyVector hM (scoreMatrix_nonneg r) (scoreMatrix_le_one r) hη0
    (scoreScheduledLambda CG r η) hLam μ'
  let ys := scoreFinalVector M finalCutoff finalNormalizer (μ' J)
  have hpoint (s : ℝ) : -(∑ i,chartThetaCoefficient b v r L n ρ CG η J hη hlam s τ i)=
      -τ*(n*scoreEarlyLoss P Q J M y s+n^(9/8:ℝ)*
        scoreTransportConditional (scoreSquareDensity ψstar s) (1:Matrix G G ℝ) ys) :=
    chartThetaCoefficient_motion_score b v hv hr (by linarith) hn hρ.1
      (by linarith [hρ.2.1]) hCG hη0 hη1' J hJmin hη hlam hLam s τ hτ
  have hμ (t : ℝ) : μ' J t=μ (t+(-1/2)) :=
    scoreChartAveragesShift_eq b v hv (by linarith) hn J t
  have hy : ys=(fun t=>ystar (t+(-1/2))) := by
    funext t i
    unfold ys ystar scoreFinalVector terminalVector
    rw [hμ]
  have hq (s : ℝ) : q s=scoreConcentration M (μ' J s) := by
    unfold q
    rw [hμ]
  have hπ (s : ℝ) : π s=scorePosition ψstar ys s := by
    rw [hy,scorePosition_shift_time]
  have hlog : logRho=Real.log (scoreTransportRho P Q J M y ψstar ys τ n (1/8) T) := by
    unfold logRho scoreTransportRho
    rw [Real.log_exp]
    simp_rw [hpoint]
    rw [integral_const_mul,integral_add]
    · simp_rw [integral_const_mul]
      rw [show (1:ℝ)+1/8=9/8 by norm_num]
    
    · have hcont : ∀ j,Continuous (μ' j) := by
        intro j
        have he : μ' j=fun t=>smoothedProbability (Cdf.cdf (dyadicRadius L n) j) b v (t+(-1/2)) :=
          funext (scoreChartAveragesShift_eq b v hv (by linarith) hn j)
        rw [he]
        have hd (k : ℕ) : 0<dyadicRadius L n k := by unfold dyadicRadius; positivity
        exact (smoothedProbability_smooth_time _ (Cdf.cdf_smooth hd j) b v).continuous.comp (by fun_prop)
      have hd (k : ℕ) : 0<dyadicRadius L n k := by unfold dyadicRadius; positivity
      have hμprop (j : ℕ) := Cdf.cdf_dist' hd j
      have hp (j : ℕ) (t : ℝ) : ∀ i,0≤μ' j t i := by
        unfold μ'
        rw [scoreChartAveragesShift_eq b v hv (by linarith) hn j]
        exact smoothedProbability_nonneg _ (hμprop j).mono (hμprop j).nonneg (hμprop j).le_one _ _ hv _ 
      have hm (j : ℕ) (t : ℝ) : ∑ i,μ' j t i=1 := by
        unfold μ'
        rw [scoreChartAveragesShift_eq b v hv (by linarith) hn j]
        exact smoothedProbability_mass _ b v _
      have hY (j : ℕ) := scoreEarlyVector_properties hM (scoreMatrix_nonneg r) (scoreMatrix_le_one r)
        hη0 _ hLam (scoreScheduledLambda_lower hCG hr hη0 hη1') μ' hcont hp hm j
      have hψstar : Continuous ψstar := (scoreScaleSquareRoot_smooth _ transportBump_smooth _).continuous
      let : IsProbabilityMeasure (scoreSquareDensity ψstar 0) :=
        scoreSquareDensity_probability _ hψstar (scoreScaleSquareRoot_compact _ transportBump_support hρ.1)
          (scoreScaleSquareRoot_mass _ transportBump_mass hρ.1) 0
      let : ∀ j,IsProbabilityMeasure (Q j) :=
        scoreScaleMeasures_probability _ transportBump_smooth transportBump_support transportBump_mass _ (scoreDyadicScale_pos hL hn)
      have hyb (j : ℕ) (t : ℝ) (i : G) : |y j t i|≤4 :=
        (show |y j t i|≤ scoreMass (y j t) from single_le_sum (f:=fun i=>|y j t i|)
          (fun _ _=>abs_nonneg _) (mem_univ i)).trans ((hY j).2.1 t)
      have hE : Continuous (scoreEarlyLoss P Q J M y) := by
        unfold scoreEarlyLoss
        apply continuous_finsetSum
        intro j _
        exact scoreTransportScale_moving_continuous (P (j+1)) (Q (j+1)) hM
          (fun i j=>by rw [abs_of_nonneg (scoreMatrix_nonneg _ _ _)]; exact scoreMatrix_le_one _ _ _)
          (y j) (hY j).1 (by norm_num : (0:ℝ)≤4) (hyb j)
      exact (hE.const_mul n).continuousOn.integrableOn_compact isCompact_Icc
    · have hys : Continuous ys := by
        rw [hy]
        have hd (k : ℕ) : 0<dyadicRadius L n k := by unfold dyadicRadius; positivity
        exact ((terminalVector_smooth r).continuous.comp
          (smoothedProbability_smooth_time _ (Cdf.cdf_smooth hd J) b v).continuous).comp (by fun_prop)
      have hb (t : ℝ) (i : G) : |ys t i|≤1 := by
        have h := scoreFinalVector_mass M finalCutoff finalNormalizer (μ' J)
          finalCutoff_nonneg finalNormalizer_pos finalNormalizer_ge t
        exact (show |ys t i|≤ scoreMass (ys t) from single_le_sum (f:=fun i=>|ys t i|)
          (fun _ _=>abs_nonneg _) (mem_univ i)).trans h.2
      have hψstar : Continuous ψstar := (scoreScaleSquareRoot_smooth _ transportBump_smooth _).continuous
      let : IsProbabilityMeasure (scoreSquareDensity ψstar 0) :=
        scoreSquareDensity_probability _ hψstar (scoreScaleSquareRoot_compact _ transportBump_support hρ.1)
          (scoreScaleSquareRoot_mass _ transportBump_mass hρ.1) 0
      have he : (fun s=>scoreTransportConditional (scoreSquareDensity ψstar s) (1:Matrix G G ℝ) ys)=
          fun s=>scoreTransportConditional (scoreTimeTranslate (scoreSquareDensity ψstar 0) s) (1:Matrix G G ℝ) ys := by
        funext s
        rw [scoreSquareDensity_translate _ hψstar]
      have hC := scoreTransportConditional_moving_continuous (scoreSquareDensity ψstar 0) Matrix.isSymm_one
        (fun i j=>by simp [Matrix.one_apply]; split_ifs <;> norm_num) ys hys (by norm_num : (0:ℝ)≤1) hb
      have hC' : Continuous (fun s=>scoreTransportConditional (scoreSquareDensity ψstar s) (1:Matrix G G ℝ) ys) := by
        rw [he]
        exact hC
      exact (hC'.const_mul (n^(9/8:ℝ))).continuousOn.integrableOn_compact isCompact_Icc
  have hV' : scorePathTotalJump (b 0) l≤Vstar := by unfold l; rw [scorePathShift_totalJump]; exact hV
  have hdamp := scoreTransport_dyadic_bound (ν:=1/8) (b 0) l
    (scorePathShift_sorted _ (scoreChartCuts_sorted b v hv) (-1/2))
    transportBump transportBump_smooth transportBump_support transportBump_mass J hJ hCG hL hn hη0 hη1
    hJmin hJmax hT hTT hτ0 hV'
  change Real.log (scoreTransportRho P Q J M y ψstar ys τ n (1/8) T) ≤
    τ*(20*Tstar*η*n+2*Vstar/L-
      (ρ/5)*n*(if min (scoreConcentration M (μ' J 0)) (scoreConcentration M (μ' J T))≤72/100 then 1 else 0)-
      scoreTransportConstant ψstar Tstar*n^(1+1/8:ℝ)*scoreDisplacement ψstar ys T) at hdamp
  rw [show (1:ℝ)+1/8=9/8 by norm_num] at hdamp
  rw [hlog]
  simp_rw [hq,hπ]
  exact hdamp

end
end Novikov
