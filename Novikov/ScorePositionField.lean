module

public import NovikovDefinitions.Curvature

public import Novikov.CurvatureTransportBridge
public import Novikov.PositionField
public import Novikov.Curvature.Connection
public import Novikov.Curvature.Equivariance

@[expose] public section

open scoped BigOperators ContDiff Matrix
open Set Finset MeasureTheory Filter

namespace Novikov

noncomputable section

variable {G : Type*} [DecidableEq G] [PseudoMetricSpace G]

theorem scorePositionRadius_pos : 0< scorePositionRadius :=
  (scoreFinalRadius_properties transportBump (by norm_num : 0<(1/100:ℝ))).1

theorem scorePositionRadius_le : scorePositionRadius≤1/64 :=
  (scoreFinalRadius_properties transportBump (by norm_num : 0<(1/100:ℝ))).2.1

omit [PseudoMetricSpace G] in
theorem scorePositionProbability_support {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (L n : ℝ) (J : ℕ) (t : ℝ) :
    (scorePositionProbability b v L n J t).support⊆univ.image b :=
  chartGlobalProbability_support _ _ _ _

theorem scorePositionProbability_window {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (L n : ℝ) (J : ℕ) (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite)
    (t : ℝ) (i k : G) (hk : scorePositionProbability b v L n J t k≠0) (hd : dist i k<6*L^2) :
    i∈labelNeighbourhood (L^2) hballs b := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp (scorePositionProbability_support b v L n J t
    (Finsupp.mem_support_iff.mpr hk))
  exact labelNeighbourhood_mem _ hballs b j hd

theorem scorePositionTerminal_support {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    {L n : ℝ} (hL : 0<L) (J : ℕ) (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) (t : ℝ) :
    (globalTerminalVector (L^2) hballs (scorePositionProbability b v L n J t)).support⊆
      labelNeighbourhood (L^2) hballs b := by
  rw [globalTerminalVector_restrict _ (by positivity) hballs _ _
    (fun i k hk hd=>scorePositionProbability_window b v L n J hballs t i k hk hd)]
  exact Finsupp.support_onFinset_subset

theorem scoreChartPositionVector_apply {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    {L n : ℝ} (hL : 0<L) (J : ℕ) (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite)
    (g : G) :
    scoreChartPositionVector b v L n J hballs g =
      ∫ t,(scorePositionRoot (-1/2-t))^2*
        globalTerminalVector (L^2) hballs (scorePositionProbability b v L n J t) g := by
  let S := labelNeighbourhood (L^2) hballs b
  let y := fun t=>globalTerminalVector (L^2) hballs (scorePositionProbability b v L n J t)
  change scoreFiniteExtend S (scorePosition scorePositionRoot (fun t i=>y t i) (-1/2)) g=_
  by_cases hg : g∈S
  · rw [scoreFiniteExtend_in S _ ⟨g,hg⟩]
    rfl
  · rw [scoreFiniteExtend_out _ _ hg]
    symm
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun t=>by
      have hz : y t g=0 := Finsupp.notMem_support_iff.mp
        (fun h=>hg (scorePositionTerminal_support b v hL J hballs t h))
      change (scorePositionRoot (-1/2-t))^2*y t g=0
      rw [hz,mul_zero]

theorem scorePositionProbability_congr {d d' : ℕ} (c : PathCalculus.Chart G d)
    (c' : PathCalculus.Chart G d') (he : c.path=c'.path)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (t : ℝ) (ht : |-1/2-t|≤ scorePositionRadius) :
    scorePositionProbability c.labels c.cuts L n J t =
      scorePositionProbability c'.labels c'.cuts L n J t := by
  have hrad := scorePositionRadius_le
  have ht' := abs_le.mp ht
  apply chartGlobalProbability_local_eq_cutIndex c.labels c.cuts c.ordered
    c'.labels c'.cuts c'.ordered L n hL hn J t (-1) 0 (by linarith) (by linarith)
  intro u hu
  let w : PathCalculus.UnitTime := ⟨u,⟨hu.1.le,hu.2⟩⟩
  exact congrArg (fun p : PathCalculus.Path G=>p.value w) he

theorem scorePositionQ_congr {d d' : ℕ} (c : PathCalculus.Chart G d)
    (c' : PathCalculus.Chart G d') (he : c.path=c'.path)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32) :
    scorePositionQ c.labels c.cuts L n J=scorePositionQ c'.labels c'.cuts L n J := by
  unfold scorePositionQ
  rw [scorePositionProbability_congr c c' he hL hn J hJ (-1/2) (by simp [scorePositionRadius_pos.le])]

theorem scoreChartPositionVector_congr {d d' : ℕ} (c : PathCalculus.Chart G d)
    (c' : PathCalculus.Chart G d') (he : c.path=c'.path)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    scoreChartPositionVector c.labels c.cuts L n J hballs=
      scoreChartPositionVector c'.labels c'.cuts L n J hballs := by
  ext g
  rw [scoreChartPositionVector_apply c.labels c.cuts hL J hballs,
    scoreChartPositionVector_apply c'.labels c'.cuts hL J hballs]
  apply integral_congr_ae
  refine Eventually.of_forall fun t=>?_
  dsimp only
  by_cases ht : |-1/2-t|≤ scorePositionRadius
  · rw [scorePositionProbability_congr c c' he hL hn J hJ t ht]
  · have hz : scorePositionRoot (-1/2-t)=0 :=
      scoreScaleSquareRoot_support transportBump transportBump_support scorePositionRadius_pos _ (lt_of_not_ge ht)
    simp [hz]

omit [PseudoMetricSpace G] in
theorem scorePositionLp_apply (x : G→₀ℝ) (g : G) : scorePositionLp x g=x g := by
  classical
  unfold scorePositionLp
  rw [lp.coeFn_sum]
  simp only [Finset.sum_apply,lp.single_apply]
  by_cases h : g∈x.support
  · rw [Finset.sum_eq_single g]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · exact fun hn=>False.elim (hn h)
  · rw [Finset.sum_eq_zero (fun i hi=>by have hn : g≠i:=fun e=>h (e ▸ hi); simp [hn])]
    exact (Finsupp.notMem_support_iff.mp h).symm

theorem scoreChartLabels_mem {d : ℕ} (b : Fin (d+1)→G) {r : ℝ} (hr : 0<r)
    (hballs : ∀ k : G,(Metric.ball k (6*r)).Finite) (i : Fin (d+1)) :
    b i∈labelNeighbourhood r hballs b :=
  labelNeighbourhood_mem r hballs b i (by rw [dist_self]; positivity)

theorem scorePositionQ_restrict {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (hv : Monotone v) {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    let S := labelNeighbourhood (L^2) hballs b
    let hb : ∀ i,b i∈S := scoreChartLabels_mem b (show 0<L^2 by positivity) hballs
    scorePositionQ b v L n J =
      scoreConcentration (scoreMatrix (G:=S) (L^2))
        (smoothedProbability (Cdf.cdf (dyadicRadius L n) J) (restrictedChartLabels S b hb) v (-1/2)) := by
  let : Nonempty G := ⟨b 0⟩
  intro S hb
  let μ := scorePositionProbability b v L n J (-1/2)
  have hd (j : ℕ) : 0<dyadicRadius L n j := by unfold dyadicRadius; positivity
  have hP := Cdf.cdf_dist' hd J
  have hnon (i : G) : 0≤μ i := by
    change 0≤chartGlobalProbability (Cdf.cdf (dyadicRadius L n) J) b v (-1/2) i
    rw [chartGlobalProbability_apply]
    exact smoothedProbability_nonneg _ hP.mono hP.nonneg hP.le_one b v hv _ i
  unfold scorePositionQ
  rw [scoreGlobalConcentration_restrict (show 0<L^2 by positivity) μ hnon S
    (fun i k hk hd=>scorePositionProbability_window b v L n J hballs (-1/2) i k hk hd)]
  congr 1
  funext i
  exact chartGlobalProbability_restrict _ b v (-1/2) S hb i

theorem scoreChartPositionVector_restrict {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    {L n : ℝ} (hL : 0<L) (J : ℕ) (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    let S := labelNeighbourhood (L^2) hballs b
    let hb : ∀ i,b i∈S := scoreChartLabels_mem b (show 0<L^2 by positivity) hballs
    scoreChartPositionVector b v L n J hballs=
      scoreFiniteExtend S (scorePosition scorePositionRoot (fun t=>
        terminalVector (L^2) (smoothedProbability (Cdf.cdf (dyadicRadius L n) J)
          (restrictedChartLabels S b hb) v t)) (-1/2)) := by
  intro S hb
  unfold scoreChartPositionVector scoreGlobalPosition
  congr 1
  funext i
  unfold scorePosition
  congr 1
  funext t
  congr 1
  let μ := scorePositionProbability b v L n J t
  have h := globalTerminalVector_restrict (L^2) (by positivity) hballs μ S
    (fun i k hk hd=>scorePositionProbability_window b v L n J hballs t i k hk hd)
  change globalTerminalVector (L^2) hballs μ i=
    terminalVector (L^2) (smoothedProbability (Cdf.cdf (dyadicRadius L n) J)
      (restrictedChartLabels S b hb) v t) i
  rw [h,scoreFiniteExtend_in]
  have he : (fun i:S=>μ i)=
      smoothedProbability (Cdf.cdf (dyadicRadius L n) J) (restrictedChartLabels S b hb) v t :=
    funext (chartGlobalProbability_restrict _ b v t S hb)
  rw [he]

theorem scorePositionQ_range {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    scorePositionQ b v L n J∈Set.Icc 0 1 := by
  rw [scorePositionQ_restrict b v hv hL hn J hballs]
  let S := labelNeighbourhood (L^2) hballs b
  let hb : ∀ i,b i∈S := scoreChartLabels_mem b (by positivity) hballs
  let μ := smoothedProbability (Cdf.cdf (dyadicRadius L n) J) (restrictedChartLabels S b hb) v (-1/2)
  have hd (j : ℕ) : 0<dyadicRadius L n j := by unfold dyadicRadius; positivity
  have hP := Cdf.cdf_dist' hd J
  have hp (i : S) : 0≤μ i := smoothedProbability_nonneg _ hP.mono hP.nonneg hP.le_one _ v hv _ i
  have hm : ∑ i,μ i=1 := smoothedProbability_mass _ _ v _
  change ‖scoreMatrix (L^2) *ᵥ μ‖∈Set.Icc 0 1
  refine ⟨norm_nonneg _,(scoreMatrix_norm_le_mass
    (fun i j=>by rw [abs_of_nonneg (scoreMatrix_nonneg _ _ _)]; exact scoreMatrix_le_one _ _ _) μ).trans ?_⟩
  unfold scoreMass
  simp_rw [abs_of_nonneg (hp _)]
  exact hm.le

theorem scorePositionQ_continuous_closed {d : ℕ} (b : Fin (d+1)→G)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    Continuous (fun v : PathCalculus.closedCuts d=>scorePositionQ b v.val L n J) := by
  let S := labelNeighbourhood (L^2) hballs b
  let hb : ∀ i,b i∈S := scoreChartLabels_mem b (by positivity) hballs
  let bs := restrictedChartLabels S b hb
  have hd (j : ℕ) : 0<dyadicRadius L n j := by unfold dyadicRadius; positivity
  let F := Cdf.cdf (dyadicRadius L n) J
  have hF : Continuous F := (Cdf.cdf_smooth hd J).continuous
  have hsm : Continuous (fun v : Fin d→ℝ=>smoothedProbability F bs v (-1/2)) :=
    (smoothedProbability_smooth_joint F (Cdf.cdf_smooth hd J) bs).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hc : Continuous (fun v : Fin d→ℝ =>
      scoreConcentration (scoreMatrix (L^2)) (smoothedProbability F bs v (-1/2))) := by
    unfold scoreConcentration Matrix.mulVec dotProduct
    fun_prop
  have he : (fun v : PathCalculus.closedCuts d=>scorePositionQ b v.val L n J)=
      (fun v : PathCalculus.closedCuts d=>scoreConcentration (scoreMatrix (L^2))
        (smoothedProbability F bs v.val (-1/2))) := by
    funext v
    exact scorePositionQ_restrict b v.val v.property.2 hL hn J hballs
  rw [he]
  exact hc.comp continuous_subtype_val

omit [PseudoMetricSpace G] in
theorem scorePositionLp_extend {S : Finset G} (x : S→ℝ) :
    scorePositionLp (scoreFiniteExtend S x)=∑ i:S,lp.single 2 (i:G) (x i) := by
  classical
  let y := scoreFiniteExtend S x
  have hs : y.support⊆S := Finsupp.support_onFinset_subset
  unfold scorePositionLp
  change (∑ i∈y.support,lp.single 2 i (y i))=_
  calc
    _ = ∑ i∈S,lp.single 2 i (y i) := sum_subset hs (fun i _ hi=>by
      rw [Finsupp.notMem_support_iff.mp hi]
      exact lp.single_zero _ _)
    _ = ∑ i:S,lp.single 2 (i:G) (y i) := (Finset.sum_attach S _).symm
    _ = _ := sum_congr rfl fun i _=>by rw [scoreFiniteExtend_in S x i]

theorem scorePositionLp_continuous {d : ℕ} (b : Fin (d+1)→G)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    Continuous (fun v : Fin d→ℝ=>scorePositionLp (scoreChartPositionVector b v L n J hballs)) := by
  classical
  let S := labelNeighbourhood (L^2) hballs b
  let hb : ∀ i,b i∈S := scoreChartLabels_mem b (by positivity) hballs
  let bs := restrictedChartLabels S b hb
  have hd (j : ℕ) : 0<dyadicRadius L n j := by unfold dyadicRadius; positivity
  let F := Cdf.cdf (dyadicRadius L n) J
  let y := fun (v : Fin d→ℝ) t=>terminalVector (L^2) (smoothedProbability F bs v t)
  let π := fun v=>scorePosition scorePositionRoot (y v) (-1/2)
  have he : (fun v : Fin d→ℝ=>scorePositionLp (scoreChartPositionVector b v L n J hballs))=
      fun v=>∑ i:S,lp.single 2 (i:G) (π v i) := by
    funext v
    rw [scoreChartPositionVector_restrict b v hL J hballs,scorePositionLp_extend]
  rw [he]
  apply continuous_finsetSum
  intro i _
  have hπ : Continuous (fun v=>π v i) := by
    let f := fun (v : Fin d→ℝ) t=>(scorePositionRoot (-1/2-t))^2*y v t i
    let I := Set.Icc (-1/2-scorePositionRadius) (-1/2+scorePositionRadius)
    have hψ : Continuous scorePositionRoot := (scoreScaleSquareRoot_smooth _ transportBump_smooth _).continuous
    have hy : Continuous (Function.uncurry (fun v t=>y v t i)) :=
      (continuous_apply i).comp ((terminalVector_smooth (L^2)).continuous.comp
        (smoothedProbability_smooth_joint F (Cdf.cdf_smooth hd J) bs).continuous)
    have hf : Continuous (Function.uncurry f) :=
      ((hψ.comp (continuous_const.sub continuous_snd)).pow 2).mul hy
    have hc := continuous_parametric_integral_of_continuous (μ:=volume) hf
      (isCompact_Icc : IsCompact I)
    have he' : (fun v=>π v i)=fun v=>∫ t in I,f v t := by
      funext v
      unfold π scorePosition
      rw [←integral_indicator measurableSet_Icc]
      congr 1
      funext t
      change f v t=I.indicator (f v) t
      by_cases ht : t∈I
      · rw [Set.indicator_of_mem ht]
      · have hh : scorePositionRadius< |-1/2-t| := by
          by_contra! h
          exact ht ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩
        have hz : scorePositionRoot (-1/2-t)=0 :=
          scoreScaleSquareRoot_support _ transportBump_support scorePositionRadius_pos _ hh
        rw [Set.indicator_of_notMem ht]
        simp [f,hz]
    rw [he']
    exact hc
  exact (lp.isometry_single (E:=fun _ : G=>ℝ) (p:=2) (i:G)).continuous.comp hπ

theorem scorePositionQ_relabel {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (L n : ℝ) (J : ℕ) (e : Equiv.Perm G) (he : ∀ i j,dist (e i) (e j)=dist i j) :
    scorePositionQ (fun i=>e (b i)) v L n J=scorePositionQ b v L n J := by
  unfold scorePositionQ scorePositionProbability
  rw [chartGlobalProbability_relabel _ b v _ e,scoreGlobalConcentration_equivariant (L^2) _ e he]

theorem scoreChartPositionVector_relabel {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    {L n : ℝ} (hL : 0<L) (J : ℕ) (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite)
    (e : Equiv.Perm G) (he : ∀ i j,dist (e i) (e j)=dist i j) :
    scoreChartPositionVector (fun i=>e (b i)) v L n J hballs=
      (scoreChartPositionVector b v L n J hballs).mapDomain e := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [Finsupp.mapDomain_apply_of_injective e.injective,
    scoreChartPositionVector_apply _ v hL J hballs,
    scoreChartPositionVector_apply b v hL J hballs]
  congr 1
  funext t
  unfold scorePositionProbability
  rw [chartGlobalProbability_relabel _ b v t e,
    globalTerminalVector_relabel (L^2) (show 0<L^2 by positivity) hballs _ e he,
    Finsupp.mapDomain_apply_of_injective e.injective]

theorem scoreChartPosition_good {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {L n : ℝ} (hL : 1≤L) (hn : 0<n) (J : ℕ) (hJ : 0<J)
    (hJmax : 1/32<dyadicRadius L n (J+1))
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite)
    (hq : 70/100< scorePositionQ b v L n J) :
    let π := scoreChartPositionVector b v L n J hballs
    (∀ g,0≤π g) ∧ π.sum (fun _ a=>a)=1 ∧
      ∀ g h,π g≠0→π h≠0→dist g h<4*L^2 := by
  intro π
  have hLpos : 0<L := by linarith
  let S := labelNeighbourhood (L^2) hballs b
  let hb : ∀ i,b i∈S := scoreChartLabels_mem b (by positivity) hballs
  let bs := restrictedChartLabels S b hb
  let F := Cdf.cdf (dyadicRadius L n) J
  let ys := fun t=>terminalVector (L^2) (smoothedProbability F bs v t)
  let πs := scorePosition scorePositionRoot ys (-1/2)
  have hπ : π=scoreFiniteExtend S πs := scoreChartPositionVector_restrict b v hLpos J hballs
  have hq' : 70/100< scoreConcentration (scoreMatrix (L^2)) (smoothedProbability F bs v (-1/2)) := by
    rw [scorePositionQ_restrict b v hv hLpos hn J hballs] at hq
    exact hq
  let δ := dyadicRadius L n
  let Q := scoreScaleMeasures transportBump (scoreDyadicScale L n)
  let μ := scoreAverages Q (scorePathProbability (bs 0) (scoreChartCuts bs v)
      (scoreSquareDensity (scoreScaleSquareRoot transportBump (L/n)) 0))
  have hd (j : ℕ) : 0<δ j := by unfold δ dyadicRadius; positivity
  have hμ (j : ℕ) : μ j=smoothedProbability (Cdf.cdf δ j) bs v := by
    funext t i
    have h := scoreChartProbability_all bs v hv δ hd j t i
    have hzero : δ 0=L/n := by simp [δ,dyadicRadius]
    rw [hzero] at h
    exact h
  have hg := scoreFinalPosition_dyadic_good (bs 0) (scoreChartCuts bs v) transportBump
    transportBump_smooth transportBump_support transportBump_mass hL hn J hJ hJmax (-1/2)
  have hq'' : 70/100< scoreConcentration (scoreMatrix (L^2)) (μ J (-1/2)) := by
    rw [hμ]
    exact hq'
  have hw := hg hq''
  change (∀ i,0≤ scorePosition scorePositionRoot
      (scoreFinalVector (scoreMatrix (L^2)) finalCutoff finalNormalizer (μ J)) (-1/2) i) ∧
    (∑ i,scorePosition scorePositionRoot
      (scoreFinalVector (scoreMatrix (L^2)) finalCutoff finalNormalizer (μ J)) (-1/2) i)=1 ∧ _ at hw
  rw [hμ J] at hw
  have hdia := hw.2.2.2
  change ∀ i j : S,
    scorePosition scorePositionRoot (scoreFinalVector (scoreMatrix (L^2)) finalCutoff finalNormalizer (μ J)) (-1/2) i≠0 →
    scorePosition scorePositionRoot (scoreFinalVector (scoreMatrix (L^2)) finalCutoff finalNormalizer (μ J)) (-1/2) j≠0 →
    dist i j<4*L^2 at hdia
  rw [hμ J] at hdia
  have hw' : (∀ i,0≤πs i) ∧ (∑ i,πs i)=1 ∧
      ∀ i j : S,πs i≠0→πs j≠0→dist i j<4*L^2 := ⟨hw.1,hw.2.1,hdia⟩
  have hSupp : π.support⊆S := by rw [hπ]; exact Finsupp.support_onFinset_subset
  refine ⟨?_,?_,?_⟩
  · intro g
    by_cases h : g∈S
    · rw [hπ,scoreFiniteExtend_in S πs ⟨g,h⟩]
      exact hw'.1 _
    · rw [hπ,scoreFiniteExtend_out _ _ h]
  · rw [Finsupp.sum_of_support_subset π hSupp _ (by intros; rfl),←Finset.sum_attach]
    have he : ∀ i:S,π i=πs i := fun i=>by rw [hπ,scoreFiniteExtend_in]
    simp_rw [he]
    exact hw'.2.1
  · intro g h hg hh
    have hgS : g∈S := hSupp (Finsupp.mem_support_iff.mpr hg)
    have hhS : h∈S := hSupp (Finsupp.mem_support_iff.mpr hh)
    have h1 : πs ⟨g,hgS⟩≠0 := by rw [←scoreFiniteExtend_in S πs ⟨g,hgS⟩,←hπ]; exact hg
    have h2 : πs ⟨h,hhS⟩≠0 := by rw [←scoreFiniteExtend_in S πs ⟨h,hhS⟩,←hπ]; exact hh
    exact hw'.2.2 _ _ h1 h2

variable [Group G]

def scorePathChart (x : PathCalculus.Path G) : Σ d,PathCalculus.Chart G d :=
  ⟨Classical.choose (PathCalculus.Chart.exists_chart x),
    Classical.choose (Classical.choose_spec (PathCalculus.Chart.exists_chart x))⟩

omit [DecidableEq G] [PseudoMetricSpace G] in
theorem scorePathChart_path (x : PathCalculus.Path G) : (scorePathChart x).2.path=x :=
  Classical.choose_spec (Classical.choose_spec (PathCalculus.Chart.exists_chart x))

def scorePositionPathQ (L n : ℝ) (J : ℕ) (x : PathCalculus.Path G) : ℝ :=
  scorePositionQ (scorePathChart x).2.labels (scorePathChart x).2.cuts L n J

def scorePositionPathVector (L n : ℝ) (J : ℕ)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) (x : PathCalculus.Path G) : G→₀ℝ :=
  scoreChartPositionVector (scorePathChart x).2.labels (scorePathChart x).2.cuts L n J hballs

theorem scorePositionPathQ_chart {d : ℕ} (c : PathCalculus.Chart G d)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32) :
    scorePositionPathQ L n J c.path=scorePositionQ c.labels c.cuts L n J :=
  scorePositionQ_congr (scorePathChart c.path).2 c (scorePathChart_path c.path) hL hn J hJ

theorem scorePositionPathVector_chart {d : ℕ} (c : PathCalculus.Chart G d)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    scorePositionPathVector L n J hballs c.path=scoreChartPositionVector c.labels c.cuts L n J hballs :=
  scoreChartPositionVector_congr (scorePathChart c.path).2 c (scorePathChart_path c.path) hL hn J hJ hballs

theorem scorePositionPathProbability_agree {d : ℕ} (x : PathCalculus.Path G)
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (he : ∀ t : PathCalculus.UnitTime,x.value t=b (PathCalculus.Chart.cutIndex v t))
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (t : ℝ) (ht : |-1/2-t|≤ scorePositionRadius) :
    scorePositionProbability (scorePathChart x).2.labels (scorePathChart x).2.cuts L n J t=
      scorePositionProbability b v L n J t := by
  let c := (scorePathChart x).2
  have hrad := scorePositionRadius_le
  have ht' := abs_le.mp ht
  apply chartGlobalProbability_local_eq_cutIndex c.labels c.cuts c.ordered
    b v hv L n hL hn J t (-1) 0 (by linarith) (by linarith)
  intro u hu
  let w : PathCalculus.UnitTime := ⟨u,⟨hu.1.le,hu.2⟩⟩
  change c.path.value w = _
  rw [show c.path=x from scorePathChart_path x]
  exact he w

theorem scorePositionPathQ_agree {d : ℕ} (x : PathCalculus.Path G)
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (he : ∀ t : PathCalculus.UnitTime,x.value t=b (PathCalculus.Chart.cutIndex v t))
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32) :
    scorePositionPathQ L n J x=scorePositionQ b v L n J := by
  unfold scorePositionPathQ scorePositionQ
  rw [scorePositionPathProbability_agree x b v hv he hL hn J hJ (-1/2) (by simp [scorePositionRadius_pos.le])]

theorem scorePositionPathVector_agree {d : ℕ} (x : PathCalculus.Path G)
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    (he : ∀ t : PathCalculus.UnitTime,x.value t=b (PathCalculus.Chart.cutIndex v t))
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ) (hJ : dyadicRadius L n J≤1/32)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    scorePositionPathVector L n J hballs x=scoreChartPositionVector b v L n J hballs := by
  ext g
  unfold scorePositionPathVector
  rw [scoreChartPositionVector_apply _ _ hL J hballs,scoreChartPositionVector_apply _ _ hL J hballs]
  apply integral_congr_ae
  refine Eventually.of_forall fun t=>?_
  dsimp only
  by_cases ht : |-1/2-t|≤ scorePositionRadius
  · rw [scorePositionPathProbability_agree x b v hv he hL hn J hJ t ht]
  · have hz : scorePositionRoot (-1/2-t)=0 :=
      scoreScaleSquareRoot_support transportBump transportBump_support scorePositionRadius_pos _ (lt_of_not_ge ht)
    simp [hz]

theorem scorePositionPathVector_support (L n : ℝ) (J : ℕ)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) (x : PathCalculus.Path G) :
    Function.support (fun g=>scorePositionLp (scorePositionPathVector L n J hballs x) g)=
      ((scorePositionPathVector L n J hballs x).support : Set G) := by
  ext i
  simp [scorePositionLp_apply,Finsupp.mem_support_iff]

def scorePositionField {H A : Type*} [Group H] [DecidableEq H] [Fintype A]
    (P : Group.Generators H A) (L n : ℝ) (hL : 1≤L) (hn : 0<n)
    (J : ℕ) (hJ : 0<J) (hJmin : dyadicRadius L n J≤1/32)
    (hJmax : 1/32<dyadicRadius L n (J+1)) :
    letI := P.normedGroup
    PathCalculus.PositionField H (scoreWordBall P ⌈4*L^2⌉₊).card := by
  classical
  letI := P.normedGroup
  let hballs := fun k : H=>scoreWordMetric_ball_finite P k (6*L^2)
  let Q := scorePositionPathQ (G:=H) L n J
  let V := scorePositionPathVector L n J hballs
  let π := fun x=>scorePositionLp (V x)
  have hLpos : 0<L := by linarith
  have hQchart {d : ℕ} (c : PathCalculus.Chart H d) :
      Q c.path=scorePositionQ c.labels c.cuts L n J :=
    scorePositionPathQ_chart c hLpos hn J hJmin
  have hVchart {d : ℕ} (c : PathCalculus.Chart H d) :
      V c.path=scoreChartPositionVector c.labels c.cuts L n J hballs :=
    scorePositionPathVector_chart c hLpos hn J hJmin hballs
  have hgood (x : PathCalculus.Path H) (hx : 0.70<Q x) :
      (∀ g,0≤V x g) ∧ (V x).sum (fun _ a=>a)=1 ∧
      ∀ g h,V x g≠0→V x h≠0→dist g h<4*L^2 := by
    let c := (scorePathChart x).2
    exact scoreChartPosition_good c.labels c.cuts c.ordered hL hn J hJ hJmax hballs
      (by change 0.70< scorePositionQ c.labels c.cuts L n J at hx; norm_num at hx ⊢; exact hx)
  refine ⟨Q,π,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    let c := (scorePathChart x).2
    exact scorePositionQ_range c.labels c.cuts c.ordered hLpos hn J hballs
  · intro x g
    let c := (scorePathChart x).2
    have he : (c.translate g).path=x.translate g := by rw [PathCalculus.Chart.translate_path,scorePathChart_path]
    rw [←he,hQchart]
    let e := Equiv.mulLeft g
    have he' (i j : H) : dist (e i) (e j)=dist i j := by
      change dist (g*i) (g*j)=dist i j
      exact dist_mul_left g i j
    exact scorePositionQ_relabel c.labels c.cuts L n J e he'
  · intro x g h
    let c := (scorePathChart x).2
    have he : (c.translate g).path=x.translate g := by rw [PathCalculus.Chart.translate_path,scorePathChart_path]
    unfold π
    rw [scorePositionLp_apply,scorePositionLp_apply,←he,hVchart]
    let e := Equiv.mulLeft g
    have he' (i j : H) : dist (e i) (e j)=dist i j := by
      change dist (g*i) (g*j)=dist i j
      exact dist_mul_left g i j
    have hE : e (g⁻¹*h)=h := by change g*(g⁻¹*h)=h; group
    have hequiv := scoreChartPositionVector_relabel c.labels c.cuts (n:=n) hLpos J hballs e he'
    change scoreChartPositionVector (fun i=>e (c.labels i)) c.cuts L n J hballs h =
      scoreChartPositionVector c.labels c.cuts L n J hballs (g⁻¹*h)
    rw [hequiv]
    calc
      _ = (scoreChartPositionVector c.labels c.cuts L n J hballs).mapDomain e (e (g⁻¹*h)) := by rw [hE]
      _ = _ := Finsupp.mapDomain_apply_of_injective e.injective _ _
  · intro d b
    have he : (fun v : PathCalculus.closedCuts d=>Q (PathCalculus.closedChart b v).path)=
        fun v=>scorePositionQ b v.val L n J := funext (fun v=>hQchart (PathCalculus.closedChart b v))
    rw [he]
    exact scorePositionQ_continuous_closed b hLpos hn J hballs
  · intro d b
    have he : (fun v : PathCalculus.closedCuts d=>π (PathCalculus.closedChart b v).path)=
        fun v=>scorePositionLp (scoreChartPositionVector b v.val L n J hballs) := by
      funext v
      unfold π
      rw [hVchart]
      rfl
    rw [he]
    exact (scorePositionLp_continuous b hLpos hn J hballs).comp continuous_subtype_val
  · intro x hx g
    change 0≤ scorePositionLp (V x) g
    rw [scorePositionLp_apply]
    exact (hgood x hx).1 g
  · intro x _
    change (Function.support (fun g=>scorePositionLp (V x) g)).Finite
    rw [scorePositionPathVector_support L n J hballs x]
    exact (V x).support.finite_toSet
  · intro x hx
    change (Function.support (fun g=>scorePositionLp (V x) g)).ncard≤_
    rw [scorePositionPathVector_support L n J hballs x,Set.ncard_coe_finset]
    exact scoreWordMetric_diameter_card P (V x).support (4*L^2) fun g hg h hh=>
      (hgood x hx).2.2 g h (Finsupp.mem_support_iff.mp hg) (Finsupp.mem_support_iff.mp hh)
  · intro x hx
    change (∑ᶠ g,scorePositionLp (V x) g)=1
    simp_rw [scorePositionLp_apply]
    rw [finsum_eq_sum_of_support_subset _ (s:=(V x).support) (by
      intro i hi
      exact Finsupp.mem_support_iff.mpr hi)]
    exact (hgood x hx).2.1

omit [Group G] in
theorem scoreChartCuts_restrict_jump {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    (S : Finset G) (hb : ∀ i,b i∈S) :
    scorePathTotalJump ((restrictedChartLabels S b hb) 0)
        (scoreChartCuts (restrictedChartLabels S b hb) v)=scorePathTotalJump (b 0) (scoreChartCuts b v) := by
  have hl (p : ℝ×G) (hp : p∈scoreChartCuts b v) : p.2∈S := by
    unfold scoreChartCuts at hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact hb i.succ
  let e := fun p : ℝ×S=>(p.1,(p.2:G))
  have hInj : Function.Injective e := by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun z : ℝ×G=>z.1) h
    · exact Subtype.ext (congrArg (fun z : ℝ×G=>z.2) h)
  have hmap : (scoreChartCuts (restrictedChartLabels S b hb) v).map e=scoreChartCuts b v := by
    unfold scoreChartCuts
    rw [←List.ofFn_comp']
    rfl
  have he : scorePathLift S (scoreChartCuts b v) hl=scoreChartCuts (restrictedChartLabels S b hb) v :=
    (List.map_injective_iff.mpr hInj) ((scorePathLift_map S _ hl).trans hmap.symm)
  rw [←he,scorePathLift_totalJump]
  rfl

omit [PseudoMetricSpace G] [Group G] in
theorem scorePositionLp_extend_dist_sq (S : Finset G) (x y : S→ℝ) :
    dist (scorePositionLp (scoreFiniteExtend S x)) (scorePositionLp (scoreFiniteExtend S y))^2=
      ∑ i:S,(x i-y i)^2 := by
  rw [PathCalculus.dist_positions_sq]
  simp_rw [scorePositionLp_apply]
  have hzero (i : G) (hi : i∉S) :
      (scoreFiniteExtend S x i-scoreFiniteExtend S y i)^2=0 := by
    rw [scoreFiniteExtend_out _ _ hi,scoreFiniteExtend_out _ _ hi]; norm_num
  rw [tsum_eq_sum (fun i hi=>hzero i hi),←Finset.sum_attach]
  simp_rw [scoreFiniteExtend_in]
  rfl

omit [Group G] in
theorem scorePositionQ_shift_restrict {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {L n : ℝ} (hL : 0<L) (hn : 0<n) (J : ℕ)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) (s : ℝ) :
    let S := labelNeighbourhood (L^2) hballs b
    let hb : ∀ i,b i∈S := scoreChartLabels_mem b (show 0<L^2 by positivity) hballs
    scorePositionQ b (fun i=>v i-s) L n J =
      scoreConcentration (scoreMatrix (G:=S) (L^2))
        (smoothedProbability (Cdf.cdf (dyadicRadius L n) J) (restrictedChartLabels S b hb) v (s+(-1/2))) := by
  intro S hb
  rw [scorePositionQ_restrict b (fun i=>v i-s) (fun i j h=>sub_le_sub_right (hv h) s) hL hn J hballs]
  rw [chartProbability_shift _ _ v s (-1/2),add_comm]

omit [Group G] in
theorem scoreChartPositionVector_shift_restrict {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ)
    {L n : ℝ} (hL : 0<L) (J : ℕ)
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) (s : ℝ) :
    let S := labelNeighbourhood (L^2) hballs b
    let hb : ∀ i,b i∈S := scoreChartLabels_mem b (show 0<L^2 by positivity) hballs
    scoreChartPositionVector b (fun i=>v i-s) L n J hballs =
      scoreFiniteExtend S (scorePosition scorePositionRoot (fun t=>
        terminalVector (L^2) (smoothedProbability (Cdf.cdf (dyadicRadius L n) J)
          (restrictedChartLabels S b hb) v t)) (s+(-1/2))) := by
  intro S hb
  rw [scoreChartPositionVector_restrict b (fun i=>v i-s) hL J hballs]
  have he : (fun t=>terminalVector (L^2) (smoothedProbability (Cdf.cdf (dyadicRadius L n) J)
      (restrictedChartLabels S b hb) (fun i=>v i-s) t))=
    fun t=>terminalVector (L^2) (smoothedProbability (Cdf.cdf (dyadicRadius L n) J)
      (restrictedChartLabels S b hb) v (t+s)) := by
    funext t
    rw [chartProbability_shift]
  rw [he]
  let y := fun t=>terminalVector (L^2) (smoothedProbability (Cdf.cdf (dyadicRadius L n) J)
    (restrictedChartLabels S b hb) v t)
  change scoreFiniteExtend S (scorePosition scorePositionRoot (fun t=>y (t+s)) (-1/2))=
    scoreFiniteExtend S (scorePosition scorePositionRoot y (s+(-1/2)))
  rw [scorePosition_shift_time,add_comm (-1/2:ℝ) s]

omit [Group G] in
theorem chartGlobalTheta_transport_bound {d : ℕ}
    (b : Fin (d+1)→G) (v : Fin d→ℝ) (hv : Monotone v)
    {L n CG η T Tstar τ Vstar : ℝ} (hL : 1≤L) (hn : 0<n) (hCG : 4≤CG)
    (hη0 : 0<η) (hη1 : η≤1/1000) (J : ℕ) (hJ : 0<J)
    (hJmin : dyadicRadius L n J≤1/32) (hJmax : 1/32<dyadicRadius L n (J+1))
    (hT : 2≤T) (hTT : T≤Tstar) (hτ0 : 0≤ τ) (hτ1 : τ≤1)
    (hV : scorePathTotalJump (b 0) (scoreChartCuts b v)≤Vstar)
    (hη : ∀ j : ℕ,0<η/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ,0< scoreLambda CG (L^2) (η/(2+(j:ℝ))^2))
    (hballs : ∀ k : G,(Metric.ball k (6*L^2)).Finite) :
    let r := L^2
    let hr : 0<r := by dsimp [r]; positivity
    let ρ := scorePositionRadius
    let q := fun s=>scorePositionQ b (fun i=>v i-s) L n J
    let π := fun s=>scorePositionLp (scoreChartPositionVector b (fun i=>v i-s) L n J hballs)
    let logRho := ∫ s in Set.Icc 0 T,-(∑ i,chartGlobalThetaCoefficient b v r L n ρ CG η J hr hη hlam hballs s τ i)
    logRho≤ τ*(20*Tstar*η*n+2*Vstar/L-
      (ρ/5)*n*(if min (q 0) (q T)≤72/100 then 1 else 0)-
      scoreTransportConstant scorePositionRoot Tstar*n^(9/8:ℝ)*dist (π T) (π 0)^2) := by
  intro r hr ρ q π logRho
  have hLpos : 0<L := by linarith
  let S := labelNeighbourhood r hballs b
  have hb : ∀ i,b i∈S := scoreChartLabels_mem b hr hballs
  let bs := restrictedChartLabels S b hb
  have hS : ∀ i : Fin (d+1),∀ g,dist g (b i)<6*r → g∈S :=
    fun i g h=>labelNeighbourhood_mem r hballs b i h
  have hθ (s : ℝ) (i : Fin d) :
      chartGlobalThetaCoefficient b v r L n ρ CG η J hr hη hlam hballs s τ i=
        chartThetaCoefficient bs v r L n ρ CG η J hη hlam s τ i :=
    chartGlobalThetaCoefficient_restrict b v r L n ρ CG η hLpos hn J hr hη hlam hballs S hS s τ i
  have hV' : scorePathTotalJump (bs 0) (scoreChartCuts bs v)≤Vstar := by
    exact (scoreChartCuts_restrict_jump b v S hb).trans_le hV
  have hbnd := chartTheta_transport_bound bs v hv hL hn hCG hη0 hη1 J hJ hJmin hJmax
    hT hTT hτ0 hτ1 hV' hη hlam
  let M := scoreMatrix (G:=S) r
  let F := Cdf.cdf (dyadicRadius L n) J
  let μ := smoothedProbability F bs v
  let ystar := fun t=>terminalVector r (μ t)
  let qs := fun s=>scoreConcentration M (μ (s+(-1/2)))
  let πs := fun s=>scorePosition scorePositionRoot ystar (s+(-1/2))
  have hq (s : ℝ) : q s=qs s := scorePositionQ_shift_restrict b v hv hLpos hn J hballs s
  have hp (s : ℝ) : π s=scorePositionLp (scoreFiniteExtend S (πs s)) := by
    unfold π
    rw [scoreChartPositionVector_shift_restrict b v hLpos J hballs s]
  have hlog : logRho=∫ s in Set.Icc 0 T,-(∑ i,chartThetaCoefficient bs v r L n ρ CG η J hη hlam s τ i) := by
    unfold logRho
    simp_rw [hθ]
  rw [hlog]
  simp_rw [hq,hp]
  rw [scorePositionLp_extend_dist_sq]
  exact hbnd


end
end Novikov
