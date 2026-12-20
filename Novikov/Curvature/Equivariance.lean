module

public import Novikov.Curvature.GlobalChart

@[expose] public section

open MeasureTheory Finset Filter Set
open scoped BigOperators

namespace Novikov

noncomputable section

variable {G : Type*} [DecidableEq G] [PseudoMetricSpace G]

omit [PseudoMetricSpace G] in
theorem chartGlobalProbability_relabel {d : ℕ} (F : ℝ → ℝ) (b : Fin (d+1) → G) (v : Fin d → ℝ) (t : ℝ) (e : Equiv.Perm G) :
    chartGlobalProbability F (fun i => e (b i)) v t = (chartGlobalProbability F b v t).mapDomain e := by
  ext x
  obtain ⟨g,rfl⟩ := e.surjective x
  rw [Finsupp.mapDomain_apply_of_injective e.injective,chartGlobalProbability_apply,chartGlobalProbability_apply]
  unfold smoothedProbability labelDelta
  simp only [Equiv.apply_eq_iff_eq]

theorem globalTerminalNumerator_relabel (r : ℝ) (hr : 0 < r)
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (μ : G→₀ℝ) (e : Equiv.Perm G)
    (he : ∀ i j, dist (e i) (e j)=dist i j) :
    globalTerminalNumerator r hballs (μ.mapDomain e) = (globalTerminalNumerator r hballs μ).mapDomain e := by
  ext x
  obtain ⟨g,rfl⟩ := e.surjective x
  rw [Finsupp.mapDomain_apply_of_injective e.injective,globalTerminalNumerator_apply r hr,
    globalTerminalNumerator_apply r hr,scoreGlobalAction_relabel r e he μ g]

theorem globalTerminalVector_relabel (r : ℝ) (hr : 0 < r)
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (μ : G→₀ℝ) (e : Equiv.Perm G)
    (he : ∀ i j, dist (e i) (e j)=dist i j) :
    globalTerminalVector r hballs (μ.mapDomain e) = (globalTerminalVector r hballs μ).mapDomain e := by
  unfold globalTerminalVector
  rw [globalTerminalNumerator_relabel r hr hballs μ e he,Finsupp.mapDomain_smul]
  let χ := globalTerminalNumerator r hballs μ
  have heq : (χ.mapDomain e).sum (fun _ a => a) = χ.sum (fun _ a => a) := Finsupp.sum_mapDomain_index (by intro; rfl) (by intros; rfl)
  change (finalNormalizer ((χ.mapDomain e).sum (fun _ a => a)))⁻¹ • χ.mapDomain e = (finalNormalizer (χ.sum (fun _ a => a)))⁻¹ • χ.mapDomain e
  rw [heq]

theorem chartGlobalField_relabel {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (t : ℝ) (e : Equiv.Perm G)
    (he : ∀ i j, dist (e i) (e j)=dist i j) :
    chartGlobalField (fun i => e (b i)) v r L n CG ηstar J hr hη hlam hballs j t =
      (chartGlobalField b v r L n CG ηstar J hr hη hlam hballs j t).mapDomain e := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [chartGlobalField,Fin.lastCases_last]
    rw [chartGlobalProbability_relabel,globalTerminalVector_relabel r hr hballs _ e he]
  · simp only [chartGlobalField,Fin.lastCases_castSucc]
    rw [chartGlobalProbability_relabel,scoreGlobalMap_equivariant hr (hη k.val) (hlam k.val).le hballs _ e he]

theorem chartGlobalFieldDerivative_relabel {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (i : Fin d) (t : ℝ) (e : Equiv.Perm G)
    (he : ∀ i j, dist (e i) (e j)=dist i j) (g : G) :
    chartGlobalFieldDerivative (fun i => e (b i)) v r L n CG ηstar J hr hη hlam hballs j i t (e g) =
      chartGlobalFieldDerivative b v r L n CG ηstar J hr hη hlam hballs j i t g := by
  unfold chartGlobalFieldDerivative
  congr 1
  funext q
  rw [chartGlobalField_relabel b (Function.update v i q) r L n CG ηstar J hr hη hlam hballs j t e he,
    Finsupp.mapDomain_apply_of_injective e.injective]

theorem labelNeighbourhood_relabel {d : ℕ} (r : ℝ) (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite)
    (b : Fin (d+1) → G) (e : Equiv.Perm G) (he : ∀ i j, dist (e i) (e j)=dist i j) :
    labelNeighbourhood r hballs (fun i => e (b i)) = (labelNeighbourhood r hballs b).image e := by
  ext x
  obtain ⟨g,rfl⟩ := e.surjective x
  constructor
  · intro hx
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.1 hk
    have hd : dist (e g) (e (b a))<6*r := Metric.mem_ball.mp ((hballs (e (b a))).mem_toFinset.1 hx)
    rw [he] at hd
    exact Finset.mem_image.2 ⟨g,labelNeighbourhood_mem r hballs b a hd,rfl⟩
  · intro hx
    obtain ⟨x,hx,hxg⟩ := Finset.mem_image.1 hx
    have heq : x=g := e.injective hxg
    subst x
    obtain ⟨k,hk,hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.1 hk
    apply labelNeighbourhood_mem r hballs (fun i => e (b i)) a
    change dist (e g) (e (b a))<6*r
    rw [he]
    exact Metric.mem_ball.mp ((hballs (b a)).mem_toFinset.1 hx)

theorem globalCurvatureMatrix_relabel (r : ℝ) (J : ℕ) (j : Fin (J+1)) (e : Equiv.Perm G)
    (he : ∀ i j, dist (e i) (e j)=dist i j) (g h : G) :
    globalCurvatureMatrix r J j (e g) (e h) = globalCurvatureMatrix r J j g h := by
  unfold globalCurvatureMatrix scoreKernel
  simp [he]

theorem globalThetaIntegrand_relabel {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (j : Fin (J+1)) (i : Fin d) (t u : ℝ) (e : Equiv.Perm G)
    (he : ∀ i j, dist (e i) (e j)=dist i j) :
    globalThetaIntegrand (fun i => e (b i)) v r L n CG ηstar J hr hη hlam hballs (labelNeighbourhood r hballs (fun i => e (b i))) j i t u =
      globalThetaIntegrand b v r L n CG ηstar J hr hη hlam hballs (labelNeighbourhood r hballs b) j i t u := by
  unfold globalThetaIntegrand
  rw [labelNeighbourhood_relabel r hballs b e he,Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hm := globalCurvatureMatrix_relabel r J j e he g h
  have hd := chartGlobalFieldDerivative_relabel b v r L n CG ηstar J hr hη hlam hballs j i t e he g
  have hy := congrArg (fun f : G→₀ℝ => f (e h)) (chartGlobalField_relabel b v r L n CG ηstar J hr hη hlam hballs j u e he)
  rw [Finsupp.mapDomain_apply_of_injective e.injective] at hy
  exact congrArg₂ (·*·) hm (congrArg₂ (·*·) hd hy)

theorem chartGlobalThetaCoefficient_relabel {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n ρ CG ηstar : ℝ) (J : ℕ) (hr : 0 < r) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (hballs : ∀ k : G, (Metric.ball k (6*r)).Finite) (s τ : ℝ) (i : Fin d) (e : Equiv.Perm G)
    (he : ∀ i j, dist (e i) (e j)=dist i j) :
    chartGlobalThetaCoefficient (fun i => e (b i)) v r L n ρ CG ηstar J hr hη hlam hballs s τ i =
      chartGlobalThetaCoefficient b v r L n ρ CG ηstar J hr hη hlam hballs s τ i := by
  unfold chartGlobalThetaCoefficient
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg Neg.neg
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  apply congrArg (fun x : ℝ => chartCurvatureKernels L n ρ J s τ j z.1 z.2 * x)
  exact globalThetaIntegrand_relabel b v r L n CG ηstar J hr hη hlam hballs j i z.1 z.2 e he

end
end Novikov
