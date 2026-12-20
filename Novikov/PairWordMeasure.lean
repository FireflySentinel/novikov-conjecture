module

public import Novikov.PathSampling
public import Novikov.WordKernel
public import Novikov.TestSeparation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set MeasureTheory MeasureTheory.VectorMeasure Sampling
open scoped VectorMeasure ENNReal

variable {G D : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CompleteSpace D]

def pairWordRow (C : ChartConnection G) (weight : RowIndex G → ℝ) (w z : SmoothedWord G)
    (i : RowIndex G × RowIndex G) (a : D) : VectorMeasure (RowIndex G × RowIndex G) D :=
  ∑ p : w.Monomial × z.Monomial,
    VectorMeasure.dirac (w.output p.1,z.output p.2)
      ((w.weightedRowCoefficient C weight i.1 p.1 * z.weightedRowCoefficient C weight i.2 p.2) • a)

omit [CompleteSpace D] in
theorem pairWordRow_rect (C : ChartConnection G) (weight : RowIndex G → ℝ) (w z : SmoothedWord G)
    (i : RowIndex G × RowIndex G) (a : D)
    (S U : Set (RowIndex G)) (hS : MeasurableSet S) (hU : MeasurableSet U) :
    pairWordRow C weight w z i a (S ×ˢ U) =
      (w.weightedRows C weight i.1 S * z.weightedRows C weight i.2 U) • a := by
  classical
  unfold pairWordRow SmoothedWord.weightedRows atomicRow
  simp only [_root_.sum_apply,Fintype.sum_prod_type]
  rw [Finset.sum_mul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hj : w.output j ∈ S <;> by_cases hk : z.output k ∈ U <;>
    simp [hS,hU,hS.prod hU,hj,hk]

theorem pairWordRow_integral [Countable G]
    (C : ChartConnection G) (weight : RowIndex G → ℝ) (w z : SmoothedWord G)
    (i : RowIndex G × RowIndex G) (a : D) (f g : RowIndex G → ℝ) :
    (∫ᵛ x, f x.1 * g x.2 ∂•(pairWordRow C weight w z i a)) =
      ((∫ᵛ x, f x ∂[rowMul; w.weightedRows C weight i.1]) *
       (∫ᵛ y, g y ∂[rowMul; z.weightedRows C weight i.2])) • a := by
  have h1 (p : w.Monomial × z.Monomial) : (VectorMeasure.dirac (w.output p.1,z.output p.2)
      ((w.weightedRowCoefficient C weight i.1 p.1 * z.weightedRowCoefficient C weight i.2 p.2) • a)).Integrable
      (fun x => f x.1*g x.2) := by
    rw [VectorMeasure.Integrable,variation_dirac]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have h2 (j : w.Monomial) : (VectorMeasure.dirac (w.output j)
      (w.weightedRowCoefficient C weight i.1 j)).Integrable f := by
    rw [VectorMeasure.Integrable,variation_dirac]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have h3 (k : z.Monomial) : (VectorMeasure.dirac (z.output k)
      (z.weightedRowCoefficient C weight i.2 k)).Integrable g := by
    rw [VectorMeasure.Integrable,variation_dirac]
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [pairWordRow,integral_finsetSum_vectorMeasure (fun p _ => h1 p),
    SmoothedWord.weightedRows,atomicRow,integral_finsetSum_vectorMeasure (fun j _ => h2 j),
    SmoothedWord.weightedRows,atomicRow,integral_finsetSum_vectorMeasure (fun k _ => h3 k)]
  simp_rw [VectorMeasure.integral_dirac]
  rw [Fintype.sum_prod_type,Finset.sum_mul,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  change ((f (w.output j)*g (z.output k)) •
      ((w.weightedRowCoefficient C weight i.1 j*z.weightedRowCoefficient C weight i.2 k) • a)) =
    ((w.weightedRowCoefficient C weight i.1 j*f (w.output j)) *
      (z.weightedRowCoefficient C weight i.2 k*g (z.output k))) • a
  rw [smul_smul]
  congr 1
  ring

theorem pairWordRow_test [Countable G] (C : ChartConnection G) (w z : SmoothedWord G)
    (i : RowIndex G × RowIndex G) (a : D) (F H : TestForm G) (hw : w.valid) (hz : z.valid) :
    (∫ᵛ x, x.1.eval F.charts * x.2.eval H.charts ∂•(pairWordRow C (fun _ => 1) w z i a)) =
      (i.1.eval (w.operator C F.charts) * i.2.eval (z.operator C H.charts)) • a := by
  have he (q : SmoothedWord G) (j : RowIndex G) :
      q.weightedRows C (fun _ => 1) j = q.rows C j := by
    unfold SmoothedWord.weightedRows SmoothedWord.rows
    congr 1
    funext k
    simp [SmoothedWord.weightedRowCoefficient]
  rw [pairWordRow_integral C (fun _ => 1) w z i a (fun x => x.eval F.charts) (fun x => x.eval H.charts),
    he,he,←w.integral_representation C i.1 F hw,←z.integral_representation C i.2 H hz]

omit [CompleteSpace D] in
theorem samplePairWord_measure {ι : Type*} [Fintype ι]
    (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (cells : ι → Set (RowIndex G)) (points : ι → RowIndex G)
    (w z : SmoothedWord G) (a : D) (hC : ∀ i, MeasurableSet (cells i))
    (i j : ι × ι) :
    samplePairWord C weight cells points w z a i j =
      pairWordRow C weight w z (points i.1,points j.2) a (cells j.1 ×ˢ cells i.2) := by
  rw [pairWordRow_rect _ _ _ _ _ _ _ _ (hC _) (hC _)]
  rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Bost Bost.Analytic Cut IntegratedWords Sampling MeasureTheory MeasureTheory.VectorMeasure
open scoped NNReal Matrix.Norms.Operator VectorMeasure

variable {G A : Type*} {d : Type} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [Fintype d] [DecidableEq d]
  {m : ℕ} {q : IntegratedWord m} {u : Times m} (g : Fin (m+1) → G)
  (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ sideTime q s u)

def kernelPairRow (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (p : Matrix d d (CutAlgebra α)) (i : RowIndex G × RowIndex G) (h : G) :
    VectorMeasure (RowIndex G × RowIndex G) (Matrix d d (BanachUnitization ℂ A)) :=
  pairWordRow C weight (kernelSide q u g hu ht .x) (kernelSide q u g hu ht .y) i
    ((wordSign q u g .x * wordSign q u g .y) • coefficientLift α d (wordBlock p (List.ofFn g)) h)

theorem kernelPairRow_test [Countable G] (hr : RegularTimes u) (hq : NormalWord q.word)
    {C : ChartConnection G} (hC : Invariant C) (p : Matrix d d (CutAlgebra α))
    (i j : RowIndex G) (F H : TestForm G) (h : G) :
    (∫ᵛ x, x.1.eval F.charts*x.2.eval H.charts ∂•(kernelPairRow g hu ht C (fun _ => 1) p (i,j) h)) =
      evaluateTerm C (wordAction α d) (coefficientLift α d p) q u g (i.test F) (j.test H) h := by
  rw [kernelPairRow,pairWordRow_test _ _ _ _ _ _ _ (kernelSide_valid g hu ht hr .x)
      (kernelSide_valid g hu ht hr .y),evaluateTerm_kernel g hu ht hr hq hC]
  rw [← (kernelSide q u g hu ht .x).integral_representation C i F (kernelSide_valid g hu ht hr .x),
    ← (kernelSide q u g hu ht .y).integral_representation C j H (kernelSide_valid g hu ht hr .y)]
  rw [smul_smul]
  have he : (i.eval ((kernelSide q u g hu ht .x).operator C F.charts) *
        j.eval ((kernelSide q u g hu ht .y).operator C H.charts)) *
        (wordSign q u g .x * wordSign q u g .y) =
        wordSign q u g .x * i.eval ((kernelSide q u g hu ht .x).operator C F.charts) *
        (wordSign q u g .y * j.eval ((kernelSide q u g hu ht .y).operator C H.charts)) := by ring
  rw [he]
  rfl

end Novikov.PathCalculus

namespace Novikov.Sampling

open Set MeasureTheory MeasureTheory.VectorMeasure Filter Topology
open scoped ENNReal VectorMeasure

variable {Ω X D : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

omit [NormedSpace ℝ D] [CompleteSpace D] in
theorem variation_finset_norm_sum_le (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (S : Finset (Set X)) (hS : ∀ E ∈ S, MeasurableSet E)
    (hd : (↑S : Set (Set X)).PairwiseDisjoint id) :
    ∑ E ∈ S, ‖μ E‖ ≤ μ.variation.real univ := by
  calc
    _ ≤ ∑ E ∈ S, μ.variation.real E :=
      Finset.sum_le_sum fun E _ => norm_measure_le_variation
    _ = μ.variation.real (⋃ E ∈ S, E) := by
      change (∑ E ∈ S, (μ.variation E).toReal) = (μ.variation (⋃ E ∈ S, id E)).toReal
      rw [measure_biUnion_finset (μ := μ.variation) hd hS,ENNReal.toReal_sum]
      · rfl
      · exact fun E _ => measure_ne_top μ.variation E
    _ ≤ _ := measureReal_mono (subset_univ _)

def integralRow (ρ : Measure Ω) (K : Ω → VectorMeasure X D)
    (hK : ∀ E : Set X, MeasurableSet E → AEStronglyMeasurable (fun u => K u E) ρ)
    (M : Ω → ℝ) (hM : Integrable M ρ) (hb : ∀ᵐ u ∂ρ, 0 ≤ M u ∧ (K u).variation univ ≤ ENNReal.ofReal (M u)) :
    VectorMeasure X D where
  measureOf' E := ∫ u, K u E ∂ρ
  empty' := by simp
  not_measurable' {E} h := by simp [VectorMeasure.not_measurable _ h]
  m_iUnion' E hE hd := by
    have hnorm (u : Ω) (hu : 0 ≤ M u ∧ (K u).variation univ ≤ ENNReal.ofReal (M u)) (i : ℕ) :
        ‖K u (E i)‖ ≤ (K u).variation.real (E i) := by
      let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
      exact norm_measure_le_variation
    have hsum (u : Ω) (hu : 0 ≤ M u ∧ (K u).variation univ ≤ ENNReal.ofReal (M u)) :
        Summable (fun i => ‖K u (E i)‖) ∧ (∑' i, ‖K u (E i)‖) ≤ M u := by
      let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
      have h := summable_measure_toReal (μ := (K u).variation) hE hd
      have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hnorm u hu) h
      refine ⟨hs,(hs.tsum_le_tsum (hnorm u hu) h).trans ?_⟩
      change (∑' i, ((K u).variation (E i)).toReal) ≤ _
      rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),← measure_iUnion hd hE]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((measure_mono (subset_univ _)).trans hu.2)).trans_eq (ENNReal.toReal_ofReal hu.1)
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (fun i u => ‖K u (E i)‖)
    · exact fun i => hK _ (hE i)
    · exact fun _ => ae_of_all _ (fun _ => le_rfl)
    · exact hb.mono fun u hu => (hsum u hu).1
    · apply hM.mono'
      · exact AEStronglyMeasurable.tsum fun i => (hK _ (hE i)).norm
      · exact hb.mono fun u hu => by rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]; exact (hsum u hu).2
    · exact ae_of_all _ fun u => (K u).m_iUnion hE hd

omit [CompleteSpace D] in
@[simp] theorem integralRow_apply (ρ : Measure Ω) (K : Ω → VectorMeasure X D)
    (hK : ∀ E : Set X, MeasurableSet E → AEStronglyMeasurable (fun u => K u E) ρ)
    (M : Ω → ℝ) (hM : Integrable M ρ) (hb : ∀ᵐ u ∂ρ, 0 ≤ M u ∧ (K u).variation univ ≤ ENNReal.ofReal (M u))
    (S : Set X) : integralRow ρ K hK M hM hb S = ∫ u, K u S ∂ρ := rfl

omit [CompleteSpace D] in
theorem integralRow_variation (ρ : Measure Ω) (K : Ω → VectorMeasure X D)
    (hK : ∀ E : Set X, MeasurableSet E → AEStronglyMeasurable (fun u => K u E) ρ)
    (M : Ω → ℝ) (hM : Integrable M ρ) (hb : ∀ᵐ u ∂ρ, 0 ≤ M u ∧ (K u).variation univ ≤ ENNReal.ofReal (M u)) :
    (integralRow ρ K hK M hM hb).variation univ ≤ ENNReal.ofReal (∫ u, M u ∂ρ) := by
  classical
  have hint (E : Set X) (hE : MeasurableSet E) : Integrable (fun u => K u E) ρ := by
    apply hM.mono' (hK E hE)
    filter_upwards [hb] with u hu
    have : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
    exact (norm_measure_le_variation (μ := K u) (E := E)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono (subset_univ E)).trans hu.2)).trans_eq
         (ENNReal.toReal_ofReal hu.1))
  by_contra! hc
  obtain ⟨P,hP,hd,hm,hlt⟩ := (integralRow ρ K hK M hM hb).exists_lt_sum_of_lt_variation MeasurableSet.univ hc
  let d := fun (E : Set X) (u : Ω) => ‖K u E‖
  have hdint (E : Set X) (hE : E ∈ P) : Integrable (d E) ρ := (hint E (hm E hE)).norm
  have hsum : ∑ E ∈ P, ‖integralRow ρ K hK M hM hb E‖ ≤ ∫ u, M u ∂ρ := by
    calc
      _ ≤ ∑ E ∈ P, ∫ u, d E u ∂ρ :=
        Finset.sum_le_sum fun E _ => norm_integral_le_integral_norm _
      _ = ∫ u, ∑ E ∈ P, d E u ∂ρ := (integral_finsetSum _ hdint).symm
      _ ≤ _ := by
        apply integral_mono_ae (integrable_finsetSum P hdint) hM
        filter_upwards [hb] with u hu
        have : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
        exact (variation_finset_norm_sum_le (K u) P hm hd).trans
          ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hu.2).trans_eq (ENNReal.toReal_ofReal hu.1))
  have hsum' : ∑ E ∈ P, ‖integralRow ρ K hK M hM hb E‖ₑ ≤
      ENNReal.ofReal (∫ u, M u ∂ρ) := by
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun E _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsum
  exact (not_lt_of_ge hsum') hlt

end Novikov.Sampling

namespace Novikov.Sampling

open Set MeasureTheory MeasureTheory.VectorMeasure Filter Topology
open scoped ENNReal VectorMeasure

variable {Ω X D : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

variable (ρ : Measure Ω) (K : Ω → VectorMeasure X D)
  (hK : ∀ E : Set X, MeasurableSet E → AEStronglyMeasurable (fun u => K u E) ρ)
  (M : Ω → ℝ) (hM : Integrable M ρ)
  (hb : ∀ᵐ u ∂ρ, 0 ≤ M u ∧ (K u).variation univ ≤ ENNReal.ofReal (M u))

include hb in
omit [CompleteSpace D] in
theorem integralRow_integral_bound (f : X → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C) :
    ∀ᵐ u ∂ρ, ‖∫ᵛ x, f x ∂•(K u)‖ ≤
      (C*‖ContinuousLinearMap.lsmul ℝ ℝ (E := D)‖)*M u := by
  filter_upwards [hb] with u hu
  let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
  exact (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hf)).trans
    (mul_le_mul_of_nonneg_left
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hu.2).trans_eq (ENNReal.toReal_ofReal hu.1))
      (by positivity))

theorem integralRow_integral_simple (f : SimpleFunc X ℝ) :
    AEStronglyMeasurable (fun u => ∫ᵛ x, f x ∂•(K u)) ρ ∧
      (∫ᵛ x, f x ∂•(integralRow ρ K hK M hM hb)) =
        ∫ u, (∫ᵛ x, f x ∂•(K u)) ∂ρ := by
  let ν := integralRow ρ K hK M hM hb
  have : IsFiniteMeasure ν.variation :=
    ⟨(integralRow_variation ρ K hK M hM hb).trans_lt ENNReal.ofReal_lt_top⟩
  change AEStronglyMeasurable (fun u => ∫ᵛ x, f x ∂•(K u)) ρ ∧ (∫ᵛ x, f x ∂•ν) = _
  have hint (f : SimpleFunc X ℝ)
      (hf : AEStronglyMeasurable (fun u => ∫ᵛ x, f x ∂•(K u)) ρ) :
      Integrable (fun u => ∫ᵛ x, f x ∂•(K u)) ρ := by
    let C := ∑ y ∈ f.range, ‖y‖
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hf' (x : X) : ‖f x‖ ≤ C :=
      Finset.single_le_sum (f := fun y : ℝ => ‖y‖) (fun _ _ => norm_nonneg _) (f.mem_range_self x)
    exact ((hM.const_mul (C*‖ContinuousLinearMap.lsmul ℝ ℝ (E := D)‖)).mono' hf
      (integralRow_integral_bound ρ K M hb f C hC hf'))
  induction f using SimpleFunc.induction with
  | @const c S hS =>
      have he : (fun x => SimpleFunc.piecewise S hS (SimpleFunc.const X c) (SimpleFunc.const X 0) x) =
          S.indicator (fun _ : X => c) := by
        funext x
        by_cases hx : x∈S <;> simp [SimpleFunc.piecewise_apply,hx,Set.indicator]
      have he' : (fun u => ∫ᵛ x, SimpleFunc.piecewise S hS (SimpleFunc.const X c) (SimpleFunc.const X 0) x ∂•(K u)) =ᵐ[ρ]
          fun u => c • K u S := by
        filter_upwards [hb] with u hu
        let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
        rw [he,VectorMeasure.integral_indicator_const _ hS]
        rfl
      refine ⟨((hK S hS).const_smul c).congr he'.symm,?_⟩
      calc
        _ = c • ν S := by rw [he,VectorMeasure.integral_indicator_const _ hS]; rfl
        _ = ∫ u, c • K u S ∂ρ := by rw [MeasureTheory.integral_smul]; rfl
        _ = _ := (integral_congr_ae he').symm
  | @add f g hd hf hg =>
      have hh : (fun u => ∫ᵛ x, (f+g) x ∂•(K u)) =ᵐ[ρ] fun u =>
          (∫ᵛ x, f x ∂•(K u)) + (∫ᵛ x, g x ∂•(K u)) := by
        filter_upwards [hb] with u hu
        let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
        simp only [SimpleFunc.add_apply]
        exact VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure
      refine ⟨(hf.1.add hg.1).congr hh.symm,?_⟩
      rw [integral_congr_ae hh,integral_add (hint f hf.1) (hint g hg.1)]
      simp only [SimpleFunc.add_apply]
      rw [VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure,hf.2,hg.2]

theorem integralRow_integral_bounded (f : X → ℝ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x, ‖f x‖ ≤ C) :
    (∫ᵛ x, f x ∂•(integralRow ρ K hK M hM hb)) =
      ∫ u, (∫ᵛ x, f x ∂•(K u)) ∂ρ := by
  let ν := integralRow ρ K hK M hM hb
  have : IsFiniteMeasure ν.variation :=
    ⟨(integralRow_variation ρ K hK M hM hb).trans_lt ENNReal.ofReal_lt_top⟩
  let F := SimpleFunc.approxOn f hf (Icc (-C) C) 0 ⟨by linarith,hC⟩
  have hF (n : ℕ) (x : X) : ‖F n x‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact SimpleFunc.approxOn_mem (s := Icc (-C) C) hf ⟨by linarith,hC⟩ n x
  have hlim (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf (s := Icc (-C) C) (y₀ := 0) ⟨by linarith,hC⟩
      (subset_closure (abs_le.mp (by simpa [Real.norm_eq_abs] using hbound x)))
  have hs (n : ℕ) := integralRow_integral_simple ρ K hK M hM hb (F n)
  have ht (u : Ω) (hu : 0≤M u ∧ (K u).variation univ ≤ ENNReal.ofReal (M u)) :
      Tendsto (fun n => ∫ᵛ x, F n x ∂•(K u)) atTop (𝓝 (∫ᵛ x, f x ∂•(K u))) := by
    let : IsFiniteMeasure (K u).variation := ⟨hu.2.trans_lt ENNReal.ofReal_lt_top⟩
    exact VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (F n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hF n)) (ae_of_all _ hlim)
  have h₁ : Tendsto (fun n => ∫ᵛ x, F n x ∂•ν) atTop (𝓝 (∫ᵛ x, f x ∂•ν)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (F n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hF n)) (ae_of_all _ hlim)
  have h₂ : Tendsto (fun n => ∫ u, (∫ᵛ x, F n x ∂•(K u)) ∂ρ) atTop
      (𝓝 (∫ u, (∫ᵛ x, f x ∂•(K u)) ∂ρ)) := by
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (bound :=
      fun u => (C*‖ContinuousLinearMap.lsmul ℝ ℝ (E := D)‖)*M u)
    · exact fun n => (hs n).1
    · exact hM.const_mul _
    · exact fun n => integralRow_integral_bound ρ K M hb (F n) C hC (hF n)
    · exact hb.mono ht
  exact tendsto_nhds_unique h₁ (h₂.congr fun n => (hs n).2.symm)

end Novikov.Sampling
