module

public import NovikovDefinitions.ProjectionMesh
public import NovikovDefinitions.Density

public import Mathlib
public import Novikov.Domination

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open scoped Matrix.Norms.Operator NNReal

theorem matrix_norm_le {ι R : Type*} [Fintype ι] [NormedRing R]
    {M : Matrix ι ι R} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ∑ j, ‖M i j‖ ≤ C) :
    ‖M‖ ≤ C := by
  lift C to ℝ≥0 using hC
  have h' : ‖M‖₊ ≤ C := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => NNReal.coe_le_coe.1 ?_
    simpa only [NNReal.coe_sum, coe_nnnorm] using h i
  simpa only [coe_nnnorm] using NNReal.coe_le_coe.2 h'

end Novikov.Sampling

end

noncomputable section
open Set MeasureTheory MeasureTheory.VectorMeasure BoundedContinuousFunction
open scoped VectorMeasure

namespace Novikov.Sampling

variable {X D : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem vectorMeasure_ext_of_dual_tests (A : StarSubalgebra ℝ (X →ᵇ ℝ))
    (hA : (A.map (toContinuousMapStarₐ ℝ)).SeparatesPoints)
    (μ ν : VectorMeasure X D)
    (h : ∀ L : D →L[ℝ] ℝ, ∀ f ∈ A,
      ∫ᵛ x, f x ∂<•((μ-ν).mapRange (L : D →+ ℝ) L.continuous) = 0) :
    μ = ν := by
  have hs (L : D →L[ℝ] ℝ) : (μ-ν).mapRange (L : D →+ ℝ) L.continuous = 0 := by
    let σ : SignedMeasure X := (μ-ν).mapRange (L : D →+ ℝ) L.continuous
    let j := SignedMeasure.toJordanDecomposition σ
    have hj : σ = j.posPart.toSignedMeasure-j.negPart.toSignedMeasure :=
      (SignedMeasure.toSignedMeasure_toJordanDecomposition σ).symm
    have heq (f : X →ᵇ ℝ) (hf : f ∈ A) : (∫ x, f x ∂j.posPart) = ∫ x, f x ∂j.negPart := by
      have hi : (∫ᵛ x, f x ∂<•σ) = 0 := h L f hf
      have h₁ : j.posPart.toSignedMeasure.Integrable (fun x => f x) := by
        rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
        exact f.integrable _
      have h₂ : j.negPart.toSignedMeasure.Integrable (fun x => f x) := by
        rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
        exact f.integrable _
      rw [hj,VectorMeasure.integral_sub_vectorMeasure h₁ h₂,integral_toSignedMeasure,
        integral_toSignedMeasure] at hi
      exact sub_eq_zero.mp hi
    have hmeas : j.posPart = j.negPart :=
      ext_of_forall_mem_subalgebra_integral_eq_of_polish hA heq
    rw [show (μ-ν).mapRange (L : D →+ ℝ) L.continuous = σ from rfl,hj,
      Measure.toSignedMeasure_congr hmeas,sub_self]
  ext E hE
  obtain ⟨L,_,hL⟩ := exists_dual_vector'' ℝ (μ E-ν E)
  have hh := congrArg (fun m : SignedMeasure X => m E) (hs L)
  simp only [VectorMeasure.mapRange_apply, _root_.sub_apply,_root_.zero_apply] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa [hL] using hh))

section Coordinates

variable {ι S : Type*} [Countable ι] [MeasurableSpace S] [StandardBorelSpace S]

abbrev CylinderCoordinates (ι : Type*) := ι → Icc (-1:ℝ) 1

def cylinderCoordinate (i : ι) : CylinderCoordinates ι →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (x i).val,continuous_subtype_val.comp (continuous_apply i)⟩ 2 (fun x y => by
      have hx := (x i).property
      have hy := (y i).property
      rw [Real.dist_eq,abs_le]
      change -(2:ℝ) ≤ (x i).val-(y i).val ∧ (x i).val-(y i).val ≤ 2
      exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩)

def cylinderPolynomials (ι : Type*) : StarSubalgebra ℝ (CylinderCoordinates ι →ᵇ ℝ) :=
  StarAlgebra.adjoin ℝ (Set.range (cylinderCoordinate (ι := ι)))

omit [Countable ι] in
private theorem cylinderPolynomials_separates :
    ((cylinderPolynomials ι).map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
  refine ⟨toContinuousMapStarₐ ℝ (cylinderCoordinate i),?_,?_⟩
  · have hi : cylinderCoordinate i ∈ cylinderPolynomials ι :=
      StarAlgebra.subset_adjoin ℝ (Set.range (cylinderCoordinate (ι := ι))) (mem_range_self i)
    exact ⟨_,(StarSubalgebra.mem_map (S := cylinderPolynomials ι) (f := toContinuousMapStarₐ ℝ)).mpr ⟨_,hi,rfl⟩,rfl⟩
  · exact fun he => hi (Subtype.ext he)

theorem vectorMeasure_ext_of_cylinder_polynomials (coord : S → CylinderCoordinates ι)
    (hc : Measurable coord) (hinj : Function.Injective coord) (μ ν : VectorMeasure S D)
    (h : ∀ L : D →L[ℝ] ℝ, ∀ f ∈ cylinderPolynomials ι,
      ∫ᵛ x, f x ∂<•(((μ.map coord)-(ν.map coord)).mapRange (L : D →+ ℝ) L.continuous) = 0) :
    μ = ν := by
  have he : MeasurableEmbedding coord := hc.measurableEmbedding hinj
  have hm := vectorMeasure_ext_of_dual_tests (cylinderPolynomials ι) cylinderPolynomials_separates
    (μ.map coord) (ν.map coord) h
  ext E hE
  have hh := congrArg (fun m : VectorMeasure (CylinderCoordinates ι) D => m (coord '' E)) hm
  simpa only [VectorMeasure.map_apply _ hc (he.measurableSet_image.mpr hE),hinj.preimage_image] using hh

end Coordinates

end Novikov.Sampling

end
noncomputable section
open Set Metric

namespace Novikov.Sampling

variable {P X Y : Type*} [PseudoMetricSpace P] [MetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [BorelSpace X]

theorem exists_finite_cell_sampling_subset {T : Set P} {K E : Set X}
    (hT : IsCompact T) (hK : IsCompact K) (hE : MeasurableSet E) (hEK : E ⊆ K)
    {f : P × X → Y} (hf : ContinuousOn f (T ×ˢ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (C : Fin n → Set X) (x : Fin n → X),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = E ∧ (∀ i, x i ∈ C i) ∧
      ∀ t ∈ T, ∀ i, ∀ y ∈ C i, dist (f (t,y)) (f (t,x i)) < ε := by
  classical
  have hu := (hT.prod hK).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  obtain ⟨D, hDK, hD, hcover⟩ := hK.finite_cover_balls (half_pos hδ)
  let : Fintype D := hD.fintype
  let e : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
  let A : Fin (Fintype.card D) → Set X := fun i => E ∩ ball (e i).val (δ/2)
  have hA : (⋃ i, A i) = E := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      exact hi.1
    · intro hy
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover (hEK hy))
      obtain ⟨hzD, hzy⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨e.symm ⟨z,hzD⟩, hy, by simpa [A] using hzy⟩
  let B := disjointed A
  have hsub (i : Fin (Fintype.card D)) : B i ⊆ A i := disjointed_le A i
  have hB : (⋃ i, B i) = E := by
    rw [← hA]
    exact iSup_disjointed A
  let J := {i : Fin (Fintype.card D) // (B i).Nonempty}
  let r : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let C : Fin (Fintype.card J) → Set X := fun i => B (r i).val
  let x : Fin (Fintype.card J) → X := fun i => (r i).property.choose
  have hx (i : Fin (Fintype.card J)) : x i ∈ C i := (r i).property.choose_spec
  refine ⟨_,C,x,?_,?_,?_,hx,?_⟩
  · intro i
    rw [show C i = disjointed A (r i).val from rfl, disjointed_apply]
    have hM (j : Fin (Fintype.card D)) : MeasurableSet (A j) := hE.inter isOpen_ball.measurableSet
    exact (hM _).diff (by
      rw [Finset.sup_set_eq_biUnion]
      exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hM j)
  · intro i j hij
    exact disjoint_disjointed A (fun he => hij (r.injective (Subtype.ext he)))
  · ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      have h' : y ∈ ⋃ j, B j := Set.mem_iUnion.mpr ⟨(r i).val,hi⟩
      rwa [hB] at h'
    · intro hy
      rw [← hB] at hy
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      exact Set.mem_iUnion.mpr ⟨r.symm ⟨j,⟨y,hj⟩⟩, by simpa [C] using hj⟩
  · intro t ht i y hy
    have h1 := hsub (r i).val hy
    have h2 := hsub (r i).val (hx i)
    refine hsmall (t,y) ⟨ht,hEK h1.1⟩ (t,x i) ⟨ht,hEK h2.1⟩ ?_
    rw [Prod.dist_eq, dist_self, max_lt_iff]
    refine ⟨hδ, (dist_triangle y (e (r i).val).val (x i)).trans_lt ?_⟩
    have h2' := h2.2
    rw [Metric.mem_ball, dist_comm] at h2'
    exact (add_lt_add h1.2 h2').trans_eq (add_halves _)

theorem exists_finite_cell_sampling {T : Set P} {K : Set X} (hT : IsCompact T) (hK : IsCompact K)
    {f : P × X → Y} (hf : ContinuousOn f (T ×ˢ K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (C : Fin n → Set X) (x : Fin n → X),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = K ∧ (∀ i, x i ∈ C i) ∧
      ∀ t ∈ T, ∀ i, ∀ y ∈ C i, dist (f (t,y)) (f (t,x i)) < ε :=
  exists_finite_cell_sampling_subset hT hK hK.isClosed.measurableSet Subset.rfl hf hε

end Novikov.Sampling

end
noncomputable section
open Set Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped Matrix.Norms.Operator

namespace Novikov.Sampling

variable {ι X D : Type*} [Fintype ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def rowMul : D →L[ℝ] D →L[ℝ] D := (ContinuousLinearMap.mul ℝ D).flip

omit [CompleteSpace D] in
theorem norm_rowMul_le : ‖rowMul (D := D)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro b
  exact (norm_mul_le b a).trans_eq (mul_comm ‖b‖ ‖a‖)

def sampleComposition (μ : ι → ι → VectorMeasure X D) (v : X → ι → D) : Matrix ι ι D :=
  Matrix.of fun i k => ∑ j, ∫ᵛ x, v x k ∂[rowMul; μ i j]

def sample (μ : ι → ι → VectorMeasure X D) : Matrix ι ι D :=
  Matrix.of fun i j => μ i j univ

theorem norm_sampleComposition_sub (μ : ι → ι → VectorMeasure X D)
    (v : X → ι → D) (V : Matrix ι ι D) (hfinite : ∀ i j, IsFiniteMeasure (μ i j).variation)
    (hv : ∀ i j k, (μ i j).Integrable (fun x => v x k))
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (mass : ∀ i, (∑ j, ((μ i j).variation univ).toReal) ≤ M)
    (oscillation : ∀ i j, ∀ᵐ x ∂(μ i j).variation, ∑ k, ‖v x k - V j k‖ ≤ δ) :
    ‖sampleComposition μ v - sample μ * V‖ ≤ M * δ := by
  have hdiff (i j k : ι) : (μ i j).Integrable (fun x => v x k - V j k) := by
    let := hfinite i j
    exact (hv i j k).sub (integrable_const _)
  have hentry (i k : ι) :
      (sampleComposition μ v - sample μ * V) i k =
        ∑ j, ∫ᵛ x, v x k - V j k ∂[rowMul; μ i j] := by
    simp only [sampleComposition, sample, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    let := hfinite i j
    have hb : (μ i j).Integrable (fun _ => V j k) := integrable_const _
    have he := VectorMeasure.integral_sub (B := rowMul) (hv i j k) hb
    simp only [Pi.sub_apply] at he
    rw [he, VectorMeasure.integral_const]
    rfl
  have hnorm (i j k : ι) :
      ‖∫ᵛ x, v x k - V j k ∂[rowMul; μ i j]‖ ≤
        ∫ x, ‖v x k - V j k‖ ∂(μ i j).variation := by
    refine (norm_integral_le_integral_norm (B := rowMul) (μ := μ i j)
      (f := fun x => v x k - V j k)).trans ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (norm_rowMul_le (D := D))
      (integral_nonneg (μ := (μ i j).variation) (f := fun x => ‖v x k - V j k‖)
        fun _ => norm_nonneg _)
  have hsum (i j : ι) :
      (∑ k, ∫ x, ‖v x k - V j k‖ ∂(μ i j).variation) ≤ δ * ((μ i j).variation univ).toReal := by
    let := hfinite i j
    rw [← integral_finsetSum _ (fun k _ => (hdiff i j k).norm)]
    refine (integral_mono_ae (integrable_finsetSum _ (fun k _ => (hdiff i j k).norm))
      (integrable_const δ) (oscillation i j)).trans_eq ?_
    simp [Measure.real, smul_eq_mul,mul_comm]
  refine matrix_norm_le (mul_nonneg hM hδ) fun i => ?_
  simp only [hentry]
  calc
    _ ≤ ∑ k, ∑ j, ‖∫ᵛ x, v x k - V j k ∂[rowMul; μ i j]‖ :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ k, ∑ j, ∫ x, ‖v x k - V j k‖ ∂(μ i j).variation :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => hnorm i j k
    _ = ∑ j, ∑ k, ∫ x, ‖v x k - V j k‖ ∂(μ i j).variation := Finset.sum_comm
    _ ≤ ∑ j, δ * ((μ i j).variation univ).toReal := Finset.sum_le_sum fun j _ => hsum i j
    _ ≤ M*δ := by rw [← Finset.mul_sum, mul_comm M]; exact mul_le_mul_of_nonneg_left (mass i) hδ

end Novikov.Sampling

end
noncomputable section
open Set Filter Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal

namespace Novikov.Sampling

variable {X Y D : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def composeRow (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (K : X → VectorMeasure Y D) {M : ℝ≥0}
    (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E) :
    VectorMeasure Y D where
  measureOf' E := ∫ᵛ x, K x E ∂[rowMul; μ]
  empty' := by simp
  not_measurable' {E} hE := by simp [VectorMeasure.not_measurable (i := E) _ hE]
  m_iUnion' E hE hdisj := by
    have hfin (x : X) : IsFiniteMeasure (K x).variation :=
      ⟨(hM x).trans_lt ENNReal.coe_lt_top⟩
    have hbound (x : X) (i : ℕ) : ‖K x (E i)‖ ≤ (K x).variation.real (E i) := by
      let := hfin x
      exact norm_measure_le_variation
    have hsum (x : X) : Summable (fun i => (K x).variation.real (E i)) := by
      let := hfin x
      exact summable_measure_toReal hE hdisj
    have hnorm (x : X) : Summable (fun i => ‖K x (E i)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound x) (hsum x)
    have htotal (x : X) : (∑' i, ‖K x (E i)‖) ≤ M := by
      let := hfin x
      refine ((hnorm x).tsum_le_tsum (hbound x) (hsum x)).trans ?_
      change (∑' i, ((K x).variation (E i)).toReal) ≤ _
      rw [← ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _), ← measure_iUnion hdisj hE]
      have hh := (measure_mono (subset_univ (⋃ i, E i))).trans (hM x)
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hh
    apply VectorMeasure.hasSum_integral_of_dominated_convergence (fun i x => ‖K x (E i)‖)
    · exact fun i => (hK (E i) (hE i)).aestronglyMeasurable
    · exact fun _ => Eventually.of_forall fun _ => le_rfl
    · exact Eventually.of_forall hnorm
    · have hm : Measurable fun x => ∑' i, ‖K x (E i)‖ :=
        Measurable.tsum fun i => (hK (E i) (hE i)).norm.measurable
      refine (integrable_const (M : ℝ)).mono' hm.aestronglyMeasurable ?_
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
        exact htotal x
    · exact Eventually.of_forall fun x => (K x).m_iUnion hE hdisj

omit [CompleteSpace D] in
@[simp] theorem composeRow_apply (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (K : X → VectorMeasure Y D) {M : ℝ≥0}
    (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E) (E : Set Y) :
    composeRow μ K hM hK E = ∫ᵛ x, K x E ∂[rowMul; μ] := rfl

omit [CompleteSpace D] in
theorem variation_composeRow_le (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (K : X → VectorMeasure Y D) {M : ℝ≥0}
    (hM : ∀ x, (K x).variation univ ≤ M)
    (hK : ∀ E : Set Y, MeasurableSet E → StronglyMeasurable fun x => K x E) :
    (composeRow μ K hM hK).variation univ ≤ M * μ.variation univ := by
  classical
  by_contra! h
  obtain ⟨P, hP, hd, hmeas, hP'⟩ :=
    (composeRow μ K hM hK).exists_lt_sum_of_lt_variation MeasurableSet.univ h
  have hnorm : ‖rowMul (D := D)‖ₑ ≤ 1 := by
    simpa only [enorm_eq_nnnorm, ← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nnnorm, NNReal.coe_one] using (norm_rowMul_le (D := D))
  have hterm (E : Set Y) (hE : E ∈ P) :
      ‖composeRow μ K hM hK E‖ₑ ≤ ∫⁻ x, ‖K x E‖ₑ ∂μ.variation := by
    rw [composeRow_apply]
    refine enorm_integral_le_lintegral_enorm.trans ?_
    simpa only [one_mul] using mul_le_mul' hnorm (le_refl (∫⁻ x, ‖K x E‖ₑ ∂μ.variation))
  have hsum : (∑ E ∈ P, ‖composeRow μ K hM hK E‖ₑ) ≤ M * μ.variation univ := calc
    _ ≤ ∑ E ∈ P, ∫⁻ x, ‖K x E‖ₑ ∂μ.variation := Finset.sum_le_sum hterm
    _ = ∫⁻ x, ∑ E ∈ P, ‖K x E‖ₑ ∂μ.variation := by
      apply (lintegral_finsetSum P _).symm
      intro E hE
      simpa only [ofReal_norm] using (hK E (hmeas E hE)).norm.measurable.ennreal_ofReal
    _ ≤ ∫⁻ _ : X, (M : ℝ≥0∞) ∂μ.variation :=
      lintegral_mono fun x => ((K x).le_variation MeasurableSet.univ hP hd).trans (hM x)
    _ = _ := lintegral_const _
  exact (not_lt_of_ge hsum) hP'

end Novikov.Sampling

end
noncomputable section
open Set Function Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Matrix.Norms.Operator

namespace Novikov.Sampling

variable {ι X D : Type*} [Fintype ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [Fintype ι] [NormedAlgebra ℝ D] [CompleteSpace D] in
@[simp] theorem cellSample_sub (C : ι → Set X) (x : ι → X) (K L : X → VectorMeasure X D) :
    cellSample C x (fun y => K y-L y) = cellSample C x K-cellSample C x L := rfl

omit [NormedAlgebra ℝ D] [CompleteSpace D] in
theorem norm_cellSample_le (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (x : ι → X) (K : X → VectorMeasure X D) {M : ℝ≥0}
    (hK : ∀ i, (K (x i)).variation univ ≤ M) : ‖cellSample C x K‖ ≤ (M:ℝ) := by
  refine matrix_norm_le M.coe_nonneg fun i => ?_
  have := IsFiniteMeasure.mk ((hK i).trans_lt ENNReal.coe_lt_top)
  have hmass := sum_measureReal_le_measureReal_univ (μ := (K (x i)).variation)
    (s := Finset.univ) (fun j _ => hC j) (hdisj.set_pairwise _)
  refine (Finset.sum_le_sum (g := fun j => (K (x i)).variation.real (C j)) fun j _ => ?_).trans (hmass.trans ?_)
  · exact norm_measure_le_variation (μ := K (x i)) (E := C j)
  · simpa only [Measure.real,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hK i)

theorem norm_cellSample_compose_sub_supported (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (x : ι → X)
    (K L : X → VectorMeasure X D) {M N δ : ℝ≥0}
    (hcover : ∀ i, (K (x i)).restrict (⋃ j, C j) = K (x i))
    (hK : ∀ x, (K x).variation univ ≤ M) (hL : ∀ x, (L x).variation univ ≤ N)
    (hLm : ∀ E : Set X, MeasurableSet E → StronglyMeasurable fun x => L x E)
    (hosc : ∀ j, ∀ y ∈ C j, (L y-L (x j)).variation univ ≤ δ) :
    letI (x : X) : IsFiniteMeasure (K x).variation := ⟨(hK x).trans_lt ENNReal.coe_lt_top⟩
    ‖cellSample C x (fun y => composeRow (K y) L hL hLm) -
      cellSample C x K * cellSample C x L‖ ≤ (M:ℝ)*(δ:ℝ) := by
  let (y : X) : IsFiniteMeasure (K y).variation := ⟨(hK y).trans_lt ENNReal.coe_lt_top⟩
  let (y : X) : IsFiniteMeasure (L y).variation := ⟨(hL y).trans_lt ENNReal.coe_lt_top⟩
  let μ := fun i j => (K (x i)).restrict (C j)
  let v := fun y j => L y (C j)
  have hμ (i j : ι) : IsFiniteMeasure (μ i j).variation := inferInstanceAs
    (IsFiniteMeasure ((K (x i)).restrict (C j)).variation)
  have hnorm (y : X) (j : ι) : ‖v y j‖ ≤ N := by
    refine (norm_measure_le_variation (μ := L y)).trans ?_
    simpa only [Measure.real,ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top ((measure_mono (subset_univ (C j))).trans (hL y))
  have hint (i j : ι) : (K (x i)).Integrable (fun y => v y j) :=
    (integrable_const (N:ℝ)).mono' (hLm _ (hC j)).aestronglyMeasurable (ae_of_all _ fun y => hnorm y j)
  have hiv (i j k : ι) : (μ i j).Integrable (fun y => v y k) := by
    rw [VectorMeasure.Integrable,variation_restrict (hC j)]
    exact MeasureTheory.Integrable.integrableOn (hint i k)
  have he : cellSample C x (fun y => composeRow (K y) L hL hLm) = sampleComposition μ v := by
    ext i k
    change (∫ᵛ y, v y k ∂[rowMul; K (x i)]) = ∑ j, ∫ᵛ y, v y k ∂[rowMul; μ i j]
    have he' := VectorMeasure.setIntegral_iUnion_fintype (μ := K (x i)) (B := rowMul)
      (f := fun y => v y k) hC hdisj (fun j => by simpa only [VectorMeasure.IntegrableOn] using hiv i j k)
    change (∫ᵛ y, v y k ∂[rowMul; (K (x i)).restrict (⋃ j, C j)]) = _ at he'
    rw [hcover i] at he'
    exact he'
  have heK : cellSample C x K = sample μ := by
    ext i j
    change K (x i) (C j) = (μ i j) univ
    simp [μ]
  have hmass (i : ι) : (∑ j, ((μ i j).variation univ).toReal) ≤ (M:ℝ) := by
    have hh := sum_measureReal_le_measureReal_univ (μ := (K (x i)).variation)
      (s := Finset.univ) (fun j _ => hC j) (hdisj.set_pairwise _)
    simp only [μ,variation_restrict (hC _),Measure.restrict_apply_univ]
    exact hh.trans (by simpa only [Measure.real,ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top (hK (x i)))
  have ho (i j : ι) : ∀ᵐ y ∂(μ i j).variation, (∑ k, ‖v y k - cellSample C x L j k‖) ≤ (δ:ℝ) := by
    rw [show (μ i j).variation = (K (x i)).variation.restrict (C j) from variation_restrict (hC j)]
    refine (ae_restrict_iff' (hC j)).mpr (ae_of_all _ fun y hy => ?_)
    let Q := L y-L (x j)
    let : IsFiniteMeasure Q.variation := ⟨(hosc j y hy).trans_lt ENNReal.coe_lt_top⟩
    have hh := sum_measureReal_le_measureReal_univ (μ := Q.variation)
      (s := Finset.univ) (fun k _ => hC k) (hdisj.set_pairwise _)
    have hlast : Q.variation.real univ ≤ (δ:ℝ) := by
      simpa only [Measure.real,ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hosc j y hy)
    calc
      _ ≤ ∑ k, Q.variation.real (C k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact norm_measure_le_variation (μ := Q) (E := C k)
      _ ≤ _ := hh.trans hlast
  rw [he,heK]
  exact norm_sampleComposition_sub μ v (cellSample C x L) hμ hiv M.coe_nonneg δ.coe_nonneg hmass ho

theorem norm_cellSample_compose_sub (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hdisj : Pairwise (Disjoint on C)) (hcover : (⋃ i, C i) = univ) (x : ι → X)
    (K L : X → VectorMeasure X D) {M N δ : ℝ≥0}
    (hK : ∀ x, (K x).variation univ ≤ M) (hL : ∀ x, (L x).variation univ ≤ N)
    (hLm : ∀ E : Set X, MeasurableSet E → StronglyMeasurable fun x => L x E)
    (hosc : ∀ j, ∀ y ∈ C j, (L y-L (x j)).variation univ ≤ δ) :
    letI (x : X) : IsFiniteMeasure (K x).variation := ⟨(hK x).trans_lt ENNReal.coe_lt_top⟩
    ‖cellSample C x (fun y => composeRow (K y) L hL hLm) -
      cellSample C x K * cellSample C x L‖ ≤ (M:ℝ)*(δ:ℝ) :=
  norm_cellSample_compose_sub_supported C hC hdisj x K L (fun i => by rw [hcover,VectorMeasure.restrict_univ])
    hK hL hLm hosc

end Novikov.Sampling

end
noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal VectorMeasure

variable {X P D : Type*} [MeasurableSpace X] [MeasurableSpace P]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

theorem variation_differentialMeasure (μ : VectorMeasure X D) (η : X → ℝ)
    (hη : μ.Integrable η) :
    (differentialMeasure μ η).variation =
      μ.variation.withDensity (fun x => ‖η x‖ₑ) := by
  rw [differentialMeasure, variation_withDensity hη (by simp [nnnorm_smul]),
    variation_transpose_lsmul]

theorem null_of_differentialMeasure_map_null (μ : VectorMeasure X D)
    (p : X → P) (hp : Measurable p) (η : X → ℝ) (hm : Measurable η)
    (hi : μ.Integrable η) (hzero : (differentialMeasure μ η).map p = 0)
    (T : Set P) (hT : MeasurableSet T)
    (he : MeasurableEmbedding (fun x : {x // x ∈ p ⁻¹' T ∩ {x | η x ≠ 0}} => p x)) :
    μ.variation (p ⁻¹' T ∩ {x | η x ≠ 0}) = 0 := by
  let S : Set X := p ⁻¹' T ∩ {x | η x ≠ 0}
  let ν := differentialMeasure μ η
  have hηsupport : MeasurableSet {x : X | η x ≠ 0} := hm (measurableSet_singleton 0).compl
  have hS : MeasurableSet S := (hp hT).inter hηsupport
  have hνzero : ν.variation {x | η x = 0} = 0 := by
    rw [variation_differentialMeasure _ _ hi,
      withDensity_apply_eq_zero (hm.enorm)]
    have hempty : {x : X | ‖η x‖ₑ ≠ 0} ∩ {x | η x = 0} = ∅ := by
      ext x
      simp
    rw [hempty, measure_empty]
  have hνS : ν.variation S = 0 := by
    apply (variation_apply_eq_zero hS).mpr
    intro E hES hE
    let W : Set P := (fun x : S => p x) '' (Subtype.val ⁻¹' E)
    have hW : MeasurableSet W := he.measurableSet_image' (measurable_subtype_coe hE)
    have hWE : p ⁻¹' W ∩ {x | η x ≠ 0} = E := by
      ext x
      constructor
      · rintro ⟨hxW, hxη⟩
        obtain ⟨y, hyE, hyx⟩ := hxW
        have hxT : p x ∈ T := hyx ▸ y.property.1
        have hxS : x ∈ S := ⟨hxT, hxη⟩
        have heq : y = (⟨x, hxS⟩ : S) := he.injective hyx
        change (y : X) ∈ E at hyE
        simpa only [heq] using hyE
      · intro hx
        refine ⟨?_, (hES hx).2⟩
        exact ⟨⟨x, hES hx⟩, hx, rfl⟩
    have hνcomp : ν (p ⁻¹' W ∩ {x | η x = 0}) = 0 := by
      apply (variation_apply_eq_zero (hm (measurableSet_singleton 0))).mp hνzero
      · exact inter_subset_right
      · exact (hp hW).inter (hm (measurableSet_singleton 0))
    have hfull : ν (p ⁻¹' W) = 0 := by
      have h := congrArg (fun m : VectorMeasure P D => m W) hzero
      simpa [ν, VectorMeasure.map_apply _ hp hW] using h
    have hsplit : p ⁻¹' W = E ∪ (p ⁻¹' W ∩ {x | η x = 0}) := by
      rw [← hWE]
      ext x
      by_cases hx : η x = 0 <;> simp [hx]
    have hd : Disjoint E (p ⁻¹' W ∩ {x | η x = 0}) := by
      rw [← hWE]
      exact Set.disjoint_left.mpr (by rintro x ⟨_, hn⟩ ⟨_, hz⟩; exact hn hz)
    rw [hsplit, ν.of_union hd hE ((hp hW).inter (hm (measurableSet_singleton 0))),
      hνcomp, add_zero] at hfull
    exact hfull
  rw [variation_differentialMeasure _ _ hi,
    withDensity_apply_eq_zero hm.enorm] at hνS
  simpa [S, inter_left_comm, inter_comm, inter_assoc] using hνS

theorem separation_of_differential_tests
    {ι J : Type*} [Countable ι] [Countable J] [StandardBorelSpace P]
    (p : X → P) (hp : Measurable p)
    (coord : P → CylinderCoordinates ι) (hc : Measurable coord)
    (hinj : Function.Injective coord)
    (η : J → X → ℝ) (T : J → Set P)
    (hη : ∀ j, Measurable (η j)) (hT : ∀ j, MeasurableSet (T j))
    (he : ∀ j, MeasurableEmbedding
      (fun x : {x // x ∈ p ⁻¹' T j ∩ {x | η j x ≠ 0}} => p x))
    (hcover : (⋃ j, p ⁻¹' T j ∩ {x | η j x ≠ 0}) = univ)
    (μ ν : VectorMeasure X D) (hi : ∀ j, (μ - ν).Integrable (η j))
    (htests : ∀ j, ∀ L : D →L[ℝ] ℝ, ∀ f ∈ cylinderPolynomials ι,
      ∫ᵛ x, f x ∂<•((((differentialMeasure (μ - ν) (η j)).map p).map coord).mapRange
        (L : D →+ ℝ) L.continuous) = 0) :
    μ = ν := by
  let δ := μ - ν
  have hzero (j : J) : (differentialMeasure δ (η j)).map p = 0 := by
    apply vectorMeasure_ext_of_cylinder_polynomials coord hc hinj
    intro L f hf
    simpa [δ] using htests j L f hf
  have hnull (j : J) : δ.variation (p ⁻¹' T j ∩ {x | η j x ≠ 0}) = 0 :=
    null_of_differentialMeasure_map_null δ p hp (η j) (hη j) (hi j) (hzero j)
      (T j) (hT j) (he j)
  have hvar : δ.variation = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← hcover]
    exact measure_iUnion_null hnull
  exact sub_eq_zero.mp (variation_eq_zero.mp hvar)

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open scoped Matrix.Norms.Operator NNReal

variable {ι B : Type*} [Fintype ι] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem domNorm_pairedTensor_le (L R : Matrix ι ι ℝ) (a : B) :
    domNorm (pairedTensor L R a) ≤ ‖L‖ * ‖R‖ * ‖a‖ := by
  let L' := Matrix.of fun i j => ‖L i j‖
  let R' := Matrix.of fun i j => ‖R i j‖ * ‖a‖
  have hL : ‖L'‖ ≤ ‖L‖ := by
    apply matrix_norm_le (norm_nonneg _)
    intro i
    simpa [L', Real.norm_eq_abs] using norm_row_le_op L i
  have hR : ‖R'‖ ≤ ‖R‖ * ‖a‖ := by
    apply matrix_norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i
    calc
      _ = (∑ j, ‖R i j‖) * ‖a‖ := by
        simp [R', norm_mul, Real.norm_eq_abs, ← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (norm_row_le_op R i) (norm_nonneg _)
  calc
    _ ≤ ‖L'‖ * ‖R'‖ := by
      apply domNorm_le_of_bound L' R'
      · intro i j; exact (show 0 ≤ ‖L i j‖ from norm_nonneg _)
      · intro i j; exact (show 0 ≤ ‖R i j‖ * ‖a‖ from mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · intro x u y v
        simp [pairedTensor, L', R', norm_smul, norm_mul, mul_assoc]
    _ ≤ ‖L‖ * (‖R‖ * ‖a‖) :=
      mul_le_mul hL hR (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

omit [Fintype ι] in
theorem pairedTensor_sub_left (L L' R : Matrix ι ι ℝ) (a : B) :
    pairedTensor (L - L') R a = pairedTensor L R a - pairedTensor L' R a := by
  ext x y
  simp [pairedTensor, sub_mul, sub_smul]

omit [Fintype ι] in
theorem pairedTensor_sub_right (L R R' : Matrix ι ι ℝ) (a : B) :
    pairedTensor L (R - R') a = pairedTensor L R a - pairedTensor L R' a := by
  ext x y
  simp [pairedTensor, mul_sub, sub_smul]

theorem domNorm_pairedTensor_sub_le (L L' R R' : Matrix ι ι ℝ) (a : B) :
    domNorm (pairedTensor L R a - pairedTensor L' R' a) ≤
      ‖L - L'‖ * ‖R‖ * ‖a‖ + ‖L'‖ * ‖R - R'‖ * ‖a‖ := by
  rw [show pairedTensor L R a - pairedTensor L' R' a =
    pairedTensor (L - L') R a + pairedTensor L' (R - R') a by
      rw [pairedTensor_sub_left, pairedTensor_sub_right]
      abel]
  exact (domNorm_add_le _ _).trans
    (add_le_add (domNorm_pairedTensor_le _ _ _) (domNorm_pairedTensor_le _ _ _))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem pairedTensor_mul (L R L' R' : Matrix ι ι ℝ) (a b : A) :
    pairedTensor L R a * pairedTensor L' R' b =
      pairedTensor (L * L') (R' * R) (a * b) := by
  ext x y
  simp only [Matrix.mul_apply, pairedTensor, Matrix.of_apply, smul_mul_smul_comm]
  rw [← Finset.sum_smul, Finset.sum_mul_sum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open Set Filter MeasureTheory Topology

variable {Ω K Y : Type*} [MeasurableSpace Ω] [PseudoMetricSpace K] [CompactSpace K]
  [Nonempty K] [PseudoMetricSpace Y]

def integralOscillation (s : ℕ → K) (f : Ω → K → Y) (m : ℕ) (u : Ω) : ℝ :=
  ⨆ ij : ℕ × ℕ,
    if dist (s ij.1) (s ij.2) < 1 / ((m : ℝ) + 1)
    then dist (f u (s ij.1)) (f u (s ij.2))
    else 0

omit [CompactSpace K] [Nonempty K] in
theorem integralOscillation_measurable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (s : ℕ → K) (f : Ω → K → Y) (m : ℕ)
    (hf : ∀ x, Measurable (fun u => f u x)) :
    Measurable (integralOscillation s f m) := by
  classical
  apply Measurable.iSup
  intro ij
  split_ifs
  · exact (hf _).dist (hf _)
  · exact measurable_const

omit [MeasurableSpace Ω] [CompactSpace K] [Nonempty K] in
theorem integralOscillation_bounds (s : ℕ → K) (f : Ω → K → Y) (m : ℕ)
    (u : Ω) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ x y, dist (f u x) (f u y) ≤ M) :
    0 ≤ integralOscillation s f m u ∧ integralOscillation s f m u ≤ M := by
  classical
  have hb' (ij : ℕ × ℕ) :
      (if dist (s ij.1) (s ij.2) < 1 / ((m : ℝ) + 1)
      then dist (f u (s ij.1)) (f u (s ij.2)) else 0) ≤ M := by
    split_ifs
    · exact hb _ _
    · exact hM
  constructor
  · refine le_trans ?_ (le_ciSup ⟨M, fun _ ⟨i, hi⟩ => hi ▸ hb' i⟩ (0, 0))
    simp
  · exact ciSup_le hb'

omit [MeasurableSpace Ω] [Nonempty K] in
theorem dist_le_integralOscillation (s : ℕ → K) (hs : DenseRange s)
    (f : Ω → K → Y) (m : ℕ) (u : Ω) (hf : Continuous (f u))
    (x y : K) (hxy : dist x y < 1 / ((m : ℝ) + 1)) :
    dist (f u x) (f u y) ≤ integralOscillation s f m u := by
  classical
  let A : Set (K × K) := {z | dist z.1 z.2 < 1 / ((m : ℝ) + 1) →
    dist (f u z.1) (f u z.2) ≤ integralOscillation s f m u}
  have hAc : IsClosed A := by
    have ha : A = {z | 1 / ((m : ℝ) + 1) ≤ dist z.1 z.2} ∪
        {z | dist (f u z.1) (f u z.2) ≤ integralOscillation s f m u} := by
      ext z
      simp only [A, mem_ofPred_eq, mem_union]
      constructor
      · intro H
        by_cases h : dist z.1 z.2 < 1 / ((m : ℝ) + 1)
        · exact Or.inr (H h)
        · exact Or.inl (le_of_not_gt h)
      · rintro (H | H) h
        · exact (not_le.mpr h H).elim
        · exact H
    rw [ha]
    exact (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).union
      (isClosed_le ((hf.comp continuous_fst).dist (hf.comp continuous_snd)) continuous_const)
  have hb : BddAbove (Set.range fun ij : ℕ × ℕ =>
      if dist (s ij.1) (s ij.2) < 1 / ((m : ℝ) + 1)
      then dist (f u (s ij.1)) (f u (s ij.2)) else 0) := by
    have H := (isCompact_univ.image ((hf.comp continuous_fst).dist (hf.comp continuous_snd))).bddAbove
    obtain ⟨M, hM⟩ := H
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨ij, rfl⟩
    dsimp only
    split_ifs
    · exact (hM ⟨(s ij.1, s ij.2), mem_univ _, rfl⟩).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hsub : Set.range (fun ij : ℕ × ℕ => (s ij.1, s ij.2)) ⊆ A := by
    rintro _ ⟨ij, rfl⟩ hij
    have H := le_ciSup hb ij
    change dist (f u (s ij.1)) (f u (s ij.2)) ≤ integralOscillation s f m u
    simpa only [hij, ↓reduceIte, integralOscillation] using H
  have hd : DenseRange (fun ij : ℕ × ℕ => (s ij.1, s ij.2)) := hs.prodMap hs
  have hmem : (x, y) ∈ A := hAc.closure_subset_iff.mpr hsub (hd (x, y))
  exact hmem hxy

omit [MeasurableSpace Ω] [Nonempty K] in
theorem integralOscillation_tendsto (s : ℕ → K) (f : Ω → K → Y) (u : Ω)
    (hf : Continuous (f u)) :
    Tendsto (fun m : ℕ => integralOscillation s f m u) atTop (𝓝 0) := by
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  rw [Metric.uniformContinuous_iff] at hu
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hu (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun m hm => ?_⟩
  have hδ' : 1 / ((m : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  have hb (ij : ℕ × ℕ) :
      (if dist (s ij.1) (s ij.2) < 1 / ((m : ℝ) + 1)
      then dist (f u (s ij.1)) (f u (s ij.2)) else 0) ≤ ε / 2 := by
    split_ifs with hij
    · exact (hsmall ((lt_trans hij hδ'))).le
    · exact (half_pos hε).le
  have hu : integralOscillation s f m u ≤ ε / 2 := ciSup_le hb
  have hl : 0 ≤ integralOscillation s f m u := by
    refine le_trans ?_ (le_ciSup ⟨ε / 2, fun _ ⟨i, hi⟩ => hi ▸ hb i⟩ (0, 0))
    simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hl]
  linarith

omit [Nonempty K] in
theorem exists_integrated_uniform_oscillation [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (μ : Measure Ω) (s : ℕ → K) (hs : DenseRange s) (f : Ω → K → Y)
    (hm : ∀ x, Measurable (fun u => f u x))
    (hc : ∀ᵐ u ∂μ, Continuous (f u)) (M : Ω → ℝ)
    (hM : Integrable M μ) (hb : ∀ᵐ u ∂μ, 0 ≤ M u ∧ ∀ x y, dist (f u x) (f u y) ≤ M u)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∃ ρ : Ω → ℝ, Integrable ρ μ ∧
      (∫ u, ρ u ∂μ) < ε ∧
      ∀ᵐ u ∂μ, 0 ≤ ρ u ∧ ∀ x y, dist x y < δ → dist (f u x) (f u y) ≤ ρ u := by
  have hmeas (m : ℕ) := integralOscillation_measurable s f m hm
  have hbound (m : ℕ) : ∀ᵐ u ∂μ, ‖integralOscillation s f m u‖ ≤ M u := by
    filter_upwards [hb] with u ⟨hMu, hbu⟩
    obtain ⟨hn, hle⟩ := integralOscillation_bounds s f m u (M u) hMu hbu
    simpa [Real.norm_eq_abs, abs_of_nonneg hn]
  have ht := tendsto_integral_of_dominated_convergence M (fun m => (hmeas m).aestronglyMeasurable)
    hM hbound (hc.mono fun u hu => integralOscillation_tendsto s f u hu)
  have hε' : ∀ᶠ m : ℕ in atTop, (∫ u, integralOscillation s f m u ∂μ) < ε := by
    exact (tendsto_order.mp (show Tendsto (fun m : ℕ => ∫ u, integralOscillation s f m u ∂μ)
      atTop (𝓝 0) by simpa using ht)).2 ε hε
  obtain ⟨m, hsmall⟩ := hε'.exists
  refine ⟨1 / ((m : ℝ) + 1), by positivity, integralOscillation s f m,
    hM.mono' (hmeas m).aestronglyMeasurable (hbound m), hsmall, ?_⟩
  filter_upwards [hc, hb] with u hcu ⟨hMu, hbu⟩
  exact ⟨(integralOscillation_bounds s f m u _ hMu hbu).1,
    fun x y hxy => dist_le_integralOscillation s hs f m u hcu x y hxy⟩

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal Matrix.Norms.Operator

variable {X ι A : Type*} [MeasurableSpace X] [Fintype ι]
  [NormedRing A] [NormedAlgebra ℝ A]

structure ScalarKernel (X : Type*) [MeasurableSpace X] (M : ℝ≥0) where
  rows : X → VectorMeasure X ℝ
  mass : ∀ x, (rows x).variation univ ≤ M
  measurable_eval : ∀ E : Set X, MeasurableSet E → StronglyMeasurable fun x => rows x E

namespace ScalarKernel

variable {M N : ℝ≥0}

def composedRows (K : ScalarKernel X M) (L : ScalarKernel X N) (x : X) : VectorMeasure X ℝ :=
  letI : IsFiniteMeasure (K.rows x).variation := ⟨(K.mass x).trans_lt ENNReal.coe_lt_top⟩
  composeRow (K.rows x) L.rows L.mass L.measurable_eval

theorem composedRows_mass (K : ScalarKernel X M) (L : ScalarKernel X N) (x : X) :
    (K.composedRows L x).variation univ ≤ ↑(N * M) := by
  let : IsFiniteMeasure (K.rows x).variation := ⟨(K.mass x).trans_lt ENNReal.coe_lt_top⟩
  rw [ENNReal.coe_mul]
  exact (variation_composeRow_le (K.rows x) L.rows L.mass L.measurable_eval).trans
    (mul_le_mul_right (K.mass x) _)

theorem sampledComposition_bound (K : ScalarKernel X M) (L : ScalarKernel X N)
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (x : ι → X)
    (hcover : ∀ i, (K.rows (x i)).restrict (⋃ j, C j) = K.rows (x i))
    {δ : ℝ≥0} (hosc : ∀ j, ∀ y ∈ C j, (L.rows y - L.rows (x j)).variation univ ≤ δ) :
    ‖cellSample C x (K.composedRows L) - cellSample C x K.rows * cellSample C x L.rows‖ ≤
      (M : ℝ) * (δ : ℝ) :=
  norm_cellSample_compose_sub_supported C hC hd x K.rows L.rows hcover K.mass L.mass
    L.measurable_eval hosc

end ScalarKernel

theorem pairedSampling_product_error
    {M₁ M₂ N₁ N₂ δ₁ δ₂ : ℝ≥0}
    (K₁ : ScalarKernel X M₁) (K₂ : ScalarKernel X M₂)
    (L₁ : ScalarKernel X N₁) (L₂ : ScalarKernel X N₂)
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (hd : Pairwise (Disjoint on C)) (x : ι → X)
    (hcover₁ : ∀ i, (K₁.rows (x i)).restrict (⋃ j, C j) = K₁.rows (x i))
    (hcover₂ : ∀ i, (L₂.rows (x i)).restrict (⋃ j, C j) = L₂.rows (x i))
    (hosc₁ : ∀ j, ∀ y ∈ C j, (L₁.rows y - L₁.rows (x j)).variation univ ≤ δ₁)
    (hosc₂ : ∀ j, ∀ y ∈ C j, (K₂.rows y - K₂.rows (x j)).variation univ ≤ δ₂)
    (a b : A) :
    domNorm
      (pairedTensor (cellSample C x (K₁.composedRows L₁)) (cellSample C x (L₂.composedRows K₂)) (a * b) -
       pairedTensor (cellSample C x K₁.rows) (cellSample C x K₂.rows) a *
       pairedTensor (cellSample C x L₁.rows) (cellSample C x L₂.rows) b) ≤
      ((M₁ : ℝ) * δ₁ * (N₂ * M₂ : ℝ) +
        (M₁ * N₁ : ℝ) * ((N₂ : ℝ) * δ₂)) * (‖a‖ * ‖b‖) := by
  rw [pairedTensor_mul]
  have hleft := K₁.sampledComposition_bound L₁ C hC hd x hcover₁ hosc₁
  have hright := L₂.sampledComposition_bound K₂ C hC hd x hcover₂ hosc₂
  have hcomp := norm_cellSample_le C hC hd x (L₂.composedRows K₂)
    (fun i => L₂.composedRows_mass K₂ (x i))
  have hK := norm_cellSample_le C hC hd x K₁.rows (fun i => K₁.mass (x i))
  have hL := norm_cellSample_le C hC hd x L₁.rows (fun i => L₁.mass (x i))
  have hmul : ‖cellSample C x K₁.rows * cellSample C x L₁.rows‖ ≤ (M₁ * N₁ : ℝ) :=
    (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul hK hL (norm_nonneg _) (by positivity))
  have hcomp' : ‖cellSample C x (L₂.composedRows K₂)‖ ≤ (N₂ * M₂ : ℝ) := by simpa [mul_comm] using hcomp
  refine (domNorm_pairedTensor_sub_le _ _ _ _ _).trans ?_
  calc
    _ ≤ ((M₁ : ℝ) * δ₁) * (N₂ * M₂ : ℝ) * (‖a‖ * ‖b‖) +
      (M₁ * N₁ : ℝ) * ((N₂ : ℝ) * δ₂) * (‖a‖ * ‖b‖) := by
        gcongr <;> exact norm_mul_le _ _
    _ = _ := by ring

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory Topology

theorem exists_common_sampling_partition
    {Ω T K Y Q P : Type*} [MeasurableSpace Ω]
    [MetricSpace T] [CompactSpace T] [Nonempty T]
    [MetricSpace K] [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [PseudoMetricSpace Q] [PseudoMetricSpace P]
    (μ : Measure Ω) (E : Set K) (hE : MeasurableSet E)
    (f : Ω → T × K → Y) (hm : ∀ x, Measurable (fun u => f u x))
    (hc : ∀ᵐ u ∂μ, Continuous (f u)) (M : Ω → ℝ) (hM : Integrable M μ)
    (hb : ∀ᵐ u ∂μ, 0 ≤ M u ∧ ∀ x y, dist (f u x) (f u y) ≤ M u)
    (q : K → Q) (π : K → P) (hq : Continuous q) (hπ : Continuous π)
    (ε εq επ : ℝ) (hε : 0 < ε) (hεq : 0 < εq) (hεπ : 0 < επ) :
    ∃ (n : ℕ) (C : Fin n → Set K) (x : Fin n → K) (ρ : Ω → ℝ),
      (∀ i, MeasurableSet (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      (⋃ i, C i) = E ∧ (∀ i, x i ∈ C i) ∧
      Integrable ρ μ ∧ (∫ u, ρ u ∂μ) < ε ∧
      (∀ i, ∀ a ∈ C i, ∀ b ∈ C i, dist (q a) (q b) < εq ∧ dist (π a) (π b) < επ) ∧
      ∀ᵐ u ∂μ, 0 ≤ ρ u ∧ ∀ t i, ∀ a ∈ C i, ∀ b ∈ C i,
        dist (f u (t,a)) (f u (t,b)) ≤ ρ u := by
  obtain ⟨δ, hδ, ρ, hρ, hsmall, hmod⟩ :=
    exists_integrated_uniform_oscillation μ (TopologicalSpace.denseSeq (T × K))
      (TopologicalSpace.denseRange_denseSeq _) f hm hc M hM hb ε hε
  obtain ⟨δq, hδq, huq⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hq) εq hεq
  obtain ⟨δπ, hδπ, huπ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hπ) επ hεπ
  let η := min δ (min δq δπ)
  have hη : 0 < η := lt_min hδ (lt_min hδq hδπ)
  obtain ⟨n, C, x, hC, hd, hcover, hx, hcsmall⟩ :=
    exists_finite_cell_sampling_subset (P := Unit) (T := univ) (K := univ)
      isCompact_univ isCompact_univ hE (subset_univ E)
      (f := fun p : Unit × K => p.2) continuous_snd.continuousOn (half_pos hη)
  have hdist (i : Fin n) (a b : K) (ha : a ∈ C i) (hb' : b ∈ C i) : dist a b < η := by
    have ha' := hcsmall () (mem_univ _) i a ha
    have hb'' := hcsmall () (mem_univ _) i b hb'
    calc
      _ ≤ dist a (x i) + dist (x i) b := dist_triangle _ _ _
      _ < η / 2 + η / 2 := by rw [dist_comm (x i) b]; exact add_lt_add ha' hb''
      _ = η := add_halves _
  refine ⟨n,C,x,ρ,hC,hd,hcover,hx,hρ,hsmall,?_,?_⟩
  · intro i a ha b hb'
    have h := hdist i a b ha hb'
    exact ⟨huq (h.trans_le ((min_le_right δ _).trans (min_le_left _ _))),
      huπ (h.trans_le ((min_le_right δ _).trans (min_le_right _ _)))⟩
  · filter_upwards [hmod] with u hu
    refine ⟨hu.1, fun t i a ha b hb' => hu.2 _ _ ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (hdist i a b ha hb').trans_le (min_le_left _ _)

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open Set Function MeasureTheory
open scoped ENNReal NNReal

theorem integral_sublinear_le {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (φ : V → ℝ) (h0 : φ 0 = 0) {C : ℝ≥0} (hLip : LipschitzWith C φ)
    (hadd : ∀ v w, φ (v+w) ≤ φ v + φ w)
    (hsmul : ∀ (a : ℝ) v, φ (a • v) ≤ ‖a‖ * φ v)
    {μ : Measure Ω} {f : Ω → V} (hf : Integrable f μ) :
    φ (∫ u, f u ∂μ) ≤ ∫ u, φ (f u) ∂μ := by
  have hcomp {g : Ω → V} (hg : Integrable g μ) : Integrable (fun u => φ (g u)) μ := by
    rw [← memLp_one_iff_integrable] at hg ⊢
    exact hLip.comp_memLp h0 hg
  refine Integrable.induction
    (P := fun g : Ω → V => φ (∫ u, g u ∂μ) ≤ ∫ u, φ (g u) ∂μ) ?_ ?_ ?_ ?_ hf
  · intro c E hE hfinite
    have he : (fun u => φ (E.indicator (fun _ => c) u)) = E.indicator (fun _ => φ c) := by
      funext u
      by_cases hu : u ∈ E <;> simp [hu, h0]
    rw [he, integral_indicator hE, integral_indicator hE, setIntegral_const c, setIntegral_const (φ c)]
    exact (hsmul _ _).trans_eq (by simp [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg)])
  · intro g h hd hg hh hgi hhi
    have he : (fun u => φ ((g+h) u)) = (fun u => φ (g u) + φ (h u)) := by
      funext u
      by_cases hu : g u = 0
      · simp [hu, h0]
      · have hzero : h u = 0 := by
          by_contra hn
          exact Set.disjoint_left.mp hd hu hn
        simp [hzero, h0]
    rw [he]
    change φ (∫ u, g u + h u ∂μ) ≤ _
    rw [integral_add hg hh, integral_add (hcomp hg) (hcomp hh)]
    exact (hadd _ _).trans (add_le_add hgi hhi)
  · have hc : Continuous fun g : Ω →₁[μ] V => ∫ u, φ (g u) ∂μ := by
      have hcont : Continuous (fun g : Ω →₁[μ] V => ∫ u, (hLip.compLp h0 g) u ∂μ) :=
        continuous_integral.comp (hLip.continuous_compLp h0)
      convert hcont using 1
      ext g
      exact integral_congr_ae (hLip.coeFn_compLp h0 g).symm
    exact isClosed_le (hLip.continuous.comp continuous_integral) hc
  · intro g h he hg hgi
    have he' : (fun u => φ (g u)) =ᵐ[μ] (fun u => φ (h u)) := he.fun_comp φ
    rw [← integral_congr_ae he, ← integral_congr_ae he']
    exact hgi

open scoped Matrix.Norms.Operator

variable {Ω ι A : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

local instance matrixNormedGroup : NormedAddCommGroup (Matrix (ι × ι) (ι × ι) A) :=
  Matrix.linftyOpNormedAddCommGroup

local instance matrixESeminormed : ESeminormedAddCommMonoid (Matrix (ι × ι) (ι × ι) A) :=
  SeminormedAddCommGroup.toESeminormedAddCommMonoid

local instance matrixComplete : CompleteSpace (Matrix (ι × ι) (ι × ι) A) :=
  inferInstanceAs (CompleteSpace ((ι × ι) → (ι × ι) → A))

theorem domNorm_integral_le {μ : Measure Ω} {f : Ω → Matrix (ι × ι) (ι × ι) A}
    (hf : Integrable f μ) : domNorm (∫ u, f u ∂μ) ≤ ∫ u, domNorm (f u) ∂μ := by
  exact @integral_sublinear_le Ω (Matrix (ι × ι) (ι × ι) A) _ matrixNormedGroup _
    matrixComplete domNorm domNorm_zero _ domNorm_lipschitz domNorm_add_le domNorm_smul_le μ f hf

end Novikov.Sampling

end
