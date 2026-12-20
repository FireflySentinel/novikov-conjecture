module

public import Novikov.SampleParityMatrix
public import Novikov.AssembleSampleBlocks
public import Novikov.RightParityMeasure

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Cut Sampling Matrix IntegratedWords
open scoped Matrix.Norms.Operator Classical

section Bounds

variable {I X d D R : Type*} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Fintype d] [DecidableEq d] [Fintype D] [DecidableEq D]
    [NormedRing R] [NormedAlgebra ℝ R] (e : I × d ≃ D) (deg : X → ZMod 2)

local notation "U" => (X × X)
local notation "C" => Matrix d d R
local notation "S" => Matrix U U C
local notation "P" => sampleParityMatrix (A:=C) deg

omit [NormedAlgebra ℝ R] in
theorem domNorm_assembleSampleBlocks (v : Matrix I I S) {b : ℝ} (h : ∀ i j, domNorm (v i j) ≤ b) :
    domNorm (assembleSampleBlocks e v) ≤ (Fintype.card D : ℝ) * (Fintype.card (I × I) * b) := by
  apply domNorm_of_blockSlices (fun i a => e (i,a))
  · intro u
    exact ⟨(e.symm u).1,(e.symm u).2,e.apply_symm_apply u⟩
  · intro t
    rw [blockSlice_assembleSampleBlocks]
    exact h _ _

def sampledParitySum (f : ParityIndex → S) : S := ∑ g, f g * P g

theorem continuous_sampledParitySum {T : Type*} [TopologicalSpace T] (f : T → ParityIndex → S)
    (hf : ∀ g, Continuous fun t => f t g) : Continuous fun t => sampledParitySum deg (f t) := by
  unfold sampledParitySum
  exact continuous_finsetSum _ fun g _ => (hf g).mul continuous_const

def weightedSample {T : Type*} [TopologicalSpace T]
    (L : List (ParityIndex × C(T,ℝ) × AdmissibleSeries)) (sample : AdmissibleSeries → T → S) (t : T) : S :=
  ∑ j : Fin L.length, (L[j].2.1 t) • (sample L[j].2.2 t * P L[j].1)

theorem weightedSample_by_grade {T : Type*} [TopologicalSpace T]
    (L : List (ParityIndex × C(T,ℝ) × AdmissibleSeries)) (sample : AdmissibleSeries → T → S) (t : T) :
    weightedSample deg L sample t = sampledParitySum deg fun g =>
      ∑ j : Fin L.length, if L[j].1=g then (L[j].2.1 t) • sample L[j].2.2 t else 0 := by
  simp only [weightedSample,sampledParitySum,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (L[j].1)]
  · rw [ite_eq_left rfl,smul_mul_assoc]
  · intro g _ hg
    rw [ite_eq_right (Ne.symm hg),zero_mul]
  · simp

theorem continuous_weightedSample {T : Type*} [TopologicalSpace T] [ContinuousSMul ℝ S]
    (L : List (ParityIndex × C(T,ℝ) × AdmissibleSeries)) (sample : AdmissibleSeries → T → S)
    (h : ∀ j : Fin L.length, Continuous (sample L[j].2.2)) :
    Continuous (weightedSample deg L sample) := by
  unfold weightedSample
  exact continuous_finsetSum _ fun j _ => L[j].2.1.continuous.smul ((h j).mul continuous_const)

theorem sampledParitySum_mul (f b : ParityIndex → S) :
    sampledParitySum deg f * sampledParitySum deg b =
      ∑ g : ParityIndex, ∑ h : ParityIndex, (f g * (P g * b h * P g)) * P (g*h) := by
  simp only [sampledParitySum,Finset.sum_mul,Finset.mul_sum,sampleParityMatrix_product]
  exact Finset.sum_comm

theorem sampledParitySum_mul_error (f b : ParityIndex → S) (c : ParityIndex → ParityIndex → S)
    (ε : ℝ) (he : ∀ g h, domNorm (f g*(P g*b h*P g)-c g h)≤ε) :
    domNorm (sampledParitySum deg f * sampledParitySum deg b -
      ∑ g : ParityIndex, ∑ h : ParityIndex, c g h * P (g*h)) ≤ (Fintype.card ParityIndex : ℝ)^2*ε := by
  rw [sampledParitySum_mul,← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,← sub_mul]
  refine (domNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ g : ParityIndex, ∑ h : ParityIndex, ε := by
      apply Finset.sum_le_sum
      intro g _
      apply (domNorm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro h _
      rw [domNorm_mul_sampleParityMatrix]
      exact he g h
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]

theorem sampledWeightedProduct_error {J K : Type*} [Fintype J] [Fintype K]
    (a : J → ℝ) (b : K → ℝ) (u : J → S) (v : K → S) (w : J → K → S)
    {ε A B : ℝ} (hA : 0≤A) (ha : ∀ j, ‖a j‖≤A) (hb : ∀ k, ‖b k‖≤B)
    (he : ∀ j k, domNorm (u j*v k-w j k)≤ε) :
    domNorm ((∑ j, a j • u j)*(∑ k, b k • v k)-∑ j,∑ k, (a j*b k) • w j k) ≤
      (Fintype.card J : ℝ)*(Fintype.card K : ℝ)*(A*B*ε) := by
  have hp : (∑ j, a j • u j)*(∑ k, b k • v k) = ∑ j, ∑ k, (a j*b k) • (u j*v k) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    exact Finset.sum_congr rfl (fun k _ => by rw [mul_comm (b k)])
  rw [hp]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib,← smul_sub]
  refine (domNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : J, ∑ _ : K, A*B*ε := by
      apply Finset.sum_le_sum
      intro j _
      apply (domNorm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      apply (domNorm_smul_le _ _).trans
      rw [norm_mul]
      exact mul_le_mul (mul_le_mul (ha j) (hb k) (norm_nonneg _) hA) (he j k) (domNorm_nonneg _)
        (mul_nonneg hA ((norm_nonneg _).trans (hb k)))
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem weightedSample_mul_error {T : Type*} [TopologicalSpace T]
    (L M : List (ParityIndex × C(T,ℝ) × AdmissibleSeries)) (sample : AdmissibleSeries → T → S) (t : T)
    (r : Fin L.length → Fin M.length → S) {ε A B : ℝ} (hA : 0≤A)
    (ha : ∀ j : Fin L.length, ‖L[j].2.1 t‖≤A) (hb : ∀ k : Fin M.length, ‖M[k].2.1 t‖≤B)
    (he : ∀ (j : Fin L.length) (k : Fin M.length),
      domNorm (sample L[j].2.2 t*(P L[j].1*sample M[k].2.2 t*P L[j].1)-r j k)≤ε) :
    domNorm (weightedSample deg L sample t * weightedSample deg M sample t -
      ∑ j : Fin L.length, ∑ k : Fin M.length, (L[j].2.1 t*M[k].2.1 t) • (r j k*P (L[j].1*M[k].1))) ≤
      L.length*M.length*(A*B*ε) := by
  unfold weightedSample
  have h' (j : Fin L.length) (k : Fin M.length) :
      domNorm ((sample L[j].2.2 t*P L[j].1)*(sample M[k].2.2 t*P M[k].1)-r j k*P (L[j].1*M[k].1))≤ε := by
    rw [sampleParityMatrix_product,← sub_mul,domNorm_mul_sampleParityMatrix]
    exact he j k
  exact (sampledWeightedProduct_error (fun j : Fin L.length => L[j].2.1 t) (fun k : Fin M.length => M[k].2.1 t)
    (fun j => sample L[j].2.2 t*P L[j].1) (fun k => sample M[k].2.2 t*P M[k].1)
    (fun j k => r j k*P (L[j].1*M[k].1)) hA ha hb h').trans_eq (by simp)

def weightedSampleProjection {T : Type*} [TopologicalSpace T] (E₀ : Matrix I I S)
    (L : I → I → List (ParityIndex × C(T,ℝ) × AdmissibleSeries))
    (sample : AdmissibleSeries → T → S) (t : T) : Matrix U U (Matrix D D R) :=
  assembleSampleBlocks e (E₀ + Matrix.of (fun i j => weightedSample deg (L i j) sample t))

theorem continuous_weightedSampleProjection {T : Type*} [TopologicalSpace T]
    (E₀ : Matrix I I S) (L : I → I → List (ParityIndex × C(T,ℝ) × AdmissibleSeries))
    (sample : AdmissibleSeries → T → S) (h : ∀ i j (b : Fin (L i j).length), Continuous (sample (L i j)[b].2.2)) :
    Continuous (weightedSampleProjection e deg E₀ L sample) := by
  apply (continuous_assembleSampleBlocks e).comp
  refine continuous_const.add ?_
  apply continuous_matrix
  intro i j
  exact continuous_weightedSample deg (L i j) sample (h i j)

def weightedBlockProducts {T : Type*} [TopologicalSpace T]
    (L : I → I → List (ParityIndex × C(T,ℝ) × AdmissibleSeries))
    (r : ∀ i k j, Fin (L i k).length → Fin (L k j).length → S) (t : T) : Matrix I I S :=
  Matrix.of fun i j => ∑ k : I, ∑ l : Fin (L i k).length, ∑ m : Fin (L k j).length,
    ((L i k)[l].2.1 t * (L k j)[m].2.1 t) • (r i k j l m * P ((L i k)[l].1*(L k j)[m].1))

omit [DecidableEq I] in
theorem weightedBlockProducts_by_grade {T : Type*} [TopologicalSpace T]
    (L : I → I → List (ParityIndex × C(T,ℝ) × AdmissibleSeries))
    (r : ∀ i k j, Fin (L i k).length → Fin (L k j).length → S) (t : T) (i j : I) :
    weightedBlockProducts deg L r t i j = sampledParitySum deg fun g =>
      ∑ k : I, ∑ l : Fin (L i k).length, ∑ m : Fin (L k j).length,
        if (L i k)[l].1*(L k j)[m].1=g then ((L i k)[l].2.1 t * (L k j)[m].2.1 t) • r i k j l m else 0 := by
  symm
  simp only [sampledParitySum,weightedBlockProducts,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_eq_single ((L i k)[l].1*(L k j)[m].1)]
  · rw [ite_eq_left rfl,smul_mul_assoc]
  · intro g _ hg
    rw [ite_eq_right (Ne.symm hg),zero_mul]
  · simp

theorem weightedSampleProjection_defect {T : Type*} [TopologicalSpace T]
    (E₀ : Matrix I I S) (h₀ : E₀*E₀=E₀)
    (L : I → I → List (ParityIndex × C(T,ℝ) × AdmissibleSeries))
    (sample : AdmissibleSeries → T → S) (t : T)
    (r : ∀ i k j, Fin (L i k).length → Fin (L k j).length → S)
    {ε M : ℝ} {K : ℕ} (hε : 0≤ε) (hM : 0≤M) (hK : ∀ i j, (L i j).length≤K)
    (hweight : ∀ i j (l : Fin (L i j).length), ‖(L i j)[l].2.1 t‖≤M)
    (herror : ∀ i k j (l : Fin (L i k).length) (m : Fin (L k j).length),
      domNorm (sample (L i k)[l].2.2 t *
        (P (L i k)[l].1*sample (L k j)[m].2.2 t*P (L i k)[l].1)-r i k j l m)≤ε)
    (hprod : let F : Matrix I I S := Matrix.of fun i j => weightedSample deg (L i j) sample t
      weightedBlockProducts deg L r t = F-E₀*F-F*E₀) :
    let E := weightedSampleProjection e deg E₀ L sample t
    domNorm (E*E-E) ≤ (Fintype.card D : ℝ) *
      (Fintype.card (I × I) * ((Fintype.card I : ℝ)*(K:ℝ)^2*(M^2*ε))) := by
  let F : Matrix I I S := Matrix.of fun i j => weightedSample deg (L i j) sample t
  let E := weightedSampleProjection e deg E₀ L sample t
  change domNorm (E*E-E) ≤ _
  have h : E*E-E = assembleSampleBlocks e (F^2-weightedBlockProducts deg L r t) := by
    change assembleSampleBlocks e (E₀+F)*assembleSampleBlocks e (E₀+F)-assembleSampleBlocks e (E₀+F)=_
    rw [← map_mul,← map_sub,hprod]
    congr 1
    rw [pow_two]
    noncomm_ring [h₀]
  rw [h]
  apply domNorm_assembleSampleBlocks
  intro i j
  rw [Matrix.sub_apply,pow_two,Matrix.mul_apply]
  change domNorm ((∑ k,F i k*F k j) - ∑ k : I, ∑ l : Fin (L i k).length, ∑ m : Fin (L k j).length,
    ((L i k)[l].2.1 t * (L k j)[m].2.1 t) • (r i k j l m * P ((L i k)[l].1*(L k j)[m].1))) ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (domNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, (K:ℝ)^2*(M^2*ε) := by
      apply Finset.sum_le_sum
      intro k _
      refine (weightedSample_mul_error deg (L i k) (L k j) sample t (r i k j)
        hM (hweight i k) (hweight k j) (herror i k j)).trans ?_
      rw [pow_two,pow_two]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast hK i k) (by exact_mod_cast hK k j) (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (mul_nonneg hM hM) hε)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem sampledBlockProduct_error (f : I → I → ParityIndex → S)
    (c : I → I → I → ParityIndex → ParityIndex → S) (ε : ℝ)
    (he : ∀ i k j g h, domNorm (f i k g*(P g*f k j h*P g)-c i k j g h)≤ε)
    (i j : I) :
    domNorm ((Matrix.of (fun i j => sampledParitySum deg (f i j)) ^ 2 : Matrix I I S) i j -
        ∑ k : I, ∑ g : ParityIndex, ∑ h : ParityIndex, c i k j g h * P (g*h)) ≤
      (Fintype.card I : ℝ)*(Fintype.card ParityIndex : ℝ)^2*ε := by
  rw [pow_two,Matrix.mul_apply,← Finset.sum_sub_distrib]
  refine (domNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, (Fintype.card ParityIndex : ℝ)^2*ε := by
      exact Finset.sum_le_sum fun k _ => sampledParitySum_mul_error deg (f i k) (f k j) (c i k j) ε (he i k j)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem sampledProjection_defect (E₀ : Matrix I I S) (h₀ : E₀*E₀=E₀)
    (f : I → I → ParityIndex → S)
    (c : I → I → I → ParityIndex → ParityIndex → S) (ε : ℝ)
    (he : ∀ i k j g h, domNorm (f i k g*(P g*f k j h*P g)-c i k j g h)≤ε)
    (hprod : let F : Matrix I I S := Matrix.of fun i j => sampledParitySum deg (f i j)
      ∀ i j, ∑ k : I, ∑ g : ParityIndex, ∑ h : ParityIndex, c i k j g h * P (g*h) = (F-E₀*F-F*E₀) i j) :
    let F : Matrix I I S := Matrix.of fun i j => sampledParitySum deg (f i j)
    let E := assembleSampleBlocks e (E₀+F)
    domNorm (E*E-E) ≤ (Fintype.card D : ℝ) *
      (Fintype.card (I × I) * ((Fintype.card I : ℝ)*(Fintype.card ParityIndex : ℝ)^2*ε)) := by
  let F : Matrix I I S := Matrix.of fun i j => sampledParitySum deg (f i j)
  let E := assembleSampleBlocks e (E₀+F)
  change domNorm (E*E-E) ≤ _
  have h : E*E-E = assembleSampleBlocks e (F^2-(F-E₀*F-F*E₀)) := by
    unfold E
    rw [← map_mul,← map_sub]
    congr 1
    rw [pow_two]
    noncomm_ring [h₀]
  rw [h]
  apply domNorm_assembleSampleBlocks
  intro i j
  rw [Matrix.sub_apply,← hprod i j]
  exact sampledBlockProduct_error deg f c ε he i j

end Bounds

section Linearity

open Bost Cut IntegratedWords MeasureTheory MeasureTheory.VectorMeasure Set Function
open scoped ENNReal VectorMeasure Novikov.Cut

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d₀ : Type} [Fintype d₀] [DecidableEq d₀]
    {J : Type*} [Fintype J] {N : ℕ} (R₀ : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (p : Matrix d₀ d₀ (CutAlgebra α)) (s : PositionField G N) (r : ℝ) (dG : G → G → ℝ) (κ ζ : ℝ) (n : ℕ)
    (l : J → RawSeries) (a : J → ℝ) (hl : ∀ j, IsAdmissible (l j))
    (hn : ∀ j m, ∀ q∈l j m, NormalWord q.word) (hu : ∀ j t, HasSideSupport (l j) t 2)

local notation "D₀" => Matrix d₀ d₀ (CutAlgebra α)
local notation "C₀" => R₀.connection τ
local notation "wt" => RowIndex.weight κ ζ n (pathVariation dG)
local notation "Y" => RowIndex G × RowIndex G
attribute [local instance] pairCoeffNormed pairCoeffAddCommMonoid pairCoeffTopologicalSpace pairCoeffENorm pairCoeffComplete

variable (hb : ∀ j, absoluteSum (R₀.connection τ) (RowIndex.weight κ ζ n (pathVariation dG)) p s r none (l j) ≠ ∞)
    (hw : ∀ z : RowIndex G, 1≤RowIndex.weight κ ζ n (pathVariation dG) z)

def sampledPairRows (j : J) (i : Y) : VectorMeasure Y D₀ := by
  refine integratedWordPairRow (α:=α) (d:=d₀) (l:=l j) C₀ p s r dG κ ζ n (hl j) (hn j) (R₀.invariant τ) ?_ i
  exact hb j

include hu hw in
theorem pairRow_weightedSum_eq_zero (i : Y)
    (he : ∀ (F H : TestForm G) (g : G),
      ∑ j, a j • evaluateSeries C₀ (wordAction α d₀) (coefficientLift α d₀ p) (l j) (i.1.test F) (i.2.test H) g = 0) :
    (∑ j, a j • sampledPairRows R₀ τ p s r dG κ ζ n l hl hn hb j i : VectorMeasure Y D₀) = 0 := by
  let K (j : J) : VectorMeasure Y D₀ := sampledPairRows R₀ τ p s r dG κ ζ n l hl hn hb j i
  let μ : VectorMeasure Y D₀ := ∑ j, a j • K j
  let hK (j : J) : IsFiniteMeasure (K j).variation := by
    unfold K sampledPairRows
    exact integratedWordPairRow_finite _ _ _ _ _ _ _ _ _ _ _ _ _
  let : IsFiniteMeasure μ.variation := finiteMeasure_variation_weightedSum K a hK
  let : IsFiniteMeasure (0 : VectorMeasure Y D₀).variation := ⟨by simp⟩
  change μ=0
  apply separation_inverse_weighted _ _ wt (pathWeight_measurable dG κ ζ n) hw i
  intro F H hf ⟨B,hB⟩
  let η := inversePairWeight wt i
  let M := wt i.1*wt i.2
  let f := fun z : Y => z.1.eval F.charts*z.2.eval H.charts
  have hB₀ : 0≤B := (norm_nonneg _).trans (hB i)
  have hη := inversePairWeight_measurable wt (pathWeight_measurable dG κ ζ n) i
  have hηB := inversePairWeight_bound wt hw i
  have hsum : (∫ᵛ z, f z ∂•(differentialMeasure μ η)) =
      ∑ j, a j • (∫ᵛ z, f z ∂•(differentialMeasure (K j) η)) :=
    integral_density_weightedSum K a hK f η hf hη B M hB₀ hB hηB
  change (∫ᵛ z, f z ∂•(differentialMeasure μ η)) = ∫ᵛ z, f z ∂•(differentialMeasure (0 : VectorMeasure Y D₀) η)
  rw [hsum]
  have hzero : (∫ᵛ z, f z ∂•(differentialMeasure (0 : VectorMeasure Y D₀) η)) = 0 := by
    simp [differentialMeasure]
  rw [hzero]
  apply coefficientLift_injective α d₀
  apply CrossedProduct.ext
  intro g
  change coefficientLiftCLM g (∑ j, a j • (∫ᵛ z, f z ∂•(differentialMeasure (K j) η))) = _
  rw [_root_.map_sum]
  simp_rw [_root_.map_smul]
  have hk (j : J) : coefficientLiftCLM g (∫ᵛ z, f z ∂•(differentialMeasure (K j) η)) =
      evaluateSeries C₀ (wordAction α d₀) (coefficientLift α d₀ p) (l j) (i.1.test F) (i.2.test H) g := by
    unfold K sampledPairRows
    exact integratedWordPairRow_evaluateSeries_coeff _ _ _ _ _ _ _ _ _ _ _ _
      hw (hu j) i F H hf B hB₀ hB g
  simp_rw [hk]
  simpa only [_root_.map_zero,CrossedProduct.zero_apply] using he F H g

include r hl hn hu hb hw in
theorem seriesSample_weightedSum_eq_zero {X₀ : Type*} [Fintype X₀] [DecidableEq X₀]
    (cells : X₀ → Set (RowIndex G)) (pt : X₀ → RowIndex G) (hc : ∀ j, MeasurableSet (cells j))
    (hd : Pairwise (Disjoint on cells))
    (he : ∀ (i : Y) (F H : TestForm G) (g : G),
      ∑ j, a j • evaluateSeries C₀ (wordAction α d₀) (coefficientLift α d₀ p) (l j) (i.1.test F) (i.2.test H) g = 0) :
    ∑ j, a j • seriesSample C₀ wt s cells pt p (l j) = 0 := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.zero_apply]
  have h := pairRow_weightedSum_eq_zero R₀ τ p s r dG κ ζ n l a hl hn hu hb hw (pt x.1,pt y.2) (he _)
  calc
    _ = ∑ j, a j • sampledPairRows R₀ τ p s r dG κ ζ n l hl hn hb j (pt x.1,pt y.2)
        (cells y.1 ×ˢ cells x.2) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      have hsample := seriesSample_as_samplePairMeasure (l:=l j) R₀ τ p s r dG κ ζ n
        (hl j) (hn j) (hb j) cells pt hc hd
      exact congrArg (fun F : TransferMatrix α X₀ d₀ => F x y) hsample
    _ = 0 := by
      have he := congrArg (fun μ : VectorMeasure Y D₀ => μ (cells y.1 ×ˢ cells x.2)) h
      simpa only [_root_.sum_apply,_root_.zero_apply,_root_.smul_apply] using he

end Linearity

end Novikov.PathCalculus
