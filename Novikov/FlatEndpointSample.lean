module

public import Novikov.FlatEndpoint
public import Novikov.FlatSamplingActual
public import Novikov.SampleCoefficientStar
public import Novikov.IntegratedPairMeasure
public import Novikov.RightParityMeasure
public import Novikov.FlatProjectionPath
public import Novikov.ProjectionMesh

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory MeasureTheory.VectorMeasure Sampling Set
open scoped Classical ENNReal Matrix Matrix.Norms.Operator VectorMeasure

section AtomicMeasure

variable {J X D : Type*} [Countable J] [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

omit [Countable J] [MeasurableSingletonClass J] [MeasurableSingletonClass X] [NormedSpace ℝ D] [CompleteSpace D] in
private theorem atomicDirac_bound (z : J → X) (a : J → D) :
    ∀ᵐ j ∂Measure.count, 0 ≤ ‖a j‖ ∧
      (VectorMeasure.dirac (z j) (a j)).variation univ ≤ ENNReal.ofReal ‖a j‖ := by
  apply ae_of_all
  intro j
  exact ⟨norm_nonneg _,by simp [variation_dirac,ofReal_norm]⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] [NormedSpace ℝ D] [CompleteSpace D] in
private theorem aestronglyMeasurable_count (f : J→D) : AEStronglyMeasurable f Measure.count := by
  rw [← Measure.sum_smul_dirac (Measure.count : Measure J)]
  apply aestronglyMeasurable_sum_measure_iff.mpr
  intro j
  exact ((integrable_dirac (f:=f) (a:=j) (by finiteness)).smul_measure (by simp)).aestronglyMeasurable

private def endpointAtomicMeasure (z : J → X) (a : J → D) (ha : Summable (fun j => ‖a j‖)) :
    VectorMeasure X D :=
  integralRow Measure.count (fun j => VectorMeasure.dirac (z j) (a j))
    (fun _ _ => aestronglyMeasurable_count _) (fun j => ‖a j‖)
    (integrable_count_iff.mpr (by simpa using ha)) (atomicDirac_bound z a)

omit [MeasurableSingletonClass X] [CompleteSpace D] in
private theorem endpointAtomicMeasure_finite (z : J → X) (a : J → D)
    (ha : Summable (fun j => ‖a j‖)) : IsFiniteMeasure (endpointAtomicMeasure z a ha).variation := by
  unfold endpointAtomicMeasure
  exact ⟨(integralRow_variation _ _ _ _ _ _).trans_lt ENNReal.ofReal_lt_top⟩

private theorem endpointAtomicMeasure_integral (z : J → X) (a : J → D)
    (ha : Summable (fun j => ‖a j‖)) (f : X → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B) :
    (∫ᵛ x, f x ∂•(endpointAtomicMeasure z a ha)) = ∑' j, f (z j) • a j := by
  unfold endpointAtomicMeasure
  rw [integralRow_integral_bounded _ _ _ _ _ _ f hf B hB hb]
  simp_rw [VectorMeasure.integral_dirac]
  have hsum : Summable (fun j => ‖f (z j) • a j‖) := by
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg _) _ (ha.mul_left B)
    intro j
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  change (∫ j, f (z j) • a j ∂Measure.count) = _
  rw [integral_countable (integrable_count_iff.mpr hsum)]
  simp [measureReal_def]

private theorem endpointAtomicMeasure_apply (z : J → X) (a : J → D)
    (ha : Summable (fun j => ‖a j‖)) (E : Set X) (hE : MeasurableSet E) :
    endpointAtomicMeasure z a ha E = ∑' j, if z j∈E then a j else 0 := by
  let μ := endpointAtomicMeasure z a ha
  let : IsFiniteMeasure μ.variation := endpointAtomicMeasure_finite z a ha
  let f : X → ℝ := E.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator hE
  have hb (x : X) : ‖f x‖≤1 := by
    by_cases hx : x∈E <;> simp [f,hx]
  have he := endpointAtomicMeasure_integral z a ha f hf 1 zero_le_one hb
  rw [show (∫ᵛ x, f x ∂•μ) = μ E by
    exact (VectorMeasure.integral_indicator_const _ hE).trans (one_smul ℝ _)] at he
  rw [he]
  apply tsum_congr
  intro j
  by_cases hj : z j∈E <;> simp [f,hj]

end AtomicMeasure

section FlatRows

variable {G D : Type*} [Group G] [Countable G]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

local notation "Y" => (RowIndex G × RowIndex G)

private def flatRowScale (w : RowIndex G → ℝ) (i : RowIndex G) (g : G) : ℝ :=
  if i.monomial=∅ then w (constantRow g)/w i else 0

private def flatPairAtom (w : RowIndex G → ℝ) (a : G × G → D)
    (i : Y) (z : G × G) : D :=
  (flatRowScale w i.1 z.1 * flatRowScale w i.2 z.2) • a z

private def flatAtomLocation (z : G × G) : Y := (constantRow z.1,constantRow z.2)

private def flatPairMeasure (w : RowIndex G → ℝ) (a : G × G → D) (i : Y)
    (ha : Summable (fun z => ‖flatPairAtom w a i z‖)) : VectorMeasure Y D := by
  let : MeasurableSpace (G × G) := ⊤
  let : MeasurableSingletonClass (G × G) := ⟨fun _ => trivial⟩
  exact endpointAtomicMeasure flatAtomLocation (flatPairAtom w a i) ha

omit [Group G] [CompleteSpace D] in
private theorem flatPairMeasure_finite (w : RowIndex G → ℝ) (a : G × G → D) (i : Y)
    (ha : Summable (fun z => ‖flatPairAtom w a i z‖)) : IsFiniteMeasure (flatPairMeasure w a i ha).variation := by
  unfold flatPairMeasure
  let : MeasurableSpace (G × G) := ⊤
  let : MeasurableSingletonClass (G × G) := ⟨fun _ => trivial⟩
  exact endpointAtomicMeasure_finite _ _ _

private theorem flatPairMeasure_apply (w : RowIndex G → ℝ) (a : G × G → D) (i : Y)
    (ha : Summable (fun z => ‖flatPairAtom w a i z‖)) (E : Set Y) (hE : MeasurableSet E) :
    flatPairMeasure w a i ha E = ∑' z, if flatAtomLocation z∈E then flatPairAtom w a i z else 0 := by
  unfold flatPairMeasure
  let : MeasurableSpace (G × G) := ⊤
  let : MeasurableSingletonClass (G × G) := ⟨fun _ => trivial⟩
  exact endpointAtomicMeasure_apply _ _ _ E hE

private theorem flatPairMeasure_integral (w : RowIndex G → ℝ) (a : G × G → D) (i : Y)
    (ha : Summable (fun z => ‖flatPairAtom w a i z‖)) (f : Y → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, ‖f z‖≤B) :
    (∫ᵛ z, f z ∂•(flatPairMeasure w a i ha)) =
      ∑' z, f (flatAtomLocation z) • flatPairAtom w a i z := by
  unfold flatPairMeasure
  let : MeasurableSpace (G × G) := ⊤
  let : MeasurableSingletonClass (G × G) := ⟨fun _ => trivial⟩
  exact endpointAtomicMeasure_integral _ _ _ f hf B hB hb

end FlatRows

section FlatInverse

variable {G D : Type*} [SeminormedGroup G] [Countable G]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

local notation "Y" => (RowIndex G × RowIndex G)

private theorem flatPairMeasure_inverse_test (w : RowIndex G → ℝ) (a : G × G → D) (i : Y)
    (ha : Summable (fun z => ‖flatPairAtom w a i z‖)) (hw : Measurable w) (hw₁ : ∀ j, 1≤w j)
    (F H : TestForm G) (hf : Measurable (fun z : Y => z.1.eval F.charts * z.2.eval H.charts))
    (B : ℝ) (hB : 0≤B) (hfb : ∀ z : Y, ‖z.1.eval F.charts*z.2.eval H.charts‖≤B) :
    (∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts
      ∂•(differentialMeasure (flatPairMeasure w a i ha) (inversePairWeight w i))) =
      ∑' z, (flatEvalLeft (i.1.test F) z.1 * flatEvalLeft (i.2.test H) z.2) • a z := by
  let μ := flatPairMeasure w a i ha
  let : IsFiniteMeasure μ.variation := flatPairMeasure_finite w a i ha
  let η := inversePairWeight w i
  let M := w i.1*w i.2
  let f := fun z : Y => z.1.eval F.charts*z.2.eval H.charts
  have hη := inversePairWeight_measurable w hw i
  have hηB := inversePairWeight_bound w hw₁ i
  have hM : 0≤M := mul_nonneg (zero_le_one.trans (hw₁ _)) (zero_le_one.trans (hw₁ _))
  have hηi : μ.Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ hηB)
  have hprod (z : Y) : ‖f z*η z‖≤B*M := by
    rw [norm_mul]
    exact mul_le_mul (hfb z) (hηB z) (norm_nonneg _) hB
  change (∫ᵛ z, f z ∂•(differentialMeasure μ η)) = _
  rw [integral_density_bounded μ η hηi f hf B hB hfb]
  change (∫ᵛ z, f z*η z ∂•(flatPairMeasure w a i ha)) = _
  have hmeas : Measurable (fun z => f z*η z) := hf.mul hη
  rw [flatPairMeasure_integral w a i ha _ hmeas (B*M) (mul_nonneg hB hM) hprod]
  apply tsum_congr
  intro z
  simp only [flatPairAtom,smul_smul,flatEvalLeft_eq_ofPath,RowIndex.test]
  by_cases h₁ : i.1.monomial=∅ <;> by_cases h₂ : i.2.monomial=∅
  · congr 1
    dsimp [f,η,inversePairWeight,flatAtomLocation,flatRowScale]
    simp only [ite_eq_left h₁,ite_eq_left h₂]
    have hn (j : RowIndex G) : w j≠0 := (zero_lt_one.trans_le (hw₁ j)).ne'
    field_simp [hn]
  all_goals simp [flatRowScale,h₁,h₂]

end FlatInverse

section FlatCoefficients

variable {G A : Type*} [SeminormedGroup G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] {d : Type} [Fintype d] [DecidableEq d]

local notation "D" => Matrix d d (CutAlgebra α)
local notation "Y" => (RowIndex G × RowIndex G)

omit [Countable G] in
private theorem coefficientTerm_sharp (p : D) (J : Matrix d d ℂ) (hJJ : J*J=1)
    (hpJ : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (g : G) :
    sharp (Moment.scalarPairing J) (Moment.coefficientTerm p g⁻¹) = Moment.coefficientTerm p g := by
  apply coefficientLift_injective α d
  apply CrossedProduct.ext
  intro h
  change coefficientLift α d (scalarLift α J * (Moment.coefficientTerm p g⁻¹)ᴴ * scalarLift α J) h = _
  rw [coefficientLift_clm_adjoint,coefficientLift_term,coefficientLift_term]
  by_cases he : h=g
  · subst h
    rw [CrossedProduct.single_apply_self,CrossedProduct.single_apply_self]
    simpa only [inv_inv] using (coefficientLift_orthogonal p J hJJ hpJ g⁻¹).symm
  · have hi : h⁻¹≠g⁻¹ := fun hs => he (inv_injective hs)
    rw [CrossedProduct.single_apply_of_ne hi,CrossedProduct.single_apply_of_ne he]
    simp

omit [Countable G] in
private theorem endpointCoefficient_eq (p : D) (J : Matrix d d ℂ) (hJJ : J*J=1)
    (hpJ : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hp : p*p=p) (z : G×G) :
    sharp (Moment.scalarPairing J) (projectionCoefficient p z.2) * projectionCoefficient p z.1 =
      Moment.coefficientTerm p z.2 * p * Moment.coefficientTerm p z.1⁻¹ := by
  let J₀ : D := Moment.scalarPairing J
  have hJ₀ : J₀*J₀=1 := by
    change (algebraMap ℂ (CutAlgebra α)).mapMatrix J * (algebraMap ℂ (CutAlgebra α)).mapMatrix J = 1
    rw [← map_mul,hJJ,map_one]
  have hsp : sharp J₀ p=p := by
    unfold sharp
    change J₀*pᴴ*J₀=p
    rw [mul_assoc,hpJ,← mul_assoc,hJ₀,one_mul]
  have hmul (a b : D) : sharp J₀ (a*b) = sharp J₀ b * sharp J₀ a := by
    simp only [sharp,star_mul]
    calc
      _ = (J₀*star b*(J₀*J₀))*star a*J₀ := by rw [hJ₀,mul_one]; simp only [mul_assoc]
      _ = _ := by noncomm_ring
  simp only [projectionCoefficient]
  rw [hmul,hsp,coefficientTerm_sharp p J hJJ hpJ]
  simp only [mul_assoc]
  rw [← mul_assoc p p,hp]

private def endpointCoefficient (p J : D) (z : G × G) : D :=
  sharp J (projectionCoefficient p z.2) * projectionCoefficient p z.1

omit [Countable G] [α.PreservesStar] in
private theorem projectionTerm_norm (p : D) (g : G) :
    ‖Moment.coefficientTerm p g‖ ≤ (Fintype.card d : ℝ)^2 * pointWeight p g := by
  let c : ℝ := Fintype.card d
  have hentry (i j : d) : ‖Moment.coefficientTerm p g i j‖ ≤ c*pointWeight p g := by
    rw [entryNorm_single (coefficientTerm_supported p g i j),← coefficientLift_apply,
      coefficientLift_term,CrossedProduct.single_apply_self]
    exact (norm_entry_le_op _ _ _).trans (coefficientLift_norm p g)
  apply row_bound_op (mul_nonneg (sq_nonneg _) (pointWeight_nonneg _ _))
  intro i
  calc
    _ ≤ ∑ _ : d, c*pointWeight p g := Finset.sum_le_sum fun j _ => hentry i j
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,c]; ring

omit [Countable G] [α.PreservesStar] in
private theorem flatCoefficient_moment (p : D) {κ κ₀ : ℝ} (hκ : κ≤κ₀)
    (hm : Summable (fun g => Real.exp (κ₀*‖g‖)*pointWeight p g)) :
    Summable (fun g => Real.exp (κ*‖g‖)*‖projectionCoefficient p g‖) := by
  let c : ℝ := ‖p‖ * (Fintype.card d : ℝ)^2
  have hm' := ((Equiv.inv G).summable_iff.mpr hm).mul_left c
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hm'
  intro g
  change Real.exp (κ*‖g‖)*‖projectionCoefficient p g‖ ≤ c*(Real.exp (κ₀*‖g⁻¹‖)*pointWeight p g⁻¹)
  rw [norm_inv']
  have hcoef : ‖projectionCoefficient p g‖ ≤ c*pointWeight p g⁻¹ := by
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (projectionTerm_norm p g⁻¹) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  rw [show c*(Real.exp (κ₀*‖g‖)*pointWeight p g⁻¹) = Real.exp (κ₀*‖g‖)*(c*pointWeight p g⁻¹) by ring]
  have hn : 0≤‖g‖ := by rw [← dist_one_right]; exact dist_nonneg
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ hn)) hcoef
    (norm_nonneg _) (Real.exp_pos _).le

omit [Countable G] in
private theorem flatRowWeight_constant (κ ζ : ℝ) (n : ℕ) (g : G) :
    RowIndex.weight κ ζ n (pathVariation dist) (constantRow g) = Real.exp (κ*‖g‖) := by
  rw [pathWeight_label]
  simp [constantRow,labelsVariation,dist_one_right]

omit [Countable G] in
private theorem endpointCoefficient_norm (p J : D) (z : G×G) :
    ‖endpointCoefficient p J z‖ ≤
      (‖J‖*‖J‖*(Fintype.card d : ℝ)) * (‖projectionCoefficient p z.1‖*‖projectionCoefficient p z.2‖) := by
  let a := projectionCoefficient p z.1
  let b := projectionCoefficient p z.2
  have hs : ‖star b‖ ≤ (Fintype.card d : ℝ)*‖b‖ := by
    apply row_bound_op (by positivity)
    intro i
    calc
      _ = ∑ j, ‖b j i‖ := by simp only [Matrix.star_apply,norm_star]
      _ ≤ ∑ _ : d, ‖b‖ := Finset.sum_le_sum fun j _ => norm_entry_le_op b j i
      _ = _ := by simp [nsmul_eq_mul]
  have h : ‖(J*star b*J)*a‖ ≤ ‖J‖*((Fintype.card d : ℝ)*‖b‖)*‖J‖*‖a‖ := by
    calc
      _ ≤ ‖J*star b*J‖*‖a‖ := norm_mul_le _ _
      _ ≤ ‖J*star b‖*‖J‖*‖a‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖J‖*‖star b‖*‖J‖*‖a‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ _ := by gcongr
  exact h.trans_eq (by ring)

omit [Countable G] in
private theorem flatPairAtom_summable (p J : D) (κ ζ : ℝ) (n : ℕ) (i : Y)
    (hw : ∀ j, 1≤RowIndex.weight κ ζ n (pathVariation (dist : G→G→ℝ)) j)
    {κ₀ : ℝ} (hκ : κ≤κ₀) (hm : Summable (fun g => Real.exp (κ₀*‖g‖)*pointWeight p g)) :
    Summable (fun z => ‖flatPairAtom (RowIndex.weight κ ζ n (pathVariation dist)) (endpointCoefficient p J) i z‖) := by
  let w : RowIndex G→ℝ := RowIndex.weight κ ζ n (pathVariation dist)
  let u (g : G) := w (constantRow g)*‖projectionCoefficient p g‖
  let C : ℝ := ‖J‖*‖J‖*(Fintype.card d : ℝ)
  have hu : Summable u := by simpa [u,w,flatRowWeight_constant] using flatCoefficient_moment p hκ hm
  have hu₀ (g : G) : 0≤u g := mul_nonneg (zero_le_one.trans (hw _)) (norm_nonneg _)
  have hp := (hu.mul_of_nonneg hu hu₀ hu₀).mul_left C
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hp
  intro z
  have hscale (j : RowIndex G) (g : G) : ‖flatRowScale w j g‖≤w (constantRow g) := by
    unfold flatRowScale
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (zero_le_one.trans (hw _)) (zero_le_one.trans (hw _)))]
      exact div_le_self (zero_le_one.trans (hw _)) (hw _)
    · simpa only [norm_zero] using zero_le_one.trans (hw (constantRow g))
  rw [flatPairAtom,norm_smul,norm_mul]
  calc
    _ ≤ (w (constantRow z.1)*w (constantRow z.2)) *
        (C*(‖projectionCoefficient p z.1‖*‖projectionCoefficient p z.2‖)) := by
      have hw₀ (g : G) : 0≤w (constantRow g) := zero_le_one.trans (hw _)
      exact mul_le_mul (mul_le_mul (hscale _ _) (hscale _ _) (norm_nonneg _) (hw₀ _))
        (endpointCoefficient_norm p J z) (norm_nonneg _) (mul_nonneg (hw₀ _) (hw₀ _))
    _ = C*(u z.1*u z.2) := by dsimp [u]; ring

private theorem flatRemainder_coefficient_test (R : RegularPathConnection G) (p : D) (J : Matrix d d ℂ)
    (hJJ : J*J=1) (hpJ : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hp : p*p=p)
    (x y : ChartTestValue G) (g : G)
    (ha : Summable (fun z => ‖(flatEvalLeft x z.1*flatEvalLeft y z.2) • endpointCoefficient p (Moment.scalarPairing J) z‖)) :
    coefficientLiftCLM g (∑' z, (flatEvalLeft x z.1*flatEvalLeft y z.2) • endpointCoefficient p (Moment.scalarPairing J) z) =
      evaluateSeries (R.connection flatParameter) (wordAction α d) (coefficientLift α d p) remainderRaw x y g := by
  let q := coefficientLift α d p
  let a := flatProjectionAtom (wordAction α d) q
  let f (z : G×G) : D := (flatEvalLeft x z.1*flatEvalLeft y z.2) • endpointCoefficient p (Moment.scalarPairing J) z
  let F (z : G×G) := (((flatEvalLeft x z.1*flatEvalLeft y z.2:ℝ):ℂ) • (a z.2*q*a z.1⁻¹))
  let L := coefficientLiftCLM (α:=α) (d:=d) g
  have hf : Summable f := ha.of_norm
  change L (∑' z, f z) = _
  rw [← (hf.hasSum.mapL L).tsum_eq]
  have he (z : G×G) : L (f z) = F z g := by
    rw [show f z = (flatEvalLeft x z.1*flatEvalLeft y z.2) • endpointCoefficient p (Moment.scalarPairing J) z from rfl,
      L.map_smul,coefficientLiftCLM_apply]
    unfold endpointCoefficient
    rw [endpointCoefficient_eq p J hJJ hpJ hp,map_mul,map_mul,coefficientLift_term,coefficientLift_term]
    rfl
  simp_rw [he]
  have hsum : Summable F := by
    obtain ⟨M,hM,hx⟩ := flatEvalLeft_bounded x
    obtain ⟨N,hN,hy⟩ := flatEvalLeft_bounded y
    have ha₁ := flatProjectionAtom_summable (wordAction α d) q
    have ha₂ := (Equiv.inv G).summable_iff.mpr ha₁
    have hb := (ha₂.mul_of_nonneg ha₁ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left (M*N*‖q‖)
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hb
    intro z
    have hk : |flatEvalLeft x z.1*flatEvalLeft y z.2|≤M*N := by
      rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
      exact mul_le_mul (hx _) (hy _) (norm_nonneg _) hM
    calc
      ‖F z‖ = |flatEvalLeft x z.1*flatEvalLeft y z.2| * ‖a z.2*q*a z.1⁻¹‖ := by simp [F,norm_smul]
      _ ≤ (M*N)*(‖a z.2‖*‖q‖*‖a z.1⁻¹‖) := by
        apply mul_le_mul hk _ (norm_nonneg _) (mul_nonneg hM hN)
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = _ := by change _ = (M*N*‖q‖)*(‖a z.1⁻¹‖*‖a z.2‖); ring
  change (∑' z, CrossedProduct.eval g (F z)) = _
  trans CrossedProduct.eval g (∑' z, F z)
  · exact (hsum.map_tsum (CrossedProduct.eval g) (CrossedProduct.eval g).continuous).symm
  rw [evaluateFlatRemainderProduct_group]
  let e : G×G ≃ G×G := ⟨fun z => (z.2⁻¹,z.1),fun z => (z.2,z.1⁻¹),fun _ => by simp,fun _ => by simp⟩
  apply congrArg (fun v : CrossedProduct (wordAction α d) => v g)
  rw [← e.tsum_eq F]
  exact tsum_congr fun z => by simp [F,e,a,q]

omit [Countable G] in
private theorem flatEndpoint_test_summable (p J : D) {κ₀ : ℝ} (hκ₀ : 0≤κ₀)
    (hm : Summable (fun g => Real.exp (κ₀*‖g‖)*pointWeight p g)) (x y : ChartTestValue G) :
    Summable (fun z => ‖(flatEvalLeft x z.1*flatEvalLeft y z.2) • endpointCoefficient p J z‖) := by
  obtain ⟨M,hM,hx⟩ := flatEvalLeft_bounded x
  obtain ⟨N,hN,hy⟩ := flatEvalLeft_bounded y
  have hc : Summable (fun g => ‖projectionCoefficient p g‖) := by
    simpa only [zero_mul,Real.exp_zero,one_mul] using flatCoefficient_moment p hκ₀ hm
  let B : ℝ := ‖J‖*‖J‖*(Fintype.card d : ℝ)
  have h := (hc.mul_of_nonneg hc (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).mul_left (M*N*B)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ h
  intro z
  have hk : ‖flatEvalLeft x z.1*flatEvalLeft y z.2‖≤M*N := by
    rw [norm_mul]
    exact mul_le_mul (hx _) (hy _) (norm_nonneg _) hM
  rw [norm_smul]
  calc
    _ ≤ (M*N)*(B*(‖projectionCoefficient p z.1‖*‖projectionCoefficient p z.2‖)) :=
      mul_le_mul hk (endpointCoefficient_norm p J z) (norm_nonneg _) (mul_nonneg hM hN)
    _ = _ := by ring

section SampleFlatAtoms

variable {n : ℕ} {δ : ℝ} (hδ : 0<δ)
    [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)]

omit [Countable G] [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)] in
private theorem constantEvaluationRow_cell (w : RowIndex G → ℝ) (g : G)
    (i j : RowSample G n hδ) :
    RowSample.sampledConstantEvaluation hδ w g i j =
      if constantRow g ∈ RowSample.cell j then flatRowScale w (RowSample.point i) g else 0 := by
  unfold RowSample.sampledConstantEvaluation cellSample constantEvaluationRow flatRowScale
  by_cases hi : (RowSample.point i).monomial=∅
  · rw [Matrix.of_apply,ite_eq_left hi,ite_eq_left hi]
    by_cases hj : constantRow g ∈ RowSample.cell j
    · rw [ite_eq_left hj,VectorMeasure.dirac_apply_of_mem (RowSample.cell_measurable _) hj]
    · rw [ite_eq_right hj,VectorMeasure.dirac_apply_of_notMem hj]
  · simp [hi]

omit [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)] in
private theorem sampleFlatPairMeasure (w : RowIndex G → ℝ) (p J : D)
    (ha : ∀ i, Summable (fun z => ‖flatPairAtom w (endpointCoefficient p J) i z‖))
    (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) :
    samplePairMeasure (ι:=RowSample G n hδ) RowSample.cell RowSample.point
        (fun i => flatPairMeasure w (endpointCoefficient p J) i (ha i)) =
      RowSample.actualSampleRxy (n:=n) hδ w J (projectionCoefficient p) := by
  let B := Metric.closedBall (1:G) ((n:ℝ)^2)
  let : Fintype B := hball.fintype
  let S : Finset G := B.toFinset
  let T (g h : G) := pairedTensor (RowSample.sampledConstantEvaluation (n:=n) hδ w g)
    (RowSample.sampledConstantEvaluation (n:=n) hδ w h) (endpointCoefficient p J (g,h))
  have hz₁ (g h : G) (hg : g∉S) : T g h=0 := by
    have hgo : g∉B := fun hg' => hg (Set.mem_toFinset.mpr hg')
    unfold T
    rw [RowSample.sampledConstantEvaluation_outside (n:=n) hδ w g hgo]
    apply Matrix.ext
    intro i j
    simp [pairedTensor]
  have hz₂ (g h : G) (hh : h∉S) : T g h=0 := by
    have hho : h∉B := fun hh' => hh (Set.mem_toFinset.mpr hh')
    unfold T
    rw [RowSample.sampledConstantEvaluation_outside (n:=n) hδ w h hho]
    apply Matrix.ext
    intro i j
    simp [pairedTensor]
  have hsample : RowSample.actualSampleRxy (n:=n) hδ w J (projectionCoefficient p) = ∑ g∈S, ∑ h∈S, T g h := by
    change (∑' g, ∑' h, T g h) = _
    rw [tsum_eq_sum (s:=S) (fun g hg => by simp only [show ∀ h, T g h=0 from fun h => hz₁ g h hg,tsum_zero])]
    exact Finset.sum_congr rfl fun g _ => tsum_eq_sum (s:=S) (hz₂ g)
  rw [hsample]
  apply Matrix.ext
  intro i j
  let v : Y := (RowSample.point i.1,RowSample.point j.2)
  let E := RowSample.cell j.1 ×ˢ RowSample.cell i.2
  have hE : MeasurableSet E := (RowSample.cell_measurable _).prod (RowSample.cell_measurable _)
  change flatPairMeasure w (endpointCoefficient p J) v (ha v) E = _
  rw [flatPairMeasure_apply w _ v (ha v) E hE]
  have hterm (z : G×G) :
      (if flatAtomLocation z∈E then flatPairAtom w (endpointCoefficient p J) v z else 0) = T z.1 z.2 i j := by
    unfold T pairedTensor
    simp only [Matrix.of_apply,constantEvaluationRow_cell]
    by_cases hg : constantRow z.1∈RowSample.cell j.1 <;>
      by_cases hh : constantRow z.2∈RowSample.cell i.2 <;>
      simp [E,flatAtomLocation,flatPairAtom,v,hg,hh]
  trans ∑' z : G×G, T z.1 z.2 i j
  · apply tsum_congr
    intro z
    by_cases hz : flatAtomLocation z∈E
    · simpa only [ite_eq_left hz] using hterm z
    · simpa only [ite_eq_right hz] using hterm z
  have hsum_apply : (∑ g∈S, ∑ h∈S, T g h) i j = ∑ g∈S, ∑ h∈S, T g h i j := by
    rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => Matrix.sum_apply _ _ _ _
  rw [hsum_apply]
  rw [tsum_eq_sum (s:=S.product S)]
  · exact Finset.sum_product S S (fun z : G×G => T z.1 z.2 i j)
  · intro z hz
    by_cases hg : z.1∈S
    · have hh : z.2∉S := fun hh => hz (Finset.mem_product.mpr ⟨hg,hh⟩)
      rw [hz₂ _ _ hh,Matrix.zero_apply]
    · rw [hz₁ _ _ hg,Matrix.zero_apply]

end SampleFlatAtoms

end FlatCoefficients

section WeightedRows

variable {G D I : Type*} [Group G] [Countable G] [Fintype I]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

local notation "Y" => (RowIndex G × RowIndex G)

private theorem weightedFlatRows_eq (K : I→VectorMeasure Y D) (ν : VectorMeasure Y D)
    (hK : ∀ j, IsFiniteMeasure (K j).variation) (hν : IsFiniteMeasure ν.variation)
    (c : I→ℝ) (a : ℝ) (w : RowIndex G→ℝ) (hwm : Measurable w) (hw : ∀ j, 1≤w j) (i : Y)
    (he : ∀ (F H : TestForm G),
      Measurable (fun z : Y => z.1.eval F.charts*z.2.eval H.charts) →
      (∃ B : ℝ, ∀ z : Y, ‖z.1.eval F.charts*z.2.eval H.charts‖≤B) →
      (∑ j, c j • (∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•
        (differentialMeasure (K j) (inversePairWeight w i)))) =
      a • (∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•
        (differentialMeasure ν (inversePairWeight w i)))) :
    (∑ j, c j • K j) = a • ν := by
  let U : VectorMeasure Y D := ∑ j, c j • K j
  let : IsFiniteMeasure U.variation := finiteMeasure_variation_weightedSum K c hK
  let : IsFiniteMeasure ν.variation := hν
  change U=a • ν
  apply separation_inverse_weighted _ _ w hwm hw i
  intro F H hf ⟨B,hB⟩
  let η := inversePairWeight w i
  let f (z : Y) := z.1.eval F.charts*z.2.eval H.charts
  let M := w i.1*w i.2
  have hB₀ : 0≤B := (norm_nonneg _).trans (hB i)
  have hη := inversePairWeight_measurable w hwm i
  have hηB := inversePairWeight_bound w hw i
  change (∫ᵛ z, f z ∂•(differentialMeasure U η)) = ∫ᵛ z, f z ∂•(differentialMeasure (a • ν) η)
  rw [integral_density_weightedSum K c hK f η hf hη B M hB₀ hB hηB]
  have haν : (∫ᵛ z, f z ∂•(differentialMeasure (a • ν) η)) =
      a • (∫ᵛ z, f z ∂•(differentialMeasure ν η)) := by
    simpa only [Finset.univ_unique,Finset.sum_singleton] using
      integral_density_weightedSum (fun _ : Unit => ν) (fun _ => a) (fun _ => hν)
        f η hf hη B M hB₀ hB hηB
  rw [haν]
  exact he F H hf ⟨B,hB⟩

end WeightedRows

section MatchSamples

variable {G A : Type*} [SeminormedGroup G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] {d : Type} [Fintype d] [DecidableEq d]

local notation "D" => Matrix d d (CutAlgebra α)
local notation "Y" => (RowIndex G × RowIndex G)
attribute [local instance] pairCoeffNormed pairCoeffAddCommMonoid pairCoeffENorm pairCoeffComplete

omit [Countable G] in
private theorem rightParityInput_rowTest (e : ParityIndex) (i : RowIndex G) (F : TestForm G) :
    rightParityInput e (i.test F) = i.test (F.parityPower e.toAdd.1) := by
  unfold rightParityInput TestForm.parityPower
  split_ifs <;> rfl

omit [Countable G] in
private theorem rightParityOutput_rowTest (e : ParityIndex) (i : RowIndex G) (F : TestForm G) :
    rightParityOutput e (i.test F) = paritySign (e.toAdd.2*i.degree) := by
  unfold rightParityOutput
  split_ifs with h
  · simp [h,paritySign]
  · have h₁ : e.toAdd.2=1 := by
      have hh : ∀ u : ZMod 2, u=0 ∨ u=1 := by decide
      exact (hh _).resolve_left h
    rw [h₁,one_mul,RowIndex.degree,paritySign_natCast]
    rfl

variable {N n : ℕ} {δ : ℝ} (hδ : 0<δ)
    [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)]
    (R : RegularPathConnection G) (p : Matrix d d (CutAlgebra α)) (J : Matrix d d ℂ)
    (hJJ : J*J=1) (hpJ : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hp : p*p=p)
    (s : PositionField G N) (r κ ζ : ℝ)

local notation "C" => R.connection flatParameter
local notation "V" => (RowSample G n hδ)
local notation "w" => (RowIndex.weight (G:=G) κ ζ n (pathVariation dist))
local notation "J₀" => (Moment.scalarPairing (α:=α) J)

variable {κ₀ : ℝ} (hκ₀ : 0≤κ₀) (hκ : κ≤κ₀)
    (hm : Summable (fun g : G => Real.exp (κ₀*‖g‖)*pointWeight (α:=α) p g))
    (hw : ∀ j : RowIndex G, 1≤RowIndex.weight κ ζ n (pathVariation dist) j)
    (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    {I : Type*} [Fintype I] (grade : I→ParityIndex) (c : I→ℝ) (l : I→RawSeries)
    (hl : ∀ j, IsAdmissible (l j)) (hq : ∀ j m, ∀ u∈l j m, NormalWord u.word)
    (hu : ∀ j t, HasSideSupport (l j) t 2)
    (hb : ∀ j, absoluteSum (R.connection flatParameter) (RowIndex.weight κ ζ n (pathVariation dist)) p s r none (l j) ≠ ∞)

include hJJ hpJ hp hκ₀ hκ hm hw hl hq hu hb in
private theorem flatPairMeasure_eq_series (a : ℝ) (i : Y)
    (he : ∀ (F H : TestForm G) (g : G),
      ∑ j, c j • (rightParityOutput (grade j) (i.2.test H) • evaluateSeries C (wordAction α d)
        (coefficientLift α d p) (l j) (rightParityInput (grade j) (i.1.test F)) (i.2.test H) g) =
      a • evaluateSeries C (wordAction α d) (coefficientLift α d p) remainderRaw (i.1.test F) (i.2.test H) g) :
    let ha := flatPairAtom_summable p J₀ κ ζ n i hw hκ hm
    (∑ j, c j • rightParityPairMeasure (grade j) i
      (integratedWordPairRow C p s r dist κ ζ n (hl j) (hq j) (R.invariant flatParameter) (hb j) i)) =
      a • flatPairMeasure w (endpointCoefficient p J₀) i ha := by
  let ha := flatPairAtom_summable p J₀ κ ζ n i hw hκ hm
  let μ (j : I) := integratedWordPairRow C p s r dist κ ζ n (hl j) (hq j) (R.invariant flatParameter) (hb j) i
  let K (j : I) := rightParityPairMeasure (grade j) i (μ j)
  let ν := flatPairMeasure w (endpointCoefficient p J₀) i ha
  have hμ (j : I) : IsFiniteMeasure (μ j).variation :=
    integratedWordPairRow_finite C p s r dist κ ζ n (hl j) (hq j) (R.invariant flatParameter) (hb j) i
  have hK (j : I) : IsFiniteMeasure (K j).variation := by
    let := hμ j
    exact rightParityPairMeasure_finite _ _ _
  have hν : IsFiniteMeasure ν.variation := flatPairMeasure_finite w _ i ha
  have hwm := pathWeight_measurable (dist : G→G→ℝ) κ ζ n
  change (∑ j, c j • K j) = a • ν
  apply weightedFlatRows_eq K ν hK hν c a w hwm hw i
  intro F H hf ⟨B,hB⟩
  let η := inversePairWeight w i
  let f (z : Y) := z.1.eval F.charts*z.2.eval H.charts
  have hB₀ : 0≤B := (norm_nonneg _).trans (hB i)
  apply coefficientLift_injective α d
  apply CrossedProduct.ext
  intro g
  let L := coefficientLiftCLM (α:=α) (d:=d) g
  change L (∑ j, c j • (∫ᵛ z, f z ∂•(differentialMeasure (K j) η))) =
    L (a • (∫ᵛ z, f z ∂•(differentialMeasure ν η)))
  rw [_root_.map_sum,L.map_smul]
  simp_rw [L.map_smul]
  have htest (j : I) : L (∫ᵛ z, f z ∂•(differentialMeasure (K j) η)) =
      rightParityOutput (grade j) (i.2.test H) •
        evaluateSeries C (wordAction α d) (coefficientLift α d p) (l j)
          (rightParityInput (grade j) (i.1.test F)) (i.2.test H) g := by
    let := hμ j
    have ⟨hFm,hFB⟩ := rightParityPairTest (grade j) F H hf B hB
    change L (∫ᵛ z, f z ∂•(differentialMeasure (rightParityPairMeasure (grade j) i (μ j)) η)) = _
    rw [rightParityPairMeasure_inverse_test (grade j) i (μ j) w hwm hw F H hf B hB₀ hB,L.map_smul,
      rightParityInput_rowTest,rightParityOutput_rowTest]
    congr 1
    exact integratedWordPairRow_evaluateSeries_coeff C p s r dist κ ζ n (hl j) (hq j)
      (R.invariant flatParameter) (hb j) hw (hu j) i _ H hFm B hB₀ hFB g
  have hflat : L (∫ᵛ z, f z ∂•(differentialMeasure ν η)) =
      evaluateSeries C (wordAction α d) (coefficientLift α d p) remainderRaw (i.1.test F) (i.2.test H) g := by
    change L (∫ᵛ z, f z ∂•(differentialMeasure (flatPairMeasure w (endpointCoefficient p J₀) i ha) η)) = _
    rw [flatPairMeasure_inverse_test w _ i ha hwm hw F H hf B hB₀ hB]
    exact flatRemainder_coefficient_test R p J hJJ hpJ hp _ _ g
      (flatEndpoint_test_summable p J₀ hκ₀ hm _ _)
  simp_rw [htest,hflat]
  exact he F H g

include hJJ hpJ hp hκ₀ hκ hm hw hball hl hq hu hb in
theorem flatSample_eq_of_tests
    (hdeg : ∀ (j : V) z, z∈RowSample.cell j → RowIndex.degree z=(RowSample.point j).degree)
    (a : ℝ)
    (he : ∀ (x y : ChartTestValue G) (g : G),
      ∑ j, c j • (rightParityOutput (grade j) y • evaluateSeries C (wordAction α d)
        (coefficientLift α d p) (l j) (rightParityInput (grade j) x) y g) =
      a • evaluateSeries C (wordAction α d) (coefficientLift α d p) remainderRaw x y g) :
    (∑ j, c j • (seriesSample C w s (RowSample.cell (hδ:=hδ)) RowSample.point p (l j) *
      sampleParityMatrix (fun j : V => (RowSample.point j).degree) (grade j))) =
      a • RowSample.actualSampleRxy hδ w J₀ (projectionCoefficient p) := by
  let ha (i : Y) := flatPairAtom_summable p J₀ κ ζ n i hw hκ hm
  rw [← sampleFlatPairMeasure hδ w p J₀ ha hball]
  simp_rw [seriesSample_rightParity_as_measure R flatParameter p s r dist κ ζ n (hl _) (hq _) (hb _)
    RowSample.cell RowSample.point RowSample.cell_measurable RowSample.disjoint hdeg]
  apply Matrix.ext
  intro x y
  simp only [Matrix.sum_apply,Matrix.smul_apply]
  let i : Y := (RowSample.point x.1,RowSample.point y.2)
  let E := RowSample.cell y.1 ×ˢ RowSample.cell x.2
  let K (j : I) := rightParityPairMeasure (grade j) i
    (integratedWordPairRow C p s r dist κ ζ n (hl j) (hq j) (R.invariant flatParameter) (hb j) i)
  let ν := flatPairMeasure w (endpointCoefficient p J₀) i (ha i)
  have h := flatPairMeasure_eq_series R p J hJJ hpJ hp s r κ ζ hκ₀ hκ hm hw grade c l hl hq hu hb a i
    (fun F H g => he (i.1.test F) (i.2.test H) g)
  have hh := congrArg (fun ν : VectorMeasure Y D => ν E) h
  change (∑ j, c j • K j) E = (a • ν) E at hh
  rw [_root_.sum_apply,smul_apply] at hh
  change (∑ j, c j • K j E) = a • ν E
  simpa only [smul_apply] using hh

end MatchSamples

section FlatProjectionEvaluation

open SkewMonoidAlgebra

private def flatEndpointFactor : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2:ℝ)⁻¹, (2:ℝ)⁻¹, 0, 0; (2:ℝ)⁻¹, (2:ℝ)⁻¹, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1]

private theorem projectionFlat_sub_zero {B : Type*} [Ring B] [Algebra ℝ B]
    (r : B) (i j : Fin 4) : (projectionFlat r-(projectionZero : Matrix (Fin 4) (Fin 4) B)) i j =
      flatEndpointFactor i j • r := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply,projectionFlat,projectionZero,flatEndpointFactor]

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : IsometricAction ℂ G A} {p : CrossedProduct α}

local instance realAlgebraFlatEndpointSample : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [Countable G] in
private theorem evaluateParityOperator_sub (t u : ProjectionOperatorAlgebra R τ α p)
    (x y : ChartTestValue G) (g : G) :
    evaluateParityOperator (t-u) x y g = evaluateParityOperator t x y g - evaluateParityOperator u x y g := by
  unfold evaluateParityOperator
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [coeff_sub,Finsupp.sub_apply,Prod.fst_sub,Prod.snd_sub,Submodule.coe_sub,Pi.sub_apply,
    sub_smul,← smul_sub]
  congr 1
  abel

private theorem actualProjectionPathDifference_start_test
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (hp : p*p=p) (i j : Fin 4) (x y : ChartTestValue G) (g : G) :
    evaluateParityOperator (actualProjectionPathDifference hc hs flatTime i j) x y g =
      flatEndpointFactor i j • evaluateSeries (R.connection flatParameter) α p remainderRaw x y g := by
  have hτ := projectionConnectionTime_flat flatTime (by norm_num [flatTime])
  let B := ProjectionOperatorAlgebra R flatParameter α p
  let instRing := projectionOperatorRing (hc flatParameter)
  let instAlg := projectionOperatorAlgebra (hc flatParameter)
  let r : B := parityCorner (ofSeries R flatParameter α p projectionRemainder)
  let zeroValue (t : Set.Icc (0:ℝ) 1) : A := by
    let inst := projectionOperatorRing (hc t)
    exact evaluateParityOperator ((projectionZero : Matrix (Fin 4) (Fin 4)
      (ProjectionOperatorAlgebra R t α p)) i j) x y g
  have hstart := actualProjectionPath_start_test hc hs hp i j x y g
  change evaluateParityOperator (actualProjectionPath hc hs flatTime i j) x y g = _ at hstart
  unfold actualProjectionPathDifference
  rw [Matrix.sub_apply,evaluateParityOperator_sub,hstart]
  change evaluateParityOperator (actualFlatProjection (hc flatParameter) i j) x y g -
    zeroValue (projectionConnectionTime flatTime) = _
  rw [congrArg zeroValue hτ]
  change evaluateParityOperator (projectionFlat r i j) x y g -
    evaluateParityOperator (projectionZero (A:=B) i j) x y g = _
  rw [← evaluateParityOperator_sub,← Matrix.sub_apply,projectionFlat_sub_zero,
    evaluateParityOperator_smul,evaluateParityOperator_corner]
  rfl

end FlatProjectionEvaluation

namespace ProjectionWeightedProduct

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]
    {d : Type} [Fintype d] [DecidableEq d]
    {p : Matrix d d (CutAlgebra α)} {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ}
    (K : KernelControl p κ₀ D H T ζ γ c s N n)
    {δ : ℝ} (hδ : 0<δ) [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)]
    (W : ProjectionWeightedProduct)
    (Rep : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hp : p*p=p)
    (hm : Summable (fun g => Real.exp (κ₀*‖g‖)*pointWeight p g))
    (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    (hsyn : ∀ u : W.EntryIndex, KernelSyntax D T s (W.entryTerm u).2.2.1)

local notation "S" => TransferMatrix α (RowSample G n hδ) d
local notation "κ" => (κ₀/12)
local notation "wt" => (RowIndex.weight (G:=G) κ ζ n (pathVariation dist))

include Rep hJ hJJ hpJ hp hm hball hsyn in
theorem sampledBlocks_flat :
    W.sampledBlocks K hδ flatTime = projectionFlat (A:=S)
      (RowSample.actualSampleRxy (n:=n) hδ wt (Moment.scalarPairing J) (projectionCoefficient p)) := by
  let R := K.rows.regular
  let hc := operator_test_mul p J hJ hJJ hpJ hp R
  let hs := operator_test_star p J hJ hJJ hpJ R
  let q := coefficientLift α d p
  have hq : q*q=q := by dsimp [q]; rw [← map_mul,hp]
  have hτ := projectionConnectionTime_flat flatTime (by norm_num [flatTime])
  have hw : ∀ i, 1≤wt i := pathWeight_ge_one κ ζ n (by linarith [K.moment]) K.degree
  have hdeg (i : RowSample G n hδ) (j : RowIndex G) (hj : j∈RowSample.cell i) :
      j.degree=(RowSample.point i).degree := by
    simp only [RowIndex.degree,RowIndex.monomial,Finset.card_map]
    rw [RowSample.label_eq hj,RowSample.label_eq (RowSample.point_mem i)]
  let a := RowSample.actualSampleRxy (n:=n) hδ wt (Moment.scalarPairing J) (projectionCoefficient p)
  have hd (i j : Fin 4) : W.sampledDifference K hδ flatTime i j = flatEndpointFactor i j • a := by
    let L := W.terms i j
    let g (k : Fin L.length) := L[k].1
    let t (k : Fin L.length) := L[k].2.1 flatTime
    let l (k : Fin L.length) := L[k].2.2.1
    have hAd (k : Fin L.length) : IsAdmissible (l k) := L[k].2.2.2
    have hNorm (k : Fin L.length) (m : ℕ) (b : IntegratedWord m) (hb : b∈l k m) : NormalWord b.word :=
      W.normal i j _ (List.getElem_mem _) m b hb
    have hSupport (k : Fin L.length) (b : Side) : HasSideSupport (l k) b 2 :=
      W.support i j _ (List.getElem_mem _) b
    have hsyntax (k : Fin L.length) : KernelSyntax D T s (l k) := hsyn ⟨i,j,k⟩
    have hB (k : Fin L.length) : absoluteSum (R.connection flatParameter) wt p K.rows.position (radius n) none (l k) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (K.absolute (hsyntax k) (hNorm k) flatParameter).1
    have htest (x y : ChartTestValue G) (g₀ : G) :
        ∑ k, t k • (rightParityOutput (g k) y • evaluateSeries (R.connection flatParameter) (wordAction α d)
          q (l k) (rightParityInput (g k) x) y g₀) =
          flatEndpointFactor i j • evaluateSeries (R.connection flatParameter) (wordAction α d)
            q remainderRaw x y g₀ := by
      have hsum : evaluateParityOperator (weightedSeriesSum R (projectionConnectionTime flatTime)
          (wordAction α d) q L flatTime) x y g₀ =
          ∑ k, t k • (rightParityOutput (g k) y • evaluateSeries (R.connection flatParameter)
            (wordAction α d) q (l k) (rightParityInput (g k) x) y g₀) := by
        unfold weightedSeriesSum
        rw [evaluateParityOperator_weightedSeries,← List.ofFn_getElem_eq_map,List.sum_ofFn]
        simp only [hτ,g,t,l]
        exact Finset.sum_congr rfl fun _ _ => rfl
      rw [← hsum,← Rep.entry R hc hs flatTime i j]
      exact actualProjectionPathDifference_start_test hc hs hq i j x y g₀
    have hE := flatSample_eq_of_tests hδ R p J hJJ hpJ hp K.rows.position (radius n) κ ζ K.moment.le
      (by linarith [K.moment] : κ≤κ₀) hm hw hball g t l hAd hNorm hSupport hB hdeg
        (flatEndpointFactor i j) htest
    simpa only [sampledDifference,Matrix.of_apply,sampleTermAt,hτ,g,t,l,a] using hE
  unfold sampledBlocks
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply,hd,← projectionFlat_sub_zero a,Matrix.sub_apply]
  abel

end ProjectionWeightedProduct

end Novikov.PathCalculus
