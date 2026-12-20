module

public import Novikov.AffineWordComposition
public import Novikov.WordCompositionSampling
public import Novikov.PairWordDensity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical VectorMeasure Matrix.Norms.Operator NNReal ENNReal

variable {G D : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  (C : ChartConnection G) (weight : RowIndex G → ℝ)
  (w z v u : SmoothedWord G) (i : RowIndex G × RowIndex G) (a : D)

def composedPairWordRow : VectorMeasure (RowIndex G × RowIndex G) D :=
  ∑ J : w.Monomial, ∑ K : u.Monomial,
    pairWordRow C weight v z (w.output J,u.output K)
      ((w.weightedRowCoefficient C weight i.1 J * u.weightedRowCoefficient C weight i.2 K) • a)

theorem composedPairWordRow_rect (S U : Set (RowIndex G)) (hS : MeasurableSet S) (hU : MeasurableSet U) :
    composedPairWordRow C weight w z v u i a (S ×ˢ U) =
      (w.composedWeightedRows C weight v i.1 S * u.composedWeightedRows C weight z i.2 U) • a := by
  unfold composedPairWordRow SmoothedWord.composedWeightedRows
  simp only [_root_.sum_apply,pairWordRow_rect _ _ _ _ _ _ _ _ hS hU,smul_apply,smul_eq_mul]
  rw [Finset.sum_mul,Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [smul_smul]
  congr 1
  ring

variable [Countable G]

theorem pairWordRow_Integrable (f : RowIndex G × RowIndex G → ℝ)
    : (pairWordRow C weight w z i a).Integrable f := by
  classical
  unfold pairWordRow
  apply VectorMeasure.Integrable.finsetSum_vectorMeasure
  intro p _
  rw [VectorMeasure.Integrable,variation_dirac]
  exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)

variable [CompleteSpace D]

theorem composedPairWordRow_test (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (F H : TestForm G) (hw : w.valid) (hz : z.valid) (hv : v.valid) (hu : u.valid) :
    (∫ᵛ x, x.1.eval F.charts * x.2.eval H.charts ∂•(composedPairWordRow (R.connection τ) (fun _ => 1) w z v u i a)) =
      (i.1.eval (w.operator (R.connection τ) (v.operator (R.connection τ) F.charts)) *
      i.2.eval (u.operator (R.connection τ) (z.operator (R.connection τ) H.charts))) • a := by
  let C := R.connection τ
  let f (x : RowIndex G × RowIndex G) := x.1.eval F.charts * x.2.eval H.charts
  let μ (J : w.Monomial) (K : u.Monomial) := pairWordRow C (fun _=>1) v z (w.output J,u.output K)
    ((w.weightedRowCoefficient C (fun _=>1) i.1 J*u.weightedRowCoefficient C (fun _=>1) i.2 K) • a)
  have hμ (J : w.Monomial) (K : u.Monomial) : (μ J K).Integrable f :=
    pairWordRow_Integrable C _ _ _ _ _ f
  have hμ' (J : w.Monomial) : (∑ K : u.Monomial, μ J K).Integrable f :=
    VectorMeasure.Integrable.finsetSum_vectorMeasure fun K _ => hμ J K
  change (∫ᵛ x, f x ∂•(∑ J, ∑ K, μ J K)) = _
  rw [integral_finsetSum_vectorMeasure (fun J _ => hμ' J)]
  simp_rw [integral_finsetSum_vectorMeasure (fun K _ => hμ _ K)]
  rw [w.evaluateAffine C _ _ ((AffineRegular.testForm F).smoothedWord R τ v) hw,
    u.evaluateAffine C _ _ ((AffineRegular.testForm H).smoothedWord R τ z) hu,
    Finset.sum_mul,Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.mul_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [show (∫ᵛ x, f x ∂•(μ J K)) = _ from pairWordRow_test C v z (w.output J,u.output K) _ F H hv hz,
    smul_smul]
  simp only [SmoothedWord.weightedRowCoefficient,mul_one,div_one]
  congr 1
  ring

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Sampling Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

variable {G D : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (w z v u : SmoothedWord G) (i : RowIndex G × RowIndex G) (a : D)

theorem sample_composedPairWord_measure {ι : Type*} [Fintype ι]
    (cells : ι → Set (RowIndex G)) (points : ι → RowIndex G) (hC : ∀ j, MeasurableSet (cells j)) :
    pairedTensor (cellSample cells points (w.composedWeightedRows C weight v))
      (cellSample cells points (u.composedWeightedRows C weight z)) a =
    Matrix.of (fun x y : ι×ι => composedPairWordRow C weight w z v u (points x.1,points y.2) a (cells y.1 ×ˢ cells x.2)) := by
  apply Matrix.ext
  intro x y
  rw [Matrix.of_apply,composedPairWordRow_rect C weight w z v u _ a _ _ (hC _) (hC _)]
  rfl

variable [Countable G]

theorem composedPairWordRow_variation_le :
    (composedPairWordRow C weight w z v u i a).variation univ ≤
      (w.weightedRows C weight i.1).variation univ * (u.weightedRows C weight i.2).variation univ *
        v.rowNorm C weight (fun _ => True) * z.rowNorm C weight (fun _ => True) * ‖a‖ₑ := by
  let μ (p : w.Monomial × u.Monomial) := pairWordRow C weight v z (w.output p.1,u.output p.2)
    ((w.weightedRowCoefficient C weight i.1 p.1 * u.weightedRowCoefficient C weight i.2 p.2) • a)
  change (∑ J : w.Monomial, ∑ K : u.Monomial, μ (J,K)).variation univ ≤ _
  rw [← Fintype.sum_prod_type]
  refine ((variation_finsetSum_le Finset.univ μ) univ).trans ?_
  rw [Measure.finsetSum_apply _ _ univ]
  simp only [μ,pairWordRow_variation,enorm_smul,enorm_mul]
  rw [Fintype.sum_prod_type,w.weightedRows_mass_eq C weight i.1,u.weightedRows_mass_eq C weight i.2,
    Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun K _ => ?_
  have hv : (v.weightedRows C weight (w.output J)).variation univ ≤ v.rowNorm C weight (fun _=>True) :=
    le_iSup₂_of_le (w.output J) trivial le_rfl
  have hz : (z.weightedRows C weight (u.output K)).variation univ ≤ z.rowNorm C weight (fun _=>True) :=
    le_iSup₂_of_le (u.output K) trivial le_rfl
  calc
    _ ≤ v.rowNorm C weight (fun _=>True) * z.rowNorm C weight (fun _=>True) *
      ((‖w.weightedRowCoefficient C weight i.1 J‖ₑ * ‖u.weightedRowCoefficient C weight i.2 K‖ₑ) * ‖a‖ₑ) := by gcongr
    _ = _ := by ac_rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Sampling Set MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical ENNReal

variable {G D : Type*} [Group G] [Countable G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

theorem composedPairWordRow_removeWeight (C : ChartConnection G) (weight : RowIndex G→ℝ)
    (hw : ∀ i, 0<weight i) (w z v u : SmoothedWord G) (i : RowIndex G×RowIndex G) (a : D) :
    differentialMeasure (composedPairWordRow C weight w z v u i a) (inversePairWeight weight i) =
      composedPairWordRow C (fun _=>1) w z v u i a := by
  let J := (w.Monomial×u.Monomial)×(v.Monomial×z.Monomial)
  let out (p : J) := (v.output p.2.1,z.output p.2.2)
  let coeff (weight : RowIndex G→ℝ) (p : J) : D :=
    (v.weightedRowCoefficient C weight (w.output p.1.1) p.2.1 * z.weightedRowCoefficient C weight (u.output p.1.2) p.2.2) •
      ((w.weightedRowCoefficient C weight i.1 p.1.1 * u.weightedRowCoefficient C weight i.2 p.1.2) • a)
  have he (weight : RowIndex G→ℝ) : composedPairWordRow C weight w z v u i a =
      ∑ p : J, VectorMeasure.dirac (out p) (coeff weight p) := by
    unfold composedPairWordRow pairWordRow
    simp only [J,Fintype.sum_prod_type,out,coeff]
  rw [he weight,he (fun _=>1),differentialMeasure_atomic]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  simp only [coeff,smul_smul]
  congr 1
  unfold inversePairWeight out SmoothedWord.weightedRowCoefficient
  dsimp
  simp only [mul_one,div_one]
  field_simp [ne_of_gt (hw i.1),ne_of_gt (hw i.2),ne_of_gt (hw (w.output p.1.1)),ne_of_gt (hw (u.output p.1.2)),
    ne_of_gt (hw (v.output p.2.1)),ne_of_gt (hw (z.output p.2.2))]

end Novikov.PathCalculus
