module

public import Novikov.SampleAdjointActual
public import Novikov.SampleParityMatrix

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Sampling MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical VectorMeasure ENNReal

variable {G D : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

local notation "X" => (RowIndex G × RowIndex G)
local notation "χ" => pairParitySign (RowIndex.degree (G:=G))

omit [Group G] in
theorem rowPairParity_measurable (g : ParityIndex) : Measurable (χ g : X → ℝ) := by
  let f := fun z : ZMod 2 × ZMod 2 => paritySign (g.toAdd.1*z.1 + g.toAdd.2*z.2)
  exact (measurable_of_countable f).comp ((RowIndex.degree_measurable.comp measurable_fst).prodMk
    (RowIndex.degree_measurable.comp measurable_snd))

def parityPairMeasure (g : ParityIndex) (i : X) (μ : VectorMeasure X D) : VectorMeasure X D :=
  differentialMeasure μ (fun z => χ g i * χ g z)

omit [Group G] in
theorem parityPairMeasure_finite (g : ParityIndex) (i : X) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation] :
    IsFiniteMeasure (parityPairMeasure g i μ).variation := by
  apply differentialMeasure_finite
  refine Integrable.of_bound (measurable_const.mul (rowPairParity_measurable g)).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun z => by rw [norm_mul,pairParitySign_norm,pairParitySign_norm,one_mul]

theorem parityPairTest_apply (g : ParityIndex) (F H : TestForm G) (z : X) :
    z.1.eval (F.parityPower g.toAdd.1).charts * z.2.eval (H.parityPower g.toAdd.2).charts =
      χ g z * (z.1.eval F.charts * z.2.eval H.charts) := by
  rw [RowIndex.eval_parityPower,RowIndex.eval_parityPower,pairParitySign,← paritySign_mul]
  ring

theorem parityPairTest (g : ParityIndex) (F H : TestForm G)
    (hf : Measurable (fun z : X => z.1.eval F.charts*z.2.eval H.charts))
    (B : ℝ) (hB : ∀ z : X, ‖z.1.eval F.charts*z.2.eval H.charts‖ ≤ B) :
    (Measurable (fun z : X => z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval (H.parityPower g.toAdd.2).charts)) ∧
    (∀ z : X, ‖z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval (H.parityPower g.toAdd.2).charts‖ ≤ B) := by
  simp_rw [parityPairTest_apply]
  exact ⟨(rowPairParity_measurable g).mul hf,fun z => by rw [norm_mul,pairParitySign_norm,one_mul]; exact hB z⟩

omit [Group G] in
theorem parityPairMeasure_integral (g : ParityIndex) (i : X) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀ z, ‖f z‖≤B) :
    (∫ᵛ z, f z ∂•(parityPairMeasure g i μ)) = χ g i • (∫ᵛ z, χ g z * f z ∂•μ) := by
  let η := fun z : X => χ g i * χ g z
  have hi : μ.Integrable η := Integrable.of_bound
    (measurable_const.mul (rowPairParity_measurable g)).aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [norm_mul,pairParitySign_norm,pairParitySign_norm,one_mul])
  change (∫ᵛ z, f z ∂•(differentialMeasure μ η)) = _
  rw [integral_density_bounded μ η hi f hf B hB hb,← VectorMeasure.integral_fun_smul]
  apply VectorMeasure.integral_congr_ae
  exact ae_of_all _ fun z => by dsimp only [η,smul_eq_mul]; ring

theorem parityPairMeasure_inverse_test (g : ParityIndex) (i : X) (μ : VectorMeasure X D)
    [IsFiniteMeasure μ.variation] (w : RowIndex G → ℝ) (hw : Measurable w) (hw₁ : ∀ j, 1≤w j)
    (F H : TestForm G) (hf : Measurable (fun z : X => z.1.eval F.charts*z.2.eval H.charts))
    (B : ℝ) (hB : 0≤B) (hb : ∀ z : X, ‖z.1.eval F.charts*z.2.eval H.charts‖≤B) :
    (∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•(differentialMeasure (parityPairMeasure g i μ) (inversePairWeight w i))) =
      χ g i • (∫ᵛ z, z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval (H.parityPower g.toAdd.2).charts
        ∂•(differentialMeasure μ (inversePairWeight w i))) := by
  let ν := parityPairMeasure g i μ
  let : IsFiniteMeasure ν.variation := parityPairMeasure_finite g i μ
  let f := fun z : X => z.1.eval F.charts*z.2.eval H.charts
  let t := fun z : X => z.1.eval (F.parityPower g.toAdd.1).charts*z.2.eval (H.parityPower g.toAdd.2).charts
  let η := inversePairWeight w i
  let M := w i.1*w i.2
  have hη : Measurable η := inversePairWeight_measurable w hw i
  have hn : 0≤M := mul_nonneg (zero_le_one.trans (hw₁ _)) (zero_le_one.trans (hw₁ _))
  have hi : ν.Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ (inversePairWeight_bound w hw₁ i))
  have hj : μ.Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ (inversePairWeight_bound w hw₁ i))
  obtain ⟨ht,htb⟩ := parityPairTest g F H hf B hb
  have hfb (z : X) : ‖f z*η z‖≤B*M := by
    rw [norm_mul]
    exact mul_le_mul (hb z) (inversePairWeight_bound w hw₁ i z) (norm_nonneg _) hB
  change (∫ᵛ z, f z ∂•(differentialMeasure ν η)) = χ g i • (∫ᵛ z, t z ∂•(differentialMeasure μ η))
  rw [integral_density_bounded ν η hi f hf B hB hb,integral_density_bounded μ η hj t ht B hB htb,
    parityPairMeasure_integral g i μ (fun z => f z*η z) (hf.mul hη) (B*M) (mul_nonneg hB hn) hfb]
  congr 1
  apply VectorMeasure.integral_congr_ae
  exact ae_of_all _ fun z => by
    change χ g z * (f z * η z) = t z * η z
    rw [show t z = χ g z * f z from parityPairTest_apply g F H z]
    exact (mul_assoc _ _ _).symm

omit [Group G] in
theorem parityPairMeasure_rectangle (g : ParityIndex) (i : X) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (E F : Set (RowIndex G)) (hE : MeasurableSet E) (hF : MeasurableSet F) (a b : RowIndex G)
    (he : ∀ z∈E, RowIndex.degree z=a.degree) (hf : ∀ z∈F, RowIndex.degree z=b.degree) :
    parityPairMeasure g i μ (E×ˢF) = (χ g i * χ g (a,b)) • μ (E×ˢF) := by
  let η := fun z : X => χ g i * χ g z
  have hi : μ.Integrable η := Integrable.of_bound
    (measurable_const.mul (rowPairParity_measurable g)).aestronglyMeasurable 1
    (ae_of_all _ fun z => by rw [norm_mul,pairParitySign_norm,pairParitySign_norm,one_mul])
  change differentialMeasure μ η (E×ˢF) = _
  rw [differentialMeasure,VectorMeasure.withDensity_apply hi,← VectorMeasure.integral_indicator (hE.prod hF)]
  have heq (z : X) : (E×ˢF).indicator η z = (E×ˢF).indicator (fun _ : X => χ g i * χ g (a,b)) z := by
    by_cases hz : z∈E×ˢF
    · simp only [indicator_of_mem hz,η,pairParitySign,he _ hz.1,hf _ hz.2]
    · simp only [indicator_of_notMem hz]
  simp_rw [heq]
  rw [VectorMeasure.integral_indicator_const _ (hE.prod hF)]
  rfl

end Novikov.PathCalculus
