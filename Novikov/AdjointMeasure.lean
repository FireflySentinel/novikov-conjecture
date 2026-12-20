module

public import Novikov.PairWordDensity
public import Novikov.PathSampleAdjoint
public import Novikov.PathTestParity

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory MeasureTheory.VectorMeasure Filter
open scoped VectorMeasure ENNReal Topology

variable {X D : Type*} [MeasurableSpace X] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (L : D →L[ℝ] D) (μ : VectorMeasure X D)

omit [CompleteSpace D] in
theorem variation_mapRangeL_le : (VectorMeasure.mapRangeL L μ).variation ≤ ‖L‖ₑ • μ.variation := by
  apply variation_le_of_forall_enorm_le
  intro E hE
  change ‖L (μ E)‖ₑ ≤ (‖L‖ₑ • μ.variation) E
  calc
    _ ≤ ‖L‖ₑ * ‖μ E‖ₑ := L.le_opENorm _
    _ ≤ _ := by rw [Measure.smul_apply,smul_eq_mul]; gcongr; exact enorm_measure_le_variation _ _

omit [CompleteSpace D] in
theorem finite_mapRangeL [IsFiniteMeasure μ.variation] : IsFiniteMeasure (VectorMeasure.mapRangeL L μ).variation :=
  ⟨((variation_mapRangeL_le L μ) univ).trans_lt (by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _))⟩

theorem integral_mapRangeL_simple [IsFiniteMeasure μ.variation] (f : SimpleFunc X ℝ) :
    (∫ᵛ x, f x ∂•VectorMeasure.mapRangeL L μ) = L (∫ᵛ x, f x ∂•μ) := by
  let : IsFiniteMeasure (VectorMeasure.mapRangeL L μ).variation := finite_mapRangeL L μ
  induction f using SimpleFunc.induction with
  | @const c E hE =>
    have he : (fun x => SimpleFunc.piecewise E hE (SimpleFunc.const X c) (SimpleFunc.const X 0) x) = E.indicator (fun _ => c) := by
      funext x
      by_cases h : x∈E <;> simp [SimpleFunc.piecewise_apply,h,Set.indicator]
    rw [he,VectorMeasure.integral_indicator_const _ hE,VectorMeasure.integral_indicator_const _ hE]
    exact (map_smul L c (μ E)).symm
  | @add f g hd hf hg =>
    simp only [SimpleFunc.add_apply]
    rw [VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure, hf, hg,
      VectorMeasure.integral_fun_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure,_root_.map_add]

theorem integral_mapRangeL_bounded [IsFiniteMeasure μ.variation] (f : X→ℝ)
    (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀ x, ‖f x‖≤B) :
    (∫ᵛ x, f x ∂•VectorMeasure.mapRangeL L μ) = L (∫ᵛ x, f x ∂•μ) := by
  let μ' := VectorMeasure.mapRangeL L μ
  let : IsFiniteMeasure μ'.variation := finite_mapRangeL L μ
  let F := SimpleFunc.approxOn f hf (Icc (-B) B) 0 ⟨by linarith,hB⟩
  have hF (n : ℕ) (x : X) : ‖F n x‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_le]
    exact SimpleFunc.approxOn_mem (s:=Icc (-B) B) hf ⟨by linarith,hB⟩ n x
  have ht (x : X) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf (s:=Icc (-B) B) (y₀:=0) ⟨by linarith,hB⟩
      (subset_closure (abs_le.mp (by simpa only [Real.norm_eq_abs] using hb x)))
  have hlim (ν : VectorMeasure X D) [IsFiniteMeasure ν.variation] :
      Tendsto (fun n => ∫ᵛ x, F n x ∂•ν) atTop (𝓝 (∫ᵛ x, f x ∂•ν)) :=
    VectorMeasure.tendsto_integral_of_dominated_convergence (fun _=>B) (fun n=>(F n).measurable.aestronglyMeasurable)
      (integrable_const _) (fun n=> ae_of_all _ (hF n)) (ae_of_all _ ht)
  exact tendsto_nhds_unique (hlim μ') (((L.continuous.tendsto _).comp (hlim μ)).congr fun n => (integral_mapRangeL_simple L μ (F n)).symm)

end Novikov.Sampling

namespace Novikov.PathCalculus

open Set Sampling MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical VectorMeasure ENNReal

variable {G : Type*} [Group G]

@[simp] theorem paritySign_natCast (n : ℕ) : paritySign (n : ZMod 2) = (-1:ℝ)^n := by
  induction n with
  | zero => simp [paritySign]
  | succ n h => rw [Nat.cast_succ,← paritySign_mul,h,pow_succ]; simp [paritySign]

local instance rowParityMeasurableSpace : MeasurableSpace (ZMod 2) := ⊤
local instance rowParityMeasurableSingleton : MeasurableSingletonClass (ZMod 2) := ⟨fun _ => trivial⟩

omit [Group G] in
theorem RowIndex.degree_measurable : Measurable (RowIndex.degree : RowIndex G → ZMod 2) := by
  intro E _
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro l
  change MeasurableSet {v : OpenCuts l.1 | ((l.2.2.map (axisIndex l.1)).card : ZMod 2) ∈ E}
  exact MeasurableSet.const _

def rowAdjointSign (i z : RowIndex G × RowIndex G) : ℝ :=
  paritySign (i.1.degree*z.2.degree + z.1.degree*i.2.degree)

omit [Group G] in
theorem rowAdjointSign_measurable (i : RowIndex G × RowIndex G) : Measurable (rowAdjointSign i) := by
  let F := fun z : ZMod 2×ZMod 2 => paritySign (i.1.degree*z.2 + z.1*i.2.degree)
  exact (measurable_of_countable F).comp ((RowIndex.degree_measurable.comp measurable_fst).prodMk
    (RowIndex.degree_measurable.comp measurable_snd))

omit [Group G] in
theorem rowAdjointSign_norm (i z : RowIndex G × RowIndex G) : ‖rowAdjointSign i z‖ = 1 := by
  unfold rowAdjointSign paritySign
  split <;> norm_num

def TestForm.parityPower (k : ZMod 2) (F : TestForm G) : TestForm G := if k=0 then F else F.parity

theorem RowIndex.eval_parityPower (i : RowIndex G) (k : ZMod 2) (F : TestForm G) :
    i.eval (F.parityPower k).charts = paritySign (k*i.degree) * i.eval F.charts := by
  rcases zmod2_cases k with h|h
  · simp [TestForm.parityPower,h,paritySign]
  · simp only [TestForm.parityPower,h,show (1:ZMod 2)≠0 by decide,ite_false,one_mul,
      TestForm.parity,parityOperator_def,RowIndex.eval,Gr.bar_apply,RowIndex.degree,paritySign_natCast,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

local notation "X" => (RowIndex G × RowIndex G)

def adjointPairMeasure (L : D →L[ℝ] D) (μ : VectorMeasure X D) (i : X) : VectorMeasure X D :=
  VectorMeasure.mapRangeL L (differentialMeasure (μ.map Prod.swap) (rowAdjointSign i))

omit [Group G] in
theorem adjointPairMeasure_finite (L : D →L[ℝ] D) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation] (i : X) :
    IsFiniteMeasure (adjointPairMeasure L μ i).variation := by
  have hi : (μ.map Prod.swap).Integrable (rowAdjointSign i) := Integrable.of_bound
    (rowAdjointSign_measurable i).aestronglyMeasurable 1 (ae_of_all _ fun z => (rowAdjointSign_norm i z).le)
  let : IsFiniteMeasure (differentialMeasure (μ.map Prod.swap) (rowAdjointSign i)).variation := differentialMeasure_finite _ _ hi
  exact finite_mapRangeL _ _

omit [Group G] in
theorem adjointPairMeasure_integral (L : D →L[ℝ] D) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (i : X) (f : X→ℝ) (hf : Measurable f) (B : ℝ) (hB : 0≤B) (hb : ∀ x, ‖f x‖≤B) :
    (∫ᵛ z, f z ∂•(adjointPairMeasure L μ i)) = L (∫ᵛ z, f z.swap * rowAdjointSign i z.swap ∂•μ) := by
  let ν := μ.map Prod.swap
  let : IsFiniteMeasure ν.variation := by unfold ν; infer_instance
  have hi : ν.Integrable (rowAdjointSign i) := Integrable.of_bound
    (rowAdjointSign_measurable i).aestronglyMeasurable 1 (ae_of_all _ fun z => (rowAdjointSign_norm i z).le)
  let : IsFiniteMeasure (differentialMeasure ν (rowAdjointSign i)).variation := differentialMeasure_finite _ _ hi
  change (∫ᵛ z, f z ∂•VectorMeasure.mapRangeL L (differentialMeasure ν (rowAdjointSign i))) = _
  rw [integral_mapRangeL_bounded L _ f hf B hB hb,integral_density_bounded ν _ hi f hf B hB hb]
  congr 1
  exact VectorMeasure.integral_map_equiv (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (MeasurableEquiv.prodComm : X ≃ᵐ X) (fun z => f z * rowAdjointSign i z)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Set Sampling MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical VectorMeasure ENNReal

variable {G D : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

local notation "X" => (RowIndex G × RowIndex G)

theorem adjointPairMeasure_inverse_test (L : D →L[ℝ] D) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (w : RowIndex G→ℝ) (hw : Measurable w) (hw₁ : ∀ j, 1≤w j)
    (i : X) (F H : TestForm G) (hf : Measurable (fun z : X => z.1.eval F.charts*z.2.eval H.charts))
    (B : ℝ) (hB : 0≤B) (hb : ∀ z : X, ‖z.1.eval F.charts*z.2.eval H.charts‖≤B) :
    (∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•(differentialMeasure (adjointPairMeasure L μ i) (inversePairWeight w i))) =
      L (∫ᵛ z, z.1.eval (H.parityPower i.1.degree).charts*z.2.eval (F.parityPower i.2.degree).charts
        ∂•(differentialMeasure μ (inversePairWeight w i.swap))) := by
  let ν := adjointPairMeasure L μ i
  let : IsFiniteMeasure ν.variation := adjointPairMeasure_finite L μ i
  let f := fun z : X => z.1.eval F.charts*z.2.eval H.charts
  let g := fun z : X => z.1.eval (H.parityPower i.1.degree).charts*z.2.eval (F.parityPower i.2.degree).charts
  let η := inversePairWeight w i
  let η' := inversePairWeight w i.swap
  let M := w i.1*w i.2
  have hη : Measurable η := inversePairWeight_measurable w hw i
  have hη' : Measurable η' := inversePairWeight_measurable w hw i.swap
  have hn : 0≤M := mul_nonneg (zero_le_one.trans (hw₁ _)) (zero_le_one.trans (hw₁ _))
  have ht (z : X) : η z.swap = η' z := by unfold η η' inversePairWeight; simp [mul_comm]
  have hi : ν.Integrable η := Integrable.of_bound hη.aestronglyMeasurable M (ae_of_all _ (inversePairWeight_bound w hw₁ i))
  have hi' : μ.Integrable η' := Integrable.of_bound hη'.aestronglyMeasurable _ (ae_of_all _ (inversePairWeight_bound w hw₁ i.swap))
  have he (z : X) : f z.swap * rowAdjointSign i z.swap = g z := by
    dsimp only [f,g,rowAdjointSign,Prod.swap]
    rw [RowIndex.eval_parityPower,RowIndex.eval_parityPower,← paritySign_mul,mul_comm z.2.degree i.2.degree]
    ring
  have hg' : Measurable (fun z : X => f z.swap * rowAdjointSign i z.swap) :=
    (hf.comp measurable_swap).mul ((rowAdjointSign_measurable i).comp measurable_swap)
  have hg : Measurable g := by simpa only [he] using hg'
  have hgb (z : X) : ‖g z‖≤B := by
    rw [← he,norm_mul,rowAdjointSign_norm,mul_one]
    exact hb _
  have hfb (z : X) : ‖f z*η z‖≤B*M := by
    rw [norm_mul]
    exact mul_le_mul (hb z) (inversePairWeight_bound w hw₁ i z) (norm_nonneg _) hB
  change (∫ᵛ z, f z ∂•(differentialMeasure ν η)) = L (∫ᵛ z, g z ∂•(differentialMeasure μ η'))
  rw [integral_density_bounded ν η hi f hf B hB hb,integral_density_bounded μ η' hi' g hg B hB hgb]
  rw [adjointPairMeasure_integral L μ i (fun z => f z*η z) (hf.mul hη) (B*M) (mul_nonneg hB hn) hfb]
  congr 1
  apply VectorMeasure.integral_congr_ae
  exact ae_of_all _ fun z => by
    change f z.swap * η z.swap * rowAdjointSign i z.swap = g z * η' z
    rw [ht,← he]
    ring

omit [Group G] in
theorem adjointPairMeasure_rectangle (L : D →L[ℝ] D) (μ : VectorMeasure X D) [IsFiniteMeasure μ.variation]
    (i : X) (E F : Set (RowIndex G)) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (x y : RowIndex G) (he : ∀ u∈E, (RowIndex.degree u)=x.degree) (hf : ∀ v∈F, (RowIndex.degree v)=y.degree) :
    adjointPairMeasure L μ i (E ×ˢ F) = rowAdjointSign i (x,y) • L (μ (F ×ˢ E)) := by
  let ν := adjointPairMeasure L μ i
  let : IsFiniteMeasure ν.variation := adjointPairMeasure_finite L μ i
  let f := (E ×ˢ F).indicator (fun _ : X => (1:ℝ))
  have hm : Measurable f := measurable_const.indicator (hE.prod hF)
  have hb (z : X) : ‖f z‖≤1 := by
    by_cases hz : z∈E×ˢF <;> simp [f,hz]
  have heq (z : X) : f z.swap * rowAdjointSign i z.swap = (F ×ˢ E).indicator (fun _ => rowAdjointSign i (x,y)) z := by
    by_cases hz : z∈F×ˢE
    · have hz' : z.swap ∈ E×ˢF := ⟨hz.2,hz.1⟩
      simp only [f,indicator_of_mem hz',indicator_of_mem hz,one_mul]
      dsimp only [rowAdjointSign,Prod.swap]
      rw [he z.2 hz.2,hf z.1 hz.1]
    · have hz' : z.swap ∉ E×ˢF := fun h => hz ⟨h.2,h.1⟩
      simp [f,indicator_of_notMem hz,indicator_of_notMem hz']
  have ht := adjointPairMeasure_integral L μ i f hm 1 zero_le_one hb
  change (∫ᵛ z, f z ∂•ν) = _ at ht
  simp_rw [heq] at ht
  rw [VectorMeasure.integral_indicator_const _ (hF.prod hE)] at ht
  have hu : (∫ᵛ z, f z ∂•ν) = ν (E×ˢF) := by
    unfold f
    rw [VectorMeasure.integral_indicator_const _ (hE.prod hF)]
    change (1:ℝ) • ν (E×ˢF) = ν (E×ˢF)
    exact one_smul ℝ _
  change (∫ᵛ z, f z ∂•ν) = L (rowAdjointSign i (x,y) • μ (F×ˢE)) at ht
  rw [← hu,ht,_root_.map_smul]

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Set Sampling Cut MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical VectorMeasure ENNReal Matrix.Norms.Operator

variable {G D : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

local notation "X" => (RowIndex G × RowIndex G)

variable [Countable G]

theorem adjointPairMeasure_eq_of_tests (L : D→L[ℝ] D) (μ ν : VectorMeasure X D)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (w : RowIndex G→ℝ) (hw : Measurable w) (hw₁ : ∀ j, 1≤w j) (i : X)
    (he : ∀ (F H : TestForm G), Measurable (fun z : X => z.1.eval F.charts*z.2.eval H.charts) →
      ∀ B : ℝ, 0≤B → (∀ z : X, ‖z.1.eval F.charts*z.2.eval H.charts‖≤B) →
      (∫ᵛ z, z.1.eval F.charts*z.2.eval H.charts ∂•(differentialMeasure ν (inversePairWeight w i))) =
        L (∫ᵛ z, z.1.eval (H.parityPower i.1.degree).charts*z.2.eval (F.parityPower i.2.degree).charts
          ∂•(differentialMeasure μ (inversePairWeight w i.swap)))) :
    adjointPairMeasure L μ i = ν := by
  let : IsFiniteMeasure (adjointPairMeasure L μ i).variation := adjointPairMeasure_finite L μ i
  apply separation_inverse_weighted _ _ w hw hw₁ i
  intro F H hf ⟨B,hB⟩
  rw [adjointPairMeasure_inverse_test L μ w hw hw₁ i F H hf B ((norm_nonneg _).trans (hB i)) hB]
  exact (he F H hf B ((norm_nonneg _).trans (hB i)) hB).symm

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Set Sampling Cut MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical VectorMeasure ENNReal Matrix.Norms.Operator

variable {G D : Type*} [Group G] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [StarRing D] [StarModule ℝ D] [ContinuousStar D]

local notation "X" => (RowIndex G × RowIndex G)

def coefficientAdjointCLM (J : D) : D→L[ℝ] D where
  toFun a := J*star a*J
  map_add' a b := by simp [star_add,mul_add,add_mul]
  map_smul' c a := by simp [star_smul,star_trivial]
  cont := (continuous_const.mul continuous_star).mul continuous_const

variable {ι : Type*} (cells : ι→Set (RowIndex G)) (pt : ι→RowIndex G)

def samplePairMeasure (μ : X→VectorMeasure X D) : Matrix (ι×ι) (ι×ι) D :=
  Matrix.of fun a b => μ (pt a.1,pt b.2) (cells b.1 ×ˢ cells a.2)

variable [Fintype ι] [DecidableEq ι]

omit [Group G] in
theorem samplePairMeasure_adjoint (J : D) (μ : X→VectorMeasure X D)
    (hμ : ∀ i, IsFiniteMeasure (μ i).variation) (hc : ∀ j, MeasurableSet (cells j))
    (hdeg : ∀ j x, x∈cells j → (RowIndex.degree x)=(pt j).degree) :
    Cut.pair (fun j=>(pt j).degree) J * star (samplePairMeasure cells pt μ) * Cut.pair (fun j=>(pt j).degree) J =
      samplePairMeasure cells pt (fun i => adjointPairMeasure (coefficientAdjointCLM J) (μ i.swap) i) := by
  apply Matrix.ext
  intro a b
  rw [Cut.mul_pair_apply,Cut.pair_mul_apply]
  let i := (pt a.1,pt b.2)
  let : IsFiniteMeasure (μ i.swap).variation := hμ i.swap
  change Cut.signed (fun j=>(pt j).degree) a J * star (μ i.swap (cells a.2 ×ˢ cells b.1)) * Cut.signed (fun j=>(pt j).degree) b J =
    adjointPairMeasure (coefficientAdjointCLM J) (μ i.swap) i (cells b.1 ×ˢ cells a.2)
  rw [adjointPairMeasure_rectangle (coefficientAdjointCLM J) (μ i.swap) i _ _ (hc b.1) (hc a.2) (pt b.1) (pt a.2)
    (hdeg b.1) (hdeg a.2),signed_eq_smul,signed_eq_smul]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,paritySign_mul]
  rw [add_comm]
  rfl

end Novikov.PathCalculus
