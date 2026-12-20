module

public import Novikov.Curvature.BetaBound
public import Novikov.Curvature.LayerRepresentation

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace Novikov

noncomputable section

theorem integrable_bounded_support {A : Type*} [MeasurableSpace A] (μ : Measure A) (f : A → ℝ)
    (hf : AEStronglyMeasurable f μ) {S : Set A} (hS : MeasurableSet S) (hSμ : μ S ≠ ∞)
    (C : ℝ) (_hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) (hs : ∀ x ∉ S, f x = 0) : Integrable f μ := by
  have hi : Integrable (S.indicator (fun _ => C)) μ :=
    (integrable_indicator_iff hS).2 (integrableOn_const hSμ)
  refine hi.mono' hf (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]; exact hb x
  · rw [hs x hx, abs_zero, indicator_of_notMem hx]

variable {G : Type*} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

def cutKernelMeasure : Measure (ℝ × G) := volume.prod Measure.count

instance : SFinite (cutKernelMeasure (G := G)) := by
  unfold cutKernelMeasure
  infer_instance

def cutWeightedKernel (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w : ℝ → G → ℝ)
    (z : (ℝ × G) × (ℝ × G)) : ℝ := curvatureWeightedKernel K M w z.1.1 z.2.1 z.1.2 z.2.2

theorem cutWeightedKernel_measurable (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w : ℝ → G → ℝ)
    (hK : Measurable (Function.uncurry K)) (hw : ∀ g, Measurable (fun t => w t g)) :
    Measurable (cutWeightedKernel K M w) := by
  have hW : Measurable (fun z : ℝ × G => w z.1 z.2) := measurable_from_prod_countable_left hw
  have hM : Measurable (Function.uncurry M) := measurable_of_countable _
  have hK' : Measurable (fun z : (ℝ × G) × (ℝ × G) => K z.1.1 z.2.1) := hK.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have hM' : Measurable (fun z : (ℝ × G) × (ℝ × G) => M z.1.2 z.2.2) := hM.comp (measurable_fst.snd.prodMk measurable_snd.snd)
  exact (((hK'.mul hM').mul (Real.continuous_sqrt.measurable.comp (hW.comp measurable_fst))).mul
    (Real.continuous_sqrt.measurable.comp (hW.comp measurable_snd)))

omit [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem cutWeightedKernel_sq_bound (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w : ℝ → G → ℝ)
    (hw : ∀ t g, 0 ≤ w t g) (hM : ∀ g h, |M g h| ≤ 1) {C W : ℝ}
    (hC : 0 ≤ C) (hW : 0 ≤ W) (hwm : ∀ t, ∑ g, w t g ≤ W) (hKb : ∀ t u, |K t u| ≤ C)
    (z : (ℝ × G) × (ℝ × G)) : (cutWeightedKernel K M w z)^2 ≤ C^2*W^2 := by
  unfold cutWeightedKernel curvatureWeightedKernel
  simp_rw [mul_pow, Real.sq_sqrt (hw _ _)]
  have hws (t : ℝ) (g : G) : w t g ≤ W := (Finset.single_le_sum (fun i _ => hw t i) (Finset.mem_univ g)).trans (hwm t)
  have h1 : (K z.1.1 z.2.1)^2 ≤ C^2 := sq_le_sq.mpr (by rw [abs_of_nonneg hC]; exact hKb _ _)
  have h2 : (M z.1.2 z.2.2)^2 ≤ 1 := by
    rw [show (1:ℝ) = (1:ℝ)^2 by norm_num, sq_le_sq, abs_one]
    exact hM _ _
  have h3 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  rw [mul_one] at h3
  calc K z.1.1 z.2.1 ^ 2 * M z.1.2 z.2.2 ^ 2 * w z.1.1 z.1.2 * w z.2.1 z.2.2
      ≤ C^2*W*W := mul_le_mul (mul_le_mul h3 (hws _ _) (hw _ _) (sq_nonneg _)) (hws _ _) (hw _ _) (by positivity)
    _ = _ := by ring

theorem cutWeightedKernel_memLp (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w : ℝ → G → ℝ)
    (hw : ∀ t g, 0 ≤ w t g) (hM : ∀ g h, |M g h| ≤ 1)
    (hKm : Measurable (Function.uncurry K)) (hwm' : ∀ g, Measurable (fun t => w t g))
    {r C W a b : ℝ} (_hr : 0 ≤ r) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hwm : ∀ t, ∑ g, w t g ≤ W) (hKb : ∀ t u, |K t u| ≤ C)
    (hKs : ∀ t u, 2*r < |u-t| → K t u = 0) (hKt : ∀ t u, t ∉ Icc a b → K t u = 0) :
    MemLp (cutWeightedKernel K M w) 2 ((cutKernelMeasure (G:=G)).prod cutKernelMeasure) := by
  have hm := cutWeightedKernel_measurable K M w hKm hwm'
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  let S : Set ((ℝ × G) × (ℝ × G)) := (Icc a b ×ˢ univ) ×ˢ (Icc (a-2*r) (b+2*r) ×ˢ univ)
  have hS : MeasurableSet S := (measurableSet_Icc.prod MeasurableSet.univ).prod
    (measurableSet_Icc.prod MeasurableSet.univ)
  have hSμ : (cutKernelMeasure.prod cutKernelMeasure : Measure ((ℝ×G)×(ℝ×G))) S ≠ ∞ := by
    dsimp [S,cutKernelMeasure]
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp [Real.volume_Icc, ENNReal.mul_ne_top]
  refine integrable_bounded_support _ _ ((hm.pow_const _).aestronglyMeasurable) hS hSμ (C^2*W^2) (by positivity)
    (fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact cutWeightedKernel_sq_bound K M w hw hM hC hW hwm hKb z) ?_
  rintro ⟨⟨t,g⟩,⟨u,h⟩⟩ hz
  by_cases ht : t ∈ Icc a b
  · have hu : u ∉ Icc (a-2*r) (b+2*r) := fun hu => hz ⟨⟨ht,mem_univ _⟩,⟨hu,mem_univ _⟩⟩
    have htu : 2*r < |u-t| := by
      by_contra! hh
      have ha' := abs_le.mp hh
      exact hu ⟨by linarith [ht.1,ha'.1],by linarith [ht.2,ha'.2]⟩
    simp [cutWeightedKernel,curvatureWeightedKernel,hKs t u htu]
  · simp [cutWeightedKernel,curvatureWeightedKernel,hKt t u ht]


theorem cutWeightedKernel_square_integral (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w : ℝ → G → ℝ)
    (hw : ∀ t g, 0 ≤ w t g) (hM : ∀ g h, |M g h| ≤ 1)
    (hKm : Measurable (Function.uncurry K)) (hwm' : ∀ g, Measurable (fun t => w t g))
    {r C W a b : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hW : 0 ≤ W) (hab : a ≤ b)
    (hwm : ∀ t, ∑ g, w t g ≤ W) (hKb : ∀ t u, |K t u| ≤ C)
    (hKs : ∀ t u, 2*r < |u-t| → K t u = 0) (hKt : ∀ t u, t ∉ Icc a b → K t u = 0) :
    ∫ z, (cutWeightedKernel K M w z)^2 ∂(cutKernelMeasure.prod cutKernelMeasure) ≤
      4*r*C^2*W^2*(b-a) := by
  let f (z : (ℝ×G)×(ℝ×G)) := (cutWeightedKernel K M w z)^2
  have hmeas : Measurable f := (cutWeightedKernel_measurable K M w hKm hwm').pow_const _
  have hf : Integrable f (cutKernelMeasure.prod cutKernelMeasure) :=
    (cutWeightedKernel_memLp K M w hw hM hKm hwm' hr hC hW hwm hKb hKs hKt).integrable_sq
  have hzero (t u : ℝ) (g h : G) (hu : u ∉ Icc (a-2*r) (b+2*r)) : f ((t,g),(u,h)) = 0 := by
    by_cases ht : t ∈ Icc a b
    · have hu' : 2*r < |u-t| := by
        by_contra! hh
        have hh' := abs_le.mp hh
        exact hu ⟨by linarith [ht.1,hh'.1],by linarith [ht.2,hh'.2]⟩
      simp [f,cutWeightedKernel,curvatureWeightedKernel,hKs t u hu']
    · simp [f,cutWeightedKernel,curvatureWeightedKernel,hKt t u ht]
  have hbound (t u : ℝ) (g h : G) : |f ((t,g),(u,h))| ≤ C^2*W^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact cutWeightedKernel_sq_bound K M w hw hM hC hW hwm hKb _
  have hsec (x : ℝ×G) : Integrable (fun y => f (x,y)) cutKernelMeasure := by
    let S : Set (ℝ×G) := Icc (a-2*r) (b+2*r) ×ˢ univ
    have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
    have hSμ : cutKernelMeasure S ≠ ∞ := by
      dsimp [cutKernelMeasure,S]
      rw [Measure.prod_prod]
      simp [Real.volume_Icc, ENNReal.mul_ne_top]
    exact integrable_bounded_support _ _ (hmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      hS hSμ _ (by positivity) (fun y => hbound x.1 y.1 x.2 y.2) (fun y hy => hzero x.1 y.1 x.2 y.2 (by simpa [S] using hy))
  have hterm (t : ℝ) (g h : G) : Integrable (fun u => f ((t,g),(u,h))) :=
    integrable_bounded_support volume _
      (hmeas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      measurableSet_Icc (by simp [Real.volume_Icc]) _ (by positivity)
      (fun u => hbound t u g h) (fun u hu => hzero t u g h hu)
  calc ∫ z, f z ∂(cutKernelMeasure.prod cutKernelMeasure) =
      ∫ x, ∫ y, f (x,y) ∂cutKernelMeasure ∂cutKernelMeasure := integral_prod f hf
    _ = ∫ t, ∑ g, ∫ y, f ((t,g),y) ∂cutKernelMeasure := by
      have hi := hf.integral_prod_left
      unfold cutKernelMeasure at hi ⊢
      rw [integral_prod _ hi]
      simp only [integral_count]
    _ = ∫ t, ∑ g, ∫ u, ∑ h, f ((t,g),(u,h)) := by
      congr 1
      ext t
      refine Finset.sum_congr rfl fun g _ => ?_
      have hi := hsec (t,g)
      unfold cutKernelMeasure at hi ⊢
      rw [integral_prod _ hi]
      simp only [integral_count]
    _ = ∫ t, ∫ u, ∑ g, ∑ h, f ((t,g),(u,h)) := by
      congr 1
      ext t
      rw [integral_finsetSum _ (fun g _ => integrable_finsetSum _ fun h _ => hterm t g h)]
    _ ≤ _ := curvatureWeightedKernel_strip K M w hw hM hr hC hW hab hwm hKb hKs hKt



theorem cutIntegralFubini (f : (ℝ×G)×(ℝ×G) → ℝ) (hf : Measurable f)
    (a b c d C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z, |f z| ≤ C)
    (hs : ∀ t u g h, t∉Icc a b ∨ u∉Icc c d → f ((t,g),(u,h))=0) :
    ∫ z, f z ∂(cutKernelMeasure.prod cutKernelMeasure) =
      ∫ t, ∫ u, ∑ g : G, ∑ h : G, f ((t,g),(u,h)) := by
  let A : Set (ℝ×G) := Icc a b ×ˢ univ
  let B : Set (ℝ×G) := Icc c d ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Icc.prod MeasurableSet.univ
  have hB : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
  have hAμ : cutKernelMeasure A ≠ ∞ := by
    dsimp [cutKernelMeasure,A]
    rw [Measure.prod_prod]
    simp [Real.volume_Icc,ENNReal.mul_ne_top]
  have hBμ : cutKernelMeasure B ≠ ∞ := by
    dsimp [cutKernelMeasure,B]
    rw [Measure.prod_prod]
    simp [Real.volume_Icc,ENNReal.mul_ne_top]
  have hi : Integrable f (cutKernelMeasure.prod cutKernelMeasure) := by
    refine integrable_bounded_support _ _ hf.aestronglyMeasurable (hA.prod hB) ?_ C hC hb ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hAμ hBμ
    · intro z hz
      apply hs z.1.1 z.2.1 z.1.2 z.2.2
      by_cases ht : z.1.1 ∈ Icc a b
      · exact Or.inr fun hu => hz ⟨⟨ht,mem_univ _⟩,⟨hu,mem_univ _⟩⟩
      · exact Or.inl ht
  have hsec (x : ℝ×G) : Integrable (fun y => f (x,y)) cutKernelMeasure :=
    integrable_bounded_support _ _ (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable hB hBμ C hC
      (fun y => hb (x,y)) (fun y hy => hs x.1 y.1 x.2 y.2 (Or.inr (by simpa [B] using hy)))
  have hterm (t : ℝ) (g h : G) : Integrable (fun u => f ((t,g),(u,h))) :=
    integrable_bounded_support volume _ (hf.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      measurableSet_Icc (by simp [Real.volume_Icc]) C hC (fun u => hb ((t,g),(u,h))) (fun u hu => hs t u g h (Or.inr hu))
  calc ∫ z, f z ∂(cutKernelMeasure.prod cutKernelMeasure) =
      ∫ x, ∫ y, f (x,y) ∂cutKernelMeasure ∂cutKernelMeasure := integral_prod f hi
    _ = ∫ t, ∑ g, ∫ y, f ((t,g),y) ∂cutKernelMeasure := by
      have hi' := hi.integral_prod_left
      unfold cutKernelMeasure at hi' ⊢
      rw [integral_prod _ hi']
      simp only [integral_count]
    _ = ∫ t, ∑ g, ∫ u, ∑ h, f ((t,g),(u,h)) := by
      congr 1
      ext t
      refine Finset.sum_congr rfl fun g _ => ?_
      have hi' := hsec (t,g)
      unfold cutKernelMeasure at hi' ⊢
      rw [integral_prod _ hi']
      simp only [integral_count]
    _ = _ := by
      congr 1
      ext t
      rw [integral_finsetSum _ (fun g _ => integrable_finsetSum _ fun h _ => hterm t g h)]

def cutNormalizedColumn (w X : ℝ → G → ℝ) (z : ℝ×G) : ℝ := normalizedColumn w X z.1 z.2

theorem cutNormalizedColumn_measurable (w X : ℝ → G → ℝ)
    (hw : ∀ g, Measurable (fun t => w t g)) (hX : ∀ g, Measurable (fun t => X t g)) :
    Measurable (cutNormalizedColumn w X) := by
  apply measurable_from_prod_countable_left
  intro g
  exact (hX g).div (Real.continuous_sqrt.measurable.comp (hw g))

theorem cutNormalizedColumn_memLp (w X : ℝ → G → ℝ) (hw0 : ∀ t g, 0 ≤ w t g)
    (hw : ∀ g, Measurable (fun t => w t g)) (hX : ∀ g, Measurable (fun t => X t g))
    (A : ℝ → ℝ) (hAi : Integrable A) (_hA0 : ∀ t, 0 ≤ A t)
    (hbound : ∀ t, ∑ g, (X t g)^2 / w t g ≤ A t) :
    MemLp (cutNormalizedColumn w X) 2 cutKernelMeasure := by
  have hm := cutNormalizedColumn_measurable w X hw hX
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  have hA : Integrable (fun z : ℝ×G => A z.1) cutKernelMeasure := hAi.comp_fst Measure.count
  refine hA.mono' (hm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (normalizedColumn w X z.1 z.2)^2 ≤ A z.1
  rw [normalizedColumn_sq w X hw0]
  exact (Finset.single_le_sum (f := fun g => (X z.1 g)^2 / w z.1 g) (fun g _ => div_nonneg (sq_nonneg _) (hw0 _ _)) (Finset.mem_univ z.2)).trans (hbound z.1)

theorem cutNormalizedColumn_square_integral (w X : ℝ → G → ℝ) (hw0 : ∀ t g, 0 ≤ w t g)
    (hX : MemLp (cutNormalizedColumn w X) 2 cutKernelMeasure) :
    ∫ z, (cutNormalizedColumn w X z)^2 ∂cutKernelMeasure = ∫ t, ∑ g, (X t g)^2/w t g := by
  unfold cutKernelMeasure
  rw [integral_prod _ hX.integrable_sq]
  simp only [integral_count]
  simp_rw [cutNormalizedColumn, normalizedColumn_sq w X hw0]


def cutPairIntegral (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (X Y : ℝ → G → ℝ) : ℝ :=
  ∫ z : (ℝ×G)×(ℝ×G), K z.1.1 z.2.1 * M z.1.2 z.2.2 *
    (X z.1.1 z.1.2 * Y z.2.1 z.2.2) ∂(cutKernelMeasure.prod cutKernelMeasure)


theorem cutPairIntegral_iterated (K : ℝ → ℝ → ℝ) (hKm : Measurable (Function.uncurry K))
    (M : G → G → ℝ) (hM : ∀ g h, |M g h| ≤ 1) (X Y : ℝ → G → ℝ)
    (hX : Continuous X) (hY : Continuous Y) (a b c d : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hKb : ∀ t u, |K t u| ≤ C) (hKs : ∀ t u, t∉Icc a b ∨ u∉Icc c d → K t u=0) :
    cutPairIntegral K M X Y = curvatureKernelIntegral K M X Y := by
  classical
  let f (z : (ℝ×G)×(ℝ×G)) := K z.1.1 z.2.1 * M z.1.2 z.2.2 * (X z.1.1 z.1.2 * Y z.2.1 z.2.2)
  have hXm : Measurable (fun z : ℝ×G => X z.1 z.2) := by
    apply measurable_from_prod_countable_left
    intro g
    exact ((continuous_apply g).comp hX).measurable
  have hYm : Measurable (fun z : ℝ×G => Y z.1 z.2) := by
    apply measurable_from_prod_countable_left
    intro g
    exact ((continuous_apply g).comp hY).measurable
  have hMm : Measurable (Function.uncurry M) := measurable_of_countable _
  have hf : Measurable f :=
    ((hKm.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (hMm.comp (measurable_fst.snd.prodMk measurable_snd.snd))).mul ((hXm.comp measurable_fst).mul (hYm.comp measurable_snd))
  obtain ⟨U,hU⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn hX.continuousOn
  obtain ⟨V,hV⟩ := (isCompact_Icc (a:=c) (b:=d)).exists_bound_of_continuousOn hY.continuousOn
  have hs (t u : ℝ) (g h : G) (hz : t∉Icc a b ∨ u∉Icc c d) : f ((t,g),(u,h))=0 := by simp [f,hKs _ _ hz]
  have hb (z : (ℝ×G)×(ℝ×G)) : |f z| ≤ C*(max U 0*max V 0) := by
    by_cases ht : z.1.1 ∈ Icc a b
    · by_cases hu : z.2.1 ∈ Icc c d
      · have hx : |X z.1.1 z.1.2| ≤ max U 0 := (show |X z.1.1 z.1.2| ≤ ‖X z.1.1‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (X z.1.1) z.1.2).trans ((hU _ ht).trans (le_max_left _ _))
        have hy : |Y z.2.1 z.2.2| ≤ max V 0 := (show |Y z.2.1 z.2.2| ≤ ‖Y z.2.1‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (Y z.2.1) z.2.2).trans ((hV _ hu).trans (le_max_left _ _))
        unfold f
        simp only [abs_mul]
        have h := mul_le_mul (hKb z.1.1 z.2.1) (hM z.1.2 z.2.2) (abs_nonneg _) hC
        rw [mul_one] at h
        exact mul_le_mul h (mul_le_mul hx hy (abs_nonneg _) (le_max_right _ _)) (by positivity) hC
      · rw [show f z=0 from hs _ _ _ _ (Or.inr hu),abs_zero]; positivity
    · rw [show f z=0 from hs _ _ _ _ (Or.inl ht),abs_zero]; positivity
  unfold cutPairIntegral curvatureKernelIntegral
  rw [show (fun z : (ℝ×G)×(ℝ×G) => K z.1.1 z.2.1 * M z.1.2 z.2.2 * (X z.1.1 z.1.2 * Y z.2.1 z.2.2)) = f from rfl,
    cutIntegralFubini f hf a b c d _ (by positivity) hb hs]
  congr 1
  funext t
  congr 1
  funext u
  unfold curvaturePairing f
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => by ring

omit [Fintype G] [MeasurableSingletonClass G] in
theorem cutKernel_form_eq (K : ℝ → ℝ → ℝ) (M : G → G → ℝ) (w X Y : ℝ → G → ℝ)
    (hw : ∀ t g, 0 ≤ w t g) (hX0 : ∀ t g, w t g = 0 → X t g = 0)
    (hY0 : ∀ t g, w t g = 0 → Y t g = 0)
    (hK : MemLp (cutWeightedKernel K M w) 2 (cutKernelMeasure.prod cutKernelMeasure))
    (hX : MemLp (cutNormalizedColumn w X) 2 cutKernelMeasure)
    (hY : MemLp (cutNormalizedColumn w Y) 2 cutKernelMeasure) :
    kerForm _ hK (hX.toLp _) (hY.toLp _) = cutPairIntegral K M X Y := by
  rw [kerForm_toLp]
  unfold cutPairIntegral
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact curvatureWeightedKernel_normalizedColumn K M w X Y hw hX0 hY0 z.1.1 z.2.1 z.1.2 z.2.2

variable {J : Type*} [Fintype J]

def cutCurvatureEntry (K : J → ℝ → ℝ → ℝ) (M : J → G → G → ℝ)
    (X : J → ℤ → ℝ → G → ℝ) (i j : ℤ) : ℝ :=
  ∑ a, (cutPairIntegral (K a) (M a) (X a i) (X a j) - cutPairIntegral (K a) (M a) (X a j) (X a i))

theorem cutCurvatureExterior {d : ℕ} (I : Finset ℤ) (hI : I.card = 2*d)
    (K : Fin d → J → ℝ → ℝ → ℝ) (M : J → G → G → ℝ) (w : J → ℝ → G → ℝ)
    (X : J → ℤ → ℝ → G → ℝ) (hw : ∀ a t g, 0 ≤ w a t g)
    (hX0 : ∀ a i t g, w a t g = 0 → X a i t g = 0)
    (hX : ∀ a i, MemLp (cutNormalizedColumn (w a) (X a i)) 2 cutKernelMeasure)
    (hK : ∀ s a, MemLp (cutWeightedKernel (K s a) (M a) (w a)) 2
      (cutKernelMeasure.prod cutKernelMeasure))
    (D : ℤ → ℝ) (hD0 : ∀ i ∈ I, 0 ≤ D i)
    (hD : ∀ i ∈ I, ∑ a, ∫ t, ∑ g, (X a i t g)^2 / w a t g ≤ D i^2)
    {C : ℝ} (hC : 0 ≤ C)
    (hC' : ∀ s, ∑ a, ∫ z, (cutWeightedKernel (K s a) (M a) (w a) z)^2
      ∂(cutKernelMeasure.prod cutKernelMeasure) ≤ C^2) :
    |(List.ofFn fun s => Gr.twoForm (cutCurvatureEntry (K s) M X)).prod I| ≤
      (C * (I.card:ℝ)^(1/2:ℝ))^d * ∏ i ∈ I, D i := by
  let x (a : J) (i : ℤ) := cutNormalizedColumn (w a) (X a i)
  let k (s : Fin d) (a : J) := cutWeightedKernel (K s a) (M a) (w a)
  have hD' (i : ℤ) (hi : i ∈ I) : ∑ a, ∫ z, x a i z ^2 ∂cutKernelMeasure ≤ D i^2 := by
    refine le_trans (le_of_eq ?_) (hD i hi)
    exact Finset.sum_congr rfl (fun a _ => cutNormalizedColumn_square_integral (w a) (X a i) (hw a) (hX a i))
  have he (s : Fin d) : cutCurvatureEntry (K s) M X =
      curvatureKernelEntry (μ := fun _ : J => cutKernelMeasure) (k s) x := by
    ext i j
    unfold cutCurvatureEntry curvatureKernelEntry
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold cutPairIntegral k x
    congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun z => ?_) <;>
      exact (curvatureWeightedKernel_normalizedColumn _ _ _ _ _ (hw a) (hX0 a _) (hX0 a _)
        z.1.1 z.2.1 z.1.2 z.2.2).symm
  simp_rw [he]
  exact curvatureKernelExterior I hI x k hX hK D hD0 hD' hC hC'


theorem scaledCutCurvatureExterior {d : ℕ} (I : Finset ℤ) (hI : I.card = 2*d)
    (K : Fin d → J → ℝ → ℝ → ℝ) (M : J → G → G → ℝ) (w : J → ℝ → G → ℝ)
    (X : J → ℤ → ℝ → G → ℝ) (a : J → ℝ) (ha : ∀ j, 0 < a j)
    (hw : ∀ j t g, 0 ≤ w j t g)
    (hX0 : ∀ j i t g, w j t g = 0 → X j i t g = 0)
    (hX : ∀ j i, MemLp (cutNormalizedColumn (w j) (X j i)) 2 cutKernelMeasure)
    (hK : ∀ s j, MemLp (cutWeightedKernel (K s j) (M j) (w j)) 2
      (cutKernelMeasure.prod cutKernelMeasure))
    (D : ℤ → ℝ) (hD0 : ∀ i ∈ I, 0 ≤ D i)
    (hD : ∀ i ∈ I, ∑ j, a j * ∫ t, ∑ g, (X j i t g)^2 / w j t g ≤ D i^2)
    {C : ℝ} (hC : 0 ≤ C)
    (hC' : ∀ s, ∑ j, ∫ z, (cutWeightedKernel (K s j) (M j) (w j) z)^2
      ∂(cutKernelMeasure.prod cutKernelMeasure) ≤ C^2) :
    |(List.ofFn fun s => Gr.twoForm (cutCurvatureEntry (fun j t u => a j * K s j t u) M X)).prod I| ≤
      (C * (I.card:ℝ)^(1/2:ℝ))^d * ∏ i ∈ I, D i := by
  let Y (j : J) (i : ℤ) (t : ℝ) (g : G) := √(a j) * X j i t g
  have hY0 (j i t g) (hz : w j t g = 0) : Y j i t g = 0 := by simp [Y,hX0 _ _ _ _ hz]
  have hY (j i) : MemLp (cutNormalizedColumn (w j) (Y j i)) 2 cutKernelMeasure := by
    have he : cutNormalizedColumn (w j) (Y j i) = fun z => √(a j) * cutNormalizedColumn (w j) (X j i) z := by
      funext z
      unfold Y cutNormalizedColumn normalizedColumn
      ring
    rw [he]
    exact (hX j i).const_mul _
  have hD' (i : ℤ) (hi : i ∈ I) : ∑ j, ∫ t, ∑ g, (Y j i t g)^2/w j t g ≤ D i^2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hD i hi)
    simp only [Y,mul_pow,Real.sq_sqrt (ha _).le,mul_div_assoc,← Finset.mul_sum]
    exact integral_const_mul _ _
  have he (s : Fin d) : cutCurvatureEntry (fun j t u => a j * K s j t u) M X = cutCurvatureEntry (K s) M Y := by
    ext i l
    unfold cutCurvatureEntry
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cutPairIntegral
    congr 1 <;> apply integral_congr_ae <;> filter_upwards [] with z <;>
      simp only [Y] <;> ring_nf <;> rw [Real.sq_sqrt (ha j).le] <;> ring
  simp_rw [he]
  exact cutCurvatureExterior I hI K M w Y hw hY0 hY hK D hD0 hD' hC hC'

end
end Novikov
