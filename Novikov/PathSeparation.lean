module

public import Novikov.PathCore
public import Novikov.Sampling

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory
open Novikov.PathCalculus

def smoothIntervalBump (a b : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (t-a) * Real.smoothTransition (b-t)

theorem smoothIntervalBump_contDiff (a b : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (smoothIntervalBump a b) := by
  unfold smoothIntervalBump
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem smoothIntervalBump_nonneg (a b t : ℝ) : 0 ≤ smoothIntervalBump a b t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem smoothIntervalBump_le_one (a b t : ℝ) : smoothIntervalBump a b t ≤ 1 := by
  unfold smoothIntervalBump
  simpa using mul_le_mul (Real.smoothTransition.le_one (t-a)) (Real.smoothTransition.le_one (b-t))
    (Real.smoothTransition.nonneg _) zero_le_one

theorem smoothIntervalBump_zero (a b t : ℝ) (ht : ¬ (a < t ∧ t < b)) :
    smoothIntervalBump a b t = 0 := by
  unfold smoothIntervalBump
  by_cases ha : a < t
  · have hb : b ≤ t := le_of_not_gt (fun h => ht ⟨ha,h⟩)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : b - t ≤ 0), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t - a ≤ 0), zero_mul]

theorem smoothIntervalBump_pos (a b t : ℝ) (ha : a < t) (hb : t < b) :
    0 < smoothIntervalBump a b t :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

theorem smoothIntervalBump_hasCompactSupport (a b : ℝ) :
    HasCompactSupport (smoothIntervalBump a b) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro t ht
  have h : a < t ∧ t < b := by
    by_contra hn
    exact ht (smoothIntervalBump_zero a b t hn)
  exact ⟨h.1.le, h.2.le⟩

theorem smoothIntervalBump_integral_pos {a b : ℝ} (hab : a < b) :
    0 < ∫ t, smoothIntervalBump a b t := by
  apply (smoothIntervalBump_contDiff a b).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := (a+b)/2) (smoothIntervalBump_hasCompactSupport a b) (smoothIntervalBump_nonneg a b)
  exact (smoothIntervalBump_pos a b _ (by linarith) (by linarith)).ne'

private theorem finite_right_gap (s : Finset ℝ) (a b : ℝ) (hab : a < b) :
    ∃ c, a < c ∧ c ≤ b ∧ ∀ x ∈ s, a < x → c ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨b, hab, le_rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨c, hac, hcb, hc⟩ := ih
    by_cases hax : a < x
    · refine ⟨min c x, lt_min hac hax, (min_le_left _ _).trans hcb, ?_⟩
      intro y hy hay
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hc y hy hay)
    · refine ⟨c,hac,hcb,?_⟩
      intro y hy hay
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hax hay).elim
      · exact hc y hy hay

theorem path_right_constant_pair {G : Type*} (p q : Path G) (s : UnitTime) :
    ∃ r : ℝ, (s : ℝ) < r ∧ r ≤ 0 ∧
      ∀ t : UnitTime, (s : ℝ) ≤ t → (t : ℝ) < r →
        p.value t = p.value s ∧ q.value t = q.value s := by
  classical
  obtain ⟨cp,hp⟩ := p.step
  obtain ⟨cq,hq⟩ := q.step
  obtain ⟨r,hsr,hr,hcut⟩ := finite_right_gap (cp ∪ cq) s 0 s.property.2
  refine ⟨r,hsr,hr,?_⟩
  intro t hst htr
  constructor
  · symm
    apply hp s t hst
    intro x hx hx'
    exact (not_le_of_gt htr) ((hcut x (Finset.mem_union_left _ hx) hx'.1).trans hx'.2)
  · symm
    apply hq s t hst
    intro x hx hx'
    exact (not_le_of_gt htr) ((hcut x (Finset.mem_union_right _ hx) hx'.1).trans hx'.2)

abbrev RationalTestInterval := {ab : ℚ × ℚ // -1 < ab.1 ∧ ab.1 < ab.2 ∧ ab.2 < 0}

def pathLabelIndicator {G : Type*} (p : Path G) (g : G) (t : ℝ) : ℝ := by
  classical
  exact if ht : -1 ≤ t ∧ t < 0 then if p.value ⟨t, ht⟩ = g then 1 else 0 else 0

def pathTest {G : Type*} (p : Path G) (g : G) (ab : RationalTestInterval) : ℝ :=
  ∫ t in Ico (-1 : ℝ) 0,
    smoothIntervalBump (ab.val.1 : ℝ) (ab.val.2 : ℝ) t * pathLabelIndicator p g t

theorem pathTest_abs_le_one {G : Type*} (p : Path G) (g : G) (ab : RationalTestInterval) :
    |pathTest p g ab| ≤ 1 := by
  rw [← Real.norm_eq_abs, pathTest]
  have hfin : IsFiniteMeasure (volume.restrict (Ico (-1 : ℝ) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  have hbound : ∀ t : ℝ, ‖smoothIntervalBump (ab.val.1 : ℝ) (ab.val.2 : ℝ) t *
      pathLabelIndicator p g t‖ ≤ 1 := by
    intro t
    unfold pathLabelIndicator
    split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (smoothIntervalBump_nonneg _ _ _),
      smoothIntervalBump_le_one]
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ico (-1 : ℝ) 0))
    (ae_of_all _ hbound)
  simpa [Measure.real, Measure.restrict_apply_univ, Real.volume_Ico] using h

def pathTestCoordinates {G : Type*} (p : Path G) : CylinderCoordinates (G × RationalTestInterval) :=
  fun i => ⟨pathTest p i.1 i.2, abs_le.mp (pathTest_abs_le_one p i.1 i.2)⟩

theorem pathTestCoordinates_injective {G : Type*} :
    Function.Injective (pathTestCoordinates (G := G)) := by
  classical
  intro p q h
  by_contra hn
  have hv : p.value ≠ q.value := fun he => hn (Novikov.PathCalculus.Path.ext he)
  obtain ⟨s, hneq⟩ := Function.ne_iff.mp hv
  obtain ⟨r, hsr, hr, hc⟩ := path_right_constant_pair p q s
  obtain ⟨a, hsa, har⟩ := exists_rat_btwn hsr
  obtain ⟨b, hab, hbr⟩ := exists_rat_btwn har
  let ab : RationalTestInterval := ⟨(a,b), by exact_mod_cast ((s.property.1.trans_lt hsa) :
      (-1 : ℝ) < (a : ℝ)), by exact_mod_cast hab, by exact_mod_cast (hbr.trans_le hr)⟩
  have hleft (t : ℝ) (ht : (a : ℝ) < t ∧ t < (b : ℝ)) :
      pathLabelIndicator p (p.value s) t = 1 := by
    have ht' : -1 ≤ t ∧ t < 0 := ⟨(s.property.1.trans_lt (hsa.trans ht.1)).le,
      ht.2.trans (hbr.trans_le hr)⟩
    have hv := (hc ⟨t,ht'⟩ (le_of_lt (hsa.trans ht.1)) (ht.2.trans hbr)).1
    simp [pathLabelIndicator, ht', hv]
  have hright (t : ℝ) (ht : (a : ℝ) < t ∧ t < (b : ℝ)) :
      pathLabelIndicator q (p.value s) t = 0 := by
    have ht' : -1 ≤ t ∧ t < 0 := ⟨(s.property.1.trans_lt (hsa.trans ht.1)).le,
      ht.2.trans (hbr.trans_le hr)⟩
    have hv := (hc ⟨t,ht'⟩ (le_of_lt (hsa.trans ht.1)) (ht.2.trans hbr)).2
    simp [pathLabelIndicator, ht', hv, Ne.symm hneq]
  have heq : pathTest p (p.value s) ab = ∫ t, smoothIntervalBump a b t := by
    unfold pathTest
    have hfun : (fun t => smoothIntervalBump (ab.val.1 : ℝ) (ab.val.2 : ℝ) t *
          pathLabelIndicator p (p.value s) t) = smoothIntervalBump a b := by
      funext t
      change smoothIntervalBump a b t * _ = smoothIntervalBump a b t
      by_cases ht : (a : ℝ) < t ∧ t < (b : ℝ)
      · rw [hleft t ht, mul_one]
      · rw [smoothIntervalBump_zero _ _ _ ht, zero_mul]
    rw [hfun]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply smoothIntervalBump_zero
    intro ht'
    exact ht ⟨(s.property.1.trans_lt (hsa.trans ht'.1)).le, ht'.2.trans (hbr.trans_le hr)⟩
  have hzero : pathTest q (p.value s) ab = 0 := by
    unfold pathTest
    have hfun : (fun t => smoothIntervalBump (ab.val.1 : ℝ) (ab.val.2 : ℝ) t *
        pathLabelIndicator q (p.value s) t) = 0 := by
      funext t
      change smoothIntervalBump a b t * _ = 0
      by_cases ht : (a : ℝ) < t ∧ t < (b : ℝ)
      · rw [hright t ht, mul_zero]
      · rw [smoothIntervalBump_zero _ _ _ ht, zero_mul]
    rw [hfun]
    simp
  have hh := congrArg (fun c => (c (p.value s, ab)).val) h
  change pathTest p (p.value s) ab = pathTest q (p.value s) ab at hh
  rw [heq, hzero] at hh
  exact (smoothIntervalBump_integral_pos hab).ne' hh

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open Set Filter MeasureTheory Topology
open Novikov.PathCalculus

theorem measurable_cutIndex {n : ℕ} (v : Fin n → ℝ) : Measurable (Chart.cutIndex v) := by
  classical
  have hm : Measurable (fun t : ℝ => ∑ i : Fin n, if v i ≤ t then (1 : ℕ) else 0) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact measurable_const.piecewise (measurableSet_Ici) measurable_const
  apply measurable_to_countable'
  intro j
  have he : (Chart.cutIndex v) ⁻¹' {j} =
      (fun t : ℝ => ∑ i : Fin n, if v i ≤ t then (1 : ℕ) else 0) ⁻¹' {j.val} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    rw [← Fin.val_inj]
    change (Finset.univ.filter (fun i => v i ≤ t)).card = j.val ↔ _
    rw [Finset.card_filter]
  rw [he]
  exact hm (measurableSet_singleton _)

def chartTestIntegrand {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (v : Fin n → ℝ) (t : ℝ) : ℝ := by
  classical
  exact smoothIntervalBump ab.val.1 ab.val.2 t *
    (if labels (Chart.cutIndex v t) = g then 1 else 0)

theorem chartTestIntegrand_measurable {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (v : Fin n → ℝ) :
    Measurable (chartTestIntegrand labels g ab v) := by
  classical
  unfold chartTestIntegrand
  apply (smoothIntervalBump_contDiff _ _).continuous.measurable.mul
  have hm : Measurable (fun j : Fin (n+1) => if labels j = g then (1 : ℝ) else 0) :=
    measurable_of_countable _
  exact hm.comp (measurable_cutIndex v)

theorem chartTestIntegrand_norm_le_one {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (v : Fin n → ℝ) (t : ℝ) :
    ‖chartTestIntegrand labels g ab v t‖ ≤ 1 := by
  classical
  unfold chartTestIntegrand
  split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (smoothIntervalBump_nonneg _ _ _), smoothIntervalBump_le_one]

theorem eventually_cutIndex_eq {n : ℕ} (v : Fin n → ℝ) (t : ℝ)
    (ht : ∀ i, t ≠ v i) : ∀ᶠ w in 𝓝 v, Chart.cutIndex w t = Chart.cutIndex v t := by
  have h (i : Fin n) : ∀ᶠ w in 𝓝 v, (w i ≤ t ↔ v i ≤ t) := by
    have hct : ContinuousAt (fun w : Fin n → ℝ => w i) v := (continuous_apply i).continuousAt
    by_cases hi : v i < t
    · have hL : ∀ᶠ w in 𝓝 v, w i < t := hct.eventually_lt_const hi
      filter_upwards [hL] with w hw
      simp [hw.le, hi.le]
    · have hi' : t < v i := lt_of_le_of_ne (le_of_not_gt hi) (ht i)
      have hR : ∀ᶠ w in 𝓝 v, t < w i := hct.eventually_const_lt hi'
      filter_upwards [hR] with w hw
      simp [not_le.mpr hw, not_le.mpr hi']
  filter_upwards [eventually_all.mpr h] with w hw
  apply Fin.ext
  change (Finset.univ.filter (fun i => w i ≤ t)).card = (Finset.univ.filter (fun i => v i ≤ t)).card
  congr 1
  ext i
  simp [hw i]

def chartPathTest {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (v : Fin n → ℝ) : ℝ :=
  ∫ t in Ico (-1 : ℝ) 0, chartTestIntegrand labels g ab v t

theorem chartPathTest_continuous {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) : Continuous (chartPathTest labels g ab) := by
  rw [continuous_iff_continuousAt]
  intro v
  let μ : Measure ℝ := volume.restrict (Ico (-1 : ℝ) 0)
  let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (bound := fun _ => 1)
  · exact Eventually.of_forall fun w => (chartTestIntegrand_measurable labels g ab w).aestronglyMeasurable
  · exact Eventually.of_forall fun w => ae_of_all _ (chartTestIntegrand_norm_le_one labels g ab w)
  · exact integrable_const _
  · have h (i : Fin n) : ∀ᵐ t ∂μ, t ≠ v i := by
      rw [ae_iff]
      rw [show {a : ℝ | ¬ a ≠ v i} = {v i} by ext a; simp]
      exact measure_singleton _
    filter_upwards [ae_all_iff.mpr h] with t ht
    have hcut := eventually_cutIndex_eq v t ht
    refine (tendsto_const_nhds.congr' ?_)
    filter_upwards [hcut] with w hw
    unfold chartTestIntegrand
    rw [hw]

theorem chartPathTest_eq_pathTest {G : Type*} {n : ℕ} (c : Chart G n) (g : G)
    (ab : RationalTestInterval) : chartPathTest c.labels g ab c.cuts = pathTest c.path g ab := by
  classical
  unfold chartPathTest pathTest
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  simp only [chartTestIntegrand, pathLabelIndicator, show -1 ≤ t ∧ t < 0 from ht, Chart.path]
  split_ifs <;> simp_all

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory Topology
open Novikov.PathCalculus

theorem chartPathTest_abs_le_one {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (v : Fin n → ℝ) :
    |chartPathTest labels g ab v| ≤ 1 := by
  rw [← Real.norm_eq_abs, chartPathTest]
  have : IsFiniteMeasure (volume.restrict (Ico (-1 : ℝ) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; simp⟩
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ico (-1 : ℝ) 0))
    (ae_of_all _ (chartTestIntegrand_norm_le_one labels g ab v))
  simpa [Measure.real, Measure.restrict_apply_univ, Real.volume_Ico] using h

def chartCoordinates {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (v : Fin n → ℝ) : CylinderCoordinates (G × RationalTestInterval) :=
  fun i => ⟨chartPathTest labels i.1 i.2 v, abs_le.mp (chartPathTest_abs_le_one labels i.1 i.2 v)⟩

theorem chartCoordinates_continuous {G : Type*} {n : ℕ} (labels : Fin (n+1) → G) :
    Continuous (chartCoordinates labels) := by
  exact continuous_pi (fun i => (chartPathTest_continuous labels i.1 i.2).subtype_mk _)

theorem chartCoordinates_eq_pathCoordinates {G : Type*} {n : ℕ} (c : Chart G n) :
    chartCoordinates c.labels c.cuts = pathTestCoordinates c.path := by
  funext i
  apply Subtype.ext
  exact chartPathTest_eq_pathTest c i.1 i.2

def boundedCuts (n L : ℕ) : Set (Fin n → ℝ) :=
  {v | Monotone v} ∩ Icc (fun _ => -(L : ℝ)) (fun _ => 0)

theorem boundedCuts_isCompact (n L : ℕ) : IsCompact (boundedCuts n L) := by
  have hclosed : IsClosed {v : Fin n → ℝ | Monotone v} := by
    have he : {v : Fin n → ℝ | Monotone v} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≤ j, {v : Fin n → ℝ | v i ≤ v j} := by
      ext v
      simp [Monotone]
    rw [he]
    exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter
      (fun _ => isClosed_le (continuous_apply i) (continuous_apply j))))
  unfold boundedCuts
  rw [inter_comm]
  exact isCompact_Icc.inter_right hclosed

abbrev LabelChartIndex (G : Type*) := Σ n : ℕ, ((Fin (n+1) → G) × ℕ)

theorem range_pathTestCoordinates {G : Type*} [Group G] :
    range (pathTestCoordinates (G := G)) =
      ⋃ a : LabelChartIndex G, chartCoordinates a.2.1 '' boundedCuts a.1 a.2.2 := by
  classical
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨n,c,hc⟩ := Chart.exists_chart p
    obtain ⟨L, hL⟩ := exists_nat_gt (∑ i : Fin n, |c.cuts i|)
    have hC : c.cuts ∈ boundedCuts n L := by
      refine ⟨c.ordered, ?_, c.nonpos⟩
      intro i
      have h := Finset.single_le_sum (fun j _ => abs_nonneg (c.cuts j)) (Finset.mem_univ i)
      linarith [neg_abs_le (c.cuts i)]
    apply Set.mem_iUnion.mpr
    refine ⟨⟨n,c.labels,L⟩, c.cuts, hC, ?_⟩
    rw [chartCoordinates_eq_pathCoordinates c, hc]
  · intro hy
    obtain ⟨a,⟨v,hv,rfl⟩⟩ := Set.mem_iUnion.mp hy
    let c : Chart G a.1 := ⟨a.2.1,v,hv.1,hv.2.2⟩
    exact ⟨c.path, (chartCoordinates_eq_pathCoordinates c).symm⟩

theorem pathTestCoordinates_range_measurable {G : Type*} [Group G] [Countable G] :
    MeasurableSet (range (pathTestCoordinates (G := G))) := by
  rw [range_pathTestCoordinates]
  exact MeasurableSet.iUnion fun a =>
    ((boundedCuts_isCompact a.1 a.2.2).image (chartCoordinates_continuous a.2.1)).isClosed.measurableSet

instance pathMeasurableSpace {G : Type*} : MeasurableSpace (Path G) :=
  MeasurableSpace.comap pathTestCoordinates inferInstance

theorem pathTestCoordinates_measurable {G : Type*} :
    Measurable (pathTestCoordinates (G := G)) := comap_measurable _

theorem pathTestCoordinates_measurableEmbedding {G : Type*} [Group G] [Countable G] :
    MeasurableEmbedding (pathTestCoordinates (G := G)) := by
  refine ⟨pathTestCoordinates_injective, pathTestCoordinates_measurable, ?_⟩
  intro E hE
  obtain ⟨B, hB, rfl⟩ := hE
  rw [Set.image_preimage_eq_inter_range]
  exact hB.inter pathTestCoordinates_range_measurable

instance pathStandardBorel {G : Type*} [Group G] [Countable G] :
    StandardBorelSpace (Path G) := by
  let S := range (pathTestCoordinates (G := G))
  let e : Path G ≃ S := Equiv.ofInjective pathTestCoordinates pathTestCoordinates_injective
  have hS : StandardBorelSpace S := pathTestCoordinates_range_measurable.standardBorel
  obtain ⟨tS, bS, pS⟩ := hS.polish
  let : TopologicalSpace S := tS
  let : BorelSpace S := bS
  let : PolishSpace S := pS
  let : TopologicalSpace (Path G) := TopologicalSpace.induced e tS
  have hB : BorelSpace (Path G) := ⟨by
    change pathMeasurableSpace = @borel (Path G) (TopologicalSpace.induced e tS)
    rw [borel_comap, ← bS.measurable_eq]
    change MeasurableSpace.comap pathTestCoordinates inferInstance =
      MeasurableSpace.comap e (MeasurableSpace.comap Subtype.val inferInstance)
    rw [MeasurableSpace.comap_comp]
    rfl⟩
  exact ⟨inferInstance, hB, e.polishSpace_induced⟩

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open Set Filter MeasureTheory Matrix

theorem exists_cut_isolating_interval {n : ℕ} (v : Fin n → ℝ)
    (hinj : Function.Injective v) (hinside : ∀ i, -1 < v i ∧ v i < 0) (i : Fin n) :
    ∃ ab : RationalTestInterval,
      (ab.val.1 : ℝ) < v i ∧ v i < (ab.val.2 : ℝ) ∧
      ∀ j, j ≠ i → v j < (ab.val.1 : ℝ) ∨ (ab.val.2 : ℝ) < v j := by
  classical
  obtain ⟨u, hiu, hu, huc⟩ := finite_right_gap (Finset.univ.image v) (v i) 0 (hinside i).2
  obtain ⟨l, hil, hl, hlc⟩ := finite_right_gap
    (Finset.univ.image fun j => -v j) (-v i) 1 (by linarith [(hinside i).1])
  obtain ⟨a, hla, hai⟩ := exists_rat_btwn (show -l < v i by linarith)
  obtain ⟨b, hib, hbu⟩ := exists_rat_btwn hiu
  let ab : RationalTestInterval := ⟨(a,b), by
    constructor
    · exact_mod_cast (show (-1 : ℝ) < (a : ℝ) by linarith)
    constructor
    · exact_mod_cast hai.trans hib
    · exact_mod_cast hbu.trans_le hu⟩
  refine ⟨ab, hai, hib, ?_⟩
  intro j hji
  have hneq : v j ≠ v i := fun h => hji (hinj h)
  rcases lt_or_gt_of_ne hneq with hj | hj
  · left
    have H := hlc (-v j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (by linarith)
    linarith
  · right
    exact hbu.trans_le (huc (v j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hj)

def cutDifferential {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (v : Fin n → ℝ) (j : Fin n) : ℝ := by
  classical
  exact smoothIntervalBump ab.val.1 ab.val.2 (v j) *
    ((if labels j.castSucc=g then 1 else 0) - (if labels j.succ=g then 1 else 0))

theorem cutDifferential_continuous {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (j : Fin n) :
    Continuous fun v => cutDifferential labels g ab v j := by
  unfold cutDifferential
  exact (((smoothIntervalBump_contDiff _ _).continuous).comp (continuous_apply j)).mul continuous_const

theorem exists_differential_selector_neighborhood {G : Type*} {n : ℕ}
    (labels : Fin (n+1) → G) (hreduced : ∀ i : Fin n, labels i.castSucc ≠ labels i.succ)
    (v : Fin n → ℝ) (hinj : Function.Injective v) (hinside : ∀ i, -1 < v i ∧ v i < 0) :
    ∃ (ab : Fin n → RationalTestInterval) (U : Set (Fin n → ℝ)),
      IsOpen U ∧ v ∈ U ∧
      ∀ w ∈ U, ∀ i j,
        (i=j → cutDifferential labels (labels i.castSucc) (ab i) w j ≠ 0) ∧
        (i≠j → cutDifferential labels (labels i.castSucc) (ab i) w j = 0) := by
  classical
  choose ab ha hb hc using fun i => exists_cut_isolating_interval v hinj hinside i
  let U : Set (Fin n → ℝ) := ⋂ i : Fin n,
    ({w | (ab i).val.1 < w i ∧ w i < (ab i).val.2} ∩
      ⋂ j : Fin n, ⋂ _ : j ≠ i, {w | w j < (ab i).val.1 ∨ (ab i).val.2 < w j})
  have hU : IsOpen U := by
    unfold U
    apply isOpen_iInter_of_finite
    intro i
    apply IsOpen.inter
    · exact (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
    · apply isOpen_iInter_of_finite
      intro j
      apply isOpen_iInter_of_finite
      intro _
      exact (isOpen_lt (continuous_apply j) continuous_const).union
        (isOpen_lt continuous_const (continuous_apply j))
  have hv : v ∈ U := by
    apply mem_iInter.mpr
    intro i
    refine ⟨⟨ha i,hb i⟩,?_⟩
    exact mem_iInter.mpr fun j => mem_iInter.mpr (hc i j)
  refine ⟨ab,U,hU,hv,?_⟩
  intro w hw i j
  obtain ⟨hin,hout⟩ := mem_iInter.mp hw i
  constructor
  · rintro rfl
    have hpos := smoothIntervalBump_pos _ _ _ hin.1 hin.2
    unfold cutDifferential
    simpa [Ne.symm (hreduced i)] using hpos.ne'
  · intro hij
    have hz := mem_iInter.mp (mem_iInter.mp hout j) hij.symm
    have hzero : smoothIntervalBump (ab i).val.1 (ab i).val.2 (w j)=0 := by
      apply smoothIntervalBump_zero
      intro h
      rcases hz with h' | h' <;> linarith
    simp [cutDifferential,hzero]

def wedgeMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n)) : ℝ := by
  classical
  exact if h : J.card = I.card then
    (Matrix.of (fun i j : Fin I.card => A (I.orderEmbOfFin rfl i) (J.orderEmbOfFin h j))).det
    else 0

theorem wedgeMinor_selector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n))
    (hd : ∀ i, A i i ≠ 0) (ho : ∀ i j, i ≠ j → A i j=0) :
    wedgeMinor A I J ≠ 0 ↔ J=I := by
  classical
  by_cases hJ : J=I
  · subst J
    refine iff_of_true ?_ rfl
    unfold wedgeMinor
    rw [dite_eq_left rfl]
    have heq : Matrix.of (fun i j : Fin I.card => A (I.orderEmbOfFin rfl i) (I.orderEmbOfFin rfl j)) =
        Matrix.diagonal (fun i : Fin I.card => A (I.orderEmbOfFin rfl i) (I.orderEmbOfFin rfl i)) := by
      ext i j
      by_cases h : i=j
      · subst j; simp
      · simp [h, ho _ _ (fun he => h ((I.orderEmbOfFin rfl).injective he))]
    rw [heq, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hd _
  · refine iff_of_false ?_ hJ
    intro h
    unfold wedgeMinor at h
    by_cases hc : J.card=I.card
    · rw [dite_eq_left hc] at h
      have hni : ¬ I ⊆ J := fun hi => hJ (Finset.eq_of_subset_of_card_le hi (by rw [hc])).symm
      obtain ⟨i, hiI, hiJ⟩ := Finset.not_subset.mp hni
      obtain ⟨k,hk⟩ := (I.orderIsoOfFin rfl).surjective ⟨i,hiI⟩
      have hk' : I.orderEmbOfFin rfl k=i := congrArg Subtype.val hk
      apply h
      apply Matrix.det_eq_zero_of_row_eq_zero k
      intro j
      change A (I.orderEmbOfFin rfl k) (J.orderEmbOfFin hc j)=0
      rw [hk']
      exact ho _ _ (fun he => hiJ (he ▸ J.orderEmbOfFin_mem hc j))
    · rw [dite_eq_right hc] at h
      exact h rfl

end Novikov.Sampling

end

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory
open Novikov.PathCalculus

abbrev PathTestIndex (G : Type*) := G × RationalTestInterval

def pathPairCoordinates {G : Type*} (p : Path G × Path G) :
    CylinderCoordinates (PathTestIndex G ⊕ PathTestIndex G) :=
  Sum.elim (pathTestCoordinates p.1) (pathTestCoordinates p.2)

theorem pathPairCoordinates_injective {G : Type*} :
    Function.Injective (pathPairCoordinates (G := G)) := by
  intro p q h
  apply Prod.ext
  · apply pathTestCoordinates_injective
    funext i
    exact congrFun h (Sum.inl i)
  · apply pathTestCoordinates_injective
    funext i
    exact congrFun h (Sum.inr i)

theorem pathPairCoordinates_measurable {G : Type*} :
    Measurable (pathPairCoordinates (G := G)) := by
  apply measurable_pi_iff.mpr
  rintro (i | i)
  · exact (measurable_pi_iff.mp (pathTestCoordinates_measurable (G := G)) i).comp measurable_fst
  · exact (measurable_pi_iff.mp (pathTestCoordinates_measurable (G := G)) i).comp measurable_snd

end Novikov.Sampling

namespace Novikov

open Set MeasureTheory MeasureTheory.VectorMeasure Sampling
open scoped VectorMeasure
open Novikov.PathCalculus

theorem separation_on_paths
    {G X D J : Type*} [Group G] [Countable G] [Countable J] [MeasurableSpace X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    (p : X → Path G × Path G) (hp : Measurable p)
    (η : J → X → ℝ) (T : J → Set (Path G × Path G))
    (hη : ∀ j, Measurable (η j)) (hT : ∀ j, MeasurableSet (T j))
    (hlocal : ∀ j, MeasurableEmbedding
      (fun x : {x // x ∈ p ⁻¹' T j ∩ {x | η j x ≠ 0}} => p x))
    (hcover : (⋃ j, p ⁻¹' T j ∩ {x | η j x ≠ 0}) = univ)
    (μ ν : VectorMeasure X D) (hi : ∀ j, (μ - ν).Integrable (η j))
    (htests : ∀ j, ∀ L : D →L[ℝ] ℝ, ∀ f ∈ cylinderPolynomials (PathTestIndex G ⊕ PathTestIndex G),
      ∫ᵛ x, f x ∂<•((((differentialMeasure (μ-ν) (η j)).map p).map pathPairCoordinates).mapRange
        (L : D →+ ℝ) L.continuous) = 0) :
    μ=ν := by
  exact separation_of_differential_tests p hp pathPairCoordinates pathPairCoordinates_measurable
    pathPairCoordinates_injective η T hη hT hlocal hcover μ ν hi htests

end Novikov

end
