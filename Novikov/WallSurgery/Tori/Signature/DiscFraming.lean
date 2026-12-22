module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Puncture
public import Novikov.HomotopySphere.PontryaginThom
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)
open HomotopySphere (IsParallelizable)
open HomotopySphere.EvenSurgery.Closing (Disc)

variable {m : ℕ}

def discInversion (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (2 / ‖x‖ ^ 2) • x

theorem norm_discInversion (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖discInversion x‖ = 2 / ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [discInversion]
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [discInversion, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem discInversion_discInversion (x : EuclideanSpace ℝ (Fin (m + 1))) :
    discInversion (discInversion x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [discInversion]
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [discInversion, norm_discInversion, discInversion, smul_smul]
  have e : 2 / (2 / ‖x‖) ^ 2 * (2 / ‖x‖ ^ 2) = 1 := by field_simp
  rw [e, one_smul]

theorem contDiffOn_discInversion :
    ContDiffOn ℝ ∞ (discInversion (m := m)) {0}ᶜ :=
  (contDiffOn_const.div (contDiff_norm_sq ℝ).contDiffOn fun _ hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 hx)).smul contDiffOn_id

variable {M : CompactManifold.{0} (closedModel (m + 1))} (d : Disc M)

def discProjection (z : M) : EuclideanSpace ℝ (Fin (m + 1)) :=
  open scoped Classical in
  if z ∈ range d.toFun then discInversion (d.inverse z) else 0

def discSection (x : EuclideanSpace ℝ (Fin (m + 1))) : M := d.toFun (discInversion x)

theorem discProjection_apply (x : EuclideanSpace ℝ (Fin (m + 1))) :
    discProjection d (d.toFun x) = discInversion x := by
  rw [discProjection, ite_eq_left (mem_range_self x), d.inverse_apply]

theorem discProjection_discSection (x : EuclideanSpace ℝ (Fin (m + 1))) :
    discProjection d (discSection d x) = x := by
  rw [discSection, discProjection_apply, discInversion_discInversion]

theorem apply_mem_core_iff (x : EuclideanSpace ℝ (Fin (m + 1))) :
    d.toFun x ∈ d.core ↔ 1 < ‖x‖ := by
  rw [Disc.core, mem_compl_iff, d.injective.mem_set_image, mem_closedBall_zero_iff, not_le]

theorem discSection_mem_core {x : EuclideanSpace ℝ (Fin (m + 1))} (h₀ : x ≠ 0) (h : ‖x‖ < 2) :
    discSection d x ∈ d.core := by
  rw [discSection, apply_mem_core_iff, norm_discInversion, one_lt_div (norm_pos_iff.2 h₀)]
  exact h

theorem norm_discProjection_lt {z : M} (hz : z ∈ d.core) : ‖discProjection d z‖ < 2 := by
  by_cases h : z ∈ range d.toFun
  · obtain ⟨x, rfl⟩ := h
    rw [apply_mem_core_iff] at hz
    rw [discProjection_apply, norm_discInversion, div_lt_iff₀ (by linarith)]
    linarith
  · rw [discProjection, ite_eq_right h, norm_zero]
    exact two_pos

theorem discSection_discProjection {z : M} (h : discProjection d z ≠ 0) :
    discSection d (discProjection d z) = z := by
  by_cases hz : z ∈ range d.toFun
  · obtain ⟨x, rfl⟩ := hz
    rw [discProjection_apply, discSection, discInversion_discInversion]
  · exact absurd (by rw [discProjection, ite_eq_right hz]) h

theorem contMDiffOn_discSection :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (closedModel (m + 1)) ∞ (discSection d)
      {0}ᶜ := by
  have h : ContMDiff (𝓡 (m + 1)) (closedModel (m + 1)) ∞ d.toFun := fun x =>
    (d.isSmoothOpenEmbedding.isLocalDiffeomorph x).contMDiffAt
  exact h.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2 contDiffOn_discInversion)

theorem contMDiffAt_discProjection {z : M} (hz : z ∈ d.core) (hr : z ∈ range d.toFun) :
    ContMDiffAt (closedModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞
      (discProjection d) z := by
  obtain ⟨x, rfl⟩ := hr
  have hx : x ≠ 0 := by
    rw [apply_mem_core_iff] at hz
    rintro rfl
    rw [norm_zero] at hz
    linarith
  have hopen : IsOpen (range d.toFun) := d.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have hi : ContMDiffAt (closedModel (m + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ d.inverse
      (d.toFun x) :=
    d.contMDiffOn_inverse.contMDiffAt (hopen.mem_nhds (mem_range_self x))
  have hs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ discInversion (d.inverse (d.toFun x)) := by
    rw [d.inverse_apply]
    exact (contDiffOn_discInversion.contDiffAt
      (isOpen_compl_singleton.mem_nhds hx)).contMDiffAt
  refine (hs.comp _ hi).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds (mem_range_self x)] with w hw
  exact ite_eq_left hw

theorem continuousOn_discProjection : ContinuousOn (discProjection d) d.core := by
  intro z hz
  by_cases hr : z ∈ range d.toFun
  · exact (contMDiffAt_discProjection d hz hr).continuousAt.continuousWithinAt
  refine (ContinuousAt.continuousWithinAt ?_)
  have h0 : discProjection d z = 0 := ite_eq_right hr
  rw [ContinuousAt, h0, Metric.tendsto_nhds]
  intro ε hε
  have hK : IsClosed (d.toFun '' closedBall 0 (2 / ε)) :=
    ((isCompact_closedBall _ _).image d.continuous).isClosed
  have hz' : z ∈ (d.toFun '' closedBall 0 (2 / ε))ᶜ := fun ⟨x, _, hx⟩ => hr ⟨x, hx⟩
  filter_upwards [hK.isOpen_compl.mem_nhds hz'] with w hw
  rw [dist_zero_right]
  by_cases hwr : w ∈ range d.toFun
  · obtain ⟨x, rfl⟩ := hwr
    rw [mem_compl_iff, d.injective.mem_set_image, mem_closedBall_zero_iff, not_le] at hw
    have hx : 0 < ‖x‖ := lt_trans (div_pos two_pos hε) hw
    rw [discProjection_apply, norm_discInversion, div_lt_iff₀ hx, mul_comm]
    exact (div_lt_iff₀ hε).1 hw
  · rw [discProjection, ite_eq_right hwr, norm_zero]
    exact hε

section Trivialization

def exteriorLift (z : M) : d.exterior := by
  classical
  exact show d.Exterior from
    if h : z ∈ (d.toFun '' ball 0 1)ᶜ then ⟨z, h⟩ else
      ⟨d.toFun (EuclideanSpace.single 0 1), (d.apply_mem_iff _).2 (by simp)⟩

theorem inclusion_exteriorLift {z : M} (hz : z ∈ d.core) : d.inclusion (exteriorLift d z) = z := by
  have h : z ∈ (d.toFun '' ball 0 1)ᶜ := d.core_subset hz
  classical
  change Subtype.val (dite _ _ _ : d.Exterior) = z
  rw [dite_eq_left h]

theorem contMDiffAt_exteriorLift {z : M} (hz : z ∈ d.core) :
    ContMDiffAt (closedModel (m + 1)) (manifoldModel (m + 1)) ∞ (exteriorLift d) z := by
  have val : ∀ w ∈ d.core, (show d.Exterior from exteriorLift d w).1 = w := fun w hw =>
    inclusion_exteriorLift d hw
  have cont : ContinuousAt (exteriorLift d) z := by
    refine ContinuousOn.continuousAt ?_ (d.isOpen_core.mem_nhds hz)
    refine (IsEmbedding.subtypeVal.continuousOn_iff
      (f := fun w => (show d.Exterior from exteriorLift d w))).2 ?_
    exact continuousOn_id.congr fun w hw => val w hw
  have hchart : chartAt (ManifoldHalfSpace (m + 1)) (exteriorLift d z) =
      d.interiorChart ⟨z, hz⟩ := by
    have h : (show d.Exterior from exteriorLift d z).1 ∈ d.core := (val z hz).symm ▸ hz
    refine (dite_eq_left h).trans (congrArg d.interiorChart (Subtype.ext (val z hz)))
  refine contMDiffAt_iff.2 ⟨cont, ?_⟩
  have smooth : ContDiffAt ℝ ∞
      (HomotopySphere.EvenSurgery.Closing.expShift (n := m))
      (extChartAt (closedModel (m + 1)) z z) :=
    HomotopySphere.EvenSurgery.Closing.contDiff_expShift.contDiffAt
  refine smooth.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hs : ContinuousAt (extChartAt (closedModel (m + 1)) z).symm
        (extChartAt (closedModel (m + 1)) z z) := continuousAt_extChartAt_symm z
    have hc : (extChartAt (closedModel (m + 1)) z).symm (extChartAt (closedModel (m + 1)) z z) = z :=
      extChartAt_to_inv z
    have h₁ : ∀ᶠ u in 𝓝 (extChartAt (closedModel (m + 1)) z z),
        (extChartAt (closedModel (m + 1)) z).symm u ∈ d.core :=
      hs.preimage_mem_nhds (by rw [hc]; exact d.isOpen_core.mem_nhds hz)
    have h₂ : ∀ᶠ u in 𝓝 (extChartAt (closedModel (m + 1)) z z),
        u ∈ (extChartAt (closedModel (m + 1)) z).target :=
      (isOpen_extChartAt_target z).mem_nhds (mem_extChartAt_target z)
    refine nhdsWithin_le_nhds ?_
    filter_upwards [h₁, h₂] with u hu hu'
    change (manifoldModel (m + 1)) (chartAt (ManifoldHalfSpace (m + 1)) (exteriorLift d z)
      (exteriorLift d ((extChartAt (closedModel (m + 1)) z).symm u))) = _
    rw [hchart]
    change (manifoldModel (m + 1)) ((manifoldModel (m + 1)).symm
      (HomotopySphere.EvenSurgery.Closing.expShift (chartAt (Fin (m + 1) → ℝ) z
        (show d.Exterior from exteriorLift d ((extChartAt (closedModel (m + 1)) z).symm u)).1))) = _
    rw [val _ hu]
    change ((manifoldModel (m + 1)).symm (HomotopySphere.EvenSurgery.Closing.expShift
      (chartAt (Fin (m + 1) → ℝ) z ((extChartAt (closedModel (m + 1)) z).symm u)))).1 = _
    rw [HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg
      (by rw [HomotopySphere.EvenSurgery.Closing.expShift_zero]; positivity)]
    exact congrArg _ ((extChartAt (closedModel (m + 1)) z).right_inv hu')
  · change (manifoldModel (m + 1)) (chartAt (ManifoldHalfSpace (m + 1)) (exteriorLift d z)
      (exteriorLift d ((extChartAt (closedModel (m + 1)) z).symm
        (extChartAt (closedModel (m + 1)) z z)))) = _
    rw [extChartAt_to_inv, hchart]
    change (manifoldModel (m + 1)) ((manifoldModel (m + 1)).symm
      (HomotopySphere.EvenSurgery.Closing.expShift (chartAt (Fin (m + 1) → ℝ) z
        (show d.Exterior from exteriorLift d z).1))) = _
    rw [val z hz]
    change ((manifoldModel (m + 1)).symm (HomotopySphere.EvenSurgery.Closing.expShift
      (chartAt (Fin (m + 1) → ℝ) z z))).1 = _
    rw [HomotopySphere.EvenSurgery.Closing.model_symm_of_nonneg
      (by rw [HomotopySphere.EvenSurgery.Closing.expShift_zero]; positivity)]
    rfl

theorem bijective_mfderiv_exteriorLift {z : M} (hz : z ∈ d.core) :
    Bijective (mfderiv (closedModel (m + 1)) (manifoldModel (m + 1)) (exteriorLift d) z) := by
  obtain ⟨smooth, bij⟩ := d.contMDiff_inclusion_and_bijective_mfderiv (exteriorLift d z)
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have chain := mfderiv_comp z (smooth.mdifferentiableAt h1)
    ((contMDiffAt_exteriorLift d hz).mdifferentiableAt h1)
  have eq : (d.inclusion ∘ exteriorLift d) =ᶠ[𝓝 z] id := by
    filter_upwards [d.isOpen_core.mem_nhds hz] with w hw
    exact inclusion_exteriorLift d hw
  rw [eq.mfderiv_eq, mfderiv_id] at chain
  have inj : Injective (mfderiv (closedModel (m + 1)) (manifoldModel (m + 1)) (exteriorLift d) z) := by
    intro a b h
    have ha := DFunLike.congr_fun chain a
    have hb := DFunLike.congr_fun chain b
    exact ha.trans ((congrArg (mfderiv (manifoldModel (m + 1)) (closedModel (m + 1)) d.inclusion
      (exteriorLift d z)) h).trans hb.symm)
  exact ⟨inj, (LinearMap.injective_iff_surjective
    (f := (show (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) from
      mfderiv (closedModel (m + 1)) (manifoldModel (m + 1)) (exteriorLift d) z).toLinearMap)).1 inj⟩

theorem exists_coreTrivialization (h : IsParallelizable d.exterior) :
    ∃ τ : M → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ),
      (∀ z ∈ d.core, Bijective (τ z)) ∧
      ContinuousOn (fun p : TangentBundle (closedModel (m + 1)) M =>
        τ p.proj (show Fin (m + 1) → ℝ from p.2)) {p | p.proj ∈ d.core} := by
  obtain ⟨Φ, hΦ, hΦl⟩ := h
  let L (x : d.exterior) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    (IsLinearMap.mk' _ (hΦl x)).toContinuousLinearMap
  have hΦL (x : d.exterior) (v : Fin (m + 1) → ℝ) : Φ ⟨x, v⟩ = (x, L x v) :=
    Prod.ext (hΦ _) rfl
  have Lbij (x : d.exterior) : Bijective (L x) := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · have e : Φ ⟨x, a⟩ = Φ ⟨x, b⟩ := (hΦL x a).trans (hab ▸ (hΦL x b).symm)
      exact congrArg (fun z : TangentBundle (manifoldModel (m + 1)) d.exterior =>
        (show Fin (m + 1) → ℝ from z.2)) (Φ.injective e)
    · obtain ⟨⟨w, v⟩, hw⟩ := Φ.surjective (x, y)
      have hwx : w = x := (hΦ ⟨w, v⟩).symm.trans (congrArg Prod.fst hw)
      subst hwx
      exact ⟨v, congrArg Prod.snd ((hΦL w v).symm.trans hw)⟩
  refine ⟨fun z => (L (exteriorLift d z)).comp
    (mfderiv (closedModel (m + 1)) (manifoldModel (m + 1)) (exteriorLift d) z),
    fun z hz => (Lbij _).comp (bijective_mfderiv_exteriorLift d hz), ?_⟩
  have smooth : ContMDiffOn (closedModel (m + 1)) (manifoldModel (m + 1)) ∞ (exteriorLift d)
      d.core := fun z hz => (contMDiffAt_exteriorLift d hz).contMDiffWithinAt
  have T := smooth.continuousOn_tangentMapWithin (by simp) d.isOpen_core.uniqueMDiffOn
  refine ((continuous_snd.comp Φ.continuous).comp_continuousOn T).congr fun p hp => ?_
  change _ = (Φ (tangentMapWithin (closedModel (m + 1)) (manifoldModel (m + 1)) (exteriorLift d)
    d.core p)).2
  rw [tangentMapWithin_eq_tangentMap (d.isOpen_core.uniqueMDiffWithinAt hp)
    ((contMDiffAt_exteriorLift d hp).mdifferentiableAt (by simp))]
  rfl

end Trivialization

section Rotation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def clutchCoordinate (c s : ℝ) (B : V →L[ℝ] V) : V × V →L[ℝ] V :=
  c • ContinuousLinearMap.fst ℝ V V + (s • B).comp (ContinuousLinearMap.snd ℝ V V)

def clutchInclusion (c s : ℝ) (A : V →L[ℝ] V) : V →L[ℝ] V × V :=
  (c • ContinuousLinearMap.id ℝ V).prod (s • A)

theorem clutchCoordinate_inclusion {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {A B : V →L[ℝ] V}
    (hBA : s ≠ 0 → ∀ x, B (A x) = x) (x : V) :
    clutchCoordinate c s B (clutchInclusion c s A x) = x := by
  change c • c • x + s • B (s • A x) = x
  rcases eq_or_ne s 0 with rfl | hs
  · have hc : c * c = 1 := by linear_combination h
    rw [zero_smul, add_zero, smul_smul, hc, one_smul]
  · rw [map_smul, hBA hs, smul_smul, smul_smul, ← add_smul,
      show c * c + s * s = 1 by linear_combination h, one_smul]

theorem rotation_left {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {A B : V →L[ℝ] V}
    (hBA : s ≠ 0 → ∀ x, B (A x) = x) (hAB : s ≠ 0 → ∀ x, A (B x) = x) (a b : V) :
    c • (c • (c • a + s • b) - s • B (-s • a + c • b)) +
          s • B (s • A (c • a + s • b) + c • (-s • a + c • b)) = c • a + s • b ∧
      -s • A (c • (c • a + s • b) - s • B (-s • a + c • b)) +
          c • (s • A (c • a + s • b) + c • (-s • a + c • b)) = -s • a + c • b := by
  set p := c • a + s • b
  set q := -s • a + c • b
  rcases eq_or_ne s 0 with hs | hs
  · have hc : c * c = 1 := by
      rw [hs] at h
      linear_combination h
    constructor <;> simp only [hs, zero_smul, neg_zero, add_zero, sub_zero, zero_add, smul_smul, hc,
      one_smul]
  · constructor
    · simp only [map_add, map_smul, hBA hs]
      linear_combination (norm := module) h • p
    · simp only [map_sub, map_smul, hAB hs]
      linear_combination (norm := module) h • q

theorem rotation_right {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {A B : V →L[ℝ] V}
    (hBA : s ≠ 0 → ∀ x, B (A x) = x) (hAB : s ≠ 0 → ∀ x, A (B x) = x) (β γ : V) :
    c • (c • (c • β + s • B γ) - s • (-s • A β + c • γ)) +
          s • (s • (c • β + s • B γ) + c • (-s • A β + c • γ)) = c • β + s • B γ ∧
      -s • (c • (c • β + s • B γ) - s • (-s • A β + c • γ)) +
          c • (s • (c • β + s • B γ) + c • (-s • A β + c • γ)) = -s • A β + c • γ ∧
      c • (c • β + s • B γ) - s • B (-s • A β + c • γ) = β ∧
      s • A (c • β + s • B γ) + c • (-s • A β + c • γ) = γ := by
  refine ⟨?_, ?_, ?_⟩
  · set p := c • β + s • B γ
    set q := -s • A β + c • γ
    linear_combination (norm := module) h • p
  · set p := c • β + s • B γ
    set q := -s • A β + c • γ
    linear_combination (norm := module) h • q
  · rcases eq_or_ne s 0 with hs | hs
    · have hc : c * c = 1 := by
        rw [hs] at h
        linear_combination h
      constructor <;> simp only [hs, zero_smul, neg_zero, add_zero, sub_zero, zero_add, smul_smul,
        hc, one_smul]
    · constructor
      · simp only [map_add, map_smul, hBA hs]
        linear_combination (norm := module) h • β
      · simp only [map_add, map_smul, hAB hs]
        linear_combination (norm := module) h • γ

end Rotation

theorem exists_discFraming (h : IsParallelizable d.exterior) :
    ∃ (P : (Fin (m + 1) → ℝ) →
        ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))
      (Φ : M → ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ]
        (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)),
      Continuous P ∧ (∀ v, (P v).comp (P v) = P v) ∧
      (∀ v, Module.finrank ℝ (LinearMap.range (P v).toLinearMap) = m + 1) ∧
      (∀ v, 1 / 2 ≤ ‖WithLp.toLp 2 v‖ → ∀ w, P v w = (0, w.2)) ∧
      ContinuousOn (fun p : TangentBundle (closedModel (m + 1)) M ×
          (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        Φ p.1.proj (show Fin (m + 1) → ℝ from p.1.2, p.2)) {p | p.1.proj ∈ d.core} ∧
      (∀ z ∈ d.core, ∀ μ w, Φ z (μ, P (WithLp.ofLp (discProjection d z)) w) = Φ z (μ, w)) ∧
      (∀ z ∈ d.core, BijOn (Φ z)
        {p | P (WithLp.ofLp (discProjection d z)) p.2 = p.2} univ) ∧
      (∀ x : Fin (m + 1) → ℝ, 1 / 2 ≤ ‖WithLp.toLp 2 x‖ → ‖WithLp.toLp 2 x‖ < 2 → ∀ ξ w,
        Φ (discSection d (WithLp.toLp 2 x))
          (mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1))
            (fun v => discSection d (WithLp.toLp 2 v)) x ξ, w) = (ξ, w.2)) ∧
      (0 < m → ∃ (F : (Fin (m + 1) → ℝ) →
            (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))
          (G : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)),
        Continuous F ∧ (∀ v, Injective (F v)) ∧ (∀ v x, P v (F v x) = F v x) ∧
          ∀ v, 1 / 2 ≤ ‖WithLp.toLp 2 v‖ →
            F v = (ContinuousLinearMap.inr ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)).comp (G v) ∧
              0 < (G v).det) := by
  obtain ⟨τ, τbij, τcont⟩ := exists_coreTrivialization d h
  let H : (Fin (m + 1) → ℝ) → M := fun v => discSection d (WithLp.toLp 2 v)
  let g : M → (Fin (m + 1) → ℝ) := fun z => WithLp.ofLp (discProjection d z)
  let r : (Fin (m + 1) → ℝ) → ℝ := fun v => ‖WithLp.toLp 2 v‖
  have rcont : Continuous r := (PiLp.continuous_toLp 2 _).norm
  have r0 (v : Fin (m + 1) → ℝ) (hv : 0 < r v) : v ≠ 0 := by
    rintro rfl
    simp [r] at hv
  have gH (v : Fin (m + 1) → ℝ) : g (H v) = v := by
    simp only [g, H, discProjection_discSection]
  have Hcore (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) (hv2 : r v < 2) : H v ∈ d.core :=
    discSection_mem_core d (fun e => hv (by simpa using congrArg WithLp.ofLp e)) hv2
  have Hg (z : M) (hz : g z ≠ 0) : H (g z) = z := by
    refine discSection_discProjection d fun e => hz ?_
    simp only [g, e, WithLp.ofLp_zero]
  have Hrange (z : M) (hz : g z ≠ 0) : z ∈ range d.toFun := by
    conv => enter [2]; rw [← Hg z hz]
    exact mem_range_self _
  have Hsmooth : ContMDiffOn 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) ∞ H {0}ᶜ := by
    have e : ContDiff ℝ ∞ fun v : Fin (m + 1) → ℝ => WithLp.toLp 2 v := PiLp.contDiff_toLp
    refine (contMDiffOn_discSection d).comp e.contMDiff.contMDiffOn fun v hv h => hv ?_
    simpa using congrArg WithLp.ofLp h
  have gsmooth : ContMDiffOn (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ g
      (d.core ∩ range d.toFun) := fun z hz => by
    have e : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin (m + 1)) => WithLp.ofLp v :=
      PiLp.contDiff_ofLp
    exact (e.contMDiff.contMDiffAt.comp z
      (contMDiffAt_discProjection d hz.1 hz.2)).contMDiffWithinAt
  have opencr : IsOpen (d.core ∩ range d.toFun) :=
    d.isOpen_core.inter d.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  let D : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := fun v =>
    mfderiv 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) H v
  let G : M → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := fun z =>
    mfderiv (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) g z
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have GD (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) (hc : H v ∈ d.core) (ξ : Fin (m + 1) → ℝ) :
      G (H v) (D v ξ) = ξ := by
    have hr : H v ∈ range d.toFun := Hrange _ (by rwa [gH])
    have a : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) H v :=
      (Hsmooth.contMDiffAt (isOpen_compl_singleton.mem_nhds hv)).mdifferentiableAt h1
    have b : MDifferentiableAt (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) g (H v) :=
      (gsmooth.contMDiffAt (opencr.mem_nhds ⟨hc, hr⟩)).mdifferentiableAt h1
    have chain := mfderiv_comp v b a
    rw [show g ∘ H = id from funext gH, mfderiv_id] at chain
    exact (DFunLike.congr_fun chain ξ).symm
  have Dbij (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) (hc : H v ∈ d.core) : Bijective (D v) := by
    have inj : Injective (D v) := LeftInverse.injective (g := G (H v)) (GD v hv hc)
    exact ⟨inj, (LinearMap.injective_iff_surjective (f := (D v).toLinearMap)).1 inj⟩
  have DG (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) (hc : H v ∈ d.core) (μ : Fin (m + 1) → ℝ) :
      D v (G (H v) μ) = μ := by
    obtain ⟨ξ, rfl⟩ := (Dbij v hv hc).2 μ
    rw [GD v hv hc]
  let half : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun v => (2 * r v)⁻¹ • v
  have rhalf (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) : r (half v) = 1 / 2 := by
    have p : 0 < r v := norm_pos_iff.2 fun e => hv (by simpa using congrArg WithLp.ofLp e)
    change ‖WithLp.toLp 2 ((2 * r v)⁻¹ • v)‖ = 1 / 2
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    change (2 * r v)⁻¹ * r v = 1 / 2
    field_simp
  have halfne (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) : half v ≠ 0 :=
    r0 _ (by rw [rhalf v hv]; norm_num)
  have halfcore (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) : H (half v) ∈ d.core :=
    Hcore _ (halfne v hv) (by rw [rhalf v hv]; norm_num)
  let A : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := fun v =>
    (τ (H (half v))).comp (D (half v))
  let B : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) := fun v =>
    Ring.inverse (A v)
  have Aunit (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) : IsUnit (A v) :=
    ContinuousLinearMap.isUnit_iff_bijective.2
      ((τbij _ (halfcore v hv)).comp (Dbij _ (halfne v hv) (halfcore v hv)))
  have BA (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) (x : Fin (m + 1) → ℝ) : B v (A v x) = x :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel (A v) (Aunit v hv)) x
  have AB (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) (x : Fin (m + 1) → ℝ) : A v (B v x) = x :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (A v) (Aunit v hv)) x
  have Acont : ContinuousOn A {0}ᶜ := by
    refine continuousOn_clm_apply.2 fun ξ => ?_
    have halfcont : ContinuousOn half {0}ᶜ := by
      refine ((continuousOn_const.mul rcont.continuousOn).inv₀ fun v hv => ?_).smul continuousOn_id
      exact mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 fun e =>
        hv (by simpa using congrArg WithLp.ofLp e))
    have T := Hsmooth.continuousOn_tangentMapWithin (by simp) isOpen_compl_singleton.uniqueMDiffOn
    let lift : (Fin (m + 1) → ℝ) → TangentBundle 𝓘(ℝ, Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ) :=
      fun v => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (m + 1) → ℝ)).symm (half v, ξ)
    have liftcont : ContinuousOn lift {0}ᶜ :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (m + 1) → ℝ)).symm.continuous.comp_continuousOn
        (halfcont.prodMk continuousOn_const)
    have T' := T.comp liftcont fun v hv => halfne v hv
    have val (v : Fin (m + 1) → ℝ) (hv : v ∈ ({0}ᶜ : Set (Fin (m + 1) → ℝ))) :
        tangentMapWithin 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) H {0}ᶜ (lift v) =
          ⟨H (half v), D (half v) ξ⟩ := by
      rw [tangentMapWithin_eq_tangentMap (isOpen_compl_singleton.uniqueMDiffWithinAt
        (show (lift v).proj ∈ ({0}ᶜ : Set (Fin (m + 1) → ℝ)) from halfne v hv))
        ((Hsmooth.contMDiffAt (isOpen_compl_singleton.mem_nhds (halfne v hv))).mdifferentiableAt
          h1)]
      rfl
    refine (τcont.comp T' fun v hv => ?_).congr fun v hv => ?_
    · change (tangentMapWithin 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) H {0}ᶜ
        (lift v)).proj ∈ d.core
      rw [val v hv]
      exact halfcore v hv
    · change _ = τ (tangentMapWithin 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) H {0}ᶜ
        (lift v)).proj (tangentMapWithin 𝓘(ℝ, Fin (m + 1) → ℝ) (closedModel (m + 1)) H {0}ᶜ
        (lift v)).2
      rw [val v hv]
      rfl
  have Bcont : ContinuousOn B {0}ᶜ := fun v hv => by
    obtain ⟨u, hu⟩ := Aunit v hv
    have i : ContinuousAt Ring.inverse (A v) := hu ▸ NormedRing.inverse_continuousAt u
    exact (i.comp (Acont.continuousAt (isOpen_compl_singleton.mem_nhds hv))).continuousWithinAt
  let θ : (Fin (m + 1) → ℝ) → ℝ := fun v => Real.pi / 2 * max 0 (min 1 (4 * r v - 1))
  have θcont : Continuous θ :=
    continuous_const.mul (continuous_const.max
      (continuous_const.min ((continuous_const.mul rcont).sub continuous_const)))
  let c : (Fin (m + 1) → ℝ) → ℝ := fun v => Real.cos (θ v)
  let s : (Fin (m + 1) → ℝ) → ℝ := fun v => Real.sin (θ v)
  have ccont : Continuous c := Real.continuous_cos.comp θcont
  have scont : Continuous s := Real.continuous_sin.comp θcont
  have cs (v : Fin (m + 1) → ℝ) : c v ^ 2 + s v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have szero (v : Fin (m + 1) → ℝ) (hv : r v ≤ 1 / 4) : s v = 0 := by
    have e : max 0 (min 1 (4 * r v - 1)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    simp only [s, θ, e, mul_zero, Real.sin_zero]
  have sne (v : Fin (m + 1) → ℝ) (hv : s v ≠ 0) : v ≠ 0 :=
    r0 v (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (not_le.1 fun h => hv (szero v h)))
  have half_angle (v : Fin (m + 1) → ℝ) (hv : 1 / 2 ≤ r v) : c v = 0 ∧ s v = 1 := by
    have e : max 0 (min 1 (4 * r v - 1)) = 1 := by
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp only [c, s, θ, e, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, and_self]
  have smulcont (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))
      (hF : ContinuousOn F {0}ᶜ) : Continuous fun v => s v • F v := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    by_cases hv : v = 0
    · have e : (fun v => s v • F v) =ᶠ[𝓝 v] fun _ => 0 := by
        have o : IsOpen {w | r w < 1 / 4} := isOpen_lt rcont continuous_const
        have m0 : v ∈ {w | r w < 1 / 4} := by
          change r v < 1 / 4
          rw [hv]
          simp [r]
        filter_upwards [o.mem_nhds m0] with w hw
        rw [szero w (le_of_lt hw), zero_smul]
      exact continuousAt_const.congr e.symm
    · exact scont.continuousAt.smul (hF.continuousAt (isOpen_compl_singleton.mem_nhds hv))
  have sAcont : Continuous fun v => s v • A v := smulcont A Acont
  have sBcont : Continuous fun v => s v • B v := smulcont B Bcont
  let P : (Fin (m + 1) → ℝ) →
      ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ] (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) :=
    fun v => (clutchInclusion (c v) (s v) (A v)).comp (clutchCoordinate (c v) (s v) (B v))
  have CI (v : Fin (m + 1) → ℝ) (x : Fin (m + 1) → ℝ) :
      clutchCoordinate (c v) (s v) (B v) (clutchInclusion (c v) (s v) (A v) x) = x :=
    clutchCoordinate_inclusion (cs v) (fun hs => BA v (sne v hs)) x
  have Pout (v : Fin (m + 1) → ℝ) (hv : 1 / 2 ≤ r v) (w : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
      P v w = (0, w.2) := by
    obtain ⟨hc, hs⟩ := half_angle v hv
    have ne : v ≠ 0 := r0 v (lt_of_lt_of_le (by norm_num) hv)
    change (c v • (c v • w.1 + s v • B v w.2), s v • A v (c v • w.1 + s v • B v w.2)) = _
    simp only [hc, hs, zero_smul, one_smul, zero_add, AB v ne]
  let inner : M → ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →
      (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := fun z p =>
    let v := g z
    let a := τ z p.1
    let b := c v • p.2.1 + (s v • B v) p.2.2
    let a' := c v • a + s v • b
    let b' := -s v • a + c v • b
    (c v • a' - (s v • B v) b', (s v • A v) a' + c v • b')
  let Φin : M → ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ]
      (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := fun z =>
    let v := g z
    let a := (τ z).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ)
      ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))
    let b := (clutchCoordinate (c v) (s v) (B v)).comp
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ)
        ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))
    let a' := c v • a + s v • b
    let b' := -s v • a + c v • b
    (c v • a' - (s v • B v).comp b').prod ((s v • A v).comp a' + c v • b')
  let Φout : M → ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ]
      (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := fun z =>
    ((G z).comp (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ)
      ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ)
          ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ))))
  let Φ : M → ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) →L[ℝ]
      (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) := fun z =>
    if r (g z) ≤ 1 / 2 then Φin z else Φout z
  have Φin_apply (z : M) (p) : Φin z p = inner z p := rfl
  have match_half (z : M) (hz : z ∈ d.core) (e : r (g z) = 1 / 2) (p) : Φin z p = Φout z p := by
    obtain ⟨hc, hs⟩ := half_angle (g z) e.ge
    have ne : g z ≠ 0 := r0 _ (by rw [e]; norm_num)
    have halfg : half (g z) = g z := by
      change (2 * r (g z))⁻¹ • g z = g z
      rw [e, show (2 * (1 / 2 : ℝ))⁻¹ = 1 by norm_num, one_smul]
    have Hz : H (g z) = z := Hg z ne
    have hc' : H (g z) ∈ d.core := Hz.symm ▸ hz
    have Az (x : Fin (m + 1) → ℝ) : A (g z) x = τ z (D (g z) x) := by
      change τ (H (half (g z))) (D (half (g z)) x) = _
      rw [halfg, Hz]
    have τμ : τ z p.1 = A (g z) (G z p.1) := by
      rw [Az]
      have e := DG (g z) ne hc' p.1
      rw [Hz] at e
      rw [e]
    rw [Φin_apply]
    change inner z p = (G z p.1, p.2.2)
    simp only [inner, hc, hs, zero_smul, one_smul, zero_add, neg_smul, zero_sub, add_zero,
      map_neg, neg_neg]
    rw [τμ, BA _ ne, AB _ ne]
  have outer (z : M) (hz : z ∈ d.core) (e : 1 / 2 ≤ r (g z)) (p) : Φ z p = (G z p.1, p.2.2) := by
    change (if r (g z) ≤ 1 / 2 then Φin z else Φout z) p = _
    split_ifs with h
    · exact match_half z hz (le_antisymm h e) p
    · rfl
  have inside (z : M) (e : r (g z) ≤ 1 / 2) (p) : Φ z p = inner z p := by
    change (if r (g z) ≤ 1 / 2 then Φin z else Φout z) p = _
    rw [ite_eq_left e]
    rfl
  have Pcont : Continuous P := by
    have ℓcont : Continuous fun v => clutchCoordinate (c v) (s v) (B v) :=
      (ccont.smul continuous_const).add (sBcont.clm_comp continuous_const)
    have e : P = fun v => ((c v • clutchCoordinate (c v) (s v) (B v)).prod
        ((s v • A v).comp (clutchCoordinate (c v) (s v) (B v)))) := by
      funext v
      rfl
    rw [e]
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      ((ccont.smul ℓcont).prodMk (sAcont.clm_comp ℓcont))
  refine ⟨P, Φ, Pcont, fun v => ?_, fun v => ?_, Pout, ?_, fun z hz μ w => ?_, fun z hz => ?_,
    fun x hx hx2 ξ w => ?_, fun hm => ?_⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    change clutchInclusion (c v) (s v) (A v) (clutchCoordinate (c v) (s v) (B v)
      (clutchInclusion (c v) (s v) (A v) (clutchCoordinate (c v) (s v) (B v) w))) = _
    rw [CI]
    rfl
  · have range_eq : LinearMap.range (P v).toLinearMap =
        LinearMap.range (clutchInclusion (c v) (s v) (A v)).toLinearMap := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        exact ⟨_, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨clutchInclusion (c v) (s v) (A v) x,
          congrArg (clutchInclusion (c v) (s v) (A v)) (CI v x)⟩
    rw [range_eq, LinearMap.finrank_range_of_inj
      (f := (clutchInclusion (c v) (s v) (A v)).toLinearMap) (LeftInverse.injective (CI v)),
      Module.finrank_fin_fun]
  · rw [continuousOn_iff_continuous_domRestrict]
    let S := {p : TangentBundle (closedModel (m + 1)) M × (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) |
      p.1.proj ∈ d.core}
    have base : Continuous fun p : S => p.1.1.proj :=
      (FiberBundle.continuous_proj _ _).comp (continuous_fst.comp continuous_subtype_val)
    have gc : Continuous fun p : S => g p.1.1.proj := by
      refine (PiLp.continuous_ofLp 2 _).comp ?_
      exact (continuousOn_discProjection d).comp_continuous base fun p => p.2
    have τc : Continuous fun p : S => τ p.1.1.proj (show Fin (m + 1) → ℝ from p.1.1.2) :=
      τcont.comp_continuous (continuous_fst.comp continuous_subtype_val) fun p => p.2
    have w1 : Continuous fun p : S => p.1.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have w2 : Continuous fun p : S => p.1.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have innerc : Continuous fun p : S =>
        inner p.1.1.proj (show Fin (m + 1) → ℝ from p.1.1.2, p.1.2) := by
      have cc : Continuous fun p : S => c (g p.1.1.proj) := ccont.comp gc
      have sc : Continuous fun p : S => s (g p.1.1.proj) := scont.comp gc
      have sA : Continuous fun p : S => s (g p.1.1.proj) • A (g p.1.1.proj) := sAcont.comp gc
      have sB : Continuous fun p : S => s (g p.1.1.proj) • B (g p.1.1.proj) := sBcont.comp gc
      have b := (cc.smul w1).add (sB.clm_apply w2)
      have a' := (cc.smul τc).add (sc.smul b)
      have b' := (sc.neg.smul τc).add (cc.smul b)
      exact ((cc.smul a').sub (sB.clm_apply b')).prodMk ((sA.clm_apply a').add (cc.smul b'))
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    have rc : Continuous fun p : S => r (g p.1.1.proj) := rcont.comp gc
    have goal : ContinuousAt (fun p : S => if r (g p.1.1.proj) ≤ 1 / 2 then
        inner p.1.1.proj (show Fin (m + 1) → ℝ from p.1.1.2, p.1.2) else
        (G p.1.1.proj (show Fin (m + 1) → ℝ from p.1.1.2), p.1.2.2)) p₀ := by
      have outerc (h : 1 / 4 < r (g p₀.1.1.proj)) : ContinuousAt (fun p : S =>
          (G p.1.1.proj (show Fin (m + 1) → ℝ from p.1.1.2), p.1.2.2)) p₀ := by
        refine ContinuousAt.prodMk ?_ w2.continuousAt
        let U : Set S := {p | 1 / 4 < r (g p.1.1.proj)}
        have Uo : IsOpen U := isOpen_lt continuous_const rc
        have mem (p : S) (hp : p ∈ U) : p.1.1.proj ∈ d.core ∩ range d.toFun :=
          ⟨p.2, Hrange _ (r0 _ (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hp))⟩
        have T := gsmooth.continuousOn_tangentMapWithin (by simp) opencr.uniqueMDiffOn
        have T' : ContinuousOn (fun p : S => tangentMapWithin (closedModel (m + 1))
            𝓘(ℝ, Fin (m + 1) → ℝ) g (d.core ∩ range d.toFun) p.1.1) U :=
          T.comp (continuous_fst.comp continuous_subtype_val).continuousOn mem
        have T'' := ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
          𝓘(ℝ, Fin (m + 1) → ℝ)).continuous).comp_continuousOn T')
        refine (T''.congr fun p hp => ?_).continuousAt (Uo.mem_nhds h)
        change _ = (tangentMapWithin (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) g
          (d.core ∩ range d.toFun) p.1.1).2
        rw [tangentMapWithin_eq_tangentMap (opencr.uniqueMDiffWithinAt (mem p hp))
          ((gsmooth.contMDiffAt (opencr.mem_nhds (mem p hp))).mdifferentiableAt h1)]
        rfl
      rcases lt_trichotomy (r (g p₀.1.1.proj)) (1 / 2) with h | h | h
      · refine innerc.continuousAt.congr ?_
        filter_upwards [(isOpen_lt rc continuous_const).mem_nhds h] with p hp
        rw [ite_eq_left (le_of_lt hp)]
      · unfold ContinuousAt
        beta_reduce
        refine Filter.Tendsto.if' ?_ ?_
        · rw [ite_eq_left h.le]
          exact innerc.continuousAt
        · rw [ite_eq_left h.le]
          have e : inner p₀.1.1.proj (show Fin (m + 1) → ℝ from p₀.1.1.2, p₀.1.2) =
              (G p₀.1.1.proj (show Fin (m + 1) → ℝ from p₀.1.1.2), p₀.1.2.2) :=
            match_half _ p₀.2 h (show Fin (m + 1) → ℝ from p₀.1.1.2, p₀.1.2)
          rw [e]
          exact outerc (by rw [h]; norm_num)
      · refine (outerc (lt_trans (by norm_num) h)).congr ?_
        filter_upwards [(isOpen_lt continuous_const rc).mem_nhds h] with p hp
        rw [ite_eq_right (not_le.2 hp)]
    refine goal.congr (Eventually.of_forall fun p => ?_)
    change (if r (g p.1.1.proj) ≤ 1 / 2 then
        inner p.1.1.proj (show Fin (m + 1) → ℝ from p.1.1.2, p.1.2) else
        (G p.1.1.proj (show Fin (m + 1) → ℝ from p.1.1.2), p.1.2.2)) =
      (if r (g p.1.1.proj) ≤ 1 / 2 then Φin p.1.1.proj else Φout p.1.1.proj)
        (show Fin (m + 1) → ℝ from p.1.1.2, p.1.2)
    split_ifs <;> rfl
  · change Φ z (μ, P (g z) w) = Φ z (μ, w)
    rcases le_or_gt (r (g z)) (1 / 2) with e | e
    · rw [inside z e, inside z e]
      have b : c (g z) • (P (g z) w).1 + (s (g z) • B (g z)) (P (g z) w).2 =
          c (g z) • w.1 + (s (g z) • B (g z)) w.2 :=
        CI (g z) (clutchCoordinate (c (g z)) (s (g z)) (B (g z)) w)
      simp only [inner, b]
    · rw [outer z hz e.le, outer z hz e.le, Pout _ e.le]
  · change BijOn (Φ z) {p | P (g z) p.2 = p.2} univ
    refine ⟨fun _ _ => mem_univ _, fun p hp q hq e => ?_, fun y _ => ?_⟩
    · rcases le_or_gt (r (g z)) (1 / 2) with h | h
      · rw [inside z h, inside z h] at e
        have hBA : s (g z) ≠ 0 → ∀ x, B (g z) (A (g z) x) = x := fun hs => BA _ (sne _ hs)
        have hAB : s (g z) ≠ 0 → ∀ x, A (g z) (B (g z) x) = x := fun hs => AB _ (sne _ hs)
        set b₁ := c (g z) • p.2.1 + (s (g z) • B (g z)) p.2.2 with hb₁
        set b₂ := c (g z) • q.2.1 + (s (g z) • B (g z)) q.2.2 with hb₂
        have L₁ := rotation_left (cs (g z)) hBA hAB (τ z p.1) b₁
        have L₂ := rotation_left (cs (g z)) hBA hAB (τ z q.1) b₂
        have e₁ := congrArg Prod.fst e
        have e₂ := congrArg Prod.snd e
        change c (g z) • (c (g z) • τ z p.1 + s (g z) • b₁) -
            s (g z) • B (g z) (-s (g z) • τ z p.1 + c (g z) • b₁) =
          c (g z) • (c (g z) • τ z q.1 + s (g z) • b₂) -
            s (g z) • B (g z) (-s (g z) • τ z q.1 + c (g z) • b₂) at e₁
        change s (g z) • A (g z) (c (g z) • τ z p.1 + s (g z) • b₁) +
            c (g z) • (-s (g z) • τ z p.1 + c (g z) • b₁) =
          s (g z) • A (g z) (c (g z) • τ z q.1 + s (g z) • b₂) +
            c (g z) • (-s (g z) • τ z q.1 + c (g z) • b₂) at e₂
        have ea : c (g z) • τ z p.1 + s (g z) • b₁ = c (g z) • τ z q.1 + s (g z) • b₂ := by
          rw [← L₁.1, ← L₂.1, e₁, e₂]
        have eb : -s (g z) • τ z p.1 + c (g z) • b₁ = -s (g z) • τ z q.1 + c (g z) • b₂ := by
          rw [← L₁.2, ← L₂.2, e₁, e₂]
        have back (a b : Fin (m + 1) → ℝ) :
            a = c (g z) • (c (g z) • a + s (g z) • b) - s (g z) • (-s (g z) • a + c (g z) • b) ∧
            b = s (g z) • (c (g z) • a + s (g z) • b) + c (g z) • (-s (g z) • a + c (g z) • b) := by
          have h := cs (g z)
          constructor
          · linear_combination (norm := module) -(h • a)
          · linear_combination (norm := module) -(h • b)
        have a_eq : τ z p.1 = τ z q.1 := by
          rw [(back (τ z p.1) b₁).1, (back (τ z q.1) b₂).1, ea, eb]
        have b_eq : b₁ = b₂ := by
          rw [(back (τ z p.1) b₁).2, (back (τ z q.1) b₂).2, ea, eb]
        refine Prod.ext ((τbij z hz).1 a_eq) ?_
        calc p.2 = P (g z) p.2 := hp.symm
          _ = clutchInclusion (c (g z)) (s (g z)) (A (g z)) b₁ := rfl
          _ = clutchInclusion (c (g z)) (s (g z)) (A (g z)) b₂ := by rw [b_eq]
          _ = P (g z) q.2 := rfl
          _ = q.2 := hq
      · rw [outer z hz h.le, outer z hz h.le] at e
        have ne : g z ≠ 0 := r0 _ (lt_trans (by norm_num) h)
        have Hz : H (g z) = z := Hg z ne
        have hc' : H (g z) ∈ d.core := Hz.symm ▸ hz
        have μeq : p.1 = q.1 := by
          have a := DG (g z) ne hc' p.1
          have b := DG (g z) ne hc' q.1
          rw [Hz] at a b
          rw [← a, ← b]
          exact congrArg (D (g z)) (congrArg Prod.fst e)
        refine Prod.ext μeq ?_
        rw [← hp.out, ← hq.out, Pout _ h.le, Pout _ h.le]
        exact Prod.ext rfl (congrArg Prod.snd e :)
    · rcases le_or_gt (r (g z)) (1 / 2) with h | h
      · have hBA : s (g z) ≠ 0 → ∀ x, B (g z) (A (g z) x) = x := fun hs => BA _ (sne _ hs)
        have hAB : s (g z) ≠ 0 → ∀ x, A (g z) (B (g z) x) = x := fun hs => AB _ (sne _ hs)
        have R := rotation_right (cs (g z)) hBA hAB y.1 y.2
        set a' := c (g z) • y.1 + s (g z) • B (g z) y.2
        set b' := -s (g z) • A (g z) y.1 + c (g z) • y.2
        obtain ⟨μ, hμ⟩ := (τbij z hz).2 (c (g z) • a' - s (g z) • b')
        set b := s (g z) • a' + c (g z) • b' with hb
        refine ⟨(μ, clutchInclusion (c (g z)) (s (g z)) (A (g z)) b), ?_, ?_⟩
        · exact congrArg (clutchInclusion (c (g z)) (s (g z)) (A (g z))) (CI (g z) b)
        · rw [inside z h]
          have eb : c (g z) • (clutchInclusion (c (g z)) (s (g z)) (A (g z)) b).1 +
              (s (g z) • B (g z)) (clutchInclusion (c (g z)) (s (g z)) (A (g z)) b).2 = b :=
            CI (g z) b
          simp only [inner, eb, hμ]
          change (c (g z) • (c (g z) • (c (g z) • a' - s (g z) • b') + s (g z) • b) -
              s (g z) • B (g z) (-s (g z) • (c (g z) • a' - s (g z) • b') + c (g z) • b),
            s (g z) • A (g z) (c (g z) • (c (g z) • a' - s (g z) • b') + s (g z) • b) +
              c (g z) • (-s (g z) • (c (g z) • a' - s (g z) • b') + c (g z) • b)) = y
          rw [R.1, R.2.1]
          exact Prod.ext R.2.2.1 R.2.2.2
      · have ne : g z ≠ 0 := r0 _ (lt_trans (by norm_num) h)
        have Hz : H (g z) = z := Hg z ne
        have hc' : H (g z) ∈ d.core := Hz.symm ▸ hz
        refine ⟨(D (g z) y.1, (0, y.2)), Pout _ h.le _, ?_⟩
        rw [outer z hz h.le]
        have a := GD (g z) ne hc' y.1
        rw [Hz] at a
        exact Prod.ext a rfl
  · have ne : x ≠ 0 := r0 x (lt_of_lt_of_le (by norm_num) hx)
    have hc : H x ∈ d.core := Hcore x ne hx2
    have e : 1 / 2 ≤ r (g (H x)) := by rw [gH]; exact hx
    change Φ (H x) (D x ξ, w) = (ξ, w.2)
    rw [outer _ hc e]
    exact Prod.ext (GD x ne hc ξ) rfl
  · set v₀ : Fin (m + 1) → ℝ := Pi.single 0 1 with hv₀
    have ne₀ : v₀ ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
    have detne (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) : (A v).det ≠ 0 :=
      (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (A v).toLinearMap
        (ContinuousLinearMap.isUnit_iff_bijective.1 (Aunit v hv)))).ne_zero
    have conn : IsPreconnected ({0}ᶜ : Set (Fin (m + 1) → ℝ)) := by
      refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
      rw [rank_fin_fun]
      exact_mod_cast (by omega : 1 < m + 1)
    have same (v : Fin (m + 1) → ℝ) (hv : v ≠ 0) : 0 < (A v).det * (A v₀).det := by
      have dc : ContinuousOn (fun w => (A w).det) {0}ᶜ :=
        ContinuousLinearMap.continuous_det.comp_continuousOn Acont
      have no : (0 : ℝ) ∉ (fun w => (A w).det) '' {0}ᶜ := fun ⟨w, hw, e⟩ => detne w hw e
      rcases lt_or_gt_of_ne (detne v hv) with h | h <;>
        rcases lt_or_gt_of_ne (detne v₀ ne₀) with h₀ | h₀
      · exact mul_pos_of_neg_of_neg h h₀
      · exact absurd (conn.intermediate_value hv ne₀ dc ⟨h.le, h₀.le⟩) no
      · exact absurd (conn.intermediate_value ne₀ hv dc ⟨h₀.le, h.le⟩) no
      · exact mul_pos h h₀
    have inv : (A v₀).det * (B v₀).det = 1 := by
      have e : (A v₀).toLinearMap ∘ₗ (B v₀).toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => AB v₀ ne₀ x
      have h := congrArg LinearMap.det e
      rwa [LinearMap.det_comp, LinearMap.det_id] at h
    refine ⟨fun v => (clutchInclusion (c v) (s v) (A v)).comp (B v₀),
      fun v => (A v).comp (B v₀), ?_, fun v => ?_, fun v x => ?_, fun v hv => ?_⟩
    · have e : (fun v => clutchInclusion (c v) (s v) (A v)) = fun v =>
          (c v • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)).prod (s v • A v) := rfl
      have h : Continuous fun v => clutchInclusion (c v) (s v) (A v) := by
        rw [e]
        exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
          ((ccont.smul continuous_const).prodMk sAcont)
      exact h.clm_comp continuous_const
    · exact (LeftInverse.injective (CI v)).comp
        (LeftInverse.injective (g := A v₀) fun x => AB v₀ ne₀ x)
    · exact congrArg (clutchInclusion (c v) (s v) (A v)) (CI v (B v₀ x))
    · obtain ⟨hc, hs⟩ := half_angle v hv
      have ne : v ≠ 0 := r0 v (lt_of_lt_of_le (by norm_num) hv)
      refine ⟨ContinuousLinearMap.ext fun x => ?_, ?_⟩
      · change (c v • B v₀ x, s v • A v (B v₀ x)) = (0, A v (B v₀ x))
        rw [hc, hs, zero_smul, one_smul]
      · change 0 < LinearMap.det ((A v).toLinearMap ∘ₗ (B v₀).toLinearMap)
        rw [LinearMap.det_comp]
        change 0 < (A v).det * (B v₀).det
        have h : ((A v).det * (B v₀).det) * ((A v₀).det * (A v₀).det) =
            (A v).det * (A v₀).det := by
          linear_combination ((A v).det * (A v₀).det) * inv
        exact pos_of_mul_pos_left (h.symm ▸ same v ne) (mul_self_nonneg _)

end Novikov.WallSurgery.Tori
