module

public import Novikov.StableHomeomorphism.Bounded
public import OAI.GeometricTopology.Schoenflies.Recognition
public import OAI.AlgebraicTopology.OpenCell.CompactEngulfing
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section

open Set Filter Topology Metric Function Bornology
open OAI.GeometricTopology.Schoenflies
open OAI.AlgebraicTopology.OpenCell

namespace Novikov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Bicollar (E : Type*) [NormedAddCommGroup E] :=
  sphere (0 : E) 1 × Ioo (-1 : ℝ) 1

def bicollarPoint (s : sphere (0 : E) 1) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : Bicollar E :=
  (s, ⟨t, ht⟩)

def middleSphere (h : Bicollar E → E) : Set E :=
  h '' {p | (p.2 : ℝ) = 0}

def clampTime (t : ℝ) : ℝ := max (-(1 / 2)) (min (1 / 2) t)

theorem continuous_clampTime : Continuous clampTime :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampTime_of_mem {t : ℝ} (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1 / 2) : clampTime t = t := by
  rw [clampTime, min_eq_right h2, max_eq_right h1]

theorem clampTime_of_le {t : ℝ} (h : t ≤ -(1 / 2)) : clampTime t = -(1 / 2) := by
  rw [clampTime, max_eq_left (le_trans (min_le_right _ _) h)]

theorem clampTime_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : clampTime t = 1 / 2 := by
  rw [clampTime, min_eq_left h, max_eq_right (by norm_num)]

section Collar

variable {h : Bicollar E → E} (hh : IsOpenEmbedding h) [ProperSpace E]

include hh

omit [NormedSpace ℝ E] in
theorem isCompact_image_strip {a b : ℝ} (ha : -1 < a) (hb : b < 1) :
    IsCompact (h '' {p | (p.2 : ℝ) ∈ Icc a b}) := by
  refine IsCompact.image ?_ hh.continuous
  have hI : IsCompact (Subtype.val ⁻¹' Icc a b : Set (Ioo (-1 : ℝ) 1)) := by
    refine IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc ?_
    rw [Subtype.range_coe]
    exact fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have he : {p : Bicollar E | (p.2 : ℝ) ∈ Icc a b} =
      univ ×ˢ (Subtype.val ⁻¹' Icc a b : Set (Ioo (-1 : ℝ) 1)) :=
    Set.ext fun p => ⟨fun hp => ⟨mem_univ _, hp⟩, fun hp => hp.2⟩
  rw [he]
  exact isCompact_univ.prod hI

omit [NormedSpace ℝ E] in
theorem isCompact_middleSphere : IsCompact (middleSphere h) := by
  have he : {p : Bicollar E | (p.2 : ℝ) = 0} = {p | (p.2 : ℝ) ∈ Icc (0 : ℝ) 0} := by
    ext p
    simp [le_antisymm_iff]
  rw [middleSphere, he]
  exact isCompact_image_strip hh (by norm_num) (by norm_num)

omit [NormedSpace ℝ E] [ProperSpace E] in
theorem continuousOn_collarTime :
    ContinuousOn (extend h (fun p => (p.2 : ℝ)) fun _ => 0) (range h) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e := hh.isEmbedding.toHomeomorph
  refine (continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)).congr fun y => ?_
  obtain ⟨p, hp⟩ := y.2
  have hy : y = e p := Subtype.ext hp.symm
  change ((e.symm y).2 : ℝ) = extend h (fun p => (p.2 : ℝ)) (fun _ => 0) (y : E)
  rw [hy, e.symm_apply_apply]
  change (p.2 : ℝ) = extend h (fun p => (p.2 : ℝ)) (fun _ => 0) (h p)
  rw [hh.injective.extend_apply]

theorem not_isPreconnected_compl_middleSphere [Nontrivial E] :
    ¬IsPreconnected (middleSphere h)ᶜ := by
  intro hpre
  classical
  set τ : E → ℝ := extend h (fun p => (p.2 : ℝ)) fun _ => 0 with hτ
  have hτh : ∀ p, τ (h p) = p.2 := fun p => by
    change extend h (fun p => (p.2 : ℝ)) (fun _ => 0) (h p) = p.2
    rw [hh.injective.extend_apply]
  have hτ0 : ∀ y ∉ range h, τ y = 0 := fun y hy => by
    change extend h (fun p => (p.2 : ℝ)) (fun _ => 0) y = 0
    rw [extend_apply' _ _ _ hy]
  set K : Set E := h '' {p | (p.2 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2)} with hK
  have hKc : IsClosed K :=
    (isCompact_image_strip hh (by norm_num) (by norm_num)).isClosed
  set θ : E → UnitAddCircle := fun y =>
    if y ∈ range h then ((clampTime (τ y) + 1 / 2 : ℝ) : UnitAddCircle) else 0 with hθ
  have hone : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
  have hθK : ∀ y ∉ K, θ y = 0 := by
    intro y hy
    change (if y ∈ range h then ((clampTime (τ y) + 1 / 2 : ℝ) : UnitAddCircle) else 0) = 0
    split_ifs with hr
    · obtain ⟨p, rfl⟩ := hr
      have hp : (p.2 : ℝ) ∉ Icc (-(1 / 2)) (1 / 2) := fun hc => hy (mem_image_of_mem _ hc)
      rw [hτh]
      rcases not_and_or.mp hp with h1 | h1
      · rw [clampTime_of_le (not_le.mp h1).le, neg_add_cancel, AddCircle.coe_zero]
      · rw [clampTime_of_ge (not_le.mp h1).le, add_halves, hone]
    · rfl
  have hcont : Continuous θ := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ range h
    · have h1 : ContinuousOn θ (range h) := by
        have h2 : ContinuousOn (fun y => ((clampTime (τ y) + 1 / 2 : ℝ) : UnitAddCircle))
            (range h) :=
          (AddCircle.continuous_mk' (1 : ℝ)).comp_continuousOn
            ((continuous_clampTime.comp_continuousOn (continuousOn_collarTime hh)).add
              continuousOn_const)
        exact h2.congr fun z hz => ite_eq_left hz
      exact h1.continuousAt (hh.isOpen_range.mem_nhds hy)
    · have hyK : y ∈ Kᶜ := fun hc => hy (image_subset_range _ _ hc)
      refine (continuousAt_const (y := (0 : UnitAddCircle))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hyK] with z hz using hθK z hz
  obtain ⟨Θ, -, hΘ⟩ := ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨θ, hcont⟩ (0 : E) (surjInv (QuotientAddGroup.mk_surjective) (θ 0))
    (surjInv_eq _ _)).exists
  have hΘθ : ∀ y, ((Θ y : ℝ) : UnitAddCircle) = θ y := fun y => congrFun hΘ y
  set g : E → ℝ := fun y =>
    if y ∈ range h then
      (if 0 < τ y then clampTime (τ y) + 1 / 2 - 1 else clampTime (τ y) + 1 / 2) else 0 with hg
  have hτS : ∀ y ∈ range h, y ∈ (middleSphere h)ᶜ → τ y ≠ 0 := by
    rintro _ ⟨p, rfl⟩ hy h0
    rw [hτh] at h0
    exact hy (mem_image_of_mem _ h0)
  have hgθ : ∀ y, ((g y : ℝ) : UnitAddCircle) = θ y := by
    intro y
    change ((g y : ℝ) : UnitAddCircle) =
      if y ∈ range h then ((clampTime (τ y) + 1 / 2 : ℝ) : UnitAddCircle) else 0
    rw [hg]
    dsimp only
    split_ifs
    · rw [AddCircle.coe_sub, hone, sub_zero]
    · rfl
    · rfl
  have hgcont : ContinuousOn g (middleSphere h)ᶜ := by
    refine continuousOn_of_forall_continuousAt fun y hy => ?_
    by_cases hr : y ∈ range h
    · have hτc : ContinuousAt τ y :=
        (continuousOn_collarTime hh).continuousAt (hh.isOpen_range.mem_nhds hr)
      have hrn : ∀ᶠ z in 𝓝 y, z ∈ range h := hh.isOpen_range.mem_nhds hr
      rcases lt_or_gt_of_ne (hτS y hr hy) with hneg | hpos
      · have h1 : ContinuousAt (fun z => clampTime (τ z) + 1 / 2) y :=
          (continuous_clampTime.continuousAt.comp hτc).add continuousAt_const
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hrn, hτc.eventually (eventually_lt_nhds hneg)] with z hz hzn
        change (if z ∈ range h then (if 0 < τ z then clampTime (τ z) + 1 / 2 - 1
          else clampTime (τ z) + 1 / 2) else 0) = _
        rw [ite_eq_left hz, ite_eq_right (not_lt.mpr hzn.le)]
      · have h1 : ContinuousAt (fun z => clampTime (τ z) + 1 / 2 - 1) y :=
          ((continuous_clampTime.continuousAt.comp hτc).add continuousAt_const).sub
            continuousAt_const
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [hrn, hτc.eventually (eventually_gt_nhds hpos)] with z hz hzp
        change (if z ∈ range h then (if 0 < τ z then clampTime (τ z) + 1 / 2 - 1
          else clampTime (τ z) + 1 / 2) else 0) = _
        rw [ite_eq_left hz, ite_eq_left hzp]
    · have hyK : y ∈ Kᶜ := fun hc => hr (image_subset_range _ _ hc)
      refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isOpen_compl.mem_nhds hyK] with z hz
      change (if z ∈ range h then (if 0 < τ z then clampTime (τ z) + 1 / 2 - 1
        else clampTime (τ z) + 1 / 2) else 0) = 0
      split_ifs with h1 h2
      · obtain ⟨p, rfl⟩ := h1
        have hp : (p.2 : ℝ) ∉ Icc (-(1 / 2)) (1 / 2) := fun hc => hz (mem_image_of_mem _ hc)
        rw [hτh] at h2 ⊢
        have : 1 / 2 ≤ (p.2 : ℝ) := by
          rcases not_and_or.mp hp with h1 | h1
          · linarith [not_le.mp h1]
          · exact (not_le.mp h1).le
        rw [clampTime_of_ge this]
        norm_num
      · obtain ⟨p, rfl⟩ := h1
        have hp : (p.2 : ℝ) ∉ Icc (-(1 / 2)) (1 / 2) := fun hc => hz (mem_image_of_mem _ hc)
        rw [hτh] at h2 ⊢
        have : (p.2 : ℝ) ≤ -(1 / 2) := by
          rcases not_and_or.mp hp with h1 | h1
          · exact (not_le.mp h1).le
          · linarith [not_le.mp h1, not_lt.mp h2]
        rw [clampTime_of_le this, neg_add_cancel]
      · rfl
  have : PreconnectedSpace ((middleSphere h)ᶜ : Set E) := Subtype.preconnectedSpace hpre
  have hint : ∀ y : ((middleSphere h)ᶜ : Set E), ∃ k : ℤ, Θ y - g y = k := by
    intro y
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      (show ((Θ y - g y : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub, hΘθ, hgθ, sub_self])
    exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩
  have hconst := eq_of_integer_valued (f := fun y : ((middleSphere h)ᶜ : Set E) => Θ y - g y)
    ((Θ.continuous.comp continuous_subtype_val).sub
      (continuousOn_iff_continuous_domRestrict.mp hgcont)) hint
  obtain ⟨s⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have hIoo : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  set c : ℝ → E := fun t => h (s, ⟨(projIcc (-(1 / 2) : ℝ) (1 / 2) (by norm_num) t : ℝ),
    ⟨by linarith [(projIcc (-(1 / 2) : ℝ) (1 / 2) (by norm_num) t).2.1],
      by linarith [(projIcc (-(1 / 2) : ℝ) (1 / 2) (by norm_num) t).2.2]⟩⟩) with hc
  have hct : ∀ t, ∀ ht : t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      c t = h (bicollarPoint s t ⟨by linarith [ht.1], by linarith [ht.2]⟩) := by
    intro t ht
    change h _ = h _
    refine congrArg h (Prod.ext rfl (Subtype.ext ?_))
    change (projIcc (-(1 / 2) : ℝ) (1 / 2) (by norm_num) t : ℝ) = t
    rw [projIcc_of_mem _ ht]
  have hccont : Continuous c := by
    refine hh.continuous.comp (continuous_const.prodMk ?_)
    exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc) _
  have hcS : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), t ≠ 0 → c t ∈ (middleSphere h)ᶜ := by
    rintro t ht ht0 ⟨p, hp, hpt⟩
    rw [hct t ht] at hpt
    have h1 := hh.injective hpt
    rw [h1] at hp
    exact ht0 hp
  have hgc : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      g (c t) = if 0 < t then t + 1 / 2 - 1 else t + 1 / 2 := by
    intro t ht
    rw [hct t ht]
    change (if h _ ∈ range h then (if 0 < τ (h _) then clampTime (τ (h _)) + 1 / 2 - 1
      else clampTime (τ (h _)) + 1 / 2) else 0) = _
    rw [ite_eq_left (mem_range_self _), hτh]
    change (if 0 < t then clampTime t + 1 / 2 - 1 else clampTime t + 1 / 2) = _
    rw [clampTime_of_mem ht.1 ht.2]
  have h4 : (1 / 4 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by norm_num
  have h4' : (-(1 / 4) : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by norm_num
  set κ : ℝ := Θ (c (1 / 4)) - g (c (1 / 4)) with hκ
  have hΘc : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), t ≠ 0 → Θ (c t) = g (c t) + κ := by
    intro t ht ht0
    have h1 := hconst ⟨c t, hcS t ht ht0⟩ ⟨c (1 / 4), hcS _ h4 (by norm_num)⟩
    change Θ (c t) - g (c t) = κ at h1
    linarith
  have hlim : ∀ (σ : ℝ), (∀ᶠ t in 𝓝[{t | 0 < σ * t}] (0 : ℝ),
      Θ (c t) = t + (1 / 2) - (if 0 < σ then 1 else 0) + κ) → (𝓝[{t | 0 < σ * t}] (0 : ℝ)).NeBot →
      Θ (c 0) = 1 / 2 - (if 0 < σ then 1 else 0) + κ := by
    intro σ hev hne
    have h1 : Tendsto (fun t => Θ (c t)) (𝓝[{t | 0 < σ * t}] (0 : ℝ)) (𝓝 (Θ (c 0))) :=
      ((Θ.continuous.comp hccont).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => t + (1 / 2) - (if 0 < σ then 1 else 0) + κ)
        (𝓝[{t | 0 < σ * t}] (0 : ℝ))
        (𝓝 (0 + (1 / 2) - (if 0 < σ then 1 else 0) + κ)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h3 := tendsto_nhds_unique (h1.congr' hev) h2
    rwa [zero_add] at h3
  have hsmall : ∀ (σ : ℝ), ∀ᶠ t in 𝓝[{t | 0 < σ * t}] (0 : ℝ),
      t ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ 0 < σ * t := by
    intro σ
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    exact nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  have hpos : Θ (c 0) = 1 / 2 - 1 + κ := by
    have h1 := hlim 1 ?_ ?_
    · rwa [ite_eq_left one_pos] at h1
    · filter_upwards [hsmall 1] with t ht
      have ht0 : 0 < t := by simpa using ht.2
      rw [hΘc t ht.1 ht0.ne', hgc t ht.1, ite_eq_left ht0, ite_eq_left one_pos]
    · have : {t : ℝ | 0 < 1 * t} = Ioi 0 := by
        ext t
        simp
      rw [this]
      infer_instance
  have hneg : Θ (c 0) = 1 / 2 - 0 + κ := by
    have h1 := hlim (-1) ?_ ?_
    · rwa [ite_eq_right (by norm_num : ¬(0 : ℝ) < -1)] at h1
    · filter_upwards [hsmall (-1)] with t ht
      have ht0 : t < 0 := by simpa using ht.2
      rw [hΘc t ht.1 ht0.ne, hgc t ht.1, ite_eq_right ht0.not_gt,
        ite_eq_right (by norm_num : ¬(0 : ℝ) < -1), sub_zero]
    · have : {t : ℝ | 0 < -1 * t} = Iio 0 := by
        ext t
        simp
      rw [this]
      infer_instance
  rw [hpos] at hneg
  linarith

end Collar

section Shrink

variable [ProperSpace E]

theorem exists_shrink_step {A : Set E} (hA : IsCompact A)
    (hcell : ∀ V : Set E, IsOpen V → A ⊆ V →
      ∃ j : E → E, IsOpenEmbedding j ∧ A ⊆ range j ∧ range j ⊆ V)
    (g : E ≃ₜ E) {C : Set E} (hAC : A ⊆ interior C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g' : E ≃ₜ E) (C' : Set E), IsCompact C' ∧ A ⊆ interior C' ∧ C' ⊆ interior C ∧
      C' ⊆ thickening δ A ∧ (∀ x ∉ interior C, g' x = g x) ∧ g' '' C = g '' C ∧
      ∀ x ∈ g' '' C', ∀ y ∈ g' '' C', dist x y ≤ δ := by
  obtain ⟨j, hj, hAj, hjV⟩ := hcell (interior C ∩ thickening δ A)
    (isOpen_interior.inter isOpen_thickening) (subset_inter hAC (self_subset_thickening hδ A))
  have hAj' : IsCompact (j ⁻¹' A) := by
    refine hj.isEmbedding.isCompact_iff.mpr ?_
    rwa [image_preimage_eq_of_subset hAj]
  obtain ⟨r, hr, hAr⟩ := hAj'.isBounded.subset_ball_lt 0 0
  have hgj : ContinuousAt (g ∘ j) 0 := (g.continuous.comp hj.continuous).continuousAt
  obtain ⟨ε, hε, hεf⟩ := Metric.continuousAt_iff.mp hgj (δ / 2) (half_pos hδ)
  set ρ : ℝ := min (ε / 2) (r / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hε) (half_pos hr)
  have hρr : ρ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨H, -, hHd, hHm⟩ := exists_radial_compress E (a := ρ / 2) (r := ρ) (R := r)
    (d := r + 1) (half_pos hρ0) (half_lt_self hρ0) hρr.le (lt_add_one r)
  obtain ⟨Ψ, hΨj, hΨ⟩ := extends_of_compact_support (K := closedBall (0 : E) (r + 1)) (F := H) hj
    (isCompact_closedBall _ _) fun x hx => hHd x (by
      rw [mem_closedBall_zero_iff, not_le] at hx
      exact hx.le)
  have hΨj' : ∀ x, Ψ (j x) = j (H x) := fun x => congrFun hΨj x
  have hjC : range j ⊆ interior C := hjV.trans inter_subset_left
  have hΨC : ∀ x ∉ interior C, Ψ x = x := fun x hx =>
    hΨ x fun hc => hx (hjC (image_subset_range _ _ hc))
  have hΨCC : Ψ '' C = C := by
    have key : ∀ (Φ : E ≃ₜ E), (∀ x ∉ interior C, Φ x = x) → MapsTo Φ C C := by
      intro Φ hΦ x hx
      by_cases h : Φ x ∈ interior C
      · exact interior_subset h
      · have h1 : Φ (Φ x) = Φ x := hΦ _ h
        rw [Φ.injective h1]
        exact hx
    refine Subset.antisymm (key Ψ hΨC).image_subset fun x hx => ?_
    refine ⟨Ψ.symm x, key Ψ.symm (fun y hy => ?_) hx, Ψ.apply_symm_apply x⟩
    rw [Ψ.symm_apply_eq, hΨC y hy]
  refine ⟨Ψ.trans g, j '' closedBall 0 r, (isCompact_closedBall _ _).image hj.continuous,
    ?_, (image_subset_range _ _).trans hjC, (image_subset_range _ _).trans
      (hjV.trans inter_subset_right), fun x hx => ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := hAj hx
    refine interior_maximal (image_mono ball_subset_closedBall)
      (hj.isOpenMap _ isOpen_ball) (mem_image_of_mem j (hAr hx))
  · change g (Ψ x) = g x
    rw [hΨC x hx]
  · change (g ∘ Ψ) '' C = g '' C
    rw [image_comp, hΨCC]
  · have key : ∀ x ∈ (Ψ.trans g) '' (j '' closedBall 0 r), dist x (g (j 0)) < δ / 2 := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      change dist (g (Ψ (j y))) (g (j 0)) < δ / 2
      rw [hΨj']
      refine hεf ?_
      rw [dist_zero_right]
      exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp (hHm hy)) hρε
    intro x hx y hy
    have h1 := key x hx
    have h2 := key y hy
    have h3 := dist_triangle_right x y (g (j 0))
    linarith

theorem exists_shrinking {A W : Set E} (hA : IsCompact A) (hW : IsOpen W) (hAW : A ⊆ W)
    (hcell : ∀ V : Set E, IsOpen V → A ⊆ V →
      ∃ j : E → E, IsOpenEmbedding j ∧ A ⊆ range j ∧ range j ⊆ V) :
    ∃ g : E → E, Continuous g ∧ (∃ C ⊆ W, IsCompact C ∧ (∀ x ∉ C, g x = x) ∧ g '' C = C) ∧
      (∀ x ∈ A, ∀ y ∈ A, g x = g y) ∧ ∀ x y, g x = g y → x = y ∨ x ∈ A ∧ y ∈ A := by
  obtain ⟨j, hj, hAj, hjW⟩ := hcell W hW hAW
  have hAj' : IsCompact (j ⁻¹' A) := by
    refine hj.isEmbedding.isCompact_iff.mpr ?_
    rwa [image_preimage_eq_of_subset hAj]
  obtain ⟨r, hr, hAr⟩ := hAj'.isBounded.subset_ball_lt 0 0
  set C₀ : Set E := j '' closedBall 0 r with hC₀
  have hC₀c : IsCompact C₀ := (isCompact_closedBall _ _).image hj.continuous
  have hAC₀ : A ⊆ interior C₀ := by
    intro x hx
    obtain ⟨y, rfl⟩ := hAj hx
    exact interior_maximal (image_mono ball_subset_closedBall)
      (hj.isOpenMap _ isOpen_ball) (mem_image_of_mem j (hAr hx))
  have hC₀W : C₀ ⊆ W := (image_subset_range _ _).trans hjW
  let S := {q : (E ≃ₜ E) × Set E // IsCompact q.2 ∧ A ⊆ interior q.2}
  have step : ∀ (n : ℕ) (q : S), ∃ q' : S, q'.1.2 ⊆ interior q.1.2 ∧
      q'.1.2 ⊆ thickening (1 / (n + 1)) A ∧ (∀ x ∉ interior q.1.2, q'.1.1 x = q.1.1 x) ∧
      q'.1.1 '' q.1.2 = q.1.1 '' q.1.2 ∧
      ∀ x ∈ q'.1.1 '' q'.1.2, ∀ y ∈ q'.1.1 '' q'.1.2, dist x y ≤ 1 / (n + 1) := by
    intro n q
    obtain ⟨g', C', h1, h2, h3, h4, h5, h6, h7⟩ := exists_shrink_step hA hcell q.1.1 q.2.2
      (δ := 1 / (n + 1)) (by positivity)
    exact ⟨⟨(g', C'), h1, h2⟩, h3, h4, h5, h6, h7⟩
  choose next hsub hthick hoff himg hdiam using step
  let q : ℕ → S := Nat.rec ⟨(Homeomorph.refl E, C₀), hC₀c, hAC₀⟩ next
  set g : ℕ → E ≃ₜ E := fun n => (q n).1.1 with hg
  set C : ℕ → Set E := fun n => (q n).1.2 with hC
  have hCc : ∀ n, IsCompact (C n) := fun n => (q n).2.1
  have hAC : ∀ n, A ⊆ interior (C n) := fun n => (q n).2.2
  have hCsub : ∀ n, C (n + 1) ⊆ interior (C n) := fun n => hsub n (q n)
  have hCanti : Antitone C :=
    antitone_nat_of_succ_le fun n => (hCsub n).trans interior_subset
  have hgoff : ∀ n x, x ∉ interior (C n) → g (n + 1) x = g n x := fun n => hoff n (q n)
  have hgimg : ∀ n, g (n + 1) '' C n = g n '' C n := fun n => himg n (q n)
  have hstable : ∀ n m, n ≤ m → g m '' C n = g n '' C n ∧ ∀ x ∉ C n, g m x = g n x := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨rfl, fun _ _ => rfl⟩
    | succ m hnm ih =>
      have hmn : C m ⊆ C n := hCanti hnm
      have h1 : ∀ x ∉ C m, g (m + 1) x = g m x := fun x hx =>
        hgoff m x fun h => hx (interior_subset h)
      refine ⟨?_, fun x hx => (h1 x fun h => hx (hmn h)).trans (ih.2 x hx)⟩
      rw [← ih.1]
      have h2 : C n = (C n \ C m) ∪ C m := (sdiff_union_of_subset hmn).symm
      rw [h2, image_union, image_union, hgimg m]
      congr 1
      exact image_congr fun x hx => h1 x hx.2
  have hclose : ∀ n m, n + 1 ≤ m → ∀ x, dist (g m x) (g (n + 1) x) ≤ 1 / (n + 1) := by
    intro n m hnm x
    by_cases hx : x ∈ C (n + 1)
    · refine hdiam n (q n) _ ?_ _ (mem_image_of_mem _ hx)
      change g m x ∈ g (n + 1) '' C (n + 1)
      rw [← (hstable (n + 1) m hnm).1]
      exact mem_image_of_mem _ hx
    · rw [(hstable (n + 1) m hnm).2 x hx, dist_self]
      positivity
  have hcauchy : UniformCauchySeqOn (fun n x => g n x) atTop univ := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨n + 1, fun a ha b hb x _ => ?_⟩
    have h1 := hclose n a ha x
    have h2 := hclose n b hb x
    have h3 := dist_triangle_right (g a x) (g b x) (g (n + 1) x)
    linarith
  have hex : ∀ x, ∃ y, Tendsto (fun n => g n x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (hcauchy.cauchySeq (mem_univ x))
  choose G hG using hex
  have hunif : TendstoUniformly (fun n x => g n x) G atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hcauchy.tendstoUniformlyOn_of_tendsto fun x _ => hG x
  have hGc : Continuous G :=
    hunif.continuous (Frequently.of_forall fun n => (g n).continuous)
  have hGoff : ∀ n x, x ∉ C n → G x = g n x := by
    intro n x hx
    refine tendsto_nhds_unique (hG x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact ((hstable n m hm).2 x hx).symm
  have hGmem : ∀ n x, x ∈ C n → G x ∈ g n '' C n := by
    intro n x hx
    refine ((hCc n).image (g n).continuous).isClosed.mem_of_tendsto (hG x) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [← (hstable n m hm).1]
    exact mem_image_of_mem _ hx
  have hg0 : ∀ x, g 0 x = x := fun _ => rfl
  have hG0 : ∀ x ∉ C₀, G x = x := fun x hx => (hGoff 0 x hx).trans (hg0 x)
  have hg0C : g 0 '' C₀ = C₀ := by
    change (fun x => x) '' C₀ = C₀
    rw [image_id']
  have hGim : G '' C₀ = C₀ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have h := hGmem 0 x hx
      change G x ∈ g 0 '' C₀ at h
      rwa [hg0C] at h
    · intro z hz
      have hz' : ∀ n, ∃ x ∈ C₀, g n x = z := by
        intro n
        have h : z ∈ g n '' C₀ := by
          change z ∈ g n '' C 0
          rw [(hstable 0 n (Nat.zero_le n)).1]
          change z ∈ g 0 '' C₀
          rwa [hg0C]
        exact h
      choose x hx hgx using hz'
      obtain ⟨y, hy, φ, hφ, hlim⟩ := hC₀c.tendsto_subseq hx
      refine ⟨y, hy, ?_⟩
      have h1 : Tendsto (fun n => g (φ n) (x (φ n))) atTop (𝓝 (G y)) := by
        have h2 : TendstoUniformly (fun n x => g (φ n) x) G atTop := fun u hu =>
          hφ.tendsto_atTop.eventually (hunif u hu)
        exact h2.tendsto_comp hGc.continuousAt hlim
      simp only [hgx] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hmemA : ∀ x, (∀ n, x ∈ C n) → x ∈ A := by
    intro x hx
    rw [← hA.isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨a, ha, h⟩ := mem_thickening_iff.mp (hthick n (q n) (hx (n + 1)))
    exact ⟨a, ha, h.trans hn⟩
  have hAn : ∀ x ∈ A, ∀ n, x ∈ C n := fun x hx n => interior_subset (hAC n hx)
  refine ⟨G, hGc, ⟨C₀, hC₀W, hC₀c, hG0, hGim⟩, fun x hx y hy => ?_, fun x y hxy => ?_⟩
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (hdiam n (q n) _ (hGmem (n + 1) x (hAn x hx (n + 1))) _
      (hGmem (n + 1) y (hAn y hy (n + 1)))).trans hn.le
  · have key : ∀ x y, x ∉ A → G x = G y → x = y := by
      intro x y hx h
      obtain ⟨n, hn⟩ := not_forall.mp (mt (hmemA x) hx)
      have h1 : G x = g n x := hGoff n x hn
      have h2 : y ∉ C n := by
        intro hy
        obtain ⟨z, hz, hzG⟩ := hGmem n y hy
        have h3 : g n z = g n x := by rw [hzG, ← h, h1]
        rw [(g n).injective h3] at hz
        exact hn hz
      rw [h1, hGoff n y h2] at h
      exact (g n).injective h
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inl (key y x hy hxy.symm).symm
    · exact Or.inl (key x y hx hxy)

end Shrink

section Sphere

variable [ProperSpace E]

def inversionMap : OnePoint E → OnePoint E
  | OnePoint.infty => ((0 : E) : OnePoint E)
  | OnePoint.some x => open scoped Classical in
      if x = 0 then OnePoint.infty else (((‖x‖ ^ 2)⁻¹ • x : E) : OnePoint E)

omit [ProperSpace E] in
theorem inversionMap_infty : inversionMap (OnePoint.infty : OnePoint E) = ((0 : E) : OnePoint E) :=
  rfl

omit [ProperSpace E] in
theorem inversionMap_zero : inversionMap ((0 : E) : OnePoint E) = OnePoint.infty :=
  ite_eq_left rfl

omit [ProperSpace E] in
theorem inversionMap_coe {x : E} (hx : x ≠ 0) :
    inversionMap (x : OnePoint E) = (((‖x‖ ^ 2)⁻¹ • x : E) : OnePoint E) :=
  ite_eq_right hx

omit [ProperSpace E] in
theorem norm_inversion (x : E) : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

omit [ProperSpace E] in
theorem inversionMap_involutive : Involutive (inversionMap (E := E)) := by
  intro x
  induction x using OnePoint.rec with
  | infty => rw [inversionMap_infty, inversionMap_zero]
  | coe x =>
    rcases eq_or_ne x 0 with rfl | hx
    · rw [inversionMap_zero, inversionMap_infty]
    have h : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have h' : (‖x‖ ^ 2)⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero 2 h)) hx
    rw [inversionMap_coe hx, inversionMap_coe h', norm_inversion, smul_smul]
    have h1 : ((‖x‖⁻¹) ^ 2)⁻¹ * (‖x‖ ^ 2)⁻¹ = 1 := by
      field_simp
    rw [h1, one_smul]

theorem continuous_inversionMap : Continuous (inversionMap (E := E)) := by
  have hcoe : Tendsto ((↑) : E → OnePoint E) (cocompact E) (𝓝 OnePoint.infty) := by
    rw [← coclosedCompact_eq_cocompact]
    exact OnePoint.tendsto_coe_infty
  refine continuous_iff_continuousAt.mpr fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', inversionMap_infty, coclosedCompact_eq_cocompact]
    have h1 : Tendsto (fun x : E => (‖x‖ ^ 2)⁻¹ • x) (cocompact E) (𝓝 0) := by
      refine squeeze_zero_norm (fun x => (norm_inversion x).le) ?_
      exact tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
    refine (OnePoint.continuous_coe.tendsto 0 |>.comp h1).congr' ?_
    have : ∀ᶠ x : E in cocompact E, x ≠ 0 :=
      (isCompact_singleton (x := (0 : E))).compl_mem_cocompact
    filter_upwards [this] with x hx
    exact (inversionMap_coe hx).symm
  | coe x =>
    rw [OnePoint.continuousAt_coe]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [← continuousWithinAt_compl_self]
      change Tendsto _ (𝓝[≠] (0 : E)) (𝓝 (inversionMap ((0 : E) : OnePoint E)))
      rw [inversionMap_zero]
      have h1 : Tendsto (fun x : E => (‖x‖ ^ 2)⁻¹ • x) (𝓝[≠] 0) (cocompact E) := by
        rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
        have h2 : (norm ∘ fun x : E => (‖x‖ ^ 2)⁻¹ • x) = fun x => ‖x‖⁻¹ :=
          funext norm_inversion
        rw [h2]
        exact tendsto_inv_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
      refine (hcoe.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (inversionMap_coe hy).symm
    have h1 : ContinuousAt (fun x : E => (((‖x‖ ^ 2)⁻¹ • x : E) : OnePoint E)) x :=
      OnePoint.continuous_coe.continuousAt.comp
        (((continuous_norm.pow 2).continuousAt.inv₀
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).smul continuousAt_id)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact inversionMap_coe hy

def inversionHomeomorph : OnePoint E ≃ₜ OnePoint E where
  toFun := inversionMap
  invFun := inversionMap
  left_inv := inversionMap_involutive
  right_inv := inversionMap_involutive
  continuous_toFun := continuous_inversionMap
  continuous_invFun := continuous_inversionMap

theorem nonempty_puncture_homeomorph (e : E) :
    Nonempty (puncture (e : OnePoint E) ≃ₜ E) := by
  let T : OnePoint E ≃ₜ OnePoint E :=
    (Homeomorph.addRight (-e)).onePointCongr.trans inversionHomeomorph
  have hTe : T (e : OnePoint E) = OnePoint.infty := by
    change inversionMap (((e + -e : E)) : OnePoint E) = OnePoint.infty
    rw [add_neg_cancel, inversionMap_zero]
  have h1 : puncture (e : OnePoint E) ≃ₜ ({OnePoint.infty}ᶜ : Set (OnePoint E)) :=
    T.subtype fun x => by
      change x ≠ (e : OnePoint E) ↔ T x ≠ OnePoint.infty
      rw [← hTe, T.injective.ne_iff]
  have h2 : E ≃ₜ ({OnePoint.infty}ᶜ : Set (OnePoint E)) :=
    (OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr OnePoint.compl_infty.symm)
  exact ⟨h1.trans h2.symm⟩

end Sphere

section Brown

variable [FiniteDimensional ℝ E]

def suspensionRadius (t : ℝ) : ℝ := (1 / 2 + t) / (1 / 2 - t)

theorem suspensionRadius_nonneg {t : ℝ} (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1 / 2) :
    0 ≤ suspensionRadius t :=
  div_nonneg (by linarith) (by linarith)

theorem suspensionRadius_pos {t : ℝ} (h1 : -(1 / 2) < t) (h2 : t < 1 / 2) :
    0 < suspensionRadius t :=
  div_pos (by linarith) (by linarith)

theorem suspensionRadius_injOn : InjOn suspensionRadius (Ioo (-(1 / 2)) (1 / 2)) := by
  intro a ha b hb h
  unfold suspensionRadius at h
  rw [div_eq_div_iff (by linarith [ha.2]) (by linarith [hb.2])] at h
  linarith

theorem suspensionRadius_inv {ρ : ℝ} (hρ : 0 ≤ ρ) :
    suspensionRadius ((ρ - 1) / (2 * (ρ + 1))) = ρ := by
  have h : (ρ + 1) ≠ 0 := by positivity
  have h1 : 1 / 2 + (ρ - 1) / (2 * (ρ + 1)) = ρ / (ρ + 1) := by
    field_simp
    ring
  have h2 : 1 / 2 - (ρ - 1) / (2 * (ρ + 1)) = 1 / (ρ + 1) := by
    field_simp
    ring
  rw [suspensionRadius, h1, h2]
  field_simp

theorem exists_ball_of_bicollar_side {h : Bicollar E → E} (hh : IsOpenEmbedding h)
    [Nontrivial E] (hsph : IsConnected (sphere (0 : E) 1)) {D U : Set E} (hD : IsOpen D)
    (hU : IsOpen U) (hDU : Disjoint D U) (hcover : D ∪ U = (middleSphere h)ᶜ)
    (hDc : IsConnected D) (hDb : IsBounded D)
    (hneg : ∀ p : Bicollar E, (p.2 : ℝ) < 0 → h p ∈ D)
    (hpos : ∀ p : Bicollar E, 0 < (p.2 : ℝ) → h p ∈ U) :
    ∃ φ : closedBall (0 : E) 1 → E, IsEmbedding φ ∧ range φ = D ∪ middleSphere h ∧
      frontier D = middleSphere h ∧
      ∀ (p : Bicollar E) (x : closedBall (0 : E) 1), (p.2 : ℝ) = 0 → (x : E) = p.1 → φ x = h p := by
  set S : Set E := middleSphere h with hS
  have hSD : Disjoint D S := by
    have : D ⊆ Sᶜ := by
      rw [← hcover]
      exact subset_union_left
    exact Set.disjoint_of_subset_left this disjoint_compl_left
  have hDn : D.Nonempty := hDc.nonempty
  obtain ⟨s₀, hs₀⟩ := hsph.nonempty
  set s₀' : sphere (0 : E) 1 := ⟨s₀, hs₀⟩ with hs₀'
  have hI : ∀ {t : ℝ}, -1 < t → t < 1 → t ∈ Ioo (-1 : ℝ) 1 := fun h1 h2 => ⟨h1, h2⟩
  have hrange : ∀ p, h p ∈ D ↔ (p.2 : ℝ) < 0 := by
    intro p
    refine ⟨fun hp => ?_, hneg p⟩
    rcases lt_trichotomy (p.2 : ℝ) 0 with h0 | h0 | h0
    · exact h0
    · exact absurd (show h p ∈ S from mem_image_of_mem _ h0) (disjoint_left.mp hSD hp)
    · exact absurd (hpos p h0) (disjoint_left.mp hDU hp)
  have hSfr : S ⊆ closure D := by
    rintro _ ⟨p, hp, rfl⟩
    have hc : Continuous fun t : Ioo (-1 : ℝ) 1 => h (p.1, t) :=
      hh.continuous.comp (continuous_const.prodMk continuous_id)
    have h1 : p.2 ∈ closure {t : Ioo (-1 : ℝ) 1 | (t : ℝ) < 0} := by
      rw [closure_subtype]
      have h2 : Subtype.val '' {t : Ioo (-1 : ℝ) 1 | (t : ℝ) < 0} = Ioo (-1) 0 := by
        ext t
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u.2.1, hu⟩
        · intro ht
          exact ⟨⟨t, ht.1, lt_trans ht.2 one_pos⟩, ht.2, rfl⟩
      rw [h2, closure_Ioo (by norm_num), show (p.2 : ℝ) = 0 from hp]
      norm_num
    have h3 := map_mem_closure hc h1 (t := D) fun t ht => hneg _ ht
    exact h3
  have hclD : closure D = D ∪ S := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset subset_closure hSfr)
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    have h1 : x ∈ D ∪ U := hcover.symm ▸ hxS
    rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact absurd (hDU.closure_left hU) (not_disjoint_iff.mpr ⟨x, hx, h1⟩)
  have hfr : frontier D = S := by
    rw [frontier, hD.interior_eq, hclD, union_sdiff_left, sdiff_eq_left.mpr hSD.symm]
  have hcl : IsCompact (D ∪ S) := by
    rw [← hclD]
    exact hDb.isCompact_closure
  set K : Set E := h '' {p | (p.2 : ℝ) ∈ Icc (-(1 / 2)) (1 / 2)} with hK
  have hKc : IsCompact K := isCompact_image_strip hh (by norm_num) (by norm_num)
  set N : Set E := h '' {p | (p.2 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2)} with hN
  have hNo : IsOpen N :=
    hh.isOpenMap _ (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  have hNK : N ⊆ K := image_mono fun p hp => Ioo_subset_Icc_self hp
  have hSN : S ⊆ N := image_mono fun p (hp : (p.2 : ℝ) = 0) => by
    change (p.2 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2)
    rw [hp]
    norm_num
  set A : Set E := (D ∪ S) \ N with hA
  have hAc : IsCompact A := hcl.diff hNo
  have hAD : A ⊆ D := fun x hx => hx.1.resolve_right fun h => hx.2 (hSN h)
  have hinj := hh.injective
  set τ : E → ℝ := extend h (fun p => (p.2 : ℝ)) fun _ => 0 with hτ
  have hτh : ∀ p, τ (h p) = p.2 := fun p => by
    change extend h (fun p => (p.2 : ℝ)) (fun _ => 0) (h p) = p.2
    rw [hinj.extend_apply]
  set σ : E → E := extend h (fun p => (p.1 : E)) fun _ => s₀ with hσ
  have hσh : ∀ p, σ (h p) = p.1 := fun p => by
    change extend h (fun p => (p.1 : E)) (fun _ => s₀) (h p) = p.1
    rw [hinj.extend_apply]
  have hσc : ContinuousOn σ (range h) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e := hh.isEmbedding.toHomeomorph
    refine (continuous_subtype_val.comp (continuous_fst.comp e.symm.continuous)).congr fun y => ?_
    obtain ⟨p, hp⟩ := y.2
    have hy : y = e p := Subtype.ext hp.symm
    change ((e.symm y).1 : E) = σ (y : E)
    rw [hy, e.symm_apply_apply]
    exact (hσh p).symm
  classical
  set θ : E → ℝ := fun y =>
    if y ∈ range h then clampTime (τ y) else if y ∈ D then -(1 / 2) else 1 / 2 with hθ
  have hθh : ∀ p, θ (h p) = clampTime p.2 := fun p => by
    change (if h p ∈ range h then clampTime (τ (h p)) else _) = _
    rw [ite_eq_left (mem_range_self _), hτh]
  have hθI : ∀ y, -(1 / 2) ≤ θ y ∧ θ y ≤ 1 / 2 := by
    intro y
    by_cases h1 : y ∈ range h
    · rw [show θ y = clampTime (τ y) from ite_eq_left h1]
      unfold clampTime
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    by_cases h2 : y ∈ D
    · rw [show θ y = -(1 / 2) from (ite_eq_right h1).trans (ite_eq_left h2)]
      norm_num
    · rw [show θ y = 1 / 2 from (ite_eq_right h1).trans (ite_eq_right h2)]
      norm_num
  have hθK : ∀ y ∉ K, θ y = if y ∈ D then -(1 / 2) else 1 / 2 := by
    intro y hy
    by_cases hr : y ∈ range h
    · obtain ⟨p, rfl⟩ := hr
      have hp : (p.2 : ℝ) ∉ Icc (-(1 / 2)) (1 / 2) := fun hc => hy (mem_image_of_mem _ hc)
      rw [hθh]
      rcases not_and_or.mp hp with h1 | h1
      · have h2 : (p.2 : ℝ) < 0 := lt_trans (not_le.mp h1) (by norm_num)
        rw [ite_eq_left (hneg p h2), clampTime_of_le (not_le.mp h1).le]
      · have h2 : 0 < (p.2 : ℝ) := lt_trans (by norm_num) (not_le.mp h1)
        rw [ite_eq_right fun hc => disjoint_left.mp hDU hc (hpos p h2),
          clampTime_of_ge (not_le.mp h1).le]
    · change (if y ∈ range h then clampTime (τ y) else _) = _
      rw [ite_eq_right hr]
  have hθc : Continuous θ := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hr : y ∈ range h
    · have h1 : ContinuousOn θ (range h) :=
        (continuous_clampTime.comp_continuousOn (continuousOn_collarTime hh)).congr
          fun z hz => ite_eq_left hz
      exact h1.continuousAt (hh.isOpen_range.mem_nhds hr)
    have hyK : y ∈ Kᶜ := fun hc => hr (image_subset_range _ _ hc)
    have hyS : y ∉ S := fun hc => hyK (hNK (hSN hc))
    have hyDU : y ∈ D ∪ U := hcover.symm ▸ hyS
    rcases hyDU with hy | hy
    · refine (continuousAt_const (y := (-(1 / 2) : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hyK, hD.mem_nhds hy] with z h1 h2
      rw [hθK z h1, ite_eq_left h2]
    · refine (continuousAt_const (y := (1 / 2 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hyK, hU.mem_nhds hy] with z h1 h2
      rw [hθK z h1, ite_eq_right fun hc => disjoint_left.mp hDU hc h2]
  set Θ : OnePoint E → ℝ := fun y => y.elim (1 / 2) θ with hΘ
  set dir : OnePoint E → E := fun y => y.elim s₀ σ with hdir
  have hΘc : Continuous Θ := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    induction y using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact]
      refine tendsto_const_nhds.congr' ?_
      have h1 : (K ∪ (D ∪ S))ᶜ ∈ cocompact E := (hKc.union hcl).compl_mem_cocompact
      filter_upwards [h1] with z hz
      change (1 / 2 : ℝ) = θ z
      rw [hθK z fun h => hz (Or.inl h), ite_eq_right fun h => hz (Or.inr (Or.inl h))]
    | coe y =>
      rw [OnePoint.continuousAt_coe]
      exact hθc.continuousAt
  have hΘI : ∀ y, -(1 / 2) ≤ Θ y ∧ Θ y ≤ 1 / 2 := by
    intro y
    induction y using OnePoint.rec with
    | infty =>
      change -(1 / 2) ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 / 2
      norm_num
    | coe y => exact hθI y
  have hmid : ∀ y : OnePoint E, -(1 / 2) < Θ y → Θ y < 1 / 2 →
      ∃ p : Bicollar E, y = (h p : OnePoint E) ∧ Θ y = p.2 ∧ dir y = p.1 := by
    intro y h1 h2
    induction y using OnePoint.rec with
    | infty => exact absurd h2 (lt_irrefl _)
    | coe y =>
      change -(1 / 2) < θ y at h1
      change θ y < 1 / 2 at h2
      have hr : y ∈ range h := by
        by_contra hr
        have h3 := hθK y fun hc => hr (image_subset_range _ _ hc)
        split_ifs at h3 <;> linarith
      obtain ⟨p, rfl⟩ := hr
      rw [hθh] at h1 h2
      have hp1 : -(1 / 2) < (p.2 : ℝ) := by
        by_contra hc
        rw [clampTime_of_le (not_lt.mp hc)] at h1
        exact lt_irrefl _ h1
      have hp2 : (p.2 : ℝ) < 1 / 2 := by
        by_contra hc
        rw [clampTime_of_ge (not_lt.mp hc)] at h2
        exact lt_irrefl _ h2
      refine ⟨p, rfl, ?_, hσh p⟩
      change θ (h p) = p.2
      rw [hθh, clampTime_of_mem hp1.le hp2.le]
  have hdirmid : ∀ y : OnePoint E, -(1 / 2) < Θ y → Θ y < 1 / 2 → ‖dir y‖ = 1 := by
    intro y h1 h2
    obtain ⟨p, -, -, h3⟩ := hmid y h1 h2
    rw [h3]
    exact mem_sphere_zero_iff_norm.mp p.1.2
  set f : OnePoint E → OnePoint E := fun y =>
    if Θ y ≤ -(1 / 2) then ((0 : E) : OnePoint E)
    else if 1 / 2 ≤ Θ y then OnePoint.infty
    else ((suspensionRadius (Θ y) • dir y : E) : OnePoint E) with hf
  have hflo : ∀ y, Θ y ≤ -(1 / 2) → f y = ((0 : E) : OnePoint E) := fun y hy => ite_eq_left hy
  have hfhi : ∀ y, 1 / 2 ≤ Θ y → f y = OnePoint.infty := fun y hy => by
    change (if Θ y ≤ -(1 / 2) then _ else if 1 / 2 ≤ Θ y then _ else _) = _
    rw [ite_eq_right (by linarith), ite_eq_left hy]
  have hfmid : ∀ y, -(1 / 2) < Θ y → Θ y < 1 / 2 →
      f y = ((suspensionRadius (Θ y) • dir y : E) : OnePoint E) := fun y h1 h2 => by
    change (if Θ y ≤ -(1 / 2) then _ else if 1 / 2 ≤ Θ y then _ else _) = _
    rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2)]
  have hnorm : ∀ y, -(1 / 2) < Θ y → Θ y < 1 / 2 →
      ‖suspensionRadius (Θ y) • dir y‖ = suspensionRadius (Θ y) := fun y h1 h2 => by
    rw [norm_smul, hdirmid y h1 h2, mul_one,
      Real.norm_of_nonneg (suspensionRadius_nonneg h1.le h2.le)]
  have hrc : ∀ t : ℝ, t < 1 / 2 → ContinuousAt suspensionRadius t := fun t ht =>
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr ht.ne')
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hΘy := hΘc.continuousAt (x := y)
    rcases lt_trichotomy (Θ y) (-(1 / 2)) with h0 | h0 | h0
    · exact absurd (hΘI y).1 (not_le.mpr h0)
    · change Tendsto f (𝓝 y) (𝓝 (f y))
      rw [hflo y h0.le]
      intro W hW
      rw [mem_map]
      have h1 : (fun v : E => (v : OnePoint E)) ⁻¹' W ∈ 𝓝 (0 : E) :=
        OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hW
      obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp h1
      have h2 : Tendsto (fun z => suspensionRadius (Θ z)) (𝓝 y) (𝓝 0) := by
        have h3 := (hrc (Θ y) (by rw [h0]; norm_num)).tendsto.comp hΘy.tendsto
        have h4 : suspensionRadius (Θ y) = 0 := by
          rw [h0, suspensionRadius, add_neg_cancel, zero_div]
        rwa [h4] at h3
      filter_upwards [h2.eventually (gt_mem_nhds hε),
        hΘy.tendsto.eventually (gt_mem_nhds (show Θ y < 1 / 2 by rw [h0]; norm_num))]
        with z hz hz2
      change f z ∈ W
      rcases le_or_gt (Θ z) (-(1 / 2)) with h5 | h5
      · rw [hflo z h5]
        exact mem_of_mem_nhds hW
      · rw [hfmid z h5 hz2]
        refine hεW (mem_ball_zero_iff.mpr ?_)
        rwa [hnorm z h5 hz2]
    rcases lt_trichotomy (Θ y) (1 / 2) with h1 | h1 | h1
    · obtain ⟨p, hp, hpΘ, -⟩ := hmid y h0 h1
      have hr : y ∈ (fun v : E => (v : OnePoint E)) '' range h :=
        ⟨h p, mem_range_self _, hp.symm⟩
      have h2 : ContinuousOn dir ((fun v : E => (v : OnePoint E)) '' range h) := by
        rintro _ ⟨v, hv, rfl⟩
        refine ContinuousAt.continuousWithinAt ?_
        rw [OnePoint.continuousAt_coe]
        exact hσc.continuousAt (hh.isOpen_range.mem_nhds hv)
      have h3 : ContinuousAt dir y :=
        h2.continuousAt ((OnePoint.isOpenEmbedding_coe.isOpenMap _ hh.isOpen_range).mem_nhds hr)
      have h4 : ContinuousAt (fun z => ((suspensionRadius (Θ z) • dir z : E) : OnePoint E)) y :=
        OnePoint.continuous_coe.continuousAt.comp
          (((hrc (Θ y) h1).comp hΘy).smul h3)
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [hΘy.tendsto.eventually (lt_mem_nhds h0),
        hΘy.tendsto.eventually (gt_mem_nhds h1)] with z hz hz2
      exact hfmid z hz hz2
    · change Tendsto f (𝓝 y) (𝓝 (f y))
      rw [hfhi y h1.ge]
      intro W hW
      rw [mem_map]
      obtain ⟨L, ⟨-, hL⟩, hLW⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hW
      obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
      set M : ℝ := max R 0 + 1 with hM
      have hM0 : 0 < M := by positivity
      have h2 : ∀ᶠ z in 𝓝 y, (M - 1) / (2 * (M + 1)) < Θ z := by
        refine hΘy.tendsto.eventually (lt_mem_nhds ?_)
        rw [h1, div_lt_iff₀ (by positivity)]
        linarith
      filter_upwards [h2, hΘy.tendsto.eventually
        (lt_mem_nhds (show -(1 / 2) < Θ y by rw [h1]; norm_num))] with z hz hz2
      change f z ∈ W
      rcases lt_or_ge (Θ z) (1 / 2) with h5 | h5
      · rw [hfmid z hz2 h5]
        refine hLW (Or.inl (mem_image_of_mem _ fun hc => ?_))
        have h6 := mem_closedBall_zero_iff.mp (hR hc)
        rw [hnorm z hz2 h5] at h6
        have h7 : M < suspensionRadius (Θ z) := by
          rw [suspensionRadius, lt_div_iff₀ (by linarith)]
          rw [div_lt_iff₀ (by positivity)] at hz
          nlinarith
        have h8 : R < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
        linarith
      · rw [hfhi z h5]
        exact hLW (Or.inr rfl)
    · exact absurd (hΘI y).2 (not_le.mpr h1)
  set t₀ : ℝ := -(3 / 4) with ht₀
  have ht₀I : t₀ ∈ Ioo (-1 : ℝ) 1 := hI (by norm_num [ht₀]) (by norm_num [ht₀])
  have hsurj : Surjective f := by
    intro w
    induction w using OnePoint.rec with
    | infty =>
      refine ⟨OnePoint.infty, hfhi _ ?_⟩
      change (1 / 2 : ℝ) ≤ 1 / 2
      norm_num
    | coe v =>
      rcases eq_or_ne v 0 with rfl | hv
      · refine ⟨(h (bicollarPoint s₀' t₀ ht₀I) : OnePoint E), hflo _ ?_⟩
        change θ (h _) ≤ -(1 / 2)
        rw [hθh]
        change clampTime t₀ ≤ -(1 / 2)
        rw [clampTime_of_le (by norm_num [ht₀])]
      set t : ℝ := (‖v‖ - 1) / (2 * (‖v‖ + 1)) with ht
      have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have ht1 : -(1 / 2) < t := by
        rw [ht, lt_div_iff₀ (by positivity)]
        linarith
      have ht2 : t < 1 / 2 := by
        rw [ht, div_lt_iff₀ (by positivity)]
        linarith
      have htI : t ∈ Ioo (-1 : ℝ) 1 := hI (by linarith) (by linarith)
      have hsm : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 :=
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)
      set p : Bicollar E := bicollarPoint ⟨‖v‖⁻¹ • v, hsm⟩ t htI with hp
      have h1 : Θ (h p : OnePoint E) = t := by
        change θ (h p) = t
        rw [hθh]
        exact clampTime_of_mem ht1.le ht2.le
      refine ⟨(h p : OnePoint E), ?_⟩
      rw [hfmid _ (h1 ▸ ht1) (h1 ▸ ht2), h1]
      congr 1
      change suspensionRadius t • σ (h p) = v
      rw [hσh, ht, suspensionRadius_inv (norm_nonneg v)]
      change ‖v‖ • ‖v‖⁻¹ • v = v
      rw [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
  have hregular : ∀ y, f y ∉ ({OnePoint.infty, ((0 : E) : OnePoint E)} : Set (OnePoint E)) →
      -(1 / 2) < Θ y ∧ Θ y < 1 / 2 := by
    intro y hy
    constructor
    · by_contra hc
      exact hy (Or.inr (hflo y (not_lt.mp hc)))
    · by_contra hc
      exact hy (Or.inl (hfhi y (not_lt.mp hc)))
  have hinjoff : ∀ y y', f y = f y' →
      f y ∉ ({OnePoint.infty, ((0 : E) : OnePoint E)} : Set (OnePoint E)) → y = y' := by
    intro y y' he hy
    obtain ⟨h1, h2⟩ := hregular y hy
    obtain ⟨h3, h4⟩ := hregular y' (he ▸ hy)
    obtain ⟨p, hp, hpΘ, hpdir⟩ := hmid y h1 h2
    obtain ⟨p', hp', hpΘ', hpdir'⟩ := hmid y' h3 h4
    have he' : suspensionRadius (Θ y) • dir y = suspensionRadius (Θ y') • dir y' :=
      OnePoint.coe_injective ((hfmid y h1 h2).symm.trans (he.trans (hfmid y' h3 h4)))
    have hr : suspensionRadius (Θ y) = suspensionRadius (Θ y') := by
      have h5 := congrArg norm he'
      rwa [hnorm y h1 h2, hnorm y' h3 h4] at h5
    have ht : Θ y = Θ y' := suspensionRadius_injOn ⟨h1, h2⟩ ⟨h3, h4⟩ hr
    rw [← hr] at he'
    have hs : dir y = dir y' :=
      smul_right_injective E (suspensionRadius_pos h1 h2).ne' he'
    have hpp : p = p' := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · exact hpdir.symm.trans (hs.trans hpdir')
      · rw [← hpΘ, ← hpΘ', ht]
    rw [hp, hp', hpp]
  let c : ProperQuotient (OnePoint E) (OnePoint E)
      ({OnePoint.infty, ((0 : E) : OnePoint E)} : Set (OnePoint E)) :=
    { f := f, surjective := hsurj, proper := hfc.isProperMap, injective_off := hinjoff }
  have hfib : ∀ y, f y = ((0 : E) : OnePoint E) → ∃ a ∈ A, y = (a : OnePoint E) := by
    intro y hy
    have h1 : Θ y ≤ -(1 / 2) := by
      by_contra h1
      rcases lt_or_ge (Θ y) (1 / 2) with h2 | h2
      · rw [hfmid y (not_le.mp h1) h2] at hy
        have h3 := congrArg norm (OnePoint.coe_injective hy)
        rw [hnorm y (not_le.mp h1) h2, norm_zero] at h3
        exact (suspensionRadius_pos (not_le.mp h1) h2).ne' h3
      · rw [hfhi y h2] at hy
        exact OnePoint.infty_ne_coe _ hy
    induction y using OnePoint.rec with
    | infty =>
      change (1 / 2 : ℝ) ≤ -(1 / 2) at h1
      norm_num at h1
    | coe y =>
      change θ y ≤ -(1 / 2) at h1
      refine ⟨y, ?_, rfl⟩
      by_cases hr : y ∈ range h
      · obtain ⟨p, rfl⟩ := hr
        rw [hθh] at h1
        have hp : (p.2 : ℝ) ≤ -(1 / 2) := by
          by_contra hc
          have h2 : -(1 / 2) < clampTime p.2 :=
            lt_max_of_lt_right (lt_min (by norm_num) (not_le.mp hc))
          exact not_le.mpr h2 h1
        refine ⟨Or.inl (hneg p (lt_of_le_of_lt hp (by norm_num))), ?_⟩
        rintro ⟨q, hq, he⟩
        rw [hinj he] at hq
        exact not_lt.mpr hp hq.1
      · have h2 := hθK y fun hc => hr (image_subset_range _ _ hc)
        split_ifs at h2 with h3
        · exact ⟨Or.inl h3, fun hc => hr (image_subset_range _ _ hc)⟩
        · linarith
  have hfA : ∀ a ∈ A, f (a : OnePoint E) = ((0 : E) : OnePoint E) := by
    intro a ha
    refine hflo _ ?_
    change θ a ≤ -(1 / 2)
    by_cases hr : a ∈ range h
    · obtain ⟨p, rfl⟩ := hr
      have h1 : (p.2 : ℝ) < 0 := (hrange p).mp (hAD ha)
      have h2 : (p.2 : ℝ) ≤ -(1 / 2) := by
        by_contra hc
        exact ha.2 (mem_image_of_mem _ ⟨not_le.mp hc, lt_trans h1 (by norm_num)⟩)
      rw [hθh, clampTime_of_le h2]
    · rw [hθK a fun hc => hr (image_subset_range _ _ hc), ite_eq_left (hAD ha)]
  have hcell : ∀ V : Set E, IsOpen V → A ⊆ V →
      ∃ j : E → E, IsOpenEmbedding j ∧ A ⊆ range j ∧ range j ⊆ V := by
    intro V hV hAV
    set e : E := h (bicollarPoint s₀' 0 (hI (by norm_num) (by norm_num))) with he
    have hΘe : Θ (e : OnePoint E) = 0 := by
      change θ e = 0
      rw [he, hθh]
      exact clampTime_of_mem (by norm_num [bicollarPoint]) (by norm_num [bicollarPoint])
    have hfe : f (e : OnePoint E) = ((s₀ : E) : OnePoint E) := by
      rw [hfmid _ (by rw [hΘe]; norm_num) (by rw [hΘe]; norm_num), hΘe]
      have h1 : suspensionRadius 0 = 1 := by norm_num [suspensionRadius]
      rw [h1, one_smul]
      congr 1
      change σ e = s₀
      rw [he, hσh]
      rfl
    have hs₀0 : s₀ ≠ 0 := by
      intro hc
      have h1 := mem_sphere_zero_iff_norm.mp hs₀
      rw [hc, norm_zero] at h1
      exact zero_ne_one h1
    have hn : ((s₀ : E) : OnePoint E) ∉
        ({OnePoint.infty, ((0 : E) : OnePoint E)} : Set (OnePoint E)) := by
      rintro (hc | hc)
      · exact OnePoint.coe_ne_infty _ hc
      · exact hs₀0 (OnePoint.coe_injective hc)
    obtain ⟨d⟩ := nonempty_puncture_homeomorph e
    obtain ⟨l⟩ := nonempty_puncture_homeomorph s₀
    set c' := c.restrictPuncture hn (e : OnePoint E) hfe with hc'
    have hne : (⟨((0 : E) : OnePoint E), ProperQuotient.second_mem_puncture hn⟩ :
        puncture ((s₀ : E) : OnePoint E)) ≠
        ⟨OnePoint.infty, ProperQuotient.first_mem_puncture hn⟩ := fun hc =>
      OnePoint.coe_ne_infty _ (congrArg Subtype.val hc)
    set W : Set (puncture (e : OnePoint E)) :=
      Subtype.val ⁻¹' ((fun v : E => (v : OnePoint E)) '' V) with hW
    have hWo : IsOpen W :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ hV).preimage continuous_subtype_val
    obtain ⟨j, hj, h1, h2⟩ := ProperQuotient.cell_neighborhood_two_fibers d l.isOpenEmbedding
      ⟨((0 : E) : OnePoint E), ProperQuotient.second_mem_puncture hn⟩
      ⟨OnePoint.infty, ProperQuotient.first_mem_puncture hn⟩ c' hne W hWo (by
        intro y hy
        have h3 : f y.1 = ((0 : E) : OnePoint E) := congrArg Subtype.val hy
        obtain ⟨a, ha, h4⟩ := hfib _ h3
        exact ⟨a, hAV ha, h4.symm⟩)
    have h3 : ∀ x, ∃ v ∈ V, (v : OnePoint E) = (j x).1 := fun x => h2 (mem_range_self x)
    choose k hkV hk using h3
    have hkj : (fun v : E => (v : OnePoint E)) ∘ k = Subtype.val ∘ j := funext hk
    refine ⟨k, ?_, ?_, range_subset_iff.mpr hkV⟩
    · refine IsOpenEmbedding.of_comp k OnePoint.isOpenEmbedding_coe ?_
      rw [hkj]
      exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp hj
    · intro a ha
      have hae : (a : OnePoint E) ∈ puncture (e : OnePoint E) := by
        intro hc
        have h4 : a = e := OnePoint.coe_injective hc
        refine ha.2 (hSN ?_)
        rw [h4, he]
        exact mem_image_of_mem _ rfl
      obtain ⟨x, hx⟩ := h1 (show (⟨a, hae⟩ : puncture (e : OnePoint E)) ∈ c'.fiber _ from
        Subtype.ext (hfA a ha))
      refine ⟨x, OnePoint.coe_injective ?_⟩
      rw [hk, hx]
  obtain ⟨g, hgc, ⟨C, hCD, hCc, hgid, hgC⟩, hgA, hginj⟩ := exists_shrinking hAc hD hAD hcell
  have hgK : ∀ x ∈ D ∪ S, g x ∈ D ∪ S := by
    intro x hx
    by_cases hxC : x ∈ C
    · have h1 : g x ∈ C := hgC ▸ mem_image_of_mem g hxC
      exact Or.inl (hCD h1)
    · rwa [hgid x hxC]
  have hgsurj : ∀ z ∈ D ∪ S, ∃ x ∈ D ∪ S, g x = z := by
    intro z hz
    by_cases hzC : z ∈ C
    · rw [← hgC] at hzC
      obtain ⟨x, hx, h1⟩ := hzC
      exact ⟨x, Or.inl (hCD hx), h1⟩
    · exact ⟨z, hz, hgid z hzC⟩
  have hΘK : ∀ x ∈ D ∪ S, Θ (x : OnePoint E) ≤ 0 := by
    intro x hx
    change θ x ≤ 0
    by_cases hr : x ∈ range h
    · obtain ⟨p, rfl⟩ := hr
      have h1 : (p.2 : ℝ) ≤ 0 := by
        rcases hx with hx | hx
        · exact ((hrange p).mp hx).le
        · obtain ⟨q, hq, he⟩ := hx
          rw [hinj he] at hq
          exact hq.le
      rw [hθh]
      exact max_le (by norm_num) ((min_le_right _ _).trans h1)
    · have h1 : x ∈ D := hx.resolve_right fun hc => hr (hNK.trans (image_subset_range _ _) (hSN hc))
      rw [hθK x fun hc => hr (image_subset_range _ _ hc), ite_eq_left h1]
      norm_num
  set F : E → E := fun x => suspensionRadius (Θ (x : OnePoint E)) • dir (x : OnePoint E) with hF
  have hfF : ∀ x ∈ D ∪ S, f (x : OnePoint E) = (F x : OnePoint E) := by
    intro x hx
    rcases le_or_gt (Θ (x : OnePoint E)) (-(1 / 2)) with h1 | h1
    · have h2 : Θ (x : OnePoint E) = -(1 / 2) := le_antisymm h1 (hΘI _).1
      rw [hflo _ h1, hF]
      dsimp only
      rw [h2, suspensionRadius, add_neg_cancel, zero_div, zero_smul]
    · exact hfmid _ h1 (lt_of_le_of_lt (hΘK x hx) (by norm_num))
  have hFc : ContinuousOn F (D ∪ S) := by
    have h1 : ContinuousOn (fun x : E => (F x : OnePoint E)) (D ∪ S) :=
      (hfc.comp OnePoint.continuous_coe).continuousOn.congr fun x hx => (hfF x hx).symm
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.continuousOn_iff.mpr h1
  have hFfib : ∀ x ∈ D ∪ S, ∀ y ∈ D ∪ S, F x = F y → g x = g y := by
    intro x hx y hy he
    have he' : f (x : OnePoint E) = f (y : OnePoint E) := by
      rw [hfF x hx, hfF y hy, he]
    by_cases h0 : F x = 0
    · have h1 : f (x : OnePoint E) = ((0 : E) : OnePoint E) := by rw [hfF x hx, h0]
      obtain ⟨a, ha, h2⟩ := hfib _ h1
      obtain ⟨b, hb, h3⟩ := hfib _ (he'.symm.trans h1)
      rw [OnePoint.coe_injective h2, OnePoint.coe_injective h3]
      exact hgA a ha b hb
    · have h1 : f (x : OnePoint E) ∉
          ({OnePoint.infty, ((0 : E) : OnePoint E)} : Set (OnePoint E)) := by
        rw [hfF x hx]
        rintro (hc | hc)
        · exact OnePoint.coe_ne_infty _ hc
        · exact h0 (OnePoint.coe_injective hc)
      rw [OnePoint.coe_injective (hinjoff _ _ he' h1)]
  have hgfib : ∀ x ∈ D ∪ S, ∀ y ∈ D ∪ S, g x = g y → F x = F y := by
    intro x hx y hy he
    rcases hginj x y he with h1 | ⟨h1, h2⟩
    · rw [h1]
    · have h3 := (hfF x hx).symm.trans (hfA x h1)
      have h4 := (hfF y hy).symm.trans (hfA y h2)
      exact OnePoint.coe_injective (h3.trans h4.symm)
  have hFball : ∀ x ∈ D ∪ S, F x ∈ closedBall (0 : E) 1 := by
    intro x hx
    refine mem_closedBall_zero_iff.mpr ?_
    have h0 := hΘK x hx
    rcases le_or_gt (Θ (x : OnePoint E)) (-(1 / 2)) with h1 | h1
    · have h2 : Θ (x : OnePoint E) = -(1 / 2) := le_antisymm h1 (hΘI _).1
      rw [hF]
      dsimp only
      rw [h2, suspensionRadius, add_neg_cancel, zero_div, zero_smul, norm_zero]
      exact zero_le_one
    · rw [hF]
      dsimp only
      rw [hnorm _ h1 (lt_of_le_of_lt h0 (by norm_num)), suspensionRadius,
        div_le_one (by linarith)]
      linarith
  have hFsurj : ∀ v ∈ closedBall (0 : E) 1, ∃ x ∈ D ∪ S, F x = v := by
    intro v hv
    have hv1 := mem_closedBall_zero_iff.mp hv
    rcases eq_or_ne v 0 with rfl | hv0
    · have h1 : h (bicollarPoint s₀' t₀ ht₀I) ∈ A := by
        have h2 : h (bicollarPoint s₀' t₀ ht₀I) ∈ D := hneg _ (by norm_num [bicollarPoint, ht₀])
        refine ⟨Or.inl h2, ?_⟩
        rintro ⟨q, hq, he⟩
        rw [hinj he] at hq
        have h3 := hq.1
        norm_num [bicollarPoint, ht₀] at h3
      exact ⟨_, Or.inl (hAD h1), OnePoint.coe_injective
        ((hfF _ (Or.inl (hAD h1))).symm.trans (hfA _ h1))⟩
    set t : ℝ := (‖v‖ - 1) / (2 * (‖v‖ + 1)) with ht
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have ht1 : -(1 / 2) < t := by
      rw [ht, lt_div_iff₀ (by positivity)]
      linarith
    have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have htI : t ∈ Ioo (-1 : ℝ) 1 := hI (by linarith) (by linarith)
    have hsm : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv0)
    set p : Bicollar E := bicollarPoint ⟨‖v‖⁻¹ • v, hsm⟩ t htI with hp
    have h1 : h p ∈ D ∪ S := by
      rcases lt_or_eq_of_le ht0 with h2 | h2
      · exact Or.inl (hneg p h2)
      · exact Or.inr (mem_image_of_mem _ h2)
    have h2 : Θ (h p : OnePoint E) = t := by
      change θ (h p) = t
      rw [hθh]
      exact clampTime_of_mem ht1.le (le_trans ht0 (by norm_num))
    refine ⟨h p, h1, ?_⟩
    rw [hF]
    dsimp only
    rw [h2]
    change suspensionRadius t • σ (h p) = v
    rw [hσh, ht, suspensionRadius_inv (norm_nonneg v)]
    change ‖v‖ • ‖v‖⁻¹ • v = v
    rw [smul_smul, mul_inv_cancel₀ hvp.ne', one_smul]
  have : CompactSpace (D ∪ S : Set E) := isCompact_iff_compactSpace.mp hcl
  let gK : C((D ∪ S : Set E), (D ∪ S : Set E)) :=
    ⟨fun x => ⟨g x, hgK x x.2⟩, (hgc.comp continuous_subtype_val).subtype_mk _⟩
  let FK : C((D ∪ S : Set E), closedBall (0 : E) 1) :=
    ⟨fun x => ⟨F x, hFball x x.2⟩,
      (continuousOn_iff_continuous_domRestrict.mp hFc).subtype_mk _⟩
  have hgKs : Surjective gK := fun z => by
    obtain ⟨x, hx, h1⟩ := hgsurj z z.2
    exact ⟨⟨x, hx⟩, Subtype.ext h1⟩
  have hgKq : IsQuotientMap gK := IsQuotientMap.of_surjective_continuous hgKs gK.continuous
  have hfac : FactorsThrough FK gK := fun x y he =>
    Subtype.ext (hgfib x x.2 y y.2 (congrArg Subtype.val he))
  set G := hgKq.lift FK hfac with hG
  have hGg : ∀ x, G (gK x) = FK x := fun x =>
    DFunLike.congr_fun (hgKq.lift_comp FK hfac) x
  have hGb : Bijective G := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := hgKs a
      obtain ⟨y, rfl⟩ := hgKs b
      rw [hGg, hGg] at hab
      exact Subtype.ext (hFfib x x.2 y y.2 (congrArg Subtype.val hab))
    · intro v
      obtain ⟨x, hx, h1⟩ := hFsurj v v.2
      exact ⟨gK ⟨x, hx⟩, (hGg _).trans (Subtype.ext h1)⟩
  let Ge : (D ∪ S : Set E) ≃ₜ closedBall (0 : E) 1 :=
    G.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hGb)
  refine ⟨fun x => (Ge.symm x : E), IsEmbedding.subtypeVal.comp Ge.symm.isEmbedding, ?_, hfr,
    fun p x hp hx => ?_⟩
  · change range (Subtype.val ∘ Ge.symm) = D ∪ S
    rw [range_comp, Ge.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  have hpS : h p ∈ D ∪ S := Or.inr (mem_image_of_mem _ hp)
  have hpC : h p ∉ C := fun hc => disjoint_left.mp hSD (hCD hc) (mem_image_of_mem _ hp)
  have h1 : gK ⟨h p, hpS⟩ = ⟨h p, hpS⟩ := Subtype.ext (hgid _ hpC)
  have h2 : Θ (h p : OnePoint E) = 0 := by
    change θ (h p) = 0
    rw [hθh, hp]
    exact clampTime_of_mem (by norm_num) (by norm_num)
  have h3 : F (h p) = p.1 := by
    rw [hF]
    dsimp only
    rw [h2]
    have h4 : suspensionRadius 0 = 1 := by norm_num [suspensionRadius]
    rw [h4, one_smul]
    exact hσh p
  have h5 : Ge ⟨h p, hpS⟩ = x := by
    change G ⟨h p, hpS⟩ = x
    conv_lhs => rw [← h1]
    rw [hGg]
    exact Subtype.ext (h3.trans hx.symm)
  change (Ge.symm x : E) = h p
  rw [← h5, Ge.symm_apply_apply]

theorem exists_ball_of_bicollar {h : Bicollar E → E} (hh : IsOpenEmbedding h)
    (hrank : 1 < Module.rank ℝ E) :
    ∃ D : Set E, IsOpen D ∧ IsBounded D ∧ IsConnected D ∧ D ⊆ (middleSphere h)ᶜ ∧
      IsConnected (D ∪ middleSphere h)ᶜ ∧ frontier D = middleSphere h ∧
      ∃ φ : closedBall (0 : E) 1 → E, IsEmbedding φ ∧ range φ = D ∪ middleSphere h ∧
        ∀ (p : Bicollar E) (x : closedBall (0 : E) 1), (p.2 : ℝ) = 0 → (x : E) = p.1 →
          φ x = h p := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (lt_trans one_pos hrank)
  have hsph : IsConnected (sphere (0 : E) 1) := isConnected_sphere hrank 0 zero_le_one
  have : ConnectedSpace (sphere (0 : E) 1) := isConnected_iff_connectedSpace.mp hsph
  set S : Set E := middleSphere h with hS
  have hSc : IsCompact S := isCompact_middleSphere hh
  have hSo : IsOpen Sᶜ := hSc.isClosed.isOpen_compl
  obtain ⟨s₀, hs₀⟩ := hsph.nonempty
  set s₀' : sphere (0 : E) 1 := ⟨s₀, hs₀⟩ with hs₀'
  set P : Set (Bicollar E) := univ ×ˢ (Subtype.val ⁻¹' Ioo (0 : ℝ) 1) with hP
  set Q : Set (Bicollar E) := univ ×ˢ (Subtype.val ⁻¹' Ioo (-1 : ℝ) 0) with hQ
  have hside : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → a < b → IsPreconnected
      (Subtype.val ⁻¹' Ioo a b : Set (Ioo (-1 : ℝ) 1)) := by
    intro a b ha hb _
    refine IsInducing.subtypeVal.isPreconnected_image.mp ?_
    rw [image_preimage_eq_of_subset]
    · exact isPreconnected_Ioo
    rw [Subtype.range_coe]
    exact Ioo_subset_Ioo ha hb
  have hPc : IsPreconnected (h '' P) := by
    refine (isPreconnected_univ.prod (hside 0 1 (by norm_num) le_rfl one_pos)).image h
      hh.continuous.continuousOn
  have hQc : IsPreconnected (h '' Q) := by
    refine (isPreconnected_univ.prod (hside (-1) 0 le_rfl (by norm_num) (by norm_num))).image h
      hh.continuous.continuousOn
  have hPS : h '' P ⊆ Sᶜ := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    rw [hh.injective he] at hq
    exact hp.2.1.ne' hq
  have hQS : h '' Q ⊆ Sᶜ := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    rw [hh.injective he] at hq
    exact hp.2.2.ne hq
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hhalf' : (-(1 / 2) : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  set a : E := h (bicollarPoint s₀' (1 / 2) hhalf) with ha
  set b : E := h (bicollarPoint s₀' (-(1 / 2)) hhalf') with hb
  have haP : a ∈ h '' P := mem_image_of_mem _ ⟨mem_univ _, by norm_num [bicollarPoint]⟩
  have hbQ : b ∈ h '' Q := mem_image_of_mem _ ⟨mem_univ _, by norm_num [bicollarPoint]⟩
  set U : Set E := connectedComponentIn Sᶜ a with hU
  set V : Set E := connectedComponentIn Sᶜ b with hV
  have hPU : h '' P ⊆ U := hPc.subset_connectedComponentIn haP hPS
  have hQV : h '' Q ⊆ V := hQc.subset_connectedComponentIn hbQ hQS
  have hUo : IsOpen U := hSo.connectedComponentIn
  have hVo : IsOpen V := hSo.connectedComponentIn
  have hSne : S.Nonempty :=
    ⟨h (bicollarPoint s₀' 0 (by norm_num)), mem_image_of_mem _ rfl⟩
  have hcover : Sᶜ ⊆ U ∪ V := by
    intro x hx
    set C : Set E := connectedComponentIn Sᶜ x with hC
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hCo : IsOpen C := hSo.connectedComponentIn
    have hmeet : ∃ z ∈ C, z ∈ range h := by
      have h1 : (closure C ∩ S).Nonempty := by
        by_contra hc
        have h2 : closure C ⊆ Sᶜ := fun z hz hzS => hc ⟨z, hz, hzS⟩
        have h3 : closure C ⊆ C :=
          (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
            (subset_closure hxC) h2
        have h4 : IsClopen C := ⟨closure_subset_iff_isClosed.mp h3, hCo⟩
        have h5 := h4.eq_univ ⟨x, hxC⟩
        obtain ⟨z, hz⟩ := hSne
        exact connectedComponentIn_subset Sᶜ x (show z ∈ C by rw [h5]; trivial) hz
      obtain ⟨z, hz1, p, hp, he⟩ := h1
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz1 (range h) hh.isOpen_range
        (he ▸ mem_range_self p)
      exact ⟨w, hw2, hw1⟩
    obtain ⟨z, hzC, p, rfl⟩ := hmeet
    have hzS : h p ∉ S := connectedComponentIn_subset Sᶜ x hzC
    have hp0 : (p.2 : ℝ) ≠ 0 := fun hc => hzS (mem_image_of_mem _ hc)
    have hCz : C = connectedComponentIn Sᶜ (h p) := connectedComponentIn_eq hzC
    rcases lt_or_gt_of_ne hp0 with h1 | h1
    · have h2 : h p ∈ V := hQV (mem_image_of_mem _ ⟨mem_univ _, p.2.2.1, h1⟩)
      right
      rw [hV, connectedComponentIn_eq h2, ← hCz]
      exact hxC
    · have h2 : h p ∈ U := hPU (mem_image_of_mem _ ⟨mem_univ _, h1, p.2.2.2⟩)
      left
      rw [hU, connectedComponentIn_eq h2, ← hCz]
      exact hxC
  have hUV : U ∪ V = Sᶜ := Subset.antisymm
    (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)) hcover
  have haS : a ∈ Sᶜ := hPS haP
  have hbS : b ∈ Sᶜ := hQS hbQ
  have haU : a ∈ U := mem_connectedComponentIn haS
  have hbV : b ∈ V := mem_connectedComponentIn hbS
  have hdisj : Disjoint U V := by
    refine disjoint_left.mpr fun z hzU hzV => ?_
    have h1 : U = V := by
      rw [hU, hV, connectedComponentIn_eq hzU, connectedComponentIn_eq hzV]
    refine not_isPreconnected_compl_middleSphere hh ?_
    rw [← hS, ← hUV, h1, union_self]
    exact isPreconnected_connectedComponentIn
  obtain ⟨R, hR⟩ := hSc.isBounded.subset_closedBall 0
  set R' : ℝ := max R 1 with hR'
  have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set X : Set E := (closedBall (0 : E) R')ᶜ with hX
  have hXc : IsPreconnected X := by
    have h1 : X = (fun q : E × ℝ => q.2 • q.1) '' (sphere (0 : E) 1 ×ˢ Ioi R') := by
      ext x
      constructor
      · intro hx
        have h2 : R' < ‖x‖ := by
          rw [hX, mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
          exact hx
        have h3 : x ≠ 0 := norm_pos_iff.mp (hR'0.trans h2)
        refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm h3), h2⟩, ?_⟩
        change ‖x‖ • ‖x‖⁻¹ • x = x
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h3), one_smul]
      · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
        have hr0 : 0 < r := hR'0.trans hr
        rw [hX, mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_smul,
          Real.norm_of_nonneg hr0.le, mem_sphere_zero_iff_norm.mp hy, mul_one]
        exact hr
    rw [h1]
    exact (hsph.isPreconnected.prod isPreconnected_Ioi).image _
      (continuous_snd.smul continuous_fst).continuousOn
  have hXS : X ⊆ Sᶜ := fun x hx hxS =>
    hx (closedBall_subset_closedBall (le_max_left _ _) (hR hxS))
  obtain ⟨w, hw⟩ : X.Nonempty := by
    obtain ⟨w, hw⟩ := NormedSpace.exists_lt_norm ℝ E R'
    exact ⟨w, fun hc => hw.not_ge (mem_closedBall_zero_iff.mp hc)⟩
  have hXside : X ⊆ U ∨ X ⊆ V := by
    rcases hcover (hXS hw) with h1 | h1
    · left
      rw [hU, connectedComponentIn_eq h1]
      exact hXc.subset_connectedComponentIn hw hXS
    · right
      rw [hV, connectedComponentIn_eq h1]
      exact hXc.subset_connectedComponentIn hw hXS
  have hbounded : ∀ D : Set E, Disjoint X D → IsBounded D := fun D hD =>
    isBounded_closedBall.subset fun x hx => not_not.mp fun hc => disjoint_left.mp hD hc hx
  have hXne : X.Nonempty := ⟨w, hw⟩
  have hfinal : ∀ (D W : Set E), IsOpen D → IsOpen W → Disjoint D W → D ∪ W = Sᶜ →
      IsConnected D → IsConnected W → X ⊆ W → ∀ h' : Bicollar E → E, IsOpenEmbedding h' →
      middleSphere h' = S → (∀ p : Bicollar E, (p.2 : ℝ) < 0 → h' p ∈ D) →
      (∀ p : Bicollar E, 0 < (p.2 : ℝ) → h' p ∈ W) →
      (∀ (p : Bicollar E), (p.2 : ℝ) = 0 → ∃ q : Bicollar E, (q.2 : ℝ) = 0 ∧ q.1 = p.1 ∧
        h' q = h p) →
      ∃ D : Set E, IsOpen D ∧ IsBounded D ∧ IsConnected D ∧ D ⊆ Sᶜ ∧
      IsConnected (D ∪ S)ᶜ ∧ frontier D = S ∧
      ∃ φ : closedBall (0 : E) 1 → E, IsEmbedding φ ∧ range φ = D ∪ S ∧
        ∀ (p : Bicollar E) (x : closedBall (0 : E) 1), (p.2 : ℝ) = 0 → (x : E) = p.1 →
          φ x = h p := by
    intro D W hD hW hDW hDWS hDc hWc hXW h' hh' hS' hneg hpos hmid
    have hDb : IsBounded D := hbounded D (Set.disjoint_of_subset_left hXW hDW.symm)
    obtain ⟨φ, hφ, hφr, hfr, hφS⟩ := exists_ball_of_bicollar_side hh' hsph hD hW hDW
      (hS' ▸ hDWS) hDc hDb hneg hpos
    rw [hS'] at hφr hfr
    refine ⟨D, hD, hDb, hDc, hDWS ▸ subset_union_left, ?_, hfr, φ, hφ, hφr,
      fun p x hp hx => ?_⟩
    · have h1 : (D ∪ S)ᶜ = W := by
        rw [compl_union, ← hDWS, inter_union_distrib_left, compl_inter_self, empty_union,
          inter_eq_right]
        exact subset_compl_iff_disjoint_left.mpr hDW
      rw [h1]
      exact hWc
    · obtain ⟨q, hq0, hq1, hq⟩ := hmid p hp
      rw [hφS q x hq0 (hq1 ▸ hx), hq]
  have hUc : IsConnected U := ⟨⟨a, haU⟩, isPreconnected_connectedComponentIn⟩
  have hVc : IsConnected V := ⟨⟨b, hbV⟩, isPreconnected_connectedComponentIn⟩
  have hPmem : ∀ p : Bicollar E, 0 < (p.2 : ℝ) → h p ∈ U := fun p hp =>
    hPU (mem_image_of_mem _ ⟨mem_univ _, hp, p.2.2.2⟩)
  have hQmem : ∀ p : Bicollar E, (p.2 : ℝ) < 0 → h p ∈ V := fun p hp =>
    hQV (mem_image_of_mem _ ⟨mem_univ _, p.2.2.1, hp⟩)
  rcases hXside with hXU | hXV
  · exact hfinal V U hVo hUo hdisj.symm (by rw [union_comm, hUV]) hVc hUc hXU h hh rfl
      hQmem hPmem fun p hp => ⟨p, hp, rfl, rfl⟩
  · let flip : Bicollar E ≃ₜ Bicollar E :=
      (Homeomorph.refl _).prodCongr
        ((Homeomorph.neg ℝ).subtype fun t => by
          change t ∈ Ioo (-1 : ℝ) 1 ↔ -t ∈ Ioo (-1 : ℝ) 1
          simp only [mem_Ioo, neg_lt_neg_iff]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith)
    have hflip : ∀ p : Bicollar E, ((flip p).2 : ℝ) = -(p.2 : ℝ) := fun _ => rfl
    have hflip1 : ∀ p : Bicollar E, (flip p).1 = p.1 := fun _ => rfl
    have hflip2 : ∀ p, flip (flip p) = p := fun p => Prod.ext rfl (Subtype.ext (neg_neg _))
    refine hfinal U V hUo hVo hdisj hUV hUc hVc hXV (h ∘ flip) (hh.comp flip.isOpenEmbedding)
      ?_ (fun p hp => hPmem _ (by rw [hflip]; linarith))
      (fun p hp => hQmem _ (by rw [hflip]; linarith)) fun p hp => ?_
    · rw [hS]
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨flip p, ?_, rfl⟩
        change ((flip p).2 : ℝ) = 0
        rw [hflip, show (p.2 : ℝ) = 0 from hp, neg_zero]
      · rintro ⟨p, hp, rfl⟩
        refine ⟨flip p, ?_, congrArg h (hflip2 p)⟩
        change ((flip p).2 : ℝ) = 0
        rw [hflip, show (p.2 : ℝ) = 0 from hp, neg_zero]
    · refine ⟨flip p, ?_, hflip1 p, congrArg h (hflip2 p)⟩
      rw [hflip, hp, neg_zero]

end Brown

end Novikov
