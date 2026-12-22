module

public import Novikov.HomotopySphere.ArcStraighten
public import Novikov.HomotopySphere.ProductModel
public import Novikov.HomotopySphere.Collar
public import Novikov.HomotopySphere.PuncturedGluing
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Whitney.ArcExist
public import Novikov.SmoothCobordism.Whitney.ArcTube
public import Novikov.SmoothCobordism.Whitney.NormalTube
public import Novikov.SmoothCobordism.Whitney.MetricForms
public import Novikov.StableHomeomorphism.End.Cut.Disc
public import Novikov.WallSurgery.Tori.Tools
public import Novikov.WallSurgery.Normal.Pieces
public import Novikov.SmoothStructure.Handle.Fibre
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney
open Novikov.WallSurgery
open Novikov.EndCollar (isLocalDiffeomorphAt_of_injective_fderiv)

variable {n : ℕ}

def productPoint (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] (q : M × I) :
    (productCompactManifold (n := n) M).carrier :=
  q

theorem isLocalDiffeomorphAt_productHalfSpace (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold (closedModel n) ∞ M] (p : M × I) :
    IsLocalDiffeomorphAt ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
      (productPoint (n := n) M) p := by
  have key : ∀ (a z : M × I),
      extChartAt (manifoldModel (n + 1)) (productPoint (n := n) M a) (productPoint (n := n) M z) =
        vectorProdLinearEquiv n (extChartAt ((closedModel n).prod (𝓡∂ 1)) a z) := fun _ _ => rfl
  let back : (productCompactManifold (n := n) M).carrier → M × I := fun q => q
  have h₁ : ContMDiff ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
      (productPoint (n := n) M) := by
    intro a
    refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
    refine (vectorProdLinearEquiv n).contDiff.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
      (extChartAt_target_subset_range a (mem_extChartAt_target a))
    filter_upwards [extChartAt_target_mem_nhdsWithin a] with y hy
    exact (key a _).trans (congrArg _ ((extChartAt _ a).right_inv hy))
  have h₂ : ContMDiff (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ back := by
    intro a
    refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
    refine (vectorProdLinearEquiv n).symm.contDiff.contDiffWithinAt.congr_of_eventuallyEq_of_mem
      ?_ (extChartAt_target_subset_range a (mem_extChartAt_target a))
    filter_upwards [extChartAt_target_mem_nhdsWithin a] with y hy
    set z := (extChartAt (manifoldModel (n + 1)) a).symm y with hz
    have e : vectorProdLinearEquiv n (extChartAt ((closedModel n).prod (𝓡∂ 1)) (back a)
        (back z)) = y := (key (back a) (back z)).symm.trans ((extChartAt _ a).right_inv hy)
    exact (vectorProdLinearEquiv n).injective
      (e.trans ((vectorProdLinearEquiv n).apply_symm_apply y).symm)
  let Φ : PartialDiffeomorph ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) (M × I)
      (productCompactManifold (n := n) M).carrier ∞ :=
    { toFun := productPoint (n := n) M
      invFun := back
      source := univ
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun _ _ => rfl
      right_inv' := fun _ _ => rfl
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := h₁.contMDiffOn
      contMDiffOn_invFun := h₂.contMDiffOn }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ p)

theorem isLocalDiffeomorphAt_affineTime (t₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (s : I)
    (h0 : 0 < (s : ℝ)) (h1 : (s : ℝ) < 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun r : I => t₀ + r * Δ) s := by
  let back : ℝ → I := fun y => projIcc 0 1 zero_le_one ((y - t₀) / Δ)
  have hback : ∀ y ∈ Ioo t₀ (t₀ + Δ), (back y : ℝ) = (y - t₀) / Δ := fun y hy => by
    have h : (y - t₀) / Δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hy.1]) hΔ.le, (div_le_one hΔ).2 (by linarith [hy.2])⟩
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)
  have hf : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (fun r : I => t₀ + r * Δ) :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_subtypeVal_Icc
  let Φ : PartialDiffeomorph (𝓡∂ 1) 𝓘(ℝ, ℝ) I ℝ ∞ :=
    { toFun := fun r => t₀ + r * Δ
      invFun := back
      source := {r | 0 < (r : ℝ) ∧ (r : ℝ) < 1}
      target := Ioo t₀ (t₀ + Δ)
      map_source' := fun r hr => ⟨lt_add_of_pos_right _ (mul_pos hr.1 hΔ),
        (add_lt_add_iff_left t₀).2 (mul_lt_of_lt_one_left hΔ hr.2)⟩
      map_target' := fun y hy => by
        change 0 < (back y : ℝ) ∧ (back y : ℝ) < 1
        rw [hback y hy]
        exact ⟨div_pos (by linarith [hy.1]) hΔ, (div_lt_one hΔ).2 (by linarith [hy.2])⟩
      left_inv' := fun r hr => by
        have h : t₀ + (r : ℝ) * Δ ∈ Ioo t₀ (t₀ + Δ) :=
          ⟨lt_add_of_pos_right _ (mul_pos hr.1 hΔ),
            (add_lt_add_iff_left t₀).2 (mul_lt_of_lt_one_left hΔ hr.2)⟩
        refine Subtype.ext ?_
        rw [hback _ h, add_sub_cancel_left, mul_div_cancel_right₀ _ hΔ.ne']
      right_inv' := fun y hy => by
        rw [hback y hy, div_mul_cancel₀ _ hΔ.ne', add_sub_cancel]
      open_source := (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
      open_target := isOpen_Ioo
      contMDiffOn_toFun := hf.contMDiffOn
      contMDiffOn_invFun := (contMDiffOn_projIcc.comp
        ((contDiff_id.sub contDiff_const).div_const Δ).contMDiff.contMDiffOn fun y hy =>
          ⟨div_nonneg (by linarith [hy.1]) hΔ.le, (div_le_one hΔ).2 (by linarith [hy.2])⟩) }
  exact Φ.isLocalDiffeomorphAt _ _ _ ⟨h0, h1⟩

theorem isLocalDiffeomorphAt_scaleCollarTime {δ : ℝ} (hδ : 0 < δ) (s : I) (hs : (s : ℝ) < 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (fun r : I => Collaring.atTime (δ * r)) s := by
  let back : Collaring.Time → I := fun y => projIcc 0 1 zero_le_one (Collaring.time y / δ)
  have hback : ∀ y, Collaring.time y < δ → (back y : ℝ) = Collaring.time y / δ := fun y hy => by
    have h : Collaring.time y / δ ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Collaring.time_nonneg y) hδ.le, (div_le_one hδ).2 hy.le⟩
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)
  have htime : ∀ r : I, Collaring.time (Collaring.atTime (δ * r)) = δ * r := fun r =>
    Collaring.time_atTime_of_nonneg (mul_nonneg hδ.le r.2.1)
  have hlt : ∀ r : I, (r : ℝ) < 1 → δ * r < δ := fun r hr => mul_lt_of_lt_one_right hδ hr
  let Φ : PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) I Collaring.Time ∞ :=
    { toFun := fun r => Collaring.atTime (δ * r)
      invFun := back
      source := {r | (r : ℝ) < 1}
      target := {y | Collaring.time y < δ}
      map_source' := fun r hr => by
        change Collaring.time (Collaring.atTime (δ * r)) < δ
        rw [htime]
        exact hlt r hr
      map_target' := fun y hy => by
        change (back y : ℝ) < 1
        rw [hback y hy, div_lt_one hδ]
        exact hy
      left_inv' := fun r hr => by
        have h : Collaring.time (Collaring.atTime (δ * r)) < δ := by
          rw [htime]
          exact hlt r hr
        refine Subtype.ext ?_
        rw [hback _ h, htime, mul_div_cancel_left₀ _ hδ.ne']
      right_inv' := fun y hy => by
        rw [hback y hy, mul_div_cancel₀ _ hδ.ne', Collaring.atTime_time]
      open_source := isOpen_lt continuous_subtype_val continuous_const
      open_target := isOpen_lt Collaring.contMDiff_time.continuous continuous_const
      contMDiffOn_toFun := (Collaring.contMDiffOn_atTime.comp
        (contMDiffOn_univ.2 ((contDiff_const.mul contDiff_id).contMDiff.comp
          contMDiff_subtypeVal_Icc)) fun r _ => mul_nonneg hδ.le r.2.1).mono (subset_univ _)
      contMDiffOn_invFun := (contMDiffOn_projIcc.comp
        ((contDiff_id.div_const δ).contMDiff.comp Collaring.contMDiff_time).contMDiffOn
          fun y hy => ⟨div_nonneg (Collaring.time_nonneg y) hδ.le,
            (div_le_one hδ).2 (le_of_lt hy)⟩) }
  exact Φ.isLocalDiffeomorphAt _ _ _ hs

theorem isLocalDiffeomorphAt_reverseScaleTime {δ : ℝ} (hδ : 0 < δ) (s : I) (hs : 0 < (s : ℝ)) :
    IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ (fun r : I => Collaring.atTime (δ * (1 - r))) s := by
  let back : Collaring.Time → I := fun y => projIcc 0 1 zero_le_one (1 - Collaring.time y / δ)
  have hback : ∀ y, Collaring.time y < δ → (back y : ℝ) = 1 - Collaring.time y / δ := fun y hy => by
    have h : 1 - Collaring.time y / δ ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 ((div_le_one hδ).2 hy.le),
        sub_le_self _ (div_nonneg (Collaring.time_nonneg y) hδ.le)⟩
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)
  have htime : ∀ r : I, Collaring.time (Collaring.atTime (δ * (1 - r))) = δ * (1 - r) := fun r =>
    Collaring.time_atTime_of_nonneg (mul_nonneg hδ.le (sub_nonneg.2 r.2.2))
  have hlt : ∀ r : I, 0 < (r : ℝ) → δ * (1 - r) < δ := fun r hr =>
    mul_lt_of_lt_one_right hδ (by linarith)
  let Φ : PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) I Collaring.Time ∞ :=
    { toFun := fun r => Collaring.atTime (δ * (1 - r))
      invFun := back
      source := {r | 0 < (r : ℝ)}
      target := {y | Collaring.time y < δ}
      map_source' := fun r hr => by
        change Collaring.time (Collaring.atTime (δ * (1 - r))) < δ
        rw [htime]
        exact hlt r hr
      map_target' := fun y hy => by
        change 0 < (back y : ℝ)
        rw [hback y hy, sub_pos, div_lt_one hδ]
        exact hy
      left_inv' := fun r hr => by
        have h : Collaring.time (Collaring.atTime (δ * (1 - r))) < δ := by
          rw [htime]
          exact hlt r hr
        refine Subtype.ext ?_
        rw [hback _ h, htime, mul_div_cancel_left₀ _ hδ.ne', sub_sub_cancel]
      right_inv' := fun y hy => by
        rw [hback y hy, sub_sub_cancel, mul_div_cancel₀ _ hδ.ne', Collaring.atTime_time]
      open_source := isOpen_lt continuous_const continuous_subtype_val
      open_target := isOpen_lt Collaring.contMDiff_time.continuous continuous_const
      contMDiffOn_toFun := (Collaring.contMDiffOn_atTime.comp
        (contMDiffOn_univ.2 ((contDiff_const.mul (contDiff_const.sub contDiff_id)).contMDiff.comp
          contMDiff_subtypeVal_Icc)) fun r _ =>
            mul_nonneg hδ.le (sub_nonneg.2 r.2.2)).mono (subset_univ _)
      contMDiffOn_invFun := (contMDiffOn_projIcc.comp
        ((contDiff_const.sub (contDiff_id.div_const δ)).contMDiff.comp
          Collaring.contMDiff_time).contMDiffOn fun y hy =>
            ⟨sub_nonneg.2 ((div_le_one hδ).2 hy.le),
              sub_le_self _ (div_nonneg (Collaring.time_nonneg y) hδ.le)⟩) }
  exact Φ.isLocalDiffeomorphAt _ _ _ hs

theorem isLocalDiffeomorphAt_atTime {h : ℝ} (hh : 0 < h) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ Collaring.atTime h := by
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡∂ 1) ℝ Collaring.Time ∞ :=
    { toFun := Collaring.atTime
      invFun := Collaring.time
      source := Ioi 0
      target := {y | 0 < Collaring.time y}
      map_source' := fun r hr => by
        change 0 < Collaring.time (Collaring.atTime r)
        rwa [Collaring.time_atTime_of_nonneg (le_of_lt hr)]
      map_target' := fun _ hy => hy
      left_inv' := fun r hr => Collaring.time_atTime_of_nonneg (le_of_lt hr)
      right_inv' := fun y _ => Collaring.atTime_time y
      open_source := isOpen_Ioi
      open_target := isOpen_lt continuous_const Collaring.contMDiff_time.continuous
      contMDiffOn_toFun := Collaring.contMDiffOn_atTime.mono Ioi_subset_Ici_self
      contMDiffOn_invFun := Collaring.contMDiff_time.contMDiffOn }
  exact Φ.isLocalDiffeomorphAt _ _ _ hh

theorem isLocalDiffeomorphAt_chartTranslate {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]
    {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) (u₀ u : Fin n → ℝ)
    (hu : u₀ + u ∈ e.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ (fun v => e.symm (u₀ + v)) u := by
  let Φ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℝ) (closedModel n) (Fin n → ℝ) M ∞ :=
    { toFun := fun v => e.symm (u₀ + v)
      invFun := fun y => e y - u₀
      source := {v | u₀ + v ∈ e.target}
      target := e.source
      map_source' := fun _ hv => e.map_target hv
      map_target' := fun y hy => by
        change u₀ + (e y - u₀) ∈ e.target
        rw [add_sub_cancel]
        exact e.map_source hy
      left_inv' := fun v hv => by
        rw [e.right_inv hv, add_sub_cancel_left]
      right_inv' := fun y hy => by
        rw [add_sub_cancel, e.left_inv hy]
      open_source := e.open_target.preimage (continuous_const.add continuous_id)
      open_target := e.open_source
      contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas he).comp
        (contDiff_const.add contDiff_id).contMDiff.contMDiffOn fun _ hv => hv
      contMDiffOn_invFun := (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas he) }
  exact Φ.isLocalDiffeomorphAt _ _ _ hu

theorem isLocalDiffeomorphAt_collarCoordinates {M V : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] {κ : M × EuclideanHalfSpace 1 → V}
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) (u₀ u : Fin n → ℝ)
    (hu : u₀ + u ∈ e.target) {h : ℝ} (hh : 0 < h) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞
      (fun z => κ (e.symm (u₀ + z.1), Collaring.atTime z.2)) (u, h) := by
  have h₁ := WallSurgery.Normal.isLocalDiffeomorphAt_prodMap
    (isLocalDiffeomorphAt_chartTranslate he u₀ u hu) (isLocalDiffeomorphAt_atTime hh)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact IsLocalDiffeomorphAt.comp (hf := h₁) (hg := hκ.isLocalDiffeomorph _)

theorem isCompact_collarBelow {M V : Type u} [TopologicalSpace M] [CompactSpace M]
    [TopologicalSpace V] {κ : M × EuclideanHalfSpace 1 → V} (hκ : Continuous κ) (ε : ℝ) :
    IsCompact (κ '' {q | q.2.1 0 ≤ ε}) := by
  refine IsCompact.image ?_ hκ
  have e : {q : M × EuclideanHalfSpace 1 | q.2.1 0 ≤ ε} =
      (fun p : M × ℝ => (p.1, Collaring.atTime p.2)) '' (univ ×ˢ Icc 0 ε) := by
    ext q
    constructor
    · intro hq
      exact ⟨(q.1, Collaring.time q.2), ⟨mem_univ _, Collaring.time_nonneg _, hq⟩,
        Prod.ext rfl (Collaring.atTime_time _)⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      change Collaring.time (Collaring.atTime p.2) ≤ ε
      rw [Collaring.time_atTime_of_nonneg hp.1]
      exact hp.2
  rw [e]
  exact (isCompact_univ.prod isCompact_Icc).image
    (continuous_fst.prodMk (Collaring.continuous_atTime.comp continuous_snd))

theorem exists_lastLevel {M V : Type u} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M] [TopologicalSpace V] [T2Space V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] {κ : M × EuclideanHalfSpace 1 → V}
    (hκ : IsOpenEmbedding κ) (g : V → M × EuclideanHalfSpace 1) (hg : ∀ q, g (κ q) = q)
    (hgs : ∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g (κ q))
    (γ : ℝ → V) (hγ : ContMDiff 𝓘(ℝ, ℝ) (manifoldModel (n + 1)) ∞ γ) {s e H : ℝ} (hH : 0 < H)
    (hse : s < e) (hs : ∃ q : M × EuclideanHalfSpace 1, γ s = κ q ∧ q.2.1 0 = H / 4)
    (he : ∀ q : M × EuclideanHalfSpace 1, q.2.1 0 ≤ H → γ e ≠ κ q) :
    ∃ (ε a : ℝ) (q : M × EuclideanHalfSpace 1), 0 < ε ∧ ε < H ∧ s < a ∧ a < e ∧ γ a = κ q ∧
      q.2.1 0 = ε ∧ (∃ c, 0 < c ∧ HasDerivAt (fun t => (g (γ t)).2.1 0) c a) ∧
      ∀ t ∈ Ioc a e, ∀ q : M × EuclideanHalfSpace 1, q.2.1 0 ≤ ε → γ t ≠ κ q := by
  set τh : ℝ → ℝ := fun t => (g (γ t)).2.1 0 with hτh
  set O : Set ℝ := γ ⁻¹' range κ with hO
  have hOo : IsOpen O := hκ.isOpen_range.preimage hγ.continuous
  have hτs : ∀ t ∈ O, ContDiffAt ℝ ∞ τh t := by
    rintro t ⟨q, hq⟩
    have h₁ : ContMDiffAt 𝓘(ℝ, ℝ) ((closedModel n).prod (𝓡∂ 1)) ∞ (g ∘ γ) t :=
      (hq ▸ hgs q).comp t hγ.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.1 (Collaring.contMDiff_time.contMDiffAt.comp t h₁.snd)
  set S : Set ℝ := {t ∈ O | deriv τh t = 0} with hS
  have hnull : MeasureTheory.volume (τh '' S) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun t ht => ?_) fun _ _ => ?_
    · have h := ((hτs t ht.1).differentiableAt (by simp)).hasDerivAt
      rw [ht.2] at h
      have h' := h.hasFDerivAt
      rw [ContinuousLinearMap.toSpanSingleton_zero] at h'
      exact h'.hasFDerivWithinAt
    · change LinearMap.det (0 : ℝ →ₗ[ℝ] ℝ) = 0
      simp
  obtain ⟨ε, hε, hεS⟩ : ∃ ε ∈ Ioo (H / 2) (3 * H / 4), ε ∉ τh '' S := by
    have h : MeasureTheory.volume (Ioo (H / 2) (3 * H / 4) \ τh '' S) ≠ 0 := by
      rw [MeasureTheory.measure_sdiff_null hnull, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    obtain ⟨ε, hε⟩ := MeasureTheory.nonempty_of_measure_ne_zero h
    exact ⟨ε, hε.1, hε.2⟩
  have hε0 : 0 < ε := lt_trans (by linarith) hε.1
  have hεH : ε < H := lt_of_lt_of_le hε.2 (by linarith)
  set T : Set ℝ := Icc s e ∩ γ ⁻¹' (κ '' {q | q.2.1 0 ≤ ε}) with hT
  have hTc : IsClosed T :=
    isClosed_Icc.inter ((isCompact_collarBelow hκ.continuous ε).isClosed.preimage hγ.continuous)
  have hTb : BddAbove T := bddAbove_Icc.mono inter_subset_left
  obtain ⟨qs, hqs, hqsh⟩ := hs
  have hsT : s ∈ T := ⟨left_mem_Icc.2 hse.le, qs, by
    change qs.2.1 0 ≤ ε
    rw [hqsh]
    linarith [hε.1], hqs.symm⟩
  set a := sSup T with ha
  have haT : a ∈ T := hTc.csSup_mem ⟨s, hsT⟩ hTb
  obtain ⟨q, hqε, hqa⟩ := haT.2
  have hae : a < e := by
    refine lt_of_le_of_ne haT.1.2 fun h => ?_
    exact he q (le_trans hqε hεH.le) (by rw [← h, hqa])
  have hlow : IsOpen (κ '' {q : M × EuclideanHalfSpace 1 | q.2.1 0 < ε}) :=
    hκ.isOpenMap _ (isOpen_lt (Collaring.contMDiff_time.continuous.comp continuous_snd)
      continuous_const)
  have hqeq : q.2.1 0 = ε := by
    refine le_antisymm hqε (le_of_not_gt fun h => ?_)
    have h₀ : ∀ᶠ t in 𝓝 a, γ t ∈ κ '' {q : M × EuclideanHalfSpace 1 | q.2.1 0 < ε} :=
      hγ.continuous.continuousAt.preimage_mem_nhds (hlow.mem_nhds ⟨q, h, hqa⟩)
    have h₁ := h₀.filter_mono (nhdsWithin_le_nhds (s := Ioi a))
    have h₂ : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a e := Ioo_mem_nhdsGT hae
    obtain ⟨t, ht, ht'⟩ := (h₁.and h₂).exists
    obtain ⟨q', hq', e'⟩ := ht
    have htT : t ∈ T := ⟨⟨le_trans haT.1.1 ht'.1.le, ht'.2.le⟩, q',
      show q'.2.1 0 ≤ ε from le_of_lt hq', e'⟩
    exact absurd (le_csSup hTb htT) (not_le.2 ht'.1)
  have hsa : s < a := by
    refine lt_of_le_of_ne haT.1.1 fun h => ?_
    have h₁ : κ q = κ qs := by rw [hqa, ← h, hqs]
    have h₂ := hκ.injective h₁
    rw [h₂, hqsh] at hqeq
    linarith [hε.1]
  have haO : a ∈ O := ⟨q, hqa⟩
  have hτha : τh a = ε := by
    change (g (γ a)).2.1 0 = ε
    rw [← hqa, hg, hqeq]
  have hd := ((hτs a haO).differentiableAt (by simp)).hasDerivAt
  have hne : deriv τh a ≠ 0 := fun h => hεS ⟨a, ⟨haO, h⟩, hτha⟩
  have hpos : 0 < deriv τh a := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) hne.symm
    have h₁ : ∀ᶠ t in 𝓝[>] a, slope τh a t < 0 :=
      ((hasDerivAt_iff_tendsto_slope.1 hd).eventually_lt_const h).filter_mono
        (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
    have h₂ : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a e := Ioo_mem_nhdsGT hae
    have h₀ : ∀ᶠ t in 𝓝 a, t ∈ O := hOo.mem_nhds haO
    have h₃ := h₀.filter_mono (nhdsWithin_le_nhds (s := Ioi a))
    obtain ⟨t, ht, ht', htO⟩ := (h₁.and (h₂.and h₃)).exists
    obtain ⟨q', hq'⟩ := htO
    have h₄ : τh t < ε := by
      rw [slope_def_field, div_lt_iff₀ (sub_pos.2 ht'.1), zero_mul, sub_neg, hτha] at ht
      exact ht
    have h₅ : q'.2.1 0 = τh t := by
      change q'.2.1 0 = (g (γ t)).2.1 0
      rw [← hq', hg]
    have htT : t ∈ T := ⟨⟨le_trans haT.1.1 ht'.1.le, ht'.2.le⟩, q',
      le_of_lt (h₅.trans_lt h₄), hq'⟩
    exact absurd (le_csSup hTb htT) (not_le.2 ht'.1)
  refine ⟨ε, a, q, hε0, hεH, hsa, hae, hqa.symm, hqeq, ⟨_, hpos, hd⟩, fun t ht q' hq' h => ?_⟩
  have htT : t ∈ T := ⟨⟨le_trans haT.1.1 ht.1.le, ht.2⟩, q', hq', h.symm⟩
  exact absurd (le_csSup hTb htT) (not_le.2 ht.1)

theorem mem_interior_collar {M V : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] {κ : M × EuclideanHalfSpace 1 → V}
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    (q : M × EuclideanHalfSpace 1) :
    κ q ∈ (manifoldModel (n + 1)).interior V ↔ 0 < q.2.1 0 := by
  have h := (hκ.isLocalDiffeomorph q).isInteriorPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)
  refine h.symm.trans ?_
  change q ∈ ((closedModel n).prod (𝓡∂ 1)).interior (M × EuclideanHalfSpace 1) ↔ _
  rw [ModelWithCorners.interior_prod]
  have h₁ : q.1 ∈ (closedModel n).interior M := BoundarylessManifold.isInteriorPoint
  have h₂ : q.2 ∈ (𝓡∂ 1).interior (EuclideanHalfSpace 1) ↔ 0 < q.2.1 0 := by
    change (𝓡∂ 1) q.2 ∈ interior (range (𝓡∂ 1)) ↔ _
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    rfl
  exact ⟨fun hq => h₂.1 hq.2, fun hq => ⟨h₁, h₂.2 hq⟩⟩

theorem exists_partialDiffeomorph_of_isLocalDiffeomorph {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G] {J₁ : ModelWithCorners ℝ E H}
    {J₂ : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace G N] {f : M → N} {x : M} (h : IsLocalDiffeomorphAt J₁ J₂ ∞ f x) :
    ∃ Φ : PartialDiffeomorph J₁ J₂ M N ∞, x ∈ Φ.source ∧ EqOn f Φ Φ.source := by
  have hx : h.localInverse.symm.source = h.localInverse.target := rfl
  refine ⟨h.localInverse.symm, h.localInverse_mem_target, fun y hy => ?_⟩
  have h₁ : h.localInverse.symm y ∈ h.localInverse.source := h.localInverse.symm.map_source hy
  have h₂ : f (h.localInverse (h.localInverse.symm y)) = h.localInverse.symm y :=
    h.localInverse_right_inv h₁
  have h₃ : h.localInverse (h.localInverse.symm y) = y := h.localInverse.right_inv hy
  rwa [h₃] at h₂

theorem exists_collarEnd {M V : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold (closedModel n) ∞ M] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] [IsManifold (manifoldModel (n + 1)) ∞ V]
    {κ : M × EuclideanHalfSpace 1 → V}
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    (g : V → M × EuclideanHalfSpace 1) (hg : ∀ q, g (κ q) = q)
    (hgs : ∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g (κ q))
    (N : (Fin n → ℝ) × ℝ → V) {O : Set ((Fin n → ℝ) × ℝ)} (hO : IsOpen O)
    (hN : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞ N z)
    {a : ℝ} (ha : ((0 : Fin n → ℝ), a) ∈ O) (q : M × EuclideanHalfSpace 1)
    (hq : N (0, a) = κ q) (hqa : 0 < q.2.1 0) {c : ℝ} (hc : 0 < c)
    (hd : HasDerivAt (fun t => (g (N (0, t))).2.1 0) c a) :
    ∃ (e : OpenPartialHomeomorph M (Fin n → ℝ)) (u₀ : Fin n → ℝ)
      (H : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ) (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
      (r t₀ m η : ℝ), e ∈ IsManifold.maximalAtlas (closedModel n) ∞ M ∧ 0 < r ∧ 0 < η ∧
      0 < m ∧ t₀ + η < a - 2 * η ∧ (∀ v ∈ ball (0 : Fin n → ℝ) r, u₀ + A v ∈ e.target) ∧
      (∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t < t₀ + η, H (v, t) = (A v, m * (t - t₀))) ∧
      (∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t ∈ Ioo (a - η) (a + η), (v, t) ∈ O ∧
        κ (e.symm (u₀ + (H (v, t)).1), Collaring.atTime (H (v, t)).2) = N (v, t)) ∧
      (∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t ∈ Ioo t₀ (a + η / 2),
        IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞
          (fun z => κ (e.symm (u₀ + (H z).1), Collaring.atTime (H z).2)) (v, t)) ∧
      (∀ v ∈ ball (0 : Fin n → ℝ) r, ∀ t < a + η, ContinuousAt
        (fun z => κ (e.symm (u₀ + (H z).1), Collaring.atTime (H z).2)) (v, t)) ∧
      StrictMonoOn (fun t => (H (0, t)).2) (Icc t₀ a) ∧ (H (0, a)).2 = q.2.1 0 := by
  set ε : ℝ := q.2.1 0 with hε
  set e : OpenPartialHomeomorph M (Fin n → ℝ) := chartAt (Fin n → ℝ) q.1 with he
  have hemax : e ∈ IsManifold.maximalAtlas (closedModel n) ∞ M :=
    IsManifold.chart_mem_maximalAtlas q.1
  have hqe : q.1 ∈ e.source := mem_chart_source _ q.1
  set u₀ : Fin n → ℝ := e q.1 with hu₀
  set Ψ : (Fin n → ℝ) × ℝ → V := fun z => κ (e.symm (u₀ + z.1), Collaring.atTime z.2) with hΨ
  set D : Set (M × EuclideanHalfSpace 1) := {p | p.1 ∈ e.source ∧ 0 < p.2.1 0} with hD
  have hDo : IsOpen D := (e.open_source.preimage continuous_fst).inter
    (isOpen_lt continuous_const (Collaring.contMDiff_time.continuous.comp continuous_snd))
  set OF : Set ((Fin n → ℝ) × ℝ) := O ∩ N ⁻¹' (κ '' D) with hOF
  have hNc : ContinuousOn N O := fun z hz => (hN z hz).contMDiffAt.continuousAt.continuousWithinAt
  have hOFo : IsOpen OF := hNc.isOpen_inter_preimage hO (hκ.isOpenEmbedding.isOpenMap _ hDo)
  set Λ : V → (Fin n → ℝ) × ℝ := fun w => (e (g w).1 - u₀, (g w).2.1 0) with hΛ
  set F : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ := fun z => Λ (N z) with hF
  have hinv : ∀ z ∈ OF, Ψ (F z) = N z ∧ 0 < (F z).2 ∧ u₀ + (F z).1 ∈ e.target := by
    rintro z ⟨-, p, hp, e'⟩
    have h₁ : F z = (e p.1 - u₀, p.2.1 0) := by
      change (e (g (N z)).1 - u₀, (g (N z)).2.1 0) = _
      rw [← e', hg]
    refine ⟨?_, by rw [h₁]; exact hp.2, ?_⟩
    · rw [h₁, ← e']
      change κ (e.symm (u₀ + (e p.1 - u₀)), Collaring.atTime (Collaring.time p.2)) = κ p
      rw [add_sub_cancel, e.left_inv hp.1, Collaring.atTime_time]
    · rw [h₁, add_sub_cancel]
      exact e.map_source hp.1
  have haF : ((0 : Fin n → ℝ), a) ∈ OF := ⟨ha, q, ⟨hqe, hqa⟩, hq.symm⟩
  have hFs : ContDiffOn ℝ ∞ F OF := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
    obtain ⟨hzO, p, hp, e'⟩ := hz
    have h₁ : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) ((closedModel n).prod (𝓡∂ 1)) ∞
        (fun z => g (N z)) z :=
      (e' ▸ hgs p : ContMDiffAt _ _ ∞ g (N z)).comp z (hN z hzO).contMDiffAt
    have h₂ : (g (N z)).1 ∈ e.source := by
      rw [← e', hg]
      exact hp.1
    have h₃ : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun z => e (g (N z)).1) z :=
      ((contMDiffOn_of_mem_maximalAtlas hemax).contMDiffAt
        (e.open_source.mem_nhds h₂)).comp z h₁.fst
    have h₄ : ContMDiffAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun z => Collaring.time (g (N z)).2) z :=
      Collaring.contMDiff_time.contMDiffAt.comp z h₁.snd
    have h₅ : ContDiffAt ℝ ∞ (fun z => e (g (N z)).1) z := contMDiffAt_iff_contDiffAt.1 h₃
    have h₆ : ContDiffAt ℝ ∞ (fun z => Collaring.time (g (N z)).2) z :=
      contMDiffAt_iff_contDiffAt.1 h₄
    exact contMDiffAt_iff_contDiffAt.2 ((h₅.sub contDiffAt_const).prodMk h₆)
  have hF0 : F (0, a) = (0, ε) := by
    change (e (g (N (0, a))).1 - u₀, (g (N (0, a))).2.1 0) = (0, ε)
    rw [hq, hg, ← hu₀, sub_self]
  have hFd : DifferentiableAt ℝ F (0, a) :=
    ((hFs.contDiffAt (hOFo.mem_nhds haF)).differentiableAt (by simp))
  have hFinj : Injective (fderiv ℝ F (0, a)) := by
    have h₁ := hinv _ haF
    have hΨd : IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) (manifoldModel (n + 1)) ∞ Ψ
        (F (0, a)) :=
      isLocalDiffeomorphAt_collarCoordinates hκ hemax u₀ _ h₁.2.2 h₁.2.1
    set L := (hN _ ha).localInverse with hL
    have hLN : ∀ᶠ z in 𝓝 ((0 : Fin n → ℝ), a), L (N z) = z :=
      (hN _ ha).localInverse_eventuallyEq_left
    have hLs : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞ L (Ψ (F (0, a))) := by
      rw [h₁.1]
      exact (hN _ ha).contMDiffOn_localInverse.contMDiffAt
        ((hN _ ha).localInverse_open_source.mem_nhds (hN _ ha).localInverse_mem_source)
    have hG : DifferentiableAt ℝ (L ∘ Ψ) (F (0, a)) :=
      (contMDiffAt_iff_contDiffAt.1 (hLs.comp _ hΨd.contMDiffAt)).differentiableAt (by simp)
    have heq : (L ∘ Ψ) ∘ F =ᶠ[𝓝 ((0 : Fin n → ℝ), a)] id := by
      filter_upwards [hOFo.mem_nhds haF, hLN] with z hz hz'
      change L (Ψ (F z)) = z
      rw [(hinv z hz).1, hz']
    have hchain := fderiv_comp ((0 : Fin n → ℝ), a) hG hFd
    rw [heq.fderiv_eq, fderiv_id] at hchain
    intro x y hxy
    have k : ∀ w, fderiv ℝ (L ∘ Ψ) (F (0, a)) (fderiv ℝ F (0, a) w) = w := fun w =>
      (DFunLike.congr_fun hchain w).symm
    rw [← k x, ← k y, hxy]
  have hFσ : 0 < (fderiv ℝ F (0, a) (0, 1)).2 := by
    have h₁ := hFd.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_const a (0 : Fin n → ℝ)).prodMk (hasDerivAt_id a))
    have h₂ := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt a h₁
    have h₃ : HasDerivAt (fun t => (F (0, t)).2) c a := hd
    have h₄ : (fderiv ℝ F (0, a) (0, 1)).2 = c := h₂.unique h₃
    rw [h₄]
    exact hc
  have hN0 : {v : Fin n → ℝ | u₀ + v ∈ e.target} ∈ 𝓝 (0 : Fin n → ℝ) := by
    refine (e.open_target.preimage (continuous_const.add continuous_id)).mem_nhds ?_
    change u₀ + 0 ∈ e.target
    rw [add_zero]
    exact e.map_source hqe
  obtain ⟨H, A, r, t₀, m, η, hr, hη, hm, ht₀, hHs, hHlin, hHF, hHinj, hHN, hHmono, hHa⟩ :=
    exists_collarStraightening F hOFo haF hFs hF0 hqa hFinj hFσ hN0
  have hdom : IsOpen (ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η)) := isOpen_ball.prod isOpen_Iio
  set G : Set ((Fin n → ℝ) × ℝ) :=
    ((ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η)) ∩ fderiv ℝ H ⁻¹' {L | Injective L}) ∩
      (ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η)) ∩ H ⁻¹' {w | u₀ + w.1 ∈ e.target} with hG
  have hGo : IsOpen G := by
    have h₁ : IsOpen ((ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η)) ∩
        fderiv ℝ H ⁻¹' {L | Injective L}) :=
      (hHs.continuousOn_fderiv_of_isOpen hdom (by simp)).isOpen_inter_preimage hdom
        ContinuousLinearMap.isOpen_injective
    have h₂ : IsOpen ((ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η)) ∩
        H ⁻¹' {w | u₀ + w.1 ∈ e.target}) :=
      hHs.continuousOn.isOpen_inter_preimage hdom
        (e.open_target.preimage (continuous_const.add continuous_fst))
    have e' : G = ((ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η)) ∩
        fderiv ℝ H ⁻¹' {L | Injective L}) ∩
        ((ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η)) ∩ H ⁻¹' {w | u₀ + w.1 ∈ e.target}) := by
      rw [hG, inter_assoc]
    rw [e']
    exact h₁.inter h₂
  set P : Set ((Fin n → ℝ) × ℝ) :=
    G ∩ ({z | z.2 < t₀ + η} ∪ (G ∩ H ⁻¹' {w | 0 < w.2})) with hP
  have hPo : IsOpen P := by
    have hGsub : G ⊆ ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η) := fun z hz => hz.1.2
    exact hGo.inter ((isOpen_lt continuous_snd continuous_const).union
      ((hHs.continuousOn.mono hGsub).isOpen_inter_preimage hGo
        (isOpen_lt continuous_const continuous_snd)))
  have hHt₀ : (H (0, t₀)).2 = 0 := by
    rw [hHlin 0 (mem_ball_self hr) t₀ (by linarith)]
    change m * (t₀ - t₀) = 0
    rw [sub_self, mul_zero]
  have hpos : ∀ t ∈ Ico (t₀ + η) (a + η), 0 < (H (0, t)).2 := by
    intro t ht
    rcases le_or_gt t a with h | h
    · rw [← hHt₀]
      exact hHmono (left_mem_Icc.2 (by linarith)) ⟨by linarith [ht.1], h⟩ (by linarith [ht.1])
    · obtain ⟨hO', e'⟩ := hHF 0 (mem_ball_self hr) t ⟨by linarith, ht.2⟩
      rw [e']
      exact (hinv _ hO').2.1
  set K : Set ((Fin n → ℝ) × ℝ) := {0} ×ˢ Icc t₀ (a + η / 2) with hK
  have hKP : K ⊆ P := by
    rintro ⟨v, t⟩ ⟨hv, ht⟩
    obtain rfl : v = 0 := hv
    have hta : t < a + η := lt_of_le_of_lt ht.2 (by linarith)
    have hmem : ((0 : Fin n → ℝ), t) ∈ ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η) :=
      ⟨mem_ball_self hr, hta⟩
    have hGm : ((0 : Fin n → ℝ), t) ∈ G :=
      ⟨⟨⟨hmem, hHinj t hta⟩, hmem⟩, hHN t ⟨ht.1, hta⟩⟩
    refine ⟨hGm, ?_⟩
    rcases lt_or_ge t (t₀ + η) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hGm, hpos t ⟨h, hta⟩⟩
  obtain ⟨U, I', hU, -, hKU, hKI, hUI⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : Fin n → ℝ))) (isCompact_Icc (a := t₀) (b := a + η / 2))
    hPo hKP
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.1 hU 0 (hKU rfl)
  have hAc : ∀ᶠ v : Fin n → ℝ in 𝓝 0, u₀ + A v ∈ e.target := by
    have h : Tendsto A (𝓝 (0 : Fin n → ℝ)) (𝓝 0) := by
      have := A.continuous.tendsto (0 : Fin n → ℝ)
      rwa [map_zero] at this
    exact h.eventually hN0
  obtain ⟨r₂, hr₂, hr₂A⟩ := Metric.eventually_nhds_iff_ball.1 hAc
  set ρ : ℝ := min r (min r₁ r₂) with hρ
  have hρ0 : 0 < ρ := lt_min hr (lt_min hr₁ hr₂)
  have hρr : ball (0 : Fin n → ℝ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hρ₁ : ball (0 : Fin n → ℝ) ρ ⊆ U :=
    (ball_subset_ball (le_trans (min_le_right _ _) (min_le_left _ _))).trans hr₁U
  have hρ₂ : ∀ v ∈ ball (0 : Fin n → ℝ) ρ, u₀ + A v ∈ e.target := fun v hv =>
    hr₂A v (ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hv)
  refine ⟨e, u₀, H, A, ρ, t₀, m, η, hemax, hρ0, hη, hm, ht₀, hρ₂,
    fun v hv => hHlin v (hρr hv), fun v hv t ht => ?_, fun v hv t ht => ?_, fun v hv t ht => ?_,
    hHmono, hHa⟩
  · obtain ⟨hO', e'⟩ := hHF v (hρr hv) t ht
    refine ⟨hO'.1, ?_⟩
    change Ψ (H (v, t)) = N (v, t)
    rw [e']
    exact (hinv _ hO').1
  · have hPm : (v, t) ∈ P := hUI ⟨hρ₁ hv, hKI ⟨ht.1.le, ht.2.le⟩⟩
    have hGm := hPm.1
    have hH2 : 0 < (H (v, t)).2 := by
      rcases hPm.2 with h | h
      · rw [hHlin v (hρr hv) t h]
        exact mul_pos hm (sub_pos.2 ht.1)
      · exact h.2
    have hHd : IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, (Fin n → ℝ) × ℝ) ∞ H (v, t) :=
      isLocalDiffeomorphAt_of_injective_fderiv rfl hdom hHs hGm.1.2 hGm.1.1.2
    exact IsLocalDiffeomorphAt.comp (hf := hHd)
      (hg := isLocalDiffeomorphAt_collarCoordinates hκ hemax u₀ _ hGm.2 hH2)
  · have hmem : (v, t) ∈ ball (0 : Fin n → ℝ) r ×ˢ Iio (a + η) := ⟨hρr hv, ht⟩
    have hHc : ContinuousAt H (v, t) := (hHs.contDiffAt (hdom.mem_nhds hmem)).continuousAt
    have htgt : u₀ + (H (v, t)).1 ∈ e.target := by
      rcases lt_or_ge t (t₀ + η) with h | h
      · rw [hHlin v (hρr hv) t h]
        exact hρ₂ v hv
      rcases lt_or_ge t (a + η / 2) with h' | h'
      · exact (hUI ⟨hρ₁ hv, hKI ⟨le_trans (by linarith) h, h'.le⟩⟩ : (v, t) ∈ P).1.2
      · obtain ⟨hO', e'⟩ := hHF v (hρr hv) t ⟨by linarith, ht⟩
        rw [e']
        exact (hinv _ hO').2.2
    have h₁ : ContinuousAt (fun z => e.symm (u₀ + (H z).1)) (v, t) :=
      (e.continuousAt_symm htgt).comp_of_eq (continuousAt_const.add hHc.fst) rfl
    exact hκ.isOpenEmbedding.continuous.continuousAt.comp
      (h₁.prodMk (Collaring.continuous_atTime.continuousAt.comp hHc.snd))

theorem isLocalDiffeomorphAt_collarProduct {M V : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) V] {κ : M × EuclideanHalfSpace 1 → V}
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) (u₀ : Fin n → ℝ)
    (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (L : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (β : I → EuclideanHalfSpace 1) (z : EuclideanSpace ℝ (Fin n)) (s : I)
    (hz : u₀ + A (L.symm z) ∈ e.target) (hβ : IsLocalDiffeomorphAt (𝓡∂ 1) (𝓡∂ 1) ∞ β s) :
    IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
      (fun p => κ (e.symm (u₀ + A (L.symm p.1)), β p.2)) (z, s) := by
  have hA : IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun w => A (L.symm w)) z := by
    refine isLocalDiffeomorphAt_of_injective_fderiv ?_ isOpen_univ
      (A.contDiff.comp L.symm.contDiff).contDiffOn (mem_univ _) ?_
    · rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]
    · have h : HasFDerivAt (fun w => A (L.symm w)) ((A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
          (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))) z :=
        A.hasFDerivAt.comp _ L.symm.hasFDerivAt
      change Injective (fderiv ℝ (fun w => A (L.symm w)) z)
      rw [h.fderiv]
      exact A.injective.comp L.symm.injective
  have hg : IsLocalDiffeomorphAt (𝓡 n) (closedModel n) ∞
      (fun w => e.symm (u₀ + A (L.symm w))) z :=
    IsLocalDiffeomorphAt.comp (hf := hA) (hg := isLocalDiffeomorphAt_chartTranslate he u₀ _ hz)
  have hp := WallSurgery.Normal.isLocalDiffeomorphAt_prodMap hg hβ
  exact IsLocalDiffeomorphAt.comp (hf := hp) (hg := hκ.isLocalDiffeomorph _)

theorem isSmoothOpenEmbedding_collarDisc {M : Type u} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]
    {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) (u₀ : Fin n → ℝ)
    (A : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (L : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (sc : openUnitBall n → EuclideanSpace ℝ (Fin n))
    (hsc : ∀ z, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ sc z)
    (ht : ∀ z, u₀ + A (L.symm (sc z)) ∈ e.target)
    (hi : Injective fun z => e.symm (u₀ + A (L.symm (sc z)))) :
    IsSmoothOpenEmbedding (𝓡 n) (closedModel n) (fun z => e.symm (u₀ + A (L.symm (sc z)))) := by
  have hl : IsLocalDiffeomorph (𝓡 n) (closedModel n) ∞
      (fun z => e.symm (u₀ + A (L.symm (sc z)))) := by
    intro z
    have hA : IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun w => A (L.symm w)) (sc z) := by
      refine isLocalDiffeomorphAt_of_injective_fderiv ?_ isOpen_univ
        (A.contDiff.comp L.symm.contDiff).contDiffOn (mem_univ _) ?_
      · rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun]
      · have h : HasFDerivAt (fun w => A (L.symm w)) ((A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp
            (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))) (sc z) :=
          A.hasFDerivAt.comp _ L.symm.hasFDerivAt
        change Injective (fderiv ℝ (fun w => A (L.symm w)) (sc z))
        rw [h.fderiv]
        exact A.injective.comp L.symm.injective
    exact IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := hsc z) (hg := hA))
      (hg := isLocalDiffeomorphAt_chartTranslate he u₀ _ (ht z))
  exact ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hl.contMDiff.continuous hi
    hl.isOpenMap, hl⟩

theorem isLocalDiffeomorphAt_ballScale {ρ : ℝ} (hρ : 0 < ρ) (z : openUnitBall n) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      (fun w : openUnitBall n => ρ • (w : EuclideanSpace ℝ (Fin n))) z := by
  have h₁ : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      (fun x : EuclideanSpace ℝ (Fin n) => ρ • x) z.1 := by
    have h : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ρ • x)
        (ρ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z.1 :=
      (hasFDerivAt_id z.1).const_smul ρ
    refine isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
      (contDiff_const_smul ρ).contDiffOn (mem_univ _) ?_
    rw [h.fderiv]
    exact smul_right_injective (EuclideanSpace ℝ (Fin n)) hρ.ne'
  have : Nonempty (openUnitBall n) := ⟨ballCenter n⟩
  classical
  have hv : IsSmoothOpenEmbedding (𝓡 n) (𝓡 n)
      (Subtype.val : openUnitBall n → EuclideanSpace ℝ (Fin n)) := by
    refine isSmoothOpenEmbedding_of_inverse (openUnitBall n).isOpen.isOpenEmbedding_subtypeVal
      contMDiff_subtype_val
      (fun x => if h : x ∈ openUnitBall n then ⟨x, h⟩ else ballCenter n)
      (fun a => dite_eq_left a.2) fun a => ?_
    refine contMDiffAt_opens ?_
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(openUnitBall n).isOpen.mem_nhds a.2] with x hx
    exact congrArg Subtype.val (dite_eq_left hx)
  exact IsLocalDiffeomorphAt.comp (hf := hv.isLocalDiffeomorph z) (hg := h₁)

end Novikov.HomotopySphere
