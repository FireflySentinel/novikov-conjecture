module

public import Novikov.HomotopySphere.HalfSpaceInverse
public import Novikov.HomotopySphere.ProductModel
public import OAI.DifferentialTopology.ManifoldRetracts
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u v

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

variable {n : ℕ}

theorem exists_ambient_retraction (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [Nonempty M] [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] :
    ∃ (A : Type) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : FiniteDimensional ℝ A)
      (e : M → A) (ρ : A → M) (U : Set A), IsOpen U ∧ range e ⊆ U ∧
        ContMDiff (closedModel n) 𝓘(ℝ, A) ∞ e ∧ ContMDiffOn 𝓘(ℝ, A) (closedModel n) ∞ ρ U ∧
          ∀ x, ρ (e x) = x := by
  obtain ⟨N, e₀, -, he₀, -⟩ := exists_embedding_euclidean_of_compact (I := closedModel n) (M := M)
  let h : range e₀ ≃ₜ M := he₀.isEmbedding.toHomeomorph.symm
  let : ChartedSpace (Fin n → ℝ) (range e₀) :=
    { atlas := (fun c : OpenPartialHomeomorph M (Fin n → ℝ) => h.transOpenPartialHomeomorph c) ''
        atlas (Fin n → ℝ) M
      chartAt := fun y => h.transOpenPartialHomeomorph (chartAt (Fin n → ℝ) (h y))
      mem_chart_source := fun y => mem_chart_source (Fin n → ℝ) (h y)
      chart_mem_atlas := fun y => mem_image_of_mem _ (chart_mem_atlas (Fin n → ℝ) (h y)) }
  have : HasGroupoid (range e₀) (contDiffGroupoid ∞ (closedModel n)) := ⟨by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine (contDiffGroupoid ∞ (closedModel n)).mem_of_eqOnSource
      (HasGroupoid.compatible hc hc') ⟨?_, fun x _ => ?_⟩
    · ext x
      simp
    · simp⟩
  have : IsManifold (closedModel n) ∞ (range e₀) := IsManifold.mk' _ _ _
  have : CompactSpace (range e₀) := h.symm.compactSpace
  have : Nonempty (range e₀) := ⟨h.symm (Classical.arbitrary M)⟩
  obtain ⟨R, -, hs⟩ := OAI.DifferentialTopology.exists_retract_of_manifold (closedModel n)
    (X := range e₀)
  have hchart : ∀ y : range e₀,
      (∀ᶠ a in 𝓝 (R.embed y), ContDiffAt ℝ ∞
        (fun a => extChartAt (closedModel n) y (R.retract (h := ⟨y⟩) a)) a) ∧
      ∀ᶠ z in 𝓝 (extChartAt (closedModel n) y y),
        ContDiffAt ℝ ∞ (fun z => R.embed ((extChartAt (closedModel n) y).symm z)) z := fun y => by
    have g := hs y y (mem_extChartAt_source (I := closedModel n) y)
    have g₁ := g.smoothAt
    have g₂ := g.inverseSmoothAt
    unfold OAI.DifferentialTopology.SmoothAt OAI.GeometricTopology.SmoothEmbedding.SmoothNear at g₁
    rw [OAI.DifferentialTopology.ambientMap_eq_comp] at g₁
    unfold OAI.DifferentialTopology.SmoothAt OAI.GeometricTopology.SmoothEmbedding.SmoothNear at g₂
    have : Nonempty (OAI.DifferentialTopology.extendedChart (closedModel n) y).targetSpace :=
      ⟨(0 : Fin n → ℝ)⟩
    rw [OAI.DifferentialTopology.ambientMap_eq_comp] at g₂
    exact ⟨g₁, g₂⟩
  have hembed : ContMDiff (closedModel n) 𝓘(ℝ, R.Ambient) ∞ R.embed := fun y => by
    have h₁ : ContDiffAt ℝ ∞ (fun z => R.embed ((extChartAt (closedModel n) y).symm z))
        (extChartAt (closedModel n) y y) := (hchart y).2.self_of_nhds
    have h₂ := h₁.contMDiffAt.comp y (contMDiffAt_extChartAt (I := closedModel n) (n := ∞) (x := y))
    refine h₂.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := closedModel n) y] with w hw
    exact (congrArg R.embed ((extChartAt (closedModel n) y).left_inv hw)).symm
  have hne : Nonempty (range e₀) := inferInstance
  set ρ₀ : R.Ambient → range e₀ := R.retract (h := hne) with hρ₀
  have hρ (y : range e₀) : ∀ᶠ a in 𝓝 (R.embed y),
      ContMDiffAt 𝓘(ℝ, R.Ambient) (closedModel n) ∞ ρ₀ a := by
    have hy : ρ₀ (R.embed y) = y := R.retract_embed y
    have hc : ContinuousAt ρ₀ (R.embed y) := by
      refine R.isEmbedding.tendsto_nhds_iff.2 ?_
      have h₁ := (R.smoothProjection y).self_of_nhds.continuousAt
      exact h₁
    have h₂ : ∀ᶠ a in 𝓝 (R.embed y), ρ₀ a ∈ (extChartAt (closedModel n) y).source :=
      hc.preimage_mem_nhds (by
        rw [hy]
        exact extChartAt_source_mem_nhds y)
    have h₃ : ∀ᶠ a in 𝓝 (R.embed y), ∀ᶠ b in 𝓝 a, ρ₀ b ∈ (extChartAt (closedModel n) y).source :=
      h₂.eventually_nhds
    filter_upwards [(hchart y).1, h₃] with a ha hs
    have h₄ : ContinuousAt ρ₀ a → ContMDiffAt 𝓘(ℝ, R.Ambient) (closedModel n) ∞ ρ₀ a := fun _ => by
      have h₅ := (contMDiffOn_extChartAt_symm (I := closedModel n) (n := ∞) y).contMDiffAt
        (s := (extChartAt (closedModel n) y).target)
        (x := extChartAt (closedModel n) y (ρ₀ a))
        ((isOpen_extChartAt_target y).mem_nhds
          ((extChartAt (closedModel n) y).map_source hs.self_of_nhds))
      have h₆ := h₅.comp a ha.contMDiffAt
      refine h₆.congr_of_eventuallyEq ?_
      filter_upwards [hs] with b hb
      exact ((extChartAt (closedModel n) y).left_inv hb).symm
    have h₇ : ContinuousAt ρ₀ a := by
      have h₈ : ContinuousAt (extChartAt (closedModel n) y).symm
          (extChartAt (closedModel n) y (ρ₀ a)) :=
        (continuousOn_extChartAt_symm y).continuousAt ((isOpen_extChartAt_target y).mem_nhds
          ((extChartAt (closedModel n) y).map_source hs.self_of_nhds))
      have h₅ : ContinuousAt (fun b => (extChartAt (closedModel n) y).symm
          (extChartAt (closedModel n) y (ρ₀ b))) a :=
        ContinuousAt.comp (f := fun b => extChartAt (closedModel n) y (ρ₀ b)) h₈ ha.continuousAt
      refine h₅.congr ?_
      filter_upwards [hs] with b hb
      exact (extChartAt (closedModel n) y).left_inv hb
    exact h₄ h₇
  refine ⟨R.Ambient, inferInstance, inferInstance, inferInstance, fun x => R.embed (h.symm x),
    fun a => h (ρ₀ a), interior {a | ContMDiffAt 𝓘(ℝ, R.Ambient) (closedModel n) ∞ ρ₀ a},
    isOpen_interior, ?_, ?_, ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (hρ (h.symm x))
  · have h₁ : ContMDiff (closedModel n) (closedModel n) ∞ h.symm := fun x => by
      refine contMDiffAt_iff.2 ⟨h.symm.continuous.continuousAt, ?_⟩
      refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin (I := closedModel n) x] with z hz
        change chartAt (Fin n → ℝ) (h (h.symm x)) (h (h.symm ((chartAt (Fin n → ℝ) x).symm z))) = z
        rw [h.apply_symm_apply, h.apply_symm_apply]
        exact (chartAt (Fin n → ℝ) x).right_inv (by simpa using hz)
      · change chartAt (Fin n → ℝ) (h (h.symm x))
          (h (h.symm ((chartAt (Fin n → ℝ) x).symm (chartAt (Fin n → ℝ) x x)))) =
            chartAt (Fin n → ℝ) x x
        rw [h.apply_symm_apply, h.apply_symm_apply, (chartAt (Fin n → ℝ) x).left_inv
          (mem_chart_source _ x)]
    exact hembed.comp h₁
  · have h₁ : ContMDiff (closedModel n) (closedModel n) ∞ h := fun y => by
      refine contMDiffAt_iff.2 ⟨h.continuous.continuousAt, ?_⟩
      refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [extChartAt_target_mem_nhdsWithin (I := closedModel n) y] with z hz
        change chartAt (Fin n → ℝ) (h y) (h (h.symm ((chartAt (Fin n → ℝ) (h y)).symm z))) = z
        rw [h.apply_symm_apply]
        refine (chartAt (Fin n → ℝ) (h y)).right_inv ?_
        have hz' := (extChartAt (closedModel n) y).map_target hz
        change z ∈ (chartAt (Fin n → ℝ) (h y)).target
        simp only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
          modelWithCornersSelf_coe, range_id, inter_univ] at hz
        exact hz
      · change chartAt (Fin n → ℝ) (h y)
          (h (h.symm ((chartAt (Fin n → ℝ) (h y)).symm (chartAt (Fin n → ℝ) (h y) (h y))))) =
            chartAt (Fin n → ℝ) (h y) (h y)
        rw [h.apply_symm_apply, (chartAt (Fin n → ℝ) (h y)).left_inv (mem_chart_source _ (h y))]
    exact h₁.comp_contMDiffOn fun a ha => (interior_subset ha).contMDiffWithinAt
  · change h (ρ₀ (R.embed (h.symm x))) = x
    rw [show ρ₀ (R.embed (h.symm x)) = h.symm x from R.retract_embed _, h.apply_symm_apply]

theorem range_manifoldModel (n : ℕ) : range (manifoldModel (n + 1)) = closedHalfSpace n := by
  refine Set.ext fun v => ⟨?_, fun hv => ⟨⟨v, fun i hi => ?_⟩, rfl⟩⟩
  · rintro ⟨x, rfl⟩
    exact x.2 0 rfl
  · obtain rfl : i = 0 := Fin.ext hi
    exact hv

theorem interior_closedHalfSpace : interior (closedHalfSpace n) = {y | 0 < y 0} := by
  have h : closedHalfSpace n = (fun y : Fin (n + 1) → ℝ => y 0) ⁻¹' Ici 0 := rfl
  have h₁ : IsOpenMap fun y : Fin (n + 1) → ℝ => y 0 := isOpenMap_eval 0
  rw [h, ← h₁.preimage_interior_eq_interior_preimage (continuous_apply 0), interior_Ici]
  rfl

section Ambient

variable {W : Type v} [TopologicalSpace W] [ChartedSpace (ManifoldHalfSpace (n + 1)) W]
  [IsManifold (manifoldModel (n + 1)) ∞ W]

theorem mem_boundary_iff_coordinate
    {c : OpenPartialHomeomorph W (ManifoldHalfSpace (n + 1))}
    (hc : c ∈ atlas (ManifoldHalfSpace (n + 1)) W) {w : W} (hw : w ∈ c.source) :
    w ∈ (manifoldModel (n + 1)).boundary W ↔ (c w).1 0 = 0 := by
  have h₀ : 0 ≤ (c w).1 0 := (c w).2 0 rfl
  have h₁ : (manifoldModel (n + 1)).IsInteriorPoint w ↔ 0 < (c w).1 0 := by
    rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := manifoldModel (n + 1))
      (show (∞ : ℕ∞ω) ≠ 0 by simp) hc hw, OpenPartialHomeomorph.extend_target, interior_inter,
      range_manifoldModel, interior_closedHalfSpace,
      (c.open_target.preimage (manifoldModel (n + 1)).continuous_symm).interior_eq]
    change (manifoldModel (n + 1)).symm (manifoldModel (n + 1) (c w)) ∈ c.target ∧
      0 < (c w).1 0 ↔ 0 < (c w).1 0
    rw [ModelWithCorners.left_inv]
    exact and_iff_right (c.map_source hw)
  change (manifoldModel (n + 1)).IsBoundaryPoint w ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, h₁, not_lt]
  exact ⟨fun h => le_antisymm h h₀, fun h => h.le⟩

theorem coordinate_extChartAt_eq_zero {p w : W} (hw : w ∈ (extChartAt (manifoldModel (n + 1)) p).source)
    (hb : w ∈ (manifoldModel (n + 1)).boundary W) :
    extChartAt (manifoldModel (n + 1)) p w 0 = 0 := by
  rw [extChartAt_source] at hw
  exact (mem_boundary_iff_coordinate (chart_mem_atlas _ p) hw).1 hb

theorem exists_boundaryFunction [T2Space W] [SigmaCompactSpace W] :
    ∃ f : W → ℝ, ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ w, 0 ≤ f w) ∧
      (∀ w ∈ (manifoldModel (n + 1)).boundary W, f w = 0) ∧
      ∀ p ∈ (manifoldModel (n + 1)).boundary W,
        0 < fderivWithin ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) p).symm) (closedHalfSpace n)
          (extChartAt (manifoldModel (n + 1)) p p) (Pi.single 0 1) := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source
    (I := manifoldModel (n + 1)) (M := W)
  set g : W → W → ℝ := fun a w => (chartAt (ManifoldHalfSpace (n + 1)) a w).1 0 with hg
  set f : W → ℝ := fun w => ∑ᶠ a, ρ a w • g a w with hf
  have hgsmooth : ∀ a, ∀ w ∈ (chartAt (ManifoldHalfSpace (n + 1)) a).source,
      ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (g a) w := fun a w hw => by
    have h₁ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        (extChartAt (manifoldModel (n + 1)) a) w := contMDiffAt_extChartAt' hw
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
      0).contDiff.contMDiff.contMDiffAt).comp w h₁
  refine ⟨f, ?_, fun w => ?_, fun w hw => ?_, fun p hp => ?_⟩
  · exact ρ.contMDiff_finsum_smul fun a w hw => hgsmooth a w (hρ a hw)
  · exact finsum_nonneg fun a => smul_nonneg (ρ.nonneg a w) ((chartAt (ManifoldHalfSpace (n + 1)) a w).2 0 rfl)
  · refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    rw [smul_eq_mul]
    by_cases h : ρ a w = 0
    · rw [h, zero_mul]
    have hwa : w ∈ (chartAt (ManifoldHalfSpace (n + 1)) a).source :=
      hρ a (subset_tsupport _ h)
    rw [show g a w = 0 from (mem_boundary_iff_coordinate (chart_mem_atlas _ a) hwa).1 hw,
      mul_zero]
  obtain ⟨Op, hOp, hfin⟩ := ρ.locallyFinite p
  set S := hfin.toFinset with hS
  have hzeroρ : ∀ a ∉ S, ∀ w ∈ Op, ρ a w = 0 := fun a ha w hw => by
    by_contra h
    exact ha (hfin.mem_toFinset.2 ⟨w, h, hw⟩)
  have hsum : ∀ w ∈ Op, f w = ∑ a ∈ S, ρ a w * g a w := fun w hw => by
    refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
    by_contra h
    exact ha (by simp [hzeroρ a h w hw])
  set ψ := extChartAt (manifoldModel (n + 1)) p with hψ
  set y₀ := ψ p with hy₀
  set e₀ : Fin (n + 1) → ℝ := Pi.single 0 1 with he₀
  have hy₀0 : y₀ 0 = 0 := coordinate_extChartAt_eq_zero (mem_extChartAt_source p) hp
  have hψp : ψ.symm y₀ = p := extChartAt_to_inv p
  have hH : y₀ ∈ closedHalfSpace n := hy₀0.ge
  have huniq : UniqueDiffWithinAt ℝ (closedHalfSpace n) y₀ := by
    have h := uniqueDiffOn_closedHalfSpace_inter (n := n) isOpen_univ
    rw [inter_univ] at h
    exact h y₀ hH
  have htarget : ψ.target ∈ 𝓝[closedHalfSpace n] y₀ := by
    have h := extChartAt_target_mem_nhdsWithin (I := manifoldModel (n + 1)) p
    rwa [range_manifoldModel] at h
  have hsymm : ContinuousWithinAt ψ.symm (closedHalfSpace n) y₀ :=
    ((continuousOn_extChartAt_symm p) y₀ (mem_extChartAt_target p)).mono_of_mem_nhdsWithin htarget
  have hsmoothsymm : ∀ (q : W → ℝ), ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ q p →
      DifferentiableWithinAt ℝ (q ∘ ψ.symm) (closedHalfSpace n) y₀ := fun q hq => by
    have h₁ := (contMDiffWithinAt_extChartAt_symm_target (I := manifoldModel (n + 1)) (n := ∞) p
      (mem_extChartAt_target p))
    rw [← hψ, ← hy₀] at h₁
    have h₂ := (hψp.symm ▸ hq : ContMDiffAt _ _ ∞ q (ψ.symm y₀)).comp_contMDiffWithinAt y₀ h₁
    exact (h₂.contDiffWithinAt.differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin htarget
  have hρdiff : ∀ a, DifferentiableWithinAt ℝ (ρ a ∘ ψ.symm) (closedHalfSpace n) y₀ := fun a =>
    hsmoothsymm _ ((ρ a).contMDiff p)
  have hterm : ∀ a ∈ S, ∃ d : (Fin (n + 1) → ℝ) →L[ℝ] ℝ,
      HasFDerivWithinAt (fun y => ρ a (ψ.symm y) * g a (ψ.symm y)) d (closedHalfSpace n) y₀ ∧
        0 ≤ d e₀ ∧ (0 < ρ a p → 0 < d e₀) := fun a _ => by
    by_cases hpa : p ∈ tsupport (ρ a)
    swap
    · have h₁ : ∀ᶠ y in 𝓝[closedHalfSpace n] y₀, ρ a (ψ.symm y) = 0 := by
        have h₂ : ∀ᶠ w in 𝓝 p, ρ a w = 0 := notMem_tsupport_iff_eventuallyEq.1 hpa
        exact hsymm.tendsto.eventually (hψp.symm ▸ h₂)
      have h₃ : ρ a p = 0 := image_eq_zero_of_notMem_tsupport hpa
      refine ⟨0, ?_, le_rfl, fun h => absurd h₃ h.ne'⟩
      refine (hasFDerivWithinAt_const (0 : ℝ) y₀ (closedHalfSpace n)).congr_of_eventuallyEq
        (h₁.mono fun y hy => by simp [hy]) ?_
      rw [hψp, h₃, zero_mul]
    have hpsource : p ∈ (chartAt (ManifoldHalfSpace (n + 1)) a).source := hρ a hpa
    set χ := extChartAt (manifoldModel (n + 1)) a with hχ
    have hpχ : p ∈ χ.source := by
      rw [hχ, extChartAt_source]
      exact hpsource
    set τ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := χ ∘ ψ.symm with hτ
    set O : Set (Fin (n + 1) → ℝ) := (manifoldModel (n + 1)).symm ⁻¹'
      ((chartAt (ManifoldHalfSpace (n + 1)) p).target ∩
        (chartAt (ManifoldHalfSpace (n + 1)) p).symm ⁻¹'
          (chartAt (ManifoldHalfSpace (n + 1)) a).source) with hO
    have hOopen : IsOpen O :=
      ((chartAt (ManifoldHalfSpace (n + 1)) p).isOpen_inter_preimage_symm
        (chartAt (ManifoldHalfSpace (n + 1)) a).open_source).preimage
          (manifoldModel (n + 1)).continuous_symm
    have hy₀O : y₀ ∈ O := by
      have h₁ : (manifoldModel (n + 1)).symm y₀ = chartAt (ManifoldHalfSpace (n + 1)) p p :=
        (manifoldModel (n + 1)).left_inv _
      refine ⟨?_, ?_⟩
      · rw [h₁]
        exact (chartAt _ p).map_source (mem_chart_source _ p)
      · rw [mem_preimage, h₁, (chartAt _ p).left_inv (mem_chart_source _ p)]
        exact hpsource
    have hsub : closedHalfSpace n ∩ O ⊆ ψ.target ∩ ψ.symm ⁻¹' χ.source := by
      rintro y ⟨hy, hyO⟩
      refine ⟨?_, ?_⟩
      · rw [hψ, extChartAt_target, range_manifoldModel]
        exact ⟨hyO.1, hy⟩
      · rw [mem_preimage, hχ, extChartAt_source]
        exact hyO.2
    have hτs : ContDiffOn ℝ ∞ τ (closedHalfSpace n ∩ O) := by
      refine (contDiffOn_ext_coord_change (I := manifoldModel (n + 1)) (n := ∞) a p).mono ?_
      intro y hy
      exact hsub hy
    have hτmaps : MapsTo τ (closedHalfSpace n ∩ O) (closedHalfSpace n) := fun y _ =>
      (chartAt (ManifoldHalfSpace (n + 1)) a (ψ.symm y)).2 0 rfl
    have hτzero : ∀ y ∈ O, y 0 = 0 → τ y 0 = 0 := fun y hyO hy0 => by
      have hy := hsub ⟨hy0.ge, hyO⟩
      refine coordinate_extChartAt_eq_zero hy.2 ?_
      have h₁ := ψ.map_target hy.1
      rw [hψ, extChartAt_source] at h₁
      refine (mem_boundary_iff_coordinate (chart_mem_atlas _ p) h₁).2 ?_
      have h₂ : ψ (ψ.symm y) 0 = y 0 := by rw [ψ.right_inv hy.1]
      exact h₂.trans hy0
    have hτsurj : Surjective (fderivWithin ℝ τ (closedHalfSpace n ∩ O) y₀) := by
      rw [fderivWithin_inter (hOopen.mem_nhds hy₀O)]
      have h' : (fderivWithin ℝ τ (closedHalfSpace n) y₀).IsInvertible := by
        have h₁ := (mdifferentiableWithinAt_extChartAt_symm (I := manifoldModel (n + 1)) (x := p)
          (mem_extChartAt_target p))
        have h₂ : MDifferentiableAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) χ p :=
          (contMDiffAt_extChartAt' (n := ∞) hpsource).mdifferentiableAt (by simp)
        have h₃ : (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) χ p).IsInvertible :=
          isInvertible_mfderiv_extChartAt hpχ
        have h₄ : (mfderivWithin 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1)) ψ.symm
            (range (manifoldModel (n + 1))) y₀).IsInvertible :=
          isInvertible_mfderivWithin_extChartAt_symm (mem_extChartAt_target p)
        have h₅ := mfderiv_comp_mfderivWithin_of_eq (x := y₀) h₂ h₁
          (by
            rw [range_manifoldModel]
            exact huniq.uniqueMDiffWithinAt) hψp
        have h₆ := h₃.comp h₄
        have h₇ : (mfderivWithin 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) τ
            (range (manifoldModel (n + 1))) y₀).IsInvertible := by
          rw [hτ, h₅]
          exact h₆
        rw [mfderivWithin_eq_fderivWithin, range_manifoldModel] at h₇
        exact h₇
      exact h'.bijective.surjective
    have hpos := normal_fderivWithin_pos hOopen hy₀O hy₀0 hτs hτzero hτmaps hτsurj
    have hτd : HasFDerivWithinAt (fun y => τ y 0)
        ((ContinuousLinearMap.proj 0).comp (fderivWithin ℝ τ (closedHalfSpace n ∩ O) y₀))
        (closedHalfSpace n) y₀ := by
      have h₁ := ((hτs.differentiableOn (by simp)) y₀ ⟨hH, hy₀O⟩).hasFDerivWithinAt
      have h₂ := h₁.mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hOopen.mem_nhds hy₀O)))
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        0).hasFDerivAt.comp_hasFDerivWithinAt y₀ h₂
    have hzero : τ y₀ 0 = 0 := hτzero y₀ hy₀O hy₀0
    have hprod := ((hρdiff a).hasFDerivWithinAt).mul hτd
    refine ⟨_, hprod, ?_, fun h => ?_⟩
    all_goals
      simp only [smul_apply, comp_apply,
        hzero, zero_smul, add_zero, smul_eq_mul, ContinuousLinearMap.coe_comp,
        ContinuousLinearMap.proj_apply, hψp]
    · exact mul_nonneg (ρ.nonneg a p) hpos.le
    · exact mul_pos h hpos
  choose! d hd hd0 hd1 using hterm
  have hder : HasFDerivWithinAt (f ∘ ψ.symm) (∑ a ∈ S, d a) (closedHalfSpace n) y₀ := by
    have h : ∀ᶠ y in 𝓝[closedHalfSpace n] y₀,
        (f ∘ ψ.symm) y = ∑ a ∈ S, ρ a (ψ.symm y) * g a (ψ.symm y) := by
      have k : ∀ᶠ w in 𝓝 p, w ∈ Op := hOp
      exact (hsymm.tendsto.eventually (hψp.symm ▸ k)).mono fun y hy => hsum _ hy
    exact (HasFDerivWithinAt.fun_sum hd).congr_of_eventuallyEq h
      (hsum _ (hψp.symm ▸ mem_of_mem_nhds hOp))
  rw [hder.fderivWithin huniq, sum_apply]
  obtain ⟨a, ha⟩ := ρ.exists_pos_of_mem (mem_univ p)
  have haS : a ∈ S := by
    by_contra h
    exact ha.ne' (hzeroρ a h p (mem_of_mem_nhds hOp))
  exact Finset.sum_pos' hd0 ⟨a, haS, hd1 a haS ha⟩

end Ambient

theorem contMDiff_halfLine {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {F : X → EuclideanHalfSpace 1} {s : Set X}
    (h : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (fun x => (F x).1) s) :
    ContMDiffOn I (𝓡∂ 1) ∞ F s := fun x hx => by
  refine contMDiffWithinAt_iff_target.2 ⟨?_, ?_⟩
  · exact (show ContinuousWithinAt F s x from
      (Topology.IsInducing.subtypeVal.continuousWithinAt_iff).2 (h x hx).continuousWithinAt)
  · have e : extChartAt (𝓡∂ 1) (F x) ∘ F = fun x => (F x).1 := funext fun y => by
      simp [extChartAt, mfld_simps]
    rw [e]
    exact h x hx

theorem contMDiff_timeCoordinate :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ timeCoordinate :=
  ((contDiff_euclidean (𝕜 := ℝ)).2 fun _ => contDiff_id).contMDiff

theorem contMDiff_halfLineCoordinate :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun t : EuclideanHalfSpace 1 => t.1 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff

def halfLine (t : ℝ) (ht : 0 ≤ t) : EuclideanHalfSpace 1 :=
  ⟨timeCoordinate t, ht⟩

theorem halfLine_coordinate (t : EuclideanHalfSpace 1) : halfLine (t.1 0) t.2 = t :=
  Subtype.ext (timeCoordinate_apply_zero _)

section Collar

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]
  {W : Type v} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (ManifoldHalfSpace (n + 1)) W] [IsManifold (manifoldModel (n + 1)) ∞ W]

omit [T2Space M] [CompactSpace M] [IsManifold (closedModel n) ∞ M] [T2Space W] [CompactSpace W]
  [IsManifold (manifoldModel (n + 1)) ∞ W] in
theorem exists_local_extension {i : M → W}
    (hi : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i) (x : M) :
    ∃ (O : Set W) (τ : W → M), IsOpen O ∧ i x ∈ O ∧
      ContMDiffOn (manifoldModel (n + 1)) (closedModel n) ∞ τ O ∧ ∀ y, i y ∈ O → τ (i y) = y := by
  have h := hi.isImmersion.isImmersionAt x
  set φ := h.domChart with hφ
  set ψ := h.codChart with hψ
  set L := h.equiv with hL
  set P : W → Fin n → ℝ := fun w => (L.symm (ψ.extend (manifoldModel (n + 1)) w)).1 with hP
  have hφx : x ∈ φ.source := h.mem_domChart_source
  have hPi : ∀ y ∈ φ.source, P (i y) = φ y := fun y hy => by
    have h₁ : φ.extend (closedModel n) y ∈ (φ.extend (closedModel n)).target :=
      (φ.extend (closedModel n)).map_source (by rwa [φ.extend_source])
    have h₂ := h.writtenInCharts h₁
    rw [comp_apply, comp_apply,
      (φ.extend (closedModel n)).left_inv (by rwa [φ.extend_source])] at h₂
    change (L.symm (ψ.extend (manifoldModel (n + 1)) (i y))).1 = φ y
    rw [h₂, comp_apply, ← hL, L.symm_apply_apply]
    rfl
  have hPs : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, Fin n → ℝ) ∞ P ψ.source := by
    have h₁ := OpenPartialHomeomorph.contMDiffOn_extend (I := manifoldModel (n + 1)) (n := ∞)
      h.codChart_mem_maximalAtlas
    have h₂ : ContDiff ℝ ∞ fun z => (L.symm z).1 := contDiff_fst.comp L.symm.contDiff
    exact h₂.contMDiff.comp_contMDiffOn h₁
  have hsymm : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
  have himage : IsOpen (i '' φ.source) → True := fun _ => trivial
  obtain ⟨V, hV, hVi⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 φ.open_source
  set O := V ∩ (ψ.source ∩ P ⁻¹' φ.target) with hO
  have hOopen : IsOpen O :=
    hV.inter (hPs.continuousOn.isOpen_inter_preimage ψ.open_source φ.open_target)
  refine ⟨O, φ.symm ∘ P, hOopen, ?_, ?_, fun y hy => ?_⟩
  · refine ⟨?_, h.mem_codChart_source, ?_⟩
    · have : x ∈ i ⁻¹' V := by
        rw [hVi]
        exact hφx
      exact this
    · rw [mem_preimage, hPi x hφx]
      exact φ.map_source hφx
  · exact hsymm.comp (hPs.mono fun w hw => hw.2.1) fun w hw => hw.2.2
  · have hy' : y ∈ φ.source := by
      rw [← hVi]
      exact hy.1
    rw [comp_apply, hPi y hy', φ.left_inv hy']

theorem exists_boundary_retraction [Nonempty M] {i : M → W}
    (hi : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i) :
    ∃ (Ω : Set W) (r : W → M), IsOpen Ω ∧ range i ⊆ Ω ∧
      ContMDiffOn (manifoldModel (n + 1)) (closedModel n) ∞ r Ω ∧ ∀ x, r (i x) = x := by
  obtain ⟨A, _, _, _, e, ρ, U, hU, heU, he, hρ, hρe⟩ := exists_ambient_retraction (n := n) M
  have hinj : Injective i := hi.isEmbedding.injective
  have hclosed : IsClosed (range i) :=
    (isCompact_range hi.isEmbedding.continuous).isClosed
  set t : W → Set A := fun w => {a | ∀ x, i x = w → a = e x} with ht
  have hconv : ∀ w, Convex ℝ (t w) := fun w => by
    by_cases hw : w ∈ range i
    · obtain ⟨x, rfl⟩ := hw
      have : t (i x) = {e x} := by
        ext a
        refine ⟨fun h => h x rfl, fun h y hy => ?_⟩
        rw [hinj hy]
        exact h
      rw [this]
      exact convex_singleton _
    · have : t w = univ := eq_univ_of_forall fun a x hx => absurd ⟨x, hx⟩ hw
      rw [this]
      exact convex_univ
  have hloc : ∀ w : W, ∃ O ∈ 𝓝 w, ∃ g : W → A,
      ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, A) ∞ g O ∧ ∀ y ∈ O, g y ∈ t y := fun w => by
    by_cases hw : w ∈ range i
    · obtain ⟨x, rfl⟩ := hw
      obtain ⟨O, τ, hO, hxO, hτ, hτi⟩ := exists_local_extension hi x
      refine ⟨O, hO.mem_nhds hxO, e ∘ τ, he.comp_contMDiffOn hτ, fun y hy z hz => ?_⟩
      subst hz
      rw [comp_apply, hτi z hy]
    · exact ⟨(range i)ᶜ, hclosed.isOpen_compl.mem_nhds hw, fun _ => 0, contMDiffOn_const,
        fun y hy x hx => absurd ⟨x, hx⟩ hy⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := manifoldModel (n + 1)) (n := (⊤ : ℕ∞)) hconv hloc
  have hgi : ∀ x, g (i x) = e x := fun x => hg (i x) x rfl
  refine ⟨g ⁻¹' U, ρ ∘ g, hU.preimage g.contMDiff.continuous, ?_,
    hρ.comp g.contMDiff.contMDiffOn fun _ hw => hw, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [mem_preimage, hgi]
    exact heU (mem_range_self x)
  · rw [comp_apply, hgi, hρe]

omit [T2Space M] [CompactSpace M] [T2Space W] [CompactSpace W] in
theorem exists_local_collar {i : M → W}
    (hi : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i)
    (hb : range i ⊆ (manifoldModel (n + 1)).boundary W) {f : W → ℝ}
    (hf : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ f) (hf0 : ∀ w, 0 ≤ f w)
    (hfb : ∀ w ∈ (manifoldModel (n + 1)).boundary W, f w = 0)
    (hfd : ∀ p ∈ (manifoldModel (n + 1)).boundary W,
      0 < fderivWithin ℝ (f ∘ (extChartAt (manifoldModel (n + 1)) p).symm) (closedHalfSpace n)
        (extChartAt (manifoldModel (n + 1)) p p) (Pi.single 0 1))
    {Ω : Set W} {r : W → M} (hΩ : IsOpen Ω) (hiΩ : range i ⊆ Ω)
    (hr : ContMDiffOn (manifoldModel (n + 1)) (closedModel n) ∞ r Ω) (hri : ∀ x, r (i x) = x)
    (x : M) :
    ∃ (N : Set W) (V : Set (M × EuclideanHalfSpace 1)) (Θ : M × EuclideanHalfSpace 1 → W),
      IsOpen N ∧ IsOpen V ∧ i x ∈ N ∧ N ⊆ Ω ∧
      MapsTo (fun w => (r w, halfLine (f w) (hf0 w))) N V ∧ MapsTo Θ V N ∧
      (∀ w ∈ N, Θ (r w, halfLine (f w) (hf0 w)) = w) ∧
      (∀ v ∈ V, (r (Θ v), halfLine (f (Θ v)) (hf0 _)) = v) ∧
      ContMDiffOn ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ Θ V := by
  set p := i x with hp
  have hpb : p ∈ (manifoldModel (n + 1)).boundary W := hb (mem_range_self x)
  set c := chartAt (ManifoldHalfSpace (n + 1)) p with hc
  set ψ := extChartAt (manifoldModel (n + 1)) p with hψ
  set φ := chartAt (Fin n → ℝ) x with hφ
  set y₀ := ψ p with hy₀
  set u₀ := φ x with hu₀
  have hy₀0 : y₀ 0 = 0 := coordinate_extChartAt_eq_zero (mem_extChartAt_source p) hpb
  have hψp : ψ.symm y₀ = p := extChartAt_to_inv p
  set Ω' := Ω ∩ r ⁻¹' φ.source with hΩ'
  have hΩ'open : IsOpen Ω' := hr.continuousOn.isOpen_inter_preimage hΩ φ.open_source
  have hpΩ' : p ∈ Ω' := ⟨hiΩ (mem_range_self x), by
    rw [mem_preimage, hp, hri]
    exact mem_chart_source _ x⟩
  set s : Set (Fin (n + 1) → ℝ) := (manifoldModel (n + 1)).symm ⁻¹'
    (c.target ∩ c.symm ⁻¹' Ω') with hs
  have hsopen : IsOpen s :=
    (c.isOpen_inter_preimage_symm hΩ'open).preimage (manifoldModel (n + 1)).continuous_symm
  have hy₀s : y₀ ∈ s := by
    have h₁ : (manifoldModel (n + 1)).symm y₀ = c p := (manifoldModel (n + 1)).left_inv _
    refine ⟨?_, ?_⟩
    · rw [h₁]
      exact c.map_source (mem_chart_source _ p)
    · rw [mem_preimage, h₁, c.left_inv (mem_chart_source _ p)]
      exact hpΩ'
  have hsub : closedHalfSpace n ∩ s ⊆ ψ.target ∩ ψ.symm ⁻¹' Ω' := by
    rintro y ⟨hy, hys⟩
    refine ⟨?_, hys.2⟩
    rw [hψ, extChartAt_target, range_manifoldModel]
    exact ⟨hys.1, hy⟩
  set G : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun y => Fin.cons (f (ψ.symm y)) (φ (r (ψ.symm y))) with hG
  have hψsymm : ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1)) ∞ ψ.symm
      (closedHalfSpace n ∩ s) :=
    (contMDiffOn_extChartAt_symm p).mono fun y hy => (hsub hy).1
  have hG₀ : ContDiffOn ℝ ∞ (fun y => f (ψ.symm y)) (closedHalfSpace n ∩ s) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hψsymm)
  have hG₁ : ContDiffOn ℝ ∞ (fun y => φ (r (ψ.symm y))) (closedHalfSpace n ∩ s) := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    refine (contMDiffOn_chart (I := closedModel n) (n := ∞) (x := x)).comp
      (hr.comp hψsymm fun y hy => ?_) fun y hy => ?_
    · exact (hsub hy).2.1
    · exact (hsub hy).2.2
  have hGs : ContDiffOn ℝ ∞ G (closedHalfSpace n ∩ s) := by
    refine contDiffOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [hG] using hG₀
    · simpa [hG] using contDiffOn_pi.1 hG₁ k
  have hGH : MapsTo G (closedHalfSpace n ∩ s) (closedHalfSpace n) := fun y _ => hf0 _
  have hbdry : ∀ y ∈ s, y 0 = 0 → ψ.symm y ∈ (manifoldModel (n + 1)).boundary W := by
    intro y hys hy0
    have hy := hsub ⟨hy0.ge, hys⟩
    have h₁ := ψ.map_target hy.1
    rw [hψ, extChartAt_source] at h₁
    refine (mem_boundary_iff_coordinate (chart_mem_atlas _ p) h₁).2 ?_
    have h₂ : ψ (ψ.symm y) 0 = y 0 := by rw [ψ.right_inv hy.1]
    exact h₂.trans hy0
  have hG0 : ∀ y ∈ s, y 0 = 0 → G y 0 = 0 := fun y hys hy0 => hfb _ (hbdry y hys hy0)
  have huniq := uniqueDiffOn_closedHalfSpace_inter (n := n) hsopen
  have hy₀H : y₀ ∈ closedHalfSpace n ∩ s := ⟨hy₀0.ge, hy₀s⟩
  set D := fderivWithin ℝ G (closedHalfSpace n ∩ s) y₀ with hD
  have hDG : HasFDerivWithinAt G D (closedHalfSpace n ∩ s) y₀ :=
    ((hGs.differentiableOn (by simp)) y₀ hy₀H).hasFDerivWithinAt
  set hh : (Fin n → ℝ) → (Fin n → ℝ) := fun u => Fin.tail (ψ (i (φ.symm u))) with hhh
  set k : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun u => ψ (i (φ.symm u)) with hk
  have hku₀ : k u₀ = y₀ := by
    change ψ (i (φ.symm (φ x))) = ψ p
    rw [φ.left_inv (mem_chart_source _ x)]
  have hφsymm : ContinuousAt φ.symm u₀ := φ.continuousAt_symm (mem_chart_target _ x)
  have hφsymmu₀ : φ.symm u₀ = x := φ.left_inv (mem_chart_source _ x)
  have hiφ : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (manifoldModel (n + 1)) ∞ (i ∘ φ.symm) u₀ := by
    have h₁ : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ φ.symm u₀ :=
      (contMDiffOn_chart_symm (I := closedModel n) (n := ∞) (x := x)).contMDiffAt
        (φ.open_target.mem_nhds (mem_chart_target _ x))
    exact (hi.isImmersion.contMDiff (φ.symm u₀)).comp u₀ h₁
  have hksmooth : ContDiffAt ℝ ∞ k u₀ := by
    have h₁ : ContMDiffAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ ψ (i (φ.symm u₀)) := by
      rw [hφsymmu₀]
      exact contMDiffAt_extChartAt
    exact contMDiffAt_iff_contDiffAt.1 (h₁.comp u₀ hiφ)
  have hkev : ∀ᶠ u in 𝓝 u₀, u ∈ φ.target ∧ i (φ.symm u) ∈ ψ.source ∧ i (φ.symm u) ∈ Ω' := by
    have h₁ : ContinuousAt (i ∘ φ.symm) u₀ := hiφ.continuousAt
    have h₂ : (i ∘ φ.symm) u₀ = p := by rw [comp_apply, hφsymmu₀]
    have h₃ : ∀ᶠ u in 𝓝 u₀, i (φ.symm u) ∈ ψ.source :=
      h₁.preimage_mem_nhds (by
        rw [h₂]
        exact extChartAt_source_mem_nhds p)
    have h₄ : ∀ᶠ u in 𝓝 u₀, i (φ.symm u) ∈ Ω' :=
      h₁.preimage_mem_nhds (by
        rw [h₂]
        exact hΩ'open.mem_nhds hpΩ')
    exact Filter.Eventually.and (φ.open_target.mem_nhds (mem_chart_target (Fin n → ℝ) x))
      (h₃.and h₄)
  have hk0 : ∀ᶠ u in 𝓝 u₀, k u 0 = 0 := hkev.mono fun u hu =>
    coordinate_extChartAt_eq_zero hu.2.1 (hb (mem_range_self _))
  have hkmem : ∀ᶠ u in 𝓝 u₀, k u ∈ closedHalfSpace n ∩ s := by
    have h₁ : ∀ᶠ u in 𝓝 u₀, k u ∈ s :=
      hksmooth.continuousAt.preimage_mem_nhds (by
        rw [hku₀]
        exact hsopen.mem_nhds hy₀s)
    filter_upwards [h₁, hk0] with u h₂ h₃
    exact ⟨h₃.ge, h₂⟩
  have hGk : (fun u => Fin.tail (G (k u))) =ᶠ[𝓝 u₀] id := by
    filter_upwards [hkev] with u hu
    change φ (r (ψ.symm (ψ (i (φ.symm u))))) = u
    rw [ψ.left_inv hu.2.1, hri, φ.right_inv hu.1]
  set T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) => ℝ) j.succ with hT
  have hTD : (T.comp D).comp (fderiv ℝ k u₀) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have h₁ : HasFDerivAt k (fderiv ℝ k u₀) u₀ :=
      (hksmooth.differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivWithinAt (fun u => G (k u)) (D.comp (fderiv ℝ k u₀))
        {u | k u ∈ closedHalfSpace n ∩ s} u₀ :=
      (hku₀.symm ▸ hDG : HasFDerivWithinAt G D (closedHalfSpace n ∩ s) (k u₀)).comp u₀
        h₁.hasFDerivWithinAt fun u hu => hu
    have h₃ : HasFDerivAt (fun u => G (k u)) (D.comp (fderiv ℝ k u₀)) u₀ := h₂.hasFDerivAt hkmem
    have h₄ : HasFDerivAt (fun u => T (G (k u))) (T.comp (D.comp (fderiv ℝ k u₀))) u₀ :=
      T.hasFDerivAt.comp u₀ h₃
    exact h₄.unique ((hasFDerivAt_id u₀).congr_of_eventuallyEq hGk)
  have hk0' : ∀ v, fderiv ℝ k u₀ v 0 = 0 := fun v => by
    have h₁ : HasFDerivAt k (fderiv ℝ k u₀) u₀ :=
      (hksmooth.differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivAt (fun u => k u 0)
        ((ContinuousLinearMap.proj 0).comp (fderiv ℝ k u₀)) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        0).hasFDerivAt.comp u₀ h₁
    have h₃ := h₂.unique ((hasFDerivAt_const (0 : ℝ) u₀).congr_of_eventuallyEq hk0)
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L v) h₃
  have hGsurj0 : ∀ v : Fin (n + 1) → ℝ, v 0 = 0 → D v 0 = 0 := by
    intro v hv
    have h₁ : HasDerivAt (fun t : ℝ => y₀ + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), y₀ + t • v ∈ closedHalfSpace n ∩ s := by
      have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), y₀ + t • v ∈ s :=
        h₁.continuousAt.preimage_mem_nhds (by simpa using hsopen.mem_nhds hy₀s)
      filter_upwards [h₂] with t ht
      exact ⟨by simp [closedHalfSpace, hy₀0, hv], ht⟩
    have h₃ : HasFDerivWithinAt (fun y => G y 0) ((ContinuousLinearMap.proj 0).comp D)
        (closedHalfSpace n ∩ s) y₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        0).hasFDerivAt.comp_hasFDerivWithinAt y₀ hDG
    have h₄ : HasDerivWithinAt (fun t : ℝ => G (y₀ + t • v) 0) (D v 0)
        {t : ℝ | y₀ + t • v ∈ closedHalfSpace n ∩ s} 0 :=
      h₃.comp_hasDerivWithinAt_of_eq (0 : ℝ) h₁.hasDerivWithinAt (fun t ht => ht) (by simp)
    have h₅ := h₄.hasDerivAt hmem
    have h₆ : (fun t : ℝ => G (y₀ + t • v) 0) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hmem] with t ht
      exact hG0 _ ht.2 (by simp [hy₀0, hv])
    exact h₅.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h₆)
  set e₀ : Fin (n + 1) → ℝ := Pi.single 0 1 with he₀
  have hDe₀ : 0 < D e₀ 0 := by
    have h₁ : HasFDerivWithinAt (fun y => G y 0) ((ContinuousLinearMap.proj 0).comp D)
        (closedHalfSpace n ∩ s) y₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
        0).hasFDerivAt.comp_hasFDerivWithinAt y₀ hDG
    have h₂ := h₁.fderivWithin (huniq y₀ hy₀H)
    have h₃ : (fun y => G y 0) = f ∘ ψ.symm := funext fun y => by simp [hG]
    rw [h₃, fderivWithin_inter (hsopen.mem_nhds hy₀s)] at h₂
    have h₄ := hfd p hpb
    rw [← hψ, ← hy₀, h₂] at h₄
    exact h₄
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hsplit : v = v 0 • e₀ + boundaryProjection v := by
      ext j
      by_cases hj : j = 0
      · subst hj
        simp [he₀, boundaryProjection]
      · simp [he₀, boundaryProjection, hj]
    have hv0 : v 0 = 0 := by
      have h₁ : D v 0 = v 0 * D e₀ 0 := by
        have h := congrArg (fun z => D z 0) hsplit
        refine h.trans ?_
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hGsurj0 (boundaryProjection v) (update_self 0 0 v), add_zero]
      rw [hv, Pi.zero_apply] at h₁
      exact (mul_eq_zero.1 h₁.symm).resolve_right hDe₀.ne'
    set cons₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      { toFun := fun w => Fin.cons 0 w
        map_add' := fun a b => by
          ext j
          refine Fin.cases ?_ (fun k => ?_) j <;> simp
        map_smul' := fun a b => by
          ext j
          refine Fin.cases ?_ (fun k => ?_) j <;> simp } with hcons
    have hcons_tail : ∀ w : Fin (n + 1) → ℝ, w 0 = 0 → cons₀ (Fin.tail w) = w := fun w hw => by
      change Fin.cons 0 (Fin.tail w) = w
      rw [← hw, Fin.cons_self_tail]
    set A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (T.toLinearMap ∘ₗ D.toLinearMap) ∘ₗ cons₀ with hA
    have hsurj : Surjective A := fun w => by
      refine ⟨Fin.tail (fderiv ℝ k u₀ w), ?_⟩
      change T (D (cons₀ (Fin.tail (fderiv ℝ k u₀ w)))) = w
      rw [hcons_tail _ (hk0' w)]
      exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L w) hTD
    have hAinj : Injective A := LinearMap.injective_iff_surjective.2 hsurj
    have h₁ : A (Fin.tail v) = 0 := by
      change T (D (cons₀ (Fin.tail v))) = 0
      rw [hcons_tail v hv0, hv, map_zero]
    have h₂ : Fin.tail v = 0 := hAinj (h₁.trans (map_zero A).symm)
    rw [← hcons_tail v hv0, h₂, map_zero]
  set L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv with hLdef
  have hL : D = (L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) := by
    ext v
    rfl
  obtain ⟨E, hyE, hEs, hEG, hEside, hEsymm⟩ :=
    exists_halfSpace_localInverse hsopen hy₀s hy₀0 hGs hG0 hGH L hL
  set N : Set W := ψ.source ∩ ψ ⁻¹' E.source ∩ Ω' with hN
  set V : Set (M × EuclideanHalfSpace 1) :=
    (φ.source ×ˢ univ) ∩ (fun v => Fin.cons (v.2.1 0) (φ v.1)) ⁻¹' E.target with hV
  set Θ : M × EuclideanHalfSpace 1 → W :=
    fun v => ψ.symm (E.symm (Fin.cons (v.2.1 0) (φ v.1))) with hΘ
  have hcoord : Continuous fun v : M × EuclideanHalfSpace 1 => v.2.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
  have hcons : ContinuousOn (fun v : M × EuclideanHalfSpace 1 =>
      (Fin.cons (v.2.1 0) (φ v.1) : Fin (n + 1) → ℝ)) (φ.source ×ˢ univ) :=
    continuousOn_pi.2 fun j => by
      refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hcoord.continuousOn
      · change ContinuousOn (fun v : M × EuclideanHalfSpace 1 => φ v.1 k) (φ.source ×ˢ univ)
        exact (continuous_apply k).comp_continuousOn
          (φ.continuousOn.comp continuous_fst.continuousOn fun v hv => hv.1)
  have hVopen : IsOpen V :=
    hcons.isOpen_inter_preimage (φ.open_source.prod isOpen_univ) E.open_target
  have hNopen : IsOpen N :=
    ((continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      E.open_source).inter hΩ'open
  have hψH : ∀ w, ψ w ∈ closedHalfSpace n := fun w =>
    (chartAt (ManifoldHalfSpace (n + 1)) p w).2 0 rfl
  have hGψ : ∀ w ∈ N, E (ψ w) = Fin.cons (f w) (φ (r w)) := fun w hw => by
    rw [hEG _ hw.1.2 (hψH w)]
    change (Fin.cons (f (ψ.symm (ψ w))) (φ (r (ψ.symm (ψ w)))) : Fin (n + 1) → ℝ) = _
    rw [ψ.left_inv hw.1.1]
  have hVE : ∀ v ∈ V, E.symm (Fin.cons (v.2.1 0) (φ v.1)) ∈ E.source ∩ (closedHalfSpace n ∩ s) := by
    intro v hv
    have h₁ := E.map_target hv.2
    have h₂ : 0 ≤ E.symm (Fin.cons (v.2.1 0) (φ v.1)) 0 := by
      refine (hEside _ h₁).1 ?_
      rw [E.right_inv hv.2]
      exact v.2.2
    exact ⟨h₁, h₂, hEs h₁⟩
  have hΘN : ∀ v ∈ V, Θ v ∈ N ∧ r (Θ v) = v.1 ∧ f (Θ v) = v.2.1 0 := by
    intro v hv
    have h₁ := hVE v hv
    have h₂ := hsub h₁.2
    set y := E.symm (Fin.cons (v.2.1 0) (φ v.1)) with hy
    have hψy : ψ (ψ.symm y) = y := ψ.right_inv h₂.1
    have h₃ : ψ.symm y ∈ N := by
      refine ⟨⟨ψ.map_target h₂.1, ?_⟩, h₂.2⟩
      rw [mem_preimage, hψy]
      exact h₁.1
    have h₄ : G y = Fin.cons (v.2.1 0) (φ v.1) := by
      rw [← hEG _ h₁.1 h₁.2.1, hy, E.right_inv hv.2]
    have h₅ := Fin.cons_injective2 h₄
    refine ⟨h₃, ?_, h₅.1⟩
    exact φ.injOn h₂.2.2 hv.1.1 h₅.2
  refine ⟨N, V, Θ, hNopen, hVopen, ?_, fun w hw => hw.2.1, fun w hw => ?_, fun v hv => (hΘN v hv).1,
    fun w hw => ?_, fun v hv => ?_, ?_⟩
  · refine ⟨⟨mem_extChartAt_source p, ?_⟩, hpΩ'⟩
    exact hyE
  · refine ⟨⟨hw.2.2, mem_univ _⟩, ?_⟩
    change (Fin.cons (f w) (φ (r w)) : Fin (n + 1) → ℝ) ∈ E.target
    rw [← hGψ w hw]
    exact E.map_source hw.1.2
  · change ψ.symm (E.symm (Fin.cons (f w) (φ (r w)) : Fin (n + 1) → ℝ)) = w
    rw [← hGψ w hw, E.left_inv hw.1.2, ψ.left_inv hw.1.1]
  · refine Prod.ext (hΘN v hv).2.1 ?_
    change halfLine (f (Θ v)) _ = v.2
    refine Subtype.ext ?_
    change timeCoordinate (f (Θ v)) = v.2.1
    rw [(hΘN v hv).2.2, timeCoordinate_apply_zero]
  · have h₁ : ContMDiffOn ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        (fun v : M × EuclideanHalfSpace 1 => (Fin.cons (v.2.1 0) (φ v.1) : Fin (n + 1) → ℝ))
        V := by
      refine contMDiffOn_pi_module_iff.2 fun j => ?_
      refine Fin.cases ?_ (fun k => ?_) j
      · change ContMDiffOn ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          (fun v : M × EuclideanHalfSpace 1 => v.2.1 0) V
        exact (contMDiff_halfLineCoordinate.comp contMDiff_snd).contMDiffOn
      · have h₂ : ContMDiffOn ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin n → ℝ) ∞
            (fun v : M × EuclideanHalfSpace 1 => φ v.1) V :=
          (contMDiffOn_chart (I := closedModel n) (n := ∞) (x := x)).comp contMDiffOn_fst
            fun v hv => hv.1.1
        exact contMDiffOn_pi_module_iff.1 h₂ k
    have h₃ : ContMDiffOn ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        (fun v => E.symm (Fin.cons (v.2.1 0) (φ v.1))) V :=
      (contMDiffOn_iff_contDiffOn.2 hEsymm).comp h₁ fun v hv => ⟨hv.2, v.2.2⟩
    exact (contMDiffOn_extChartAt_symm p).comp h₃ fun v hv => (hsub (hVE v hv).2).1

theorem exists_collar [Nonempty M] {i : M → W}
    (hi : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i)
    (hb : range i ⊆ (manifoldModel (n + 1)).boundary W) :
    ∃ c : M × EuclideanHalfSpace 1 → W,
      IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c ∧
        ∀ x, c (x, halfLine 0 le_rfl) = i x := by
  obtain ⟨f, hf, hf0, hfb, hfd⟩ := exists_boundaryFunction (n := n) (W := W)
  obtain ⟨Ω, r, hΩ, hiΩ, hr, hri⟩ := exists_boundary_retraction hi
  choose N V Θ hNo hVo hiN hNΩ hΦN hΘV hleft hright hΘs using
    exists_local_collar hi hb hf hf0 hfb hfd hΩ hiΩ hr hri
  set Φ : W → M × EuclideanHalfSpace 1 := fun w => (r w, halfLine (f w) (hf0 w)) with hΦ
  have hhalf : Continuous fun w => halfLine (f w) (hf0 w) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => hf.continuous)).subtype_mk _
  have hΦc : ContinuousOn Φ Ω := hr.continuousOn.prodMk hhalf.continuousOn
  have hΦi : ∀ x, Φ (i x) = (x, halfLine 0 le_rfl) := fun x => by
    refine Prod.ext (hri x) (Subtype.ext ?_)
    change timeCoordinate (f (i x)) = timeCoordinate 0
    rw [hfb _ (hb (mem_range_self x))]
  have hinj : InjOn Φ (range i) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    rw [hΦi, hΦi] at h
    exact congrArg (fun v => i v.1) h
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  obtain ⟨t, ht, hinjt⟩ := hinj.exists_mem_nhdsSet (isCompact_range hi.isEmbedding.continuous)
    (by
      rintro _ ⟨x, rfl⟩
      exact hΦc.continuousAt (hΩ.mem_nhds (hiΩ (mem_range_self x))))
    (by
      rintro _ ⟨x, rfl⟩
      refine ⟨N x, (hNo x).mem_nhds (hiN x), fun a ha b hb' h => ?_⟩
      rw [← hleft x a ha, ← hleft x b hb']
      exact congrArg (Θ x) h)
  set U := interior t ∩ ⋃ x, N x with hU
  have hUo : IsOpen U := isOpen_interior.inter (isOpen_iUnion hNo)
  have hinjU : InjOn Φ U := hinjt.mono fun w hw => interior_subset hw.1
  have hiU : ∀ x, i x ∈ U := fun x =>
    ⟨subset_interior_iff_mem_nhdsSet.2 ht (mem_range_self x), mem_iUnion.2 ⟨x, hiN x⟩⟩
  have himage : ∀ x, Φ '' (U ∩ N x) = V x ∩ Θ x ⁻¹' U := fun x => by
    ext v
    constructor
    · rintro ⟨w, ⟨hwU, hwN⟩, rfl⟩
      refine ⟨hΦN x hwN, ?_⟩
      change Θ x (Φ w) ∈ U
      rw [hleft x w hwN]
      exact hwU
    · rintro ⟨hv, hvU⟩
      exact ⟨Θ x v, ⟨hvU, hΘV x hv⟩, hright x v hv⟩
  have hopen : IsOpen (Φ '' U) := by
    have h : Φ '' U = ⋃ x, V x ∩ Θ x ⁻¹' U := by
      simp_rw [← himage, ← image_iUnion, ← inter_iUnion]
      rw [inter_eq_left.2 (show U ⊆ ⋃ x, N x from inter_subset_right)]
    rw [h]
    exact isOpen_iUnion fun x => (hΘs x).continuousOn.isOpen_inter_preimage (hVo x) hUo
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > (0 : ℝ), ∀ x : M, ∀ s : EuclideanHalfSpace 1, s.1 0 < ε →
      (x, s) ∈ Φ '' U := by
    have h₁ : (univ : Set M) ×ˢ ({halfLine 0 le_rfl} : Set (EuclideanHalfSpace 1)) ⊆ Φ '' U := by
      rintro ⟨x, s⟩ ⟨-, rfl⟩
      exact ⟨i x, hiU x, hΦi x⟩
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hopen h₁
    have h₂ : Continuous fun τ : ℝ => halfLine (max τ 0) (le_max_right _ _) :=
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => continuous_id.max continuous_const)).subtype_mk _
    have h₃ : (fun τ : ℝ => halfLine (max τ 0) (le_max_right _ _)) ⁻¹' v ∈ 𝓝 (0 : ℝ) := by
      refine (hv.preimage h₂).mem_nhds ?_
      have e : halfLine (max (0 : ℝ) 0) (le_max_right _ _) = halfLine 0 le_rfl :=
        Subtype.ext (congrArg timeCoordinate (max_self 0))
      rw [mem_preimage, e]
      exact h0v rfl
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h₃
    refine ⟨ε, hε, fun x s hs => huv ⟨hu (mem_univ x), ?_⟩⟩
    have hs0 : 0 ≤ s.1 0 := s.2
    have h₄ := hball (show s.1 0 ∈ ball (0 : ℝ) ε by
      rwa [mem_ball_zero_iff, Real.norm_of_nonneg hs0])
    have e : halfLine (max (s.1 0) 0) (le_max_right _ _) = s := by
      refine Subtype.ext ?_
      change timeCoordinate (max (s.1 0) 0) = s.1
      rw [max_eq_left hs0, timeCoordinate_apply_zero]
    rwa [mem_preimage, e] at h₄
  have hden : ∀ s : EuclideanHalfSpace 1, 0 < 1 + s.1 0 := fun s => by
    have : 0 ≤ s.1 0 := s.2
    linarith
  set σ : EuclideanHalfSpace 1 → EuclideanHalfSpace 1 := fun s =>
    halfLine (ε * s.1 0 / (1 + s.1 0)) (div_nonneg (mul_nonneg hε.le s.2) (hden s).le) with hσ
  have hσ0 : ∀ s, (σ s).1 0 = ε * s.1 0 / (1 + s.1 0) := fun s => rfl
  have hσlt : ∀ s, (σ s).1 0 < ε := fun s => by
    rw [hσ0, div_lt_iff₀ (hden s)]
    nlinarith [mul_pos hε (hden s)]
  have hex : ∀ v : M × EuclideanHalfSpace 1, ∃ w ∈ U, Φ w = (v.1, σ v.2) := fun v =>
    hεU v.1 (σ v.2) (hσlt v.2)
  choose c hcU hcΦ using hex
  set W₀ : Set W := U ∩ {w | f w < ε} with hW₀
  have hW₀o : IsOpen W₀ := hUo.inter (isOpen_lt hf.continuous continuous_const)
  have hcf : ∀ v, f (c v) = (σ v.2).1 0 := fun v =>
    congrArg (fun q : M × EuclideanHalfSpace 1 => q.2.1 0) (hcΦ v)
  have hcr : ∀ v, r (c v) = v.1 := fun v => congrArg Prod.fst (hcΦ v)
  have hcW : ∀ v, c v ∈ W₀ := fun v => ⟨hcU v, by
    change f (c v) < ε
    rw [hcf]
    exact hσlt _⟩
  have hden' : ∀ w ∈ W₀, 0 < ε - f w := fun w hw => sub_pos.2 hw.2
  set back : W → M × EuclideanHalfSpace 1 := fun w =>
    (r w, halfLine (max (f w / (ε - f w)) 0) (le_max_right _ _)) with hback
  have hbackv : ∀ w ∈ W₀, max (f w / (ε - f w)) 0 = f w / (ε - f w) := fun w hw =>
    max_eq_left (div_nonneg (hf0 w) (hden' w hw).le)
  have hleftc : ∀ v, back (c v) = v := fun v => by
    refine Prod.ext (hcr v) (Subtype.ext ?_)
    change timeCoordinate (max (f (c v) / (ε - f (c v))) 0) = v.2.1
    have h : f (c v) / (ε - f (c v)) = v.2.1 0 := by
      have h₁ := hden v.2
      have h₂ := hden' _ (hcW v)
      rw [div_eq_iff h₂.ne', hcf, hσ0]
      field_simp
      ring
    rw [hbackv _ (hcW v), h, timeCoordinate_apply_zero]
  have hrightc : ∀ w ∈ W₀, c (back w) = w := fun w hw => by
    refine hinjU (hcU _) hw.1 ?_
    rw [hcΦ]
    refine Prod.ext rfl (Subtype.ext ?_)
    change timeCoordinate (ε * max (f w / (ε - f w)) 0 / (1 + max (f w / (ε - f w)) 0)) =
      timeCoordinate (f w)
    have h₂ := hden' w hw
    have h₃ : 1 + f w / (ε - f w) = ε / (ε - f w) := by
      field_simp
      ring
    rw [hbackv w hw, h₃]
    congr 1
    field_simp
  have hcsmooth : ContMDiff ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ c := by
    have hσs : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ σ := by
      rw [← contMDiffOn_univ]
      refine contMDiff_halfLine ?_
      have h₁ : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ fun s : EuclideanHalfSpace 1 =>
          ε * s.1 0 / (1 + s.1 0) := fun s => by
        have h₂ : ContDiffAt ℝ ∞ (fun τ : ℝ => ε * τ / (1 + τ)) (s.1 0) :=
          (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.add contDiffAt_id)
            (hden s).ne'
        exact h₂.contMDiffAt.comp s (contMDiff_halfLineCoordinate s)
      exact (contMDiff_timeCoordinate.comp h₁).contMDiffOn
    have hq : ContMDiff ((closedModel n).prod (𝓡∂ 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
        fun v : M × EuclideanHalfSpace 1 => (v.1, σ v.2) :=
      contMDiff_fst.prodMk (hσs.comp contMDiff_snd)
    intro v
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hcU v).2
    have hv : (v.1, σ v.2) ∈ V x := hcΦ v ▸ hΦN x hx
    have hcv : Θ x (v.1, σ v.2) = c v := by
      rw [← hcΦ v]
      exact hleft x _ hx
    have h₁ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
        (fun v' : M × EuclideanHalfSpace 1 => Θ x (v'.1, σ v'.2)) v :=
      ((hΘs x).contMDiffAt ((hVo x).mem_nhds hv)).comp v (hq v)
    refine h₁.congr_of_eventuallyEq ?_
    have h₂ : ∀ᶠ v' in 𝓝 v, (v'.1, σ v'.2) ∈ V x ∩ Θ x ⁻¹' U := by
      refine hq.continuous.continuousAt.preimage_mem_nhds
        (((hΘs x).continuousOn.isOpen_inter_preimage (hVo x) hUo).mem_nhds ⟨hv, ?_⟩)
      change Θ x (v.1, σ v.2) ∈ U
      rw [hcv]
      exact hcU v
    filter_upwards [h₂] with v' hv'
    refine hinjU (hcU v') hv'.2 ?_
    rw [hcΦ]
    exact (hright x _ hv'.1).symm
  have hbacksmooth : ContMDiffOn (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
      back W₀ := by
    refine (hr.mono fun w hw => ?_).prodMk (contMDiff_halfLine ?_)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hw.1.2
      exact hNΩ x hx
    · have h₁ : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
          (fun w => f w / (ε - f w)) W₀ := fun w hw => by
        have h₂ : ContDiffAt ℝ ∞ (fun τ : ℝ => τ / (ε - τ)) (f w) :=
          contDiffAt_id.div (contDiffAt_const.sub contDiffAt_id) (hden' w hw).ne'
        exact (h₂.contMDiffAt.comp w (hf w)).contMDiffWithinAt
      refine (contMDiff_timeCoordinate.comp_contMDiffOn h₁).congr fun w hw => ?_
      change timeCoordinate (max (f w / (ε - f w)) 0) = timeCoordinate (f w / (ε - f w))
      rw [hbackv w hw]
  set E : PartialDiffeomorph ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1))
      (M × EuclideanHalfSpace 1) W ∞ :=
    { toFun := c
      invFun := back
      source := univ
      target := W₀
      map_source' := fun v _ => hcW v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hleftc v
      right_inv' := hrightc
      open_source := isOpen_univ
      open_target := hW₀o
      contMDiffOn_toFun := hcsmooth.contMDiffOn
      contMDiffOn_invFun := hbacksmooth } with hE
  refine ⟨c, ⟨?_, fun v => E.isLocalDiffeomorphAt _ _ _ (mem_univ v)⟩, fun x => ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcsmooth.continuous
      (LeftInverse.injective hleftc) fun O hO => ?_
    have h := E.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO (subset_univ _)
    exact h
  · refine hinjU (hcU _) (hiU x) ?_
    rw [hcΦ, hΦi]
    refine Prod.ext rfl (Subtype.ext ?_)
    change timeCoordinate (ε * 0 / (1 + 0)) = timeCoordinate 0
    rw [mul_zero, zero_div]

end Collar

end Novikov.HomotopySphere
