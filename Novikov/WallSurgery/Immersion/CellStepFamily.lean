module

public import Novikov.WallSurgery.Immersion.CellFamily
public import Novikov.WallSurgery.Immersion.CellStep

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

universe u

variable {q p n i : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

structure IsImmersionFamilyOn (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] {Z : Type*} [TopologicalSpace Z]
    (G : Z → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) → M)
    (W : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))) : Prop where
  isImmersionOn : ∀ t, IsImmersionOn n (G t) W
  smooth : ∀ t₀, ∀ x₀ ∈ W, ∃ (y : M) (J : Set Z)
    (O : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))),
    IsOpen J ∧ t₀ ∈ J ∧ IsOpen O ∧ x₀ ∈ O ∧
      (∀ t ∈ J, ∀ x ∈ O, G t x ∈ (extChartAt (closedModel n) y).source) ∧
      SmoothFamily (fun (t : J) x => extChartAt (closedModel n) y (G t x)) O

theorem smoothFamily_of_param_local {Z X Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Z → X → Y} {s : Set X}
    (h : ∀ z₀, ∀ x₀ ∈ s, ∃ (J : Set Z) (O : Set X), IsOpen J ∧ z₀ ∈ J ∧ IsOpen O ∧ x₀ ∈ O ∧
      SmoothFamily (fun z : J => F z) O) : SmoothFamily F s := by
  refine ⟨fun z x hx => ?_, fun m w hw => ?_⟩
  · obtain ⟨J, O, -, hz, -, hxO, hF⟩ := h z x hx
    exact hF.contDiffAt ⟨z, hz⟩ x hxO
  · obtain ⟨J, O, hJ, hz, hO, hxO, hF⟩ := h w.1 w.2 hw.2
    have he : IsOpenEmbedding (Prod.map (Subtype.val : J → Z) (id : X → X)) :=
      hJ.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    have h1 : ContinuousAt (fun q : J × X => iteratedFDeriv ℝ m (F q.1) q.2) (⟨w.1, hz⟩, w.2) :=
      (hF.continuousOn m).continuousAt
        ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hxO⟩)
    have h2 : ContinuousAt (fun q : Z × X => iteratedFDeriv ℝ m (F q.1) q.2) w :=
      (he.continuousAt_iff (g := fun q : Z × X => iteratedFDeriv ℝ m (F q.1) q.2)
        (x := (⟨w.1, hz⟩, w.2))).1 h1
    exact h2.continuousWithinAt

variable [IsManifold (closedModel n) ∞ M]

structure HolonomicFamily {U : Set 𝔽} (F : I → FrameFieldOn n (M := M) U) (A : Set 𝔽) : Prop where
  isImmersionFamilyOn : IsImmersionFamilyOn n (fun t => fieldBase (F t)) A
  eqOn : ∀ t, EqOn (F t).toFun (derivativeField (fieldBase (F t))) (A ×ˢ univ)

theorem HolonomicFamily.holonomic {U A : Set 𝔽} {F : I → FrameFieldOn n (M := M) U}
    (h : HolonomicFamily F A) (t : I) : Holonomic (F t) A :=
  ⟨h.isImmersionFamilyOn.isImmersionOn t, h.eqOn t⟩

theorem holonomicFamily_of_local {U A : Set 𝔽} {F : I → FrameFieldOn n (M := M) U}
    (h : ∀ x ∈ A, ∃ g : I → 𝔽 → M, ∃ O : Set 𝔽, IsOpen O ∧ x ∈ O ∧ IsImmersionFamilyOn n g O ∧
      ∀ t, EqOn (F t).toFun (derivativeField (g t)) (O ×ˢ univ)) : HolonomicFamily F A := by
  have hH : ∀ t, Holonomic (F t) A := fun t => holonomic_of_local fun x hx => by
    obtain ⟨g, O, hO, hxO, hg, he⟩ := h x hx
    exact ⟨g t, O, hO, hxO, hg.isImmersionOn t, he t⟩
  refine ⟨⟨fun t => (hH t).isImmersionOn, fun t₀ x₀ hx₀ => ?_⟩, fun t => (hH t).eqOn⟩
  obtain ⟨g, O, hO, hxO, hg, he⟩ := h x₀ hx₀
  obtain ⟨y, J, O', hJ, ht, hO', hxO', hs, hf⟩ := hg.smooth t₀ x₀ hxO
  have hbase : ∀ t, ∀ x ∈ O, fieldBase (F t) x = g t x := fun t x hx =>
    congrArg Bundle.TotalSpace.proj (he t (show (x, (0 : 𝔽)) ∈ O ×ˢ univ from ⟨hx, mem_univ _⟩))
  refine ⟨y, J, O' ∩ O, hJ, ht, hO'.inter hO, ⟨hxO', hxO⟩, fun t htJ x hx => ?_, ?_⟩
  · rw [hbase t x hx.2]
    exact hs t htJ x hx.1
  · refine (hf.mono inter_subset_left).congr fun t x hx => ?_
    filter_upwards [hO.mem_nhds hx.2] with z hz
    rw [hbase t z hz]

structure FamilyDeformation {U : Set 𝔽} (F G : I → FrameFieldOn n (M := M) U) (K : Set 𝔽) where
  family : I → I → FrameFieldOn n (M := M) U
  continuousOn : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) => (family w.1.1 w.1.2).toFun w.2)
    (univ ×ˢ (U ×ˢ univ))
  zero : ∀ t, (family 0 t).toFun = (F t).toFun
  one : ∀ t, (family 1 t).toFun = (G t).toFun
  outside : ∀ s t x v, x ∉ K → (family s t).toFun (x, v) = (F t).toFun (x, v)
  ends : ∀ s t, t = 0 ∨ t = 1 → (family s t).toFun = (F t).toFun

def FamilyDeformation.refl {U : Set 𝔽} (F : I → FrameFieldOn n (M := M) U)
    (hF : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (F w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ))) :
    FamilyDeformation F F ∅ :=
  ⟨fun _ t => F t, hF.comp (f := fun w : (I × I) × (𝔽 × 𝔽) => (w.1.2, w.2)) (by fun_prop)
    fun _ hw => ⟨mem_univ _, hw.2⟩, fun _ => rfl, fun _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ => rfl⟩

theorem FamilyDeformation.continuousOn_one {U K : Set 𝔽} {F G : I → FrameFieldOn n (M := M) U}
    (a : FamilyDeformation F G K) :
    ContinuousOn (fun w : I × (𝔽 × 𝔽) => (G w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)) := by
  refine (a.continuousOn.comp (f := fun w : I × (𝔽 × 𝔽) => (((1 : I), w.1), w.2)) (by fun_prop)
    fun _ hw => ⟨mem_univ _, hw.2⟩).congr fun w _ => ?_
  exact (congrFun (a.one w.1) w.2).symm

theorem nonempty_familyDeformation_trans {U : Set 𝔽} {F G H : I → FrameFieldOn n (M := M) U}
    {K K' : Set 𝔽} (a : FamilyDeformation F G K) (b : FamilyDeformation G H K') :
    Nonempty (FamilyDeformation F H (K ∪ K')) := by
  set c : I → I → FrameFieldOn n (M := M) U := fun s t =>
    if (s : ℝ) ≤ 1 / 2 then a.family (projIcc 0 1 zero_le_one (2 * s)) t
    else b.family (projIcc 0 1 zero_le_one (2 * s - 1)) t with hc
  have htc : Continuous fun w : (I × I) × (𝔽 × 𝔽) => (w.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have hcf : ∀ s t : I, (c s t).toFun = if (s : ℝ) ≤ 1 / 2 then
      (a.family (projIcc 0 1 zero_le_one (2 * s)) t).toFun
      else (b.family (projIcc 0 1 zero_le_one (2 * s - 1)) t).toFun := fun s t =>
    apply_ite FrameFieldOn.toFun _ _ _
  refine ⟨⟨c, ?_, fun t => ?_, fun t => ?_, fun s t x v hx => ?_, fun s t ht => ?_⟩⟩
  · have h1 : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) =>
        (a.family (projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ))) w.1.2).toFun w.2)
        (univ ×ˢ (U ×ˢ univ)) :=
      a.continuousOn.comp (f := fun w : (I × I) × (𝔽 × 𝔽) =>
        ((projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ)), w.1.2), w.2)) (Continuous.continuousOn
        (((continuous_projIcc.comp (continuous_const.mul htc)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
        fun w hw => ⟨mem_univ _, hw.2⟩
    have h2 : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) =>
        (b.family (projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ) - 1)) w.1.2).toFun w.2)
        (univ ×ˢ (U ×ˢ univ)) :=
      b.continuousOn.comp (f := fun w : (I × I) × (𝔽 × 𝔽) =>
        ((projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ) - 1), w.1.2), w.2)) (Continuous.continuousOn
        (((continuous_projIcc.comp ((continuous_const.mul htc).sub continuous_const)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
        fun w hw => ⟨mem_univ _, hw.2⟩
    have h3 : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) => if (w.1.1 : ℝ) ≤ 1 / 2 then
        (a.family (projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ))) w.1.2).toFun w.2
        else (b.family (projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ) - 1)) w.1.2).toFun w.2)
        (univ ×ˢ (U ×ˢ univ)) := by
      refine ContinuousOn.if (fun w hw => ?_) (h1.mono inter_subset_left)
        (h2.mono inter_subset_left)
      have h4 : (w.1.1 : ℝ) = 1 / 2 := frontier_le_subset_eq htc continuous_const hw.2
      rw [h4, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, hp0, hp1, a.one, b.zero]
    refine h3.congr fun w _ => ?_
    rw [hcf, ite_apply]
  · have h1 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [hcf, ite_eq_left h1, Set.Icc.coe_zero, mul_zero, hp0, a.zero]
  · have h1 : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [hcf, ite_eq_right h1, Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, hp1, b.one]
  · rw [mem_union, not_or] at hx
    rw [hcf]
    split_ifs
    · exact a.outside _ t x v hx.1
    · rw [b.outside _ t x v hx.2, ← a.one, a.outside _ t x v hx.1]
  · have h1 : (G t).toFun = (F t).toFun := (a.one t).symm.trans (a.ends 1 t ht)
    rw [hcf]
    split_ifs
    · exact a.ends _ t ht
    · rw [b.ends _ t ht, h1]

structure FamilyCellStep {U : Set 𝔽} (F : I → FrameFieldOn n (M := M) U) (A : Set 𝔽)
    (Θ : 𝔼 n → 𝔽) (i : ℕ) (hin : i ≤ n) (P : I → Parametrisation n M) (E₀ : Set 𝔽) where
  result : I → FrameFieldOn n (M := M) U
  support : Set 𝔽
  near : Set 𝔽
  rim : Set 𝔽
  deformation : FamilyDeformation F result support
  isCompact_support : IsCompact support
  disjoint_support : Disjoint support E₀
  isOpen_near : IsOpen near
  core_near : Θ '' roundCore i n ⊆ near
  isOpen_rim : IsOpen rim
  rim_subset : rim ⊆ A
  holonomic_near : HolonomicFamily result near
  unchanged_rim : ∀ t, ∀ x ∈ rim, ∀ v, (result t).toFun (x, v) = (F t).toFun (x, v)
  outer : ∀ u, 1 ≤ ‖prCoords hin u‖ → Θ u ∈ support → Θ u ∈ rim
  base_mem : ∀ t, ∀ x ∈ U, fieldBase (result t) x = fieldBase (F t) x ∨
    fieldBase (result t) x ∈ range (P t).toFun

end Novikov.WallSurgery
