module

public import Novikov.WallSurgery.Immersion.HirschCellStep
public import Novikov.WallSurgery.Immersion.HirschChart
public import Novikov.WallSurgery.Immersion.HirschGlue

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

universe u

variable {q p n i : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

theorem IsImmersionFamilyOn.mono_open {Z : Type*} [TopologicalSpace Z] {G : Z → 𝔽 → M}
    {O O' : Set 𝔽} (hG : IsImmersionFamilyOn n G O) (hO' : IsOpen O') (hOO : O' ⊆ O) :
    IsImmersionFamilyOn n G O' := by
  refine ⟨fun t => ⟨(hG.isImmersionOn t).contMDiffOn.mono hOO,
    fun y hy => (hG.isImmersionOn t).injective_mfderiv y (hOO hy)⟩, fun t₀ x₀ hx₀ => ?_⟩
  obtain ⟨y, J, W, hJ, ht, hW, hxW, hsW, hf⟩ := hG.smooth t₀ x₀ (hOO hx₀)
  exact ⟨y, J, W ∩ O', hJ, ht, hW.inter hO', ⟨hxW, hx₀⟩,
    fun t ht x hx => hsW t ht x hx.1, hf.mono inter_subset_left⟩

theorem IsImmersionFamilyOn.reindex {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    {G : Z → 𝔽 → M} {W : Set 𝔽} (hG : IsImmersionFamilyOn n G W) {φ : Z' → Z}
    (hφ : Continuous φ) : IsImmersionFamilyOn n (fun t => G (φ t)) W := by
  refine ⟨fun t => hG.isImmersionOn (φ t), fun t₀ x₀ hx₀ => ?_⟩
  obtain ⟨y, J, O, hJ, ht, hO, hxO, hs, hf⟩ := hG.smooth (φ t₀) x₀ hx₀
  refine ⟨y, φ ⁻¹' J, O, hJ.preimage hφ, ht, hO, hxO, fun t ht => hs _ ht, ?_⟩
  exact hf.reindex (φ := fun t : φ ⁻¹' J => (⟨φ t, t.2⟩ : J))
    ((hφ.comp continuous_subtype_val).subtype_mk _)

theorem IsImmersionFamilyOn.congr_on {Z : Type*} [TopologicalSpace Z] {G G' : Z → 𝔽 → M}
    {W : Set 𝔽} (hG : IsImmersionFamilyOn n G W) (hW : IsOpen W) (e : ∀ t, EqOn (G' t) (G t) W) :
    IsImmersionFamilyOn n G' W := by
  have ee : ∀ t, ∀ x ∈ W, G' t =ᶠ[𝓝 x] G t := fun t x hx =>
    (e t).eventuallyEq_of_mem (hW.mem_nhds hx)
  refine ⟨fun t => ⟨(hG.isImmersionOn t).contMDiffOn.congr (e t), fun x hx => ?_⟩,
    fun t₀ x₀ hx₀ => ?_⟩
  · rw [(ee t x hx).mfderiv_eq]
    exact (hG.isImmersionOn t).injective_mfderiv x hx
  obtain ⟨y, J, O, hJ, ht, hO, hxO, hs, hf⟩ := hG.smooth t₀ x₀ hx₀
  refine ⟨y, J, O ∩ W, hJ, ht, hO.inter hW, ⟨hxO, hx₀⟩, fun t ht x hx => ?_, ?_⟩
  · rw [e t hx.2]
    exact hs t ht x hx.1
  refine (hf.mono inter_subset_left).congr fun t x hx => ?_
  filter_upwards [ee t x hx.2] with z hz
  rw [hz]

variable [IsManifold (closedModel n) ∞ M]

theorem IsImmersionFamilyOn.timeSplit {G₁ G₂ : I → 𝔽 → M} {W : Set 𝔽}
    (h₁ : IsImmersionFamilyOn n G₁ W) (h₂ : IsImmersionFamilyOn n G₂ W) (hW : IsOpen W) (τ : I)
    (e : EqOn (G₁ τ) (G₂ τ) W) :
    IsImmersionFamilyOn n (fun t => if t ≤ τ then G₁ t else G₂ t) W := by
  refine ⟨fun t => ?_, fun t₀ x₀ hx₀ => ?_⟩
  · split_ifs
    exacts [h₁.isImmersionOn t, h₂.isImmersionOn t]
  rcases lt_trichotomy t₀ τ with h | h | h
  · obtain ⟨y, J, O, hJ, ht, hO, hxO, hs, hf⟩ := h₁.smooth t₀ x₀ hx₀
    have m : ∀ t ∈ J ∩ Iio τ, (if t ≤ τ then G₁ t else G₂ t) = G₁ t := fun t ht =>
      ite_eq_left (le_of_lt ht.2)
    refine ⟨y, J ∩ Iio τ, O, hJ.inter isOpen_Iio, ⟨ht, h⟩, hO, hxO, fun t ht x hx => ?_, ?_⟩
    · rw [m t ht]
      exact hs t ht.1 x hx
    refine (hf.reindex (φ := fun t : (J ∩ Iio τ : Set I) => (⟨t, t.2.1⟩ : J))
      (continuous_subtype_val.subtype_mk _)).congr fun t x _ => ?_
    refine Filter.Eventually.of_forall fun z => ?_
    change extChartAt (closedModel n) y ((if (t : I) ≤ τ then G₁ t else G₂ t) z) = _
    rw [m t t.2]
  · subst h
    obtain ⟨y, J₁, O₁, hJ₁, ht₁, hO₁, hx₁, hs₁, hf₁⟩ := h₁.smooth t₀ x₀ hx₀
    obtain ⟨y₂, J₂, O₂, hJ₂, ht₂, hO₂, hx₂, hs₂, hf₂⟩ := h₂.smooth t₀ x₀ hx₀
    set ψ := extChartAt (closedModel n) y with hψ
    set ψ₂ := extChartAt (closedModel n) y₂ with hψ₂
    have c₂ : ContinuousOn (fun w : I × 𝔽 => G₂ w.1 w.2) (J₂ ×ˢ O₂) := by
      have a : ContinuousOn (fun w : J₂ × 𝔽 => ψ₂ (G₂ w.1 w.2)) (univ ×ˢ O₂) :=
        hf₂.continuousOn_eval
      have b : ContinuousOn (fun w : J₂ × 𝔽 => G₂ w.1 w.2) (univ ×ˢ O₂) := by
        refine ((show ContinuousOn ψ₂.symm ψ₂.target from continuousOn_extChartAt_symm y₂).comp a fun w hw => ?_).congr fun w hw => ?_
        · exact ψ₂.map_source (hs₂ _ w.1.2 _ hw.2)
        · exact (ψ₂.left_inv (hs₂ _ w.1.2 _ hw.2)).symm
      rw [continuousOn_iff_continuous_domRestrict] at b ⊢
      have m : Continuous fun w : (J₂ ×ˢ O₂ : Set (I × 𝔽)) =>
          (⟨(⟨w.1.1, w.2.1⟩, w.1.2), ⟨mem_univ _, w.2.2⟩⟩ : (univ ×ˢ O₂ : Set (J₂ × 𝔽))) :=
        (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      exact b.comp m
    have nb : (J₂ ×ˢ O₂) ∩ (fun w : I × 𝔽 => G₂ w.1 w.2) ⁻¹' ψ.source ∈ 𝓝 (t₀, x₀) := by
      refine (c₂.isOpen_inter_preimage (hJ₂.prod hO₂) (isOpen_extChartAt_source y)).mem_nhds
        ⟨⟨ht₂, hx₂⟩, ?_⟩
      change G₂ t₀ x₀ ∈ ψ.source
      rw [← e hx₀]
      exact hs₁ t₀ ht₁ x₀ hx₁
    obtain ⟨J, O, hJ, ht, hO, hxO, hJO⟩ := mem_nhds_prod_iff'.1
      (Filter.inter_mem nb ((hJ₁.prod (hO₁.inter hW)).mem_nhds ⟨ht₁, hx₁, hx₀⟩))
    have mm : ∀ t ∈ J, ∀ x ∈ O, t ∈ J₁ ∧ t ∈ J₂ ∧ x ∈ O₁ ∧ x ∈ O₂ ∧ x ∈ W ∧
        G₂ t x ∈ ψ.source := fun t ht x hx => by
      have a := hJO (show (t, x) ∈ J ×ˢ O from ⟨ht, hx⟩)
      exact ⟨a.2.1, a.1.1.1, a.2.2.1, a.1.1.2, a.2.2.2, a.1.2⟩
    refine ⟨y, J, O, hJ, ht, hO, hxO, fun t htJ x hx => ?_, ?_⟩
    · have a := mm t htJ x hx
      split_ifs
      exacts [hs₁ t a.1 x a.2.2.1, a.2.2.2.2.2]
    have s₁ : SmoothFamily (fun (t : J) x => ψ (G₁ t x)) O := by
      refine (hf₁.reindex (φ := fun t : J => (⟨t, (mm t t.2 x₀ hxO).1⟩ : J₁))
        (continuous_subtype_val.subtype_mk _)).mono fun x hx => ?_
      exact (mm t₀ ht x hx).2.2.1
    have s₂ : SmoothFamily (fun (t : J) x => ψ (G₂ t x)) O := by
      have a : SmoothFamily (fun (t : J) x => ψ₂ (G₂ t x)) O := by
        refine (hf₂.reindex (φ := fun t : J => (⟨t, (mm t t.2 x₀ hxO).2.1⟩ : J₂))
          (continuous_subtype_val.subtype_mk _)).mono fun x hx => ?_
        exact (mm t₀ ht x hx).2.2.2.1
      have tr : ContDiffOn ℝ ∞ (ψ ∘ ψ₂.symm) (ψ₂.target ∩ ψ₂.symm ⁻¹' ψ.source) := by
        refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := y)).comp
          ((show ContMDiffOn 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ ψ₂.symm ψ₂.target from
            contMDiffOn_extChartAt_symm y₂).mono inter_subset_left) fun z hz => ?_)
        rw [← extChartAt_source (closedModel n)]
        exact hz.2
      have trO : IsOpen (ψ₂.target ∩ ψ₂.symm ⁻¹' ψ.source) :=
        (show ContinuousOn ψ₂.symm ψ₂.target from continuousOn_extChartAt_symm y₂).isOpen_inter_preimage (isOpen_extChartAt_target y₂)
          (isOpen_extChartAt_source y)
      have b := a.map (φ := ψ ∘ ψ₂.symm) (t := ψ₂.target ∩ ψ₂.symm ⁻¹' ψ.source)
        (fun z hz => tr.contDiffAt (trO.mem_nhds hz)) fun t x hx => by
          have m := mm t t.2 x hx
          have l := hs₂ t m.2.1 x m.2.2.2.1
          refine ⟨ψ₂.map_source l, ?_⟩
          change ψ₂.symm (ψ₂ (G₂ t x)) ∈ ψ.source
          rw [ψ₂.left_inv l]
          exact m.2.2.2.2.2
      refine b.congr fun t x hx => ?_
      filter_upwards [hO.mem_nhds hx] with z hz
      have m := mm t t.2 z hz
      change ψ (G₂ t z) = ψ (ψ₂.symm (ψ₂ (G₂ t z)))
      rw [ψ₂.left_inv (hs₂ t m.2.1 z m.2.2.2.1)]
    have c := s₁.ite_le s₂ (φ := fun t : J => ((t : I) : ℝ)) (a := (t₀ : ℝ))
      (continuous_subtype_val.comp continuous_subtype_val) fun t ht' x hx => by
        have h : (t : I) = t₀ := Subtype.ext ht'
        filter_upwards [hO.mem_nhds hx] with z hz
        rw [h, e (mm t t.2 z hz).2.2.2.2.1]
    refine c.congr fun t x _ => Filter.Eventually.of_forall fun z => ?_
    change ψ ((if (t : I) ≤ t₀ then G₁ t else G₂ t) z) =
      (if ((t : I) : ℝ) ≤ (t₀ : ℝ) then fun x => ψ (G₁ t x) else fun x => ψ (G₂ t x)) z
    by_cases h : (t : I) ≤ t₀
    · rw [ite_eq_left h, ite_eq_left (show ((t : I) : ℝ) ≤ (t₀ : ℝ) from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬((t : I) : ℝ) ≤ (t₀ : ℝ) from h)]
  · obtain ⟨y, J, O, hJ, ht, hO, hxO, hs, hf⟩ := h₂.smooth t₀ x₀ hx₀
    have m : ∀ t ∈ J ∩ Ioi τ, (if t ≤ τ then G₁ t else G₂ t) = G₂ t := fun t ht =>
      ite_eq_right (not_le.2 ht.2)
    refine ⟨y, J ∩ Ioi τ, O, hJ.inter isOpen_Ioi, ⟨ht, h⟩, hO, hxO, fun t ht x hx => ?_, ?_⟩
    · rw [m t ht]
      exact hs t ht.1 x hx
    refine (hf.reindex (φ := fun t : (J ∩ Ioi τ : Set I) => (⟨t, t.2.1⟩ : J))
      (continuous_subtype_val.subtype_mk _)).congr fun t x _ => ?_
    refine Filter.Eventually.of_forall fun z => ?_
    change extChartAt (closedModel n) y ((if (t : I) ≤ τ then G₁ t else G₂ t) z) = _
    rw [m t t.2]

def FrameFieldOn.restrict {U U' : Set 𝔽} (F : FrameFieldOn n (M := M) U) (h : U' ⊆ U) :
    FrameFieldOn n (M := M) U' :=
  ⟨F.toFun, F.continuousOn_toFun.mono (prod_mono h Subset.rfl), fun x hx => F.linear x (h hx)⟩

theorem Holonomic.mono_open {U A A' : Set 𝔽} {F : FrameFieldOn n (M := M) U} (h : Holonomic F A)
    (hA : A' ⊆ A) : Holonomic F A' :=
  ⟨⟨h.isImmersionOn.contMDiffOn.mono hA, fun x hx => h.isImmersionOn.injective_mfderiv x (hA hx)⟩,
    h.eqOn.mono (prod_mono hA Subset.rfl)⟩

omit [IsManifold (closedModel n) ∞ M] in
theorem derivativeField_congr_open {g g' : 𝔽 → M} {W : Set 𝔽} (hW : IsOpen W) (e : EqOn g g' W) :
    EqOn (derivativeField (n := n) g) (derivativeField g') (W ×ˢ univ) := by
  rintro ⟨x, v⟩ ⟨hx, -⟩
  have h : g =ᶠ[𝓝 x] g' := e.eventuallyEq_of_mem (hW.mem_nhds hx)
  refine Bundle.TotalSpace.ext h.eq_of_nhds (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, 𝔽) (closedModel n) g x v = mfderiv 𝓘(ℝ, 𝔽) (closedModel n) g' x v
  rw [h.mfderiv_eq]
  rfl

theorem exists_hirschCellStep [T2Space M] (hin : i < n) {Θ : 𝔼 n → 𝔽} {Θi : 𝔽 → 𝔼 n}
    (hΘ : ContDiff ℝ ∞ Θ) (hΘi : ContDiff ℝ ∞ Θi) (hl : LeftInverse Θi Θ)
    (hr : RightInverse Θi Θ) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (N : ℕ) :
    ∀ {U A V₀ E₀ : Set 𝔽} {F : I → FrameFieldOn n (M := M) U}, IsOpen U → IsOpen A → IsOpen V₀ →
      ContinuousOn (fun w : I × (𝔽 × 𝔽) => (F w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)) →
      HolonomicFamily F A → (∀ t, t = 0 ∨ t = 1 → Holonomic (F t) V₀) →
      Θ '' roundCore i n ⊆ U → Θ '' roundCore i n ⊆ V₀ → Θ '' roundRim i n ⊆ A → IsClosed E₀ →
      Disjoint E₀ (Θ '' roundCore i n) →
      ∀ (τ : ℕ → I) (c : ℕ → Parametrisation n M) (m : I), τ 0 = 0 → τ (N + 1) = 1 →
      (∀ j ≤ N, τ j < τ (j + 1)) → m < τ 1 →
      (∀ j ≤ N, ∀ t ∈ Icc (τ j) (τ (j + 1)), ∀ x ∈ Θ '' roundCore i n,
        fieldBase (F t) x ∈ (c j).toFun '' ball 0 (r / 2) ∨
          j = 0 ∧ t ≤ m ∧ fieldBase (F t) x ∈ (c 0).toFun '' ball 0 (1 / 2)) →
      (∀ j < N, (c j).toFun '' closedBall 0 r ⊆ (c (j + 1)).toFun '' ball 0 (1 / 2)) →
      ∃ (F' : I → FrameFieldOn n (M := M) U) (near rim S : Set 𝔽),
        Nonempty (FamilyDeformation F F' S) ∧ IsCompact S ∧ Disjoint S E₀ ∧ IsOpen near ∧
        Θ '' roundCore i n ⊆ near ∧ near ⊆ U ∧ IsOpen rim ∧ rim ⊆ A ∧
        HolonomicFamily F' near ∧
        (∀ t, ∀ x ∈ rim, ∀ v, (F' t).toFun (x, v) = (F t).toFun (x, v)) ∧
        (∀ u, 1 ≤ ‖prCoords hin.le u‖ → Θ u ∈ S → Θ u ∈ rim) ∧
        ∀ t, ∀ x ∈ U, fieldBase (F' t) x = fieldBase (F t) x ∨
          ∃ j ≤ N, t ∈ Icc (τ j) (τ (j + 1)) ∧ fieldBase (F' t) x ∈ range (c j).toFun := by
  have r2 : Metric.ball (0 : 𝔼 n) (r / 2) ⊆ Metric.ball 0 (1 / 2) :=
    Metric.ball_subset_ball (by linarith)
  have hcc : IsCompact (Θ '' roundCore i n) :=
    ((isCompact_closedBall _ _).image (coordinateInclusion i n).continuous).image hΘ.continuous
  have rimcore : Θ '' roundRim i n ⊆ Θ '' roundCore i n :=
    image_mono (image_mono sphere_subset_closedBall)
  induction N with
  | zero =>
    intro U A V₀ E₀ F hU hA hV₀ hFc hF hends hcU hcV hrim hE hdis τ c m h0 h1 hτ hm hdata htr
    have rg : ∀ t, ∀ x ∈ Θ '' roundCore i n, fieldBase (F t) x ∈ range (c 0).toFun := by
      intro t x hx
      rcases hdata 0 le_rfl t ⟨h0 ▸ t.2.1, h1 ▸ t.2.2⟩ x hx with h | ⟨-, -, h⟩
      exacts [image_subset_range _ _ h, image_subset_range _ _ h]
    obtain ⟨st⟩ := nonempty_chartCellStep (i := i) hU hA hFc hF hV₀ hends hΘ hΘi hl hr hin (c 0)
      hcU hcV rg hrim hE hdis
    refine ⟨st.result, st.near ∩ U, st.rim, st.support, ⟨st.deformation⟩, st.isCompact_support,
      st.disjoint_support, st.isOpen_near.inter hU, fun x hx => ⟨st.core_near hx, hcU hx⟩,
      inter_subset_right, st.isOpen_rim, st.rim_subset,
      ⟨st.holonomic_near.isImmersionFamilyOn.mono_open (st.isOpen_near.inter hU) inter_subset_left,
        fun t => (st.holonomic_near.eqOn t).mono (prod_mono inter_subset_left Subset.rfl)⟩,
      st.unchanged_rim, st.outer, fun t x hx => ?_⟩
    exact (st.base_mem t x hx).imp_right fun h =>
      ⟨0, le_rfl, ⟨h0 ▸ t.2.1, h1 ▸ t.2.2⟩, h⟩
  | succ N ih =>
    intro U A V₀ E₀ F hU hA hV₀ hFc hF hends hcU hcV hrim hE hdis τ c m h0 h1 hτ hm hdata htr
    have τmono : ∀ a b, a < b → b ≤ N + 2 → τ a < τ b := by
      intro a b hab
      induction b, Nat.succ_le_of_lt hab using Nat.le_induction with
      | base => exact fun h => hτ a (by omega)
      | succ b hb ihb => exact fun h => (ihb (by omega) (by omega)).trans (hτ b (by omega))
    set t₁ : ℝ := ((τ 1 : I) : ℝ) with ht₁
    set t₂ : ℝ := ((τ 2 : I) : ℝ) with ht₂
    have p1 : 0 < t₁ := by
      have a := hτ 0 (Nat.zero_le _)
      rw [h0] at a
      exact a
    have p12 : t₁ < t₂ := hτ 1 (by omega)
    have p2 : t₂ ≤ 1 := (τ 2).2.2
    have p11 : t₁ < 1 := lt_of_lt_of_le p12 p2
    have pm : (m : ℝ) < t₁ := hm
    set U₁ : Set 𝔽 := U ∩ V₀ with hU₁
    have hU₁o : IsOpen U₁ := hU.inter hV₀
    have cU₁ : Θ '' roundCore i n ⊆ U₁ := subset_inter hcU hcV
    set φ : I → I := fun s => ⟨t₁ * s, unitInterval.mul_mem (τ 1).2 s.2⟩ with hφ
    have φc : Continuous φ := (continuous_const.mul continuous_subtype_val).subtype_mk _
    set Fs : I → FrameFieldOn n (M := M) U₁ :=
      fun s => (F (φ s)).restrict inter_subset_left with hFs
    have Fsc : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (Fs w.1).toFun w.2)
        (univ ×ˢ (U₁ ×ˢ univ)) :=
      hFc.comp (f := fun w : I × (𝔽 × 𝔽) => (φ w.1, w.2))
        ((φc.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun w hw => ⟨mem_univ _, hw.2.1.1, mem_univ _⟩
    have Fsh : HolonomicFamily Fs (A ∩ U₁) :=
      ⟨(hF.isImmersionFamilyOn.reindex φc).mono_open (hA.inter hU₁o) inter_subset_left,
        fun s => (hF.eqOn (φ s)).mono (prod_mono inter_subset_left Subset.rfl)⟩
    have Fs0 : Holonomic (Fs 0) U₁ := by
      have e : φ 0 = 0 := Subtype.ext (mul_zero _)
      have a : Holonomic (F (φ 0)) V₀ := by
        rw [e]
        exact hends 0 (Or.inl rfl)
      have b : Holonomic (F (φ 0)) U₁ := a.mono_open inter_subset_right
      exact ⟨b.isImmersionOn, b.eqOn⟩
    set s₀ : ℝ := (m : ℝ) / t₁ with hs₀
    have s00 : 0 ≤ s₀ := div_nonneg m.2.1 p1.le
    have s01 : s₀ < 1 := (div_lt_one p1).2 pm
    set ρ : I → ℝ := fun s => min 1 (1 - (1 - r) * ((s : ℝ) - s₀) / (1 - s₀)) with hρ
    have ρc : Continuous ρ := continuous_const.min (continuous_const.sub
      ((continuous_const.mul (continuous_subtype_val.sub continuous_const)).div_const _))
    have rρ : ∀ s, r ≤ ρ s := by
      intro s
      refine le_min (by linarith) ?_
      have a : (1 - r) * ((s : ℝ) - s₀) / (1 - s₀) ≤ 1 - r := by
        rw [div_le_iff₀ (by linarith)]
        exact mul_le_mul_of_nonneg_left (by linarith [s.2.2]) (by linarith)
      linarith
    have ρ1 : ρ 1 = r := by
      have a : (1 - r) * (((1 : I) : ℝ) - s₀) / (1 - s₀) = 1 - r := by
        rw [Set.Icc.coe_one, mul_div_cancel_right₀ _ (by linarith : (1 - s₀) ≠ 0)]
      change min 1 (1 - (1 - r) * (((1 : I) : ℝ) - s₀) / (1 - s₀)) = r
      rw [a, sub_sub_cancel, min_eq_right (by linarith)]
    have ρm : ∀ s : I, (s : ℝ) ≤ s₀ → ρ s = 1 := by
      intro s hs
      refine min_eq_left ?_
      have a : (1 - r) * ((s : ℝ) - s₀) / (1 - s₀) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)
      linarith
    have d0 : ∀ t : I, (t : ℝ) ≤ t₁ → ∀ x ∈ Θ '' roundCore i n,
        fieldBase (F t) x ∈ (c 0).toFun '' ball 0 (r / 2) ∨
          (t : ℝ) ≤ m ∧ fieldBase (F t) x ∈ (c 0).toFun '' ball 0 (1 / 2) := by
      intro t ht x hx
      rcases hdata 0 (Nat.zero_le _) t ⟨h0 ▸ t.2.1, ht⟩ x hx with h | ⟨-, h, h'⟩
      exacts [Or.inl h, Or.inr ⟨h, h'⟩]
    have d1 : ∀ t : I, t₁ ≤ t → (t : ℝ) ≤ t₂ → ∀ x ∈ Θ '' roundCore i n,
        fieldBase (F t) x ∈ (c 1).toFun '' ball 0 (r / 2) := by
      intro t ht ht' x hx
      rcases hdata 1 (by omega) t ⟨ht, ht'⟩ x hx with h | ⟨h, -, -⟩
      exacts [h, absurd h one_ne_zero]
    have Fsdata : ∀ s, ∀ x ∈ Θ '' roundCore i n,
        fieldBase (Fs s) x ∈ (c 0).toFun '' ball 0 (ρ s / 2) := by
      intro s x hx
      have ts : ((φ s : I) : ℝ) ≤ t₁ := mul_le_of_le_one_right p1.le s.2.2
      rcases d0 (φ s) ts x hx with h | ⟨h, h'⟩
      · exact image_mono (Metric.ball_subset_ball (by linarith [rρ s])) h
      · have a : (s : ℝ) ≤ s₀ := by
          rw [hs₀, le_div_iff₀ p1, mul_comm]
          exact h
        rw [ρm s a]
        exact h'
    obtain ⟨W, B, γ, hWo, hcW, hWU, hBo, hrB, hBW, hout, hγ, hγ0, hγB, hγc⟩ :=
      exists_chartLift hU₁o (hA.inter hU₁o) Fsc Fsh Fs0 hΘ hΘi hl hr hin cU₁
        (subset_inter hrim (rimcore.trans cU₁)) (c 0) ρc (fun s => hr0.trans_le (rρ s)) Fsdata
    set σ₂ : I := ⟨(t₁ + t₂) / 2, by constructor <;> linarith⟩ with hσ₂
    have q1 : t₁ < (σ₂ : ℝ) := by
      change t₁ < (t₁ + t₂) / 2
      linarith
    have q2 : (σ₂ : ℝ) < t₂ := by
      change (t₁ + t₂) / 2 < t₂
      linarith
    have base_c : ContinuousOn (fun w : I × 𝔽 => fieldBase (F w.1) w.2) (univ ×ˢ U) :=
      (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp_continuousOn
        (hFc.comp (f := fun w : I × 𝔽 => (w.1, (w.2, (0 : 𝔽))))
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          fun w hw => ⟨mem_univ _, hw.2, mem_univ _⟩)
    have tube : ∀ (T : Set I), IsCompact T → ∀ (O : Set M), IsOpen O →
        (∀ t ∈ T, ∀ x ∈ Θ '' roundCore i n, fieldBase (F t) x ∈ O) →
        ∃ Z : Set 𝔽, IsOpen Z ∧ Θ '' roundCore i n ⊆ Z ∧ ∀ t ∈ T, ∀ x ∈ Z,
          x ∈ U ∧ fieldBase (F t) x ∈ O := by
      intro T hT O hO h
      refine ⟨interior {x | ∀ t ∈ T, x ∈ U ∧ fieldBase (F t) x ∈ O}, isOpen_interior,
        fun x hx => mem_interior_iff_mem_nhds.2 ?_, fun t ht x hx => interior_subset hx t ht⟩
      refine hT.eventually_forall_of_forall_eventually fun t ht => ?_
      have a : ContinuousAt (fun w : I × 𝔽 => fieldBase (F w.1) w.2) (t, x) :=
        base_c.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hcU hx⟩)
      have b : ContinuousAt (fun w : 𝔽 × I => fieldBase (F w.2) w.1) (x, t) :=
        ContinuousAt.comp_of_eq (g := fun w : I × 𝔽 => fieldBase (F w.1) w.2)
          (f := fun w : 𝔽 × I => (w.2, w.1)) a
          (continuous_snd.prodMk continuous_fst).continuousAt rfl
      filter_upwards [b.preimage_mem_nhds (hO.mem_nhds (h t ht x hx)),
        (hU.preimage continuous_fst).mem_nhds (show (x, t).1 ∈ U from hcU hx)] with w h1 h2
      exact ⟨h2, h1⟩
    have ob : ∀ (j : ℕ) (a : ℝ), 0 < a → IsOpen ((c j).toFun '' ball 0 a) := by
      intro j a _
      have e : (c j).toFun '' ball 0 a = range (c j).toFun ∩ (c j).inv ⁻¹' ball 0 a := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨mem_range_self _, by rwa [mem_preimage, (c j).left_inv]⟩
        · rintro ⟨h, h'⟩
          exact ⟨_, h', (c j).right_inv h⟩
      rw [e]
      exact (c j).contMDiffOn_inv.continuousOn.isOpen_inter_preimage (c j).isOpen_range isOpen_ball
    set T₀ : Set I := {t | (t : ℝ) ≤ t₁} with hT₀
    set T₁ : Set I := {t | t₁ ≤ t ∧ (t : ℝ) ≤ σ₂} with hT₁
    have T₀c : IsCompact T₀ := (isClosed_le continuous_subtype_val continuous_const).isCompact
    have T₁c : IsCompact T₁ := ((isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)).isCompact
    obtain ⟨Z₀, Z₀o, cZ₀, hZ₀⟩ := tube T₀ T₀c _ (c 0).isOpen_range fun t ht x hx => by
      rcases d0 t ht x hx with h | ⟨-, h⟩
      exacts [image_subset_range _ _ h, image_subset_range _ _ h]
    obtain ⟨Z₁, Z₁o, cZ₁, hZ₁⟩ := tube T₁ T₁c _ (c 1).isOpen_range fun t ht x hx =>
      image_subset_range _ _ (d1 t ht.1 (ht.2.trans q2.le) x hx)
    obtain ⟨Z₂, Z₂o, cZ₂, hZ₂⟩ := tube {τ 1} isCompact_singleton _ (ob 0 r hr0)
      fun t ht x hx => by
        rw [mem_singleton_iff] at ht
        rcases d0 t (le_of_eq (congrArg Subtype.val ht)) x hx with h | ⟨h, -⟩
        · exact image_mono (Metric.ball_subset_ball (by linarith)) h
        · rw [ht] at h
          exact absurd h (not_le.2 pm)
    set W' : Set 𝔽 := W ∩ Z₀ ∩ Z₁ ∩ Z₂ with hW'
    have W'o : IsOpen W' := ((hWo.inter Z₀o).inter Z₁o).inter Z₂o
    have cW' : Θ '' roundCore i n ⊆ W' :=
      subset_inter (subset_inter (subset_inter hcW cZ₀) cZ₁) cZ₂
    have W'W : W' ⊆ W := fun x hx => hx.1.1.1
    have W'U : W' ⊆ U := fun x hx => (hWU (W'W hx)).1
    set ψ : I → I := fun t => projIcc 0 1 zero_le_one ((t : ℝ) / t₁) with hψ
    have ψc : Continuous ψ := continuous_projIcc.comp (continuous_subtype_val.div_const _)
    have ψv : ∀ t : I, (t : ℝ) ≤ t₁ → ((ψ t : I) : ℝ) = t / t₁ := fun t ht => by
      change ((projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / t₁) : I) : ℝ) = _
      rw [projIcc_of_mem zero_le_one ⟨div_nonneg t.2.1 p1.le, (div_le_one p1).2 ht⟩]
    have φψ : ∀ t : I, (t : ℝ) ≤ t₁ → φ (ψ t) = t := fun t ht => Subtype.ext (by
      change t₁ * ((ψ t : I) : ℝ) = t
      rw [ψv t ht, mul_div_cancel₀ _ p1.ne'])
    set γ' : I → 𝔽 → M := fun t => γ (ψ t) with hγ'
    have hγ'f : IsImmersionFamilyOn n γ' W' := (hγ.reindex ψc).mono_open W'o W'W
    set B' : Set 𝔽 := B ∩ W' with hB'
    have B'o : IsOpen B' := hBo.inter W'o
    have B'A : B' ⊆ A ∩ W' := fun x hx => ⟨(hBW hx.1).1.1, hx.2⟩
    have zψ : ψ 0 = 0 := Subtype.ext (by
      rw [ψv 0 p1.le, Set.Icc.coe_zero, zero_div])
    have zφ : φ 0 = 0 := Subtype.ext (mul_zero _)
    have γ'B : ∀ t ∈ Icc (0 : I) (τ 1), EqOn (γ' t) (fieldBase (F t)) B' := by
      intro t ht x hx
      have a : γ (ψ t) x = fieldBase (F (φ (ψ t))) x := hγB (ψ t) hx.1
      rwa [φψ t ht.2] at a
    have γ'0 : EqOn (F 0).toFun (derivativeField (γ' 0)) (W' ×ˢ univ) := by
      have a : Holonomic (F 0) W' := (hends 0 (Or.inl rfl)).mono_open fun x hx => (hWU (W'W hx)).2
      have e : EqOn (fieldBase (F 0)) (γ' 0) W' := by
        intro x hx
        have b : γ 0 x = fieldBase (F (φ 0)) x := hγ0 (W'W hx)
        change fieldBase (F 0) x = γ (ψ 0) x
        rw [zψ, b, zφ]
      exact a.eqOn.trans (derivativeField_congr_open W'o e)
    have γ'c : ∀ t : I, ∀ x ∈ W', γ' t x ∈ range (c 0).toFun := fun t x hx =>
      image_subset_range _ _ (hγc (ψ t) x (W'W hx))
    have F0c : ∀ t ∈ Icc (0 : I) (τ 1), ∀ x ∈ W', fieldBase (F t) x ∈ range (c 0).toFun :=
      fun t ht x hx => (hZ₀ t ht.2 x hx.1.1.2).2
    set E₁ : Set 𝔽 := E₀ ∪ W'ᶜ with hE₁
    have E₁c : IsClosed E₁ := hE.union W'o.isClosed_compl
    have E₁d : Disjoint E₁ (Θ '' roundCore i n) :=
      disjoint_union_left.2 ⟨hdis, disjoint_compl_left.mono_right cW'⟩
    have s01' : (0 : I) < τ 1 := p1
    have s12 : τ 1 < σ₂ := q1
    obtain ⟨F₂, N₂, S₂, N₂o, cN₂, N₂W, S₂c, S₂d, ⟨D₂⟩, F₂lo, F₂hi, F₂γ, F₂B, F₂a, F₂b⟩ :=
      exists_timeGlue hFc hF hcc W'o cW' W'U B'o B'A E₁c E₁d s01' s12 hγ'f γ'B γ'0
        (c 0) F0c (fun t _ x hx => γ'c t x hx)
    have S₂W : S₂ ⊆ W' := fun x hx => by
      by_contra h
      exact S₂d.le_bot ⟨hx, Or.inr h⟩
    have F₂c : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (F₂ w.1).toFun w.2)
        (univ ×ˢ (U ×ˢ univ)) := by
      refine (D₂.continuousOn.comp (f := fun w : I × (𝔽 × 𝔽) => (((1 : I), w.1), w.2))
        (Continuous.continuousOn ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
        fun w hw => ⟨mem_univ _, hw.2⟩).congr fun w _ => ?_
      change (F₂ w.1).toFun w.2 = (D₂.family 1 w.1).toFun w.2
      rw [D₂.one]
    have out₂ : ∀ t, ∀ x ∉ S₂, ∀ v, (F₂ t).toFun (x, v) = (F t).toFun (x, v) := by
      intro t x hx v
      rw [← D₂.one]
      exact D₂.outside 1 t x v hx
    have base_eq : ∀ t s, ∀ x, (∀ v, (F₂ t).toFun (x, v) = (F s).toFun (x, v)) →
        fieldBase (F₂ t) x = fieldBase (F s) x := fun t s x h =>
      congrArg Bundle.TotalSpace.proj (h 0)
    set χ : I → I := fun s => projIcc 0 1 zero_le_one (t₁ + (1 - t₁) * s) with hχ
    have χc : Continuous χ := continuous_projIcc.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))
    have χv : ∀ s : I, ((χ s : I) : ℝ) = t₁ + (1 - t₁) * s := fun s => by
      change ((projIcc (0 : ℝ) 1 zero_le_one (t₁ + (1 - t₁) * (s : ℝ)) : I) : ℝ) = _
      have a : 0 ≤ (1 - t₁) * (s : ℝ) := mul_nonneg (by linarith) s.2.1
      have b : (1 - t₁) * (s : ℝ) ≤ 1 - t₁ := mul_le_of_le_one_right (by linarith) s.2.2
      rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    have χ0 : χ 0 = τ 1 := Subtype.ext (by
      rw [χv, Set.Icc.coe_zero, mul_zero, add_zero])
    have χ1 : χ 1 = 1 := Subtype.ext (by
      rw [χv, Set.Icc.coe_one, mul_one, add_sub_cancel])
    set F₃ : I → FrameFieldOn n (M := M) U := fun s => F₂ (χ s) with hF₃
    have F₃c : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (F₃ w.1).toFun w.2)
        (univ ×ˢ (U ×ˢ univ)) :=
      F₂c.comp (f := fun w : I × (𝔽 × 𝔽) => (χ w.1, w.2))
        ((χc.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun w hw => ⟨mem_univ _, hw.2⟩
    have B'U : B' ⊆ U := fun x hx => W'U hx.2
    have F₃h : HolonomicFamily F₃ B' := by
      have e : ∀ s, EqOn (fieldBase (F₃ s)) (fieldBase (F (χ s))) B' := fun s x hx =>
        base_eq _ _ x (F₂B _ x hx)
      refine ⟨((hF.isImmersionFamilyOn.reindex χc).mono_open B'o fun x hx =>
        (B'A hx).1).congr_on B'o e, fun s => ?_⟩
      rintro ⟨x, v⟩ ⟨hx, -⟩
      change (F₂ (χ s)).toFun (x, v) = derivativeField (fieldBase (F₃ s)) (x, v)
      rw [F₂B _ x hx v, derivativeField_congr_open B'o (e s) ⟨hx, mem_univ _⟩]
      exact hF.eqOn (χ s) ⟨(B'A hx).1, mem_univ _⟩
    set V₁ : Set 𝔽 := N₂ ∩ V₀ with hV₁
    have V₁o : IsOpen V₁ := N₂o.inter hV₀
    have cV₁ : Θ '' roundCore i n ⊆ V₁ := subset_inter cN₂ hcV
    have F₂hol : ∀ t ∈ Icc (0 : I) (τ 1), Holonomic (F₂ t) N₂ := by
      intro t ht
      have e : EqOn (fieldBase (F₂ t)) (γ' t) N₂ := fun x hx =>
        congrArg Bundle.TotalSpace.proj (F₂γ t ht (show (x, (0 : 𝔽)) ∈ N₂ ×ˢ univ from
          ⟨hx, mem_univ _⟩))
      have f := (hγ'f.mono_open N₂o N₂W).congr_on N₂o
        (G' := fun t x => if t ≤ τ 1 then fieldBase (F₂ t) x else γ' t x)
      refine ⟨⟨((hγ'f.isImmersionOn t).contMDiffOn.mono N₂W).congr e, fun x hx => ?_⟩, ?_⟩
      · rw [(e.eventuallyEq_of_mem (N₂o.mem_nhds hx)).mfderiv_eq]
        exact (hγ'f.isImmersionOn t).injective_mfderiv x (N₂W hx)
      · exact (F₂γ t ht).trans (derivativeField_congr_open N₂o e.symm)
    have F₃e : ∀ s, s = 0 ∨ s = 1 → Holonomic (F₃ s) V₁ := by
      rintro s (rfl | rfl)
      · change Holonomic (F₂ (χ 0)) V₁
        rw [χ0]
        exact (F₂hol (τ 1) ⟨s01'.le, le_rfl⟩).mono_open inter_subset_left
      · change Holonomic (F₂ (χ 1)) V₁
        rw [χ1]
        have a : (F₂ 1).toFun = (F 1).toFun := F₂hi 1 σ₂.2.2
        have b := (hends 1 (Or.inr rfl)).mono_open (A' := V₁) inter_subset_right
        have d : EqOn (fieldBase (F₂ 1)) (fieldBase (F 1)) V₁ := fun x _ =>
          congrArg (fun f => (f (x, 0)).proj) a
        refine ⟨⟨b.isImmersionOn.contMDiffOn.congr d, fun x hx => ?_⟩, ?_⟩
        · rw [(d.eventuallyEq_of_mem (V₁o.mem_nhds hx)).mfderiv_eq]
          exact b.isImmersionOn.injective_mfderiv x hx
        · rw [a]
          exact b.eqOn.trans (derivativeField_congr_open V₁o d.symm)
    set θ : I → I := fun t => projIcc 0 1 zero_le_one (((t : ℝ) - t₁) / (1 - t₁)) with hθ
    have θc : Continuous θ := continuous_projIcc.comp
      ((continuous_subtype_val.sub continuous_const).div_const _)
    have θv : ∀ t : I, t₁ ≤ t → ((θ t : I) : ℝ) = (t - t₁) / (1 - t₁) := fun t ht => by
      change ((projIcc (0 : ℝ) 1 zero_le_one (((t : ℝ) - t₁) / (1 - t₁)) : I) : ℝ) = _
      rw [projIcc_of_mem zero_le_one ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith [t.2.2])⟩]
    have χθ : ∀ t : I, t₁ ≤ t → χ (θ t) = t := fun t ht => Subtype.ext (by
      rw [χv, θv t ht, mul_div_cancel₀ _ (by linarith : (1 - t₁) ≠ 0), add_sub_cancel])
    have θ1 : θ (τ 1) = 0 := Subtype.ext (by
      rw [θv _ le_rfl, Set.Icc.coe_zero]
      change (t₁ - t₁) / (1 - t₁) = 0
      rw [sub_self, zero_div])
    have θz : θ 0 = 0 := by
      refine projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
      rw [Set.Icc.coe_zero]
      linarith
    have θo : θ 1 = 1 := Subtype.ext (by
      rw [θv 1 p11.le, Set.Icc.coe_one, div_self (by linarith : (1 - t₁) ≠ 0)])
    set τ' : ℕ → I := fun j => θ (τ (j + 1)) with hτ'
    have τ1le : ∀ j ≤ N + 1, t₁ ≤ (τ (j + 1) : ℝ) := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact le_rfl
      · exact le_of_lt (τmono 1 (j + 1) (by omega) (by omega))
    have τ'0 : τ' 0 = 0 := θ1
    have τ'1 : τ' (N + 1) = 1 := by
      change θ (τ (N + 1 + 1)) = 1
      rw [h1, θo]
    have τ'm : ∀ j ≤ N, τ' j < τ' (j + 1) := by
      intro j hj
      change ((θ (τ (j + 1)) : I) : ℝ) < (θ (τ (j + 1 + 1)) : I)
      rw [θv _ (τ1le j (by omega)), θv _ (τ1le (j + 1) (by omega))]
      exact div_lt_div_of_pos_right (sub_lt_sub_right
        (show (τ (j + 1) : ℝ) < τ (j + 1 + 1) from hτ (j + 1) (by omega)) _) (by linarith)
    set m' : I := θ σ₂ with hm'
    have m'1 : m' < τ' 1 := by
      change ((θ σ₂ : I) : ℝ) < (θ (τ 2) : I)
      rw [θv _ q1.le, θv _ p12.le]
      exact div_lt_div_of_pos_right (sub_lt_sub_right q2 _) (by linarith)
    have mem' : ∀ j ≤ N, ∀ s ∈ Icc (τ' j) (τ' (j + 1)), χ s ∈ Icc (τ (j + 1)) (τ (j + 1 + 1)) := by
      intro j hj s hs
      have a : ((θ (τ (j + 1)) : I) : ℝ) ≤ s := hs.1
      have b : (s : ℝ) ≤ (θ (τ (j + 1 + 1)) : I) := hs.2
      rw [θv _ (τ1le j (by omega)), div_le_iff₀ (by linarith)] at a
      rw [θv _ (τ1le (j + 1) (by omega)), le_div_iff₀ (by linarith)] at b
      constructor
      · change (τ (j + 1) : ℝ) ≤ (χ s : I)
        rw [χv]
        linarith
      · change ((χ s : I) : ℝ) ≤ τ (j + 1 + 1)
        rw [χv]
        linarith
    have c01 : (c 0).toFun '' ball 0 r ⊆ (c 1).toFun '' ball 0 (1 / 2) :=
      (image_mono ball_subset_closedBall).trans (htr 0 (by omega))
    have data' : ∀ j ≤ N, ∀ s ∈ Icc (τ' j) (τ' (j + 1)), ∀ x ∈ Θ '' roundCore i n,
        fieldBase (F₃ s) x ∈ (c (j + 1)).toFun '' ball 0 (r / 2) ∨
          j = 0 ∧ s ≤ m' ∧ fieldBase (F₃ s) x ∈ (c (0 + 1)).toFun '' ball 0 (1 / 2) := by
      intro j hj s hs x hx
      have ts := mem' j hj s hs
      change fieldBase (F₂ (χ s)) x ∈ _ ∨ j = 0 ∧ s ≤ m' ∧ fieldBase (F₂ (χ s)) x ∈ _
      rcases le_or_gt σ₂ (χ s) with h | h
      · have a : fieldBase (F₂ (χ s)) x = fieldBase (F (χ s)) x :=
          base_eq _ _ x fun v => by rw [F₂hi _ h]
        rw [a]
        rcases hdata (j + 1) (by omega) (χ s) ts x hx with h' | ⟨h', -, -⟩
        exacts [Or.inl h', absurd h' (Nat.succ_ne_zero _)]
      · have j0 : j = 0 := by
          by_contra hj0
          have a : t₂ ≤ (τ (j + 1) : ℝ) := by
            rcases eq_or_lt_of_le (show 2 ≤ j + 1 by omega) with e | e
            · rw [ht₂, e]
            · exact le_of_lt (τmono 2 (j + 1) e (by omega))
          have b : (τ (j + 1) : ℝ) ≤ (χ s : I) := ts.1
          have d : ((χ s : I) : ℝ) < σ₂ := h
          linarith
        subst j0
        have t1s : t₁ ≤ ((χ s : I) : ℝ) := ts.1
        have sm : s ≤ m' := by
          change (s : ℝ) ≤ (θ σ₂ : I)
          rw [θv _ q1.le, le_div_iff₀ (by linarith)]
          have d : ((χ s : I) : ℝ) < σ₂ := h
          rw [χv] at d
          linarith
        refine Or.inr ⟨rfl, sm, ?_⟩
        have xU : x ∈ U := hcU hx
        have mT : χ s ∈ Icc (τ 1) σ₂ := ⟨t1s, le_of_lt h⟩
        rcases F₂b (χ s) mT x xU with ⟨s', hs', e⟩ | ⟨-, e⟩
        · rw [e]
          exact image_mono r2 (d1 s' hs'.1 ((show (s' : ℝ) ≤ σ₂ from hs'.2).trans q2.le) x hx)
        · have a : fieldBase (F (τ 1)) x ∈ (c 0).toFun '' ball 0 r :=
            (hZ₂ (τ 1) rfl x (cW' hx).2).2
          have b : γ' (τ 1) x ∈ (c 0).toFun '' ball 0 r := by
            have d : ψ (τ 1) = 1 := Subtype.ext (by
              rw [ψv _ le_rfl, Set.Icc.coe_one]
              exact div_self p1.ne')
            have f := hγc (ψ (τ 1)) x (W'W (cW' hx))
            change γ (ψ (τ 1)) x ∈ _
            rw [d, ρ1] at f
            rw [d]
            exact f
          exact c01 (e r a b)
    have htr' : ∀ j < N, (c (j + 1)).toFun '' closedBall 0 r ⊆
        (c (j + 1 + 1)).toFun '' ball 0 (1 / 2) := fun j hj => htr (j + 1) (by omega)
    obtain ⟨F₄, near₄, rim₄, S₄, ⟨D₄⟩, S₄c, S₄d, near₄o, cnear₄, near₄U, rim₄o, rim₄B, F₄h,
        F₄r, out₄, F₄b⟩ :=
      ih hU B'o V₁o F₃c F₃h F₃e hcU cV₁ (subset_inter hrB (rimcore.trans cW')) hE hdis τ'
        (fun j => c (j + 1)) m' τ'0 τ'1 τ'm m'1 data' htr'
    have F₃0 : F₃ 0 = F₂ (τ 1) := congrArg F₂ χ0
    set G : I → FrameFieldOn n (M := M) U := fun t => if t ≤ τ 1 then F₂ t else F₄ (θ t) with hG
    have F₄0 : (F₄ 0).toFun = (F₂ (τ 1)).toFun := by
      rw [← D₄.one 0, D₄.ends 1 0 (Or.inl rfl), F₃0]
    let D₅ : FamilyDeformation F₂ G S₄ :=
      { family := fun a t => if t ≤ τ 1 then F₂ t else D₄.family a (θ t)
        continuousOn := by
          have e : ∀ w : (I × I) × (𝔽 × 𝔽),
              ((if w.1.2 ≤ τ 1 then F₂ w.1.2 else D₄.family w.1.1 (θ w.1.2)) :
                FrameFieldOn n (M := M) U).toFun w.2 =
              if w.1.2 ≤ τ 1 then (F₂ w.1.2).toFun w.2
                else (D₄.family w.1.1 (θ w.1.2)).toFun w.2 := fun w => by
            split_ifs <;> rfl
          simp only [e]
          have a : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) => (F₂ w.1.2).toFun w.2)
              (univ ×ˢ (U ×ˢ univ)) :=
            F₂c.comp (f := fun w : (I × I) × (𝔽 × 𝔽) => (w.1.2, w.2))
              (by fun_prop : Continuous fun w : (I × I) × (𝔽 × 𝔽) => (w.1.2, w.2)).continuousOn
              fun w hw => ⟨mem_univ _, hw.2⟩
          have b : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) =>
              (D₄.family w.1.1 (θ w.1.2)).toFun w.2) (univ ×ˢ (U ×ˢ univ)) :=
            D₄.continuousOn.comp (f := fun w : (I × I) × (𝔽 × 𝔽) => ((w.1.1, θ w.1.2), w.2))
              (((continuous_fst.comp continuous_fst).prodMk
                (θc.comp (continuous_snd.comp continuous_fst))).prodMk
                  continuous_snd).continuousOn fun w hw => ⟨mem_univ _, hw.2⟩
          refine ContinuousOn.if (fun w hw => ?_) (a.mono inter_subset_left)
            (b.mono inter_subset_left)
          have h : w.1.2 = τ 1 := frontier_le_subset_eq (continuous_snd.comp continuous_fst)
            continuous_const hw.2
          have d : (D₄.family w.1.1 0).toFun = (F₂ (τ 1)).toFun := by
            rw [D₄.ends _ 0 (Or.inl rfl), F₃0]
          rw [h, θ1, d]
        zero := fun t => by
          split_ifs with h
          · rfl
          · rw [D₄.zero]
            change (F₂ (χ (θ t))).toFun = _
            rw [χθ t (le_of_lt (not_le.1 h))]
        one := fun t => by
          simp only [hG]
          split_ifs with h
          · rfl
          · exact D₄.one _
        outside := fun a t x v hx => by
          split_ifs with h
          · rfl
          · rw [D₄.outside a (θ t) x v hx]
            change (F₂ (χ (θ t))).toFun (x, v) = _
            rw [χθ t (le_of_lt (not_le.1 h))]
        ends := fun a t ht => by
          split_ifs with h
          · rfl
          have e : t = 1 := ht.resolve_left fun c => h (c ▸ s01'.le)
          subst e
          rw [θo, D₄.ends a 1 (Or.inr rfl)]
          change (F₂ (χ 1)).toFun = _
          rw [χ1] }
    set near : Set 𝔽 := N₂ ∩ near₄ with hnear
    have nearo : IsOpen near := N₂o.inter near₄o
    set rim : Set 𝔽 := B' ∩ (rim₄ ∪ S₄ᶜ) with hrim'
    have rimo : IsOpen rim := B'o.inter (rim₄o.union S₄c.isClosed.isOpen_compl)
    have Grim : ∀ t, ∀ x ∈ rim, ∀ v, (G t).toFun (x, v) = (F t).toFun (x, v) := by
      intro t x hx v
      simp only [hG]
      split_ifs with h
      · exact F₂B t x hx.1 v
      have e : χ (θ t) = t := χθ t (le_of_lt (not_le.1 h))
      have a : (F₄ (θ t)).toFun (x, v) = (F₃ (θ t)).toFun (x, v) := by
        rcases hx.2 with h' | h'
        · exact F₄r _ x h' v
        · rw [← D₄.one]
          exact D₄.outside 1 _ x v h'
      rw [a]
      change (F₂ (χ (θ t))).toFun (x, v) = _
      rw [e]
      exact F₂B t x hx.1 v
    set g₂ : I → 𝔽 → M := γ' with hg₂
    set g₄ : I → 𝔽 → M := fun t => fieldBase (F₄ (θ t)) with hg₄
    have g₄f : IsImmersionFamilyOn n g₄ near :=
      (F₄h.isImmersionFamilyOn.reindex θc).mono_open nearo inter_subset_right
    have g₂f : IsImmersionFamilyOn n g₂ near :=
      hγ'f.mono_open nearo (inter_subset_left.trans N₂W)
    have g24 : EqOn (g₂ (τ 1)) (g₄ (τ 1)) near := by
      intro x hx
      change γ' (τ 1) x = (((F₄ (θ (τ 1))).toFun (x, 0))).proj
      rw [θ1, F₄0]
      exact (congrArg Bundle.TotalSpace.proj (F₂γ (τ 1) ⟨s01'.le, le_rfl⟩
        (show (x, (0 : 𝔽)) ∈ N₂ ×ˢ univ from ⟨hx.1, mem_univ _⟩))).symm
    have Gbase : ∀ t, EqOn (fieldBase (G t)) (if t ≤ τ 1 then g₂ t else g₄ t) near := by
      intro t x hx
      simp only [hG]
      split_ifs with h
      · exact congrArg Bundle.TotalSpace.proj (F₂γ t ⟨t.2.1, h⟩
          (show (x, (0 : 𝔽)) ∈ N₂ ×ˢ univ from ⟨hx.1, mem_univ _⟩))
      · rfl
    have Gh : HolonomicFamily G near := by
      refine ⟨(g₂f.timeSplit g₄f nearo (τ 1) g24).congr_on nearo Gbase, fun t => ?_⟩
      rintro ⟨x, v⟩ ⟨hx, -⟩
      rw [derivativeField_congr_open nearo (Gbase t) ⟨hx, mem_univ _⟩]
      simp only [hG]
      split_ifs with h
      · exact F₂γ t ⟨t.2.1, h⟩ ⟨hx.1, mem_univ _⟩
      · exact F₄h.eqOn (θ t) ⟨hx.2, mem_univ _⟩
    refine ⟨G, near, rim, S₂ ∪ S₄, nonempty_familyDeformation_trans D₂ D₅, S₂c.union S₄c,
      disjoint_union_left.2 ⟨Set.disjoint_left.2 fun x hx hE' => S₂d.le_bot ⟨hx, Or.inl hE'⟩,
        S₄d⟩, nearo, subset_inter cN₂ cnear₄, inter_subset_right.trans near₄U, rimo,
      fun x hx => (B'A hx.1).1, Gh, Grim, fun v hv hS => ?_, fun t x hx => ?_⟩
    · rcases em (Θ v ∈ S₄) with h4 | h4
      · have a := out₄ v hv h4
        exact ⟨rim₄B a, Or.inl a⟩
      · have h2 : Θ v ∈ S₂ := hS.resolve_right h4
        have w := S₂W h2
        exact ⟨⟨hout v hv (W'W w), w⟩, Or.inr h4⟩
    · have lo : (t : ℝ) ≤ t₁ → t ∈ Icc (τ 0) (τ (0 + 1)) := fun h => ⟨h0 ▸ t.2.1, h⟩
      simp only [hG]
      split_ifs with h
      · have mT : t ∈ Icc (0 : I) (τ 1) := ⟨t.2.1, h⟩
        rcases F₂a t mT x hx with e | ⟨xW, e⟩
        · exact Or.inl e
        refine Or.inr ⟨0, Nat.zero_le _, lo h, ?_⟩
        obtain ⟨z₁, h₁⟩ := F0c t mT x xW
        obtain ⟨z₂, h₂⟩ := γ'c t x xW
        set d : ℝ := max ‖z₁‖ ‖z₂‖ + 1 with hd
        have a : fieldBase (F t) x ∈ (c 0).toFun '' ball 0 d :=
          ⟨z₁, mem_ball_zero_iff.2 (by linarith [le_max_left ‖z₁‖ ‖z₂‖]), h₁⟩
        have b : γ' t x ∈ (c 0).toFun '' ball 0 d :=
          ⟨z₂, mem_ball_zero_iff.2 (by linarith [le_max_right ‖z₁‖ ‖z₂‖]), h₂⟩
        exact image_subset_range _ _ (e d a b)
      have h' : t₁ < (t : ℝ) := not_le.1 h
      have et : χ (θ t) = t := χθ t h'.le
      rcases F₄b (θ t) x hx with e | ⟨j, hj, hs, hm4⟩
      swap
      · refine Or.inr ⟨j + 1, by omega, ?_, hm4⟩
        have a := mem' j hj (θ t) hs
        rwa [et] at a
      have e' : fieldBase (F₄ (θ t)) x = fieldBase (F₂ t) x := by
        rw [e]
        change fieldBase (F₂ (χ (θ t))) x = _
        rw [et]
      rw [e']
      rcases le_or_gt σ₂ t with h2 | h2
      · exact Or.inl (base_eq _ _ x fun v => by rw [F₂hi _ h2])
      by_cases xS : x ∈ S₂
      swap
      · exact Or.inl (base_eq _ _ x fun v => out₂ t x xS v)
      have xW := S₂W xS
      have mT : t ∈ Icc (τ 1) σ₂ := ⟨le_of_lt h', le_of_lt h2⟩
      have t2 : t ∈ Icc (τ 1) (τ (1 + 1)) := ⟨le_of_lt h', (h2.trans_le q2.le).le⟩
      refine Or.inr ⟨1, by omega, t2, ?_⟩
      rcases F₂b t mT x hx with ⟨s', hs', e2⟩ | ⟨-, e2⟩
      · rw [e2]
        exact (hZ₁ s' ⟨hs'.1, hs'.2⟩ x xW.1.2).2
      · have a : fieldBase (F (τ 1)) x ∈ (c 0).toFun '' ball 0 r := (hZ₂ (τ 1) rfl x xW.2).2
        have b : γ' (τ 1) x ∈ (c 0).toFun '' ball 0 r := by
          have d : ψ (τ 1) = 1 := Subtype.ext (by
            rw [ψv _ le_rfl, Set.Icc.coe_one]
            exact div_self p1.ne')
          have f := hγc (ψ (τ 1)) x (W'W xW)
          change γ (ψ (τ 1)) x ∈ _
          rw [d, ρ1] at f
          rw [d]
          exact f
        exact image_subset_range _ _ (c01 (e2 r a b))

end Novikov.WallSurgery
