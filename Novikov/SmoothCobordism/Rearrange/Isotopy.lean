module

public import Novikov.SmoothCobordism.Rearrange.Local
public import Novikov.SmoothCobordism.Trajectory
public import Novikov.SmoothCobordism.Slide.IsotopyDiffeomorph
import Novikov.SmoothCobordism.Level.Sphere
import Novikov.SmoothCobordism.Uniqueness
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

open Rearrange

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem contMDiff_isotopy_inverse {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) M] [IsManifold (manifoldModel (k + 1)) ∞ M]
    (F : Isotopy M M)
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) M)
      (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) M)) :
    ContMDiff ((𝓡∂ 1).prod (manifoldModel (k + 1))) ((𝓡∂ 1).prod (manifoldModel (k + 1))) ∞
        F.toHomeomorph ∧
      ContMDiff ((𝓡∂ 1).prod (manifoldModel (k + 1))) ((𝓡∂ 1).prod (manifoldModel (k + 1))) ∞
        F.toHomeomorph.symm := by
  set I := manifoldModel (k + 1)
  change (DiffStructure.interval.prod (DiffStructure.ofChartedSpace I M)).IsImbedding
    (DiffStructure.interval.prod (DiffStructure.ofChartedSpace I M)) F.toHomeomorph at hF
  rw [Isotopy.interval_prod_ofChartedSpace] at hF
  obtain ⟨hf, h⟩ := hF
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun z => (hM.false z.2).elim, fun z => (hM.false z.2).elim⟩
  constructor
  · have h₁ := DiffStructure.smoothOn_comap (DiffStructure.ofChartedSpace ((𝓡∂ 1).prod I)
      (unitInterval × M)) hf
    rw [h] at h₁
    exact Slide.contMDiff_of_smoothOn_ofChartedSpace h₁
  · have h₂ := DiffStructure.smoothOn_invFun_comap (DiffStructure.ofChartedSpace ((𝓡∂ 1).prod I)
      (unitInterval × M)) hf
    rw [h] at h₂
    have hr : range F.toHomeomorph = univ := F.toHomeomorph.surjective.range_eq
    have hi : invFun F.toHomeomorph = F.toHomeomorph.symm := funext fun y => by
      apply F.toHomeomorph.injective
      rw [F.toHomeomorph.apply_symm_apply]
      exact invFun_eq (F.toHomeomorph.surjective y)
    rw [hr, hi] at h₂
    exact Slide.contMDiff_of_smoothOn_ofChartedSpace h₂

theorem exists_field_of_family_trace (ξ : f.GradientLikeField) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc a b)
    (H G : ℝ → c.total → c.total)
    (hHs : ∀ (π : c.total → c.total) (O : Set c.total), IsOpen O →
      ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ π O →
      (∀ x ∈ O, f (π x) = a) →
      ContMDiffOn (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
        (fun z => H z.1 (π z.2)) (univ ×ˢ O))
    (hGs : ∀ (π : c.total → c.total) (O : Set c.total), IsOpen O →
      ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ π O →
      (∀ x ∈ O, f (π x) = a) →
      ContMDiffOn (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
        (fun z => G z.1 (π z.2)) (univ ×ˢ O))
    (hHv : ∀ t z, f z = a → f (H t z) = a) (hGv : ∀ t z, f z = a → f (G t z) = a)
    (hHG : ∀ t z, f z = a → H t (G t z) = z) (hGH : ∀ t z, f z = a → G t (H t z) = z)
    (h0 : ∀ z, f z = a → H 0 z = z ∧ G 0 z = z)
    (hside : ∀ x ∈ range c.side, f x = a → ∀ᶠ z in 𝓝 x, f z = a → ∀ t, H t z = z ∧ G t z = z) :
    ∃ η : f.GradientLikeField, EqOn (fun x => (η.toFun x :
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun x => ξ.toFun x) (f ⁻¹' Ioo a b)ᶜ ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      (∀ p ∈ f.criticalPoints, ∀ y, f y = a →
        (y ∈ η.leftHandSet p ↔ G 1 y ∈ ξ.leftHandSet p)) ∧
      (∀ p ∈ f.criticalPoints, ∀ y, f y = a → (y ∈ η.rightHandSet p ↔ y ∈ ξ.rightHandSet p)) ∧
      ∃ ν : ℝ → ℝ, Continuous ν ∧ ν 0 = 0 ∧ ν (b - a) = 1 ∧ ∀ y, f y = a → ∀ s ∈ Icc 0 (b - a),
        ∃ t₁ t₂ : ℝ, flow η t₁ y = flow ξ t₂ (G (ν s) y) ∧ f (flow η t₁ y) = a + s := by
  classical
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  have hfc : Continuous f := f.contMDiff.continuous
  have margin : ∀ a b : ℝ, 0 < a → a < b → b < 1 → (∀ p ∈ f.criticalPoints, f p ∉ Icc a b) →
      ∃ a' b', 0 < a' ∧ a' < a ∧ b < b' ∧ b' < 1 ∧ ∀ p ∈ f.criticalPoints, f p ∉ Icc a' b' := by
    intro a b ha hab hb hreg
    have h₁ : ∀ᶠ s in 𝓝[<] a, 0 < s ∧ ∀ p ∈ f.criticalPoints, f p < a → f p < s := by
      refine Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds ha)) ?_
      refine (eventually_all_finite hfin).mpr fun p _ => ?_
      by_cases h : f p < a
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs _ using hs
      · exact Eventually.of_forall fun _ h' => (h h').elim
    have h₂ : ∀ᶠ s in 𝓝[>] b, s < 1 ∧ ∀ p ∈ f.criticalPoints, b < f p → s < f p := by
      refine Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds hb)) ?_
      refine (eventually_all_finite hfin).mpr fun p _ => ?_
      by_cases h : b < f p
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with s hs _ using hs
      · exact Eventually.of_forall fun _ h' => (h h').elim
    obtain ⟨a', ⟨a₁, a₂⟩, a₃⟩ := (h₁.and self_mem_nhdsWithin).exists
    obtain ⟨b', ⟨b₁, b₂⟩, b₃⟩ := (h₂.and self_mem_nhdsWithin).exists
    change a' < a at a₃
    change b < b' at b₃
    refine ⟨a', b', a₁, a₃, b₃, b₁, fun p hp h => ?_⟩
    rcases lt_or_ge (f p) a with h' | h'
    · exact absurd (a₂ p hp h') (not_lt.mpr h.1)
    rcases le_or_gt (f p) b with h'' | h''
    · exact hreg p hp ⟨h', h''⟩
    · exact absurd (b₂ p hp h'') (not_lt.mpr h.2)
  obtain ⟨a₁, b₁, ha₁, haa₁, hbb₁, hb₁, hreg₁⟩ := margin a b ha hab hb hreg
  obtain ⟨a₂, b₂, ha₂, haa₂, hbb₂, hb₂, hreg₂⟩ :=
    margin a₁ b₁ ha₁ (haa₁.trans (hab.trans hbb₁)) hb₁ hreg₁
  obtain ⟨κ, hκs, hκ1, hκ0, hκ01⟩ : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t ∈ Icc a₁ b₁, κ t = 1) ∧
      (∀ t ∉ Icc a₂ b₂, ∀ᶠ s in 𝓝 t, κ s = 0) ∧ ∀ t, κ t ∈ Icc (0 : ℝ) 1 := by
    have hsub : Icc a₁ b₁ ⊆ Ioo a₂ b₂ := fun t ht =>
      ⟨haa₂.trans_le ht.1, ht.2.trans_lt hbb₂⟩
    have hd : Disjoint ((Ioo a₂ b₂)ᶜ) (Icc a₁ b₁) :=
      disjoint_left.mpr fun t ht ht' => ht (hsub ht')
    obtain ⟨κ, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ)
      (n := (⊤ : ℕ∞)) isOpen_Ioo.isClosed_compl isClosed_Icc hd
    refine ⟨κ, κ.contMDiff.contDiff, fun t ht => ?_, fun t ht => ?_, h01⟩
    · exact (h1.filter_mono (nhds_le_nhdsSet ht)).self_of_nhds
    · have h : t ∈ (Ioo a₂ b₂)ᶜ := fun h => ht (Ioo_subset_Icc_self h)
      exact h0.filter_mono (nhds_le_nhdsSet h)
  set I := cobordismModel (k + 1) with hI
  have hrate : ∀ x, f x ∈ Icc a₂ b₂ → 0 < rate ξ x := fun x hx =>
    rate_pos ξ fun hc => hreg₂ x hc hx
  set h : c.total → ℝ := fun x => κ (f x) / rate ξ x with hh
  have hhs : ContMDiff I 𝓘(ℝ) ∞ h := by
    intro x
    by_cases hx : f x ∈ Icc a₂ b₂
    · have h₁ : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => κ (f y)) x :=
        (hκs.contMDiff _).comp x (f.contMDiff x)
      have h₂ := contMDiff_rate ξ x
      have h₃ : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => w.1 / w.2) (κ (f x), rate ξ x) :=
        contDiffAt_fst.div contDiffAt_snd (hrate x hx).ne'
      exact h₃.contMDiffAt.comp x (h₁.prodMk_space h₂)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ y in 𝓝 x, κ (f y) = 0 := hfc.continuousAt.eventually (hκ0 _ hx)
      filter_upwards [this] with y hy
      rw [hh]
      change κ (f y) / rate ξ y = 0
      rw [hy, zero_div]
  have hh0 : ∀ x, f x = 0 ∨ f x = 1 → h x = 0 := by
    intro x hx
    have : f x ∉ Icc a₂ b₂ := by
      intro h'
      rcases hx with e | e
      · rw [e] at h'
        exact absurd h'.1 (not_le.mpr ha₂)
      · rw [e] at h'
        exact absurd h'.2 (not_le.mpr hb₂)
    change κ (f x) / rate ξ x = 0
    rw [(hκ0 _ this).self_of_nhds, zero_div]
  set w : Π x : c.total, TangentSpace I x := scaled ξ h with hw
  have hws : IsSmoothField w := isSmoothField_scaled ξ hhs
  have hwt : IsBoundaryTangent w := isBoundaryTangent_scaled ξ hh0
  obtain ⟨Ψ, hΨ, hΨ0, hΨg, hΨc⟩ := Rearrange.exists_flow hws hwt
  have hdf : ∀ z : c.total, (show ℝ from mfderiv I 𝓘(ℝ) f z (w z)) = κ (f z) := by
    intro z
    change (show ℝ from mfderiv I 𝓘(ℝ) f z (h z • ξ.toFun z)) = κ (f z)
    rw [map_smul]
    change h z * rate ξ z = κ (f z)
    by_cases hz : f z ∈ Icc a₂ b₂
    · exact div_mul_cancel₀ _ (hrate z hz).ne'
    · have : κ (f z) = 0 := (hκ0 _ hz).self_of_nhds
      rw [hh]
      change κ (f z) / rate ξ z * rate ξ z = κ (f z)
      rw [this, zero_div, zero_mul]
  have hΨd : ∀ x s, HasDerivAt (fun r => f (Ψ r x)) (κ (f (Ψ s x))) s := by
    intro x s
    have hfd : MDifferentiableAt I 𝓘(ℝ) f (Ψ s x) := (f.contMDiff _).mdifferentiableAt (by simp)
    have hc := hfd.hasMFDerivAt.comp s (hΨc x s)
    have hc' : HasFDerivAt (𝕜 := ℝ) (fun r : ℝ => (show ℝ from f (Ψ r x)))
        (show ℝ →L[ℝ] ℝ from (mfderiv I 𝓘(ℝ) f (Ψ s x)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (w (Ψ s x)))) s :=
      hasMFDerivAt_iff_hasFDerivAt.mp hc
    refine hc'.hasDerivAt.congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (Ψ s x) ((1 : ℝ) • w (Ψ s x))) = _
    rw [one_smul]
    exact hdf _
  have hvalue : ∀ x s, f x ∈ Icc a₁ b₁ → f x + s ∈ Icc a₁ b₁ → f (Ψ s x) = f x + s := by
    intro x s hx hs
    set g : ℝ → ℝ := fun r => f (Ψ r x) with hg
    have hg0 : g 0 = f x := by rw [hg]; change f (Ψ 0 x) = f x; rw [hΨ0]
    have hgm : Monotone g := monotone_of_hasDerivAt_nonneg (hΨd x) fun r => (hκ01 _).1
    set d : ℝ → ℝ := fun r => g r - r with hd
    have hdd : ∀ r, HasDerivAt d (κ (g r) - 1) r := fun r => (hΨd x r).sub (hasDerivAt_id r)
    have hdm : Antitone d := antitone_of_hasDerivAt_nonpos hdd fun r =>
      sub_nonpos.mpr (hκ01 _).2
    have hin : ∀ r ∈ uIcc 0 s, g r ∈ Icc a₁ b₁ := by
      intro r hr
      rcases le_total 0 s with h0s | h0s
      · rw [uIcc_of_le h0s] at hr
        have h₁ := hgm hr.1
        have h₂ : d r ≤ d 0 := hdm hr.1
        change g r - r ≤ g 0 - 0 at h₂
        refine ⟨hx.1.trans (hg0 ▸ h₁), ?_⟩
        have := hs.2
        linarith [hr.2]
      · rw [uIcc_of_ge h0s] at hr
        have h₁ := hgm hr.2
        have h₂ : d 0 ≤ d r := hdm hr.2
        change g 0 - 0 ≤ g r - r at h₂
        refine ⟨?_, (hg0 ▸ h₁).trans hx.2⟩
        have := hs.1
        linarith [hr.1]
    have hz : ∀ r ∈ uIcc 0 s, HasDerivWithinAt d 0 (uIcc 0 s) r := by
      intro r hr
      refine ((hdd r).congr_deriv ?_).hasDerivWithinAt
      rw [hκ1 _ (hin r hr), sub_self]
    have := (convex_uIcc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le hz
      (C := 0) (fun _ _ => by simp) left_mem_uIcc right_mem_uIcc
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    change g s - s = g 0 - 0 at this
    change g s = f x + s
    linarith
  have horbit₀ : ∀ x s, 0 ≤ s → f x ∈ Icc a₁ b₁ → f x + s ∈ Icc a₁ b₁ →
      ∃ σ, 0 ≤ σ ∧ Ψ s x = flow ξ σ x := by
    intro x s hs0 hx hs
    have hin : ∀ r ∈ Icc 0 s, f (Ψ r x) ∈ Icc a₁ b₁ ∧ f (Ψ r x) = f x + r := by
      intro r hr
      have hr' : f x + r ∈ Icc a₁ b₁ := ⟨hx.1.trans (le_add_of_nonneg_right hr.1),
        (add_le_add_right hr.2 _).trans hs.2⟩
      have e := hvalue x r hx hr'
      exact ⟨e ▸ hr', e⟩
    set cl : ℝ → ℝ := fun r => max 0 (min r s)
    have hcl : ∀ r, cl r ∈ Icc 0 s := fun r => ⟨le_max_left _ _, max_le hs0 (min_le_right _ _)⟩
    have hclid : ∀ r ∈ Icc 0 s, cl r = r := fun r hr => by
      change max 0 (min r s) = r
      rw [min_eq_left hr.2, max_eq_right hr.1]
    have hmem : ∀ r, f (Ψ (cl r) x) ∈ Icc a₂ b₂ ∧ f (Ψ (cl r) x) ∈ Ioo (0 : ℝ) 1 := by
      intro r
      have h₁ := (hin _ (hcl r)).1
      exact ⟨⟨haa₂.le.trans h₁.1, h₁.2.trans hbb₂.le⟩,
        ⟨ha₁.trans_le h₁.1, h₁.2.trans_lt hb₁⟩⟩
    set m : ℝ → ℝ := fun r => (rate ξ (Ψ (cl r) x) * speed (f (Ψ (cl r) x)))⁻¹ with hm
    have hΨx : Continuous fun r => Ψ r x :=
      hΨ.continuous.comp (continuous_id.prodMk continuous_const)
    have hmc : Continuous m := by
      have h₁ : Continuous fun r => Ψ (cl r) x :=
        hΨx.comp (continuous_const.max (continuous_id.min continuous_const))
      refine (((contMDiff_rate ξ).continuous.comp h₁).mul
        (continuous_speed.comp (hfc.comp h₁))).inv₀ fun r => ?_
      exact (mul_pos (hrate _ (hmem r).1) (speed_pos (hmem r).2)).ne'
    have hm0 : ∀ r, 0 ≤ m r := fun r =>
      inv_nonneg.mpr (mul_pos (hrate _ (hmem r).1) (speed_pos (hmem r).2)).le
    have hflow := flow_eq_of_isMIntegralCurveOn_smul ξ hmc (α := fun r => Ψ r x) hs0
      fun r hr => by
        have e : m r • field ξ (Ψ r x) = w (Ψ r x) := by
          have h₁ := (hin r hr).1
          have h₂ : f (Ψ r x) ∈ Ioo (0 : ℝ) 1 := ⟨ha₁.trans_le h₁.1, h₁.2.trans_lt hb₁⟩
          change (rate ξ (Ψ (cl r) x) * speed (f (Ψ (cl r) x)))⁻¹ •
            (speed (f (Ψ r x)) • ξ.toFun (Ψ r x)) =
            (κ (f (Ψ r x)) / rate ξ (Ψ r x)) • ξ.toFun (Ψ r x)
          rw [hclid r hr, hκ1 _ h₁, smul_smul, mul_inv, mul_assoc,
            inv_mul_cancel₀ (speed_pos h₂).ne', mul_one, one_div]
        rw [e]
        exact (hΨc x r).hasMFDerivWithinAt
    rw [hΨ0] at hflow
    exact ⟨_, intervalIntegral.integral_nonneg hs0 fun r _ => hm0 r, hflow⟩
  have horbit : ∀ x s, f x ∈ Icc a₁ b₁ → f x + s ∈ Icc a₁ b₁ → ∃ σ, Ψ s x = flow ξ σ x := by
    intro x s hx hs
    rcases le_total 0 s with h0s | h0s
    · obtain ⟨σ, -, e⟩ := horbit₀ x s h0s hx hs
      exact ⟨σ, e⟩
    have hv := hvalue x s hx hs
    have hb' : f (Ψ s x) + -s = f x := by rw [hv]; ring
    obtain ⟨σ, -, e⟩ := horbit₀ (Ψ s x) (-s) (neg_nonneg.mpr h0s) (hv ▸ hs) (hb'.symm ▸ hx)
    rw [hΨg, neg_add_cancel, hΨ0] at e
    refine ⟨-σ, ?_⟩
    conv_rhs => rw [e]
    rw [flow_neg_flow]
  have haI : a ∈ Icc a₁ b₁ := ⟨haa₁.le, hab.le.trans hbb₁.le⟩
  have hbI : b ∈ Icc a₁ b₁ := ⟨haa₁.le.trans hab.le, hbb₁.le⟩
  set O : Set c.total := f ⁻¹' Ioo a₁ b₁ with hO
  have hOo : IsOpen O := isOpen_Ioo.preimage hfc
  have hOI : ∀ x ∈ O, f x ∈ Icc a₁ b₁ := fun x hx => Ioo_subset_Icc_self hx
  set π : c.total → c.total := fun x => Ψ (a - f x) x with hπ
  have hπv : ∀ x ∈ O, f (π x) = a := by
    intro x hx
    change f (Ψ (a - f x) x) = a
    rw [hvalue x _ (hOI x hx) (by rwa [add_sub_cancel]), add_sub_cancel]
  have hπs : ContMDiff I I ∞ π := by
    have h₁ : ContMDiff I (𝓘(ℝ).prod I) ∞ fun x => (a - f x, x) :=
      ((contDiff_const.sub contDiff_id).contMDiff.comp f.contMDiff).prodMk contMDiff_id
    exact hΨ.comp h₁
  set d := (b - a) / 3 with hd
  have hd0 : 0 < d := div_pos (sub_pos.mpr hab) (by norm_num)
  set μ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a - d) / d) with hμ
  have hμs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ μ :=
    (Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const d)).contMDiff
  have hμ0 : ∀ t ≤ a + d, μ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd0.le)
  have hμ1 : ∀ t, a + 2 * d ≤ t → μ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd0).mpr (by linarith))
  set Θg : (ℝ → c.total → c.total) → c.total → c.total := fun K x =>
    Ψ (f x - a) (K (μ (f x)) (π x)) with hΘg
  have hΘs : ∀ K : ℝ → c.total → c.total,
      ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun z => K z.1 (π z.2)) (univ ×ˢ O) →
      ContMDiffOn I I ∞ (Θg K) O := by
    intro K hK
    have h₁ : ContMDiffOn I (𝓘(ℝ).prod I) ∞ (fun x => (μ (f x), x)) O :=
      (hμs.comp f.contMDiff).contMDiffOn.prodMk contMDiffOn_id
    have h₃ := hK.comp h₁ fun x hx => ⟨mem_univ _, hx⟩
    have h₄ : ContMDiffOn I (𝓘(ℝ).prod I) ∞ (fun x => (f x - a, K (μ (f x)) (π x))) O :=
      (((contDiff_id.sub contDiff_const).contMDiff.comp f.contMDiff).contMDiffOn).prodMk h₃
    exact hΨ.comp_contMDiffOn h₄
  have hHs' := hHs π O hOo hπs.contMDiffOn hπv
  have hGs' := hGs π O hOo hπs.contMDiffOn hπv
  set Θ := Θg G with hΘ
  set Θ' := Θg H with hΘ'
  have hΘv : ∀ K : ℝ → c.total → c.total, (∀ t z, f z = a → f (K t z) = a) →
      ∀ x ∈ O, f (Θg K x) = f x := by
    intro K hK x hx
    change f (Ψ (f x - a) (K (μ (f x)) (π x))) = f x
    have h₀ : f (K (μ (f x)) (π x)) = a := hK _ _ (hπv x hx)
    have h₁ : f (K (μ (f x)) (π x)) + (f x - a) = f x := by
      rw [h₀]
      ring
    rw [hvalue _ _ (by rw [h₀]; exact haI) (h₁.symm ▸ hOI x hx), h₁]
  have hΘO : ∀ K : ℝ → c.total → c.total, (∀ t z, f z = a → f (K t z) = a) →
      ∀ x ∈ O, Θg K x ∈ O := fun K hK x hx => by
    change f (Θg K x) ∈ Ioo a₁ b₁
    rw [hΘv K hK x hx]
    exact hx
  have hΘπ : ∀ K : ℝ → c.total → c.total, (∀ t z, f z = a → f (K t z) = a) →
      ∀ x ∈ O, π (Θg K x) = K (μ (f x)) (π x) := by
    intro K hK x hx
    change Ψ (a - f (Θg K x)) (Θg K x) = _
    rw [hΘv K hK x hx]
    change Ψ (a - f x) (Ψ (f x - a) _) = _
    rw [hΨg, show a - f x + (f x - a) = 0 by ring, hΨ0]
  have hback : ∀ x ∈ O, Ψ (f x - a) (π x) = x := by
    intro x _
    change Ψ (f x - a) (Ψ (a - f x) x) = x
    rw [hΨg, show f x - a + (a - f x) = 0 by ring, hΨ0]
  have hcomp : ∀ K K' : ℝ → c.total → c.total, (∀ t z, f z = a → f (K' t z) = a) →
      (∀ t z, f z = a → K t (K' t z) = z) → ∀ x ∈ O, Θg K (Θg K' x) = x := by
    intro K K' hK' hinv x hx
    change Ψ (f (Θg K' x) - a) (K (μ (f (Θg K' x))) (π (Θg K' x))) = x
    rw [hΘv K' hK' x hx, hΘπ K' hK' x hx, hinv _ _ (hπv x hx)]
    exact hback x hx
  have hΘΘ' : ∀ x ∈ O, Θ (Θ' x) = x := hcomp G H hHv hGH
  have hΘ'Θ : ∀ x ∈ O, Θ' (Θ x) = x := hcomp H G hGv hHG
  have hid : ∀ (K : ℝ → c.total → c.total), ∀ x ∈ O, (∀ t, K t (π x) = π x) → Θg K x = x := by
    intro K x hx h
    change Ψ (f x - a) (K (μ (f x)) (π x)) = x
    rw [h]
    exact hback x hx
  set P : Π x : c.total, TangentSpace I x := fun x =>
    rate ξ x • (show TangentSpace I x from
      (show cobordismSpace (k + 1) from mfderiv I I Θ (Θ' x) (w (Θ' x)))) with hP
  have hΘat : ∀ x ∈ O, MDifferentiableAt I I Θ x := fun x hx =>
    ((hΘs G hGs').contMDiffAt (hOo.mem_nhds hx)).mdifferentiableAt (by simp)
  have hwξ : ∀ x ∈ O, rate ξ x • w x = ξ.toFun x := by
    intro x hx
    have h₁ : f x ∈ Icc a₂ b₂ := ⟨haa₂.le.trans hx.1.le, hx.2.le.trans hbb₂.le⟩
    change rate ξ x • ((κ (f x) / rate ξ x) • ξ.toFun x) = ξ.toFun x
    rw [hκ1 _ (hOI x hx), smul_smul, mul_one_div, div_self (hrate x h₁).ne', one_smul]
  have hPξ : ∀ x ∈ O, (mfderiv I I Θ (Θ' x) (w (Θ' x)) : cobordismSpace (k + 1)) = w x →
      P x = ξ.toFun x := by
    intro x hx e
    refine Eq.trans ?_ (hwξ x hx)
    exact congrArg (fun v : cobordismSpace (k + 1) => rate ξ x • v) e
  have hlow : ∀ x ∈ O, f x < a + d → P x = ξ.toFun x := by
    intro x hx hxa
    refine hPξ x hx ?_
    have hev : ∀ᶠ y in 𝓝 x, y ∈ O ∧ f y < a + d :=
      Eventually.and (hOo.mem_nhds hx) (hfc.continuousAt.eventually_lt_const hxa)
    have h₁ : Θ =ᶠ[𝓝 x] id := by
      filter_upwards [hev] with y hy
      change Ψ (f y - a) (G (μ (f y)) (π y)) = y
      rw [hμ0 _ hy.2.le, (h0 _ (hπv y hy.1)).2]
      exact hback y hy.1
    have h₂ : Θ' x = x := by
      change Ψ (f x - a) (H (μ (f x)) (π x)) = x
      rw [hμ0 _ hxa.le, (h0 _ (hπv x hx)).1]
      exact hback x hx
    rw [h₂, h₁.mfderiv_eq, mfderiv_id]
    rfl
  have hhigh : ∀ x ∈ O, a + 2 * d < f x → P x = ξ.toFun x := by
    intro x hx hxa
    refine hPξ x hx ?_
    set z := Θ' x with hz
    have hzO : z ∈ O := hΘO H hHv x hx
    have hzv : f z = f x := hΘv H hHv x hx
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), Θ (Ψ s z) = Ψ s (Θ z) := by
      have hc : Continuous fun s => Ψ s z :=
        hΨ.continuous.comp (continuous_id.prodMk continuous_const)
      have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), Ψ s z ∈ O := by
        refine hc.continuousAt.preimage_mem_nhds (hOo.mem_nhds ?_)
        rwa [hΨ0]
      have h₂ : ∀ᶠ s in 𝓝 (0 : ℝ), a + 2 * d < f z + s ∧ f z + s ∈ Icc a₁ b₁ := by
        have h₃ : ContinuousAt (fun s : ℝ => f z + s) 0 := (continuous_const.add continuous_id).continuousAt
        have h₄ : Ioo (max a₁ (a + 2 * d)) b₁ ∈ 𝓝 (f z + 0) := by
          rw [add_zero]
          exact Ioo_mem_nhds (max_lt hzO.1 (hzv.symm ▸ hxa)) hzO.2
        filter_upwards [h₃.preimage_mem_nhds h₄] with s hs
        exact ⟨(le_max_right _ _).trans_lt hs.1, (le_max_left _ _).trans hs.1.le, hs.2.le⟩
      filter_upwards [h₁, h₂] with s hsO hs
      have hsv : f (Ψ s z) = f z + s := hvalue z s (hOI z hzO) hs.2
      have hsπ : π (Ψ s z) = π z := by
        change Ψ (a - f (Ψ s z)) (Ψ s z) = Ψ (a - f z) z
        rw [hsv, hΨg]
        congr 1
        ring
      change Ψ (f (Ψ s z) - a) (G (μ (f (Ψ s z))) (π (Ψ s z))) =
        Ψ s (Ψ (f z - a) (G (μ (f z)) (π z)))
      rw [hsπ, hsv, hμ1 _ hs.1.le, hμ1 _ (hzv.symm ▸ hxa).le, hΨg]
      congr 1
      ring
    have hzd : MDifferentiableAt I I Θ (Ψ 0 z) := by
      rw [hΨ0]
      exact hΘat z hzO
    have h₁ := HasMFDerivAt.comp (0 : ℝ) (f := fun s => Ψ s z) hzd.hasMFDerivAt (hΨc z 0)
    have h₂ := (hΨc (Θ z) 0).congr_of_eventuallyEq (f₁ := Θ ∘ fun s => Ψ s z) hev
    have h₃ := DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) (1 : ℝ)
    change (show cobordismSpace (k + 1) from mfderiv I I Θ (Ψ 0 z) ((1 : ℝ) • w (Ψ 0 z))) =
      (1 : ℝ) • (show cobordismSpace (k + 1) from w (Ψ 0 (Θ z))) at h₃
    rw [one_smul, one_smul] at h₃
    have e₁ : Θ z = x := hΘΘ' x hx
    have key : ∀ y y' : c.total, y = z → y' = x →
        (show cobordismSpace (k + 1) from mfderiv I I Θ y (w y)) = w y' →
        (show cobordismSpace (k + 1) from mfderiv I I Θ z (w z)) = w x := by
      rintro y y' rfl rfl h
      exact h
    exact key _ _ (hΨ0 z) (by rw [hΨ0, e₁]) h₃
  set X : Π x : c.total, TangentSpace I x := fun x => if x ∈ O then P x else ξ.toFun x with hX
  have hXO : ∀ x ∈ O, X x = P x := fun x hx => ite_eq_left hx
  have hXout : ∀ x, f x ∉ Icc (a + d) (a + 2 * d) → X x = ξ.toFun x := by
    intro x hx
    change (ite (x ∈ O) (P x) (ξ.toFun x)) = ξ.toFun x
    split_ifs with hxO
    · rcases lt_or_ge (f x) (a + d) with h | h
      · exact hlow x hxO h
      · exact hhigh x hxO (not_le.mp fun h' => hx ⟨h, h'⟩)
    · rfl
  have hmidO : ∀ x, f x ∈ Icc (a + d) (a + 2 * d) → x ∈ O := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hXs : IsSmoothField X := by
    intro x
    by_cases hx : f x ∈ Icc (a + d) (a + 2 * d)
    swap
    · refine (ξ.contMDiff x).congr_of_eventuallyEq ?_
      have : ∀ᶠ y in 𝓝 x, f y ∉ Icc (a + d) (a + 2 * d) :=
        hfc.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds hx)
      filter_upwards [this] with y hy
      rw [hXout y hy]
    have hxO := hmidO x hx
    set T : TangentBundle I c.total → TangentBundle I c.total := tangentMapWithin I I Θ O with hT
    have hTs : ContMDiffOn I.tangent I.tangent ∞ T (Bundle.TotalSpace.proj ⁻¹' O) :=
      (hΘs G hGs').contMDiffOn_tangentMapWithin (m := ∞) (by exact_mod_cast le_rfl)
        hOo.uniqueMDiffOn
    have hsec : ContMDiffOn I I.tangent ∞
        (fun y => (⟨Θ' y, w (Θ' y)⟩ : TangentBundle I c.total)) O :=
      hws.comp_contMDiffOn (hΘs H hHs')
    have h₁ : ContMDiffOn I I.tangent ∞ (fun y => T ⟨Θ' y, w (Θ' y)⟩) O :=
      hTs.comp hsec fun y hy => hΘO H hHv y hy
    have h₂ : ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, show TangentSpace I y from
          (show cobordismSpace (k + 1) from mfderiv I I Θ (Θ' y) (w (Θ' y)))⟩ :
          TangentBundle I c.total)) O := by
      refine h₁.congr fun y hy => ?_
      have hy' : Θ' y ∈ O := hΘO H hHv y hy
      have e : T ⟨Θ' y, w (Θ' y)⟩ =
          ⟨Θ (Θ' y), mfderiv I I Θ (Θ' y) (w (Θ' y))⟩ := by
        change (⟨Θ (Θ' y), mfderivWithin I I Θ O (Θ' y) (w (Θ' y))⟩ : TangentBundle I c.total) = _
        rw [mfderivWithin_of_isOpen hOo hy']
      rw [e]
      have key : ∀ (z : c.total) (v : cobordismSpace (k + 1)), z = y →
          (⟨y, v⟩ : TangentBundle I c.total) = ⟨z, v⟩ := by
        rintro z v rfl
        rfl
      exact key _ _ (hΘΘ' y hy)
    have h₃ := ((contMDiff_rate ξ).contMDiffOn (s := O)).smul_section h₂
    refine (h₃.contMDiffAt (hOo.mem_nhds hxO)).congr_of_eventuallyEq ?_
    filter_upwards [hOo.mem_nhds hxO] with y hy
    rw [hXO y hy]
    rfl
  have hXf : ∀ x, (show ℝ from mfderiv I 𝓘(ℝ) f x (X x)) = rate ξ x := by
    intro x
    by_cases hxO : x ∈ O
    swap
    · rw [show X x = ξ.toFun x from ite_eq_right hxO]
      rfl
    rw [hXO x hxO]
    change (show ℝ from mfderiv I 𝓘(ℝ) f x (rate ξ x • (show TangentSpace I x from
      (show cobordismSpace (k + 1) from mfderiv I I Θ (Θ' x) (w (Θ' x)))))) = rate ξ x
    rw [map_smul]
    have hz : Θ' x ∈ O := hΘO H hHv x hxO
    have hfd : MDifferentiableAt I 𝓘(ℝ) f (Θ (Θ' x)) :=
      (f.contMDiff _).mdifferentiableAt (by simp)
    have h₁ := hfd.hasMFDerivAt.comp (Θ' x) (hΘat _ hz).hasMFDerivAt
    have h₂ : (f ∘ Θ) =ᶠ[𝓝 (Θ' x)] f := by
      filter_upwards [hOo.mem_nhds hz] with y hy using hΘv G hGv y hy
    have h₃ := h₁.congr_of_eventuallyEq h₂.symm
    have h₄ := DFunLike.congr_fun h₃.mfderiv (w (Θ' x))
    have h₅ : (show ℝ from mfderiv I 𝓘(ℝ) f (Θ (Θ' x))
        (mfderiv I I Θ (Θ' x) (w (Θ' x)))) = 1 := by
      refine h₄.symm.trans ((hdf _).trans (hκ1 _ (hOI _ hz)))
    have key : ∀ y : c.total, y = x →
        (show ℝ from mfderiv I 𝓘(ℝ) f y (show TangentSpace I y from
          (show cobordismSpace (k + 1) from mfderiv I I Θ (Θ' x) (w (Θ' x))))) = 1 →
        (show ℝ from mfderiv I 𝓘(ℝ) f x (show TangentSpace I x from
          (show cobordismSpace (k + 1) from mfderiv I I Θ (Θ' x) (w (Θ' x))))) = 1 := by
      rintro y rfl h
      exact h
    have h₆ := key _ (hΘΘ' x hxO) h₅
    exact (congrArg (fun t : ℝ => rate ξ x * t) h₆).trans (mul_one _)
  have hcritmid : ∀ p ∈ f.criticalPoints, f p ∉ Icc (a + d) (a + 2 * d) := by
    intro p hp h
    exact hreg p hp ⟨by linarith [h.1], by linarith [h.2]⟩
  have charts : ∀ p ∈ f.criticalPoints, ∀ C : f.CriticalChart ξ.toFun p,
      ∃ D : f.CriticalChart X p, D.index = C.index := by
    intro p hp C
    refine exists_chart_of_eqOn (g := f) C (O := f ⁻¹' (Icc (a + d) (a + 2 * d))ᶜ)
      (isClosed_Icc.isOpen_compl.preimage hfc) (hcritmid p hp) (a := 0)
      (fun x _ => (add_zero _).symm) fun x hx => hXout x hx
  let η : f.GradientLikeField :=
    { toFun := X
      contMDiff := hXs
      pos := fun x hx => (rate_pos ξ hx).trans_eq (hXf x).symm
      criticalChart := fun p hp => by
        obtain ⟨C⟩ := ξ.criticalChart p hp
        obtain ⟨D, -⟩ := charts p hp C
        exact ⟨D⟩
      side := fun y t => by
        obtain ⟨v, hv, hξv⟩ := ξ.side y t
        refine ⟨v, hv, Eq.trans ?_ hξv⟩
        set x := c.side (y, t) with hx
        by_cases hmid : f x ∈ Icc (a + d) (a + 2 * d)
        swap
        · exact hXout x hmid
        have hxO := hmidO x hmid
        have hside' : π x ∈ range c.side := by
          obtain ⟨σ, e⟩ := horbit x (a - f x) (hOI x hxO) (by rwa [add_sub_cancel])
          change Ψ (a - f x) x ∈ range c.side
          rw [e]
          exact flow_side ξ y t σ
        have hfix := hside (π x) hside' (hπv x hxO)
        have hev : ∀ᶠ z in 𝓝 x, z ∈ O ∧ ∀ t, H t (π z) = π z ∧ G t (π z) = π z := by
          have h₁ := hπs.continuous.continuousAt.eventually hfix
          filter_upwards [hOo.mem_nhds hxO, h₁] with z hzO hz
          exact ⟨hzO, hz (hπv z hzO)⟩
        have hΘid : Θ =ᶠ[𝓝 x] id := by
          filter_upwards [hev] with z hz
          exact hid G z hz.1 fun t => (hz.2 t).2
        have hΘ'x : Θ' x = x := hid H x hxO fun t => (hev.self_of_nhds.2 t).1
        rw [show X x = P x from hXO x hxO]
        refine hPξ x hxO ?_
        rw [hΘ'x, hΘid.mfderiv_eq, mfderiv_id]
        rfl }
  have hidx : ∀ p (hp : p ∈ f.criticalPoints), η.index p hp = ξ.index p hp := by
    intro p hp
    obtain ⟨C⟩ := ξ.criticalChart p hp
    obtain ⟨D, hD⟩ := charts p hp C
    rw [← CriticalChart.index_eq_index η D hp, hD, CriticalChart.index_eq_index ξ C hp]
  have hfield : ∀ x, X x = ξ.toFun x → field η x = field ξ x := fun x e => by
    change speed (f x) • X x = speed (f x) • ξ.toFun x
    rw [e]
  have hai : ∀ y, f y = a → f y ∈ Ioo (0 : ℝ) 1 := fun y hy => by
    rw [hy]
    exact ⟨ha, hab.trans hb⟩
  have hbelow : ∀ y, f y = a → ∀ t, 0 ≤ t → flow η (-t) y = flow ξ (-t) y := by
    intro y hy t ht
    have hc : IsMIntegralCurveOn (fun s => flow ξ (-s) y) (fun x => -field η x) (Ici 0) := by
      intro s (hs : 0 ≤ s)
      have h₁ := (isMIntegralCurve_flow ξ y).comp_mul (-1)
      have e : ((fun t => flow ξ t y) ∘ fun t => t * -1) = fun s => flow ξ (-s) y := by
        funext s
        simp
      rw [e] at h₁
      have h₂ := (h₁ s).hasMFDerivWithinAt (s := Ici 0)
      have hv : f (flow ξ (-s) y) ≤ a := by
        have := monotone_value_flow ξ y (neg_nonpos.mpr hs)
        simp only [flow_zero] at this
        rwa [hy] at this
      have e' : field η (flow ξ (-s) y) = field ξ (flow ξ (-s) y) :=
        hfield _ (hXout _ fun h => by linarith [h.1])
      refine h₂.congr_mfderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      change (1 : ℝ) • ((-1 : ℝ) • field ξ (flow ξ (-s) y)) =
        (1 : ℝ) • (-field η (flow ξ (-s) y))
      rw [e', neg_one_smul]
    have hc' : IsMIntegralCurve (fun s => flow η (-s) y) (fun x => -field η x) := by
      have h₁ := (isMIntegralCurve_flow η y).comp_mul (-1)
      have e : ((fun t => flow η t y) ∘ fun t => t * -1) = fun s => flow η (-s) y := by
        funext s
        simp
      have e' : ((-1 : ℝ) • field η) = fun x => -field η x :=
        funext fun x => neg_one_smul ℝ (field η x)
      rwa [e, e'] at h₁
    exact (eqOn_Ici_of_isMIntegralCurveOn (isSmoothField_neg (isSmoothField_field η))
      (hc'.isMIntegralCurveOn _) hc (by simp) ht)
  have habove : ∀ z, b ≤ f z → f z ∈ Ioo (0 : ℝ) 1 → ∀ t, 0 ≤ t → flow η t z = flow ξ t z := by
    intro z hz _ t ht
    have hc : IsMIntegralCurveOn (fun s => flow ξ s z) (field η) (Ici 0) := by
      intro s (hs : 0 ≤ s)
      have h₂ := (isMIntegralCurve_flow ξ z s).hasMFDerivWithinAt (s := Ici 0)
      have hv : b ≤ f (flow ξ s z) := by
        have := monotone_value_flow ξ z hs
        simp only [flow_zero] at this
        exact hz.trans this
      have e' : field η (flow ξ s z) = field ξ (flow ξ s z) :=
        hfield _ (hXout _ fun h => by linarith [h.2])
      rw [e']
      exact h₂
    exact eqOn_Ici_of_isMIntegralCurveOn (isSmoothField_field η)
      ((isMIntegralCurve_flow η z).isMIntegralCurveOn _) hc (by simp) ht
  have hleft : ∀ p ∈ f.criticalPoints, ∀ y, f y = a →
      (y ∈ η.leftHandSet p ↔ G 1 y ∈ ξ.leftHandSet p) := by
    intro p hp y hy
    set y₁ := G 1 y with hy₁
    have hy₁v : f y₁ = a := hGv 1 y hy
    set z := Ψ (b - a) y₁ with hz
    have hzv : f z = b := by
      rw [hz, hvalue _ _ (by rw [hy₁v]; exact haI) (by rw [hy₁v, add_sub_cancel]; exact hbI),
        hy₁v, add_sub_cancel]
    have hyc : ∀ s ∈ Icc 0 (b - a), Ψ s y ∈ O ∧ f (Ψ s y) = a + s := by
      intro s hs
      have h₁ : a + s ∈ Ioo a₁ b₁ := ⟨haa₁.trans_le (le_add_of_nonneg_right hs.1),
        by linarith [hs.2]⟩
      have h₂ : f (Ψ s y) = a + s := by
        rw [hvalue _ _ (by rw [hy]; exact haI) (by rw [hy]; exact Ioo_subset_Icc_self h₁), hy]
      exact ⟨by change f _ ∈ Ioo a₁ b₁; rw [h₂]; exact h₁, h₂⟩
    set α : ℝ → c.total := fun s => Θ (Ψ s y) with hα
    set cl : ℝ → ℝ := fun s => max 0 (min s (b - a))
    have hba : (0 : ℝ) ≤ b - a := (sub_pos.mpr hab).le
    have hcl : ∀ s, cl s ∈ Icc 0 (b - a) := fun s =>
      ⟨le_max_left _ _, max_le hba (min_le_right _ _)⟩
    have hclid : ∀ s ∈ Icc 0 (b - a), cl s = s := fun s hs => by
      change max 0 (min s (b - a)) = s
      rw [min_eq_left hs.2, max_eq_right hs.1]
    have hαv : ∀ s ∈ Icc 0 (b - a), f (α s) = a + s := fun s hs => by
      change f (Θ (Ψ s y)) = a + s
      rw [hΘv G hGv _ (hyc s hs).1, (hyc s hs).2]
    have hαi : ∀ s, f (α (cl s)) ∈ Ioo (0 : ℝ) 1 ∧ 0 < rate ξ (α (cl s)) := by
      intro s
      have h₁ := hαv _ (hcl s)
      have h₂ := hcl s
      refine ⟨by rw [h₁]; exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩,
        hrate _ (by rw [h₁]; exact ⟨by linarith [h₂.1], by linarith [h₂.2]⟩)⟩
    set m : ℝ → ℝ := fun s => (rate ξ (α (cl s)) * speed (f (α (cl s))))⁻¹ with hm
    have hαc : ContinuousOn α (Icc 0 (b - a)) := by
      refine (hΘs G hGs').continuousOn.comp (hΨ.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn fun s hs => (hyc s hs).1
    have hmc : Continuous m := by
      have h₁ : Continuous fun s => α (cl s) :=
        hαc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hcl
      refine (((contMDiff_rate ξ).continuous.comp h₁).mul
        (continuous_speed.comp (hfc.comp h₁))).inv₀ fun s => ?_
      exact (mul_pos (hαi s).2 (speed_pos (hαi s).1)).ne'
    have hm0 : ∀ s, 0 ≤ m s := fun s =>
      inv_nonneg.mpr (mul_pos (hαi s).2 (speed_pos (hαi s).1)).le
    have hflow := flow_eq_of_isMIntegralCurveOn_smul η hmc (α := α) hba fun s hs => by
      have hsO := (hyc s hs).1
      have hαO : α s ∈ O := hΘO G hGv _ hsO
      have hΘ'α : Θ' (α s) = Ψ s y := hΘ'Θ _ hsO
      have h₁ := HasMFDerivAt.comp s (f := fun s => Ψ s y)
        (hΘat _ hsO).hasMFDerivAt (hΨc y s)
      refine (h₁.congr_mfderiv ?_).hasMFDerivWithinAt
      refine ContinuousLinearMap.ext_ring ?_
      change (show cobordismSpace (k + 1) from
        mfderiv I I Θ (Ψ s y) ((1 : ℝ) • w (Ψ s y))) =
        (1 : ℝ) • (m s • (speed (f (α s)) • (show cobordismSpace (k + 1) from X (α s))))
      rw [one_smul, one_smul, hXO _ hαO]
      have h₂ : (show cobordismSpace (k + 1) from P (α s)) =
          rate ξ (α s) • (show cobordismSpace (k + 1) from
            mfderiv I I Θ (Ψ s y) (w (Ψ s y))) := by
        have key : ∀ z : c.total, z = Ψ s y →
            (show cobordismSpace (k + 1) from mfderiv I I Θ z (w z)) =
            (show cobordismSpace (k + 1) from
              mfderiv I I Θ (Ψ s y) (w (Ψ s y))) := by
          rintro z rfl
          rfl
        exact congrArg (fun v : cobordismSpace (k + 1) => rate ξ (α s) • v) (key _ hΘ'α)
      have h₃ := hαi s
      rw [hclid s hs] at h₃
      rw [h₂, smul_smul, smul_smul]
      have h₄ : m s * speed (f (α s)) * rate ξ (α s) = 1 := by
        change (rate ξ (α (cl s)) * speed (f (α (cl s))))⁻¹ * speed (f (α s)) * rate ξ (α s) = 1
        rw [hclid s hs, mul_assoc, mul_comm (speed (f (α s))),
          inv_mul_cancel₀ (mul_pos h₃.2 (speed_pos h₃.1)).ne']
      rw [h₄, one_smul]
    have hπy : π y = y := by
      change Ψ (a - f y) y = y
      rw [hy, sub_self, hΨ0]
    have hα0 : α 0 = y := by
      change Θ (Ψ 0 y) = y
      rw [hΨ0]
      change Ψ (f y - a) (G (μ (f y)) (π y)) = y
      rw [hπy, hy, sub_self, hΨ0, hμ0 a (le_add_of_nonneg_right hd0.le), (h0 _ hy).2]
    have hα1 : α (b - a) = z := by
      change Ψ (f (Ψ (b - a) y) - a) (G (μ (f (Ψ (b - a) y))) (π (Ψ (b - a) y))) = z
      have e₁ : f (Ψ (b - a) y) = b := by
        rw [(hyc (b - a) ⟨hba, le_rfl⟩).2, add_sub_cancel]
      have e₂ : π (Ψ (b - a) y) = y := by
        change Ψ (a - f (Ψ (b - a) y)) (Ψ (b - a) y) = y
        rw [e₁, hΨg, show a - b + (b - a) = 0 by ring, hΨ0]
      rw [e₂, e₁, hμ1 b (by linarith)]
    rw [hα0, hα1] at hflow
    obtain ⟨σ', hσ'⟩ : ∃ σ, z = flow ξ σ y₁ :=
      horbit _ _ (by rw [hy₁v]; exact haI) (by rw [hy₁v, add_sub_cancel]; exact hbI)
    have hzi : f z ∈ Ioo (0 : ℝ) 1 := by
      rw [hzv]
      exact ⟨ha.trans hab, hb⟩
    rw [mem_leftHandSet_iff η (hai y hy) hp, mem_leftHandSet_iff ξ (hai _ hy₁v) hp]
    have shift : ∀ (ζ : f.GradientLikeField) (u : c.total) (s : ℝ),
        Tendsto (fun t => flow ζ t (flow ζ s u)) atTop (𝓝 p) ↔
          Tendsto (fun t => flow ζ t u) atTop (𝓝 p) := by
      intro ζ u s
      refine ⟨fun h => ?_, fun h => tendsto_atTop_flow h s⟩
      have := tendsto_atTop_flow h (-s)
      rwa [flow_neg_flow] at this
    rw [← shift η y (∫ s in (0 : ℝ)..b - a, m s), ← hflow, ← shift ξ y₁ σ',
      ← hσ']
    refine tendsto_congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact habove z hzv.ge hzi t ht
  have htrace : ∃ ν : ℝ → ℝ, Continuous ν ∧ ν 0 = 0 ∧ ν (b - a) = 1 ∧
      ∀ y, f y = a → ∀ s ∈ Icc 0 (b - a),
        ∃ t₁ t₂ : ℝ, flow η t₁ y = flow ξ t₂ (G (ν s) y) ∧ f (flow η t₁ y) = a + s := by
    refine ⟨fun s => μ (a + s), hμs.contDiff.continuous.comp (continuous_const.add continuous_id),
      ?_, ?_, fun y hy s₁ hs₁ => ?_⟩
    · change μ (a + 0) = 0
      rw [add_zero, hμ0 a (le_add_of_nonneg_right hd0.le)]
    · change μ (a + (b - a)) = 1
      rw [add_sub_cancel, hμ1 b (by linarith)]
    have haa : a + s₁ ∈ Icc a₁ b₁ :=
      ⟨haa₁.le.trans (le_add_of_nonneg_right hs₁.1), by linarith [hs₁.2]⟩
    have hyc : ∀ s ∈ Icc 0 s₁, Ψ s y ∈ O ∧ f (Ψ s y) = a + s := by
      intro s hs
      have h₁ : a + s ∈ Ioo a₁ b₁ := ⟨haa₁.trans_le (le_add_of_nonneg_right hs.1),
        by linarith [hs.2, hs₁.2]⟩
      have h₂ : f (Ψ s y) = a + s := by
        rw [hvalue _ _ (by rw [hy]; exact haI) (by rw [hy]; exact Ioo_subset_Icc_self h₁), hy]
      exact ⟨by change f _ ∈ Ioo a₁ b₁; rw [h₂]; exact h₁, h₂⟩
    set α : ℝ → c.total := fun s => Θ (Ψ s y) with hα
    set cl : ℝ → ℝ := fun s => max 0 (min s s₁)
    have hcl : ∀ s, cl s ∈ Icc 0 s₁ := fun s => ⟨le_max_left _ _, max_le hs₁.1 (min_le_right _ _)⟩
    have hclid : ∀ s ∈ Icc 0 s₁, cl s = s := fun s hs => by
      change max 0 (min s s₁) = s
      rw [min_eq_left hs.2, max_eq_right hs.1]
    have hαv : ∀ s ∈ Icc 0 s₁, f (α s) = a + s := fun s hs => by
      change f (Θ (Ψ s y)) = a + s
      rw [hΘv G hGv _ (hyc s hs).1, (hyc s hs).2]
    have hαi : ∀ s, f (α (cl s)) ∈ Ioo (0 : ℝ) 1 ∧ 0 < rate ξ (α (cl s)) := by
      intro s
      have h₁ := hαv _ (hcl s)
      have h₂ := hcl s
      refine ⟨by rw [h₁]; exact ⟨by linarith [h₂.1], by linarith [h₂.2, hs₁.2]⟩,
        hrate _ (by rw [h₁]; exact ⟨by linarith [h₂.1], by linarith [h₂.2, hs₁.2]⟩)⟩
    set m : ℝ → ℝ := fun s => (rate ξ (α (cl s)) * speed (f (α (cl s))))⁻¹ with hm
    have hαc : ContinuousOn α (Icc 0 s₁) := by
      refine (hΘs G hGs').continuousOn.comp (hΨ.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn fun s hs => (hyc s hs).1
    have hmc : Continuous m := by
      have h₁ : Continuous fun s => α (cl s) :=
        hαc.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hcl
      refine (((contMDiff_rate ξ).continuous.comp h₁).mul
        (continuous_speed.comp (hfc.comp h₁))).inv₀ fun s => ?_
      exact (mul_pos (hαi s).2 (speed_pos (hαi s).1)).ne'
    have hflow := flow_eq_of_isMIntegralCurveOn_smul η hmc (α := α) hs₁.1 fun s hs => by
      have hsO := (hyc s hs).1
      have hαO : α s ∈ O := hΘO G hGv _ hsO
      have hΘ'α : Θ' (α s) = Ψ s y := hΘ'Θ _ hsO
      have h₁ := HasMFDerivAt.comp s (f := fun s => Ψ s y)
        (hΘat _ hsO).hasMFDerivAt (hΨc y s)
      refine (h₁.congr_mfderiv ?_).hasMFDerivWithinAt
      refine ContinuousLinearMap.ext_ring ?_
      change (show cobordismSpace (k + 1) from
        mfderiv I I Θ (Ψ s y) ((1 : ℝ) • w (Ψ s y))) =
        (1 : ℝ) • (m s • (speed (f (α s)) • (show cobordismSpace (k + 1) from X (α s))))
      rw [one_smul, one_smul, hXO _ hαO]
      have h₂ : (show cobordismSpace (k + 1) from P (α s)) =
          rate ξ (α s) • (show cobordismSpace (k + 1) from
            mfderiv I I Θ (Ψ s y) (w (Ψ s y))) := by
        have key : ∀ z : c.total, z = Ψ s y →
            (show cobordismSpace (k + 1) from mfderiv I I Θ z (w z)) =
            (show cobordismSpace (k + 1) from
              mfderiv I I Θ (Ψ s y) (w (Ψ s y))) := by
          rintro z rfl
          rfl
        exact congrArg (fun v : cobordismSpace (k + 1) => rate ξ (α s) • v) (key _ hΘ'α)
      have h₃ := hαi s
      rw [hclid s hs] at h₃
      rw [h₂, smul_smul, smul_smul]
      have h₄ : m s * speed (f (α s)) * rate ξ (α s) = 1 := by
        change (rate ξ (α (cl s)) * speed (f (α (cl s))))⁻¹ * speed (f (α s)) * rate ξ (α s) = 1
        rw [hclid s hs, mul_assoc, mul_comm (speed (f (α s))),
          inv_mul_cancel₀ (mul_pos h₃.2 (speed_pos h₃.1)).ne']
      rw [h₄, one_smul]
    have hπy : π y = y := by
      change Ψ (a - f y) y = y
      rw [hy, sub_self, hΨ0]
    have hα0 : α 0 = y := by
      change Θ (Ψ 0 y) = y
      rw [hΨ0]
      change Ψ (f y - a) (G (μ (f y)) (π y)) = y
      rw [hπy, hy, sub_self, hΨ0, hμ0 a (le_add_of_nonneg_right hd0.le), (h0 _ hy).2]
    have hα1 : α s₁ = Ψ s₁ (G (μ (a + s₁)) y) := by
      change Ψ (f (Ψ s₁ y) - a) (G (μ (f (Ψ s₁ y))) (π (Ψ s₁ y))) = Ψ s₁ (G (μ (a + s₁)) y)
      have e₁ : f (Ψ s₁ y) = a + s₁ := (hyc s₁ ⟨hs₁.1, le_rfl⟩).2
      have e₂ : π (Ψ s₁ y) = y := by
        change Ψ (a - f (Ψ s₁ y)) (Ψ s₁ y) = y
        rw [e₁, hΨg, show a - (a + s₁) + s₁ = 0 by ring, hΨ0]
      rw [e₂, e₁, add_sub_cancel_left]
    have hGa : f (G (μ (a + s₁)) y) = a := hGv _ y hy
    obtain ⟨σ', hσ'⟩ := horbit (G (μ (a + s₁)) y) s₁ (by rw [hGa]; exact haI)
      (by rw [hGa]; exact haa)
    refine ⟨∫ s in (0 : ℝ)..s₁, m s, σ', ?_, ?_⟩
    · rw [hα0] at hflow
      rw [← hflow, hα1, hσ']
    · rw [hα0] at hflow
      rw [← hflow]
      exact hαv s₁ ⟨hs₁.1, le_rfl⟩
  refine ⟨η, fun x hx => ?_, fun l => ?_, hleft, fun p hp y hy => ?_, htrace⟩
  · change X x = ξ.toFun x
    exact hXout x fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
  · ext p
    constructor
    · rintro ⟨hp, h⟩
      exact ⟨hp, (hidx p hp).symm.trans h⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, (hidx p hp).trans h⟩
  · rw [mem_rightHandSet_iff η (hai y hy) hp, mem_rightHandSet_iff ξ (hai y hy) hp]
    refine tendsto_congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have := hbelow y hy (-t) (neg_nonneg.mpr ht)
    rwa [neg_neg] at this

theorem exists_field_of_family (ξ : f.GradientLikeField) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc a b)
    (H G : ℝ → c.total → c.total)
    (hHs : ∀ (π : c.total → c.total) (O : Set c.total), IsOpen O →
      ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ π O →
      (∀ x ∈ O, f (π x) = a) →
      ContMDiffOn (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
        (fun z => H z.1 (π z.2)) (univ ×ˢ O))
    (hGs : ∀ (π : c.total → c.total) (O : Set c.total), IsOpen O →
      ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ π O →
      (∀ x ∈ O, f (π x) = a) →
      ContMDiffOn (𝓘(ℝ).prod (cobordismModel (k + 1))) (cobordismModel (k + 1)) ∞
        (fun z => G z.1 (π z.2)) (univ ×ˢ O))
    (hHv : ∀ t z, f z = a → f (H t z) = a) (hGv : ∀ t z, f z = a → f (G t z) = a)
    (hHG : ∀ t z, f z = a → H t (G t z) = z) (hGH : ∀ t z, f z = a → G t (H t z) = z)
    (h0 : ∀ z, f z = a → H 0 z = z ∧ G 0 z = z)
    (hside : ∀ x ∈ range c.side, f x = a → ∀ᶠ z in 𝓝 x, f z = a → ∀ t, H t z = z ∧ G t z = z) :
    ∃ η : f.GradientLikeField, EqOn (fun x => (η.toFun x :
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun x => ξ.toFun x) (f ⁻¹' Ioo a b)ᶜ ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      (∀ p ∈ f.criticalPoints, ∀ y, f y = a →
        (y ∈ η.leftHandSet p ↔ G 1 y ∈ ξ.leftHandSet p)) ∧
      ∀ p ∈ f.criticalPoints, ∀ y, f y = a → (y ∈ η.rightHandSet p ↔ y ∈ ξ.rightHandSet p)  := by
  obtain ⟨η, h1, h2, h3, h4, -⟩ := exists_field_of_family_trace ξ ha hab hb hreg H G hHs hGs hHv hGv
    hHG hGH h0 hside
  exact ⟨η, h1, h2, h3, h4⟩

theorem exists_field_of_isotopy_flow (ξ : f.GradientLikeField) {a b : ℝ} (L : f.Level a)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc a b)
    (F : Isotopy L.manifold L.manifold)
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) L.manifold)
      (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) L.manifold))
    (h0 : F.slice 0 = Homeomorph.refl L.manifold)
    (hsupp : F.support ⊆ (manifoldModel (k + 1)).interior L.manifold) :
    ∃ η : f.GradientLikeField, EqOn (fun x => (η.toFun x :
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun x => ξ.toFun x) (f ⁻¹' Ioo a b)ᶜ ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      (∀ p ∈ f.criticalPoints, a < f p →
        L.incl ⁻¹' η.leftHandSet p = F.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet p)) ∧
      (∀ p ∈ f.criticalPoints, f p < a →
        L.incl ⁻¹' η.rightHandSet p = L.incl ⁻¹' ξ.rightHandSet p) ∧
      ∃ τ : ℝ → unitInterval, Continuous τ ∧ τ 0 = 0 ∧ τ (b - a) = 1 ∧
        ∀ y : L.manifold, ∀ s ∈ Icc 0 (b - a), ∃ t₁ t₂ : ℝ,
          flow η t₁ (L.incl y) = flow ξ t₂ (L.incl ((F.slice (τ s)).symm y)) ∧
            f (flow η t₁ (L.incl y)) = a + s := by
  classical
  set I := cobordismModel (k + 1) with hI
  have hLv : ∀ y, f (L.incl y) = a := fun y => by
    have : L.incl y ∈ range L.incl := mem_range_self y
    rw [L.range_eq] at this
    exact this
  rcases isEmpty_or_nonempty L.manifold with hL | hL
  · refine ⟨ξ, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => ?_, fun _ _ _ => rfl,
      fun s => projIcc (0 : ℝ) 1 zero_le_one (s / (b - a)),
      continuous_projIcc.comp (continuous_id.div_const _), ?_, ?_, fun y => (hL.false y).elim⟩
    · exact Set.ext fun y => (hL.false y).elim
    · change projIcc (0 : ℝ) 1 zero_le_one (0 / (b - a)) = 0
      rw [zero_div]
      exact projIcc_left _
    · change projIcc (0 : ℝ) 1 zero_le_one ((b - a) / (b - a)) = 1
      rw [div_self (sub_pos.2 hab).ne']
      exact projIcc_right _
  set r : c.total → L.manifold := invFun L.incl with hr
  have hrL : ∀ y, r (L.incl y) = y :=
    leftInverse_invFun L.isSmoothEmbedding.isEmbedding.injective
  have hLr : ∀ z, f z = a → L.incl (r z) = z := fun z hz =>
    invFun_eq (show z ∈ range L.incl by rw [L.range_eq]; exact hz)
  have hiso := contMDiff_isotopy_inverse F hF
  have hr_smooth : ∀ (π : c.total → c.total) (O : Set c.total), IsOpen O →
      ContMDiffOn I I ∞ π O → (∀ x ∈ O, f (π x) = a) →
      ContMDiffOn I (manifoldModel (k + 1)) ∞ (fun x => r (π x)) O := by
    intro π O hO hπ hπv
    set U : Opens c.total := ⟨O, hO⟩
    have hπU : ContMDiff I I ∞ fun x : U => π x := fun x =>
      (hπ.contMDiffAt (hO.mem_nhds x.2)).comp x contMDiff_subtype_val.contMDiffAt
    have e : L.incl ∘ (fun x : U => r (π x)) = fun x : U => π x :=
      funext fun x => hLr _ (hπv x x.2)
    have h₁ : ContMDiff I (manifoldModel (k + 1)) ∞ fun x : U => r (π x) := by
      refine UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding ?_
      rw [e]
      exact hπU
    intro x hx
    exact (contMDiffAt_subtype_iff (U := U) (f := fun y => r (π y)) (x := ⟨x, hx⟩)
      |>.mp (h₁ ⟨x, hx⟩)).contMDiffWithinAt
  set σ : ℝ → unitInterval := fun t =>
    projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition t) with hσ
  have hσs : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ σ := by
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    refine (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp_contMDiff ?_ fun t =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    exact Real.smoothTransition.contDiff.contMDiff
  have hσ0 : σ 0 = 0 := by
    change projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition 0) = 0
    rw [Real.smoothTransition.zero]
    exact projIcc_left _
  have hσ1 : σ 1 = 1 := by
    change projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition 1) = 1
    rw [Real.smoothTransition.one]
    exact projIcc_right _
  have hF0 : ∀ y, F.slice 0 y = y ∧ (F.slice 0).symm y = y := by
    intro y
    rw [h0]
    exact ⟨rfl, rfl⟩
  have hfam : ∀ (S : unitInterval → L.manifold → L.manifold),
      ContMDiff ((𝓡∂ 1).prod (manifoldModel (k + 1))) (manifoldModel (k + 1)) ∞ (uncurry S) →
      ∀ (π : c.total → c.total) (O : Set c.total), IsOpen O → ContMDiffOn I I ∞ π O →
      (∀ x ∈ O, f (π x) = a) →
      ContMDiffOn (𝓘(ℝ).prod I) I ∞ (fun z => L.incl (S (σ z.1) (r (π z.2)))) (univ ×ˢ O) := by
    intro S hS π O hO hπ hπv
    have h₁ : ContMDiffOn (𝓘(ℝ).prod I) ((𝓡∂ 1).prod (manifoldModel (k + 1))) ∞
        (fun z : ℝ × c.total => (σ z.1, r (π z.2))) (univ ×ˢ O) :=
      (hσs.comp contMDiff_fst).contMDiffOn.prodMk
        ((hr_smooth π O hO hπ hπv).comp contMDiffOn_snd fun z hz => hz.2)
    exact L.isSmoothEmbedding.isImmersion.contMDiff.comp_contMDiffOn (hS.comp_contMDiffOn h₁)
  set H : ℝ → c.total → c.total := fun t z => L.incl (F.slice (σ t) (r z)) with hH
  set G : ℝ → c.total → c.total := fun t z => L.incl ((F.slice (σ t)).symm (r z)) with hG
  have hside : ∀ x ∈ range c.side, f x = a → ∀ᶠ z in 𝓝 x, f z = a → ∀ t, H t z = z ∧ G t z = z := by
    intro x hxs hxa
    have hbd : r x ∉ (manifoldModel (k + 1)).interior L.manifold := by
      intro hint
      set y₀ := r x with hy₀def
      have hy₀ : L.incl y₀ = x := hLr x hxa
      have hxi : f x ∈ Ioo (0 : ℝ) 1 := by
        rw [hxa]
        exact ⟨ha, hab.trans hb⟩
      have hxc : x ∉ f.criticalPoints := fun hc => hreg x hc ⟨hxa.ge, hxa.le.trans hab.le⟩
      have hxh : x ∈ Level.hitSet ξ a := ⟨hxi, hxc, 0, by rw [flow_zero]; exact hxa⟩
      set φ := extChartAt I x
      have hqs : x ∈ φ.source := mem_extChartAt_source x
      have hrange : range I = {v | ∀ j, 0 ≤ faceCoordinate k j v} := range_cobordismModel k
      have hqb : x ∈ I.boundary c.total := by
        rw [c.boundary_total]
        exact Or.inl (Or.inr hxs)
      obtain ⟨i, hi⟩ : ∃ i, faceCoordinate k i (φ x) = 0 := by
        by_contra hc
        push Not at hc
        have hpos : ∀ j, 0 < faceCoordinate k j (φ x) := fun j => by
          have h₁ : φ x ∈ range I := extChartAt_target_subset_range x (φ.map_source hqs)
          rw [hrange] at h₁
          exact lt_of_le_of_ne (h₁ j) (hc j).symm
        have hint' : φ x ∈ interior (range I) := by
          refine mem_interior.mpr ⟨⋂ j, {v | 0 < faceCoordinate k j v}, fun v hv => ?_,
            isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
              (faceCoordinate k j).continuous, mem_iInter.mpr hpos⟩
          rw [hrange]
          exact fun j => (mem_iInter.mp hv j).le
        exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp hint' hqb
      have hLc : ContinuousAt L.incl y₀ :=
        L.isSmoothEmbedding.isEmbedding.continuous.continuousAt
      have hLd : MDifferentiableAt (manifoldModel (k + 1)) I L.incl y₀ :=
        (L.isSmoothEmbedding.isImmersion.contMDiff y₀).mdifferentiableAt (by simp)
      have hφd : MDifferentiableAt I 𝓘(ℝ, cobordismSpace (k + 1)) φ (L.incl y₀) := by
        refine mdifferentiableAt_extChartAt ?_
        rw [hy₀, ← extChartAt_source I]
        exact hqs
      set ψ := extChartAt (manifoldModel (k + 1)) y₀
      set z₀ := ψ y₀
      have hz₀ : range (manifoldModel (k + 1)) ∈ 𝓝 z₀ := mem_interior_iff_mem_nhds.mp hint
      set D : (Fin (k + 1) → ℝ) →L[ℝ] cobordismSpace (k + 1) :=
        show (Fin (k + 1) → ℝ) →L[ℝ] cobordismSpace (k + 1) from
          mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, cobordismSpace (k + 1)) (φ ∘ L.incl) y₀
      have hcomp' : MDifferentiableAt (manifoldModel (k + 1))
          𝓘(ℝ, cobordismSpace (k + 1)) (φ ∘ L.incl) y₀ := hφd.comp y₀ hLd
      have hD : HasFDerivAt ((φ ∘ L.incl) ∘ ψ.symm) D z₀ := by
        have h₁ := hcomp'.hasMFDerivAt.2
        have h₂ : HasFDerivWithinAt ((φ ∘ L.incl) ∘ ψ.symm) D
            (range (manifoldModel (k + 1))) z₀ := by
          refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun v => rfl) rfl
        exact h₂.hasFDerivAt hz₀
      have hmin : IsLocalMin (fun v => faceCoordinate k i ((φ ∘ L.incl) (ψ.symm v))) z₀ := by
        have h₁ : ContinuousAt ψ.symm z₀ := continuousAt_extChartAt_symm y₀
        have h₂ : ψ.symm z₀ = y₀ := extChartAt_to_inv y₀
        have h₃ : ∀ᶠ v in 𝓝 z₀, L.incl (ψ.symm v) ∈ φ.source := by
          have hc : ContinuousAt (L.incl ∘ ψ.symm) z₀ :=
            ContinuousAt.comp (g := L.incl) (h₂.symm ▸ hLc) h₁
          refine hc.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds ?_)
          rw [comp_apply, h₂, hy₀]
          exact hqs
        filter_upwards [h₃] with v hv
        change faceCoordinate k i (φ (L.incl (ψ.symm z₀))) ≤
          faceCoordinate k i (φ (L.incl (ψ.symm v)))
        rw [h₂, hy₀, hi]
        have h₄ := extChartAt_target_subset_range x (φ.map_source hv)
        rw [hrange] at h₄
        exact h₄ i
      have hℓD : (faceCoordinate k i).comp D = 0 :=
        hmin.hasFDerivAt_eq_zero ((faceCoordinate k i).hasFDerivAt.comp z₀ hD)
      have hrat : ContMDiffAt I (manifoldModel (k + 1)) ∞
          (fun z => r (Level.hitPoint ξ a z)) x :=
        (hr_smooth _ _ (Level.isOpen_hitSet ξ a) (Level.contMDiffOn_hitPoint ξ a)
          fun z hz => Level.value_hitPoint hz).contMDiffAt
          ((Level.isOpen_hitSet ξ a).mem_nhds hxh)
      have hleft : (fun y => r (Level.hitPoint ξ a (L.incl y))) =ᶠ[𝓝 y₀] id := by
        have : ∀ᶠ y in 𝓝 y₀, L.incl y ∈ Level.hitSet ξ a :=
          hLc.preimage_mem_nhds ((Level.isOpen_hitSet ξ a).mem_nhds (hy₀.symm ▸ hxh))
        filter_upwards [this] with y hy
        have e : Level.hitPoint ξ a (L.incl y) = L.incl y := by
          have h₁ : f (flow ξ 0 (L.incl y)) = a := by rw [flow_zero]; exact hLv y
          change flow ξ (Level.hitTime ξ a (L.incl y)) (L.incl y) = L.incl y
          rw [Level.hitTime_eq hy h₁, flow_zero]
        rw [e, hrL]
        rfl
      have hinj : Injective (mfderiv (manifoldModel (k + 1)) I L.incl y₀) := by
        have hrd : MDifferentiableAt I (manifoldModel (k + 1))
            (fun z => r (Level.hitPoint ξ a z)) (L.incl y₀) := by
          rw [hy₀]
          exact hrat.mdifferentiableAt (by simp)
        have h₁ := mfderiv_comp y₀ hrd hLd
        have h₂ : ((fun z => r (Level.hitPoint ξ a z)) ∘ L.incl) =ᶠ[𝓝 y₀] id := hleft
        rw [h₂.mfderiv_eq, mfderiv_id] at h₁
        intro u v huv
        have h₃ := DFunLike.congr_fun h₁ u
        have h₄ := DFunLike.congr_fun h₁ v
        exact h₃.trans ((congrArg _ huv).trans h₄.symm)
      have hDv : ∀ u, D u = (show cobordismSpace (k + 1) from
          mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) φ (L.incl y₀)
            (mfderiv (manifoldModel (k + 1)) I L.incl y₀ u)) := by
        intro u
        exact DFunLike.congr_fun (mfderiv_comp y₀ hφd hLd) u
      have hfL : ∀ u, (show ℝ from mfderiv I 𝓘(ℝ) f (L.incl y₀)
          (mfderiv (manifoldModel (k + 1)) I L.incl y₀ u)) = 0 := by
        intro u
        have hfd : MDifferentiableAt I 𝓘(ℝ) f (L.incl y₀) :=
          (f.contMDiff _).mdifferentiableAt (by simp)
        have h₁ := mfderiv_comp y₀ hfd hLd
        have h₂ : (f ∘ L.incl) = fun _ => a := funext hLv
        rw [h₂, mfderiv_const] at h₁
        exact (DFunLike.congr_fun h₁ u).symm
      set χ : TangentSpace I (L.incl y₀) →L[ℝ] cobordismSpace (k + 1) :=
        mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) φ (L.incl y₀)
      have hχinj : Injective χ := by
        have h₁ : L.incl y₀ ∈ φ.source := hy₀.symm ▸ hqs
        have h₂ := isInvertible_mfderiv_extChartAt (I := I) (x := x) h₁
        exact h₂.injective
      have hξtan : faceCoordinate k i (show cobordismSpace (k + 1) from
          χ (ξ.toFun (L.incl y₀))) = 0 := by
        have h₁ : φ (L.incl y₀) ∈ φ.target := by
          rw [hy₀]
          exact φ.map_source hqs
        have h₂ := isBoundaryTangent_field ξ x (φ (L.incl y₀)) h₁ i (by rw [hy₀]; exact hi)
        have h₃ : chartVector (field ξ) x (φ (L.incl y₀)) =
            speed (f (L.incl y₀)) • (show cobordismSpace (k + 1) from
              χ (ξ.toFun (L.incl y₀))) := by
          have h₄ : φ.symm (φ (L.incl y₀)) = L.incl y₀ := φ.left_inv (hy₀.symm ▸ hqs)
          have key : ∀ z : c.total, z = L.incl y₀ →
              (show cobordismSpace (k + 1) from
                mfderiv I 𝓘(ℝ, cobordismSpace (k + 1)) φ z (field ξ z)) =
              (show cobordismSpace (k + 1) from χ (field ξ (L.incl y₀))) := by
            rintro z rfl
            rfl
          exact (key _ h₄).trans (map_smul χ _ _)
        rw [h₃, map_smul, smul_eq_mul] at h₂
        refine (mul_eq_zero.mp h₂).resolve_left (speed_pos ?_).ne'
        rw [hy₀]
        exact hxi
      set ξ₀ : cobordismSpace (k + 1) := χ (ξ.toFun (L.incl y₀))
      have hξD : ξ₀ ∉ LinearMap.range D.toLinearMap := by
        rintro ⟨u, hu⟩
        have h₁ : χ (mfderiv (manifoldModel (k + 1)) I L.incl y₀ u) =
            χ (ξ.toFun (L.incl y₀)) := (hDv u).symm.trans hu
        have h₂ := hfL u
        rw [hχinj h₁] at h₂
        have h₃ : 0 < rate ξ (L.incl y₀) := by
          rw [hy₀]
          exact rate_pos ξ hxc
        exact h₃.ne' h₂
      have hDinj : Injective D.toLinearMap := by
        intro u v huv
        refine hinj (hχinj ?_)
        exact (hDv u).symm.trans (huv.trans (hDv v))
      have htop : LinearMap.range D.toLinearMap ⊔ Submodule.span ℝ {ξ₀} = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        have h₁ : Module.finrank ℝ (LinearMap.range D.toLinearMap) = k + 1 := by
          rw [LinearMap.finrank_range_of_inj hDinj, Module.finrank_fin_fun]
        have h₂ : ξ₀ ≠ 0 := fun h => hξD (h ▸ Submodule.zero_mem _)
        have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range D.toLinearMap)
          (Submodule.span ℝ {ξ₀})
        have h₄ : LinearMap.range D.toLinearMap ⊓ Submodule.span ℝ {ξ₀} = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro v ⟨hv₁, hv₂⟩
          obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
          by_cases hs : s = 0
          · rw [hs, zero_smul]
          refine (hξD ?_).elim
          have := Submodule.smul_mem _ s⁻¹ hv₁
          rwa [smul_smul, inv_mul_cancel₀ hs, one_smul] at this
        rw [h₄, finrank_bot, add_zero, h₁, finrank_span_singleton h₂] at h₃
        rw [h₃, Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
      have hzero : ∀ v, faceCoordinate k i v = 0 := by
        intro v
        have hv : v ∈ LinearMap.range D.toLinearMap ⊔ Submodule.span ℝ {ξ₀} := by
          rw [htop]
          trivial
        obtain ⟨v₁, ⟨u, hu⟩, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
        have h₁ : faceCoordinate k i v₁ = 0 := by
          rw [← hu]
          exact DFunLike.congr_fun hℓD u
        rw [map_add, map_smul, h₁, hξtan, smul_zero, add_zero]
      have := hzero (faceVector k i)
      rw [faceCoordinate_faceVector, ite_eq_left rfl] at this
      exact one_ne_zero this
    have hK : IsCompact (L.incl '' F.support) :=
      (isClosed_closure.isCompact).image L.isSmoothEmbedding.isEmbedding.continuous
    have hout : x ∉ L.incl '' F.support := by
      rintro ⟨z, hz, e⟩
      refine hbd ?_
      rw [← e, hrL]
      exact hsupp hz
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hout] with z hz hza t
    have hzs : r z ∉ F.support := fun h => hz ⟨_, h, hLr z hza⟩
    have h₁ : F.slice (σ t) (r z) = r z := by
      by_contra hne
      refine hzs (subset_closure ⟨σ t, ?_⟩)
      rwa [(hF0 (r z)).1]
    have h₂ : (F.slice (σ t)).symm (r z) = r z := (F.slice (σ t)).symm_apply_eq.mpr h₁.symm
    change L.incl (F.slice (σ t) (r z)) = z ∧ L.incl ((F.slice (σ t)).symm (r z)) = z
    rw [h₁, h₂]
    exact ⟨hLr z hza, hLr z hza⟩
  obtain ⟨η, hout, hidx, hleft, hright, ν, hν, hν0, hν1, htr⟩ :=
    exists_field_of_family_trace ξ ha hab hb hreg H G
    (hfam (fun t y => F.slice t y) (contMDiff_snd.comp hiso.1))
    (hfam (fun t y => (F.slice t).symm y) (contMDiff_snd.comp hiso.2))
    (fun t z _ => hLv _) (fun t z _ => hLv _)
    (fun t z hz => by
      change L.incl (F.slice (σ t) (r (L.incl ((F.slice (σ t)).symm (r z))))) = z
      rw [hrL, (F.slice (σ t)).apply_symm_apply, hLr z hz])
    (fun t z hz => by
      change L.incl ((F.slice (σ t)).symm (r (L.incl (F.slice (σ t) (r z))))) = z
      rw [hrL, (F.slice (σ t)).symm_apply_apply, hLr z hz])
    (fun z hz => by
      change L.incl (F.slice (σ 0) (r z)) = z ∧ L.incl ((F.slice (σ 0)).symm (r z)) = z
      rw [hσ0, (hF0 (r z)).1, (hF0 (r z)).2]
      exact ⟨hLr z hz, hLr z hz⟩) hside
  have htrace : ∀ y : L.manifold, ∀ s ∈ Icc 0 (b - a), ∃ t₁ t₂ : ℝ,
      flow η t₁ (L.incl y) = flow ξ t₂ (L.incl ((F.slice (σ (ν s))).symm y)) ∧
        f (flow η t₁ (L.incl y)) = a + s := fun y s hs => by
    obtain ⟨t₁, t₂, e, hv⟩ := htr (L.incl y) (hLv y) s hs
    have e' : G (ν s) (L.incl y) = L.incl ((F.slice (σ (ν s))).symm y) := by
      change L.incl ((F.slice (σ (ν s))).symm (r (L.incl y))) = _
      rw [hrL]
    exact ⟨t₁, t₂, e.trans (congrArg _ e'), hv⟩
  refine ⟨η, hout, hidx, fun p hp _ => ?_, fun p hp _ => ?_, fun s => σ (ν s),
    hσs.continuous.comp hν, (congrArg σ hν0).trans hσ0, (congrArg σ hν1).trans hσ1, htrace⟩
  · ext y
    change L.incl y ∈ η.leftHandSet p ↔ y ∈ F.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet p)
    rw [hleft p hp _ (hLv y)]
    have e : G 1 (L.incl y) = L.incl ((F.slice 1).symm y) := by
      change L.incl ((F.slice (σ 1)).symm (r (L.incl y))) = _
      rw [hσ1, hrL]
    rw [e]
    constructor
    · intro h
      exact ⟨_, h, (F.slice 1).apply_symm_apply y⟩
    · rintro ⟨v, hv, rfl⟩
      rwa [(F.slice 1).symm_apply_apply]
  · ext y
    exact hright p hp _ (hLv y)

theorem exists_field_of_isotopy (ξ : f.GradientLikeField) {a b : ℝ} (L : f.Level a)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc a b)
    (F : Isotopy L.manifold L.manifold)
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) L.manifold)
      (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) L.manifold))
    (h0 : F.slice 0 = Homeomorph.refl L.manifold)
    (hsupp : F.support ⊆ (manifoldModel (k + 1)).interior L.manifold) :
    ∃ η : f.GradientLikeField, EqOn (fun x => (η.toFun x :
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun x => ξ.toFun x) (f ⁻¹' Ioo a b)ᶜ ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      (∀ p ∈ f.criticalPoints, a < f p →
        L.incl ⁻¹' η.leftHandSet p = F.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet p)) ∧
      ∀ p ∈ f.criticalPoints, f p < a →
        L.incl ⁻¹' η.rightHandSet p = L.incl ⁻¹' ξ.rightHandSet p  := by
  obtain ⟨η, h1, h2, h3, h4, -⟩ := exists_field_of_isotopy_flow ξ L ha hab hb hreg F hF h0 hsupp
  exact ⟨η, h1, h2, h3, h4⟩

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
