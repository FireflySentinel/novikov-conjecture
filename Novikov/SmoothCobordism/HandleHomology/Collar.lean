module

public import Novikov.SmoothCobordism.Slide.Critical
public import Novikov.SmoothCobordism.Uniqueness
public import Novikov.SmoothCobordism.Rearrange.Flow
public import Novikov.SmoothCobordism.Slide.MorseReverse
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleHomology

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField}

structure SpeedFlow (ξ : f.GradientLikeField) where
  Φ : ℝ → c.total → c.total
  continuous : Continuous (uncurry Φ)
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  curve : ∀ x, IsMIntegralCurve (fun t => Φ t x) fun y => (f y * (1 - f y)) • ξ.toFun y

def gradientRate (ξ : f.GradientLikeField) (x : c.total) : ℝ :=
  show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (ξ.toFun x)

theorem gradientRate_pos {x : c.total} (hx : x ∉ f.criticalPoints) : 0 < gradientRate ξ x :=
  ξ.pos x hx

theorem gradientRate_nonneg (x : c.total) : 0 ≤ gradientRate ξ x := by
  by_cases hx : x ∈ f.criticalPoints
  · have h : mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x = 0 := hx
    rw [gradientRate, h]
    exact le_rfl
  · exact (gradientRate_pos hx).le

theorem continuous_mfderiv_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ξ : f.GradientLikeField) {G : c.total → F}
    (hG : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, F) ∞ G) :
    Continuous fun x => (show F from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, F) G x (ξ.toFun x)) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.snd.comp
    ((hG.continuous_tangentMap (by simp)).comp ξ.contMDiff.continuous)

theorem continuous_gradientRate : Continuous (gradientRate ξ) :=
  continuous_mfderiv_field ξ f.contMDiff

theorem isSmoothField_speed (ξ : f.GradientLikeField) :
    Rearrange.IsSmoothField (c := c) fun y => (f y * (1 - f y)) • ξ.toFun y :=
  ContMDiff.smul_section (f.contMDiff.mul (contMDiff_const.sub f.contMDiff)) ξ.contMDiff

namespace SpeedFlow

variable (S : SpeedFlow ξ)

theorem continuous_time (x : c.total) : Continuous fun t => S.Φ t x :=
  S.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuous_point (t : ℝ) : Continuous (S.Φ t) :=
  S.continuous.comp (continuous_const.prodMk continuous_id)

theorem neg_apply (t : ℝ) (x : c.total) : S.Φ (-t) (S.Φ t x) = x := by
  rw [S.add, neg_add_cancel, S.zero]

theorem apply_of_speed_eq_zero {x : c.total} (h : (f x * (1 - f x)) • ξ.toFun x = 0) (t : ℝ) :
    S.Φ t x = x :=
  congrFun (Rearrange.eq_of_isMIntegralCurve (isSmoothField_speed ξ) (S.curve x)
    (isMIntegralCurve_const h) (S.zero x)) t

theorem apply_of_end {x : c.total} (h : f x = 0 ∨ f x = 1) (t : ℝ) : S.Φ t x = x := by
  refine S.apply_of_speed_eq_zero ?_ t
  have : f x * (1 - f x) = 0 := by rcases h with h | h <;> simp [h]
  rw [this, zero_smul]

theorem apply_critical {x : c.total} (h : x ∈ f.criticalPoints) (t : ℝ) : S.Φ t x = x := by
  refine S.apply_of_speed_eq_zero ?_ t
  rw [ξ.field_eq_zero_of_mem_criticalPoints h, smul_zero]

theorem notMem_criticalPoints {x : c.total} (hx : x ∉ f.criticalPoints) (t : ℝ) :
    S.Φ t x ∉ f.criticalPoints := fun h => by
  have := S.apply_critical h (-t)
  rw [S.neg_apply] at this
  exact hx (this ▸ h)

theorem value_mem_Ioo {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    f (S.Φ t x) ∈ Ioo (0 : ℝ) 1 := by
  by_contra h
  have h' : f (S.Φ t x) = 0 ∨ f (S.Φ t x) = 1 := by
    have hm := f.mem_Icc (S.Φ t x)
    rcases hm.1.eq_or_lt with h₀ | h₀
    · exact Or.inl h₀.symm
    rcases hm.2.eq_or_lt with h₁ | h₁
    · exact Or.inr h₁
    exact absurd ⟨h₀, h₁⟩ h
  have e := S.apply_of_end h' (-t)
  rw [S.neg_apply] at e
  rw [← e] at h'
  rcases h' with h' | h'
  · exact hx.1.ne' h'
  · exact hx.2.ne h'

theorem hasDerivAt_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : c.total → F}
    {x : c.total} {t : ℝ}
    (hG : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ, F) G (S.Φ t x)) :
    HasDerivAt (fun s => G (S.Φ s x)) ((f (S.Φ t x) * (1 - f (S.Φ t x))) •
      (show F from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, F) G (S.Φ t x)
        (ξ.toFun (S.Φ t x)))) t := by
  have h := hG.hasMFDerivAt.comp t (S.curve x t)
  have h' : HasFDerivAt (𝕜 := ℝ) (fun s => G (S.Φ s x))
      (show ℝ →L[ℝ] F from (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, F) G (S.Φ t x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          ((f (S.Φ t x) * (1 - f (S.Φ t x))) • ξ.toFun (S.Φ t x)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp h
  refine h'.hasDerivAt.congr_deriv ?_
  change (show F from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, F) G (S.Φ t x)
    ((1 : ℝ) • (f (S.Φ t x) * (1 - f (S.Φ t x))) • ξ.toFun (S.Φ t x))) = _
  rw [one_smul, map_smul]
  rfl

theorem hasDerivAt_value (x : c.total) (t : ℝ) :
    HasDerivAt (fun s => f (S.Φ s x))
      (f (S.Φ t x) * (1 - f (S.Φ t x)) * gradientRate ξ (S.Φ t x)) t :=
  S.hasDerivAt_comp (G := f) ((f.contMDiff _).mdifferentiableAt (by simp))

theorem speed_nonneg (x : c.total) : 0 ≤ f x * (1 - f x) :=
  mul_nonneg (f.mem_Icc x).1 (sub_nonneg.2 (f.mem_Icc x).2)

theorem monotone_value (x : c.total) : Monotone fun t => f (S.Φ t x) :=
  monotone_of_hasDerivAt_nonneg (fun t => S.hasDerivAt_value x t)
    fun _ => mul_nonneg (speed_nonneg _) (gradientRate_nonneg _)

theorem strictMono_value {x : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1) (hc : x ∉ f.criticalPoints) :
    StrictMono fun t => f (S.Φ t x) :=
  strictMono_of_hasDerivAt_pos (fun t => S.hasDerivAt_value x t) fun t =>
    mul_pos (mul_pos (S.value_mem_Ioo hx t).1 (sub_pos.2 (S.value_mem_Ioo hx t).2))
      (gradientRate_pos (S.notMem_criticalPoints hc t))

def reverse : SpeedFlow ξ.reverse where
  Φ t x := S.Φ (-t) x
  continuous := S.continuous.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)
  zero x := by simpa using S.zero x
  add s t x := (S.add (-s) (-t) x).trans (by rw [neg_add])
  curve x := by
    have h := (S.curve x).comp_mul (-1 : ℝ)
    have e₁ : (fun t => S.Φ (-t) x) = (fun t => S.Φ t x) ∘ (· * (-1 : ℝ)) := by
      funext t
      rw [comp_apply, mul_neg_one]
    have e₂ : (fun y => (f.reverse y * (1 - f.reverse y)) • ξ.reverse.toFun y) =
        (-1 : ℝ) • fun y => (f y * (1 - f y)) • ξ.toFun y := by
      funext y
      change ((1 - f y) * (1 - (1 - f y))) • -ξ.toFun y =
        (-1 : ℝ) • (f y * (1 - f y)) • ξ.toFun y
      rw [sub_sub_cancel, mul_comm, neg_one_smul ℝ, smul_neg]
    rw [e₁]
    change IsMIntegralCurve (I := cobordismModel (k + 1)) _ _
    rw [e₂]
    exact h

variable {η : ℝ}

theorem exists_rate (hη : 0 < η) (hcrit : ∀ p ∈ f.criticalPoints, f p < η) :
    ∃ κ > 0, ∀ y : c.total, η ≤ f y → ∀ t, 0 ≤ t → 1 - f (S.Φ t y) ≤ Real.exp (-(κ * t)) := by
  have hK : IsCompact (f ⁻¹' Ici η) := (isClosed_Ici.preimage f.contMDiff.continuous).isCompact
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ x ∈ f ⁻¹' Ici η, m ≤ gradientRate ξ x := by
    rcases (f ⁻¹' Ici η).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
    obtain ⟨x, hx, hx'⟩ := hK.exists_isMinOn hne continuous_gradientRate.continuousOn
    exact ⟨_, gradientRate_pos fun h => (hcrit x h).not_ge hx, fun z hz => hx' hz⟩
  refine ⟨η * m, mul_pos hη hm, fun y hy t ht => ?_⟩
  set g : ℝ → ℝ := fun s => (1 - f (S.Φ s y)) * Real.exp (η * m * s) with hg
  have hd (s : ℝ) : HasDerivAt g
      (-(f (S.Φ s y) * (1 - f (S.Φ s y)) * gradientRate ξ (S.Φ s y)) * Real.exp (η * m * s) +
        (1 - f (S.Φ s y)) * (Real.exp (η * m * s) * (η * m * 1))) s :=
    ((S.hasDerivAt_value y s).const_sub 1).mul ((hasDerivAt_id s).const_mul (η * m)).exp
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hlow : η ≤ f (S.Φ s y) := by
      refine hy.trans ?_
      have := S.monotone_value y (le_of_lt hs)
      simpa only [S.zero] using this
    have h1 : 0 ≤ 1 - f (S.Φ s y) := sub_nonneg.2 (f.mem_Icc _).2
    have h2 : η * m ≤ f (S.Φ s y) * gradientRate ξ (S.Φ s y) :=
      mul_le_mul hlow (hmin _ hlow) hm.le (f.mem_Icc _).1
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h1 (Real.exp_pos (η * m * s)).le)
    nlinarith [h3]
  have h := hanti (self_mem_Ici (a := (0 : ℝ))) ht ht
  have h0 : g 0 ≤ 1 := by
    simp only [hg, S.zero, mul_zero, Real.exp_zero, mul_one]
    linarith [(f.mem_Icc y).1]
  have h1 := h.trans h0
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact h1

theorem exists_hit {x : c.total} (hη : 0 < η) (hcrit : ∀ p ∈ f.criticalPoints, f p < η)
    (hx : η ≤ f x) (hx' : f x < 1) : ∃ t, 0 ≤ t ∧ f (S.Φ (-t) x) = η := by
  have hxc : x ∉ f.criticalPoints := fun h => (hcrit x h).not_ge hx
  have hxI : f x ∈ Ioo (0 : ℝ) 1 := ⟨hη.trans_le hx, hx'⟩
  obtain ⟨κ, hκ, hrate⟩ := S.exists_rate hη hcrit
  have hex : ∃ t, 0 ≤ t ∧ f (S.Φ (-t) x) ≤ η := by
    by_contra h
    simp only [not_exists, not_and, not_le] at h
    have h1 : 0 < 1 - f x := sub_pos.2 hx'
    have h2 : ∀ᶠ t in atTop, Real.exp (-(κ * t)) < 1 - f x :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).eventually_lt_const h1
    obtain ⟨t, ht, ht0⟩ := (h2.and (eventually_ge_atTop 0)).exists
    have h3 := hrate _ (h t ht0).le t ht0
    rw [S.add, add_neg_cancel, S.zero] at h3
    exact h3.not_gt ht
  obtain ⟨t, ht0, ht⟩ := hex
  have hc : Continuous fun s => f (S.Φ (-s) x) :=
    f.contMDiff.continuous.comp ((S.continuous_time x).comp continuous_neg)
  have h0 : f (S.Φ (-0) x) = f x := by rw [neg_zero, S.zero]
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' ht0 hc.continuousOn ⟨ht, by rw [h0]; exact hx⟩
  exact ⟨s, hs.1, hsv⟩

theorem eq_of_apply_eq {y y' : c.total} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hcrit : ∀ p ∈ f.criticalPoints, f p < η) (hy : f y = η) (hy' : f y' = η) {t t' : ℝ}
    (h : S.Φ t y = S.Φ t' y') : y = y' := by
  have e : y = S.Φ (t' - t) y' := by
    have := congrArg (S.Φ (-t)) h
    rwa [S.neg_apply, S.add, neg_add_eq_sub] at this
  have hc : y' ∉ f.criticalPoints := fun h => (hcrit y' h).ne hy'
  have hm := S.strictMono_value (hy' ▸ hη) hc
  have : t' - t = 0 := hm.injective (by rw [← e, S.zero, hy, hy'])
  rw [e, this, S.zero]

theorem eq_of_tendsto {y y' q : c.total} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hcrit : ∀ p ∈ f.criticalPoints, f p < η) (hy : f y = η) (hy' : f y' = η) (hq : f q = 1)
    (h : Tendsto (fun t => S.Φ t y) atTop (𝓝 q)) (h' : Tendsto (fun t => S.Φ t y') atTop (𝓝 q)) :
    y = y' := by
  set IM := cobordismModel (k + 1) with hIM
  set φ := extChartAt IM q with hφ
  have hqc : q ∉ f.criticalPoints := fun hc => (hη.2.trans_eq hq.symm).not_gt (hcrit q hc)
  have hsm : Rearrange.IsSmoothField (c := c) ξ.toFun := ξ.contMDiff
  have hsymm : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm q
  have hqt : φ q ∈ φ.target := mem_extChartAt_target q
  have hq' : φ.symm (φ q) = q := φ.left_inv (mem_extChartAt_source q)
  have hgood : ∀ᶠ w in 𝓝[φ.target] (φ q), 0 < gradientRate ξ (φ.symm w) := by
    have := (continuous_gradientRate (ξ := ξ)).continuousAt.comp_continuousWithinAt
      (hsymm _ hqt)
    refine this.eventually_const_lt ?_
    change 0 < gradientRate ξ (φ.symm (φ q))
    rw [hq']
    exact gradientRate_pos hqc
  have hnhds : φ.target ∈ 𝓝[range IM] (φ q) := extChartAt_target_mem_nhdsWithin q
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, Metric.closedBall (φ q) r ∩ range IM ⊆
      φ.target ∩ {w | 0 < gradientRate ξ (φ.symm w)} := by
    have : φ.target ∩ {w | 0 < gradientRate ξ (φ.symm w)} ∈ 𝓝[range IM] (φ q) :=
      inter_mem hnhds (nhdsWithin_le_of_mem hnhds hgood)
    obtain ⟨r, hr, hsub⟩ := Metric.nhdsWithin_basis_ball.mem_iff.1 this
    exact ⟨r / 2, half_pos hr, fun w hw => hsub
      ⟨Metric.closedBall_subset_ball (half_lt_self hr) hw.1, hw.2⟩⟩
  set K : Set (cobordismSpace (k + 1)) := Metric.closedBall (φ q) r ∩ range IM with hK
  have hKt : K ⊆ φ.target := fun w hw => (hball hw).1
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right IM.isClosed_range
  have hKv : Convex ℝ K := (convex_closedBall _ _).inter IM.convex_range
  set W : cobordismSpace (k + 1) → cobordismSpace (k + 1) :=
    fun w => (gradientRate ξ (φ.symm w))⁻¹ • Rearrange.chartVector ξ.toFun q w with hW
  have hrate : ContDiffOn ℝ ∞ (fun w => gradientRate ξ (φ.symm w)) φ.target := by
    have h₁ : ContMDiff IM 𝓘(ℝ) ∞ (gradientRate ξ) := by
      have h₂ := (f.contMDiff.contMDiff_tangentMap (m := ∞) (by exact_mod_cast le_rfl)).comp
        ξ.contMDiff
      exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp h₂
    exact contMDiffOn_iff_contDiffOn.1 (h₁.comp_contMDiffOn (contMDiffOn_extChartAt_symm q))
  have hWs : ContDiffOn ℝ ∞ W K :=
    ((hrate.mono hKt).inv fun w hw => (hball hw).2.ne').smul
      ((Rearrange.contDiffOn_chartVector hsm q).mono hKt)
  obtain ⟨L, hL⟩ := hWs.exists_lipschitzOnWith (by simp) hKv hKc
  have hinner : ∀ (z : c.total) (hz : f z = η), Tendsto (fun t => S.Φ t z) atTop (𝓝 q) →
      ∀ᶠ t in atTop, S.Φ t z ∈ φ.source ∧ φ (S.Φ t z) ∈ Metric.ball (φ q) r := by
    intro z _ hz
    have h₁ : ∀ᶠ w in 𝓝 q, w ∈ φ.source := extChartAt_source_mem_nhds q
    have h₂ : ∀ᶠ w in 𝓝 q, φ w ∈ Metric.ball (φ q) r :=
      (continuousAt_extChartAt q).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    exact (hz.eventually h₁).and (hz.eventually h₂)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hinner y hy h).and (hinner y' hy' h'))
  have hlim : ∀ z : c.total, Tendsto (fun t => S.Φ t z) atTop (𝓝 q) →
      Tendsto (fun t => f (S.Φ t z)) atTop (𝓝 1) := fun z hz =>
    hq ▸ (f.contMDiff.continuous.tendsto q).comp hz
  have hzc : ∀ z : c.total, f z = η → z ∉ f.criticalPoints := fun z hz hc =>
    (hcrit z hc).ne hz
  have hzI : ∀ z : c.total, f z = η → f z ∈ Ioo (0 : ℝ) 1 := fun z hz => hz ▸ hη
  set u₀ := max (f (S.Φ T y)) (f (S.Φ T y')) with hu₀
  have hu₀1 : u₀ < 1 :=
    max_lt (S.value_mem_Ioo (hzI y hy) T).2 (S.value_mem_Ioo (hzI y' hy') T).2
  have key : ∀ (z : c.total), f z = η → Tendsto (fun t => S.Φ t z) atTop (𝓝 q) →
      (∀ t, T ≤ t → S.Φ t z ∈ φ.source ∧ φ (S.Φ t z) ∈ Metric.ball (φ q) r) →
      f (S.Φ T z) ≤ u₀ →
      ∃ (σ : ℝ → ℝ) (w : ℝ → cobordismSpace (k + 1)), ContinuousOn w (Icc u₀ 1) ∧
        (∀ v ∈ Ioc u₀ 1, HasDerivWithinAt w (W (w v)) (Iic v) v) ∧
        (∀ v ∈ Ioc u₀ 1, w v ∈ K) ∧ w 1 = φ q ∧ S.Φ (σ u₀) z ∈ φ.source ∧
        w u₀ = φ (S.Φ (σ u₀) z) := by
    intro z hz hzq hzT hzu
    set g : ℝ → ℝ := fun t => f (S.Φ t z) with hg
    have hgm : StrictMono g := S.strictMono_value (hzI z hz) (hzc z hz)
    have hgc : Continuous g := f.contMDiff.continuous.comp (S.continuous_time z)
    set σ := Function.invFun g with hσ
    have hσg (t : ℝ) : σ (g t) = t := leftInverse_invFun hgm.injective t
    have hsurj (v : ℝ) (hv : g T ≤ v) (hv1 : v < 1) : ∃ t, T ≤ t ∧ g t = v := by
      obtain ⟨b, hb, hTb⟩ := (((hlim z hzq).eventually_const_lt hv1).and
        (eventually_ge_atTop T)).exists
      obtain ⟨t, ht, htv⟩ := intermediate_value_Icc hTb hgc.continuousOn ⟨hv, hb.le⟩
      exact ⟨t, ht.1, htv⟩
    have hgσ (v : ℝ) (hv : g T ≤ v) (hv1 : v < 1) : g (σ v) = v ∧ T ≤ σ v := by
      obtain ⟨t, ht, rfl⟩ := hsurj v hv hv1
      rw [hσg]
      exact ⟨rfl, ht⟩
    have hu₀m : g T ≤ u₀ := hzu
    set w : ℝ → cobordismSpace (k + 1) := fun v => if v < 1 then φ (S.Φ (σ v) z) else φ q with hw
    have hmem (v : ℝ) (hv : u₀ ≤ v) (hv1 : v < 1) : S.Φ (σ v) z ∈ φ.source ∧ w v ∈ K := by
      have ht := (hgσ v (hu₀m.trans hv) hv1).2
      refine ⟨(hzT _ ht).1, ?_⟩
      rw [hw]
      simp only [ite_eq_left hv1]
      refine ⟨Metric.ball_subset_closedBall (hzT _ ht).2, ?_⟩
      exact extChartAt_target_subset_range q (φ.map_source (hzT _ ht).1)
    have hσt : Tendsto σ (𝓝[<] 1) atTop := by
      refine tendsto_atTop.2 fun b => ?_
      have hb : g (max b T) < 1 := (S.value_mem_Ioo (hzI z hz) _).2
      filter_upwards [Ioo_mem_nhdsLT hb] with v hv
      have hvT : g T ≤ v := (hgm.monotone (le_max_right b T)).trans hv.1.le
      have h₁ := (hgσ v hvT hv.2).1
      exact (le_max_left b T).trans (hgm.le_iff_le.1 (h₁.symm ▸ hv.1.le))
    have hwlim : Tendsto w (𝓝[<] 1) (𝓝 (φ q)) := by
      refine Tendsto.congr' ?_ ((continuousAt_extChartAt q).tendsto.comp (hzq.comp hσt))
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [hw]
      simp only [ite_eq_left (show v < 1 from hv), comp_apply]
      rfl
    have hderiv (v : ℝ) (hv : g T < v) (hv1 : v < 1) : HasDerivAt w (W (w v)) v := by
      have hv' := hgσ v hv.le hv1
      have ht := hzT _ hv'.2
      have hσc : ContinuousAt σ v := by
        refine Metric.tendsto_nhds_nhds.2 fun ε hε => ?_
        set t := σ v with htdef
        have h₁ : g (t - ε) < v := hv'.1 ▸ hgm (by linarith)
        have h₂ : v < g (t + ε) := hv'.1 ▸ hgm (by linarith)
        have h₃ : Ioo (g (t - ε)) (g (t + ε)) ∈ 𝓝 v := Ioo_mem_nhds h₁ h₂
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 h₃
        refine ⟨δ, hδ, fun a ha => ?_⟩
        have ha' := hsub ha
        obtain ⟨s, hs, hsa⟩ := intermediate_value_Ioo (by linarith) hgc.continuousOn ha'
        rw [← hsa, hσg, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hgd (t : ℝ) : HasDerivAt g
          (f (S.Φ t z) * (1 - f (S.Φ t z)) * gradientRate ξ (S.Φ t z)) t :=
        S.hasDerivAt_value z t
      have hsp : 0 < f (S.Φ (σ v) z) * (1 - f (S.Φ (σ v) z)) :=
        mul_pos (S.value_mem_Ioo (hzI z hz) _).1 (sub_pos.2 (S.value_mem_Ioo (hzI z hz) _).2)
      have hrp : 0 < gradientRate ξ (S.Φ (σ v) z) :=
        gradientRate_pos (S.notMem_criticalPoints (hzc z hz) _)
      have hσd : HasDerivAt σ (f (S.Φ (σ v) z) * (1 - f (S.Φ (σ v) z)) *
          gradientRate ξ (S.Φ (σ v) z))⁻¹ v := by
        refine HasDerivAt.of_local_left_inverse hσc (hgd (σ v)) (mul_pos hsp hrp).ne' ?_
        filter_upwards [Ioo_mem_nhds hv hv1] with a ha
        exact (hgσ a ha.1.le ha.2).1
      have hφd := S.hasDerivAt_comp (G := φ) (x := z) (t := σ v)
        (mdifferentiableAt_extChartAt (by
          rw [← extChartAt_source (I := IM)]
          exact ht.1))
      have hcomp := hφd.scomp v hσd
      have heq : w =ᶠ[𝓝 v] (fun s => φ (S.Φ s z)) ∘ σ := by
        filter_upwards [Iio_mem_nhds hv1] with a ha
        rw [hw]
        exact ite_eq_left ha
      refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
      have hwv : w v = φ (S.Φ (σ v) z) := by
        rw [hw]
        exact ite_eq_left hv1
      have hback : φ.symm (w v) = S.Φ (σ v) z := by rw [hwv, φ.left_inv ht.1]
      have hcv : Rearrange.chartVector ξ.toFun q (w v) =
          (show cobordismSpace (k + 1) from
            mfderiv IM 𝓘(ℝ, cobordismSpace (k + 1)) φ (S.Φ (σ v) z)
              (ξ.toFun (S.Φ (σ v) z))) := by
        unfold Rearrange.chartVector
        change (show cobordismSpace (k + 1) from mfderiv IM 𝓘(ℝ, cobordismSpace (k + 1)) φ
          (φ.symm (w v)) (ξ.toFun (φ.symm (w v)))) = _
        rw [hback]
      rw [hW]
      simp only
      rw [hback, hcv]
      erw [smul_smul]
      congr 1
      field_simp
      exact div_self hsp.ne'
    have hwc : ContinuousOn w (Icc u₀ 1) := by
      intro v hv
      rcases hv.2.lt_or_eq with hv1 | rfl
      · have hvT : g T ≤ v := hu₀m.trans hv.1
        rcases hvT.lt_or_eq with hlt | heqv
        · exact (hderiv v hlt hv1).continuousAt.continuousWithinAt
        have hv' := hgσ v hvT hv1
        have hσv : σ v = T := by rw [← heqv, hσg]
        have hcont : ContinuousWithinAt σ (Icc u₀ 1) v := by
          refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
          have h₁ : g (T - ε) < v := heqv ▸ hgm (by linarith)
          have h₂ : v < g (T + ε) := heqv ▸ hgm (by linarith)
          obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (Ioo_mem_nhds h₁ h₂)
          refine ⟨δ, hδ, fun a _ ha => ?_⟩
          have ha' := hsub ha
          obtain ⟨s, hs, hsa⟩ := intermediate_value_Ioo (by linarith) hgc.continuousOn ha'
          rw [← hsa, hσg, hσv, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hφc : ContinuousAt (fun s => φ (S.Φ s z)) (σ v) := by
          refine ContinuousAt.comp ?_ (S.continuous_time z).continuousAt
          exact continuousAt_extChartAt' (hzT _ hv'.2).1
        have := hφc.comp_continuousWithinAt hcont
        refine this.congr_of_eventuallyEq ?_ (ite_eq_left hv1)
        refine nhdsWithin_le_nhds ((eventually_lt_nhds hv1).mono fun a ha => ?_)
        exact ite_eq_left ha
      · have hIio : Tendsto w (𝓝[<] 1) (𝓝 (w 1)) := by
          have : w 1 = φ q := ite_eq_right (lt_irrefl 1)
          rw [this]
          exact hwlim
        refine (continuousWithinAt_Iio_iff_Iic.1 hIio).mono fun a ha => ha.2
    have hw1 : w 1 = φ q := ite_eq_right (lt_irrefl 1)
    refine ⟨σ, w, hwc, fun v hv => ?_, fun v hv => ?_, hw1, (hmem u₀ le_rfl hu₀1).1,
      ite_eq_left hu₀1⟩
    · rcases hv.2.lt_or_eq with hv1 | rfl
      · exact (hderiv v (hu₀m.trans_lt hv.1) hv1).hasDerivWithinAt
      have hWc : ContinuousWithinAt W K (φ q) :=
        hWs.continuousOn _ ⟨Metric.mem_closedBall_self hr.le,
          extChartAt_target_subset_range q hqt⟩
      have hwK : Tendsto w (𝓝[<] 1) (𝓝[K] (φ q)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨hwlim, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hu₀1] with a ha
        exact (hmem a ha.1.le ha.2).2
      refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo u₀ 1)
        (fun a ha => (hderiv a (hu₀m.trans_lt ha.1) ha.2).differentiableAt.differentiableWithinAt)
        ?_ (Ioo_mem_nhdsLT hu₀1) ?_
      · exact (hwc 1 ⟨hu₀1.le, le_rfl⟩).mono (Ioo_subset_Icc_self)
      · rw [hw1]
        refine Tendsto.congr' ?_ (hWc.tendsto.comp hwK)
        filter_upwards [Ioo_mem_nhdsLT hu₀1] with a ha
        exact ((hderiv a (hu₀m.trans_lt ha.1) ha.2).deriv).symm
    · rcases hv.2.lt_or_eq with hv1 | rfl
      · exact (hmem v hv.1.le hv1).2
      rw [hw1]
      exact ⟨Metric.mem_closedBall_self hr.le, extChartAt_target_subset_range q hqt⟩
  obtain ⟨σ, w, hwc, hwd, hwK, hw1, hws, hw0⟩ :=
    key y hy h (fun t ht => (hT t ht).1) (le_max_left _ _)
  obtain ⟨σ', w', hwc', hwd', hwK', hw1', hws', hw0'⟩ :=
    key y' hy' h' (fun t ht => (hT t ht).2) (le_max_right _ _)
  have heq : EqOn w w' (Icc u₀ 1) :=
    ODE_solution_unique_of_mem_Icc_left (v := fun _ => W) (s := fun _ => K) (K := L)
      (fun _ _ => hL) hwc hwd hwK hwc' hwd' hwK' (hw1.trans hw1'.symm)
  have h₀ := heq ⟨le_rfl, hu₀1.le⟩
  rw [hw0, hw0'] at h₀
  exact S.eq_of_apply_eq hη hcrit hy hy' (φ.injOn hws hws' h₀)

include S in
theorem exists_collar (hη : η ∈ Ioo (0 : ℝ) 1) (hcrit : ∀ p ∈ f.criticalPoints, f p < η) :
    ∃ Ψ : C({y : c.total // f y = η} × unitInterval, c.total), Injective Ψ ∧ range Ψ = f ⁻¹' Ici η ∧
      (∀ y s, f (Ψ (y, s)) = 1 ↔ s = 1) ∧ ∀ y, Ψ (y, 0) = y.1 := by
  set IM := cobordismModel (k + 1) with hIM
  have : CompactSpace {y : c.total // f y = η} :=
    isCompact_iff_compactSpace.1 (isClosed_eq f.contMDiff.continuous continuous_const).isCompact
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := IM) (M := c.total)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x : c.total,
      ‖(show EuclideanSpace ℝ (Fin n) from
        mfderiv IM 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x (ξ.toFun x))‖ ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_mfderiv_field ξ he).continuousOn
    exact ⟨M, fun x => hM x (mem_univ x)⟩
  obtain ⟨κ, hκ, hrate⟩ := S.exists_rate hη.1 hcrit
  set C : ℝ := max M 0 / κ with hC
  have hC0 : 0 ≤ C := div_nonneg (le_max_right _ _) hκ.le
  have htail (y : {y : c.total // f y = η}) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      ‖e (S.Φ b y.1) - e (S.Φ a y.1)‖ ≤ C * Real.exp (-(κ * a)) := by
    have hd (t : ℝ) := S.hasDerivAt_comp (G := e) (x := y.1) (t := t)
      ((he _).mdifferentiableAt (by simp))
    have hB (t : ℝ) : HasDerivAt (fun t => C * (Real.exp (-(κ * a)) - Real.exp (-(κ * t))))
        (C * -(Real.exp (-(κ * t)) * -(κ * 1))) t :=
      (((hasDerivAt_id t).const_mul κ).neg.exp.const_sub _).const_mul C
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := a) (b := b)
      (f := fun t => e (S.Φ t y.1) - e (S.Φ a y.1))
      (fun t _ => ((hd t).sub_const _).continuousAt.continuousWithinAt)
      (fun t _ => ((hd t).sub_const _).hasDerivWithinAt)
      (by simp) hB (fun t ht => by
        have h0 : 0 ≤ t := ha.trans ht.1
        have h1 := hrate y.1 y.2.ge t h0
        have h2 := (f.mem_Icc (S.Φ t y.1))
        rw [norm_smul, Real.norm_of_nonneg (speed_nonneg _)]
        have h3 : f (S.Φ t y.1) * (1 - f (S.Φ t y.1)) ≤ Real.exp (-(κ * t)) :=
          (mul_le_of_le_one_left (sub_nonneg.2 h2.2) h2.2).trans h1
        refine (mul_le_mul h3 ((hM _).trans (le_max_left M 0)) (norm_nonneg _)
          (Real.exp_pos _).le).trans_eq ?_
        rw [hC]
        field_simp) (right_mem_Icc.2 hab)
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hC0)
  have hdecay : Tendsto (fun a => C * Real.exp (-(κ * a))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  have hex (y : {y : c.total // f y = η}) :
      ∃ l, Tendsto (fun t => e (S.Φ t y.1)) atTop (𝓝 l) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
    obtain ⟨a, ha, ha0⟩ := ((hdecay.eventually_lt_const (half_pos hε)).and
      (eventually_ge_atTop 0)).exists
    refine ⟨_, image_mem_map (Ici_mem_atTop a), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have h₁ := (htail y ha0 hs).trans_lt ha
    have h₂ := (htail y ha0 ht).trans_lt ha
    rw [← dist_eq_norm] at h₁ h₂
    exact (dist_triangle_right _ _ (e (S.Φ a y.1))).trans_lt (by linarith)
  choose L hL using hex
  have hLb (y) {a : ℝ} (ha : 0 ≤ a) : ‖L y - e (S.Φ a y.1)‖ ≤ C * Real.exp (-(κ * a)) :=
    le_of_tendsto ((hL y).sub_const _).norm
      ((eventually_ge_atTop a).mono fun t ht => htail y ha ht)
  have hLc : Continuous L := by
    have hu : TendstoUniformly (fun t (y : {y : c.total // f y = η}) => e (S.Φ t y.1)) L atTop := by
      refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
      filter_upwards [hdecay.eventually_lt_const hε, eventually_ge_atTop 0] with t ht ht0 y
      rw [dist_eq_norm]
      exact (hLb y ht0).trans_lt ht
    exact hu.continuous (Eventually.of_forall fun t => (hemb.continuous.comp
      ((S.continuous_point t).comp continuous_subtype_val))).frequently
  set τ : unitInterval → ℝ := fun s => (s : ℝ) / (1 - s) with hτ
  have hτ0 (s : unitInterval) : 0 ≤ τ s := div_nonneg s.2.1 (sub_nonneg.2 s.2.2)
  have hlt {s : unitInterval} (hs : s ≠ 1) : (s : ℝ) < 1 :=
    lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h)
  set g : {y : c.total // f y = η} × unitInterval → EuclideanSpace ℝ (Fin n) :=
    fun p => if p.2 = 1 then L p.1 else e (S.Φ (τ p.2) p.1.1) with hg
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 = 1
    swap
    · have hne : ∀ᶠ q in 𝓝 p, q.2 ≠ (1 : unitInterval) :=
        continuous_snd.continuousAt.eventually (isOpen_ne.mem_nhds hp)
      have hτc : ContinuousAt (fun q : {y : c.total // f y = η} × unitInterval => τ q.2) p :=
        ((continuous_subtype_val.comp continuous_snd).continuousAt).div
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).continuousAt
          (sub_pos.2 (hlt hp)).ne'
      have : ContinuousAt (fun q : {y : c.total // f y = η} × unitInterval => e (S.Φ (τ q.2) q.1.1)) p :=
        hemb.continuous.continuousAt.comp (S.continuous.continuousAt.comp
          (hτc.prodMk (continuous_subtype_val.comp continuous_fst).continuousAt))
      exact this.congr (hne.mono fun q hq => (ite_eq_right hq).symm)
    have hgp : g p = L p.1 := ite_eq_left hp
    rw [ContinuousAt, hgp, tendsto_iff_norm_sub_tendsto_zero]
    set b : {y : c.total // f y = η} × unitInterval → ℝ :=
      fun q => (if q.2 = 1 then 0 else C * Real.exp (-(κ * τ q.2))) + ‖L q.1 - L p.1‖ with hb
    have hbound (q) : ‖g q - L p.1‖ ≤ b q := by
      rw [hb, hg]
      by_cases hq : q.2 = 1
      · simp only [ite_eq_left hq, zero_add, le_refl]
      · simp only [ite_eq_right hq]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (L q.1) _).trans (add_le_add ?_ le_rfl)
        rw [norm_sub_rev]
        exact hLb q.1 (hτ0 _)
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have h₂ : Tendsto (fun q : {y : c.total // f y = η} × unitInterval => ‖L q.1 - L p.1‖) (𝓝 p) (𝓝 0) := by
      have := ((hLc.comp continuous_fst).sub continuous_const (g := fun _ => L p.1)).norm.tendsto p
      simpa using this
    have h₁ : Tendsto (fun q : {y : c.total // f y = η} × unitInterval =>
        if q.2 = 1 then (0 : ℝ) else C * Real.exp (-(κ * τ q.2))) (𝓝 p) (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨A, hA⟩ := eventually_atTop.1 (hdecay.eventually_lt_const hε)
      have hnear : ∀ᶠ q : {y : c.total // f y = η} × unitInterval in 𝓝 p,
          max A 0 / (max A 0 + 1) < (q.2 : ℝ) := by
        refine (continuous_subtype_val.comp continuous_snd).continuousAt.eventually_const_lt ?_
        change _ < (p.2 : ℝ)
        rw [hp, Icc.coe_one, div_lt_one (by positivity)]
        linarith
      filter_upwards [hnear] with q hq
      rw [Real.dist_eq, sub_zero]
      split
      · simpa using hε
      next h =>
        rw [abs_of_nonneg (mul_nonneg hC0 (Real.exp_pos _).le)]
        refine hA _ ((le_max_left A 0).trans ?_)
        rw [hτ]
        rw [le_div_iff₀ (sub_pos.2 (hlt h))]
        rw [div_lt_iff₀ (by positivity)] at hq
        nlinarith
    simpa only [add_zero] using h₁.add h₂
  have hrange (p) : g p ∈ range e := by
    rw [hg]
    dsimp only
    split
    · exact hemb.isClosed_range.mem_of_tendsto (hL _) (Eventually.of_forall fun t => mem_range_self _)
    · exact mem_range_self _
  set h := hemb.isEmbedding.toHomeomorph with hh
  let Ψ : C({y : c.total // f y = η} × unitInterval, c.total) :=
    ⟨fun p => h.symm ⟨g p, hrange p⟩, h.symm.continuous.comp (hgc.subtype_mk _)⟩
  have hΨ (p) : e (Ψ p) = g p := congrArg Subtype.val (h.apply_symm_apply ⟨g p, hrange p⟩)
  have hΨlt (y) {s : unitInterval} (hs : s ≠ 1) : Ψ (y, s) = S.Φ (τ s) y.1 :=
    hemb.injective ((hΨ _).trans (ite_eq_right hs))
  have hΨ1 (y : {y : c.total // f y = η}) : Tendsto (fun t => S.Φ t y.1) atTop (𝓝 (Ψ (y, 1))) := by
    refine hemb.isEmbedding.tendsto_nhds_iff.2 ?_
    rw [hΨ, show g (y, 1) = L y from ite_eq_left rfl]
    exact hL y
  have hyI (y : {y : c.total // f y = η}) : f y.1 ∈ Ioo (0 : ℝ) 1 := y.2.symm ▸ hη
  have hyc (y : {y : c.total // f y = η}) : y.1 ∉ f.criticalPoints := fun hc =>
    (hcrit _ hc).ne y.2
  have hf1 (y : {y : c.total // f y = η}) : f (Ψ (y, 1)) = 1 := by
    have h₁ : Tendsto (fun t => f (S.Φ t y.1)) atTop (𝓝 (f (Ψ (y, 1)))) :=
      (f.contMDiff.continuous.tendsto _).comp (hΨ1 y)
    have h₂ : Tendsto (fun t => 1 - f (S.Φ t y.1)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun t => sub_nonneg.2 (f.mem_Icc _).2)
        ((eventually_ge_atTop 0).mono fun t ht => hrate y.1 y.2.ge t ht) ?_
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
    have h₃ := tendsto_nhds_unique (h₁.const_sub 1) h₂
    linarith
  have hfs (y s) : f (Ψ (y, s)) = 1 ↔ s = 1 := by
    refine ⟨fun h => by_contra fun hs => ?_, fun h => h ▸ hf1 y⟩
    rw [hΨlt y hs] at h
    exact (S.value_mem_Ioo (hyI y) _).2.ne h
  have h0 (y) : Ψ (y, 0) = y.1 := by
    rw [hΨlt y zero_ne_one]
    have : τ 0 = 0 := by rw [hτ]; simp
    rw [this, S.zero]
  have hge (p) : η ≤ f (Ψ p) := by
    obtain ⟨y, s⟩ := p
    by_cases hs : s = 1
    · subst hs
      rw [hf1]
      exact hη.2.le
    rw [hΨlt y hs]
    have := S.monotone_value y.1 (hτ0 s)
    simpa only [S.zero, y.2] using this
  have hinj : Injective Ψ := by
    rintro ⟨y, s⟩ ⟨y', s'⟩ heq
    have hss : s = 1 ↔ s' = 1 := by rw [← hfs y, ← hfs y', heq]
    by_cases hs : s = 1
    · have hs' := hss.1 hs
      subst hs hs'
      have h' := hΨ1 y'
      rw [← heq] at h'
      have : y.1 = y'.1 := S.eq_of_tendsto hη hcrit y.2 y'.2 (hf1 y) (hΨ1 y) h'
      rw [Subtype.ext this]
    have hs' : s' ≠ 1 := fun h => hs (hss.2 h)
    rw [hΨlt y hs, hΨlt y' hs'] at heq
    obtain rfl : y = y' := Subtype.ext (S.eq_of_apply_eq hη hcrit y.2 y'.2 heq)
    have hτe : τ s = τ s' := (S.strictMono_value (hyI y) (hyc y)).injective (congrArg f heq)
    refine Prod.ext rfl (Subtype.ext ?_)
    change (s : ℝ) / (1 - s) = (s' : ℝ) / (1 - s') at hτe
    rw [div_eq_div_iff (sub_pos.2 (hlt hs)).ne' (sub_pos.2 (hlt hs')).ne'] at hτe
    linarith
  refine ⟨Ψ, hinj, Subset.antisymm (range_subset_iff.2 hge) fun x hx => ?_, hfs, h0⟩
  have hcl : IsClosed (range Ψ) := (isCompact_range Ψ.continuous).isClosed
  have hsub : {x | η ≤ f x ∧ f x < 1} ⊆ range Ψ := by
    rintro z ⟨hz, hz1⟩
    obtain ⟨t, ht, htv⟩ := S.exists_hit hη.1 hcrit hz hz1
    have ht1 : 0 < 1 + t := by linarith
    have hs1 : t / (1 + t) < 1 := (div_lt_one ht1).2 (by linarith)
    set s : unitInterval := ⟨t / (1 + t), div_nonneg ht ht1.le, hs1.le⟩ with hs
    have hs' : s ≠ 1 := fun h => hs1.ne (congrArg Subtype.val h)
    have hτs : τ s = t := by
      change t / (1 + t) / (1 - t / (1 + t)) = t
      field_simp
      ring
    refine ⟨(⟨_, htv⟩, s), ?_⟩
    rw [hΨlt _ hs', hτs]
    change S.Φ t (S.Φ (-t) z) = z
    rw [S.add, add_neg_cancel, S.zero]
  rcases (f.mem_Icc x).2.lt_or_eq with hx1 | hx1
  · exact hsub ⟨hx, hx1⟩
  have hxc : x ∉ f.criticalPoints := fun hc => (hcrit x hc).not_ge hx
  refine closure_minimal hsub hcl (mem_closure_iff_frequently.2 ?_)
  intro hev
  have hη1 : ∀ᶠ z in 𝓝 x, η < f z :=
    f.contMDiff.continuous.continuousAt.eventually_const_lt (hx1.symm ▸ hη.2)
  have hconst : f =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [hev, hη1] with z hz hz'
    exact le_antisymm (f.mem_Icc z).2 (not_lt.1 fun h => hz ⟨hz'.le, h⟩)
  refine hxc ?_
  change mfderiv IM 𝓘(ℝ) f x = 0
  rw [hconst.mfderiv_eq, mfderiv_const]
  exact ContinuousLinearMap.comp_zero _

end SpeedFlow

end Novikov.SmoothCobordism.HandleHomology
