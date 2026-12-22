module

public import Novikov.SmoothCobordism.Cancel.Model
public import Novikov.SmoothCobordism.Rearrange.Orbits
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Novikov.SmoothCobordism.Slide.Critical
import Novikov.SmoothCobordism.Extension
import OAI.DifferentialTopology.MorseLemma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

theorem eq_zero_of_hasDerivAt_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {w : ℝ → F} {a : ℝ → ℝ} {a₀ C : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ t, 0 ≤ t → a₀ ≤ a t)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (a t • w t) t) (hC : ∀ t, 0 ≤ t → ‖w t‖ ≤ C)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) : w t₁ = 0 := by
  by_contra h
  have hpos : 0 < ‖w t₁‖ ^ 2 := by
    have := norm_pos_iff.mpr h
    positivity
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * a t * ‖w t‖ ^ 2) t := by
    intro t ht
    refine (hw t ht).norm_sq.congr_deriv ?_
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hmono : MonotoneOn (fun s => ‖w s‖ ^ 2) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (f' := fun t => 2 * a t * ‖w t‖ ^ 2)
      (fun t ht => (hd t (interior_subset (s := Ici (0 : ℝ)) ht)).hasDerivWithinAt)
      fun t ht => ?_
    have := ha₀.trans_le (ha t (interior_subset (s := Ici (0 : ℝ)) ht))
    positivity
  set m := ‖w t₁‖ ^ 2
  have hlin : MonotoneOn (fun s => ‖w s‖ ^ 2 - 2 * a₀ * m * s) (Ici t₁) := by
    have hd' : ∀ t, t₁ ≤ t → HasDerivAt (fun s => ‖w s‖ ^ 2 - 2 * a₀ * m * s)
        (2 * a t * ‖w t‖ ^ 2 - 2 * a₀ * m) t := fun t ht =>
      ((hd t (ht₁.trans ht)).sub ((hasDerivAt_id t).const_mul (2 * a₀ * m))).congr_deriv
        (by rw [mul_one])
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₁)
      (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
      (f' := fun t => 2 * a t * ‖w t‖ ^ 2 - 2 * a₀ * m)
      (fun t ht => (hd' t (interior_subset (s := Ici t₁) ht)).hasDerivWithinAt) fun t ht => ?_
    have ht' : t₁ ≤ t := interior_subset (s := Ici t₁) ht
    have h1 : m ≤ ‖w t‖ ^ 2 := hmono ht₁ (ht₁.trans ht') ht'
    have h2 := ha t (ht₁.trans ht')
    have : a₀ * m ≤ a t * ‖w t‖ ^ 2 := mul_le_mul h2 h1 (sq_nonneg _) (ha₀.le.trans h2)
    linarith
  set t₂ := t₁ + (C ^ 2 + 1) / (2 * a₀ * m) with ht₂
  have hm : 0 < 2 * a₀ * m := by positivity
  have h12 : t₁ ≤ t₂ := le_add_of_nonneg_right (div_nonneg (by positivity) hm.le)
  have h := hlin self_mem_Ici h12 h12
  have e : 2 * a₀ * m * t₂ = 2 * a₀ * m * t₁ + (C ^ 2 + 1) := by
    rw [ht₂, mul_add, mul_div_cancel₀ _ hm.ne']
  have hb : ‖w t₂‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hC t₂ (ht₁.trans h12)) 2
  have : 0 ≤ m := hpos.le
  simp only [e] at h
  change m - 2 * a₀ * m * t₁ ≤ _ at h
  linarith

theorem tendsto_of_hasDerivAt_neg_smul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {w : ℝ → F} {a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ t, 0 ≤ t → a₀ ≤ a t) (hw : ∀ t, 0 ≤ t → HasDerivAt w (-(a t) • w t) t) :
    Tendsto (fun t => ‖w t‖ ^ 2) atTop (𝓝 0) := by
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun s => ‖w s‖ ^ 2 * Real.exp (2 * a₀ * s))
      ((2 * a₀ - 2 * a t) * ‖w t‖ ^ 2 * Real.exp (2 * a₀ * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => ‖w s‖ ^ 2) (-(2 * a t) * ‖w t‖ ^ 2) t := by
      refine (hw t ht).norm_sq.congr_deriv ?_
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    have h2 : HasDerivAt (fun s => Real.exp (2 * a₀ * s))
        (Real.exp (2 * a₀ * t) * (2 * a₀)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * a₀)).exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun s => ‖w s‖ ^ 2 * Real.exp (2 * a₀ * s)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (f' := fun t => (2 * a₀ - 2 * a t) * ‖w t‖ ^ 2 * Real.exp (2 * a₀ * t))
      (fun t ht => (hd t (interior_subset (s := Ici (0 : ℝ)) ht)).hasDerivWithinAt)
      fun t ht => ?_
    have h := ha t (interior_subset (s := Ici (0 : ℝ)) ht)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (Real.exp_pos _).le
  have hb : ∀ t, 0 ≤ t → ‖w t‖ ^ 2 ≤ ‖w 0‖ ^ 2 * Real.exp (-(2 * a₀ * t)) := by
    intro t ht
    have h := hanti self_mem_Ici ht ht
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h
  have hlim : Tendsto (fun t => ‖w 0‖ ^ 2 * Real.exp (-(2 * a₀ * t))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * a₀))).const_mul (‖w 0‖ ^ 2)
    rwa [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hb t ht

theorem false_of_deriv_le_neg {h h' : ℝ → ℝ} {T c lo : ℝ} (hc : 0 < c)
    (hd : ∀ t, T ≤ t → HasDerivAt h (h' t) t) (hle : ∀ t, T ≤ t → h' t ≤ -c)
    (hlo : ∀ t, T ≤ t → lo ≤ h t) : False := by
  have hanti : AntitoneOn (fun s => h s + c * s) (Ici T) := by
    have hd' : ∀ t, T ≤ t → HasDerivAt (fun s => h s + c * s) (h' t + c) t := fun t ht =>
      ((hd t ht).add ((hasDerivAt_id t).const_mul c)).congr_deriv (by rw [mul_one])
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun t ht => (hd' t ht).continuousAt.continuousWithinAt) (f' := fun t => h' t + c)
      (fun t ht => (hd' t (interior_subset (s := Ici T) ht)).hasDerivWithinAt) fun t ht => ?_
    have := hle t (interior_subset (s := Ici T) ht)
    linarith
  set t₂ := T + (|h T - lo| + 1) / c with ht₂
  have h12 : T ≤ t₂ := le_add_of_nonneg_right (div_nonneg (by positivity) hc.le)
  have hh := hanti self_mem_Ici h12 h12
  have e : c * t₂ = c * T + (|h T - lo| + 1) := by
    rw [ht₂, mul_add, mul_div_cancel₀ _ hc.ne']
  have := hlo t₂ h12
  have := le_abs_self (h T - lo)
  simp only [e] at hh
  linarith

def box (l m : ℕ) (r : ℝ) : Set (Model l m) :=
  Icc (-r) (1 + r) ×ˢ closedBall 0 r

def openBox (l m : ℕ) (r : ℝ) : Set (Model l m) :=
  Ioo (-r) (1 + r) ×ˢ ball 0 r

theorem openBox_subset_box (l m : ℕ) (r : ℝ) : openBox l m r ⊆ box l m r :=
  prod_mono Ioo_subset_Icc_self ball_subset_closedBall

theorem isOpen_openBox (l m : ℕ) (r : ℝ) : IsOpen (openBox l m r) :=
  isOpen_Ioo.prod isOpen_ball

theorem isCompact_box (l m : ℕ) (r : ℝ) : IsCompact (box l m r) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem segment_subset_openBox (l m : ℕ) {r : ℝ} (hr : 0 < r) : segment l m ⊆ openBox l m r := by
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, mem_ball_self hr⟩

theorem box_mono (l m : ℕ) {r r' : ℝ} (h : r ≤ r') : box l m r ⊆ box l m r' :=
  prod_mono (Icc_subset_Icc (neg_le_neg h) (by linarith)) (closedBall_subset_closedBall h)

theorem exists_box_subset {l m : ℕ} {O : Set (Model l m)} (hO : IsOpen O)
    (h : segment l m ⊆ O) : ∃ r > (0 : ℝ), box l m r ⊆ O := by
  obtain ⟨e, he, ht⟩ := (isCompact_segment l m).exists_cthickening_subset_open hO h
  refine ⟨e, he, fun u hu => ht ?_⟩
  obtain ⟨h1, h2⟩ := hu
  refine mem_cthickening_of_dist_le u (max 0 (min u.1 1), 0) e _
    ⟨_, ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, rfl⟩ ?_
  rw [Prod.dist_eq]
  refine max_le ?_ (mem_closedBall.mp h2)
  rw [Real.dist_eq, abs_le]
  rcases le_total u.1 0 with h3 | h3
  · rw [min_eq_left (h3.trans zero_le_one), max_eq_left h3]
    exact ⟨by linarith [h1.1], by linarith⟩
  rcases le_total u.1 1 with h4 | h4
  · rw [min_eq_left h4, max_eq_right h3]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right h4, max_eq_right zero_le_one]
    exact ⟨by linarith, by linarith [h1.2]⟩

theorem not_forall_mem_box {l m : ℕ} {v : ℝ → ℝ} (hv : Continuous v)
    (hneg : ∀ s, s < 0 ∨ 1 < s → v s < 0) {α β : ℝ → ℝ} (hα : Continuous α)
    (hα0 : ∀ s, 0 ≤ α s) (hα1 : ∀ s ∈ Icc (0 : ℝ) 1, α s = 1) {d : ℝ} (hd : 0 < d)
    (hβ : ∀ w, w ≤ d → β w = 1) {M r : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Icc (-r) (1 + r), v s < M)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u : ℝ → Model l m} {a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ∀ t, 0 ≤ t → a₀ ≤ a t)
    (hu : ∀ t, 0 ≤ t → HasDerivAt u ((σ * a t) • (modelField v (u t) -
      (M * (α (u t).1 * β (‖(u t).2.1‖ ^ 2 + ‖(u t).2.2‖ ^ 2))) • ((1 : ℝ), 0))) t)
    (hbox : ∀ t, 0 ≤ t → u t ∈ box l m r) : False := by
  have hs : ∀ t, 0 ≤ t → HasDerivAt (fun t => (u t).1) (σ * a t * (v (u t).1 -
      M * (α (u t).1 * β (‖(u t).2.1‖ ^ 2 + ‖(u t).2.2‖ ^ 2)))) t := by
    intro t ht
    refine ((ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivAt t (hu t ht)).congr_deriv ?_
    change σ * a t * (v (u t).1 -
      M * (α (u t).1 * β (‖(u t).2.1‖ ^ 2 + ‖(u t).2.2‖ ^ 2)) * 1) = _
    rw [mul_one]
  have hy : ∀ t, 0 ≤ t → HasDerivAt (fun t => (u t).2.1) (-(σ * a t) • (u t).2.1) t := by
    intro t ht
    refine (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt.comp_hasDerivAt
      t (hu t ht)).congr_deriv ?_
    change (σ * a t) • (-(u t).2.1 - _ • (0 : EuclideanSpace ℝ (Fin l))) = _
    rw [smul_zero, sub_zero, smul_neg, neg_smul]
  have hz : ∀ t, 0 ≤ t → HasDerivAt (fun t => (u t).2.2) ((σ * a t) • (u t).2.2) t := by
    intro t ht
    refine (((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt.comp_hasDerivAt
      t (hu t ht)).congr_deriv ?_
    change (σ * a t) • ((u t).2.2 - _ • (0 : EuclideanSpace ℝ (Fin m))) = _
    rw [smul_zero, sub_zero]
  have hnorm : ∀ t, 0 ≤ t → ‖(u t).2‖ ≤ r := fun t ht =>
    mem_closedBall_zero_iff.mp (hbox t ht).2
  obtain ⟨c, hc, hcs⟩ : ∃ c > (0 : ℝ), ∀ s ∈ Icc (-r) (1 + r), v s - M * α s ≤ -c := by
    have hne : (Icc (-r) (1 + r)).Nonempty := ⟨_, (hbox 0 le_rfl).1⟩
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
      (hv.sub (continuous_const.mul hα)).continuousOn
    refine ⟨-(v s₀ - M * α s₀), neg_pos.mpr ?_, fun s hs => by rw [neg_neg]; exact hmax hs⟩
    by_cases h : s₀ ∈ Icc (0 : ℝ) 1
    · rw [hα1 _ h, mul_one, sub_neg]
      exact hM _ hs₀
    have h' : v s₀ < 0 := by
      refine hneg _ ?_
      rcases not_and_or.mp h with h | h
      · exact Or.inl (not_le.mp h)
      · exact Or.inr (not_le.mp h)
    have := mul_nonneg hM0 (hα0 s₀)
    linarith
  have key : ∀ (g dec : ℝ → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ t, t₀ ≤ t → g t = 0) →
      (∀ t, t₀ ≤ t → dec t ≤ d) →
      (∀ t, 0 ≤ t → g t + dec t = ‖(u t).2.1‖ ^ 2 + ‖(u t).2.2‖ ^ 2) → False := by
    intro g dec t₀ ht₀ hg hdec hsum
    have hβ1 : ∀ t, t₀ ≤ t → β (‖(u t).2.1‖ ^ 2 + ‖(u t).2.2‖ ^ 2) = 1 := fun t ht => by
      refine hβ _ ?_
      rw [← hsum t (ht₀.trans ht), hg t ht, zero_add]
      exact hdec t ht
    have hs' : ∀ t, t₀ ≤ t → HasDerivAt (fun t => σ * (u t).1)
        (σ * (σ * a t * (v (u t).1 - M * α (u t).1))) t := fun t ht => by
      have h := (hs t (ht₀.trans ht)).const_mul σ
      rwa [hβ1 t ht, mul_one] at h
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine false_of_deriv_le_neg (h := fun t => σ * (u t).1) (c := a₀ * c) (T := t₀)
      (lo := -(|r| + |1 + r|)) (mul_pos ha₀ hc) hs' (fun t ht => ?_) (fun t ht => ?_)
    · have h1 := hcs _ (hbox t (ht₀.trans ht)).1
      have h2 := ha t (ht₀.trans ht)
      rw [show σ * (σ * a t * (v (u t).1 - M * α (u t).1)) =
        σ * σ * (a t * (v (u t).1 - M * α (u t).1)) by ring, hσσ, one_mul]
      have := mul_le_mul h2 (show c ≤ -(v (u t).1 - M * α (u t).1) by linarith) hc.le
        (ha₀.le.trans h2)
      linarith
    · have h1 := (hbox t (ht₀.trans ht)).1
      have h2 : |(u t).1| ≤ |r| + |1 + r| := by
        rw [abs_le]
        have := le_abs_self r
        have := le_abs_self (1 + r)
        have := abs_nonneg r
        have := abs_nonneg (1 + r)
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have h3 : |σ * (u t).1| ≤ |r| + |1 + r| := by
        rw [abs_mul, show |σ| = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
        exact h2
      exact (abs_le.mp h3).1
  have small : ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (w : ℝ → F),
      Tendsto (fun t => ‖w t‖ ^ 2) atTop (𝓝 0) →
        ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ‖w t‖ ^ 2 ≤ d := by
    intro F _ _ w hw
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hw.eventually (Iic_mem_nhds hd))
    exact ⟨max 0 t₀, le_max_left _ _, fun t ht => ht₀ t ((le_max_right _ _).trans ht)⟩
  rcases hσ with h1 | h1
  · have hz0 : ∀ t, 0 ≤ t → (u t).2.2 = 0 := fun t ht =>
      eq_zero_of_hasDerivAt_norm_sq (w := fun t => (u t).2.2) (a := a) (C := r) ha₀ ha
        (fun s hs => by simpa only [h1, one_mul] using hz s hs)
        (fun s hs => (norm_snd_le _).trans (hnorm s hs)) ht
    have hy0 := tendsto_of_hasDerivAt_neg_smul (w := fun t => (u t).2.1) (a := a) ha₀ ha
      (fun s hs => by simpa only [h1, one_mul] using hy s hs)
    obtain ⟨t₀, ht₀, hsm⟩ := small _ hy0
    refine key (fun t => ‖(u t).2.2‖ ^ 2) (fun t => ‖(u t).2.1‖ ^ 2) t₀ ht₀ (fun t ht => ?_) hsm
      fun t _ => add_comm _ _
    rw [hz0 t (ht₀.trans ht), norm_zero, zero_pow two_ne_zero]
  · have hy0 : ∀ t, 0 ≤ t → (u t).2.1 = 0 := fun t ht =>
      eq_zero_of_hasDerivAt_norm_sq (w := fun t => (u t).2.1) (a := a) (C := r) ha₀ ha
        (fun s hs => by simpa only [h1, neg_one_mul, neg_neg] using hy s hs)
        (fun s hs => (norm_fst_le _).trans (hnorm s hs)) ht
    have hz0 := tendsto_of_hasDerivAt_neg_smul (w := fun t => (u t).2.2) (a := a) ha₀ ha
      (fun s hs => by simpa only [h1, neg_one_mul] using hz s hs)
    obtain ⟨t₀, ht₀, hsm⟩ := small _ hz0
    refine key (fun t => ‖(u t).2.1‖ ^ 2) (fun t => ‖(u t).2.2‖ ^ 2) t₀ ht₀ (fun t ht => ?_) hsm
      fun t _ => rfl
    rw [hy0 t (ht₀.trans ht), norm_zero, zero_pow two_ne_zero]

theorem exists_gt_of_flows {W : Type*} [TopologicalSpace W] {Ψ₁ Ψ₂ : ℝ → W → W}
    {φ : W → ℝ} {Kc U₀ : Set W} {lo hi : ℝ} (hKc : IsClosed Kc) (hKU : Kc ⊆ U₀)
    (hcont : ∀ x, Continuous fun t => Ψ₂ t x)
    (h₂ : ∀ s t x, Ψ₂ s (Ψ₂ t x) = Ψ₂ (s + t) x)
    (agree : ∀ z T, 0 ≤ T → (∀ s ∈ Ioo 0 T, Ψ₂ s z ∉ Kc) → ∀ s ∈ Icc 0 T, Ψ₂ s z = Ψ₁ s z)
    (safe : ∀ z ∈ Kc, ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → Ψ₁ t₂ z ∈ Kc → Ψ₁ t₁ z ∈ U₀)
    (leave : ∀ x, ∃ t, 0 ≤ t ∧ Ψ₂ t x ∉ U₀) (mono : ∀ x, Monotone fun t => φ (Ψ₁ t x))
    (h₁0 : ∀ x, Ψ₁ 0 x = x) (hlo : ∀ z ∈ Kc, lo ≤ φ z)
    (dich : ∀ y, lo ≤ φ y → (∀ t, 0 ≤ t → φ (Ψ₁ t y) ≤ hi) → ∃ t, 0 ≤ t ∧ Ψ₁ t y ∈ Kc)
    (x : W) (hx : lo ≤ φ x) : ∃ t, 0 ≤ t ∧ hi < φ (Ψ₂ t x) := by
  by_contra hcon
  have hb : ∀ t, 0 ≤ t → φ (Ψ₂ t x) ≤ hi := fun t ht =>
    not_lt.mp fun h => hcon ⟨t, ht, h⟩
  by_cases hA : ∀ t, 0 ≤ t → Ψ₂ t x ∉ Kc
  · have he : ∀ t, 0 ≤ t → Ψ₂ t x = Ψ₁ t x := fun t ht =>
      agree x t ht (fun s hs => hA s hs.1.le) t ⟨ht, le_rfl⟩
    obtain ⟨t, ht, hm⟩ := dich x hx fun t ht => he t ht ▸ hb t ht
    exact hA t ht (he t ht ▸ hm)
  obtain ⟨t₀, ht₀, hm₀⟩ : ∃ t₀, 0 ≤ t₀ ∧ Ψ₂ t₀ x ∈ Kc := by
    by_contra h
    exact hA fun t ht hm => h ⟨t, ht, hm⟩
  obtain ⟨d, hd0, hd⟩ := leave (Ψ₂ t₀ x)
  rw [h₂] at hd
  set t₁ := d + t₀
  have h01 : t₀ ≤ t₁ := le_add_of_nonneg_left hd0
  have hcl : IsClosed {s | Ψ₂ s x ∈ Kc} := hKc.preimage (hcont x)
  have hS₁ : IsCompact (Icc t₀ t₁ ∩ {s | Ψ₂ s x ∈ Kc}) := isCompact_Icc.inter_right hcl
  obtain ⟨ta, hta, htamax⟩ := hS₁.exists_isGreatest ⟨t₀, left_mem_Icc.mpr h01, hm₀⟩
  have hta1 : ta < t₁ := lt_of_le_of_ne hta.1.2 fun e => hd (hKU (e ▸ hta.2))
  have orbit : ∀ s, Ψ₂ s (Ψ₂ ta x) = Ψ₂ (s + ta) x := fun s => h₂ _ _ _
  have after : ∀ t, t₁ ≤ t → Ψ₂ t x ∉ Kc := by
    intro t ht hm
    have hS₂ : IsCompact (Icc t₁ t ∩ {s | Ψ₂ s x ∈ Kc}) := isCompact_Icc.inter_right hcl
    obtain ⟨tb, htb, htbmin⟩ := hS₂.exists_isLeast ⟨t, right_mem_Icc.mpr ht, hm⟩
    have h1b : t₁ < tb := lt_of_le_of_ne htb.1.1 fun e => hd (hKU (e ▸ htb.2))
    have out : ∀ s ∈ Ioo 0 (tb - ta), Ψ₂ s (Ψ₂ ta x) ∉ Kc := by
      intro s hs hm
      rw [orbit] at hm
      rcases le_or_gt (s + ta) t₁ with h | h
      · have := htamax ⟨⟨by linarith [hta.1.1, hs.1], h⟩, hm⟩
        linarith [hs.1]
      · have := htbmin ⟨⟨h.le, by linarith [htb.1.2, hs.2]⟩, hm⟩
        linarith [hs.2]
    have he := agree (Ψ₂ ta x) (tb - ta) (by linarith) out
    have e₁ : Ψ₁ (t₁ - ta) (Ψ₂ ta x) = Ψ₂ t₁ x := by
      rw [← he (t₁ - ta) ⟨by linarith, by linarith⟩, orbit, sub_add_cancel]
    have e₂ : Ψ₁ (tb - ta) (Ψ₂ ta x) = Ψ₂ tb x := by
      rw [← he (tb - ta) ⟨by linarith, le_rfl⟩, orbit, sub_add_cancel]
    exact hd (e₁ ▸ safe _ hta.2 (t₁ - ta) (tb - ta) (by linarith) (by linarith)
      (e₂.symm ▸ htb.2))
  have he : ∀ s, 0 ≤ s → Ψ₂ s (Ψ₂ t₁ x) = Ψ₁ s (Ψ₂ t₁ x) := fun s hs =>
    agree (Ψ₂ t₁ x) s hs (fun r hr => by
      rw [h₂]
      exact after _ (le_add_of_nonneg_left hr.1.le)) s ⟨hs, le_rfl⟩
  have hlo₁ : lo ≤ φ (Ψ₂ t₁ x) := by
    have out : ∀ s ∈ Ioo 0 (t₁ - ta), Ψ₂ s (Ψ₂ ta x) ∉ Kc := by
      intro s hs hm
      rw [orbit] at hm
      have := htamax ⟨⟨by linarith [hta.1.1, hs.1], by linarith [hs.2]⟩, hm⟩
      linarith [hs.1]
    have e := agree (Ψ₂ ta x) (t₁ - ta) (by linarith) out (t₁ - ta) ⟨by linarith, le_rfl⟩
    rw [orbit, sub_add_cancel] at e
    rw [e]
    refine (hlo _ hta.2).trans ?_
    have := mono (Ψ₂ ta x) (show (0 : ℝ) ≤ t₁ - ta by linarith)
    simpa only [h₁0] using this
  obtain ⟨s, hs, hm⟩ := dich (Ψ₂ t₁ x) hlo₁ fun s hs => by
    rw [← he s hs, h₂]
    exact hb _ (add_nonneg hs (ht₀.trans h01))
  rw [← he s hs, h₂] at hm
  exact after _ (le_add_of_nonneg_left hs) hm

theorem reparametrize {h : ℝ → ℝ} (hh : Continuous h) {m : ℝ} (hm : 0 < m)
    (hmh : ∀ t, m ≤ h t) :
    ∃ σ τ : ℝ → ℝ, σ 0 = 0 ∧ τ 0 = 0 ∧ (∀ t, HasDerivAt σ (h t) t) ∧
      (∀ s, HasDerivAt τ (h (τ s))⁻¹ s) ∧ (∀ t, τ (σ t) = t) ∧ (∀ s, σ (τ s) = s) ∧
      StrictMono σ ∧ StrictMono τ := by
  set σ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s with hσ
  have hd : ∀ t, HasDerivAt σ (h t) t := fun t => (hh.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h0 : σ 0 = 0 := intervalIntegral.integral_same
  have hmono : StrictMono σ :=
    strictMono_of_hasDerivAt_pos hd fun t => hm.trans_le (hmh t)
  have hlin : Monotone fun t => σ t - m * t := by
    refine monotone_of_hasDerivAt_nonneg (f' := fun t => h t - m) (fun t => ?_) fun t =>
      sub_nonneg.mpr (hmh t)
    exact ((hd t).sub ((hasDerivAt_id t).const_mul m)).congr_deriv (by rw [mul_one])
  have hsurj : Surjective σ := by
    have hc : Continuous σ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    refine hc.surjective ?_ ?_
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hm)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have := hlin ht
      simp only [h0, mul_zero, sub_zero] at this
      change m * t ≤ σ t
      linarith
    · refine tendsto_atBot_mono' atBot ?_ (tendsto_id.const_mul_atBot hm)
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      have := hlin ht
      simp only [h0, mul_zero, sub_zero] at this
      change σ t ≤ m * t
      linarith
  set e := hmono.orderIsoOfSurjective σ hsurj
  set τ : ℝ → ℝ := ⇑e.symm
  have hτσ : ∀ t, τ (σ t) = t := fun t => e.symm_apply_apply t
  have hστ : ∀ s, σ (τ s) = s := fun s => e.apply_symm_apply s
  have hτc : Continuous τ := e.symm.continuous
  refine ⟨σ, τ, h0, ?_, hd, fun s => ?_, hτσ, hστ, hmono, e.symm.strictMono⟩
  · have := hτσ 0
    rwa [h0] at this
  exact HasDerivAt.of_local_left_inverse hτc.continuousAt (hd (τ s))
    (hm.trans_le (hmh _)).ne' (Eventually.of_forall hστ)

section Manifold

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem hasDerivAt_comp_curve {X : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    {g : c.total → ℝ} (hg : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ g) {γ : ℝ → c.total}
    (hγ : IsMIntegralCurve γ X) (t : ℝ) :
    HasDerivAt (fun s => g (γ s))
      (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (γ t) (X (γ t))) t := by
  have hf : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) g (γ t) :=
    (hg _).mdifferentiableAt (by simp)
  have h := hf.hasMFDerivAt.comp t (hγ t)
  have h' : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from g (γ s)))
      (show ℝ →L[ℝ] ℝ from (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp h
  refine h'.hasDerivAt.congr_deriv ?_
  change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (γ t) ((1 : ℝ) • X (γ t))) = _
  rw [one_smul]

theorem exists_flow_reparametrize {X Y : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    (hX : Rearrange.IsSmoothField X) (hXt : Rearrange.IsBoundaryTangent X)
    {Φ : ℝ → c.total → c.total} (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) X)
    {α : ℝ → c.total} {a : ℝ} (hα : IsMIntegralCurveOn α Y (Icc 0 a)) {h : c.total → ℝ}
    (hh : Continuous h) (ha : 0 ≤ a) (hpos : ∀ t ∈ Icc 0 a, 0 < h (α t))
    (hXY : ∀ t ∈ Icc 0 a, h (α t) • X (α t) = Y (α t)) :
    ∃ s, 0 ≤ s ∧ Φ s (α 0) = α a := by
  have hαc : ContinuousOn α (Icc 0 a) := fun t ht => (hα t ht).1
  set P : ℝ → ℝ := fun t => (projIcc 0 a ha t : ℝ)
  have hPc : Continuous P := continuous_subtype_val.comp continuous_projIcc
  set g : ℝ → ℝ := fun t => h (α (P t)) with hg
  have hgc : Continuous g :=
    hh.comp (hαc.comp_continuous hPc fun t => (projIcc 0 a ha t).2)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha)
    (hh.comp_continuousOn hαc)
  have hgm : ∀ t, h (α t₀) ≤ g t := fun t => hmin (projIcc 0 a ha t).2
  obtain ⟨σ, τ, hσ0, hτ0, hσd, hτd, hτσ, hστ, hσm, hτm⟩ :=
    reparametrize hgc (hpos t₀ ht₀) hgm
  have hPe : ∀ t ∈ Icc 0 a, P t = t := fun t ht => by
    change (projIcc 0 a ha t : ℝ) = t
    rw [projIcc_of_mem ha ht]
  have hσa : 0 ≤ σ a := hσ0 ▸ hσm.monotone ha
  have hτI : ∀ s ∈ Icc 0 (σ a), τ s ∈ Icc 0 a := fun s hs => by
    refine ⟨?_, ?_⟩
    · have := hτm.monotone hs.1
      rwa [hτ0] at this
    · have := hτm.monotone hs.2
      rwa [hτσ] at this
  have hcur : IsMIntegralCurveOn (α ∘ τ) X (Icc 0 (σ a)) := by
    intro s hs
    have hm := hτI s hs
    have h1 := (hα (τ s) hm).comp s (hτd s).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hτI
    refine h1.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change ((1 : ℝ) * (g (τ s))⁻¹) • Y (α (τ s)) = (1 : ℝ) • X (α (τ s))
    rw [one_mul, one_smul]
    have hge : g (τ s) = h (α (τ s)) := by
      change h (α (P (τ s))) = _
      rw [hPe _ hm]
    rw [hge, ← hXY _ hm, smul_smul, inv_mul_cancel₀ (hpos _ hm).ne', one_smul]
  have heq := Rearrange.eqOn_Icc_of_isMIntegralCurveOn hX hXt hσa hcur (hΦ (α 0))
    (by rw [hΦ0, comp_apply, hτ0])
  refine ⟨σ a, hσa, ?_⟩
  have := heq (right_mem_Icc.mpr hσa)
  rw [comp_apply, hτσ] at this
  exact this.symm

theorem exists_chart_extension {F : ℝ × c.total → ℝ} {O : Set c.total} (hO : IsOpen O)
    (hF : ContMDiffOn (𝓘(ℝ).prod (cobordismModel (k + 1))) 𝓘(ℝ) ∞ F (univ ×ˢ O)) {x₀ : c.total}
    (hx₀ : x₀ ∈ O) (T : ℝ) :
    ∃ H : ℝ × cobordismSpace (k + 1) → ℝ, ContDiff ℝ ∞ H ∧ ∀ᶠ x in 𝓝 x₀, ∀ s : ℝ, |s| ≤ T →
      H (s, extChartAt (cobordismModel (k + 1)) x₀ x) = F (s, x) := by
  set I := cobordismModel (k + 1)
  set E := cobordismSpace (k + 1)
  set φ := extChartAt I x₀ with hφ
  set z₀ := φ x₀
  have hrange : range I = {w | 0 ≤ faceCoordinate k 0 w ∧ 0 ≤ faceCoordinate k 1 w} := by
    rw [range_cobordismModel]
    exact Set.ext fun w => Fin.forall_fin_two
  obtain ⟨r, hr, hgood⟩ : ∃ r > 0, ∀ w ∈ ball z₀ r, w ∈ range I → w ∈ φ.target ∧ φ.symm w ∈ O := by
    have h₁ : ∀ᶠ w in 𝓝[range I] z₀, w ∈ φ.target := extChartAt_target_mem_nhdsWithin x₀
    have h₂ : ∀ᶠ w in 𝓝[range I] z₀, φ.symm w ∈ O := by
      have hc : Tendsto φ.symm (𝓝[range I] z₀) (𝓝 x₀) := by
        have h := (continuousOn_extChartAt_symm (I := I) x₀ z₀ (mem_extChartAt_target x₀)
          ).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin (I := I) x₀)
        have e : φ.symm z₀ = x₀ := extChartAt_to_inv x₀
        exact e ▸ h.tendsto
      exact hc.eventually (hO.mem_nhds hx₀)
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp (h₁.and h₂)
    exact ⟨r, hr, fun w hw hwr => h ⟨hw, hwr⟩⟩
  set R : ℝ := |T| + 1 with hR
  have hR0 : 0 < R := by positivity
  set a : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR0, by linarith⟩ with ha
  set b : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩ with hb
  set G : ℝ × E → ℝ := fun w => (a w.1 * b w.2) * F (w.1, φ.symm w.2)
  set K : Set (ℝ × E) := closedBall 0 (R + 1) ×ˢ closedBall z₀ (r / 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hout : ∀ w ∉ K, a w.1 * b w.2 = 0 := by
    intro w hw
    rcases not_and_or.mp hw with h | h
    · rw [a.zero_of_le_dist (le_of_lt (not_le.mp h)), zero_mul]
    · rw [b.zero_of_le_dist (le_of_lt (not_le.mp h)), mul_zero]
  have hGsupp : ∀ w ∉ K, G w = 0 := fun w hw => by
    change (a w.1 * b w.2) * F (w.1, φ.symm w.2) = 0
    rw [hout w hw, zero_mul]
  set ℓ : ℝ × E →L[ℝ] ℝ := (faceCoordinate k 0).comp (ContinuousLinearMap.snd ℝ ℝ E)
  set m : ℝ × E →L[ℝ] ℝ := (faceCoordinate k 1).comp (ContinuousLinearMap.snd ℝ ℝ E)
  have hquad : {w : ℝ × E | 0 ≤ ℓ w ∧ 0 ≤ m w} = univ ×ˢ range I := by
    ext w
    rw [mem_prod, hrange]
    exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
  have hG : ContDiffOn ℝ ∞ G {w | 0 ≤ ℓ w ∧ 0 ≤ m w} := by
    rw [hquad]
    intro w hw
    by_cases hwb : w.2 ∈ ball z₀ r
    · have h₁ : ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ).prod I) ∞ (fun w : ℝ × E => (w.1, φ.symm w.2))
          (univ ×ˢ (range I ∩ ball z₀ r)) := by
        refine ContMDiffOn.prodMk contDiff_fst.contMDiff.contMDiffOn ?_
        exact (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp
          contDiff_snd.contMDiff.contMDiffOn fun w hw => (hgood _ hw.2.2 hw.2.1).1
      have h₂ := hF.comp h₁ fun w hw => ⟨mem_univ _, (hgood _ hw.2.2 hw.2.1).2⟩
      have h₃ := contMDiffOn_iff_contDiffOn.mp h₂
      have h₄ : ContDiffWithinAt ℝ ∞ (fun w : ℝ × E => F (w.1, φ.symm w.2)) (univ ×ˢ range I) w := by
        refine (h₃ w ⟨mem_univ _, hw.2, hwb⟩).mono_of_mem_nhdsWithin ?_
        have : univ ×ˢ ball z₀ r ∈ 𝓝 w := (isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hwb⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with y hy hyr
        exact ⟨mem_univ _, hyr.2, hy.2⟩
      exact (((a.contDiff.comp contDiff_fst).mul (b.contDiff.comp contDiff_snd)
        ).contDiffWithinAt).mul h₄
    · have hw' : w.2 ∉ closedBall z₀ (r / 2) := fun hc =>
        hwb (closedBall_subset_ball (by linarith) hc)
      have he : G =ᶠ[𝓝 w] fun _ => 0 := by
        have : ∀ᶠ y : ℝ × E in 𝓝 w, y.2 ∉ closedBall z₀ (r / 2) :=
          continuous_snd.continuousAt.preimage_mem_nhds
            (isClosed_closedBall.isOpen_compl.mem_nhds hw')
        filter_upwards [this] with y hy using hGsupp y fun h => hy h.2
      exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
  obtain ⟨H, hH, hHG⟩ := exists_contDiff_quadrant_extension ℓ m (0, faceVector k 0)
    (0, faceVector k 1) (by
      change faceCoordinate k 0 (faceVector k 0) = 1
      rw [faceCoordinate_faceVector, ite_eq_left rfl]) (by
      change faceCoordinate k 1 (faceVector k 1) = 1
      rw [faceCoordinate_faceVector, ite_eq_left rfl]) (by
      change faceCoordinate k 1 (faceVector k 0) = 0
      rw [faceCoordinate_faceVector]
      rfl) G hG hK hGsupp
  refine ⟨H, hH, ?_⟩
  have hsrc : ∀ᶠ x in 𝓝 x₀, x ∈ φ.source := extChartAt_source_mem_nhds x₀
  have hball : ∀ᶠ x in 𝓝 x₀, φ x ∈ ball z₀ (r / 4) :=
    (continuousAt_extChartAt (I := I) x₀).preimage_mem_nhds (ball_mem_nhds _ (by linarith))
  filter_upwards [hsrc, hball] with x hx hxb
  intro s hs
  have hxr : φ x ∈ range I := extChartAt_target_subset_range x₀ (φ.map_source hx)
  have e := hHG (show (s, φ x) ∈ {w : ℝ × E | 0 ≤ ℓ w ∧ 0 ≤ m w} by
    rw [hquad]
    exact ⟨mem_univ _, hxr⟩)
  have a1 : a s = 1 := a.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
    exact hs.trans ((le_abs_self T).trans (by linarith)))
  have b1 : b (φ x) = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hxb)
  change H (s, φ x) = F (s, x)
  rw [e]
  change (a s * b (φ x)) * F (s, φ.symm (φ x)) = F (s, x)
  rw [a1, b1, one_mul, one_mul, φ.left_inv hx]

theorem contMDiffAt_intervalIntegral {F : ℝ × c.total → ℝ} {O : Set c.total} (hO : IsOpen O)
    (hF : ContMDiffOn (𝓘(ℝ).prod (cobordismModel (k + 1))) 𝓘(ℝ) ∞ F (univ ×ˢ O)) {x₀ : c.total}
    (hx₀ : x₀ ∈ O) :
    ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ (fun x => ∫ s in (0 : ℝ)..1, F (s, x)) x₀ := by
  obtain ⟨H, hH, hev⟩ := exists_chart_extension hO hF hx₀ 1
  have hint : ContDiff ℝ ∞ fun z => ∫ s in (0 : ℝ)..1, H (s, z) :=
    contDiff_infty.mpr fun n => OAI.DifferentialTopology.contDiff_intervalIntegral
      (fun z => .of_contDiff hH) n
  have h₁ : ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞
      (fun x => ∫ s in (0 : ℝ)..1, H (s, extChartAt (cobordismModel (k + 1)) x₀ x)) x₀ :=
    hint.contMDiff.contMDiffAt.comp x₀
      (contMDiffAt_extChartAt (I := cobordismModel (k + 1)) (x := x₀))
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [hev] with x hx
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact (hx s (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)).symm

theorem contMDiffAt_of_unique_zero {F : ℝ × c.total → ℝ}
    (hF : ContMDiff (𝓘(ℝ).prod (cobordismModel (k + 1))) 𝓘(ℝ) ∞ F) {τ : c.total → ℝ}
    {x₀ : c.total} {d : ℝ} (hd : d ≠ 0) (hder : HasDerivAt (fun t => F (t, x₀)) d (τ x₀))
    (hz : ∀ᶠ x in 𝓝 x₀, ∀ t, F (t, x) = 0 ↔ t = τ x) :
    ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ) ∞ τ x₀ := by
  set I := cobordismModel (k + 1)
  set E := cobordismSpace (k + 1)
  set φ := extChartAt I x₀
  set z₀ := φ x₀
  set t₀ := τ x₀
  obtain ⟨H, hH, hev⟩ := exists_chart_extension isOpen_univ hF.contMDiffOn (mem_univ x₀) (|t₀| + 1)
  have hx₀z : F (t₀, x₀) = 0 := (hz.self_of_nhds t₀).mpr rfl
  have e₀ : φ x₀ = z₀ := rfl
  have hH0 : H (t₀, z₀) = 0 := by
    have := hev.self_of_nhds t₀ (by linarith)
    rw [e₀, hx₀z] at this
    exact this
  set DH := fderiv ℝ H (t₀, z₀)
  have hHd : HasFDerivAt H DH (t₀, z₀) := (hH.differentiable (by simp) _).hasFDerivAt
  have hDt : DH (1, 0) = d := by
    have h₁ : HasDerivAt (fun t => H (t, z₀)) (DH (1, 0)) t₀ :=
      hHd.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ z₀))
    have h₂ : (fun t => H (t, z₀)) =ᶠ[𝓝 t₀] fun t => F (t, x₀) := by
      have : ∀ᶠ t in 𝓝 t₀, |t| < |t₀| + 1 :=
        continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds (lt_add_one _))
      filter_upwards [this] with t ht
      exact hev.self_of_nhds t ht.le
    exact h₁.unique (hder.congr_of_eventuallyEq h₂)
  set G : ℝ × E → ℝ × E := fun w => (H w, w.2)
  have hGs : ContDiff ℝ ∞ G := hH.prodMk contDiff_snd
  have hsplit : ∀ (a : ℝ) (v : E), DH (a, v) = a * d + DH (0, v) := by
    intro a v
    have h1 : ((a, v) : ℝ × E) = a • ((1 : ℝ), (0 : E)) + (0, v) := by simp
    rw [h1, map_add, map_smul, hDt, smul_eq_mul]
  set f₁ : ℝ × E →ₗ[ℝ] ℝ × E := DH.toLinearMap.prod (LinearMap.snd ℝ ℝ E)
  set g₁ : ℝ × E →ₗ[ℝ] ℝ × E :=
    (d⁻¹ • (LinearMap.fst ℝ ℝ E - DH.toLinearMap.comp
      ((LinearMap.inr ℝ ℝ E).comp (LinearMap.snd ℝ ℝ E)))).prod (LinearMap.snd ℝ ℝ E)
  have h12 : f₁.comp g₁ = LinearMap.id := by
    refine LinearMap.ext fun w => Prod.ext ?_ rfl
    change DH (d⁻¹ * (w.1 - DH (0, w.2)), w.2) = w.1
    rw [hsplit]
    field_simp
    ring
  have h21 : g₁.comp f₁ = LinearMap.id := by
    refine LinearMap.ext fun w => Prod.ext ?_ rfl
    change d⁻¹ * (DH (w.1, w.2) - DH (0, w.2)) = w.1
    rw [hsplit]
    field_simp
    ring
  set e := (LinearEquiv.ofLinearMap f₁ g₁ h12 h21).toContinuousLinearEquiv
  have hGd : HasFDerivAt G (e : ℝ × E →L[ℝ] ℝ × E) (t₀, z₀) :=
    hHd.prodMk hasFDerivAt_snd
  have hs : HasStrictFDerivAt G (e : ℝ × E →L[ℝ] ℝ × E) (t₀, z₀) :=
    hGs.contDiffAt.hasStrictFDerivAt' hGd (by simp)
  set ψ := hs.localInverse G e (t₀, z₀)
  have hG0 : G (t₀, z₀) = (0, z₀) := Prod.ext hH0 rfl
  have hψs : ContDiffAt ℝ ∞ ψ (0, z₀) := hG0 ▸ (hGs.contDiffAt).to_localInverse hGd (by simp)
  have hψ0 : ψ (0, z₀) = (t₀, z₀) := hG0 ▸ hs.localInverse_apply_image
  have hright : ∀ᶠ w in 𝓝 (0, z₀), G (ψ w) = w := hG0 ▸ hs.eventually_right_inverse
  set σ : E → ℝ := fun z => (ψ (0, z)).1
  have hσs : ContDiffAt ℝ ∞ σ z₀ :=
    contDiffAt_fst.comp z₀ (hψs.comp z₀ (contDiffAt_const.prodMk contDiffAt_id))
  have h₁ : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => σ (φ x)) x₀ := by
    have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ φ x₀ := contMDiffAt_extChartAt
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ σ (φ x₀) := hσs.contMDiffAt
    exact h3.comp x₀ h2
  refine h₁.congr_of_eventuallyEq ?_
  have hc : ContinuousAt φ x₀ := continuousAt_extChartAt (I := I) x₀
  have hpair : Tendsto (fun x => (((0 : ℝ), φ x) : ℝ × E)) (𝓝 x₀) (𝓝 (0, z₀)) :=
    tendsto_const_nhds.prodMk_nhds hc.tendsto
  have hψt : Tendsto (fun x => ψ (0, φ x)) (𝓝 x₀) (𝓝 (t₀, z₀)) :=
    hψ0 ▸ (show Tendsto ψ (𝓝 (0, z₀)) (𝓝 (ψ (0, z₀))) from hψs.continuousAt).comp hpair
  have hsmall : ∀ᶠ x in 𝓝 x₀, |(ψ (0, φ x)).1| < |t₀| + 1 := by
    have : Tendsto (fun x => |(ψ (0, φ x)).1|) (𝓝 x₀) (𝓝 |t₀|) :=
      ((continuous_abs.comp continuous_fst).continuousAt.tendsto).comp hψt
    exact this.eventually (Iio_mem_nhds (lt_add_one _))
  filter_upwards [hev, hz, hpair.eventually hright, hsmall] with x hx hzx hr hsm
  have h2 : (ψ (0, φ x)).2 = φ x := congrArg Prod.snd hr
  have h3 : H (ψ (0, φ x)) = 0 := congrArg Prod.fst hr
  rw [show ψ (0, φ x) = (σ (φ x), φ x) from Prod.ext rfl h2, hx _ hsm.le] at h3
  exact ((hzx _).mp h3).symm

theorem lt_of_level_deriv_pos {h h' : ℝ → ℝ} {b : ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (hpos : ∀ t, h t = b → 0 < h' t) {s t : ℝ} (hs : b ≤ h s) (hst : s < t) : b < h t := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have right : ∀ a c : ℝ, h a = b → a < c → ∃ u ∈ Ioo a c, b < h u := by
    intro a c ha hac
    have hsl := hasDerivAt_iff_tendsto_slope.mp (hd a)
    have h1 : ∀ᶠ u in 𝓝[>] a, 0 < slope h a u :=
      (hsl.mono_left (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun u hu => ne_of_gt hu))).eventually
        (Ioi_mem_nhds (hpos a ha))
    obtain ⟨u, hu1, hu2⟩ := (h1.and (Ioo_mem_nhdsGT hac)).exists
    refine ⟨u, hu2, ?_⟩
    rw [slope_def_field, ha] at hu1
    have := (div_pos_iff_of_pos_right (sub_pos.mpr hu2.1)).mp hu1
    linarith
  by_contra hcon
  have hle : h t ≤ b := not_lt.mp hcon
  obtain ⟨s', hs', hbs⟩ : ∃ s' ∈ Ico s t, b < h s' := by
    rcases hs.lt_or_eq with h1 | h1
    · exact ⟨s, ⟨le_rfl, hst⟩, h1⟩
    obtain ⟨u, hu, hbu⟩ := right s t h1.symm hst
    exact ⟨u, ⟨hu.1.le, hu.2⟩, hbu⟩
  have hS : IsCompact (Icc s' t ∩ {u | h u ≤ b}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨u₀, hu₀, hmin⟩ := hS.exists_isLeast ⟨t, right_mem_Icc.mpr hs'.2.le, hle⟩
  have hsu : s' < u₀ := lt_of_le_of_ne hu₀.1.1 fun e => by
    have h2 : h u₀ ≤ b := hu₀.2
    rw [← e] at h2
    linarith
  have habove : ∀ u ∈ Ico s' u₀, b < h u := fun u hu => by
    by_contra h1
    have := hmin ⟨⟨hu.1, hu.2.le.trans hu₀.1.2⟩, not_lt.mp h1⟩
    linarith [hu.2]
  have hu₀b : h u₀ = b := by
    refine le_antisymm hu₀.2 ?_
    have : u₀ ∈ closure (Ico s' u₀) := by
      rw [closure_Ico hsu.ne]
      exact right_mem_Icc.mpr hsu.le
    exact closure_minimal (fun u hu => (habove u hu).le)
      (isClosed_le continuous_const hc) this
  have hsl := hasDerivAt_iff_tendsto_slope.mp (hd u₀)
  have h1 : h' u₀ ≤ 0 := by
    refine le_of_tendsto (hsl.mono_left
      (nhdsWithin_mono u₀ (show Iio u₀ ⊆ {u₀}ᶜ from fun u hu => ne_of_lt hu))) ?_
    filter_upwards [Ico_mem_nhdsLT hsu] with u hu
    rw [slope_def_field, hu₀b]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (habove u hu).le)
      (sub_nonpos.mpr hu.2.le)
  exact absurd (hpos u₀ hu₀b) (not_lt.mpr h1)

theorem level_unique {h h' : ℝ → ℝ} {b : ℝ} (hd : ∀ t, HasDerivAt h (h' t) t)
    (hpos : ∀ t, h t = b → 0 < h' t) {s t : ℝ} (hs : h s = b) (ht : h t = b) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd (lt_of_level_deriv_pos hd hpos hs.ge h1) (by rw [ht]; exact lt_irrefl _)
  · exact h1
  · exact absurd (lt_of_level_deriv_pos hd hpos ht.ge h1) (by rw [hs]; exact lt_irrefl _)

theorem mem_boundary_of_face_eq_zero (p : c.total) {z : cobordismSpace (k + 1)}
    (hz : z ∈ (extChartAt (cobordismModel (k + 1)) p).target) {i : Fin 2}
    (hi : faceCoordinate k i z = 0) :
    (extChartAt (cobordismModel (k + 1)) p).symm z ∈ (cobordismModel (k + 1)).boundary c.total := by
  set I := cobordismModel (k + 1)
  set φ := extChartAt I p
  have hrange : range I = {w | ∀ j, 0 ≤ faceCoordinate k j w} := range_cobordismModel k
  have out : z ∈ frontier (range I) := by
    refine ⟨subset_closure (extChartAt_target_subset_range p hz), fun hint => ?_⟩
    have hc : Continuous fun s : ℝ => z + s • faceVector k i := by fun_prop
    have hn : {s : ℝ | z + s • faceVector k i ∈ interior (range I)} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_interior.preimage hc).mem_nhds (by simpa using hint)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
    have hm : -(δ / 2) ∈ ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith
    have h₁ : z + (-(δ / 2)) • faceVector k i ∈ range I := interior_subset (hball hm)
    rw [hrange] at h₁
    have h₂ := h₁ i
    rw [map_add, map_smul, hi, faceCoordinate_faceVector, ite_eq_left rfl, smul_eq_mul,
      mul_one, zero_add] at h₂
    linarith
  have hs : φ.symm z ∈ (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) p).source := by
    rw [← extChartAt_source I]
    exact φ.map_target hz
  refine (I.isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hs).mpr ?_
  change φ (φ.symm z) ∈ frontier φ.target
  rw [φ.right_inv hz]
  exact ⟨subset_closure hz, fun hint => out.2
    (interior_mono (extChartAt_target_subset_range p) hint)⟩

theorem isBoundaryTangent_of_eq_boundary
    {X Y : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    (h : Rearrange.IsBoundaryTangent X)
    (he : ∀ x ∈ (cobordismModel (k + 1)).boundary c.total, Y x = X x) :
    Rearrange.IsBoundaryTangent Y := by
  intro p z hz i hi
  have e : Rearrange.chartVector Y p z = Rearrange.chartVector X p z := by
    unfold Rearrange.chartVector
    rw [he _ (mem_boundary_of_face_eq_zero p hz hi)]
  rw [e]
  exact h p z hz i hi

theorem rate_side (ξ : f.GradientLikeField) (b : B) (t : unitInterval) :
    Rearrange.rate ξ (c.side (b, t)) = 1 := by
  set I := cobordismModel (k + 1)
  obtain ⟨v, hv, hfield⟩ := ξ.side b t
  have hside : MDifferentiableAt ((closedModel k).prod (𝓡∂ 1)) I c.side (b, t) :=
    (c.side_isSmoothEmbedding.isImmersion.contMDiff (b, t)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ) f.toFun (c.side (b, t)) :=
    (f.contMDiff _).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1) t).mdifferentiableAt one_ne_zero
  have e : f.toFun ∘ c.side = (Subtype.val : unitInterval → ℝ) ∘ Prod.snd :=
    funext fun z => f.apply_side z.1 z.2
  have h₁ := mfderiv_comp (b, t) hf hside
  have h₂ := mfderiv_comp (I := (closedModel k).prod (𝓡∂ 1)) (b, t)
    (g := (Subtype.val : unitInterval → ℝ)) (f := Prod.snd) hval mdifferentiableAt_snd
  rw [e, h₂, mfderiv_snd] at h₁
  have h₃ := DFunLike.congr_fun h₁
    (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, t) from
      ((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)))
  change (show ℝ from mfderiv I 𝓘(ℝ) f.toFun (c.side (b, t)) (ξ.toFun (c.side (b, t)))) = 1
  rw [hfield]
  exact h₃.symm.trans hv

theorem image_mem_nhds_of_isInvertible {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : F → c.total} {O : Set F} (hO : IsOpen O)
    {u : F} (hu : u ∈ O) (hsm : ContMDiffAt 𝓘(ℝ, F) (cobordismModel (k + 1)) ∞ g u)
    (hi : (show F →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, F) (cobordismModel (k + 1)) g u).IsInvertible) {s : Set F} (hs : s ∈ 𝓝 u) :
    g '' s ∈ 𝓝 (g u) := by
  set I := cobordismModel (k + 1)
  set E := cobordismSpace (k + 1)
  set x := g u
  set φ := extChartAt I x
  set ψ : F → E := fun w => φ (g w)
  have hg : ContMDiffAt 𝓘(ℝ, F) I ∞ g u := hsm
  have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ φ x := contMDiffAt_extChartAt
  have hψs : ContDiffAt ℝ ∞ ψ u := contMDiffAt_iff_contDiffAt.mp (hφ.comp u hg)
  have hsrc : x ∈ φ.source := mem_extChartAt_source x
  have hinv : (show F →L[ℝ] E from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ u).IsInvertible := by
    have h₁ : MDifferentiableAt I 𝓘(ℝ, E) φ x := hφ.mdifferentiableAt (by simp)
    have h₂ : MDifferentiableAt 𝓘(ℝ, F) I g u := hg.mdifferentiableAt (by simp)
    have h := mfderiv_comp u h₁ h₂
    change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (φ ∘ g) u).IsInvertible
    rw [h]
    exact (isInvertible_mfderiv_extChartAt hsrc).comp (hi)
  rw [mfderiv_eq_fderiv] at hinv
  obtain ⟨e, he⟩ := hinv
  have hd : HasFDerivAt ψ (e : F →L[ℝ] E) u :=
    he ▸ (hψs.differentiableAt (by simp)).hasFDerivAt
  have hstr : HasStrictFDerivAt ψ (e : F →L[ℝ] E) u := hψs.hasStrictFDerivAt' hd (by simp)
  have hmap := hstr.map_nhds_eq_of_equiv
  have hsource : g ⁻¹' φ.source ∈ 𝓝 u :=
    hg.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hsrc)
  have himg : ψ '' (s ∩ O ∩ g ⁻¹' φ.source) ∈ 𝓝 (ψ u) :=
    hmap ▸ image_mem_map (inter_mem (inter_mem hs (hO.mem_nhds hu)) hsource)
  have hpre : φ.source ∩ φ ⁻¹' (ψ '' (s ∩ O ∩ g ⁻¹' φ.source)) ∈ 𝓝 x :=
    inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt (I := I) x).preimage_mem_nhds himg)
  refine mem_of_superset hpre ?_
  rintro y ⟨hy, w, ⟨⟨hws, -⟩, hwsrc⟩, hwy⟩
  exact ⟨w, hws, φ.injOn hwsrc hy hwy⟩

theorem contMDiffAt_invFunOn_of_isInvertible {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : F → c.total} {O : Set F} (hO : IsOpen O) (hinj : InjOn g O)
    {u : F} (hu : u ∈ O) (hsm : ContMDiffAt 𝓘(ℝ, F) (cobordismModel (k + 1)) ∞ g u)
    (hi : (show F →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, F) (cobordismModel (k + 1)) g u).IsInvertible) :
    ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, F) ∞ (invFunOn g O) (g u) := by
  set I := cobordismModel (k + 1)
  set E := cobordismSpace (k + 1)
  set x := g u
  set φ := extChartAt I x
  set ψ : F → E := fun w => φ (g w)
  have hg : ContMDiffAt 𝓘(ℝ, F) I ∞ g u := hsm
  have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ φ x := contMDiffAt_extChartAt
  have hψs : ContDiffAt ℝ ∞ ψ u := contMDiffAt_iff_contDiffAt.mp (hφ.comp u hg)
  have hsrc : x ∈ φ.source := mem_extChartAt_source x
  have hinv : (show F →L[ℝ] E from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ u).IsInvertible := by
    have h₁ : MDifferentiableAt I 𝓘(ℝ, E) φ x := hφ.mdifferentiableAt (by simp)
    have h₂ : MDifferentiableAt 𝓘(ℝ, F) I g u := hg.mdifferentiableAt (by simp)
    have h := mfderiv_comp u h₁ h₂
    change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (φ ∘ g) u).IsInvertible
    rw [h]
    exact (isInvertible_mfderiv_extChartAt hsrc).comp (hi)
  rw [mfderiv_eq_fderiv] at hinv
  obtain ⟨e, he⟩ := hinv
  have hd : HasFDerivAt ψ (e : F →L[ℝ] E) u :=
    he ▸ (hψs.differentiableAt (by simp)).hasFDerivAt
  have hstr : HasStrictFDerivAt ψ (e : F →L[ℝ] E) u := hψs.hasStrictFDerivAt' hd (by simp)
  set χ := hstr.localInverse ψ e u
  have hχs : ContDiffAt ℝ ∞ χ (ψ u) := hψs.to_localInverse hd (by simp)
  have hχu : χ (ψ u) = u := hstr.localInverse_apply_image
  have h₁ : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y => χ (φ y)) x := by
    have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ χ (φ x) := hχs.contMDiffAt
    exact h3.comp x hφ
  refine h₁.congr_of_eventuallyEq ?_
  have hc : ContinuousAt φ x := continuousAt_extChartAt (I := I) x
  have hχt : Tendsto (fun y => χ (φ y)) (𝓝 x) (𝓝 u) := by
    have h := (show Tendsto χ (𝓝 (ψ u)) (𝓝 (χ (ψ u))) from hχs.continuousAt).comp
      (show Tendsto φ (𝓝 x) (𝓝 (ψ u)) from hc.tendsto)
    rwa [hχu] at h
  have hdom : ∀ᶠ y in 𝓝 x, χ (φ y) ∈ O := hχt.eventually (hO.mem_nhds hu)
  have hsrcχ : ∀ᶠ y in 𝓝 x, g (χ (φ y)) ∈ φ.source := by
    have : ContinuousAt g u := hg.continuousAt
    exact (this.tendsto.comp hχt).eventually ((isOpen_extChartAt_source x).mem_nhds hsrc)
  have hright : ∀ᶠ y in 𝓝 x, ψ (χ (φ y)) = φ y :=
    hc.tendsto.eventually (show ∀ᶠ z in 𝓝 (ψ u), ψ (χ z) = z from hstr.eventually_right_inverse)
  have hys : ∀ᶠ y in 𝓝 x, y ∈ φ.source := extChartAt_source_mem_nhds x
  filter_upwards [hdom, hsrcχ, hright, hys] with y h1 h2 h3 h4
  have e : g (χ (φ y)) = y := φ.injOn h2 h4 h3
  calc (invFunOn g O) y = (invFunOn g O) (g (χ (φ y))) := by rw [e]
    _ = χ (φ y) := hinj.leftInvOn_invFunOn h1

namespace Straightening

variable {ξ : f.GradientLikeField} {p q : c.total} {l m : ℕ} {U : Set c.total}
  (S : Straightening ξ p q l m U)

theorem image_mem_nhds {u : Model l m} (hu : u ∈ S.domain) {s : Set (Model l m)}
    (hs : s ∈ 𝓝 u) : S.toFun '' s ∈ 𝓝 (S.toFun u) :=
  image_mem_nhds_of_isInvertible S.isOpen_domain hu
    (S.contMDiffOn.contMDiffAt (S.isOpen_domain.mem_nhds hu)) (S.isInvertible u hu) hs

theorem isOpen_image {O : Set (Model l m)} (hO : IsOpen O) (h : O ⊆ S.domain) :
    IsOpen (S.toFun '' O) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨u, hu, rfl⟩
  exact S.image_mem_nhds (h hu) (hO.mem_nhds hu)

def inverse : c.total → Model l m :=
  invFunOn S.toFun S.domain

theorem inverse_apply {u : Model l m} (hu : u ∈ S.domain) : S.inverse (S.toFun u) = u :=
  S.injOn.leftInvOn_invFunOn hu

theorem contMDiffAt_inverse {u : Model l m} (hu : u ∈ S.domain) :
    ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model l m) ∞ S.inverse (S.toFun u) :=
  contMDiffAt_invFunOn_of_isInvertible S.isOpen_domain S.injOn hu
    (S.contMDiffOn.contMDiffAt (S.isOpen_domain.mem_nhds hu)) (S.isInvertible u hu)

theorem image_subset : S.toFun '' S.domain ⊆ U := by
  rintro _ ⟨u, hu, rfl⟩
  exact S.mapsTo hu

end Straightening

open RelativeCobordism.MorseFunction.GradientLikeField in
theorem exists_cancel_of_straightening {ξ : f.GradientLikeField} {p q : c.total} {l m : ℕ}
    {U : Set c.total} (S : Straightening ξ p q l m U) (hp : p ∈ f.criticalPoints)
    (hq : q ∈ f.criticalPoints) {b₀ b₁ : ℝ} (hb₀ : 0 < b₀) (hb₁ : b₁ < 1)
    (hUb : U ⊆ f ⁻¹' Ioo b₀ b₁) (hUs : Disjoint U (range c.side)) (hpq : f p < f q)
    (honly : ∀ r ∈ f.criticalPoints, f r ∈ Icc b₀ b₁ → r = p ∨ r = q) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints \ {p, q} ∧
      (∀ n, η.criticalOfIndex n = ξ.criticalOfIndex n \ {p, q}) ∧
      EqOn g.toFun f.toFun (f ⁻¹' Ioo b₀ b₁)ᶜ ∧
      EqOn (fun x => (η.toFun x : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun x => ξ.toFun x) Uᶜ := by
  set I := cobordismModel (k + 1)
  set E := cobordismSpace (k + 1)
  have hfc : Continuous f := f.contMDiff.continuous
  have h0dom : (0 : Model l m) ∈ S.domain :=
    S.segment_subset ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have h1dom : ((1, 0) : Model l m) ∈ S.domain :=
    S.segment_subset ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hpU : p ∈ U := S.apply_zero ▸ S.mapsTo h0dom
  have hqU : q ∈ U := S.apply_one ▸ S.mapsTo h1dom
  have hpb : b₀ < f p := (hUb hpU).1
  have hqb : f q < b₁ := (hUb hqU).2
  have h01 : ∀ x ∈ U, f x ∈ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨hb₀.trans (hUb hx).1, (hUb hx).2.trans hb₁⟩
  set Φ := Rearrange.flow ξ with hΦ
  have Φ0 : ∀ x, Φ 0 x = x := Rearrange.flow_zero ξ
  have Φg : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x := Rearrange.flow_flow ξ
  have Φc : Continuous (uncurry Φ) := Rearrange.continuous_flow ξ
  have Φmono : ∀ x, Monotone fun t => f (Φ t x) := Rearrange.monotone_value_flow ξ
  set C := ξ.trajectory p q with hC
  have hCg : C = S.toFun '' segment l m := S.trajectory_eq
  have hCc : IsCompact C := by
    rw [hCg]
    exact (isCompact_segment l m).image_of_continuousOn
      (S.contMDiffOn.continuousOn.mono S.segment_subset)
  have hCU : C ⊆ U := by
    rw [hCg]
    exact (image_mono S.segment_subset).trans S.image_subset
  have hpC : p ∈ C := Or.inl rfl
  have hqC : q ∈ C := Or.inr (Or.inl rfl)
  have Cinv : ∀ x ∈ C, ∀ t, Φ t x ∈ C := by
    intro x hx t
    rcases hx with rfl | rfl | ⟨hr, hl⟩
    · rw [show Φ t x = x from Rearrange.flow_criticalPoint ξ hp t]
      exact hpC
    · rw [show Φ t x = x from Rearrange.flow_criticalPoint ξ hq t]
      exact hqC
    have hx01 : f x ∈ Ioo (0 : ℝ) 1 := h01 x (hCU (Or.inr (Or.inr ⟨hr, hl⟩)))
    have ht01 : f (Φ t x) ∈ Ioo (0 : ℝ) 1 := Rearrange.value_flow_mem_Ioo ξ hx01 t
    have hr' := (Rearrange.mem_rightHandSet_iff ξ hx01 hp).mp hr
    have hl' := (Rearrange.mem_leftHandSet_iff ξ hx01 hq).mp hl
    refine Or.inr (Or.inr ⟨(Rearrange.mem_rightHandSet_iff ξ ht01 hp).mpr ?_,
      (Rearrange.mem_leftHandSet_iff ξ ht01 hq).mpr ?_⟩)
    · exact (hr'.comp (tendsto_atBot_add_const_right atBot t tendsto_id)).congr fun s =>
        (Φg s t x).symm
    · exact (hl'.comp (tendsto_atTop_add_const_right atTop t tendsto_id)).congr fun s =>
        (Φg s t x).symm
  obtain ⟨r0, hr0, hbox0⟩ := exists_box_subset S.isOpen_domain S.segment_subset
  set U₀ := S.toFun '' openBox l m r0 with hU₀
  have hU₀o : IsOpen U₀ := S.isOpen_image (isOpen_openBox l m r0)
    ((openBox_subset_box l m r0).trans hbox0)
  have hCU₀ : C ⊆ U₀ := by
    rw [hCg]
    exact image_mono (segment_subset_openBox l m hr0)
  have fwd_crit : ∀ y, f y ∈ Icc b₀ b₁ → (∀ t, 0 ≤ t → f (Φ t y) ≤ b₁) →
      ∃ z, (z = p ∨ z = q) ∧ f y ≤ f z ∧ Tendsto (fun t => Φ t y) atTop (𝓝 z) := by
    intro y hy hb
    have hy01 : f y ∈ Ioo (0 : ℝ) 1 := ⟨hb₀.trans_le hy.1, hy.2.trans_lt hb₁⟩
    rcases Rearrange.tendsto_criticalPoint_or_tendsto_one ξ hy01 with ⟨z, hz, ht⟩ | h1
    · have hlim : Tendsto (fun t => f (Φ t y)) atTop (𝓝 (f z)) := (hfc.tendsto z).comp ht
      have hge : f y ≤ f z := ge_of_tendsto hlim (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have := Φmono y ht
        simpa only [Φ0] using this)
      have hle : f z ≤ b₁ := le_of_tendsto hlim (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hb t ht)
      exact ⟨z, honly z hz ⟨hy.1.trans hge, hle⟩, hge, ht⟩
    · have : (1 : ℝ) ≤ b₁ := le_of_tendsto h1 (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hb t ht)
      exact absurd this (not_le.mpr hb₁)
  have bwd_crit : ∀ y, f y ∈ Icc b₀ b₁ → (∀ t, t ≤ 0 → b₀ ≤ f (Φ t y)) →
      ∃ z, (z = p ∨ z = q) ∧ f z ≤ f y ∧ Tendsto (fun t => Φ t y) atBot (𝓝 z) := by
    intro y hy hb
    have hy01 : f y ∈ Ioo (0 : ℝ) 1 := ⟨hb₀.trans_le hy.1, hy.2.trans_lt hb₁⟩
    rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero ξ hy01 with ⟨z, hz, ht⟩ | h1
    · have hlim : Tendsto (fun t => f (Φ t y)) atBot (𝓝 (f z)) := (hfc.tendsto z).comp ht
      have hle : f z ≤ f y := le_of_tendsto hlim (by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
        have := Φmono y ht
        simpa only [Φ0] using this)
      have hge : b₀ ≤ f z := ge_of_tendsto hlim (by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using hb t ht)
      exact ⟨z, honly z hz ⟨hge, hle.trans hy.2⟩, hle, ht⟩
    · have : b₀ ≤ (0 : ℝ) := ge_of_tendsto h1 (by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht using hb t ht)
      exact absurd this (not_le.mpr hb₀)
  have dichotomy : ∀ s ∉ C, (∃ t, t ≤ 0 ∧ f (Φ t s) < b₀) ∨ ∃ t, 0 ≤ t ∧ b₁ < f (Φ t s) := by
    intro s hs
    rcases lt_or_ge (f s) b₀ with h | h₀
    · exact Or.inl ⟨0, le_rfl, by rwa [Φ0]⟩
    rcases lt_or_ge b₁ (f s) with h | h₁
    · exact Or.inr ⟨0, le_rfl, by rwa [Φ0]⟩
    by_contra hcon
    rw [not_or] at hcon
    have hbw : ∀ t, t ≤ 0 → b₀ ≤ f (Φ t s) := fun t ht =>
      not_lt.mp fun h => hcon.1 ⟨t, ht, h⟩
    have hfw : ∀ t, 0 ≤ t → f (Φ t s) ≤ b₁ := fun t ht =>
      not_lt.mp fun h => hcon.2 ⟨t, ht, h⟩
    obtain ⟨z₂, hz₂, h2, t₂⟩ := fwd_crit s ⟨h₀, h₁⟩ hfw
    obtain ⟨z₁, hz₁, h1, t₁⟩ := bwd_crit s ⟨h₀, h₁⟩ hbw
    have hs01 : f s ∈ Ioo (0 : ℝ) 1 := ⟨hb₀.trans_le h₀, h₁.trans_lt hb₁⟩
    have hz : ∀ z, z = p ∨ z = q → z ∈ f.criticalPoints ∧ z ∈ C := by
      rintro z (rfl | rfl)
      exacts [⟨hp, hpC⟩, ⟨hq, hqC⟩]
    by_cases he : f z₁ = f z₂
    · have hconst : ∀ t, f (Φ t s) = f z₂ := by
        intro t
        refine le_antisymm ?_ ?_
        · exact ge_of_tendsto ((hfc.tendsto z₂).comp t₂) (by
            filter_upwards [eventually_ge_atTop t] with u hu using Φmono s hu)
        · rw [← he]
          exact le_of_tendsto ((hfc.tendsto z₁).comp t₁) (by
            filter_upwards [eventually_le_atBot t] with u hu using Φmono s hu)
      have hsc : s ∈ f.criticalPoints := by
        by_contra hsc
        have := Rearrange.strictMono_value_flow ξ hs01 hsc (show (0 : ℝ) < 1 by norm_num)
        change f (Φ 0 s) < f (Φ 1 s) at this
        rw [hconst, hconst] at this
        exact lt_irrefl _ this
      rcases honly s hsc ⟨h₀, h₁⟩ with rfl | rfl
      exacts [hs hpC, hs hqC]
    have hz12 : z₁ = p ∧ z₂ = q := by
      have hle : f z₁ ≤ f z₂ := h1.trans h2
      rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl
      · exact absurd rfl he
      · exact ⟨rfl, rfl⟩
      · exact absurd hle (not_le.mpr hpq)
      · exact absurd rfl he
    obtain ⟨rfl, rfl⟩ := hz12
    exact hs (Or.inr (Or.inr ⟨(Rearrange.mem_rightHandSet_iff ξ hs01 hp).mpr t₁,
      (Rearrange.mem_leftHandSet_iff ξ hs01 hq).mpr t₂⟩))
  obtain ⟨U', hU'o, hCU', hsafe⟩ : ∃ U' : Set c.total, IsOpen U' ∧ C ⊆ U' ∧
      ∀ x ∈ U', ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → Φ t₂ x ∈ U' → Φ t₁ x ∈ U₀ := by
    have key : ∀ s ∈ U₀ᶜ, ∃ N O : Set c.total, IsOpen N ∧ s ∈ N ∧ IsOpen O ∧ C ⊆ O ∧
        ∀ x ∈ O, ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → Φ t₂ x ∈ O → Φ t₁ x ∉ N := by
      intro s hs
      have hsC : s ∉ C := fun h => hs (hCU₀ h)
      have sep : ∀ J : Set ℝ, IsCompact J → ∃ N A O : Set c.total, IsOpen N ∧ s ∈ N ∧
          IsOpen O ∧ C ⊆ O ∧ Disjoint A O ∧ ∀ y ∈ N, ∀ t ∈ J, Φ t y ∈ A := by
        intro J hJ
        have hA : IsCompact ((fun t => Φ t s) '' J) :=
          hJ.image (Φc.comp (continuous_id.prodMk continuous_const))
        have hd : Disjoint ((fun t => Φ t s) '' J) C := by
          rw [disjoint_left]
          rintro _ ⟨t, -, rfl⟩ h
          have := Cinv _ h (-t)
          rw [Φg, neg_add_cancel, Φ0] at this
          exact hsC this
        obtain ⟨A, O, hAo, hOo, hAs, hOs, hAO⟩ :=
          SeparatedNhds.of_isCompact_isCompact hA hCc hd
        have htube : IsOpen {y | ∀ t ∈ J, Φ t y ∈ A} := by
          refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
          refine hJ.eventually_forall_of_forall_eventually fun t ht => ?_
          have hc : Continuous fun z : c.total × ℝ => Φ z.2 z.1 :=
            Φc.comp (continuous_snd.prodMk continuous_fst)
          exact (hAo.preimage hc).mem_nhds (hy t ht)
        exact ⟨_, A, O, htube, fun t ht => hAs ⟨t, ht, rfl⟩, hOo, hOs, hAO, fun y hy => hy⟩
      rcases dichotomy s hsC with ⟨τ, hτ, hlt⟩ | ⟨τ, hτ, hlt⟩
      · obtain ⟨N, A, O, hNo, hsN, hOo, hCO, hAO, hN⟩ := sep (Icc τ 0) isCompact_Icc
        refine ⟨N ∩ (fun y => f (Φ τ y)) ⁻¹' Iio b₀, O ∩ f ⁻¹' Ioi b₀,
          hNo.inter (isOpen_Iio.preimage (hfc.comp
            (Φc.comp (continuous_const.prodMk continuous_id)))), ⟨hsN, hlt⟩,
          hOo.inter (isOpen_Ioi.preimage hfc), fun x hx => ⟨hCO hx, (hUb (hCU hx)).1⟩,
          fun x hx t₁ t₂ h1 _ _ hm => ?_⟩
        have e : Φ (-t₁) (Φ t₁ x) = x := by rw [Φg, neg_add_cancel, Φ0]
        rcases le_or_gt (-t₁) τ with h | h
        · have := Φmono (Φ t₁ x) h
          change f (Φ (-t₁) (Φ t₁ x)) ≤ f (Φ τ (Φ t₁ x)) at this
          rw [e] at this
          exact absurd (hx.2.trans_le this) (not_lt.mpr (le_of_lt hm.2))
        · have := hN _ hm.1 (-t₁) ⟨h.le, neg_nonpos.mpr h1⟩
          rw [e] at this
          exact disjoint_left.mp hAO this hx.1
      · obtain ⟨N, A, O, hNo, hsN, hOo, hCO, hAO, hN⟩ := sep (Icc 0 τ) isCompact_Icc
        refine ⟨N ∩ (fun y => f (Φ τ y)) ⁻¹' Ioi b₁, O ∩ f ⁻¹' Iio b₁,
          hNo.inter (isOpen_Ioi.preimage (hfc.comp
            (Φc.comp (continuous_const.prodMk continuous_id)))), ⟨hsN, hlt⟩,
          hOo.inter (isOpen_Iio.preimage hfc), fun x hx => ⟨hCO hx, (hUb (hCU hx)).2⟩,
          fun x _ t₁ t₂ _ h12 hx hm => ?_⟩
        have e : Φ (t₂ - t₁) (Φ t₁ x) = Φ t₂ x := by rw [Φg, sub_add_cancel]
        rcases le_or_gt τ (t₂ - t₁) with h | h
        · have := Φmono (Φ t₁ x) h
          change f (Φ τ (Φ t₁ x)) ≤ f (Φ (t₂ - t₁) (Φ t₁ x)) at this
          rw [e] at this
          exact absurd (hm.2.trans_le this) (not_lt.mpr (le_of_lt hx.2))
        · have := hN _ hm.1 (t₂ - t₁) ⟨sub_nonneg.mpr h12, h.le⟩
          rw [e] at this
          exact disjoint_left.mp hAO this hx.1
    choose! N O hNo hsN hOo hCO hbad using key
    obtain ⟨T, hT, hcov⟩ := (hU₀o.isClosed_compl.isCompact).elim_nhds_subcover N
      fun s hs => (hNo s hs).mem_nhds (hsN s hs)
    refine ⟨U₀ ∩ ⋂ s ∈ T, O s, hU₀o.inter (isOpen_biInter_finset fun s hs => hOo s (hT s hs)),
      subset_inter hCU₀ (subset_iInter₂ fun s hs => hCO s (hT s hs)),
      fun x hx t₁ t₂ h1 h12 h2 => ?_⟩
    by_contra hc
    obtain ⟨s, hs, hm⟩ := mem_iUnion₂.mp (hcov hc)
    exact hbad s (hT s hs) x (mem_iInter₂.mp hx.2 s hs) t₁ t₂ h1 h12
      (mem_iInter₂.mp h2.2 s hs) hm
  obtain ⟨r, hr, hrbox⟩ : ∃ r > (0 : ℝ), r ≤ r0 ∧ MapsTo S.toFun (box l m r) U' := by
    have hopen : IsOpen (S.domain ∩ S.toFun ⁻¹' U') :=
      S.contMDiffOn.continuousOn.isOpen_inter_preimage S.isOpen_domain hU'o
    obtain ⟨r, hr, h⟩ := exists_box_subset (l := l) (m := m) hopen fun u hu =>
      ⟨S.segment_subset hu, hCU' (hCg ▸ mem_image_of_mem _ hu)⟩
    exact ⟨min r r0, lt_min hr hr0, min_le_right _ _,
      fun u hu => (h (box_mono l m (min_le_left _ _) hu)).2⟩
  have hrdom : box l m r ⊆ S.domain := (box_mono l m hrbox.1).trans hbox0
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (-r0) (1 + r0), S.speed s < M := by
    obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -r0) (b := 1 + r0)).exists_bound_of_continuousOn
      S.contDiff_speed.continuous.continuousOn
    refine ⟨|C₀| + 1, by positivity, fun s hs => ?_⟩
    have := (Real.le_norm_self _).trans (hC₀ s hs)
    linarith [le_abs_self C₀]
  set α : ℝ → ℝ := fun s => Real.smoothTransition ((s + r / 2) / (r / 4)) *
    Real.smoothTransition ((1 + r / 2 - s) / (r / 4)) with hα
  set β : ℝ → ℝ := fun w => Real.smoothTransition ((r ^ 2 / 4 - w) / (r ^ 2 / 8)) with hβ
  have hαs : ContDiff ℝ ∞ α :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hβs : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hα0 : ∀ s, 0 ≤ α s := fun s =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hα1 : ∀ s ∈ Icc (0 : ℝ) 1, α s = 1 := by
    intro s hs
    have h1 : 1 ≤ (s + r / 2) / (r / 4) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hs.1]
    have h2 : 1 ≤ (1 + r / 2 - s) / (r / 4) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hs.2]
    change Real.smoothTransition _ * Real.smoothTransition _ = 1
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]
  have hβ1 : ∀ w, w ≤ r ^ 2 / 8 → β w = 1 := by
    intro w hw
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  set bump : Model l m → ℝ := fun u => M * (α u.1 * β (‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2)) with hbump
  have hbs : ContDiff ℝ ∞ bump :=
    contDiff_const.mul ((hαs.comp contDiff_fst).mul (hβs.comp
      (((contDiff_fst.comp contDiff_snd).norm_sq ℝ).add
        ((contDiff_snd.comp contDiff_snd).norm_sq ℝ))))
  have hbsupp : ∀ u, bump u ≠ 0 → u ∈ box l m (r / 2) := by
    intro u hu
    have h1 : α u.1 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hu)
    have h2 : β (‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hu)
    have pos : ∀ t, Real.smoothTransition t ≠ 0 → 0 < t := fun t ht =>
      not_le.mp fun h => ht (Real.smoothTransition.zero_of_nonpos h)
    have a1 := pos _ (left_ne_zero_of_mul h1)
    have a2 := pos _ (right_ne_zero_of_mul h1)
    have a3 := pos _ h2
    rw [div_pos_iff_of_pos_right (by positivity)] at a1 a2 a3
    have small : ∀ x : ℝ, 0 ≤ x → x ^ 2 < r ^ 2 / 4 → x ≤ r / 2 := fun x hx h => by
      nlinarith
    refine ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.mpr ?_⟩
    rw [Prod.norm_def]
    refine max_le (small _ (norm_nonneg _) ?_) (small _ (norm_nonneg _) ?_)
    · nlinarith [sq_nonneg ‖u.2.2‖]
    · nlinarith [sq_nonneg ‖u.2.1‖]
  have hhalf : box l m (r / 2) ⊆ openBox l m r := fun u hu =>
    ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
      closedBall_subset_ball (half_lt_self hr) hu.2⟩
  have hhalfdom : box l m (r / 2) ⊆ S.domain :=
    hhalf.trans ((openBox_subset_box l m r).trans hrdom)
  set Kc := S.toFun '' box l m (r / 2) with hKc
  have hKcc : IsCompact Kc := (isCompact_box l m (r / 2)).image_of_continuousOn
    (S.contMDiffOn.continuousOn.mono hhalfdom)
  have hKU' : Kc ⊆ U' := by
    rintro _ ⟨u, hu, rfl⟩
    exact hrbox.2 (box_mono l m (half_le_self hr.le) hu)
  have hKU₀ : Kc ⊆ U₀ := by
    refine image_mono (hhalf.trans ?_)
    exact prod_mono (Ioo_subset_Ioo (neg_le_neg hrbox.1) (by linarith [hrbox.1]))
      (ball_subset_ball hrbox.1)
  have hKU : Kc ⊆ U := (image_mono hhalfdom).trans S.image_subset
  set D : Model l m → E := fun u =>
    mfderiv 𝓘(ℝ, Model l m) I S.toFun u (((1 : ℝ), 0) : Model l m) with hD
  set Ω := S.toFun '' S.domain with hΩ
  have hΩo : IsOpen Ω := S.isOpen_image S.isOpen_domain Subset.rfl
  set coef : c.total → ℝ := fun x => bump (S.inverse x) / S.factor (S.inverse x) with hcoef
  have hΩdom : ∀ x ∈ Ω, S.inverse x ∈ S.domain ∧ S.toFun (S.inverse x) = x := by
    rintro _ ⟨u, hu, rfl⟩
    rw [S.inverse_apply hu]
    exact ⟨hu, rfl⟩
  classical
  set ξ₂ : Π x : c.total, TangentSpace I x := fun x =>
    if x ∈ Ω then ξ.toFun x - coef x • (show TangentSpace I x from D (S.inverse x))
    else ξ.toFun x with hξ₂
  have hoff : ∀ x, (x ∈ Ω → bump (S.inverse x) = 0) → ξ₂ x = ξ.toFun x := by
    intro x h
    by_cases hx : x ∈ Ω
    · refine (ite_eq_left hx).trans ?_
      have : coef x = 0 := by
        change bump (S.inverse x) / _ = 0
        rw [h hx, zero_div]
      rw [this, zero_smul, sub_zero]
    · exact ite_eq_right hx
  have hoffK : ∀ x ∉ Kc, ξ₂ x = ξ.toFun x := by
    intro x hx
    refine hoff x fun hxΩ => ?_
    by_contra h
    exact hx ((hΩdom x hxΩ).2 ▸ mem_image_of_mem _ (hbsupp _ h))
  have hdg : ∀ u ∈ S.domain,
      mfderiv 𝓘(ℝ, Model l m) I S.toFun u
        (modelField S.speed u - bump u • (((1 : ℝ), 0) : Model l m)) =
          S.factor u • ξ₂ (S.toFun u) := by
    intro u hu
    have hx : S.toFun u ∈ Ω := mem_image_of_mem _ hu
    have e : ξ₂ (S.toFun u) = ξ.toFun (S.toFun u) -
        (bump u / S.factor u) • (show TangentSpace I (S.toFun u) from D u) := by
      refine (ite_eq_left hx).trans ?_
      change ξ.toFun (S.toFun u) - (bump (S.inverse (S.toFun u)) /
        S.factor (S.inverse (S.toFun u))) •
          (show TangentSpace I (S.toFun u) from D (S.inverse (S.toFun u))) = _
      rw [S.inverse_apply hu]
    refine (map_sub (mfderiv 𝓘(ℝ, Model l m) I S.toFun u) _ _).trans ?_
    rw [e, smul_sub, smul_smul, mul_div_cancel₀ _ (S.factor_pos u hu).ne']
    refine congr_arg₂ (· - ·) (S.field u hu) ?_
    exact map_smul (mfderiv 𝓘(ℝ, Model l m) I S.toFun u) (bump u) _
  have hξ₂s : Rearrange.IsSmoothField ξ₂ := by
    intro x
    by_cases hx : x ∈ Ω
    swap
    · have hxK : x ∉ Kc := fun h => hx (image_mono hhalfdom h)
      refine (ξ.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hKcc.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      exact congrArg (Bundle.TotalSpace.mk' E y) (hoffK y hy)
    have hinvs : ContMDiffOn I 𝓘(ℝ, Model l m) ∞ S.inverse Ω := by
      rintro _ ⟨u, hu, rfl⟩
      exact (S.contMDiffAt_inverse hu).contMDiffWithinAt
    have hcoefs : ContMDiffOn I 𝓘(ℝ) ∞ coef Ω := by
      have h1 : ContDiffOn ℝ ∞ (fun u => bump u / S.factor u) S.domain :=
        hbs.contDiffOn.div S.contDiffOn_factor fun u hu => (S.factor_pos u hu).ne'
      exact h1.contMDiffOn.comp hinvs fun y hy => (hΩdom y hy).1
    have htan := S.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (by exact_mod_cast le_rfl)
      S.isOpen_domain.uniqueMDiffOn
    have hsec : ContMDiff 𝓘(ℝ, Model l m) (𝓘(ℝ, Model l m)).tangent ∞
        (fun u : Model l m => (⟨u, (((1 : ℝ), 0) : Model l m)⟩ :
          TangentBundle 𝓘(ℝ, Model l m) (Model l m))) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have hpair : ContMDiffOn I (𝓘(ℝ, Model l m)).tangent ∞
        (fun y => (⟨S.inverse y, (((1 : ℝ), 0) : Model l m)⟩ :
          TangentBundle 𝓘(ℝ, Model l m) (Model l m))) Ω := hsec.comp_contMDiffOn hinvs
    have hDs : ContMDiffOn I I.tangent ∞
        (fun y => (⟨y, show TangentSpace I y from D (S.inverse y)⟩ : TangentBundle I c.total))
        Ω := by
      refine (htan.comp hpair fun y hy => ?_).congr fun y hy => ?_
      · exact (hΩdom y hy).1
      have h := hΩdom y hy
      change _ = tangentMapWithin 𝓘(ℝ, Model l m) I S.toFun S.domain
        ⟨S.inverse y, (((1 : ℝ), 0) : Model l m)⟩
      unfold tangentMapWithin
      rw [mfderivWithin_of_isOpen S.isOpen_domain h.1]
      change (⟨y, _⟩ : TangentBundle I c.total) = ⟨S.toFun (S.inverse y), _⟩
      refine Bundle.TotalSpace.ext h.2.symm ?_
      exact heq_of_eq rfl
    have h1 := ((ξ.contMDiff.contMDiffOn (s := Ω)).sub_section
      (hcoefs.smul_section hDs)).contMDiffAt (hΩo.mem_nhds hx)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hΩo.mem_nhds hx] with y hy
    exact congrArg (Bundle.TotalSpace.mk' E y) (ite_eq_left hy)
  set χ₀ : ℝ → ℝ := fun s => Real.smoothTransition ((s - b₀ / 4) / (b₀ / 4)) *
    Real.smoothTransition ((1 - s - (1 - b₁) / 4) / ((1 - b₁) / 4)) with hχ₀
  have hb₁' : 0 < 1 - b₁ := sub_pos.mpr hb₁
  have hχ₀s : ContDiff ℝ ∞ χ₀ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp
        (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _))
  have hχ₀1 : ∀ s, b₀ / 2 ≤ s → s ≤ 1 - (1 - b₁) / 2 → χ₀ s = 1 := by
    intro s h1 h2
    have a1 : 1 ≤ (s - b₀ / 4) / (b₀ / 4) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have a2 : 1 ≤ (1 - s - (1 - b₁) / 4) / ((1 - b₁) / 4) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    change Real.smoothTransition _ * Real.smoothTransition _ = 1
    rw [Real.smoothTransition.one_of_one_le a1, Real.smoothTransition.one_of_one_le a2, mul_one]
  have hχ₀0 : ∀ s, s = 0 ∨ s = 1 → χ₀ s = 0 := by
    rintro s (rfl | rfl)
    · have : (0 - b₀ / 4) / (b₀ / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      change Real.smoothTransition _ * _ = 0
      rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
    · have : (1 - 1 - (1 - b₁) / 4) / ((1 - b₁) / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      change _ * Real.smoothTransition _ = 0
      rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]
  have hboundary : ∀ x ∈ I.boundary c.total, ξ₂ x = ξ.toFun x := by
    intro x hx
    refine hoffK x fun h => ?_
    have hxU := hKU h
    rw [c.boundary_total] at hx
    rcases hx with (h' | h') | h'
    · have := (f.eq_zero_iff x).mpr h'
      exact absurd (h01 x hxU).1 (by rw [this]; exact lt_irrefl _)
    · exact disjoint_left.mp hUs hxU h'
    · have := (f.eq_one_iff x).mpr h'
      exact absurd (h01 x hxU).2 (by rw [this]; exact lt_irrefl _)
  set X₂ : Π x : c.total, TangentSpace I x := fun x => Rearrange.speed (f x) • ξ₂ x with hX₂
  set X₃ : Π x : c.total, TangentSpace I x := fun x => χ₀ (f x) • ξ₂ x with hX₃
  have hX₂s : Rearrange.IsSmoothField X₂ :=
    ContMDiff.smul_section (Rearrange.contDiff_speed.contMDiff.comp f.contMDiff) hξ₂s
  have hX₃s : Rearrange.IsSmoothField X₃ :=
    ContMDiff.smul_section (hχ₀s.contMDiff.comp f.contMDiff) hξ₂s
  have hX₂t : Rearrange.IsBoundaryTangent X₂ :=
    isBoundaryTangent_of_eq_boundary (Rearrange.isBoundaryTangent_field ξ) fun x hx => by
      change Rearrange.speed (f x) • ξ₂ x = Rearrange.speed (f x) • ξ.toFun x
      rw [hboundary x hx]
  have hX₃t : Rearrange.IsBoundaryTangent X₃ :=
    isBoundaryTangent_of_eq_boundary
      (Rearrange.isBoundaryTangent_scaled ξ (h := fun x => χ₀ (f x)) fun x hx => hχ₀0 _ hx)
      fun x hx => by
        change χ₀ (f x) • ξ₂ x = χ₀ (f x) • ξ.toFun x
        rw [hboundary x hx]
  obtain ⟨Φ₂, Φ₂s, Φ₂0, Φ₂g, Φ₂i⟩ := Rearrange.exists_flow hX₂s hX₂t
  obtain ⟨Θ, Θs, Θ0, Θg, Θi⟩ := Rearrange.exists_flow hX₃s hX₃t
  have Φ₂c : ∀ x, Continuous fun t => Φ₂ t x := fun x =>
    Φ₂s.continuous.comp (continuous_id.prodMk continuous_const)
  have Θc : Continuous (uncurry Θ) := Θs.continuous
  have leave : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ x, ∃ t, 0 ≤ t ∧ Φ₂ (σ * t) x ∉ S.toFun '' box l m r0 := by
    intro σ hσ x
    by_contra hcon
    have hin : ∀ t, 0 ≤ t → Φ₂ (σ * t) x ∈ S.toFun '' box l m r0 := fun t ht => by
      by_contra h
      exact hcon ⟨t, ht, h⟩
    have hinΩ : ∀ t, 0 ≤ t → Φ₂ (σ * t) x ∈ Ω := fun t ht => image_mono hbox0 (hin t ht)
    set u : ℝ → Model l m := fun t => S.inverse (Φ₂ (σ * t) x)
    have hubox : ∀ t, 0 ≤ t → u t ∈ box l m r0 := by
      intro t ht
      obtain ⟨w, hw, he⟩ := hin t ht
      change S.inverse (Φ₂ (σ * t) x) ∈ _
      rw [← he, S.inverse_apply (hbox0 hw)]
      exact hw
    set a : ℝ → ℝ := fun t => Rearrange.speed (f (S.toFun (u t))) / S.factor (u t)
    obtain ⟨a₀, ha₀, ha⟩ : ∃ a₀ > (0 : ℝ), ∀ w ∈ box l m r0,
        a₀ ≤ Rearrange.speed (f (S.toFun w)) / S.factor w := by
      have hcont : ContinuousOn (fun w => Rearrange.speed (f (S.toFun w)) / S.factor w)
          (box l m r0) := by
        refine ContinuousOn.div ?_ (S.contDiffOn_factor.continuousOn.mono hbox0)
          fun w hw => (S.factor_pos w (hbox0 hw)).ne'
        exact Rearrange.contDiff_speed.continuous.comp_continuousOn
          (hfc.comp_continuousOn (S.contMDiffOn.continuousOn.mono hbox0))
      obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_box l m r0).exists_isMinOn
        ⟨_, hubox 0 le_rfl⟩ hcont
      refine ⟨_, div_pos ?_ (S.factor_pos w₀ (hbox0 hw₀)), fun w hw => hmin hw⟩
      exact Rearrange.speed_pos (h01 _ (S.mapsTo (hbox0 hw₀)))
    refine not_forall_mem_box S.contDiff_speed.continuous S.speed_neg hαs.continuous hα0 hα1
      (by positivity : (0 : ℝ) < r ^ 2 / 8) hβ1 hM0 hM hσ (u := u) (a := a) ha₀
      (fun t ht => ha _ (hubox t ht)) (fun t ht => ?_) hubox
    have hxt := hinΩ t ht
    have hdom := (hΩdom _ hxt).1
    have hgu : S.toFun (u t) = Φ₂ (σ * t) x := (hΩdom _ hxt).2
    have hlin : HasDerivAt (fun t : ℝ => σ * t) σ t := by
      simpa using (hasDerivAt_id t).const_mul σ
    have hγ := (Φ₂i x (σ * t)).comp t hlin.hasFDerivAt.hasMFDerivAt
    have hu : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Model l m) u t :=
      ((S.contMDiffAt_inverse hdom).mdifferentiableAt (by simp) |> fun h =>
        (show MDifferentiableAt I 𝓘(ℝ, Model l m) S.inverse (Φ₂ (σ * t) x) from
          hgu ▸ h).comp t hγ.mdifferentiableAt)
    have hg : MDifferentiableAt 𝓘(ℝ, Model l m) I S.toFun (u t) :=
      (S.contMDiffOn.contMDiffAt (S.isOpen_domain.mem_nhds hdom)).mdifferentiableAt (by simp)
    have hev : (S.toFun ∘ u) =ᶠ[𝓝 t] fun t => Φ₂ (σ * t) x := by
      have hn : ∀ᶠ t' in 𝓝 t, Φ₂ (σ * t') x ∈ Ω :=
        ((Φ₂c x).comp (continuous_const.mul continuous_id)).continuousAt.preimage_mem_nhds
          (hΩo.mem_nhds hxt)
      filter_upwards [hn] with t' ht'
      exact (hΩdom _ ht').2
    have hcomp := (hg.hasMFDerivAt.comp t hu.hasMFDerivAt).congr_of_eventuallyEq hev.symm
    have huniq := hasMFDerivAt_unique hcomp hγ
    have h1 := DFunLike.congr_fun huniq (1 : ℝ)
    have hud : HasDerivAt u (mfderiv 𝓘(ℝ) 𝓘(ℝ, Model l m) u t (1 : ℝ)) t := by
      have h : HasFDerivAt (𝕜 := ℝ) u
          (show ℝ →L[ℝ] Model l m from mfderiv 𝓘(ℝ) 𝓘(ℝ, Model l m) u t) t :=
        hasMFDerivAt_iff_hasFDerivAt.mp hu.hasMFDerivAt
      exact h.hasDerivAt
    refine hud.congr_deriv ?_
    obtain ⟨e, he⟩ := S.isInvertible _ hdom
    have hinj : Injective (show Model l m →L[ℝ] E from mfderiv 𝓘(ℝ, Model l m) I S.toFun (u t)) := by
      intro a b hab
      have e' := DFunLike.congr_fun he
      exact e.injective ((e' a).trans (hab.trans (e' b).symm))
    refine hinj ?_
    change mfderiv 𝓘(ℝ, Model l m) I S.toFun (u t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, Model l m) u t (1 : ℝ)) =
      mfderiv 𝓘(ℝ, Model l m) I S.toFun (u t)
        ((σ * a t) • (modelField S.speed (u t) - bump (u t) • (((1 : ℝ), 0) : Model l m)))
    refine h1.trans ?_
    refine Eq.trans ?_ (map_smul (mfderiv 𝓘(ℝ, Model l m) I S.toFun (u t)) (σ * a t) _).symm
    rw [hdg _ hdom, smul_smul]
    have hsc : σ * a t * S.factor (u t) = σ * Rearrange.speed (f (S.toFun (u t))) := by
      change σ * (Rearrange.speed (f (S.toFun (u t))) / S.factor (u t)) * S.factor (u t) = _
      rw [mul_assoc, div_mul_cancel₀ _ (S.factor_pos _ hdom).ne']
    rw [hsc]
    have key : ∀ y, y = Φ₂ (σ * t) x →
        (show E from ((1 : ℝ →L[ℝ] ℝ).smulRight (X₂ (Φ₂ (σ * t) x))).comp
          (ContinuousLinearMap.toSpanSingleton ℝ σ) (1 : ℝ)) =
          (show E from (σ * Rearrange.speed (f y)) • ξ₂ y) := by
      rintro y rfl
      change (ContinuousLinearMap.toSpanSingleton ℝ σ (1 : ℝ)) • (show E from X₂ (Φ₂ (σ * t) x)) = _
      rw [ContinuousLinearMap.toSpanSingleton_apply_one, mul_smul]
      rfl
    exact key _ hgu
  have gK : ∀ z, (z = p ∨ z = q) → z ∈ S.toFun '' openBox l m (r / 2) := by
    rintro z (rfl | rfl)
    · exact ⟨0, segment_subset_openBox l m (half_pos hr) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
        S.apply_zero⟩
    · exact ⟨(1, 0), segment_subset_openBox l m (half_pos hr) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
        S.apply_one⟩
  have hKo : IsOpen (S.toFun '' openBox l m (r / 2)) :=
    S.isOpen_image (isOpen_openBox _ _ _) ((openBox_subset_box _ _ _).trans hhalfdom)
  have hKo' : S.toFun '' openBox l m (r / 2) ⊆ Kc := image_mono (openBox_subset_box _ _ _)
  set Ob := S.toFun '' (S.domain ∩ {u | bump u ≠ 0}) with hOb
  have hObo : IsOpen Ob := S.isOpen_image
    (S.isOpen_domain.inter (isOpen_ne.preimage hbs.continuous)) inter_subset_left
  have hObK : Ob ⊆ Kc := by
    rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
    exact mem_image_of_mem _ (hbsupp u hu)
  have hoffOb : ∀ x ∉ Ob, ξ₂ x = ξ.toFun x := by
    intro x hx
    refine hoff x fun hxΩ => ?_
    by_contra h
    exact hx ((hΩdom x hxΩ).2 ▸ mem_image_of_mem _ ⟨(hΩdom x hxΩ).1, h⟩)
  have Φi : ∀ z, IsMIntegralCurve (fun t => Φ t z) (Rearrange.field ξ) := fun z =>
    Rearrange.isMIntegralCurve_flow ξ z
  have agree : ∀ z T, 0 ≤ T → (∀ s ∈ Ioo 0 T, Φ₂ s z ∉ Kc) → ∀ s ∈ Icc 0 T, Φ₂ s z = Φ s z := by
    intro z T hT hout s hs
    rcases hT.lt_or_eq with hT' | hT'
    swap
    · obtain rfl : s = 0 := le_antisymm (hs.2.trans hT'.symm.le) hs.1
      rw [Φ₂0, Φ0]
    have hnOb : ∀ s ∈ Icc 0 T, Φ₂ s z ∉ Ob := by
      intro s hs h
      have hn : {s | Φ₂ s z ∈ Ob} ∈ 𝓝 s := (hObo.preimage (Φ₂c z)).mem_nhds h
      have hcl : s ∈ closure (Ioo 0 T) := by
        rw [closure_Ioo hT'.ne]
        exact hs
      obtain ⟨s', h1, h2⟩ := mem_closure_iff_nhds.mp hcl _ hn
      exact hout s' h2 (hObK h1)
    have hcur : IsMIntegralCurveOn (fun t => Φ₂ t z) (Rearrange.field ξ) (Icc 0 T) := by
      intro t ht
      have h := ((Φ₂i z) t).hasMFDerivWithinAt (s := Icc 0 T)
      have e : X₂ (Φ₂ t z) = Rearrange.field ξ (Φ₂ t z) := by
        change Rearrange.speed _ • ξ₂ _ = Rearrange.speed _ • ξ.toFun _
        rw [hoffOb _ (hnOb t ht)]
      rw [e] at h
      exact h
    exact Rearrange.eqOn_Icc_of_isMIntegralCurveOn (Rearrange.isSmoothField_field ξ)
      (Rearrange.isBoundaryTangent_field ξ) hT hcur (Φi z) (by rw [Φ₂0, Φ0]) hs
  have agree' : ∀ z T, 0 ≤ T → (∀ s ∈ Ioo 0 T, Φ₂ (-s) z ∉ Kc) → ∀ s ∈ Icc 0 T,
      Φ₂ (-s) z = Φ (-s) z := by
    intro z T hT hout s hs
    set w := Φ₂ (-T) z
    have shift : ∀ t, Φ₂ t w = Φ₂ (t - T) z := fun t => by
      change Φ₂ t (Φ₂ (-T) z) = _
      rw [Φ₂g, ← sub_eq_add_neg]
    have h := agree w T hT fun t ht => by
      rw [shift, show t - T = -(T - t) by ring]
      exact hout _ ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    have hz : z = Φ T w := by
      rw [← h T ⟨hT, le_rfl⟩, shift, sub_self, Φ₂0]
    have h' := h (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    rw [shift, show T - s - T = -s by ring] at h'
    rw [h', hz, Φg, neg_add_eq_sub]
  have leave1 : ∀ x, ∃ t, 0 ≤ t ∧ Φ₂ t x ∉ U₀ := fun x => by
    obtain ⟨t, ht, h⟩ := leave 1 (Or.inl rfl) x
    rw [one_mul] at h
    exact ⟨t, ht, fun hm => h (image_mono (openBox_subset_box _ _ _) hm)⟩
  have leave2 : ∀ x, ∃ t, 0 ≤ t ∧ Φ₂ (-t) x ∉ U₀ := fun x => by
    obtain ⟨t, ht, h⟩ := leave (-1) (Or.inr rfl) x
    rw [neg_one_mul] at h
    exact ⟨t, ht, fun hm => h (image_mono (openBox_subset_box _ _ _) hm)⟩
  have up : ∀ x, b₀ ≤ f x → ∃ t, 0 ≤ t ∧ b₁ < f (Φ₂ t x) := by
    refine fun x hx => exists_gt_of_flows (Ψ₁ := Φ) (Ψ₂ := Φ₂) (φ := f) (Kc := Kc) (U₀ := U₀)
      hKcc.isClosed hKU₀ Φ₂c Φ₂g agree (fun z hz t₁ t₂ h1 h12 h2 => ?_) leave1 Φmono Φ0
      (fun z hz => (hUb (hKU hz)).1.le) (fun y hy hb => ?_) x hx
    · exact hsafe z (hKU' hz) t₁ t₂ h1 h12 (hKU' h2)
    have hy1 : f y ≤ b₁ := by simpa only [Φ0] using hb 0 le_rfl
    obtain ⟨z, hz, -, ht⟩ := fwd_crit y ⟨hy, hy1⟩ hb
    have hev := ht.eventually (hKo.mem_nhds (gK z hz))
    obtain ⟨t, h1, h2⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨t, h2, hKo' h1⟩
  have down : ∀ x, f x ≤ b₁ → ∃ t, 0 ≤ t ∧ f (Φ₂ (-t) x) < b₀ := by
    intro x hx
    have h := exists_gt_of_flows (Ψ₁ := fun t => Φ (-t)) (Ψ₂ := fun t => Φ₂ (-t))
      (φ := fun z => 1 - f z) (Kc := Kc) (U₀ := U₀) (lo := 1 - b₁) (hi := 1 - b₀)
      hKcc.isClosed hKU₀ (fun x => (Φ₂c x).comp continuous_neg)
      (fun s t x => by
        rw [Φ₂g, neg_add])
      agree' (fun z hz t₁ t₂ h1 h12 h2 => by
        set w := Φ (-t₂) z with hw
        have e1 : Φ (t₂ - t₁) w = Φ (-t₁) z := by
          rw [hw, Φg]
          congr 1
          ring
        have e2 : Φ t₂ w = z := by rw [hw, Φg, add_neg_cancel, Φ0]
        change Φ (-t₁) z ∈ U₀
        rw [← e1]
        exact hsafe w (hKU' h2) (t₂ - t₁) t₂ (sub_nonneg.mpr h12) (sub_le_self _ h1)
          (e2.symm ▸ hKU' hz))
      leave2 (fun x s t hst => by
        have := Φmono x (neg_le_neg hst)
        change f (Φ (-t) x) ≤ f (Φ (-s) x) at this
        change 1 - f (Φ (-s) x) ≤ 1 - f (Φ (-t) x)
        linarith)
      (fun x => by
        rw [neg_zero, Φ0])
      (fun z hz => by linarith [(hUb (hKU hz)).2]) (fun y hy hb => by
        have hy0 : b₀ ≤ f y := by
          have := hb 0 le_rfl
          change 1 - f (Φ (-0) y) ≤ 1 - b₀ at this
          rw [neg_zero, Φ0] at this
          linarith
        have hb' : ∀ t, t ≤ 0 → b₀ ≤ f (Φ t y) := fun t ht => by
          have := hb (-t) (neg_nonneg.mpr ht)
          change 1 - f (Φ (- -t) y) ≤ 1 - b₀ at this
          rw [neg_neg] at this
          linarith
        obtain ⟨z, hz, -, ht⟩ := bwd_crit y ⟨hy0, by linarith⟩ hb'
        have hev := (ht.comp tendsto_neg_atTop_atBot).eventually (hKo.mem_nhds (gK z hz))
        obtain ⟨t, h1, h2⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
        exact ⟨t, h2, hKo' h1⟩) x (by linarith)
    obtain ⟨t, ht, h⟩ := h
    exact ⟨t, ht, by linarith⟩
  set Δ : c.total → ℝ := fun x => show ℝ from mfderiv I 𝓘(ℝ) f x (ξ₂ x) with hΔ
  have hΔs : ContMDiff I 𝓘(ℝ) ∞ Δ := by
    have h₁ := (f.contMDiff.contMDiff_tangentMap (m := ∞) (by exact_mod_cast le_rfl)).comp hξ₂s
    exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp h₁
  have Δ2 : ∀ x t, HasDerivAt (fun t => f (Φ₂ t x))
      (Rearrange.speed (f (Φ₂ t x)) * Δ (Φ₂ t x)) t := by
    intro x t
    refine (hasDerivAt_comp_curve f.contMDiff (Φ₂i x) t).congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (Φ₂ t x)
      (Rearrange.speed (f (Φ₂ t x)) • ξ₂ (Φ₂ t x))) = _
    rw [map_smul]
    rfl
  have Δ3 : ∀ x t, HasDerivAt (fun t => f (Θ t x)) (χ₀ (f (Θ t x)) * Δ (Θ t x)) t := by
    intro x t
    refine (hasDerivAt_comp_curve f.contMDiff (Θi x) t).congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (Θ t x) (χ₀ (f (Θ t x)) • ξ₂ (Θ t x))) = _
    rw [map_smul]
    rfl
  have hξrate : ∀ x ∉ Kc, Δ x = Rearrange.rate ξ x := by
    intro x hx
    change (show ℝ from mfderiv I 𝓘(ℝ) f x (ξ₂ x)) = _
    rw [hoffK x hx]
    rfl
  obtain ⟨ρ, hρ, hρK, hρcrit, hρb, hρ0, hρ1⟩ : ∃ ρ > (0 : ℝ),
      (∀ x ∈ Kc, b₀ + ρ < f x ∧ f x < b₁ - ρ) ∧
      (∀ x ∈ f.criticalPoints, ρ < |f x - b₀| ∧ ρ < |f x - b₁|) ∧
      2 * ρ < b₁ - b₀ ∧ ρ < b₀ / 2 ∧ ρ < (1 - b₁) / 2 := by
    have hn : ∀ᶠ ρ in 𝓝 (0 : ℝ), (∀ x ∈ Kc, b₀ + ρ < f x ∧ f x < b₁ - ρ) ∧
        (∀ x ∈ f.criticalPoints, ρ < |f x - b₀| ∧ ρ < |f x - b₁|) ∧
        2 * ρ < b₁ - b₀ ∧ ρ < b₀ / 2 ∧ ρ < (1 - b₁) / 2 := by
      have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ x ∈ Kc, b₀ + ρ < f x ∧ f x < b₁ - ρ := by
        refine hKcc.eventually_forall_of_forall_eventually fun x hx => ?_
        have h := hUb (hKU hx)
        have c1 : Continuous fun z : ℝ × c.total => b₀ + z.1 := continuous_const.add continuous_fst
        have c2 : Continuous fun z : ℝ × c.total => f z.2 := hfc.comp continuous_snd
        have c3 : Continuous fun z : ℝ × c.total => b₁ - z.1 := continuous_const.sub continuous_fst
        exact ((isOpen_lt c1 c2).inter (isOpen_lt c2 c3)).mem_nhds
          ⟨by simpa using h.1, by simpa using h.2⟩
      have h2 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ x ∈ f.criticalPoints,
          ρ < |f x - b₀| ∧ ρ < |f x - b₁| := by
        refine (ξ.finite_criticalPoints.eventually_all).mpr fun x hx => ?_
        have hne : ∀ b, b = b₀ ∨ b = b₁ → 0 < |f x - b| := by
          intro b hb
          refine abs_pos.mpr (sub_ne_zero.mpr fun h => ?_)
          have hIcc : f x ∈ Icc b₀ b₁ := by
            rw [h]
            rcases hb with rfl | rfl
            · exact ⟨le_rfl, (hpb.trans (hpq.trans hqb)).le⟩
            · exact ⟨(hpb.trans (hpq.trans hqb)).le, le_rfl⟩
          have hU : x ∈ U := by
            rcases honly x hx hIcc with rfl | rfl
            exacts [hpU, hqU]
          have := hUb hU
          rcases hb with rfl | rfl
          · exact absurd this.1 (by rw [h]; exact lt_irrefl _)
          · exact absurd this.2 (by rw [h]; exact lt_irrefl _)
        exact (eventually_lt_nhds (hne b₀ (Or.inl rfl))).and
          (eventually_lt_nhds (hne b₁ (Or.inr rfl)))
      have h3 : ∀ᶠ ρ in 𝓝 (0 : ℝ), 2 * ρ < b₁ - b₀ := by
        have : (0 : ℝ) < (b₁ - b₀) / 2 := by
          have := hpb.trans (hpq.trans hqb)
          linarith
        filter_upwards [Iio_mem_nhds this] with ρ (hρ : ρ < (b₁ - b₀) / 2)
        linarith
      filter_upwards [h1, h2, h3, Iio_mem_nhds (half_pos hb₀),
        Iio_mem_nhds (half_pos hb₁')] with ρ a1 a2 a3 a4 a5
      exact ⟨a1, a2, a3, a4, a5⟩
    obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp hn
    exact ⟨d / 2, half_pos hd, h (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]
      exact half_lt_self hd)⟩
  have near : ∀ x b, b = b₀ ∨ b = b₁ → |f x - b| ≤ ρ →
      x ∉ Kc ∧ χ₀ (f x) = 1 ∧ 0 < Δ x := by
    intro x b hb hx
    have h := abs_le.mp hx
    have hxK : x ∉ Kc := fun hm => by
      have := hρK x hm
      rcases hb with rfl | rfl
      · linarith [this.1]
      · linarith [this.2]
    have hbb : b₀ < b₁ := hpb.trans (hpq.trans hqb)
    have hχ : χ₀ (f x) = 1 := by
      refine hχ₀1 _ ?_ ?_ <;> rcases hb with rfl | rfl <;> linarith [h.1, h.2]
    have hcr : x ∉ f.criticalPoints := fun hc => by
      have := hρcrit x hc
      rcases hb with rfl | rfl
      · linarith [this.1]
      · linarith [this.2]
    exact ⟨hxK, hχ, (hξrate x hxK) ▸ Rearrange.rate_pos ξ hcr⟩
  have pos3 : ∀ b, b = b₀ ∨ b = b₁ → ∀ x t, f (Θ t x) = b →
      0 < χ₀ (f (Θ t x)) * Δ (Θ t x) := by
    intro b hb x t h
    obtain ⟨-, h1, h2⟩ := near (Θ t x) b hb (by rw [h, sub_self, abs_zero]; exact hρ.le)
    rw [h1, one_mul]
    exact h2
  have pos2 : ∀ b, b = b₀ ∨ b = b₁ → ∀ x t, f (Φ₂ t x) = b →
      0 < Rearrange.speed (f (Φ₂ t x)) * Δ (Φ₂ t x) := by
    intro b hb x t h
    obtain ⟨-, -, h2⟩ := near (Φ₂ t x) b hb (by rw [h, sub_self, abs_zero]; exact hρ.le)
    refine mul_pos (Rearrange.speed_pos ?_) h2
    have hbb : b₀ < b₁ := hpb.trans (hpq.trans hqb)
    rw [h]
    rcases hb with rfl | rfl
    · exact ⟨hb₀, hbb.trans hb₁⟩
    · exact ⟨hb₀.trans hbb, hb₁⟩
  have hbb : b₀ < b₁ := hpb.trans (hpq.trans hqb)
  have hsp : ∀ x, f x ∈ Icc b₀ b₁ → 0 < Rearrange.speed (f x) := fun x hx =>
    Rearrange.speed_pos ⟨hb₀.trans_le hx.1, hx.2.trans_lt hb₁⟩
  have hχsp : ∀ x, f x ∈ Icc b₀ b₁ → χ₀ (f x) = 1 := fun x hx =>
    hχ₀1 _ (by linarith [hx.1]) (by linarith [hx.2])
  have to3 : ∀ {α : ℝ → c.total} {Y X : Π x : c.total, TangentSpace I x} {Ψ : ℝ → c.total → c.total}
      {h : c.total → ℝ}, Rearrange.IsSmoothField X → Rearrange.IsBoundaryTangent X →
      (∀ x, Ψ 0 x = x) → (∀ x, IsMIntegralCurve (fun t => Ψ t x) X) → IsMIntegralCurve α Y →
      Continuous h → ∀ a, 0 ≤ a → (∀ t ∈ Icc 0 a, 0 < h (α t)) →
      (∀ t ∈ Icc 0 a, h (α t) • X (α t) = Y (α t)) → ∃ s, 0 ≤ s ∧ Ψ s (α 0) = α a :=
    fun hX hXt h0 hi hα hh a ha hp he =>
      exists_flow_reparametrize hX hXt h0 hi (hα.isMIntegralCurveOn _) hh ha hp he
  have revcurve : ∀ {γ : ℝ → c.total} {X : Π x : c.total, TangentSpace I x},
      IsMIntegralCurve γ X → IsMIntegralCurve (fun t => γ (-t)) fun x => -X x := by
    intro γ X hγ
    have h := hγ.comp_mul (-1)
    have e1 : (γ ∘ fun t => t * -1) = fun t => γ (-t) := by
      funext t
      simp
    have e2 : ((-1 : ℝ) • X) = fun x => -X x := funext fun x => neg_one_smul ℝ (X x)
    rwa [e1, e2] at h
  have spc : Continuous fun x => Rearrange.speed (f x) := Rearrange.contDiff_speed.continuous.comp hfc
  have h23 : ∀ x, f x ∈ Icc b₀ b₁ → ∀ t, f (Φ₂ t x) ∈ Icc b₀ b₁ →
      (∀ s ∈ uIcc 0 t, f (Φ₂ s x) ∈ Icc b₀ b₁) → ∃ s, Θ s x = Φ₂ t x := by
    intro x hx t _ hbet
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hbet
      obtain ⟨s, -, hs⟩ := to3 (α := fun s => Φ₂ s x) (Y := X₂) (X := X₃) (Ψ := Θ)
        (h := fun x => Rearrange.speed (f x)) hX₃s hX₃t Θ0 Θi (Φ₂i x) spc t ht
        (fun s hs => hsp _ (hbet s hs)) (fun s hs => by
          change Rearrange.speed _ • (χ₀ _ • ξ₂ _) = Rearrange.speed _ • ξ₂ _
          rw [hχsp _ (hbet s hs), one_smul])
      exact ⟨s, by simpa only [Φ₂0] using hs⟩
    · rw [uIcc_of_ge ht] at hbet
      have hmem : ∀ s ∈ Icc 0 (-t), f (Φ₂ (-s) x) ∈ Icc b₀ b₁ := fun s hs =>
        hbet (-s) ⟨by linarith [hs.2], neg_nonpos.mpr hs.1⟩
      obtain ⟨s, -, hs⟩ := to3 (α := fun s => Φ₂ (-s) x) (Y := fun x => -X₂ x)
        (X := fun x => -X₃ x) (Ψ := fun s => Θ (-s)) (h := fun x => Rearrange.speed (f x))
        (Rearrange.isSmoothField_neg hX₃s) (Rearrange.isBoundaryTangent_neg hX₃t)
        (fun x => by
          rw [neg_zero, Θ0])
        (fun x => revcurve (Θi x)) (revcurve (Φ₂i x)) spc (-t) (neg_nonneg.mpr ht)
        (fun s hs => hsp _ (hmem s hs)) (fun s hs => by
          change Rearrange.speed _ • -(χ₀ _ • ξ₂ _) = -(Rearrange.speed _ • ξ₂ _)
          rw [hχsp _ (hmem s hs), one_smul, smul_neg])
      exact ⟨-s, by simpa only [neg_zero, Φ₂0, neg_neg] using hs⟩
  have h32 : ∀ x, ∀ t, (∀ s ∈ uIcc 0 t, f (Θ s x) ∈ Icc b₀ b₁) → ∃ s, Φ₂ s x = Θ t x := by
    intro x t hbet
    set h : c.total → ℝ := fun x => (max (Rearrange.speed (f x))
      (min (Rearrange.speed b₀) (Rearrange.speed b₁)))⁻¹ with hh'
    have hm : 0 < min (Rearrange.speed b₀) (Rearrange.speed b₁) :=
      lt_min (Rearrange.speed_pos ⟨hb₀, hbb.trans hb₁⟩)
        (Rearrange.speed_pos ⟨hb₀.trans hbb, hb₁⟩)
    have hhc : Continuous h := (spc.max continuous_const).inv₀ fun x =>
      (lt_of_lt_of_le hm (le_max_right _ _)).ne'
    have hmin : ∀ x, f x ∈ Icc b₀ b₁ → h x = (Rearrange.speed (f x))⁻¹ := by
      intro x hx
      change (max _ _)⁻¹ = _
      rw [max_eq_left]
      have e : ∀ s, Rearrange.speed s = s * (1 - s) := fun _ => rfl
      rcases le_total (f x + b₀) 1 with h | h
      · refine (min_le_left _ _).trans ?_
        rw [e, e]
        nlinarith [hx.1, hx.2]
      rcases le_total (f x + b₁) 1 with h' | h'
      · refine (min_le_left _ _).trans ?_
        rw [e, e]
        nlinarith [hx.1, hx.2]
      · refine (min_le_right _ _).trans ?_
        rw [e, e]
        nlinarith [hx.1, hx.2]
    have hpos : ∀ x, 0 < h x := fun x => inv_pos.mpr (lt_of_lt_of_le hm (le_max_right _ _))
    have eq : ∀ x, f x ∈ Icc b₀ b₁ → h x • X₂ x = X₃ x := by
      intro x hx
      change h x • (Rearrange.speed (f x) • ξ₂ x) = χ₀ (f x) • ξ₂ x
      rw [hmin x hx, smul_smul, inv_mul_cancel₀ (hsp x hx).ne', hχsp x hx]
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hbet
      obtain ⟨s, -, hs⟩ := to3 (α := fun s => Θ s x) (Y := X₃) (X := X₂) (Ψ := Φ₂) (h := h)
        hX₂s hX₂t Φ₂0 Φ₂i (Θi x) hhc t ht (fun s _ => hpos _) (fun s hs => eq _ (hbet s hs))
      exact ⟨s, by simpa only [Θ0] using hs⟩
    · rw [uIcc_of_ge ht] at hbet
      have hmem : ∀ s ∈ Icc 0 (-t), f (Θ (-s) x) ∈ Icc b₀ b₁ := fun s hs =>
        hbet (-s) ⟨by linarith [hs.2], neg_nonpos.mpr hs.1⟩
      obtain ⟨s, -, hs⟩ := to3 (α := fun s => Θ (-s) x) (Y := fun x => -X₃ x)
        (X := fun x => -X₂ x) (Ψ := fun s => Φ₂ (-s)) (h := h)
        (Rearrange.isSmoothField_neg hX₂s) (Rearrange.isBoundaryTangent_neg hX₂t)
        (fun x => by
          rw [neg_zero, Φ₂0])
        (fun x => revcurve (Φ₂i x)) (revcurve (Θi x)) hhc (-t) (neg_nonneg.mpr ht)
        (fun s _ => hpos _) (fun s hs => by
          rw [smul_neg, eq _ (hmem s hs)])
      exact ⟨-s, by simpa only [neg_zero, Θ0, neg_neg] using hs⟩
  have hfc2 : ∀ x, Continuous fun t => f (Φ₂ t x) := fun x => hfc.comp (Φ₂c x)
  have Θct : ∀ x, Continuous fun t => Θ t x := fun x =>
    Θc.comp (continuous_id.prodMk continuous_const)
  have hit3 : ∀ x, f x ∈ Icc b₀ b₁ → (∃ s, f (Θ s x) = b₀) ∧ ∃ s, f (Θ s x) = b₁ := by
    intro x hx
    have stay_lo : ∀ t, 0 ≤ t → b₀ ≤ f (Φ₂ t x) := by
      intro t ht
      rcases ht.lt_or_eq with h | h
      · exact (lt_of_level_deriv_pos (Δ2 x) (pos2 b₀ (Or.inl rfl) x) (by
          rw [Φ₂0]; exact hx.1) h).le
      · rw [← h, Φ₂0]
        exact hx.1
    have stay_hi : ∀ t, t ≤ 0 → f (Φ₂ t x) ≤ b₁ := by
      intro t ht
      rcases ht.lt_or_eq with h | h
      · by_contra hc
        have := lt_of_level_deriv_pos (Δ2 x) (pos2 b₁ (Or.inr rfl) x) (not_le.mp hc).le h
        rw [Φ₂0] at this
        exact absurd hx.2 (not_le.mpr this)
      · rw [h, Φ₂0]
        exact hx.2
    constructor
    · obtain ⟨t₁, ht₁, h1⟩ := down x hx.2
      have hS : IsCompact (Icc (-t₁) 0 ∩ {t | f (Φ₂ t x) ≤ b₀}) :=
        isCompact_Icc.inter_right (isClosed_le (hfc2 x) continuous_const)
      obtain ⟨a, ha, hmax⟩ := hS.exists_isGreatest
        ⟨-t₁, ⟨le_rfl, neg_nonpos.mpr ht₁⟩, h1.le⟩
      have hab : f (Φ₂ a x) = b₀ := by
        obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc ha.1.2 (hfc2 x).continuousOn
          (show b₀ ∈ Icc (f (Φ₂ a x)) (f (Φ₂ 0 x)) from ⟨ha.2, by rw [Φ₂0]; exact hx.1⟩)
        have : s ≤ a := hmax ⟨⟨ha.1.1.trans hs.1, hs.2⟩, hsb.le⟩
        rwa [le_antisymm this hs.1] at hsb
      have hbet : ∀ s ∈ uIcc 0 a, f (Φ₂ s x) ∈ Icc b₀ b₁ := by
        rw [uIcc_of_ge ha.1.2]
        intro s hs
        refine ⟨?_, stay_hi s hs.2⟩
        rcases hs.1.lt_or_eq with h | h
        · exact (lt_of_level_deriv_pos (Δ2 x) (pos2 b₀ (Or.inl rfl) x) hab.ge h).le
        · rw [← h, hab]
      obtain ⟨s, hs⟩ := h23 x hx a ⟨hab.ge, hab.le.trans hbb.le⟩ hbet
      exact ⟨s, by rw [hs, hab]⟩
    · obtain ⟨t₁, ht₁, h1⟩ := up x hx.1
      have hS : IsCompact (Icc 0 t₁ ∩ {t | b₁ ≤ f (Φ₂ t x)}) :=
        isCompact_Icc.inter_right (isClosed_le continuous_const (hfc2 x))
      obtain ⟨a, ha, hmin⟩ := hS.exists_isLeast ⟨t₁, ⟨ht₁, le_rfl⟩, h1.le⟩
      have hab : f (Φ₂ a x) = b₁ := by
        obtain ⟨s, hs, hsb⟩ := intermediate_value_Icc ha.1.1 (hfc2 x).continuousOn
          (show b₁ ∈ Icc (f (Φ₂ 0 x)) (f (Φ₂ a x)) from ⟨by rw [Φ₂0]; exact hx.2, ha.2⟩)
        have : a ≤ s := hmin ⟨⟨hs.1, hs.2.trans ha.1.2⟩, hsb.ge⟩
        rwa [le_antisymm hs.2 this] at hsb
      have hbet : ∀ s ∈ uIcc 0 a, f (Φ₂ s x) ∈ Icc b₀ b₁ := by
        rw [uIcc_of_le ha.1.1]
        intro s hs
        refine ⟨stay_lo s hs.1, ?_⟩
        rcases hs.2.lt_or_eq with h | h
        · by_contra hc
          have := lt_of_level_deriv_pos (Δ2 x) (pos2 b₁ (Or.inr rfl) x) (not_le.mp hc).le h
          exact absurd hab.le (not_le.mpr this)
        · rw [h, hab]
      obtain ⟨s, hs⟩ := h23 x hx a ⟨hbb.le.trans hab.ge, hab.le⟩ hbet
      exact ⟨s, by rw [hs, hab]⟩
  set O : Set c.total := {x | ∃ t, f (Θ t x) ∈ Ioo b₀ b₁} with hO
  have hOo : IsOpen O := by
    have e : O = ⋃ t, (fun x => f (Θ t x)) ⁻¹' Ioo b₀ b₁ := by
      ext x
      simp only [hO, mem_ofPred_eq, mem_iUnion, mem_preimage]
    rw [e]
    exact isOpen_iUnion fun t => isOpen_Ioo.preimage
      (hfc.comp (Θc.comp (continuous_const.prodMk continuous_id)))
  have hOinv : ∀ x ∈ O, ∀ s, Θ s x ∈ O := by
    rintro x ⟨t, ht⟩ s
    exact ⟨t - s, by rwa [Θg, sub_add_cancel]⟩
  have hex : ∀ x ∈ O, ∀ b, b = b₀ ∨ b = b₁ → ∃ t, f (Θ t x) = b := by
    rintro x ⟨t, ht⟩ b hb
    obtain ⟨⟨s0, h0⟩, ⟨s1, h1⟩⟩ := hit3 (Θ t x) (Ioo_subset_Icc_self ht)
    rcases hb with rfl | rfl
    · exact ⟨s0 + t, by rwa [← Θg]⟩
    · exact ⟨s1 + t, by rwa [← Θg]⟩
  have huniq : ∀ x b, b = b₀ ∨ b = b₁ → ∀ s t, f (Θ s x) = b → f (Θ t x) = b → s = t :=
    fun x b hb s t hs ht => level_unique (Δ3 x) (pos3 b hb x) hs ht
  have inO : ∀ x, f x ∈ Icc b₀ b₁ → x ∈ O := by
    intro x hx
    have key : ∀ b, b = b₀ ∨ b = b₁ → f x = b → x ∈ O := by
      intro b hb he
      have hd := Δ3 x 0
      have hp := pos3 b hb x 0 (by rw [Θ0]; exact he)
      have hsl := hasDerivAt_iff_tendsto_slope.mp hd
      rcases hb with rfl | rfl
      · have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < slope (fun t => f (Θ t x)) 0 t :=
          (hsl.mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from
            fun u hu => ne_of_gt hu))).eventually (Ioi_mem_nhds hp)
        have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (Θ t x) < b₁ := by
          refine nhdsWithin_le_nhds ((hfc.comp (Θct x)).continuousAt.eventually_lt_const ?_)
          change f (Θ 0 x) < b₁
          rw [Θ0, he]
          exact hbb
        obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        refine ⟨t, ?_, ht2⟩
        rw [slope_def_field, Θ0, sub_zero, he] at ht1
        have := (div_pos_iff_of_pos_right ht3).mp ht1
        linarith
      · have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < slope (fun t => f (Θ t x)) 0 t :=
          (hsl.mono_left (nhdsWithin_mono 0 (show Iio (0 : ℝ) ⊆ {0}ᶜ from
            fun u hu => ne_of_lt hu))).eventually (Ioi_mem_nhds hp)
        have h2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), b₀ < f (Θ t x) := by
          refine nhdsWithin_le_nhds ((hfc.comp (Θct x)).continuousAt.eventually_const_lt ?_)
          change b₀ < f (Θ 0 x)
          rw [Θ0, he]
          exact hbb
        obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        refine ⟨t, ht2, ?_⟩
        rw [slope_def_field, Θ0, sub_zero, he] at ht1
        have := (div_pos_iff.mp ht1).resolve_left fun h => absurd h.2 (not_lt.mpr (le_of_lt ht3))
        linarith [this.1]
    rcases hx.1.lt_or_eq with h1 | h1
    · rcases hx.2.lt_or_eq with h2 | h2
      · exact ⟨0, by rw [Θ0]; exact ⟨h1, h2⟩⟩
      · exact key b₁ (Or.inr rfl) h2
    · exact key b₀ (Or.inl rfl) h1.symm
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ : c.total → ℝ, ∀ x ∈ O, f (Θ (τ x) x) = b₀ := by
    have : ∀ x, ∃ t, x ∈ O → f (Θ t x) = b₀ := fun x => by
      by_cases hx : x ∈ O
      · obtain ⟨t, ht⟩ := hex x hx b₀ (Or.inl rfl)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose τ hτ using this
    exact ⟨τ, hτ⟩
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ : c.total → ℝ, ∀ x ∈ O, f (Θ (τ x) x) = b₁ := by
    have : ∀ x, ∃ t, x ∈ O → f (Θ t x) = b₁ := fun x => by
      by_cases hx : x ∈ O
      · obtain ⟨t, ht⟩ := hex x hx b₁ (Or.inr rfl)
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose τ hτ using this
    exact ⟨τ, hτ⟩
  have hFs : ∀ b : ℝ, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × c.total => f (Θ z.1 z.2) - b) := fun b => by
    have h1 : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun z : ℝ × c.total => f (Θ z.1 z.2)) :=
      f.contMDiff.comp Θs
    exact h1.sub contMDiff_const
  have hτs : ∀ (b : ℝ) (τ : c.total → ℝ), b = b₀ ∨ b = b₁ → (∀ x ∈ O, f (Θ (τ x) x) = b) →
      ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ) ∞ τ x := by
    intro b τ hb hτ x hx
    refine contMDiffAt_of_unique_zero (hFs b) (d := χ₀ (f (Θ (τ x) x)) * Δ (Θ (τ x) x))
      (pos3 b hb x _ (hτ x hx)).ne' ((Δ3 x (τ x)).sub_const b) ?_
    filter_upwards [hOo.mem_nhds hx] with y hy
    intro t
    rw [sub_eq_zero]
    exact ⟨fun h => huniq y b hb _ _ h (hτ y hy), fun h => h ▸ hτ y hy⟩
  have τ0s := hτs b₀ τ₀ (Or.inl rfl) hτ₀
  have τ1s := hτs b₁ τ₁ (Or.inr rfl) hτ₁
  set T : c.total → ℝ := fun x => τ₁ x - τ₀ x with hT
  have hTpos : ∀ x ∈ O, 0 < T x := by
    intro x hx
    refine sub_pos.mpr ?_
    rcases lt_trichotomy (τ₀ x) (τ₁ x) with h | h | h
    · exact h
    · have := hτ₀ x hx
      rw [h, hτ₁ x hx] at this
      exact absurd this hbb.ne'
    · have := lt_of_level_deriv_pos (Δ3 x) (pos3 b₁ (Or.inr rfl) x) (hτ₁ x hx).ge h
      rw [hτ₀ x hx] at this
      exact absurd this (not_lt.mpr hbb.le)
  have shiftτ : ∀ (b : ℝ) (τ : c.total → ℝ), b = b₀ ∨ b = b₁ → (∀ x ∈ O, f (Θ (τ x) x) = b) →
      ∀ x ∈ O, ∀ s, τ (Θ s x) = τ x - s := by
    intro b τ hb hτ x hx s
    refine huniq (Θ s x) b hb _ _ (hτ _ (hOinv x hx s)) ?_
    rw [Θg, sub_add_cancel]
    exact hτ x hx
  set h : c.total → ℝ → ℝ := fun x r => f (Θ (τ₀ x + r * T x) x) with hh
  set H : c.total → ℝ → ℝ := fun x r => T x * (χ₀ (h x r) * Δ (Θ (τ₀ x + r * T x) x)) with hH
  have hhd : ∀ x r, HasDerivAt (h x) (H x r) r := by
    intro x r
    have h1 : HasDerivAt (fun r : ℝ => τ₀ x + r * T x) (T x) r := by
      simpa using ((hasDerivAt_id r).mul_const (T x)).const_add (τ₀ x)
    exact ((Δ3 x (τ₀ x + r * T x)).comp r h1).congr_deriv (mul_comm _ _)
  have hsm : ∀ x ∈ O, ∀ w : c.total → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ w x →
      ∀ s : ℝ, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun z : ℝ × c.total => H z.2 (z.1 * w z.2))
        (s, x) := by
    intro x hx w hw s
    have hs2 : ∀ g : c.total → ℝ, ContMDiffAt I 𝓘(ℝ) ∞ g x →
        ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun z : ℝ × c.total => g z.2) (s, x) := fun g hg =>
      hg.comp (s, x) contMDiffAt_snd
    have hTs : ContMDiffAt I 𝓘(ℝ) ∞ T x := (τ1s x hx).sub (τ0s x hx)
    have harg : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun z : ℝ × c.total => τ₀ z.2 + z.1 * w z.2 * T z.2) (s, x) :=
      (hs2 _ (τ0s x hx)).add ((contMDiffAt_fst.mul (hs2 _ hw)).mul (hs2 _ hTs))
    have hflow : ContMDiffAt (𝓘(ℝ).prod I) I ∞
        (fun z : ℝ × c.total => Θ (τ₀ z.2 + z.1 * w z.2 * T z.2) z.2) (s, x) :=
      (Θs.contMDiffAt).comp (s, x) (harg.prodMk contMDiffAt_snd)
    have h1 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun z : ℝ × c.total => χ₀ (f (Θ (τ₀ z.2 + z.1 * w z.2 * T z.2) z.2))) (s, x) :=
      (hχ₀s.contMDiff.comp f.contMDiff).contMDiffAt.comp (s, x) hflow
    have h2 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun z : ℝ × c.total => Δ (Θ (τ₀ z.2 + z.1 * w z.2 * T z.2) z.2)) (s, x) :=
      hΔs.contMDiffAt.comp (s, x) hflow
    exact (hs2 _ hTs).mul (h1.mul h2)
  have Hc : ∀ x, Continuous (H x) := by
    intro x
    have hc : Continuous fun r => Θ (τ₀ x + r * T x) x :=
      (Θct x).comp (continuous_const.add (continuous_id.mul continuous_const))
    exact continuous_const.mul ((hχ₀s.continuous.comp (hfc.comp hc)).mul (hΔs.continuous.comp hc))
  obtain ⟨δ, hδ0, hδ1, hδlo, hδhi⟩ : ∃ δ > (0 : ℝ), δ < 1 / 4 ∧
      (∀ x ∈ O, ∀ r, |r| ≤ δ → |h x r - b₀| ≤ ρ) ∧
      (∀ x ∈ O, ∀ r, |r - 1| ≤ δ → |h x r - b₁| ≤ ρ) := by
    have level : ∀ b, b = b₀ ∨ b = b₁ → ∀ᶠ d in 𝓝 (0 : ℝ), ∀ y ∈ f ⁻¹' {b},
        |f (Θ (d * T y) y) - b| ≤ ρ := by
      intro b hb
      refine ((isClosed_singleton.preimage hfc).isCompact).eventually_forall_of_forall_eventually
        fun y (hy : f y = b) => ?_
      have hyO : y ∈ O := inO y (by
        rw [hy]
        rcases hb with rfl | rfl
        · exact ⟨le_rfl, hbb.le⟩
        · exact ⟨hbb.le, le_rfl⟩)
      have hTc : ContinuousAt T y := ((τ1s y hyO).continuousAt).sub (τ0s y hyO).continuousAt
      have hc : ContinuousAt (fun z : ℝ × c.total => f (Θ (z.1 * T z.2) z.2)) (0, y) := by
        have h1 : ContinuousAt (fun z : ℝ × c.total => z.1 * T z.2) (0, y) :=
          continuousAt_fst.mul (hTc.comp_of_eq continuousAt_snd rfl)
        exact hfc.continuousAt.comp (Θc.continuousAt.comp (h1.prodMk continuousAt_snd))
      have h0 : |f (Θ (0 * T y) y) - b| < ρ := by
        rw [zero_mul, Θ0, hy, sub_self, abs_zero]
        exact hρ
      have := ((hc.sub continuousAt_const).abs.tendsto).eventually (Iio_mem_nhds h0)
      exact this.mono fun z hz => le_of_lt hz
    obtain ⟨d, hd, hdl⟩ := Metric.eventually_nhds_iff.mp
      ((level b₀ (Or.inl rfl)).and (level b₁ (Or.inr rfl)))
    have shift : ∀ (b : ℝ) (τ : c.total → ℝ), b = b₀ ∨ b = b₁ → (∀ x ∈ O, f (Θ (τ x) x) = b) →
        ∀ x ∈ O, ∀ v : ℝ, |v| ≤ min (d / 2) (1 / 8) →
          (∀ y ∈ f ⁻¹' {b}, |f (Θ (v * T y) y) - b| ≤ ρ) ∧
          f (Θ (τ x + v * T x) x) = f (Θ (v * T (Θ (τ x) x)) (Θ (τ x) x)) ∧
          Θ (τ x) x ∈ f ⁻¹' {b} := by
      intro b τ hb hτ x hx v hv
      have hvd : dist v 0 < d := by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt (hv.trans (min_le_left _ _)) (half_lt_self hd)
      have hlev := hdl hvd
      refine ⟨?_, ?_, hτ x hx⟩
      · rcases hb with rfl | rfl
        exacts [hlev.1, hlev.2]
      have eT : T (Θ (τ x) x) = T x := by
        change τ₁ (Θ (τ x) x) - τ₀ (Θ (τ x) x) = τ₁ x - τ₀ x
        rw [shiftτ b₀ τ₀ (Or.inl rfl) hτ₀ x hx, shiftτ b₁ τ₁ (Or.inr rfl) hτ₁ x hx]
        ring
      rw [eT, Θg, add_comm]
    refine ⟨min (d / 2) (1 / 8), lt_min (half_pos hd) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun x hx r hr => ?_, fun x hx r hr => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := shift b₀ τ₀ (Or.inl rfl) hτ₀ x hx r hr
      change |f (Θ (τ₀ x + r * T x) x) - b₀| ≤ ρ
      rw [h2]
      exact h1 _ h3
    · obtain ⟨h1, h2, h3⟩ := shift b₁ τ₁ (Or.inr rfl) hτ₁ x hx (r - 1) hr
      change |f (Θ (τ₀ x + r * T x) x) - b₁| ≤ ρ
      have e : τ₀ x + r * T x = τ₁ x + (r - 1) * T x := by
        change τ₀ x + r * (τ₁ x - τ₀ x) = τ₁ x + (r - 1) * (τ₁ x - τ₀ x)
        ring
      rw [e, h2]
      exact h1 _ h3
  set lam : ℝ → ℝ := fun r => Real.smoothTransition ((δ - r) / (δ / 2)) +
    Real.smoothTransition ((r - (1 - δ)) / (δ / 2)) with hlam
  have lams : ContDiff ℝ ∞ lam :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).add
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hδ2 : 0 < δ / 2 := half_pos hδ0
  have st0 : ∀ a : ℝ, a ≤ 0 → Real.smoothTransition (a / (δ / 2)) = 0 := fun a ha =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha hδ2.le)
  have st1 : ∀ a : ℝ, δ / 2 ≤ a → Real.smoothTransition (a / (δ / 2)) = 1 := fun a ha =>
    Real.smoothTransition.one_of_one_le ((one_le_div hδ2).mpr ha)
  have lam_mem : ∀ r, lam r ∈ Icc (0 : ℝ) 1 := by
    intro r
    refine ⟨add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
    change Real.smoothTransition _ + Real.smoothTransition _ ≤ 1
    rcases le_total r (1 / 2) with h | h
    · rw [st0 (r - (1 - δ)) (by linarith), add_zero]
      exact Real.smoothTransition.le_one _
    · rw [st0 (δ - r) (by linarith), zero_add]
      exact Real.smoothTransition.le_one _
  have lam1 : ∀ r, r ≤ δ / 2 ∨ 1 - δ / 2 ≤ r → lam r = 1 := by
    rintro r (h | h)
    · change Real.smoothTransition _ + Real.smoothTransition _ = 1
      rw [st1 (δ - r) (by linarith), st0 (r - (1 - δ)) (by linarith), add_zero]
    · change Real.smoothTransition _ + Real.smoothTransition _ = 1
      rw [st0 (δ - r) (by linarith), st1 (r - (1 - δ)) (by linarith), zero_add]
  have lam0 : ∀ r, δ ≤ r → r ≤ 1 - δ → lam r = 0 := by
    intro r h1 h2
    change Real.smoothTransition _ + Real.smoothTransition _ = 0
    rw [st0 (δ - r) (by linarith), st0 (r - (1 - δ)) (by linarith), add_zero]
  have Hpos : ∀ x ∈ O, ∀ r, |r| ≤ δ ∨ |r - 1| ≤ δ → 0 < H x r := by
    intro x hx r hr
    have key : ∀ b, b = b₀ ∨ b = b₁ → |h x r - b| ≤ ρ → 0 < H x r := by
      intro b hb hn
      obtain ⟨-, h1, h2⟩ := near (Θ (τ₀ x + r * T x) x) b hb hn
      refine mul_pos (hTpos x hx) (mul_pos ?_ h2)
      change 0 < χ₀ (f (Θ (τ₀ x + r * T x) x))
      rw [h1]
      exact one_pos
    rcases hr with h | h
    · exact key b₀ (Or.inl rfl) (hδlo x hx r h)
    · exact key b₁ (Or.inr rfl) (hδhi x hx r h)
  have h0 : ∀ x ∈ O, h x 0 = b₀ := fun x hx => by
    change f (Θ (τ₀ x + 0 * T x) x) = b₀
    rw [zero_mul, add_zero]
    exact hτ₀ x hx
  have h1 : ∀ x ∈ O, h x 1 = b₁ := fun x hx => by
    change f (Θ (τ₀ x + 1 * T x) x) = b₁
    rw [one_mul, show τ₀ x + T x = τ₁ x from add_sub_cancel _ _]
    exact hτ₁ x hx
  set Ii : c.total → ℝ → ℝ := fun x u => ∫ r in (0 : ℝ)..u, lam r * H x r with hIi
  set Λ : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, (1 - lam r) with hΛ
  have lHc : ∀ x, Continuous fun r => lam r * H x r := fun x => lams.continuous.mul (Hc x)
  have lc : Continuous fun r => 1 - lam r := continuous_const.sub lams.continuous
  have Iid : ∀ x u, HasDerivAt (Ii x) (lam u * H x u) u := fun x u =>
    ((lHc x).integral_hasStrictDerivAt 0 u).hasDerivAt
  have Λd : ∀ u, HasDerivAt Λ (1 - lam u) u := fun u =>
    (lc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have Λs : ContDiff ℝ ∞ Λ := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun u => (Λd u).differentiableAt, ?_⟩
    rw [show deriv Λ = fun u => 1 - lam u from funext fun u => (Λd u).deriv]
    exact contDiff_const.sub lams
  have Λ1 : 0 < Λ 1 := by
    refine intervalIntegral.integral_pos zero_lt_one lc.continuousOn
      (fun r _ => sub_nonneg.mpr (lam_mem r).2) ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [lam0 (1 / 2) (by linarith) (by linarith), sub_zero]
    exact one_pos
  have I1 : ∀ x ∈ O, Ii x 1 < b₁ - b₀ := by
    intro x hx
    have part : ∀ a b, a ≤ b → (∀ r ∈ Icc a b, 0 ≤ H x r) →
        ∫ r in a..b, lam r * H x r ≤ h x b - h x a := by
      intro a b hab hpos
      have e : ∫ r in a..b, H x r = h x b - h x a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hhd x r)
          ((Hc x).intervalIntegrable _ _)
      rw [← e]
      refine intervalIntegral.integral_mono_on hab ((lHc x).intervalIntegrable _ _)
        ((Hc x).intervalIntegrable _ _) fun r hr => ?_
      exact mul_le_of_le_one_left (hpos r hr) (lam_mem r).2
    have mid : ∫ r in δ..(1 - δ), lam r * H x r = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le (by linarith)] at hr
      change lam r * H x r = 0
      rw [lam0 r hr.1 hr.2, zero_mul]
    have split : Ii x 1 = (∫ r in (0 : ℝ)..δ, lam r * H x r) +
        ((∫ r in δ..(1 - δ), lam r * H x r) + ∫ r in (1 - δ)..1, lam r * H x r) := by
      rw [intervalIntegral.integral_add_adjacent_intervals ((lHc x).intervalIntegrable _ _)
        ((lHc x).intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        ((lHc x).intervalIntegrable _ _) ((lHc x).intervalIntegrable _ _)]
    have p1 := part 0 δ hδ0.le fun r hr => (Hpos x hx r (Or.inl (by
      rw [abs_of_nonneg hr.1]; exact hr.2))).le
    have p2 := part (1 - δ) 1 (by linarith) fun r hr => (Hpos x hx r (Or.inr (by
      rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.1]))).le
    have q1 := (abs_le.mp (hδlo x hx δ (abs_of_nonneg hδ0.le).le)).2
    have q2 := (abs_le.mp (hδhi x hx (1 - δ) (by
      rw [show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_nonneg hδ0.le]))).1
    rw [h0 x hx] at p1
    rw [h1 x hx] at p2
    rw [split, mid, zero_add]
    linarith
  set kk : c.total → ℝ := fun x => (b₁ - b₀ - Ii x 1) / Λ 1 with hkk
  have kpos : ∀ x ∈ O, 0 < kk x := fun x hx => div_pos (sub_pos.mpr (I1 x hx)) Λ1
  set uu : c.total → ℝ := fun x => -τ₀ x / T x with huu
  set G : c.total → ℝ := fun x => b₀ + Ii x (uu x) + kk x * Λ (uu x) with hG
  have hIs : ∀ x ∈ O, ∀ w : c.total → ℝ, (∀ y ∈ O, ContMDiffAt I 𝓘(ℝ) ∞ w y) →
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y => Ii y (w y)) x := by
    intro x hx w hw
    set F : ℝ × c.total → ℝ := fun z => lam (z.1 * w z.2) * H z.2 (z.1 * w z.2) with hF
    have hFsm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ F (univ ×ˢ O) := by
      rintro ⟨s, y⟩ ⟨-, hy⟩
      have hws : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun z : ℝ × c.total => w z.2) (s, y) :=
        (hw y hy).comp (s, y) contMDiffAt_snd
      have hl : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
          (fun z : ℝ × c.total => lam (z.1 * w z.2)) (s, y) :=
        lams.contMDiff.contMDiffAt.comp (s, y) (contMDiffAt_fst.mul hws)
      exact (hl.mul (hsm y hy w (hw y hy) s)).contMDiffWithinAt
    have h1 := (hw x hx).mul (contMDiffAt_intervalIntegral hOo hFsm hx)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    change ∫ r in (0 : ℝ)..(w y), lam r * H y r =
      w y * ∫ s in (0 : ℝ)..1, lam (s * w y) * H y (s * w y)
    have := intervalIntegral.smul_integral_comp_mul_right (fun r => lam r * H y r) (w y)
      (a := 0) (b := 1)
    rw [zero_mul, one_mul, smul_eq_mul] at this
    exact this.symm
  have uus : ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ) ∞ uu x := by
    intro x hx
    have hTs : ContMDiffAt I 𝓘(ℝ) ∞ T x := (τ1s x hx).sub (τ0s x hx)
    exact (τ0s x hx).neg.mul (hTs.inv₀ (hTpos x hx).ne')
  have Gs : ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ) ∞ G x := by
    intro x hx
    have hk : ContMDiffAt I 𝓘(ℝ) ∞ kk x := by
      have h1 := hIs x hx (fun _ => 1) fun _ _ => contMDiffAt_const
      exact ((contMDiffAt_const.sub h1).mul contMDiffAt_const)
    exact (contMDiffAt_const.add (hIs x hx uu uus)).add
      (hk.mul (Λs.contMDiff.contMDiffAt.comp x (uus x hx)))
  have Gorbit : ∀ x ∈ O, ∀ t, G (Θ t x) =
      b₀ + Ii x (uu x + t / T x) + kk x * Λ (uu x + t / T x) := by
    intro x hx t
    have e0 := shiftτ b₀ τ₀ (Or.inl rfl) hτ₀ x hx t
    have e1 := shiftτ b₁ τ₁ (Or.inr rfl) hτ₁ x hx t
    have eT : T (Θ t x) = T x := by
      change τ₁ (Θ t x) - τ₀ (Θ t x) = τ₁ x - τ₀ x
      rw [e0, e1]
      ring
    have earg : ∀ r, Θ (τ₀ (Θ t x) + r * T (Θ t x)) (Θ t x) = Θ (τ₀ x + r * T x) x := by
      intro r
      rw [e0, eT, Θg]
      congr 1
      ring
    have eH : H (Θ t x) = H x := by
      funext r
      change T (Θ t x) * (χ₀ (f (Θ (τ₀ (Θ t x) + r * T (Θ t x)) (Θ t x))) *
        Δ (Θ (τ₀ (Θ t x) + r * T (Θ t x)) (Θ t x))) =
          T x * (χ₀ (f (Θ (τ₀ x + r * T x) x)) * Δ (Θ (τ₀ x + r * T x) x))
      rw [earg, eT]
    have eI : ∀ u, Ii (Θ t x) u = Ii x u := fun u => by
      change ∫ r in (0 : ℝ)..u, lam r * H (Θ t x) r = _
      rw [eH]
    have eu : uu (Θ t x) = uu x + t / T x := by
      change -τ₀ (Θ t x) / T (Θ t x) = -τ₀ x / T x + t / T x
      rw [e0, eT, ← add_div]
      ring_nf
    have ek : kk (Θ t x) = kk x := by
      change (b₁ - b₀ - Ii (Θ t x) 1) / Λ 1 = _
      rw [eI]
    change b₀ + Ii (Θ t x) (uu (Θ t x)) + kk (Θ t x) * Λ (uu (Θ t x)) = _
    rw [eI, eu, ek]
  have Gd : ∀ x ∈ O, ∀ t, HasDerivAt (fun t => G (Θ t x))
      ((lam (uu x + t / T x) * H x (uu x + t / T x) +
        kk x * (1 - lam (uu x + t / T x))) / T x) t := by
    intro x hx t
    have hin : HasDerivAt (fun t => uu x + t / T x) (1 / T x) t :=
      ((hasDerivAt_id t).div_const (T x)).const_add (uu x)
    have hA := (Iid x (uu x + t / T x)).comp t hin
    have hB := ((Λd (uu x + t / T x)).comp t hin).const_mul (kk x)
    have h := (hA.const_add b₀).add hB
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => Gorbit x hx s)).congr_deriv ?_
    ring
  have hfu : ∀ x ∈ O, h x (uu x) = f x := by
    intro x hx
    change f (Θ (τ₀ x + -τ₀ x / T x * T x) x) = f x
    rw [div_mul_cancel₀ _ (hTpos x hx).ne', add_neg_cancel, Θ0]
  have Gf0 : ∀ x ∈ O, |uu x| < δ / 2 → G x = f x := by
    intro x hx hu
    have hsub : ∀ r ∈ uIcc 0 (uu x), lam r = 1 := by
      intro r hr
      refine lam1 r (Or.inl ?_)
      have := abs_sub_left_of_mem_uIcc hr
      rw [sub_zero, sub_zero] at this
      exact (le_abs_self r).trans (this.trans hu.le)
    have eI : Ii x (uu x) = f x - b₀ := by
      have e : ∫ r in (0 : ℝ)..uu x, H x r = h x (uu x) - h x 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hhd x r)
          ((Hc x).intervalIntegrable _ _)
      rw [hfu x hx, h0 x hx] at e
      rw [← e]
      exact intervalIntegral.integral_congr fun r hr => by
        rw [hsub r hr, one_mul]
    have eL : Λ (uu x) = 0 :=
      (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => by
        change 1 - lam r = 0
        rw [hsub r hr, sub_self]).trans intervalIntegral.integral_zero
    change b₀ + Ii x (uu x) + kk x * Λ (uu x) = f x
    rw [eI, eL, mul_zero, add_zero, add_sub_cancel]
  have Gf1 : ∀ x ∈ O, |uu x - 1| < δ / 2 → G x = f x := by
    intro x hx hu
    have hsub : ∀ r ∈ uIcc 1 (uu x), lam r = 1 := by
      intro r hr
      refine lam1 r (Or.inr ?_)
      have := abs_sub_left_of_mem_uIcc hr
      have h2 := (neg_le_abs (r - 1)).trans (this.trans hu.le)
      linarith
    have eI : Ii x (uu x) = Ii x 1 + (f x - b₁) := by
      have e : ∫ r in (1 : ℝ)..uu x, H x r = h x (uu x) - h x 1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hhd x r)
          ((Hc x).intervalIntegrable _ _)
      rw [hfu x hx, h1 x hx] at e
      rw [← e]
      have e' : ∫ r in (1 : ℝ)..uu x, H x r = ∫ r in (1 : ℝ)..uu x, lam r * H x r :=
        intervalIntegral.integral_congr fun r hr => by
          rw [hsub r hr, one_mul]
      rw [e']
      exact (intervalIntegral.integral_add_adjacent_intervals ((lHc x).intervalIntegrable _ _)
        ((lHc x).intervalIntegrable _ _)).symm
    have eL : Λ (uu x) = Λ 1 := by
      have e : ∫ r in (1 : ℝ)..uu x, (1 - lam r) = 0 :=
        (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr => by
          change 1 - lam r = 0
          rw [hsub r hr, sub_self]).trans intervalIntegral.integral_zero
      change ∫ r in (0 : ℝ)..uu x, (1 - lam r) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
        (lc.intervalIntegrable _ _) (lc.intervalIntegrable _ _), e, add_zero]
    change b₀ + Ii x (uu x) + kk x * Λ (uu x) = f x
    rw [eI, eL, show kk x * Λ 1 = b₁ - b₀ - Ii x 1 from div_mul_cancel₀ _ Λ1.ne']
    ring
  set gf : c.total → ℝ := fun x => if f x ∈ Ioo b₀ b₁ then G x else f x with hgf
  have gfin : ∀ x, f x ∈ Ioo b₀ b₁ → gf x = G x := fun x hx => ite_eq_left hx
  have gfout : ∀ x, f x ∉ Ioo b₀ b₁ → gf x = f x := fun x hx => ite_eq_right hx
  have gf_in : ∀ x, f x ∈ Ioo b₀ b₁ → gf =ᶠ[𝓝 x] G := fun x hx => by
    filter_upwards [(isOpen_Ioo.preimage hfc).mem_nhds hx] with y hy using gfin y hy
  have gf_out : ∀ x, f x ∉ Ioo b₀ b₁ → gf =ᶠ[𝓝 x] f := by
    intro x hx
    by_cases hI : f x ∈ Icc b₀ b₁
    swap
    · filter_upwards [(isClosed_Icc.isOpen_compl.preimage hfc).mem_nhds hI] with y hy
      exact gfout y fun h => hy (Ioo_subset_Icc_self h)
    have hxO := inO x hI
    have huc : ContinuousAt uu x := (uus x hxO).continuousAt
    have key : ∀ a : ℝ, (a = 0 ∨ a = 1) → uu x = a → (∀ y ∈ O, |uu y - a| < δ / 2 → G y = f y) →
        gf =ᶠ[𝓝 x] f := by
      intro a _ hua hGf
      have hn : ∀ᶠ y in 𝓝 x, |uu y - a| < δ / 2 := by
        have : Tendsto (fun y => |uu y - a|) (𝓝 x) (𝓝 |uu x - a|) :=
          (huc.sub continuousAt_const).abs
        rw [hua, sub_self, abs_zero] at this
        exact this.eventually (Iio_mem_nhds hδ2)
      filter_upwards [hn, hOo.mem_nhds hxO] with y hy hyO
      by_cases h : f y ∈ Ioo b₀ b₁
      · rw [gfin y h, hGf y hyO hy]
      · exact gfout y h
    have hends : f x = b₀ ∨ f x = b₁ := by
      rcases hI.1.lt_or_eq with h | h
      · rcases hI.2.lt_or_eq with h' | h'
        · exact absurd ⟨h, h'⟩ hx
        · exact Or.inr h'
      · exact Or.inl h.symm
    rcases hends with he | he
    · have e : τ₀ x = 0 := huniq x b₀ (Or.inl rfl) _ _ (hτ₀ x hxO) (by rw [Θ0]; exact he)
      have eu : uu x = 0 := by
        change -τ₀ x / T x = 0
        rw [e, neg_zero, zero_div]
      exact key 0 (Or.inl rfl) eu fun y hy h => Gf0 y hy (by rwa [sub_zero] at h)
    · have e : τ₁ x = 0 := huniq x b₁ (Or.inr rfl) _ _ (hτ₁ x hxO) (by rw [Θ0]; exact he)
      have eu : uu x = 1 := by
        change -τ₀ x / T x = 1
        rw [div_eq_one_iff_eq (hTpos x hxO).ne']
        change -τ₀ x = τ₁ x - τ₀ x
        rw [e, zero_sub]
      exact key 1 (Or.inr rfl) eu fun y hy h => Gf1 y hy h
  have gfs : ContMDiff I 𝓘(ℝ) ∞ gf := by
    intro x
    by_cases hx : f x ∈ Ioo b₀ b₁
    · exact (Gs x (inO x (Ioo_subset_Icc_self hx))).congr_of_eventuallyEq (gf_in x hx)
    · exact (f.contMDiff x).congr_of_eventuallyEq (gf_out x hx)
  have uu01 : ∀ x ∈ O, f x ∈ Ioo b₀ b₁ → uu x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx hf
    have a : τ₀ x < 0 := by
      rcases lt_trichotomy (τ₀ x) 0 with h | h | h
      · exact h
      · have := hτ₀ x hx
        rw [h, Θ0] at this
        exact absurd hf.1 (by rw [this]; exact lt_irrefl _)
      · have := lt_of_level_deriv_pos (Δ3 x) (pos3 b₀ (Or.inl rfl) x)
          (show b₀ ≤ f (Θ 0 x) by rw [Θ0]; exact hf.1.le) h
        rw [hτ₀ x hx] at this
        exact absurd this (lt_irrefl _)
    have b : 0 < τ₁ x := by
      rcases lt_trichotomy 0 (τ₁ x) with h | h | h
      · exact h
      · have := hτ₁ x hx
        rw [← h, Θ0] at this
        exact absurd hf.2 (by rw [this]; exact lt_irrefl _)
      · have := lt_of_level_deriv_pos (Δ3 x) (pos3 b₁ (Or.inr rfl) x) (hτ₁ x hx).ge h
        rw [Θ0] at this
        exact absurd hf.2 (not_lt.mpr this.le)
    refine ⟨div_pos (neg_pos.mpr a) (hTpos x hx), (div_lt_one (hTpos x hx)).mpr ?_⟩
    change -τ₀ x < τ₁ x - τ₀ x
    linarith
  have dpos : ∀ x ∈ O, ∀ w ∈ Icc (0 : ℝ) 1, 0 < (lam w * H x w + kk x * (1 - lam w)) / T x := by
    intro x hx w hw
    refine div_pos ?_ (hTpos x hx)
    have hk := kpos x hx
    have hl := lam_mem w
    rcases hl.1.lt_or_eq with h | h
    · have hr : |w| ≤ δ ∨ |w - 1| ≤ δ := by
        by_contra hc
        rw [not_or, abs_of_nonneg hw.1, abs_of_nonpos (by linarith [hw.2])] at hc
        have := lam0 w (not_le.mp hc.1).le (by linarith [not_le.mp hc.2])
        linarith
      exact add_pos_of_pos_of_nonneg (mul_pos h (Hpos x hx w hr))
        (mul_nonneg hk.le (sub_nonneg.mpr hl.2))
    · rw [← h, zero_mul, zero_add, sub_zero, mul_one]
      exact hk
  have Gmem : ∀ x, f x ∈ Ioo b₀ b₁ → G x ∈ Ioo b₀ b₁ := by
    intro x hf
    have hx := inO x (Ioo_subset_Icc_self hf)
    have hu := uu01 x hx hf
    have mono : StrictMonoOn (fun t => G (Θ t x)) (Icc (τ₀ x) (τ₁ x)) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun t _ => (Gd x hx t).continuousAt.continuousWithinAt)
        (fun t _ => (Gd x hx t).hasDerivWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      refine dpos x hx _ ?_
      have e : uu x + t / T x = (t - τ₀ x) / T x := by
        change -τ₀ x / T x + t / T x = _
        rw [← add_div, neg_add_eq_sub]
      rw [e]
      refine ⟨div_nonneg (sub_nonneg.mpr ht.1.le) (hTpos x hx).le,
        (div_le_one (hTpos x hx)).mpr ?_⟩
      change t - τ₀ x ≤ τ₁ x - τ₀ x
      linarith [ht.2]
    have hτ : τ₀ x < τ₁ x := sub_pos.mp (hTpos x hx)
    have h0m : (0 : ℝ) ∈ Icc (τ₀ x) (τ₁ x) := by
      have a := (div_pos_iff_of_pos_right (hTpos x hx)).mp hu.1
      have b := (div_lt_one (hTpos x hx)).mp hu.2
      change -τ₀ x < τ₁ x - τ₀ x at b
      exact ⟨by linarith, by linarith⟩
    have end0 : G (Θ (τ₀ x) x) = b₀ := by
      have hy := hOinv x hx (τ₀ x)
      have e : τ₀ (Θ (τ₀ x) x) = 0 := by rw [shiftτ b₀ τ₀ (Or.inl rfl) hτ₀ x hx, sub_self]
      rw [Gf0 _ hy (by
        change |-τ₀ (Θ (τ₀ x) x) / T (Θ (τ₀ x) x)| < δ / 2
        rw [e, neg_zero, zero_div, abs_zero]
        exact hδ2)]
      exact hτ₀ x hx
    have end1 : G (Θ (τ₁ x) x) = b₁ := by
      have hy := hOinv x hx (τ₁ x)
      have e : τ₁ (Θ (τ₁ x) x) = 0 := by rw [shiftτ b₁ τ₁ (Or.inr rfl) hτ₁ x hx, sub_self]
      rw [Gf1 _ hy (by
        have e' : uu (Θ (τ₁ x) x) = 1 := by
          change -τ₀ (Θ (τ₁ x) x) / T (Θ (τ₁ x) x) = 1
          rw [div_eq_one_iff_eq (hTpos _ hy).ne']
          change -τ₀ (Θ (τ₁ x) x) = τ₁ (Θ (τ₁ x) x) - τ₀ (Θ (τ₁ x) x)
          rw [e, zero_sub]
        rw [e', sub_self, abs_zero]
        exact hδ2)]
      exact hτ₁ x hx
    have a := mono (left_mem_Icc.mpr hτ.le) h0m (lt_of_le_of_ne h0m.1 fun e => by
      have := hτ₀ x hx
      rw [e, Θ0] at this
      exact absurd hf.1 (by rw [this]; exact lt_irrefl _))
    have b := mono h0m (right_mem_Icc.mpr hτ.le) (lt_of_le_of_ne h0m.2 fun e => by
      have := hτ₁ x hx
      rw [← e, Θ0] at this
      exact absurd hf.2 (by rw [this]; exact lt_irrefl _))
    change G (Θ (τ₀ x) x) < G (Θ 0 x) at a
    change G (Θ 0 x) < G (Θ (τ₁ x) x) at b
    rw [end0, Θ0] at a
    rw [end1, Θ0] at b
    exact ⟨a, b⟩
  have dg_pos : ∀ x, f x ∈ Ioo b₀ b₁ →
      (0 : ℝ) < mfderiv I 𝓘(ℝ) gf x (ξ₂ x) := by
    intro x hf
    have hx := inO x (Ioo_subset_Icc_self hf)
    have hχ := hχsp x (Ioo_subset_Icc_self hf)
    have hd := hasDerivAt_comp_curve gfs (Θi x) 0
    have e : (fun t => gf (Θ t x)) =ᶠ[𝓝 0] fun t => G (Θ t x) := by
      have hc : Tendsto (fun t => Θ t x) (𝓝 0) (𝓝 x) := by
        have := (Θct x).tendsto 0
        rwa [Θ0] at this
      exact hc.eventually (gf_in x hf)
    have h2 := (Gd x hx 0).congr_of_eventuallyEq e
    have h3 := hd.unique h2
    have hp := dpos x hx (uu x + 0 / T x) (by
      rw [zero_div, add_zero]
      exact Ioo_subset_Icc_self (uu01 x hx hf))
    rw [← h3] at hp
    have key : ∀ y, y = x → (show ℝ from mfderiv I 𝓘(ℝ) gf y (X₃ y)) =
        (show ℝ from mfderiv I 𝓘(ℝ) gf x (ξ₂ x)) := by
      rintro y rfl
      change (show ℝ from mfderiv I 𝓘(ℝ) gf y (χ₀ (f y) • ξ₂ y)) = _
      rw [hχ, one_smul]
    rwa [key _ (Θ0 x)] at hp
  have hside_notK : ∀ z ∈ range c.side, z ∉ Kc := fun z hz h =>
    disjoint_left.mp hUs (hKU h) hz
  have Gside : ∀ b t, f (c.side (b, t)) ∈ Ioo b₀ b₁ → G (c.side (b, t)) = f (c.side (b, t)) := by
    intro b t hf
    set z := c.side (b, t)
    have hx := inO z (Ioo_subset_Icc_self hf)
    have Φside : ∀ s, Φ s z ∈ range c.side := fun s => Rearrange.flow_side ξ b t s
    have Φ₂Φ : ∀ s, Φ₂ s z = Φ s z := by
      intro s
      rcases le_total 0 s with hs | hs
      · have hc : IsMIntegralCurveOn (fun t => Φ t z) X₂ (Icc 0 s) := by
          intro u _
          have h := ((Φi z) u).hasMFDerivWithinAt (s := Icc 0 s)
          have e : Rearrange.field ξ (Φ u z) = X₂ (Φ u z) := by
            change Rearrange.speed _ • ξ.toFun _ = Rearrange.speed _ • ξ₂ _
            rw [hoffK _ (hside_notK _ (Φside u))]
          rw [e] at h
          exact h
        exact (Rearrange.eqOn_Icc_of_isMIntegralCurveOn hX₂s hX₂t hs hc (Φ₂i z)
          (by rw [Φ0, Φ₂0]) ⟨hs, le_rfl⟩).symm
      · have hs' := neg_nonneg.mpr hs
        have hc : IsMIntegralCurveOn (fun t => Φ (-t) z) (fun x => -X₂ x) (Icc 0 (-s)) := by
          intro u _
          have h := (revcurve (Φi z) u).hasMFDerivWithinAt (s := Icc 0 (-s))
          have e : (fun x => -Rearrange.field ξ x) (Φ (-u) z) = -X₂ (Φ (-u) z) := by
            change -(Rearrange.speed _ • ξ.toFun _) = -(Rearrange.speed _ • ξ₂ _)
            rw [hoffK _ (hside_notK _ (Φside (-u)))]
          exact h.congr_mfderiv (congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight) e)
        have := Rearrange.eqOn_Icc_of_isMIntegralCurveOn (Rearrange.isSmoothField_neg hX₂s)
          (Rearrange.isBoundaryTangent_neg hX₂t) hs' hc (revcurve (Φ₂i z))
          (by rw [neg_zero, Φ0, Φ₂0]) (show -s ∈ Icc 0 (-s) from ⟨hs', le_rfl⟩)
        simp only [neg_neg] at this
        exact this.symm
    have hτ : τ₀ z < τ₁ z := sub_pos.mp (hTpos z hx)
    have hu := uu01 z hx hf
    have slab : ∀ s ∈ Icc (τ₀ z) (τ₁ z), f (Θ s z) ∈ Icc b₀ b₁ := by
      intro s hs
      constructor
      · rcases hs.1.lt_or_eq with h | h
        · exact (lt_of_level_deriv_pos (Δ3 z) (pos3 b₀ (Or.inl rfl) z) (hτ₀ z hx).ge h).le
        · rw [← h, hτ₀ z hx]
      · rcases hs.2.lt_or_eq with h | h
        · by_contra hc
          have := lt_of_level_deriv_pos (Δ3 z) (pos3 b₁ (Or.inr rfl) z) (not_le.mp hc).le h
          exact absurd (hτ₁ z hx).le (not_le.mpr this)
        · rw [h, hτ₁ z hx]
    have h0m : (0 : ℝ) ∈ Icc (τ₀ z) (τ₁ z) := by
      have a := (div_pos_iff_of_pos_right (hTpos z hx)).mp hu.1
      have b' := (div_lt_one (hTpos z hx)).mp hu.2
      change -τ₀ z < τ₁ z - τ₀ z at b'
      exact ⟨by linarith, by linarith⟩
    have onside : ∀ s ∈ Icc (τ₀ z) (τ₁ z), Θ s z ∈ range c.side := by
      intro s hs
      obtain ⟨s', hs'⟩ := h32 z s fun v hv => slab v (ordConnected_Icc.uIcc_subset h0m hs hv)
      rw [← hs', Φ₂Φ]
      exact Φside s'
    have H1 : ∀ r ∈ Icc (0 : ℝ) 1, H z r = T z := by
      intro r hr
      have hs : τ₀ z + r * T z ∈ Icc (τ₀ z) (τ₁ z) := by
        have a := mul_nonneg hr.1 (hTpos z hx).le
        have b' := mul_le_mul_of_nonneg_right hr.2 (hTpos z hx).le
        rw [one_mul] at b'
        change r * T z ≤ τ₁ z - τ₀ z at b'
        exact ⟨by linarith, by linarith⟩
      have hm := onside _ hs
      obtain ⟨⟨b', t'⟩, hbt⟩ := hm
      change T z * (χ₀ (f (Θ (τ₀ z + r * T z) z)) * Δ (Θ (τ₀ z + r * T z) z)) = T z
      rw [hχsp _ (slab _ hs), one_mul, hξrate _ (hside_notK _ (onside _ hs)), ← hbt,
        rate_side, mul_one]
    have hline : ∀ r ∈ Icc (0 : ℝ) 1, h z r = b₀ + r * T z := by
      intro r hr
      have e : ∫ s in (0 : ℝ)..r, H z s = h z r - h z 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hhd z s)
          ((Hc z).intervalIntegrable _ _)
      have e' : ∫ s in (0 : ℝ)..r, H z s = ∫ _ in (0 : ℝ)..r, T z :=
        intervalIntegral.integral_congr fun s hs => by
          rw [uIcc_of_le hr.1] at hs
          exact H1 s ⟨hs.1, hs.2.trans hr.2⟩
      rw [e', intervalIntegral.integral_const, sub_zero, smul_eq_mul, h0 z hx] at e
      linarith
    have hTv : T z = b₁ - b₀ := by
      have := hline 1 ⟨zero_le_one, le_rfl⟩
      rw [h1 z hx, one_mul] at this
      linarith
    have Ilin : ∀ w ∈ Icc (0 : ℝ) 1, Ii z w = T z * ∫ r in (0 : ℝ)..w, lam r := by
      intro w hw
      change ∫ r in (0 : ℝ)..w, lam r * H z r = _
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hw.1] at hr
      change lam r * H z r = T z * lam r
      rw [H1 r ⟨hr.1, hr.2.trans hw.2⟩, mul_comm]
    have Llin : ∀ w, Λ w = w - ∫ r in (0 : ℝ)..w, lam r := by
      intro w
      change ∫ r in (0 : ℝ)..w, (1 - lam r) = _
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (lams.continuous.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_one]
    have hk : kk z = T z := by
      change (b₁ - b₀ - Ii z 1) / Λ 1 = T z
      rw [div_eq_iff Λ1.ne', Ilin 1 ⟨zero_le_one, le_rfl⟩, Llin, hTv]
      ring
    have hu' := Ioo_subset_Icc_self hu
    change b₀ + Ii z (uu z) + kk z * Λ (uu z) = f z
    rw [Ilin _ hu', hk, Llin, ← hfu z hx, hline _ hu']
    ring
  have gside : ∀ b t, gf (c.side (b, t)) = t := by
    intro b t
    by_cases hf : f (c.side (b, t)) ∈ Ioo b₀ b₁
    · rw [gfin _ hf, Gside b t hf]
      exact f.apply_side b t
    · rw [gfout _ hf]
      exact f.apply_side b t
  have gIoo : ∀ x, f x ∈ Ioo b₀ b₁ → gf x ∈ Ioo b₀ b₁ := fun x hx => gfin x hx ▸ Gmem x hx
  have crit_iff : ∀ x, IsCriticalPoint I gf x ↔ x ∈ f.criticalPoints \ {p, q} := by
    intro x
    by_cases hf : f x ∈ Ioo b₀ b₁
    · refine ⟨fun hc => ?_, fun hx => ?_⟩
      · have h := dg_pos x hf
        rw [show mfderiv I 𝓘(ℝ) gf x = 0 from hc] at h
        exact absurd h (lt_irrefl _)
      · refine absurd (honly x hx.1 (Ioo_subset_Icc_self hf)) fun h => hx.2 ?_
        rcases h with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl]
    have e : mfderiv I 𝓘(ℝ) gf x = mfderiv I 𝓘(ℝ) f x := (gf_out x hf).mfderiv_eq
    have hpq' : x ∉ ({p, q} : Set c.total) := by
      rintro (rfl | rfl)
      exacts [hf (hUb hpU), hf (hUb hqU)]
    change mfderiv I 𝓘(ℝ) gf x = 0 ↔ _
    rw [e]
    exact ⟨fun h => ⟨h, hpq'⟩, fun h => h.1⟩
  have crit_out : ∀ x ∈ f.criticalPoints \ {p, q}, f x ∉ Icc b₀ b₁ := fun x hx h => by
    rcases honly x hx.1 h with rfl | rfl
    exacts [hx.2 (Or.inl rfl), hx.2 (Or.inr rfl)]
  let g : c.MorseFunction :=
    { toFun := gf
      contMDiff := gfs
      mem_Icc := fun x => by
        by_cases hf : f x ∈ Ioo b₀ b₁
        · have := gIoo x hf
          exact ⟨(hb₀.trans this.1).le, (this.2.trans hb₁).le⟩
        · rw [gfout x hf]
          exact f.mem_Icc x
      eq_zero_iff := fun x => by
        by_cases hf : f x ∈ Ioo b₀ b₁
        · have := gIoo x hf
          refine ⟨fun h => absurd (hb₀.trans this.1) (by rw [h]; exact lt_irrefl _), fun h => ?_⟩
          exact absurd (hb₀.trans hf.1) (by rw [(f.eq_zero_iff x).mpr h]; exact lt_irrefl _)
        · rw [gfout x hf]
          exact f.eq_zero_iff x
      eq_one_iff := fun x => by
        by_cases hf : f x ∈ Ioo b₀ b₁
        · have := gIoo x hf
          refine ⟨fun h => absurd (this.2.trans hb₁) (by rw [h]; exact lt_irrefl _), fun h => ?_⟩
          exact absurd (hf.2.trans hb₁) (by rw [(f.eq_one_iff x).mpr h]; exact lt_irrefl _)
        · rw [gfout x hf]
          exact f.eq_one_iff x
      apply_side := gside
      isInteriorPoint_of_isCriticalPoint := fun x hx =>
        f.isInteriorPoint_of_isCriticalPoint x ((crit_iff x).mp hx).1
      isNondegenerate := fun x hx => by
        have hx' := (crit_iff x).mp hx
        have hf : f x ∉ Ioo b₀ b₁ := fun h => crit_out x hx' (Ioo_subset_Icc_self h)
        refine ⟨hx, ?_⟩
        have e : writtenInExtChartAt I 𝓘(ℝ) x gf =ᶠ[𝓝 (extChartAt I x x)]
            writtenInExtChartAt I 𝓘(ℝ) x f.toFun := by
          have hint : (cobordismModel (k + 1)).IsInteriorPoint x :=
            f.isInteriorPoint_of_isCriticalPoint x hx'.1
          have hsymm : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
            have h := continuousAt_extChartAt_symm'' (I := I) (x := x)
              (y := extChartAt I x x) (mem_extChartAt_target x)
            have e := extChartAt_to_inv (I := I) x
            rw [ContinuousAt, e] at h
            exact h
          filter_upwards [hsymm.eventually (gf_out x hf)] with y hy
          change gf ((extChartAt I x).symm y) = f ((extChartAt I x).symm y)
          exact hy
        rw [(e.fderiv).fderiv_eq]
        exact (f.isNondegenerate x hx'.1).2 }
  have gcrit : g.criticalPoints = f.criticalPoints \ {p, q} := Set.ext crit_iff
  have hOut : ∀ x, f x ∉ Icc b₀ b₁ → x ∉ Kc ∧ ξ₂ x = ξ.toFun x := by
    intro x hx
    have hxK : x ∉ Kc := fun h => hx (Ioo_subset_Icc_self (hUb (hKU h)))
    exact ⟨hxK, hoffK x hxK⟩
  set Oc : Set c.total := f ⁻¹' (Icc b₀ b₁)ᶜ with hOc
  have hOco : IsOpen Oc := isClosed_Icc.isOpen_compl.preimage hfc
  have hgOc : EqOn g.toFun f.toFun Oc := fun x hx => gfout x fun h => hx (Ioo_subset_Icc_self h)
  have hξOc : ∀ x ∈ Oc, ξ₂ x = ξ.toFun x := fun x hx => (hOut x hx).2
  let η : g.GradientLikeField :=
    { toFun := ξ₂
      contMDiff := hξ₂s
      pos := fun x hx => by
        by_cases hf : f x ∈ Ioo b₀ b₁
        · exact dg_pos x hf
        have e : mfderiv I 𝓘(ℝ) gf x = mfderiv I 𝓘(ℝ) f x := (gf_out x hf).mfderiv_eq
        have hxK : x ∉ Kc := fun h => hf (hUb (hKU h))
        have hxc : x ∉ f.criticalPoints := fun h => hx (by
          rw [gcrit]
          refine ⟨h, ?_⟩
          rintro (rfl | rfl)
          exacts [hf (hUb hpU), hf (hUb hqU)])
        change (0 : ℝ) < mfderiv I 𝓘(ℝ) gf x (ξ₂ x)
        rw [e, hoffK x hxK]
        exact ξ.pos x hxc
      criticalChart := fun x hx => by
        have hx' : x ∈ f.criticalPoints \ {p, q} := gcrit ▸ hx
        obtain ⟨C₀⟩ := ξ.criticalChart x hx'.1
        obtain ⟨D₀, -⟩ := restrictChart (g := g) (X' := ξ₂) C₀ hOco (crit_out x hx') hgOc hξOc
        exact ⟨D₀⟩
      side := fun b t => by
        obtain ⟨v, hv, hfield⟩ := ξ.side b t
        refine ⟨v, hv, ?_⟩
        rw [hoffK _ (hside_notK _ (mem_range_self _))]
        exact hfield }
  refine ⟨g, η, gcrit, fun n => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hn⟩
      have hx' : x ∈ f.criticalPoints \ {p, q} := gcrit ▸ hx
      refine ⟨⟨hx'.1, ?_⟩, hx'.2⟩
      rw [← hn]
      exact (index_eq_of_eqOn ξ η hx'.1 hx hOco (crit_out x hx') hgOc hξOc).symm
    · rintro ⟨⟨hx, hn⟩, hne⟩
      have hx' : x ∈ f.criticalPoints \ {p, q} := ⟨hx, hne⟩
      have hxg : x ∈ g.criticalPoints := gcrit ▸ hx'
      refine ⟨hxg, ?_⟩
      rw [← hn]
      exact index_eq_of_eqOn ξ η hx hxg hOco (crit_out x hx') hgOc hξOc
  · exact gfout x hx
  · exact hoffK x fun h => hx (hKU h)

end Manifold

end Novikov.SmoothCobordism.Cancel
