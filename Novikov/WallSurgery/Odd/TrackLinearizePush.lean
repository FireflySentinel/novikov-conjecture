module

public import Novikov.WallSurgery.Odd.FingerChart
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

universe u

variable {k n : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (Fin n → ℝ) N]
  [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N] [T2Space N]

omit [T2Space N] in
theorem exists_partialInverse {Θ : FingerSpace k → N} {O : Set (FingerSpace k)} (hO : IsOpen O)
    (hs : ContMDiffOn 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) ∞ Θ O) (hinj : InjOn Θ O)
    (hd : ∀ w ∈ O, Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) Θ w)) :
    ∃ I : N → FingerSpace k, (∀ w ∈ O, I (Θ w) = w) ∧ ∀ w ∈ O, Θ '' O ∈ 𝓝 (Θ w) ∧
      ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, FingerSpace k) ∞ I (Θ w) ∧
      Bijective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, FingerSpace k) I (Θ w)) := by
  refine ⟨invFunOn Θ O, fun w hw => hinj.leftInvOn_invFunOn hw, fun w hw => ?_⟩
  have hmd : MDifferentiableAt 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) Θ w :=
    (hs.contMDiffAt (hO.mem_nhds hw)).mdifferentiableAt (by simp)
  let A : FingerSpace k ≃L[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.ofBijective (show FingerSpace k →L[ℝ] (Fin n → ℝ) from
      mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) Θ w).toLinearMap
      (hd w hw)).toContinuousLinearEquiv
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) ∞ Θ w :=
    Novikov.EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hO hs hw A hmd.hasMFDerivAt
  set Ψ := hl.localInverse with hΨ
  have hmem : Θ w ∈ Ψ.source := hl.localInverse_mem_source
  have hΨw : Ψ (Θ w) = w := hl.localInverse_left_inv hl.localInverse_mem_target
  have hU : Ψ.source ∩ Ψ ⁻¹' O ∈ 𝓝 (Θ w) := by
    have h := Ψ.contMDiffOn_toFun.continuousOn.continuousAt (Ψ.open_source.mem_nhds hmem)
    exact inter_mem (Ψ.open_source.mem_nhds hmem)
      (h.preimage_mem_nhds (by rw [hΨw]; exact hO.mem_nhds hw))
  have hΘΨ : ∀ y ∈ Ψ.source, Θ (Ψ y) = y := fun y hy => hl.localInverse_right_inv hy
  have he : invFunOn Θ O =ᶠ[𝓝 (Θ w)] Ψ := by
    filter_upwards [hU] with y hy
    have h := hinj.leftInvOn_invFunOn hy.2
    rwa [hΘΨ y hy.1] at h
  refine ⟨?_, ?_, ?_⟩
  · exact mem_of_superset hU fun y hy => ⟨_, hy.2, hΘΨ y hy.1⟩
  · exact (Ψ.contMDiffOn_toFun.contMDiffAt
      (Ψ.open_source.mem_nhds hmem)).congr_of_eventuallyEq he
  · rw [he.mfderiv_eq]
    exact (Ψ.isLocalDiffeomorphAt _ _ _ hmem
      |>.mfderivToContinuousLinearEquiv (by simp)).bijective

def pushCut (t : ℝ) : ℝ := t * (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) t

theorem contDiff_pushCut : ContDiff ℝ ∞ pushCut :=
  contDiff_id.mul (ContDiffBump.contDiff _)

theorem pushCut_of_abs_le {t : ℝ} (ht : |t| ≤ 1) : pushCut t = t := by
  have h : (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) t = 1 :=
    ContDiffBump.one_of_mem_closedBall _ (by rwa [mem_closedBall, Real.dist_eq, sub_zero])
  rw [pushCut, h, mul_one]

theorem abs_pushCut_le (t : ℝ) : |pushCut t| ≤ 2 := by
  set β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hβ
  change |t * β t| ≤ 2
  by_cases ht : |t| < 2
  · rw [abs_mul, abs_of_nonneg β.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg t) β.le_one).trans ht.le
  · have h : β t = 0 := β.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact not_lt.1 ht)
    rw [h, mul_zero, abs_zero]
    exact zero_le_two

theorem exists_ambient_push {Θ : FingerSpace k → N} {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ContMDiffOn 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) ∞ Θ (ball 0 ρ))
    (hinj : InjOn Θ (ball 0 ρ))
    (hd : ∀ w ∈ ball (0 : FingerSpace k) ρ,
      Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) Θ w)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∃ Φ : ℝ → N → N,
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun z : ℝ × N => Φ z.1 z.2) ∧
      (∀ l y, Bijective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (Φ l) y)) ∧
      (∀ y, Φ 0 y = y) ∧
      (∀ l w, ‖w‖ ≤ ρ / 4 → |l| ≤ 1 →
        Φ l (Θ w) = Θ (w.1, w.2.1 + l * (ε * fingerHeight (ε⁻¹ • w.2.2) / 2), w.2.2)) ∧
      ∀ l y, Φ l y ≠ y → ∃ w : FingerSpace k, ‖w‖ ≤ ρ / 2 ∧ ‖w.2.2‖ ≤ ε ∧ Θ w = y := by
  let χ : ContDiffBump (0 : FingerSpace k) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨L, hL⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨I, hI, hIs⟩ := exists_partialInverse isOpen_ball hs hinj hd
  refine ⟨min (ρ / 16) (1 / (8 * (L + 1))), lt_min (by positivity) (by positivity),
    fun ε ⟨hε, hle⟩ => ?_⟩
  have hερ : ε ≤ ρ / 16 := hle.trans (min_le_left _ _)
  have hεL : ε * (8 * (L + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hle.trans (min_le_right _ _))
  set amp : ℝ → EuclideanSpace ℝ (Fin k) → ℝ :=
    fun l v => pushCut l * (ε * fingerHeight (ε⁻¹ • v) / 2) with hamp
  have hampb : ∀ l v, |amp l v| ≤ 4 * ε := by
    intro l v
    have h₀ := (isFingerHeight (k := k)).nonneg (ε⁻¹ • v)
    have h₄ := (isFingerHeight (k := k)).le_four (ε⁻¹ • v)
    have h : |ε * fingerHeight (ε⁻¹ • v) / 2| ≤ 2 * ε := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    change |pushCut l * (ε * fingerHeight (ε⁻¹ • v) / 2)| ≤ 4 * ε
    rw [abs_mul]
    calc |pushCut l| * |ε * fingerHeight (ε⁻¹ • v) / 2| ≤ 2 * (2 * ε) :=
          mul_le_mul (abs_pushCut_le l) h (abs_nonneg _) zero_le_two
      _ = 4 * ε := by ring
  have hamps : ContDiff ℝ ∞ fun z : ℝ × FingerSpace k => amp z.1 z.2.2.2 := by
    have h : ContDiff ℝ ∞ fun z : ℝ × FingerSpace k => ε⁻¹ • z.2.2.2 :=
      contDiff_snd.snd.snd.const_smul _
    exact (contDiff_pushCut.comp contDiff_fst).mul
      ((contDiff_const.mul (contDiff_fingerHeight.comp h)).div_const 2)
  set S : ℝ → FingerSpace k → FingerSpace k :=
    fun l w => (w.1, w.2.1 + χ w * amp l w.2.2, w.2.2) with hS
  have hSs : ContDiff ℝ ∞ fun z : ℝ × FingerSpace k => S z.1 z.2 :=
    contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.add
      ((hχ.comp contDiff_snd).mul hamps)).prodMk contDiff_snd.snd.snd)
  have hSs' : ∀ l, ContDiff ℝ ∞ (S l) := fun l => hSs.comp (contDiff_prodMk_right l)
  have hSfix : ∀ l w, ρ / 2 ≤ ‖w‖ → S l w = w := by
    intro l w hw
    have h : χ w = 0 := χ.zero_of_le_dist (by rwa [dist_zero_right])
    change (w.1, w.2.1 + χ w * amp l w.2.2, w.2.2) = w
    rw [h, zero_mul, add_zero]
  have hSfar : ∀ l w, ε ≤ ‖w.2.2‖ → S l w = w := by
    intro l w hw
    have h : amp l w.2.2 = 0 := by
      have h1 : 1 ≤ ‖ε⁻¹ • w.2.2‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div, one_le_div hε]
        exact hw
      change pushCut l * (ε * fingerHeight (ε⁻¹ • w.2.2) / 2) = 0
      rw [fingerHeight_eq_zero h1, mul_zero, zero_div, mul_zero]
    change (w.1, w.2.1 + χ w * amp l w.2.2, w.2.2) = w
    rw [h, mul_zero, add_zero]
  have hSball : ∀ l w, w ∈ ball (0 : FingerSpace k) ρ → S l w ∈ ball (0 : FingerSpace k) ρ := by
    intro l w hw
    rcases le_or_gt (ρ / 2) ‖w‖ with h | h
    · rwa [hSfix l w h]
    rw [mem_ball_zero_iff]
    have h₁ : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
    have h₂ : ‖w.2.1‖ ≤ ‖w‖ := (norm_fst_le w.2).trans (norm_snd_le w)
    have h₃ : ‖w.2.2‖ ≤ ‖w‖ := (norm_snd_le w.2).trans (norm_snd_le w)
    have hm : ‖χ w * amp l w.2.2‖ ≤ 4 * ε := by
      rw [norm_mul, Real.norm_of_nonneg χ.nonneg, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (hampb l _)
    refine max_lt (by linarith) (max_lt ?_ (by linarith))
    change ‖w.2.1 + χ w * amp l w.2.2‖ < ρ
    linarith [norm_add_le w.2.1 (χ w * amp l w.2.2)]
  have hSd : ∀ l w, Injective (fderiv ℝ (S l) w) := by
    intro l w
    set a : FingerSpace k → ℝ := fun w => amp l w.2.2 with ha
    have hac : ContDiff ℝ ∞ a := hamps.comp (contDiff_prodMk_right l)
    have hχd : HasFDerivAt χ (fderiv ℝ χ w) w := (hχ.differentiable (by simp) w).hasFDerivAt
    have had : HasFDerivAt a (fderiv ℝ a w) w := (hac.differentiable (by simp) w).hasFDerivAt
    have hSD := hasFDerivAt_fst.prodMk
      ((hasFDerivAt_snd.fst.add (hχd.mul had)).prodMk hasFDerivAt_snd.snd)
      (𝕜 := ℝ) (x := w)
    have hSD' : HasFDerivAt (S l) _ w := hSD
    rw [hSD'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    have h₁ : h.1 = 0 := congrArg (fun q : FingerSpace k => q.1) hh
    have h₃ : h.2.2 = 0 := congrArg (fun q : FingerSpace k => q.2.2) hh
    have h₂ : h.2.1 + (χ w * fderiv ℝ a w h + a w * fderiv ℝ χ w h) = 0 :=
      congrArg (fun q : FingerSpace k => q.2.1) hh
    have hal : fderiv ℝ a w h = 0 := by
      have hline : HasDerivAt (fun t : ℝ => a (w + t • h)) (fderiv ℝ a w h) 0 := by
        have h0 : HasFDerivAt a (fderiv ℝ a w) (w + (0 : ℝ) • h) := by
          rwa [zero_smul, add_zero]
        have h1 : HasDerivAt (fun t : ℝ => w + t • h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w
        exact h0.comp_hasDerivAt 0 h1
      have hconst : (fun t : ℝ => a (w + t • h)) = fun _ => a w := by
        funext t
        change amp l (w.2.2 + t • h.2.2) = amp l w.2.2
        rw [h₃, smul_zero, add_zero]
      rw [hconst] at hline
      exact hline.unique (hasDerivAt_const 0 (a w))
    have hnorm : ‖h‖ = ‖h.2.1‖ := by
      simp [Prod.norm_def, h₁, h₃]
    have hle2 : ‖h.2.1‖ ≤ 4 * ε * (L * ‖h.2.1‖) := by
      have e : h.2.1 = -(a w * fderiv ℝ χ w h) := by
        rw [hal, mul_zero, zero_add] at h₂
        exact eq_neg_of_add_eq_zero_left h₂
      calc ‖h.2.1‖ = |a w| * ‖fderiv ℝ χ w h‖ := by
            conv_lhs => rw [e]
            rw [norm_neg, norm_mul, Real.norm_eq_abs]
        _ ≤ 4 * ε * (L * ‖h.2.1‖) := by
            refine mul_le_mul (hampb l _) ?_ (norm_nonneg _) (by positivity)
            rw [← hnorm]
            exact ((fderiv ℝ χ w).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right (hL w) (norm_nonneg _))
    have h0 : h.2.1 = 0 := by
      have hc : 4 * ε * L ≤ 1 / 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right hc (norm_nonneg h.2.1)
      exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg h.2.1])
    exact Prod.ext h₁ (Prod.ext h0 h₃)
  set C : Set N := Θ '' closedBall 0 (ρ / 2) with hC
  have hsub : closedBall (0 : FingerSpace k) (ρ / 2) ⊆ ball 0 ρ :=
    closedBall_subset_ball (by linarith)
  have hCc : IsClosed C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hs.continuousOn.mono hsub)).isClosed
  classical
  set Φ : ℝ → N → N := fun l y => if y ∈ Θ '' ball 0 ρ then Θ (S l (I y)) else y with hΦ
  have hin : ∀ l w, w ∈ ball (0 : FingerSpace k) ρ → Φ l (Θ w) = Θ (S l w) := by
    intro l w hw
    change (if Θ w ∈ Θ '' ball 0 ρ then Θ (S l (I (Θ w))) else Θ w) = _
    rw [ite_eq_left (mem_image_of_mem Θ hw), hI w hw]
  have hout : ∀ l y, y ∉ C → Φ l y = y := by
    intro l y hy
    by_cases h : y ∈ Θ '' ball 0 ρ
    · obtain ⟨w, hw, rfl⟩ := h
      rw [hin l w hw, hSfix]
      by_contra hc
      exact hy ⟨w, mem_closedBall_zero_iff.2 (le_of_not_ge hc), rfl⟩
    · exact ite_eq_right h
  have hnear : ∀ (l : ℝ) w, w ∈ ball (0 : FingerSpace k) ρ →
      (fun z : ℝ × N => Φ z.1 z.2) =ᶠ[𝓝 (l, Θ w)] fun z => Θ (S z.1 (I z.2)) := by
    intro l w hw
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hIs w hw).1] with z hz
    exact ite_eq_left hz
  have hfar : ∀ (l : ℝ) y, y ∉ C → (fun z : ℝ × N => Φ z.1 z.2) =ᶠ[𝓝 (l, y)] Prod.snd := by
    intro l y hy
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hCc.isOpen_compl.mem_nhds hy)]
      with z hz
    exact hout z.1 z.2 hz
  have hcases : ∀ y : N, (∃ w ∈ ball (0 : FingerSpace k) ρ, Θ w = y) ∨ y ∉ C := by
    intro y
    by_cases h : y ∈ C
    · obtain ⟨w, hw, rfl⟩ := h
      exact Or.inl ⟨w, hsub hw, rfl⟩
    · exact Or.inr h
  have hΘat : ∀ w ∈ ball (0 : FingerSpace k) ρ,
      ContMDiffAt 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) ∞ Θ w := fun w hw =>
    hs.contMDiffAt (isOpen_ball.mem_nhds hw)
  refine ⟨Φ, fun ⟨l, y⟩ => ?_, fun l y => ?_, fun y => ?_, fun l w hw hl => ?_, fun l y hne => ?_⟩
  · rcases hcases y with ⟨w, hw, rfl⟩ | hy
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hnear l w hw)
      have h₁ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, FingerSpace k) ∞
          (fun z : ℝ × N => I z.2) (l, Θ w) :=
        ContMDiffAt.comp (l, Θ w) (g := I) (hIs w hw).2.1 contMDiffAt_snd
      have h₂ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, ℝ × FingerSpace k) ∞
          (fun z : ℝ × N => (z.1, I z.2)) (l, Θ w) := contMDiffAt_fst.prodMk_space h₁
      have h₃ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, FingerSpace k) ∞
          (fun z : ℝ × N => S z.1 (I z.2)) (l, Θ w) := hSs.contMDiff.contMDiffAt.comp _ h₂
      have h₄ : S l (I (Θ w)) ∈ ball (0 : FingerSpace k) ρ := by
        rw [hI w hw]
        exact hSball l w hw
      exact (hΘat _ h₄).comp (l, Θ w) h₃
    · exact contMDiffAt_snd.congr_of_eventuallyEq (hfar l y hy)
  · rcases hcases y with ⟨w, hw, rfl⟩ | hy
    · have he : Φ l =ᶠ[𝓝 (Θ w)] Θ ∘ S l ∘ I := by
        filter_upwards [(hIs w hw).1] with z hz
        exact ite_eq_left hz
      have hSw : S l w ∈ ball (0 : FingerSpace k) ρ := hSball l w hw
      have hId := ((hIs w hw).2.1).mdifferentiableAt (by simp)
      have hSd' : MDifferentiableAt 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, FingerSpace k) (S l) (I (Θ w)) :=
        ((hSs' l).differentiable (by simp) _).mdifferentiableAt
      have hΘd : MDifferentiableAt 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) Θ (S l (I (Θ w))) := by
        rw [hI w hw]
        exact (hΘat _ hSw).mdifferentiableAt (by simp)
      have h := hΘd.hasMFDerivAt.comp (Θ w) (hSd'.hasMFDerivAt.comp (Θ w) hId.hasMFDerivAt)
      have hb : Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, FingerSpace k) (S l) (I (Θ w))) := by
        rw [hI w hw, mfderiv_eq_fderiv]
        exact ⟨hSd l w, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (S l) w).toLinearMap)).1 (hSd l w)⟩
      have hΘb : Bijective (mfderiv 𝓘(ℝ, FingerSpace k) 𝓘(ℝ, Fin n → ℝ) Θ (S l (I (Θ w)))) := by
        rw [hI w hw]
        exact hd _ hSw
      rw [he.mfderiv_eq, h.mfderiv]
      exact hΘb.comp (hb.comp (hIs w hw).2.2)
    · have he : Φ l =ᶠ[𝓝 y] id :=
        (Continuous.prodMk_right l).continuousAt.eventually (hfar l y hy)
      rw [he.mfderiv_eq, mfderiv_id]
      exact bijective_id
  · rcases hcases y with ⟨w, hw, rfl⟩ | hy
    · have h : S 0 w = w := by
        have h0 : amp 0 w.2.2 = 0 := by
          change pushCut 0 * _ = 0
          rw [pushCut, zero_mul, zero_mul]
        change (w.1, w.2.1 + χ w * amp 0 w.2.2, w.2.2) = w
        rw [h0, mul_zero, add_zero]
      rw [hin 0 w hw, h]
    · exact hout 0 y hy
  · have hwb : w ∈ ball (0 : FingerSpace k) ρ := mem_ball_zero_iff.2 (by linarith)
    have h1 : χ w = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)
    rw [hin l w hwb]
    change Θ (w.1, w.2.1 + χ w * (pushCut l * (ε * fingerHeight (ε⁻¹ • w.2.2) / 2)), w.2.2) = _
    rw [h1, one_mul, pushCut_of_abs_le hl]
  · have hy : y ∈ C := by
      by_contra h
      exact hne (hout l y h)
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨w, mem_closedBall_zero_iff.1 hw, ?_, rfl⟩
    by_contra h
    exact hne ((hin l w (hsub hw)).trans (congrArg Θ (hSfar l w (le_of_not_ge h))))

end Novikov.WallSurgery.Odd
