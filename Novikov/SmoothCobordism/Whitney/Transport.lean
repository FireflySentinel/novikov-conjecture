module

public import Novikov.SmoothCobordism.Whitney.GlobalFlow
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped ContDiff NNReal RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_local_linear_solution {A : P × ℝ → F →L[ℝ] F} (hA : ContDiff ℝ ∞ A) (u₀ : P)
    {T : ℝ} (hT : 0 < T) :
    ∃ W : P × ℝ → F →L[ℝ] F, ∃ U ∈ 𝓝 u₀, ContDiffOn ℝ ∞ W (U ×ˢ Ioo (-T) T) ∧
      (∀ u ∈ U, W (u, 0) = .id ℝ F) ∧
      ∀ u ∈ U, ∀ s ∈ Ioo (-T) T,
        HasDerivAt (fun s => W (u, s)) (A (u, s) ∘L W (u, s)) s := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall u₀ 2).prod
    (isCompact_closedBall (0 : ℝ) (2 * T + 2))).exists_bound_of_continuousOn hA.continuous.continuousOn
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set R : ℝ := (‖ContinuousLinearMap.id ℝ F‖ + 1) * Real.exp (M' * T) with hR
  have hR0 : 0 < R := by positivity
  let χ₁ : ContDiffBump u₀ := ⟨1, 2, one_pos, one_lt_two⟩
  let χ₂ : ContDiffBump (0 : ℝ) := ⟨T + 1, 2 * T + 2, by linarith, by linarith⟩
  have hinner : FiniteDimensional ℝ (F →L[ℝ] F) := inferInstance
  let χ₃ : ContDiffBump (0 : F →L[ℝ] F) := ⟨R, R + 1, hR0, lt_add_one R⟩
  set χ : P × ℝ × (F →L[ℝ] F) → ℝ := fun z => χ₁ z.1 * χ₂ z.2.1 * χ₃ z.2.2 with hχ
  set Z : P × ℝ × (F →L[ℝ] F) → P × ℝ × (F →L[ℝ] F) :=
    fun z => χ z • (0, 1, A (z.1, z.2.1) ∘L z.2.2) with hZ
  have hχc : ContDiff ℝ ∞ χ :=
    ((χ₁.contDiff.comp contDiff_fst).mul (χ₂.contDiff.comp (contDiff_fst.comp contDiff_snd))).mul
      (χ₃.contDiff.comp (contDiff_snd.comp contDiff_snd))
  have hZc : ContDiff ℝ ∞ Z :=
    hχc.smul (contDiff_const.prodMk (contDiff_const.prodMk
      ((hA.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_comp
        (contDiff_snd.comp contDiff_snd))))
  have hZs : HasCompactSupport Z := by
    refine HasCompactSupport.intro (K := closedBall u₀ 2 ×ˢ closedBall (0 : ℝ) (2 * T + 2) ×ˢ
      closedBall (0 : F →L[ℝ] F) (R + 1)) ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))) fun z hz => ?_
    have : χ z = 0 := by
      by_contra h
      obtain ⟨h12, h3⟩ := mul_ne_zero_iff.mp h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h12
      have m1 : z.1 ∈ support χ₁ := h1
      have m2 : z.2.1 ∈ support χ₂ := h2
      have m3 : z.2.2 ∈ support χ₃ := h3
      rw [χ₁.support_eq] at m1
      rw [χ₂.support_eq] at m2
      rw [χ₃.support_eq] at m3
      exact hz ⟨ball_subset_closedBall m1, ball_subset_closedBall m2, ball_subset_closedBall m3⟩
    simp only [hZ, this, zero_smul]
  obtain ⟨Φ, hΦ, hΦ0, hΦd⟩ := exists_global_flow hZc hZs
  set W : P × ℝ → F →L[ℝ] F := fun p => (Φ (p.1, 0, .id ℝ F) p.2).2.2 with hW
  have hkey : ∀ u ∈ ball u₀ 1, ∀ s ∈ Ioo (-T) T,
      (Φ (u, 0, .id ℝ F) s).1 = u ∧ (Φ (u, 0, .id ℝ F) s).2.1 = s ∧ χ (Φ (u, 0, .id ℝ F) s) = 1 := by
    intro u hu
    set z := Φ (u, 0, .id ℝ F) with hz
    have hz0 : z 0 = (u, 0, .id ℝ F) := hΦ0 _
    have hzd : ∀ s, HasDerivAt z (Z (z s)) s := hΦd _
    have h1 : ∀ s, (z s).1 = u := by
      intro s
      have hd : ∀ t, HasDerivAt (fun t => (z t).1) 0 t := by
        intro t
        have h : (Z (z t)).1 = 0 := by simp only [hZ, Prod.smul_fst, smul_zero]
        exact h ▸ (ContinuousLinearMap.fst ℝ P (ℝ × (F →L[ℝ] F))).hasFDerivAt.comp_hasDerivAt t (hzd t)
      have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) s 0
      rw [this, hz0]
    have hsd : ∀ s, HasDerivAt (fun s => (z s).2.1) (χ (z s)) s := by
      intro s
      have h : (Z (z s)).2.1 = χ (z s) := by
        simp only [hZ, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_one]
      exact h ▸ ((ContinuousLinearMap.fst ℝ ℝ (F →L[ℝ] F)).comp
        (ContinuousLinearMap.snd ℝ P _)).hasFDerivAt.comp_hasDerivAt s (hzd s)
    have hWd : ∀ s, HasDerivAt (fun s => (z s).2.2) (χ (z s) • (A (u, (z s).2.1) ∘L (z s).2.2)) s := by
      intro s
      have h : (Z (z s)).2.2 = χ (z s) • (A (u, (z s).2.1) ∘L (z s).2.2) := by
        simp only [hZ, Prod.smul_snd, h1]
      exact h ▸ ((ContinuousLinearMap.snd ℝ ℝ (F →L[ℝ] F)).comp
        (ContinuousLinearMap.snd ℝ P _)).hasFDerivAt.comp_hasDerivAt s (hzd s)
    have hχ01 : ∀ w, χ w ∈ Icc (0 : ℝ) 1 := by
      intro w
      have h12 : χ₁ w.1 * χ₂ w.2.1 ≤ 1 :=
        (mul_le_of_le_one_left χ₂.nonneg χ₁.le_one).trans χ₂.le_one
      exact ⟨mul_nonneg (mul_nonneg χ₁.nonneg χ₂.nonneg) χ₃.nonneg,
        (mul_le_of_le_one_left χ₃.nonneg h12).trans χ₃.le_one⟩
    have hspeed : ∀ a b : ℝ, ‖(z a).2.1 - (z b).2.1‖ ≤ 1 * ‖a - b‖ := by
      intro a b
      refine (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => (z s).2.1) (f' := fun s => χ (z s))
        (fun s _ => (hsd s).hasDerivWithinAt) (fun s _ => ?_) (mem_univ b) (mem_univ a)
      rw [Real.norm_of_nonneg (hχ01 _).1]
      exact (hχ01 _).2
    have hsabs : ∀ s, |(z s).2.1| ≤ |s| := by
      intro s
      have := hspeed s 0
      rw [hz0] at this
      simpa using this
    have hsT : ∀ s ∈ Icc (-T) T, |(z s).2.1| ≤ T := fun s hs => (hsabs s).trans (abs_le.mpr hs)
    have hbound : ∀ (B : ℝ → F →L[ℝ] F) (v : ℝ → F →L[ℝ] F),
        (∀ s, HasDerivAt v (B s) s) → (∀ s ∈ Icc (0 : ℝ) T, ‖B s‖ ≤ M' * ‖v s‖) →
        ‖v 0‖ ≤ ‖ContinuousLinearMap.id ℝ F‖ → ∀ s ∈ Icc (0 : ℝ) T, ‖v s‖ < R := by
      intro B v hv hB hv0 s hs
      have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
      have := norm_le_gronwallBound_of_norm_deriv_right_le (f := v) (f' := B)
        (δ := ‖ContinuousLinearMap.id ℝ F‖) (K := M') (ε := 0) (a := 0) (b := T) hc.continuousOn
        (fun t _ => (hv t).hasDerivWithinAt) hv0
        (fun t ht => by rw [add_zero]; exact hB t (Ico_subset_Icc_self ht)) s hs
      rw [gronwallBound_ε0, sub_zero] at this
      refine this.trans_lt ?_
      calc ‖ContinuousLinearMap.id ℝ F‖ * Real.exp (M' * s)
          ≤ ‖ContinuousLinearMap.id ℝ F‖ * Real.exp (M' * T) := by
            gcongr
            exact hs.2
        _ < R := by
            rw [hR, add_one_mul]
            exact lt_add_of_pos_right _ (Real.exp_pos _)
    have hrate : ∀ s ∈ Icc (-T) T, ‖χ (z s) • (A (u, (z s).2.1) ∘L (z s).2.2)‖ ≤
        M' * ‖(z s).2.2‖ := by
      intro s hs
      have hmem : (u, (z s).2.1) ∈ closedBall u₀ 2 ×ˢ closedBall (0 : ℝ) (2 * T + 2) := by
        refine ⟨(ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)) hu, ?_⟩
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        exact (hsT s hs).trans (by linarith)
      have hAle : ‖A (u, (z s).2.1)‖ ≤ M' := (hM _ hmem).trans (le_max_left _ _)
      rw [norm_smul, Real.norm_of_nonneg (hχ01 _).1]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2).trans ?_
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hAle (norm_nonneg _))
    have hv0 : ‖(z 0).2.2‖ ≤ ‖ContinuousLinearMap.id ℝ F‖ := by rw [hz0]
    have hWR : ∀ s ∈ Ioo (-T) T, ‖(z s).2.2‖ < R := by
      intro s hs
      rcases le_total 0 s with h0 | h0
      · exact hbound _ (fun s => (z s).2.2) hWd
          (fun t ht => hrate t ⟨by linarith [ht.1], ht.2⟩) hv0 s ⟨h0, hs.2.le⟩
      · have hneg : ∀ t, HasDerivAt (fun t => (z (-t)).2.2)
            (-(χ (z (-t)) • (A (u, (z (-t)).2.1) ∘L (z (-t)).2.2))) t := by
          intro t
          have := (hWd (-t)).scomp t ((hasDerivAt_id t).neg)
          rwa [neg_one_smul] at this
        have := hbound _ (fun t => (z (-t)).2.2) hneg (fun t ht => by
            rw [norm_neg]
            exact hrate (-t) ⟨neg_le_neg ht.2, by linarith [ht.1]⟩)
          (by rw [neg_zero]; exact hv0) (-s) ⟨by linarith, by linarith [hs.1]⟩
        simpa only [neg_neg] using this
    have hχs : ∀ s ∈ Ioo (-T) T, χ (z s) = 1 := by
      intro s hs
      have e1 : χ₁ (z s).1 = 1 :=
        χ₁.one_of_mem_closedBall (by rw [h1]; exact ball_subset_closedBall hu)
      have e2 : χ₂ (z s).2.1 = 1 := by
        refine χ₂.one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        exact (hsT s (Ioo_subset_Icc_self hs)).trans (le_add_of_nonneg_right zero_le_one)
      have e3 : χ₃ (z s).2.2 = 1 := by
        refine χ₃.one_of_mem_closedBall ?_
        rw [mem_closedBall_zero_iff]
        exact (hWR s hs).le
      simp only [hχ, e1, e2, e3, mul_one]
    intro s hs
    refine ⟨h1 s, ?_, hχs s hs⟩
    have h0T : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_neg_of_pos hT, hT⟩
    refine isOpen_Ioo.eqOn_of_deriv_eq (f := fun s => (z s).2.1) (g := id)
      isPreconnected_Ioo (fun t _ => (hsd t).differentiableAt.differentiableWithinAt)
      differentiable_id.differentiableOn (fun t ht => ?_) h0T (by simp [hz0]) hs
    rw [(hsd t).deriv, hχs t ht, deriv_id]
  refine ⟨W, ball u₀ 1, ball_mem_nhds _ one_pos, ?_, fun u _ => ?_, fun u hu s hs => ?_⟩
  · have h : ContDiff ℝ ∞ fun p : P × ℝ => Φ (p.1, 0, .id ℝ F) p.2 :=
      hΦ.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)).prodMk contDiff_snd)
    exact (contDiff_snd.comp (contDiff_snd.comp h)).contDiffOn
  · simp only [hW, hΦ0]
  · obtain ⟨h1, h2, h3⟩ := hkey u hu s hs
    have h : (Z (Φ (u, 0, .id ℝ F) s)).2.2 = A (u, s) ∘L W (u, s) := by
      simp only [hZ, h3, one_smul, h1, h2, hW]
    have h' := ((ContinuousLinearMap.snd ℝ ℝ (F →L[ℝ] F)).comp
      (ContinuousLinearMap.snd ℝ P _)).hasFDerivAt.comp_hasDerivAt s (hΦd (u, 0, .id ℝ F) s)
    change HasDerivAt (fun s => W (u, s)) (Z (Φ (u, 0, .id ℝ F) s)).2.2 s at h'
    rwa [h] at h'

theorem exists_linear_solution {A : P × ℝ → F →L[ℝ] F} (hA : ContDiff ℝ ∞ A) :
    ∃ W : P × ℝ → F →L[ℝ] F, ContDiff ℝ ∞ W ∧ (∀ u, W (u, 0) = .id ℝ F) ∧
      ∀ u s, HasDerivAt (fun s => W (u, s)) (A (u, s) ∘L W (u, s)) s := by
  have hex : ∀ u : P, ∃ α : ℝ → F →L[ℝ] F, α 0 = .id ℝ F ∧
      ∀ s, HasDerivAt α (A (u, s) ∘L α s) s := by
    intro u
    have h : ∀ n : ℕ, ∃ α : ℝ → F →L[ℝ] F, α 0 = .id ℝ F ∧
        ∀ s ∈ Ioo (-(n + 1 : ℝ)) (n + 1), HasDerivAt α (A (u, s) ∘L α s) s := by
      intro n
      obtain ⟨W, U, hU, -, h0, hd⟩ := exists_local_linear_solution hA u
        (show (0 : ℝ) < n + 1 by positivity)
      exact ⟨fun s => W (u, s), h0 u (mem_of_mem_nhds hU), hd u (mem_of_mem_nhds hU)⟩
    choose α h0 hd using h
    have hagree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Ioo (-(m + 1 : ℝ)) (m + 1)) := by
      intro m n hmn t ht
      have hpos : (0 : ℝ) < m + 1 := by positivity
      have hsub : Ioo (-(m + 1 : ℝ)) (m + 1) ⊆ Ioo (-(n + 1 : ℝ)) (n + 1) := by
        have : (m : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
        exact Ioo_subset_Ioo (neg_le_neg this) this
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(m + 1 : ℝ)) (b := m + 1)).exists_bound_of_continuousOn
        (f := fun s => A (u, s)) (hA.continuous.comp (by fun_prop)).continuousOn
      have hlip : ∀ s ∈ Ioo (-(m + 1 : ℝ)) (m + 1),
          LipschitzOnWith M.toNNReal (fun B : F →L[ℝ] F => A (u, s) ∘L B) univ := by
        intro s hs
        refine (LipschitzWith.of_dist_le_mul fun B C => ?_).lipschitzOnWith
        rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (hM s (Ioo_subset_Icc_self hs)).trans (Real.le_coe_toNNReal M)
      exact ODE_solution_unique_of_mem_Ioo (v := fun s B => A (u, s) ∘L B) (s := fun _ => univ)
        (K := M.toNNReal) (t₀ := 0) hlip ⟨neg_neg_of_pos hpos, hpos⟩
        (fun s hs => ⟨hd m s hs, mem_univ _⟩) (fun s hs => ⟨hd n s (hsub hs), mem_univ _⟩)
        ((h0 m).trans (h0 n).symm) ht
    set N : ℝ → ℕ := fun s => ⌈|s|⌉₊ with hN
    have hmem : ∀ (s : ℝ) (n : ℕ), N s ≤ n → s ∈ Ioo (-(n + 1 : ℝ)) (n + 1) := by
      intro s n hn
      have h1 : |s| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      exact abs_lt.mp (lt_of_le_of_lt h1 (lt_add_one _))
    have hβ : ∀ (n : ℕ) (s : ℝ), s ∈ Ioo (-(n + 1 : ℝ)) (n + 1) → α (N s) s = α n s := by
      intro n s hs
      rcases le_total (N s) n with h | h
      · exact hagree _ _ h (hmem s _ le_rfl)
      · exact (hagree _ _ h hs).symm
    refine ⟨fun s => α (N s) s, ?_, fun s => ?_⟩
    · change α (N 0) 0 = _
      exact h0 _
    · have hs := hmem s (N s) le_rfl
      have he : (fun s => α (N s) s) =ᶠ[𝓝 s] α (N s) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact hβ _ _ ht
      rw [he.self_of_nhds]
      exact (hd (N s) s hs).congr_of_eventuallyEq he
  choose α h0 hd using hex
  refine ⟨fun p => α p.1 p.2, contDiff_iff_contDiffAt.mpr ?_, h0, hd⟩
  rintro ⟨u, s⟩
  have hT : 0 < |s| + 1 := by positivity
  obtain ⟨W, U, hU, hW, hW0, hWd⟩ := exists_local_linear_solution hA u hT
  have hs : s ∈ Ioo (-(|s| + 1)) (|s| + 1) := abs_lt.mp (lt_add_one _)
  have hUo : U ×ˢ Ioo (-(|s| + 1)) (|s| + 1) ∈ 𝓝 (u, s) :=
    prod_mem_nhds hU (isOpen_Ioo.mem_nhds hs)
  refine (hW.contDiffAt hUo).congr_of_eventuallyEq ?_
  filter_upwards [hUo] with p hp
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(|s| + 1)) (b := |s| + 1)).exists_bound_of_continuousOn
    (f := fun t => A (p.1, t)) (hA.continuous.comp (by fun_prop)).continuousOn
  have hlip : ∀ t ∈ Ioo (-(|s| + 1)) (|s| + 1),
      LipschitzOnWith M.toNNReal (fun B : F →L[ℝ] F => A (p.1, t) ∘L B) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul fun B C => ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (hM t (Ioo_subset_Icc_self ht)).trans (Real.le_coe_toNNReal M)
  exact ODE_solution_unique_of_mem_Ioo (v := fun t B => A (p.1, t) ∘L B) (s := fun _ => univ)
    (K := M.toNNReal) (t₀ := 0) hlip ⟨neg_neg_of_pos hT, hT⟩
    (fun t _ => ⟨hd p.1 t, mem_univ _⟩) (fun t ht => ⟨hWd p.1 hp.1 t ht, mem_univ _⟩)
    ((h0 p.1).trans (hW0 p.1 hp.1).symm) hp.2

theorem exists_smooth_transport {Q : P → F →L[ℝ] F} (hQ : ContDiff ℝ ∞ Q) :
    ∃ T S : P → F →L[ℝ] F, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ S ∧
      (∀ u, T u ∘L S u = .id ℝ F) ∧ (∀ u, S u ∘L T u = .id ℝ F) ∧ T 0 = .id ℝ F ∧
      ∀ O : Set P, IsOpen O → StarConvex ℝ 0 O → (∀ u ∈ O, Q u ∘L Q u = Q u) →
        ∀ u ∈ O, Q u ∘L T u = T u ∘L Q 0 := by
  set Q' : P × ℝ → F →L[ℝ] F := fun p => fderiv ℝ Q (p.2 • p.1) p.1 with hQ'
  set Qs : P × ℝ → F →L[ℝ] F := fun p => Q (p.2 • p.1) with hQs
  have hQsc : ContDiff ℝ ∞ Qs := hQ.comp (contDiff_snd.smul contDiff_fst)
  have hQ'c : ContDiff ℝ ∞ Q' :=
    ((contDiff_infty_iff_fderiv.mp hQ).2.comp (contDiff_snd.smul contDiff_fst)).clm_apply
      contDiff_fst
  set A : P × ℝ → F →L[ℝ] F := fun p => Q' p ∘L Qs p - Qs p ∘L Q' p with hA
  have hAc : ContDiff ℝ ∞ A := (hQ'c.clm_comp hQsc).sub (hQsc.clm_comp hQ'c)
  obtain ⟨W, hW, hW0, hWd⟩ := exists_linear_solution hAc
  have hBc : ContDiff ℝ ∞ fun p : P × ℝ => -((ContinuousLinearMap.compL ℝ F F F).flip (A p)) :=
    ((ContinuousLinearMap.compL ℝ F F F).flip.contDiff.comp hAc).neg
  have hex : ∃ V : P × ℝ → F →L[ℝ] F, ContDiff ℝ ∞ V ∧ (∀ u, V (u, 0) = .id ℝ F) ∧
      ∀ u s, HasDerivAt (fun s => V (u, s)) (-(V (u, s) ∘L A (u, s))) s := by
    obtain ⟨Z, hZ, hZ0, hZd⟩ := exists_linear_solution hBc
    refine ⟨fun p => Z p (.id ℝ F), hZ.clm_apply contDiff_const, fun u => ?_, fun u s => ?_⟩
    · simp only [hZ0, ContinuousLinearMap.id_apply]
    · exact (ContinuousLinearMap.apply ℝ (F →L[ℝ] F)
        (.id ℝ F)).hasFDerivAt.comp_hasDerivAt s (hZd u s)
  obtain ⟨V, hV, hV0, hVd⟩ := hex
  have hVW : ∀ u s, V (u, s) ∘L W (u, s) = .id ℝ F := by
    intro u s
    have hd : ∀ t, HasDerivAt (fun t => V (u, t) ∘L W (u, t)) 0 t := by
      intro t
      refine ((hVd u t).clm_comp (hWd u t)).congr_deriv ?_
      rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, neg_add_cancel]
    rw [is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0,
      hV0, hW0, ContinuousLinearMap.id_comp]
  refine ⟨fun u => W (u, 1), fun u => V (u, 1),
    hW.comp (contDiff_id.prodMk contDiff_const), hV.comp (contDiff_id.prodMk contDiff_const),
    fun u => ?_, fun u => hVW u 1, ?_, ?_⟩
  · have hinj : Injective (W (u, 1)) := by
      intro x y h
      have := congrArg (V (u, 1)) h
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hVW,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at this
    have hsurj : Surjective (W (u, 1)) :=
      LinearMap.surjective_of_injective (f := (W (u, 1) : F →ₗ[ℝ] F)) hinj
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := hsurj x
    have h : V (u, 1) (W (u, 1) y) = y := by
      rw [← ContinuousLinearMap.comp_apply, hVW, ContinuousLinearMap.id_apply]
    change W (u, 1) (V (u, 1) (W (u, 1) y)) = W (u, 1) y
    rw [h]
  · have hA0 : ∀ s, A (0, s) = 0 := by
      intro s
      simp only [hA, hQ', map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
        sub_self]
    have hd : ∀ t, HasDerivAt (fun t => W ((0 : P), t)) 0 t := by
      intro t
      refine (hWd 0 t).congr_deriv ?_
      rw [hA0, ContinuousLinearMap.zero_comp]
    change W (0, 1) = _
    rw [is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0,
      hW0]
  · intro O hO hstar hidem u hu
    obtain ⟨J, hJ, hJo, hJc, h0J, h1J⟩ : ∃ J : Set ℝ, (∀ s ∈ J, s • u ∈ O) ∧ IsOpen J ∧
        IsPreconnected J ∧ (0 : ℝ) ∈ J ∧ (1 : ℝ) ∈ J := by
      have hseg : ∀ s ∈ Icc (0 : ℝ) 1, s • u ∈ O := by
        intro s hs
        have := hstar hu (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
        rwa [smul_zero, zero_add] at this
      have hopen : IsOpen ((fun s : ℝ => s • u) ⁻¹' O) := hO.preimage (by fun_prop)
      obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hopen hseg
      refine ⟨Ioo (-δ) (1 + δ), fun s hs => hsub ?_, isOpen_Ioo, isPreconnected_Ioo,
        ⟨neg_neg_of_pos hδ, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rw [mem_thickening_iff]
      rcases lt_trichotomy s 0 with h | h | h
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_neg h]
        linarith [hs.1]
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h, dist_self]; exact hδ⟩
      rcases le_or_gt s 1 with h1 | h1
      · exact ⟨s, ⟨h.le, h1⟩, by rw [dist_self]; exact hδ⟩
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]
        linarith [hs.2]
    have hQsd : ∀ s, HasDerivAt (fun s => Qs (u, s)) (Q' (u, s)) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => s • u) u s := by
        simpa only [one_smul, id_eq] using (hasDerivAt_id s).smul_const u
      exact ((hQ.differentiable (by simp)) (s • u)).hasFDerivAt.comp_hasDerivAt s h1
    have hid : ∀ s ∈ J, Qs (u, s) ∘L Qs (u, s) = Qs (u, s) := fun s hs => hidem _ (hJ s hs)
    have hd1 : ∀ s ∈ J, Q' (u, s) ∘L Qs (u, s) + Qs (u, s) ∘L Q' (u, s) = Q' (u, s) := by
      intro s hs
      have h1 := (hQsd s).clm_comp (hQsd s)
      have h2 : HasDerivAt (fun s => Qs (u, s) ∘L Qs (u, s)) (Q' (u, s)) s := by
        refine (hQsd s).congr_of_eventuallyEq ?_
        filter_upwards [hJo.mem_nhds hs] with t ht
        exact hid t ht
      exact h1.unique h2
    have hsand : ∀ s ∈ J, Qs (u, s) ∘L Q' (u, s) ∘L Qs (u, s) = 0 := by
      intro s hs
      have h := congrArg (fun B => Qs (u, s) ∘L B) (hd1 s hs)
      simp only [ContinuousLinearMap.comp_add] at h
      rw [← ContinuousLinearMap.comp_assoc (Qs (u, s)) (Qs (u, s)), hid s hs] at h
      exact add_eq_right.mp h
    have hcomm : ∀ s ∈ J, Q' (u, s) + Qs (u, s) ∘L A (u, s) = A (u, s) ∘L Qs (u, s) := by
      intro s hs
      have e1 : Qs (u, s) ∘L A (u, s) = -(Qs (u, s) ∘L Q' (u, s)) := by
        simp only [hA, ContinuousLinearMap.comp_sub]
        rw [hsand s hs, ← ContinuousLinearMap.comp_assoc (Qs (u, s)) (Qs (u, s)), hid s hs,
          zero_sub]
      have e2 : A (u, s) ∘L Qs (u, s) = Q' (u, s) ∘L Qs (u, s) := by
        simp only [hA, ContinuousLinearMap.sub_comp]
        rw [ContinuousLinearMap.comp_assoc, hid s hs, ContinuousLinearMap.comp_assoc, hsand s hs,
          sub_zero]
      rw [e1, e2, ← sub_eq_add_neg, sub_eq_iff_eq_add]
      exact (hd1 s hs).symm
    have hmain : EqOn (fun s => V (u, s) ∘L Qs (u, s) ∘L W (u, s)) (fun _ => Q 0) J := by
      have hd : ∀ s ∈ J, HasDerivAt (fun s => V (u, s) ∘L Qs (u, s) ∘L W (u, s)) 0 s := by
        intro s hs
        refine ((hVd u s).clm_comp ((hQsd s).clm_comp (hWd u s))).congr_deriv ?_
        have h : Q' (u, s) ∘L W (u, s) + Qs (u, s) ∘L (A (u, s) ∘L W (u, s)) =
            A (u, s) ∘L (Qs (u, s) ∘L W (u, s)) := by
          rw [← ContinuousLinearMap.comp_assoc (Qs (u, s)), ← ContinuousLinearMap.add_comp,
            hcomm s hs, ContinuousLinearMap.comp_assoc]
        rw [h, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc (V (u, s)),
          neg_add_cancel]
      intro s hs
      have := hJo.is_const_of_deriv_eq_zero hJc
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hd t ht).deriv) hs h0J
      refine this.trans ?_
      simp only [hV0, hW0, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, hQs, zero_smul]
    have h := hmain h1J
    have hinv : W (u, 1) ∘L V (u, 1) = .id ℝ F := by
      have hinj : Injective (W (u, 1)) := by
        intro x y e
        have := congrArg (V (u, 1)) e
        rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hVW,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at this
      have hsurj : Surjective (W (u, 1)) :=
        LinearMap.surjective_of_injective (f := (W (u, 1) : F →ₗ[ℝ] F)) hinj
      refine ContinuousLinearMap.ext fun x => ?_
      obtain ⟨y, rfl⟩ := hsurj x
      have h : V (u, 1) (W (u, 1) y) = y := by
        rw [← ContinuousLinearMap.comp_apply, hVW, ContinuousLinearMap.id_apply]
      change W (u, 1) (V (u, 1) (W (u, 1) y)) = W (u, 1) y
      rw [h]
    have h' := congrArg (fun B => W (u, 1) ∘L B) h
    simp only [hQs, one_smul] at h'
    rw [← ContinuousLinearMap.comp_assoc, hinv, ContinuousLinearMap.id_comp] at h'
    exact h'

end Novikov.SmoothCobordism.Whitney
