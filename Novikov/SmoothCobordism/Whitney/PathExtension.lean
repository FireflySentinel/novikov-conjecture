module

public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Novikov.PositiveDeterminantPath
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Novikov.SmoothCobordism.Whitney.ArcTube

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
theorem exists_smooth_path_with_germs {U : Set F} (hU : IsOpen U) {a b : ℝ → F}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (haU : ∀ᶠ x in 𝓝 (-1), a x ∈ U)
    (hbU : ∀ᶠ x in 𝓝 1, b x ∈ U) (hab : JoinedIn U (a (-1)) (b 1)) :
    ∃ c : ℝ → F, ContDiff ℝ ∞ c ∧ c =ᶠ[𝓝 (-1)] a ∧ c =ᶠ[𝓝 1] b ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, c x ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (show ∀ᶠ t in 𝓝 (0 : ℝ), a (-1 + t) ∈ U ∧ b (1 + t) ∈ U from by
      have h1 : Tendsto (fun t : ℝ => -1 + t) (𝓝 0) (𝓝 (-1)) := by
        have h : Continuous fun t : ℝ => -1 + t := by fun_prop
        exact h.tendsto' 0 (-1) (by norm_num)
      have h2 : Tendsto (fun t : ℝ => 1 + t) (𝓝 0) (𝓝 1) := by
        have h : Continuous fun t : ℝ => 1 + t := by fun_prop
        exact h.tendsto' 0 1 (by norm_num)
      exact (h1.eventually haU).and (h2.eventually hbU))
  set d : ℝ := min (ε / 2) (1 / 4) with hd
  have hd0 : 0 < d := lt_min (half_pos hε) (by norm_num)
  have hd1 : d ≤ 1 / 4 := min_le_right _ _
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hmem : ∀ t : ℝ, |t| ≤ d → a (-1 + t) ∈ U ∧ b (1 + t) ∈ U := fun t ht =>
    hball t (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact ht.trans_lt hdε)
  obtain ⟨γ, hγ⟩ := hab
  set γ' : ℝ → F := fun s => γ (projIcc (0 : ℝ) 1 zero_le_one s) with hγ'
  have hγ'c : Continuous γ' := γ.continuous.comp continuous_projIcc
  have hγ'U : ∀ s, γ' s ∈ U := fun s => hγ _
  have hγ'0 : ∀ s ≤ 0, γ' s = a (-1) := by
    intro s hs
    simp only [hγ', projIcc_of_le_left zero_le_one hs]
    exact γ.source
  have hγ'1 : ∀ s, 1 ≤ s → γ' s = b 1 := by
    intro s hs
    simp only [hγ', projIcc_of_right_le zero_le_one hs]
    exact γ.target
  set p : ℝ → F := fun x =>
    if x ≤ -1 + d then a x
    else if x ≤ -1 + 2 * d then a (-1 + d - (x - (-1 + d)))
    else if x ≤ 1 - 2 * d then γ' ((x - (-1 + 2 * d)) / (2 - 4 * d))
    else if x ≤ 1 - d then b (1 - (x - (1 - 2 * d)))
    else b x with hp
  have h2d : (0 : ℝ) < 2 - 4 * d := by linarith
  have hpc : Continuous p := by
    refine Continuous.if_le ha.continuous ?_ continuous_id continuous_const ?_
    swap
    · intro x hx
      change x = -1 + d at hx
      simp only [hx, sub_self, sub_zero, ite_eq_left (show -1 + d ≤ -1 + 2 * d by linarith)]
    refine Continuous.if_le (ha.continuous.comp (by fun_prop)) ?_ continuous_id continuous_const ?_
    swap
    · intro x hx
      change x = -1 + 2 * d at hx
      rw [ite_eq_left (show x ≤ 1 - 2 * d by rw [hx]; linarith), hγ'0 _ (by rw [hx]; simp)]
      exact congrArg a (by rw [hx]; ring)
    refine Continuous.if_le (hγ'c.comp (by fun_prop)) ?_ continuous_id continuous_const ?_
    swap
    · intro x hx
      change x = 1 - 2 * d at hx
      rw [ite_eq_left (show x ≤ 1 - d by rw [hx]; linarith), hγ'1 _ (by
        rw [hx, one_le_div h2d]
        linarith)]
      exact congrArg b (by rw [hx]; ring)
    refine Continuous.if_le (hb.continuous.comp (by fun_prop)) hb.continuous continuous_id
      continuous_const ?_
    intro x hx
    change x = 1 - d at hx
    exact congrArg b (by rw [hx]; ring)
  have hpU : ∀ x ∈ Icc (-1 : ℝ) 1, p x ∈ U := by
    intro x hx
    simp only [hp]
    split_ifs with h1 h2 h3 h4
    · have h := (hmem (x - (-1)) (by
        rw [abs_le]
        exact ⟨by linarith [hx.1], by linarith⟩)).1
      rwa [show -1 + (x - (-1)) = x by ring] at h
    · have h := (hmem (d - (x - (-1 + d))) (by
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩)).1
      rwa [show -1 + (d - (x - (-1 + d))) = -1 + d - (x - (-1 + d)) by ring] at h
    · exact hγ'U _
    · have h := (hmem (-(x - (1 - 2 * d))) (by
        rw [abs_neg, abs_le]
        exact ⟨by linarith, by linarith⟩)).2
      rwa [show 1 + -(x - (1 - 2 * d)) = 1 - (x - (1 - 2 * d)) by ring] at h
    · have h := (hmem (x - 1) (by
        rw [abs_le]
        exact ⟨by linarith, by linarith [hx.2]⟩)).2
      rwa [show 1 + (x - 1) = x by ring] at h
  have hK : IsCompact (p '' Icc (-1) 1) := isCompact_Icc.image hpc
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU (image_subset_iff.mpr hpU)
  set S : Set ℝ := closedBall (-1) (d / 2) ∪ closedBall 1 (d / 2) with hS
  have hSc : IsClosed S := isClosed_closedBall.union isClosed_closedBall
  set W : Set ℝ := Iio (-1 + d) ∪ Ioi (1 - d) with hW
  have hWS : W ∈ 𝓝ˢ S := by
    refine (isOpen_Iio.union isOpen_Ioi).mem_nhdsSet.mpr ?_
    rintro x (hx | hx)
    · rw [mem_closedBall, Real.dist_eq, abs_le] at hx
      exact Or.inl (show x < -1 + d by linarith [hx.2])
    · rw [mem_closedBall, Real.dist_eq, abs_le] at hx
      exact Or.inr (show 1 - d < x by linarith [hx.1])
  have hpW : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ p W := by
    rintro x (hx | hx)
    · change x < -1 + d at hx
      refine (ha.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [Iio_mem_nhds hx] with y hy
      change y < -1 + d at hy
      simp only [hp, ite_eq_left hy.le]
    · change 1 - d < x at hx
      refine (hb.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [Ioi_mem_nhds hx] with y hy
      change 1 - d < y at hy
      have h1 : ¬y ≤ -1 + d := not_le.mpr (by linarith)
      have h2 : ¬y ≤ -1 + 2 * d := not_le.mpr (by linarith)
      have h3 : ¬y ≤ 1 - 2 * d := not_le.mpr (by linarith)
      have h4 : ¬y ≤ 1 - d := not_le.mpr hy
      simp only [hp, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  obtain ⟨g, hgd, hge, -⟩ := hpc.exists_contMDiff_approx_and_eqOn (I := 𝓘(ℝ, ℝ)) (n := ⊤)
    (ε := fun _ => r) continuous_const (fun _ => hr) hSc hWS hpW
  have hpa : p =ᶠ[𝓝 (-1)] a := by
    filter_upwards [Iio_mem_nhds (show (-1 : ℝ) < -1 + d by linarith)] with y hy
    change y < -1 + d at hy
    simp only [hp, ite_eq_left hy.le]
  have hpb : p =ᶠ[𝓝 1] b := by
    filter_upwards [Ioi_mem_nhds (show 1 - d < (1 : ℝ) by linarith)] with y hy
    change 1 - d < y at hy
    have h1 : ¬y ≤ -1 + d := not_le.mpr (by linarith)
    have h2 : ¬y ≤ -1 + 2 * d := not_le.mpr (by linarith)
    have h3 : ¬y ≤ 1 - 2 * d := not_le.mpr (by linarith)
    have h4 : ¬y ≤ 1 - d := not_le.mpr hy
    simp only [hp, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
  have hgS : ∀ c : ℝ, closedBall c (d / 2) ⊆ S → g =ᶠ[𝓝 c] p := by
    intro c hc
    filter_upwards [closedBall_mem_nhds c (half_pos hd0)] with y hy
    exact hge (hc hy)
  refine ⟨g, g.contMDiff.contDiff, (hgS (-1) subset_union_left).trans hpa,
    (hgS 1 subset_union_right).trans hpb, fun x hx => hrU ?_⟩
  rw [mem_thickening_iff]
  exact ⟨p x, mem_image_of_mem _ hx, hgd x⟩

theorem exists_nonvanishing_path [Nontrivial F] (h2 : 2 ≤ finrank ℝ F) {a b : ℝ → F}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ha0 : a (-1) ≠ 0) (hb0 : b 1 ≠ 0) :
    ∃ c : ℝ → F, ContDiff ℝ ∞ c ∧ c =ᶠ[𝓝 (-1)] a ∧ c =ᶠ[𝓝 1] b ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, c x ≠ 0 := by
  have hrank : 1 < Module.rank ℝ F := by
    rw [← finrank_eq_rank]
    exact_mod_cast h2
  have hpc : IsPathConnected ({(0 : F)}ᶜ : Set F) := isPathConnected_compl_singleton_of_one_lt_rank
    hrank 0
  exact exists_smooth_path_with_germs (U := {(0 : F)}ᶜ) isOpen_compl_singleton ha hb
    (ha.continuous.continuousAt.eventually_ne ha0) (hb.continuous.continuousAt.eventually_ne hb0)
    (hpc.joinedIn _ ha0 _ hb0)

theorem exists_invertible_path {k : ℕ} {a b : ℝ → EuclideanSpace ℝ (Fin k) →L[ℝ]
      EuclideanSpace ℝ (Fin k)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hab : 0 < (a (-1)).det * (b 1).det) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k), ContDiff ℝ ∞ c ∧
      c =ᶠ[𝓝 (-1)] a ∧ c =ᶠ[𝓝 1] b ∧ ∀ x ∈ Icc (-1 : ℝ) 1, (c x).det ≠ 0 := by
  set bs := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis with hbs
  set Φ : (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) ≃L[ℝ]
      (Fin k → Fin k → ℝ) :=
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k))
      (F' := EuclideanSpace ℝ (Fin k))).symm.trans
      (LinearMap.toMatrix bs bs)).toContinuousLinearEquiv with hΦ
  have hdet : ∀ T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
      Matrix.det (Matrix.of (Φ T)) = T.det := fun T =>
    LinearMap.det_toMatrix bs (T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
  have hdetc : Continuous fun m : Fin k → Fin k → ℝ => Matrix.det (Matrix.of m) :=
    Continuous.matrix_det (A := fun m : Fin k → Fin k → ℝ => Matrix.of m) continuous_id
  set U : Set (Fin k → Fin k → ℝ) := {m | 0 < (a (-1)).det * Matrix.det (Matrix.of m)} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_const.mul hdetc)
  set A : ℝ → Fin k → Fin k → ℝ := fun x => Φ (a x) with hA
  set B : ℝ → Fin k → Fin k → ℝ := fun x => Φ (b x) with hB
  have hAc : ContDiff ℝ ∞ A := Φ.contDiff.comp ha
  have hBc : ContDiff ℝ ∞ B := Φ.contDiff.comp hb
  have ha0 : (a (-1)).det ≠ 0 := fun h => by
    rw [h, zero_mul] at hab
    exact lt_irrefl _ hab
  have hjoin : JoinedIn U (A (-1)) (B 1) := by
    set M₀ : Matrix (Fin k) (Fin k) ℝ := Matrix.of (A (-1)) with hM₀
    set M₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.of (B 1) with hM₁
    have hM₀d : M₀.det = (a (-1)).det := hdet _
    have hM₁d : M₁.det = (b 1).det := hdet _
    have hM₀u : IsUnit M₀.det := isUnit_iff_ne_zero.mpr (hM₀d ▸ ha0)
    set R : Matrix (Fin k) (Fin k) ℝ := M₀⁻¹ * M₁ with hR
    have hRdet : 0 < R.det := by
      rw [hR, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hM₀d, hM₁d]
      have h1 : 0 < (a (-1)).det⁻¹ * (b 1).det := by
        have h2 : (a (-1)).det⁻¹ * (b 1).det =
            ((a (-1)).det * (b 1).det) * ((a (-1)).det⁻¹) ^ 2 := by
          field_simp
        rw [h2]
        exact mul_pos hab (pow_two_pos_of_ne_zero (inv_ne_zero ha0))
      exact h1
    obtain ⟨γ, hγ⟩ := Novikov.joinedIn_one_of_det_pos R hRdet
    have hpos : ∀ t, 0 < (γ t).det := by
      intro t
      by_contra h
      have hc : Continuous fun t => (γ t).det := Continuous.matrix_det γ.continuous
      have h0 : (γ 0).det = 1 := by rw [γ.source, Matrix.det_one]
      have h' : (γ t).det < 0 := lt_of_le_of_ne (le_of_not_gt h) (hγ t)
      have hm : (0 : ℝ) ∈ Icc ((γ t).det) ((γ 0).det) := by
        rw [h0]
        exact ⟨h'.le, zero_le_one⟩
      obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hc hm
      exact hγ s hs
    refine ⟨⟨⟨fun t => Matrix.of.symm (M₀ * γ t), ?_⟩, ?_, ?_⟩, fun t => ?_⟩
    · exact continuous_const.matrix_mul γ.continuous
    · change Matrix.of.symm (M₀ * γ 0) = A (-1)
      rw [γ.source, mul_one]
      rfl
    · change Matrix.of.symm (M₀ * γ 1) = B 1
      rw [γ.target, hR, Matrix.mul_nonsing_inv_cancel_left _ _ hM₀u]
      rfl
    · change 0 < (a (-1)).det * (M₀ * γ t).det
      rw [Matrix.det_mul, hM₀d, ← mul_assoc]
      exact mul_pos (mul_self_pos.mpr ha0) (hpos t)
  obtain ⟨c, hc, hca, hcb, hcU⟩ := exists_smooth_path_with_germs hUo hAc hBc
    (by
      have h : ∀ᶠ x in 𝓝 (-1), A x ∈ U := by
        refine hAc.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds ?_)
        change 0 < (a (-1)).det * Matrix.det (Matrix.of (Φ (a (-1))))
        rw [hdet]
        exact mul_self_pos.mpr ha0
      exact h)
    (by
      have h : ∀ᶠ x in 𝓝 1, B x ∈ U := by
        refine hBc.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds ?_)
        change 0 < (a (-1)).det * Matrix.det (Matrix.of (Φ (b 1)))
        rw [hdet]
        exact hab
      exact h) hjoin
  refine ⟨fun x => Φ.symm (c x), Φ.symm.contDiff.comp hc,
    ?_, ?_, fun x hx h => ?_⟩
  · filter_upwards [hca] with y hy
    rw [hy]
    exact Φ.symm_apply_apply _
  · filter_upwards [hcb] with y hy
    rw [hy]
    exact Φ.symm_apply_apply _
  · have h1 : 0 < (a (-1)).det * Matrix.det (Matrix.of (c x)) := hcU x hx
    have h2 := hdet (Φ.symm (c x))
    rw [Φ.apply_symm_apply] at h2
    rw [h2, h, mul_zero] at h1
    exact lt_irrefl _ h1

theorem exists_injective_perturbation {r s : ℕ} (hs : 2 ≤ s)
    {E : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))}
    (hE : ContDiff ℝ ∞ E) {μ : ℝ × ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ) {K : Set (ℝ × ℝ)}
    (hEi : ∀ u ∈ K, μ u = 0 → Injective (E u)) :
    ∃ W : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)),
      ∀ u ∈ K, Injective (E u + μ u • W) := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · subst hr0
    exact ⟨0, fun _ _ => injective_of_subsingleton _⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr0⟩⟩
  set b := fun l : Fin r => (EuclideanSpace.single l (1 : ℝ) : EuclideanSpace ℝ (Fin r)) with hb
  set G : Fin r → (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))) →
      EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) := fun l p =>
    p.2.2 - (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight
      ((μ p.1)⁻¹ • (E p.1 p.2.1) + p.2.2 p.2.1) with hG
  set D : Fin r → Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)))) := fun l =>
    {p | μ p.1 ≠ 0} with hD
  set Pl : Fin r → Submodule ℝ ((ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)))) := fun l =>
    LinearMap.ker (((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).toLinearMap.comp
        ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ (ℝ × ℝ) _))).prod
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (r + s))) (b l)).toLinearMap.comp
        ((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin r)) _).comp (LinearMap.snd ℝ (ℝ × ℝ) _))))
    with hPl
  set c : Fin r → (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))) := fun l => (0, b l, 0)
    with hc
  set J : (l : Fin r) → EuclideanSpace ℝ (Fin (finrank ℝ (Pl l))) →L[ℝ]
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
        (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))) := fun l =>
    LinearMap.toContinuousLinearMap ((Pl l).subtype.comp
      (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin (finrank ℝ (Pl l)))) (Pl l)
        (by rw [finrank_euclideanSpace_fin])).toLinearMap) with hJ
  set H : (l : Fin r) → EuclideanSpace ℝ (Fin (finrank ℝ (Pl l))) →
      EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) :=
    fun l q => G l (c l + J l q) with hH
  have hdimP : ∀ l, finrank ℝ (Pl l) <
      finrank ℝ (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))) := by
    intro l
    have hhom : finrank ℝ (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))) =
        r * (r + s) := by
      rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin r))
        (F' := EuclideanSpace ℝ (Fin (r + s)))).finrank_eq, finrank_linearMap,
        finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    have hsurj : Surjective (((EuclideanSpace.proj l :
          EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).toLinearMap.comp
        ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin r))
          (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)))).comp
          (LinearMap.snd ℝ (ℝ × ℝ) _))).prod
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (r + s))) (b l)).toLinearMap.comp
          ((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin r)) _).comp (LinearMap.snd ℝ (ℝ × ℝ) _)))) := by
      rintro ⟨t, y⟩
      refine ⟨(0, t • b l, (EuclideanSpace.proj l :
        EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight y), Prod.ext ?_ ?_⟩
      · change (t • b l) l = t
        simp [hb]
      · change ((b l) l) • y = y
        simp [hb]
    have h := LinearMap.finrank_range_add_finrank_ker (((EuclideanSpace.proj l :
          EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).toLinearMap.comp
        ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin r))
          (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)))).comp
          (LinearMap.snd ℝ (ℝ × ℝ) _))).prod
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (r + s))) (b l)).toLinearMap.comp
          ((LinearMap.snd ℝ (EuclideanSpace ℝ (Fin r)) _).comp (LinearMap.snd ℝ (ℝ × ℝ) _))))
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_prod, finrank_self,
      finrank_euclideanSpace_fin] at h
    rw [finrank_prod, finrank_prod, finrank_prod, finrank_self, finrank_euclideanSpace_fin,
      hhom] at h
    change finrank ℝ (LinearMap.ker _) < _
    rw [hhom]
    omega
  have hnull : Dense (⋃ l, H l '' ((fun q => c l + J l q) ⁻¹' D l))ᶜ := by
    have hq : ∀ l, ContDiff ℝ 1 fun q => c l + J l q := fun l => contDiff_const.add (J l).contDiff
    have hsmooth : ∀ l, ContDiffOn ℝ 1 (H l) ((fun q => c l + J l q) ⁻¹' D l) := by
      intro l
      have hG1 : ContDiffOn ℝ 1 (G l) (D l) := by
        have hμ1 : ContDiff ℝ 1 μ := hμ.of_le (by exact_mod_cast le_top)
        have hE1 : ContDiff ℝ 1 E := hE.of_le (by exact_mod_cast le_top)
        have h1 : ContDiffOn ℝ 1 (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
            (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))) =>
            (μ p.1)⁻¹ • (E p.1 p.2.1) + p.2.2 p.2.1) (D l) := by
          refine ContDiffOn.add (ContDiffOn.smul ((hμ1.comp contDiff_fst).contDiffOn.inv
            fun p hp => hp) ?_) ?_
          · exact ((hE1.comp contDiff_fst).clm_apply (contDiff_fst.comp contDiff_snd)).contDiffOn
          · exact ((contDiff_snd.comp contDiff_snd).clm_apply
              (contDiff_fst.comp contDiff_snd)).contDiffOn
        exact (contDiff_snd.comp contDiff_snd).contDiffOn.sub (contDiffOn_const.smulRight h1)
      exact hG1.comp (hq l).contDiffOn fun q hq => hq
    have h : ∀ l, dimH (H l '' ((fun q => c l + J l q) ⁻¹' D l)) <
        finrank ℝ (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))) := by
      intro l
      have hDo : IsOpen ((fun q => c l + J l q) ⁻¹' D l) :=
        (isOpen_ne.preimage (hμ.continuous.comp continuous_fst)).preimage (hq l).continuous
      have h1 : dimH (H l '' ((fun q => c l + J l q) ⁻¹' D l)) ≤
          dimH ((fun q => c l + J l q) ⁻¹' D l) := by
        refine dimH_image_le_of_locally_lipschitzOn fun q hq => ?_
        obtain ⟨K', t, ht, hL⟩ := ((hsmooth l).contDiffAt (hDo.mem_nhds hq)).exists_lipschitzOnWith
        exact ⟨K', t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
      refine h1.trans_lt ((dimH_mono (subset_univ _)).trans_lt ?_)
      rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
      exact_mod_cast hdimP l
    refine dense_compl_of_dimH_lt_finrank ?_
    rw [dimH_iUnion]
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => dimH (H l '' ((fun q => c l + J l q) ⁻¹' D l))
    exact lt_of_le_of_lt (iSup_le hl) (h l)
  obtain ⟨W, hW⟩ := hnull.nonempty
  refine ⟨W, fun u hu => (injective_iff_map_eq_zero _).mpr fun v hv => ?_⟩
  by_contra hv0
  by_cases hμu : μ u = 0
  · have h : E u v + μ u • W v = 0 := hv
    rw [hμu, zero_smul, add_zero] at h
    exact hv0 (hEi u hu hμu (h.trans (map_zero _).symm))
  obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (PiLp.ext h)
  set v' : EuclideanSpace ℝ (Fin r) := (v l)⁻¹ • v with hv'
  have hv'l : v' l = 1 := by
    change (v l)⁻¹ * v l = 1
    exact inv_mul_cancel₀ hl
  have hzero : E u v' + μ u • W v' = 0 := by
    have h : (E u + μ u • W) v' = 0 := by rw [hv', map_smul, hv, smul_zero]
    exact h
  set W' : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)) :=
    W - (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight (W (b l)) with hW'
  set q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
      (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s))) := (u, v' - b l, W') with hq
  have hbl : (b l) l = 1 := by simp [hb]
  have hW'b : W' (b l) = 0 := by
    change W (b l) - (b l) l • W (b l) = 0
    rw [hbl, one_smul, sub_self]
  have hqP : q ∈ Pl l := by
    refine Prod.ext ?_ hW'b
    change (v' - b l) l = 0
    change v' l - (b l) l = 0
    rw [hv'l, hbl, sub_self]
  have hcq : c l + q = (u, v', W') := by
    refine Prod.ext (zero_add u) (Prod.ext ?_ (zero_add W'))
    exact add_sub_cancel (b l) v'
  set q' : EuclideanSpace ℝ (Fin (finrank ℝ (Pl l))) :=
    (LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin (finrank ℝ (Pl l)))) (Pl l)
      (by rw [finrank_euclideanSpace_fin])).symm ⟨q, hqP⟩ with hq'
  have hJq : J l q' = q := by
    change ((LinearEquiv.ofFinrankEq (EuclideanSpace ℝ (Fin (finrank ℝ (Pl l)))) (Pl l)
      (by rw [finrank_euclideanSpace_fin])) q' : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
        (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin (r + s)))) = q
    rw [hq', LinearEquiv.apply_symm_apply]
  refine hW (mem_iUnion.mpr ⟨l, q', ?_, ?_⟩)
  · change μ (c l + J l q').1 ≠ 0
    rw [hJq, hcq]
    exact hμu
  · change G l (c l + J l q') = W
    rw [hJq, hcq]
    have hW'v : W' v' = W v' - W (b l) := by
      change W v' - v' l • W (b l) = _
      rw [hv'l, one_smul]
    have hsum : (μ u)⁻¹ • E u v' + W' v' = -W (b l) := by
      have h1 : E u v' = -(μ u • W v') := eq_neg_of_add_eq_zero_left hzero
      rw [hW'v, h1, smul_neg, inv_smul_smul₀ hμu]
      abel
    change W' - (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight
      ((μ u)⁻¹ • E u v' + W' v') = W
    rw [hsum, hW']
    refine ContinuousLinearMap.ext fun x => ?_
    change (W x - x l • W (b l)) - x l • -W (b l) = W x
    rw [smul_neg]
    abel

end Novikov.SmoothCobordism.Whitney
