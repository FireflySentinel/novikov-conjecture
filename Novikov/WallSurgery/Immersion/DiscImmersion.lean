module

public import Novikov.WallSurgery.Immersion.DiscImmersionData
public import Novikov.WallSurgery.Immersion.DiscImmersionStep

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {q p n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  [IsManifold (closedModel n) ∞ M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

theorem exists_immersion_disc_relative [T2Space M] (hqp : q + p = n) (hp : 0 < p) {A U : Set 𝔽}
    (hA : IsOpen A) (hRA : discRim q p ⊆ A) (hU : IsOpen U) (hKU : discCore q p ⊆ U) {h : 𝔽 → M}
    (hh : IsImmersionOn n h A) (Φ : FrameFieldOn n (M := M) U)
    (hΦ : EqOn Φ.toFun (derivativeField h) ((A ∩ U) ×ˢ univ)) :
    ∃ (W B : Set 𝔽) (g : 𝔽 → M), IsOpen W ∧ discCore q p ⊆ W ∧ W ⊆ U ∧ IsOpen B ∧
      discRim q p ⊆ B ∧ B ⊆ A ∩ W ∧ IsImmersionOn n g W ∧ EqOn g h B ∧
      FieldsHomotopicRel (U := W) B (derivativeField g) Φ.toFun := by
  classical
  set A₀ : Set 𝔽 := A ∩ U with hA₀
  have hA₀o : IsOpen A₀ := hA.inter hU
  have hrimA : discRim q p ⊆ A₀ := fun x hx =>
    ⟨hRA hx, hKU ⟨sphere_subset_closedBall hx.1, hx.2⟩⟩
  have hhol : Holonomic Φ A₀ := by
    refine holonomic_of_local fun x hx => ⟨h, A₀, hA₀o, hx,
      ⟨hh.contMDiffOn.mono inter_subset_left, fun y hy => hh.injective_mfderiv y hy.1⟩, hΦ⟩
  have hdc : IsCompact (discCore q p) := (isCompact_closedBall _ _).prod isCompact_singleton
  have hrc : IsCompact (discRim q p) := (isCompact_sphere _ _).prod isCompact_singleton
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := hrc.exists_cthickening_subset_open hA₀o hrimA
  obtain ⟨δ, hδ, hδ0, hδ8⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ / 4 ∧ δ ≤ 1 / 8 :=
    ⟨min (δ₀ / 4) (1 / 8), lt_min (by linarith) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hann : ∀ y : 𝔼 q, 1 - 3 * δ ≤ ‖y‖ → ‖y‖ ≤ 1 → ((y, 0) : 𝔽) ∈ A₀ := by
    intro y h1 h2
    have h3 : y ≠ 0 := by
      intro h3
      rw [h3, norm_zero] at h1
      linarith
    have h4 : 0 < ‖y‖ := norm_pos_iff.2 h3
    refine hsub₀ (mem_cthickening_of_dist_le _ ((‖y‖⁻¹ • y, 0) : 𝔽) _ _
      ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h3), rfl⟩ ?_)
    have h5 : y - ‖y‖⁻¹ • y = (‖y‖ - 1) • (‖y‖⁻¹ • y) := by
      rw [sub_smul, one_smul, smul_inv_smul₀ h4.ne']
    rw [dist_prod_same_right, dist_eq_norm, h5, norm_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ h4.ne', mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  obtain ⟨s, V, Pm, hs, hsδ, hPmV, hinitV, hnestV⟩ := exists_discGridCharts hU hKU Φ hδ
  set Kf : Finset (GridFace q) := (finite_gridFace (q := q) hs 1).toFinset with hKf
  have hKfm : ∀ σ, σ ∈ Kf ↔ σ.set s ⊆ closedBall 0 1 := fun σ => by
    rw [hKf, Finite.mem_toFinset]
    rfl
  have hPm : ∀ σ ∈ Kf, range (Pm σ).toFun = V σ := fun σ hσ => hPmV σ ((hKfm σ).1 hσ)
  have hinit : ∀ σ ∈ Kf, ∀ y ∈ σ.set s, fieldBase Φ (y, 0) ∈ V σ := fun σ hσ =>
    hinitV σ ((hKfm σ).1 hσ)
  have hnest : ∀ σ ∈ Kf, ∀ τ ∈ Kf, σ.set s ⊆ τ.set s → σ ≠ τ → V σ ⊆ V τ := fun σ hσ τ hτ =>
    hnestV σ τ ((hKfm σ).1 hσ) ((hKfm τ).1 hτ)
  set cube : (Fin q → ℤ) → Set (𝔼 q) := fun v => (GridFace.mk v Finset.univ).set s with hcube
  set outer : GridFace q → Prop := fun σ =>
    ∃ v, σ.set s ⊆ cube v ∧ ¬cube v ⊆ closedBall 0 (1 - δ) with houter
  set Kin : Finset (GridFace q) := Kf.filter fun σ => ¬outer σ with hKin
  have hown : ∀ σ : GridFace q, σ.set s ⊆ cube σ.corner := by
    intro σ y hy j
    refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_univ j) h⟩
    change y j ∈ Icc (s * σ.corner j) (s * σ.corner j + s)
    by_cases hj : j ∈ σ.free
    · exact (hy j).1 hj
    · rw [(hy j).2 hj]
      exact ⟨le_rfl, le_add_of_nonneg_right hs.le⟩
  have hKinb : ∀ σ ∈ Kin, σ.set s ⊆ closedBall 0 (1 - δ) := by
    intro σ hσ
    refine (hown σ).trans (by_contra fun hc => ?_)
    exact (Finset.mem_filter.1 hσ).2 ⟨_, hown σ, hc⟩
  have houtc : ∀ σ τ : GridFace q, σ.set s ⊆ τ.set s → outer τ → outer σ :=
    fun σ τ h ⟨v, h1, h2⟩ => ⟨v, h.trans h1, h2⟩
  have key : ∀ S : Finset (GridFace q), S ⊆ Kin →
      (∀ τ ∈ S, ∀ ρ ∈ Kin, ρ.set s ⊆ τ.set s → ρ ∈ S) → DiscGridStage Φ s δ Kf outer V S := by
    intro S
    induction S using Finset.induction_on_max_value (f := GridFace.dim) with
    | empty =>
      intro _ _
      refine ⟨Φ, A₀, ∅, hA₀o, inter_subset_right, hhol, fun y hy => ?_, isCompact_empty,
        empty_disjoint _, ⟨FieldDeformation.refl Φ⟩, fun τ hτ _ y hy =>
          hinit τ (Finset.mem_filter.1 hτ).1 y hy⟩
      rcases hy with (hy | hy) | hy
      · exact hann y (by linarith [hy.1]) hy.2
      · obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 hy
        obtain ⟨hσK, v, hσv, hv⟩ := Finset.mem_filter.1 hσ
        obtain ⟨w, hw, hwn⟩ := not_subset.1 hv
        rw [mem_closedBall_zero_iff, not_le] at hwn
        have h1 := GridFace.dist_le hs.le (hσv hyσ) hw
        have h2 := norm_sub_norm_le w y
        rw [← dist_eq_norm, dist_comm] at h2
        exact hann y (by linarith) (mem_closedBall_zero_iff.1 ((hKfm σ).1 hσK hyσ))
      · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, mem_empty_iff_false] at hy
    | insert σ S hσS hmax ih =>
      intro hsub hclos
      exact DiscGridStage.insert_face hqp hp hU hKU hs hδ hKfm houtc hKinb hPm hnest hσS hmax ih
        hsub hclos
  obtain ⟨F, Ac, Kc, hAco, hAcU, hhF, hdn, hKcc, hKcd, ⟨D⟩, -⟩ :=
    key Kin Subset.rfl fun _ _ ρ hρ _ => hρ
  have hcoreA : discCore q p ⊆ Ac := by
    rintro ⟨y, y'⟩ ⟨hy, hy'⟩
    obtain rfl : y' = 0 := hy'
    have hy1 := mem_closedBall_zero_iff.1 hy
    refine hdn y ?_
    rcases le_or_gt (1 - δ / 2) ‖y‖ with h1 | h1
    · exact Or.inl (Or.inl ⟨h1, hy1⟩)
    set v : Fin q → ℤ := fun j => ⌊y j / s⌋ with hv
    have hyv : y ∈ cube v := by
      intro j
      refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_univ j) h⟩
      change y j ∈ Icc (s * v j) (s * v j + s)
      have h2 := (le_div_iff₀ hs).1 (Int.floor_le (y j / s))
      have h3 := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one (y j / s))
      rw [add_mul, one_mul] at h3
      rw [mul_comm]
      exact ⟨h2, h3.le⟩
    have hvK : (GridFace.mk v Finset.univ) ∈ Kf := by
      refine (hKfm _).2 fun w hw => ?_
      have h2 := GridFace.dist_le hs.le hw hyv
      have h3 := norm_sub_norm_le w y
      rw [← dist_eq_norm] at h3
      rw [mem_closedBall_zero_iff]
      linarith
    by_cases ho : outer (GridFace.mk v Finset.univ)
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨hvK, ho⟩, hyv⟩))
    · exact Or.inr (mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨hvK, ho⟩, hyv⟩)
  have hFΦ : ∀ x ∉ Kc, ∀ v, F.toFun (x, v) = Φ.toFun (x, v) := fun x hx v => by
    rw [← D.one]
    exact D.outside 1 x v hx
  have hrim : discRim q p ⊆ (A₀ ∩ Ac) ∩ Kcᶜ := fun x hx =>
    ⟨⟨hrimA hx, hcoreA ⟨sphere_subset_closedBall hx.1, hx.2⟩⟩, fun h => hKcd.le_bot ⟨h, hx⟩⟩
  have hgh : EqOn (fieldBase F) h ((A₀ ∩ Ac) ∩ Kcᶜ) := by
    intro x hx
    have h1 : F.toFun (x, 0) = derivativeField h (x, 0) := by
      rw [hFΦ x hx.2 0]
      exact hΦ ⟨hx.1.1, mem_univ _⟩
    exact congrArg Bundle.TotalSpace.proj h1
  refine ⟨Ac, (A₀ ∩ Ac) ∩ Kcᶜ, fieldBase F, hAco, hcoreA, hAcU,
    (hA₀o.inter hAco).inter hKcc.isClosed.isOpen_compl, hrim,
    fun x hx => ⟨hx.1.1.1, hx.1.2⟩, hhF.isImmersionOn, hgh, ?_⟩
  refine ⟨⟨fun t => ⟨(D.family (unitInterval.symm t)).toFun,
    (D.family (unitInterval.symm t)).continuousOn_toFun.mono (prod_mono hAcU Subset.rfl),
    fun x hx => (D.family (unitInterval.symm t)).linear x (hAcU hx)⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact D.continuousOn.comp (f := fun w : unitInterval × (𝔽 × 𝔽) => (unitInterval.symm w.1, w.2))
      (Continuous.continuousOn ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd)) fun w hw => ⟨mem_univ _, hAcU hw.2.1, mem_univ _⟩
  · intro w hw
    change (D.family (unitInterval.symm 0)).toFun w = derivativeField (fieldBase F) w
    rw [unitInterval.symm_zero, D.one]
    exact hhF.eqOn hw
  · intro w _
    change (D.family (unitInterval.symm 1)).toFun w = Φ.toFun w
    rw [unitInterval.symm_one, D.zero]
  · rintro t ⟨x, v⟩ ⟨hx, -⟩
    change (D.family (unitInterval.symm t)).toFun (x, v) = derivativeField (fieldBase F) (x, v)
    rw [D.outside _ x v hx.2, ← hFΦ x hx.2 v]
    exact hhF.eqOn ⟨hx.1.2, mem_univ _⟩

end Novikov.WallSurgery
