module

public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.NullHomotopic
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding)

namespace Framed

theorem exists_collaredPerturbation {n N k : ℕ}
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    {c : M.space × EuclideanHalfSpace 1 → V}
    (hc : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c)
    {δ : ℝ} (hδ : 0 < δ) {Pn : V → (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ}
    {B : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ} {C cl : ℝ} (hBc : Continuous B) (hC0 : 0 < C)
    (hcl0 : 0 < cl) (hC : ∀ w u, ‖Pn w u‖ ≤ C * ‖u‖) (hlow : ∀ w v, cl * ‖v‖ ≤ ‖B w v‖)
    (hPB : ∀ w v, Pn w (B w v) = B w v)
    (hhor : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < δ → ∀ v, (B (c (x, s)) v).2 = 0) :
    ∃ (δ' : ℝ) (A₀ : M.space → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ))
      (A : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ),
      0 < δ' ∧ 3 * δ' < δ ∧
        ContMDiff (closedModel n) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ)) ∞ A₀ ∧
        ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ) ∞ A ∧
        (∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ 2 * δ' →
          A (c (x, s)) = (ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ).comp (A₀ x)) ∧
        ∀ w v, Pn w (A w v) = 0 → v = 0 := by
  set ε : ℝ := cl / (4 * C) with hε
  have hε0 : 0 < ε := div_pos hcl0 (mul_pos (by norm_num) hC0)
  set Bbd : M.space → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) := fun x =>
    (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ).comp (B (c (x, halfLine 0 le_rfl))) with hBbd
  have hBbdc : Continuous Bbd := continuous_const.clm_comp
    (hBc.comp (hc.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨A₀, hA₀, -⟩ := hBbdc.exists_contMDiff_approx (closedModel n) (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const fun _ => hε0
  obtain ⟨B₁, hB₁, -⟩ := hBc.exists_contMDiff_approx (manifoldModel (n + 1)) (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const fun _ => hε0
  obtain ⟨δ₁, hδ₁, hδ₁δ, hunif⟩ : ∃ δ₁ > (0 : ℝ), δ₁ < δ ∧
      ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ₁ →
        ‖B (c (x, s)) - B (c (x, halfLine 0 le_rfl))‖ < ε := by
    set U : Set (M.space × EuclideanHalfSpace 1) :=
      {p | ‖B (c p) - B (c (p.1, halfLine 0 le_rfl))‖ < ε} with hU
    have hUo : IsOpen U := by
      refine isOpen_lt (continuous_norm.comp ((hBc.comp hc.isOpenEmbedding.continuous).sub
        (hBc.comp (hc.isOpenEmbedding.continuous.comp
          (continuous_fst.prodMk continuous_const))))) continuous_const
    obtain ⟨r, hr, h⟩ := exists_height_radius hUo fun x => by
      change ‖B (c (x, halfLine 0 le_rfl)) - B (c (x, halfLine 0 le_rfl))‖ < ε
      rw [sub_self, norm_zero]
      exact hε0
    refine ⟨min r (δ / 2), lt_min hr (half_pos hδ),
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ), fun x s hs => ?_⟩
    exact h x s (hs.trans (min_le_left _ _))
  set δ' : ℝ := δ₁ / 3 with hδ'
  have hδ'0 : 0 < δ' := div_pos hδ₁ (by norm_num)
  set χ₀ : M.space × EuclideanHalfSpace 1 → ℝ := fun p => collarCutoff δ' (p.2.1 0) with hχ₀
  have hχ₀s : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ χ₀ :=
    (contDiff_collarCutoff δ').contMDiff.comp (contMDiff_halfLineCoordinate.comp contMDiff_snd)
  set K : Set (M.space × EuclideanHalfSpace 1) := univ ×ˢ {s | s.1 0 ≤ 3 * δ'} with hK
  have hKc : IsCompact K := isCompact_univ.prod (isCompact_height_le _)
  have hχK : ∀ p ∉ K, χ₀ p = 0 := by
    intro p hp
    refine collarCutoff_of_ge hδ'0 (le_of_lt (not_le.mp fun h => hp ⟨mem_univ _, h⟩))
  set χ : V → ℝ := extend c χ₀ 0 with hχ
  have hχs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ χ :=
    contMDiff_extend hc hχ₀s hKc hχK
  set Θ₀ : M.space × EuclideanHalfSpace 1 → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ := fun p =>
    χ₀ p • (ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ).comp (A₀ p.1) with hΘ₀
  have hΘ₀s : ContMDiff ((closedModel n).prod (𝓡∂ 1))
      𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ) ∞ Θ₀ :=
    hχ₀s.smul (contMDiff_const.clm_comp (A₀.contMDiff.comp contMDiff_fst))
  set Θ : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ := extend c Θ₀ 0 with hΘ
  have hΘs : ContMDiff (manifoldModel (n + 1))
      𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ) ∞ Θ :=
    contMDiff_extend hc hΘ₀s hKc fun p hp => by
      rw [hΘ₀]
      dsimp only
      rw [hχK p hp, zero_smul]
  set A : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ := fun w => (1 - χ w) • B₁ w + Θ w with hA
  have hAs : ContMDiff (manifoldModel (n + 1))
      𝓘(ℝ, (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ) ∞ A :=
    ((contMDiff_const.sub hχs).smul B₁.contMDiff).add hΘs
  have hχc : ∀ p, χ (c p) = χ₀ p := fun p => hc.isOpenEmbedding.injective.extend_apply _ _ _
  have hΘc : ∀ p, Θ (c p) = Θ₀ p := fun p => hc.isOpenEmbedding.injective.extend_apply _ _ _
  have hAcol : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ 2 * δ' →
      A (c (x, s)) = (ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ).comp (A₀ x) := by
    intro x s hs
    have e : χ₀ (x, s) = 1 := collarCutoff_of_le hδ'0 hs
    change (1 - χ (c (x, s))) • B₁ (c (x, s)) + Θ (c (x, s)) = _
    rw [hχc, hΘc, hΘ₀]
    dsimp only
    rw [e, sub_self, zero_smul, zero_add, one_smul]
  have hAB : ∀ w, ‖A w - B w‖ ≤ 2 * ε := by
    intro w
    have hB1 : ‖B₁ w - B w‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hB₁ w).le
    have h01 : 0 ≤ χ w ∧ χ w ≤ 1 := by
      by_cases hw : w ∈ range c
      · obtain ⟨p, rfl⟩ := hw
        rw [hχc]
        exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      · rw [hχ, extend_apply' _ _ _ hw]
        simp
    have hΘB : ‖Θ w - χ w • B w‖ ≤ χ w * (2 * ε) := by
      by_cases hw : w ∈ range c
      swap
      · rw [hΘ, hχ, extend_apply' _ _ _ hw, extend_apply' _ _ _ hw]
        simp
      obtain ⟨⟨x, s⟩, rfl⟩ := hw
      rw [hχc, hΘc]
      by_cases hs : s.1 0 ≤ 3 * δ'
      swap
      · have e : χ₀ (x, s) = 0 := collarCutoff_of_ge hδ'0 (not_le.mp hs).le
        rw [hΘ₀]
        dsimp only
        rw [e, zero_smul, zero_smul, sub_self, norm_zero, zero_mul]
      rw [hΘ₀]
      dsimp only
      refine (le_of_eq (congrArg norm (smul_sub _ _ _).symm)).trans ?_
      rw [norm_smul,
        Real.norm_of_nonneg (show 0 ≤ χ₀ (x, s) from Real.smoothTransition.nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.smoothTransition.nonneg _)
      set b0 := B (c (x, halfLine 0 le_rfl)) with hb0
      have hb0h : (ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ).comp (Bbd x) = b0 := by
        refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
        change (0 : ℝ) = (b0 v).2
        exact (hhor x (halfLine 0 le_rfl) (show (0 : ℝ) < δ from hδ) v).symm
      have h2 : ‖(ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ).comp (A₀ x) - b0‖ ≤ ε := by
        rw [← hb0h, ← ContinuousLinearMap.comp_sub]
        refine ContinuousLinearMap.opNorm_le_bound _ hε0.le fun v => ?_
        have h3 : ‖A₀ x - Bbd x‖ ≤ ε := by
          rw [← dist_eq_norm]
          exact (hA₀ x).le
        have h4 := (A₀ x - Bbd x).le_of_opNorm_le h3 v
        change ‖(((A₀ x - Bbd x) v, (0 : ℝ)) : (Fin N → ℝ) × ℝ)‖ ≤ ε * ‖v‖
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact h4
      have h5 : ‖b0 - B (c (x, s))‖ ≤ ε := by
        rw [norm_sub_rev]
        exact (hunif x s (by rw [hδ'] at hs; linarith)).le
      have h6 := norm_sub_le_norm_sub_add_norm_sub
        ((ContinuousLinearMap.inl ℝ (Fin N → ℝ) ℝ).comp (A₀ x)) b0 (B (c (x, s)))
      linarith
    have e : A w - B w = (1 - χ w) • (B₁ w - B w) + (Θ w - χ w • B w) := by
      rw [hA]
      dsimp only
      module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h01.2)]
    have h7 : (1 - χ w) * ‖B₁ w - B w‖ ≤ (1 - χ w) * (2 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h01.2)
    nlinarith
  have htr : ∀ w v, Pn w (A w v) = 0 → v = 0 := by
    intro w v hv
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h2 : Pn w (B w v - A w v) = B w v := by rw [map_sub, hPB, hv, sub_zero]
    have h3 : ‖B w v - A w v‖ ≤ 2 * ε * ‖v‖ := by
      rw [norm_sub_rev]
      have h4 := (A w - B w).le_of_opNorm_le (hAB w) v
      rwa [sub_apply] at h4
    have h5 : cl * ‖v‖ ≤ C * (2 * ε * ‖v‖) := by
      refine (hlow w v).trans ?_
      conv_lhs => rw [← h2]
      exact (hC w _).trans (mul_le_mul_of_nonneg_left h3 hC0.le)
    have h6 : C * (2 * ε * ‖v‖) = cl / 2 * ‖v‖ := by
      rw [hε]
      field_simp
      ring
    nlinarith [mul_pos hcl0 hvpos]
  exact ⟨δ', A₀, A, hδ'0, by rw [hδ']; linarith, A₀.contMDiff, hAs, hAcol, htr⟩

end Framed

end Novikov.HomotopySphere
