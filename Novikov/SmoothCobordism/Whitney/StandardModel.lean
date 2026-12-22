module

public import Novikov.SmoothCobordism.Whitney.SheetSlice
public import Novikov.SmoothCobordism.Whitney.ModelPush

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

namespace Planar

theorem level_lower {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : level (x, 0) = 1 := by
  have h : level (x, 0) = 1 := by
    have hs : (x + 1) / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : boundaryLoop ⟨(x + 1) / 4, hs⟩ = (x, 0) := by
      have h2 : (x + 1) / 4 ≤ 1 / 2 := by linarith [hx.2]
      rw [boundaryLoop, ite_eq_left h2]
      refine Prod.ext ?_ rfl
      change 4 * ((x + 1) / 4) - 1 = x
      ring
    rw [← h1]
    exact level_boundaryLoop _
  exact h

theorem level_upper {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : level (x, height x) = 1 := by
  rcases hx.2.eq_or_lt with h | h
  · rw [h, height_one]
    exact level_lower ⟨by norm_num, le_rfl⟩
  have hs : (3 - x) / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 : boundaryLoop ⟨(3 - x) / 4, hs⟩ = (x, height x) := by
    have h2 : ¬ (3 - x) / 4 ≤ 1 / 2 := by linarith
    have h3 : (3 : ℝ) - 4 * ((3 - x) / 4) = x := by ring
    rw [boundaryLoop, ite_eq_right h2]
    change (3 - 4 * ((3 - x) / 4), height (3 - 4 * ((3 - x) / 4))) = (x, height x)
    rw [h3]
  rw [← h1]
  exact level_boundaryLoop _

theorem half_le_height {a x : ℝ} (ha1 : a ≤ 1 / 2) (hx : x ∈ Icc (-1 + a) (1 - a)) :
    a ≤ height x := by
  have h1 : height (-1 + a) = a := by
    rw [height_of_le (by linarith)]
    ring
  have h2 : height (1 - a) = a := by
    rw [height_of_ge (by linarith)]
    ring
  have h3 := concaveOn_height.ge_on_segment (mem_univ (-1 + a)) (mem_univ (1 - a))
    (show x ∈ segment ℝ (-1 + a) (1 - a) by
      rw [segment_eq_Icc (by linarith)]
      exact hx)
  rwa [h1, h2, min_self] at h3

end Planar

theorem exists_scaling (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ f g : E → E, ContDiff ℝ ∞ f ∧ ContDiffOn ℝ ∞ g (ball 0 ρ) ∧
      (∀ x, f x ∈ ball 0 ρ) ∧ (∀ x, g (f x) = x) ∧ (∀ y ∈ ball 0 ρ, f (g y) = y) ∧
      (∀ x, f x = 0 ↔ x = 0) ∧ f 0 = 0 := by
  set e := OpenPartialHomeomorph.univUnitBall (E := E) with he
  have h0 : e 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  have hmem : ∀ x, e x ∈ ball (0 : E) 1 := fun x => e.map_source (mem_univ x)
  have hsm : ∀ y ∈ ball (0 : E) ρ, ρ⁻¹ • y ∈ ball (0 : E) 1 := by
    intro y hy
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ, mul_one]
    exact hy
  refine ⟨fun x => ρ • e x, fun y => e.symm (ρ⁻¹ • y),
    OpenPartialHomeomorph.contDiff_univUnitBall.const_smul ρ, ?_, fun x => ?_, fun x => ?_,
    fun y hy => ?_, fun x => ?_, ?_⟩
  · exact OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.comp
      (contDiff_id.const_smul ρ⁻¹).contDiffOn hsm
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    have h1 := mem_ball_zero_iff.mp (hmem x)
    calc ρ * ‖e x‖ < ρ * 1 := mul_lt_mul_of_pos_left h1 hρ
      _ = ρ := mul_one ρ
  · change e.symm (ρ⁻¹ • ρ • e x) = x
    rw [inv_smul_smul₀ hρ.ne']
    exact e.left_inv (mem_univ x)
  · have h1 : e (e.symm (ρ⁻¹ • y)) = ρ⁻¹ • y := e.right_inv (hsm y hy)
    change ρ • e (e.symm (ρ⁻¹ • y)) = y
    rw [h1, smul_inv_smul₀ hρ.ne']
  · change ρ • e x = 0 ↔ x = 0
    rw [smul_eq_zero, or_iff_right hρ.ne']
    refine ⟨fun h => ?_, fun h => h ▸ h0⟩
    have h1 := e.left_inv (mem_univ x)
    have h2 := e.left_inv (mem_univ (0 : E))
    rw [h] at h1
    rw [h0] at h2
    exact h1.symm.trans h2
  · change ρ • e 0 = 0
    rw [h0, smul_zero]

variable {EV V EM M EN N : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
  [FiniteDimensional ℝ EV] [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace M]
  [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace N]
  [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N] {i : M → V} {j : N → V}

theorem exists_chart [T2Space V] [SecondCountableTopology V] (A : Ambient EV V)
    (AM : Ambient EM M) {r s : ℕ} (hs : 2 ≤ s) (D : SheetData (EV := EV) (EM := EM) (EN := EN) r s i j)
    (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M)
    (oN : NormalOrientation EN 𝓘(ℝ, EV) j)
    (hsign : intersectionSign e oM oN i (D.tubeLeft (-1, 0)) (D.tubeRight (-1, 0)) =
      -intersectionSign e oM oN i (D.tubeLeft (1, 0)) (D.tubeRight (1, 0)))
    (hic : IsClosed (range i)) (hjc : IsClosed (range j)) (h5 : 4 < finrank ℝ EV)
    (hEM : finrank ℝ EM = r + 1) (hEN : finrank ℝ EN = s + 1)
    (hπ : ∀ v : ↥(range j)ᶜ, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range j)ᶜ, V)) v))
    (hnull : ∃ (x : V) (p : Path x x), p.Homotopic (Path.refl x) ∧ ∀ t : unitInterval,
      p t = if (t : ℝ) ≤ 1 / 2 then i (D.tubeLeft (4 * t - 1, 0))
        else j (D.tubeRight (3 - 4 * t, 0))) :
    ∃ (U : Set (ℝ × ℝ)) (φ : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) → V)
      (ψ : V → (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)),
      IsOpen U ∧ whitneyDisc ⊆ U ∧ IsChartEmbedding (EV := EV) φ ψ (U ×ˢ univ) ∧
      (∀ z ∈ U ×ˢ univ, φ z ∈ range i ↔ z.1.2 = 0 ∧ z.2.2 = 0) ∧
      (∀ z ∈ U ×ˢ univ, φ z ∈ range j ↔ z.1.2 = 1 - z.1.1 ^ 2 ∧ z.2.1 = 0) ∧
      φ ((-1, 0), 0, 0) = i (D.tubeLeft (-1, 0)) ∧ φ ((1, 0), 0, 0) = i (D.tubeLeft (1, 0)) := by
  obtain ⟨B, hB, δ, hδ, hδm, hδp, hfm, hfp, hgi, hgj⟩ := D.exists_metric A
  obtain ⟨Ann⟩ := exists_annulus A hs D hB hδ hδm hδp hfm hfp e oM oN hsign hic hjc
  have hm := D.isCornerChart_neg
  have hp := D.isCornerChart_pos
  have h1I : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h2I : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hcoreL : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft :=
    fun t ht => D.core_left ⟨ht, rfl⟩
  have hcoreR : ∀ t ∈ Icc (-1 : ℝ) 1, (t, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight :=
    fun t ht => D.core_right ⟨ht, rfl⟩
  have hdimF : finrank ℝ (SheetModel r × SheetModel s) = finrank ℝ EV := by
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin, D.dim_eq]
    ring
  have hVrs : finrank ℝ EV = 2 + (r + s) := by
    rw [D.dim_eq]
    ring
  have hcodim : 2 + finrank ℝ EM < finrank ℝ EV := by
    rw [hEM, D.dim_eq]
    omega
  obtain ⟨φ3, U3, hU3, hbU, hφs, hφi, hφinj, hφg, hφmi, hφmj⟩ :=
    exists_disk A AM D Ann h5 hcodim hjc hπ (by
      obtain ⟨x, p, hp0, hpv⟩ := hnull
      refine ⟨x, p, hp0, fun t => ?_⟩
      have h0 := t.2.1
      have h1 := t.2.2
      rw [hpv, Planar.boundaryLoop]
      split_ifs with h
      · exact (Ann.apply_lower _ ⟨by linarith, by linarith⟩).symm
      · have h' := not_le.mp h
        exact (Ann.apply_upper _ ⟨by linarith, by linarith⟩).symm)
  have hdimL : finrank ℝ EV = finrank ℝ (SheetModel r) + (s + 1) := by
    rw [D.dim_eq]
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  have hdimR : finrank ℝ EV = finrank ℝ (SheetModel s) + (r + 1) := by
    rw [D.dim_eq]
    simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    ring
  obtain ⟨Θ⟩ := A.exists_sheetTube (EM := EM) (s := s) D.contMDiff_left D.immersion_left
    D.embedding_left.injective D.isChartEmbedding_left D.core_left hdimL hB
  obtain ⟨Θ'⟩ := A.exists_sheetTube (EM := EN) (s := r) D.contMDiff_right D.immersion_right
    D.embedding_right.injective D.isChartEmbedding_right D.core_right hdimR hB
  set α : ℝ → V := fun x => i (D.tubeLeft (x, 0)) with hα
  set β : ℝ → V := fun x => j (D.tubeRight (x, 0)) with hβ
  set TL : ℝ → SheetModel r →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    A.tangentMap (i ∘ D.tubeLeft) (x, 0) with hTL
  set TR : ℝ → SheetModel s →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    A.tangentMap (j ∘ D.tubeRight) (x, 0) with hTR
  have h10r : ((1, 0) : SheetModel r) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have h10s : ((1, 0) : SheetModel s) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  set aL : ℝ → EuclideanSpace ℝ (Fin A.N) := fun x => TL x (1, 0) with haL
  set aR : ℝ → EuclideanSpace ℝ (Fin A.N) := fun x => TR x (1, 0) with haR
  set rawL : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    (TL x).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin r))) with hrawL
  set Ξ0 : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    rawL x - ((B (α x) (aL x)).comp (rawL x)).smulRight ((B (α x) (aL x) (aL x))⁻¹ • aL x)
    with hΞ0
  set Ξ1 : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x =>
    Ann.frameUpper x - ((B (β x) (Ann.normalUpper x)).comp (Ann.frameUpper x)).smulRight
      ((B (β x) (Ann.normalUpper x) (Ann.normalUpper x))⁻¹ • Ann.normalUpper x) with hΞ1
  set tL : ℝ → EuclideanSpace ℝ (Fin r) → ℝ := fun x w =>
    B (α x) (aL x) (rawL x w) * (B (α x) (aL x) (aL x))⁻¹ with htL
  have hΞ0v : ∀ x w, Ξ0 x w = TL x (-(tL x w), w) := by
    intro x w
    have h1 : ((-(tL x w), w) : SheetModel r) = (0, w) - tL x w • (1, 0) := by
      refine Prod.ext ?_ ?_
      · change -(tL x w) = 0 - tL x w • (1 : ℝ)
        rw [smul_eq_mul, mul_one, zero_sub]
      · change w = w - tL x w • (0 : EuclideanSpace ℝ (Fin r))
        rw [smul_zero, sub_zero]
    rw [h1, map_sub, map_smul]
    change rawL x w - B (α x) (aL x) (rawL x w) • ((B (α x) (aL x) (aL x))⁻¹ • aL x) =
      rawL x w - tL x w • aL x
    rw [smul_smul]
  have hTLinj : ∀ x ∈ Icc (-1 : ℝ) 1, Injective (TL x) ∧ ∀ v, TL x v ∈ A.tangent (α x) :=
    fun x hx => A.tangentMap_chartEmbedding i D.tubeLeft D.tubeLeftInv D.domainLeft
      D.contMDiff_left D.immersion_left D.isChartEmbedding_left (x, 0) (hcoreL x hx)
  have hTRinj : ∀ x ∈ Icc (-1 : ℝ) 1, Injective (TR x) ∧ ∀ v, TR x v ∈ A.tangent (β x) :=
    fun x hx => A.tangentMap_chartEmbedding j D.tubeRight D.tubeRightInv D.domainRight
      D.contMDiff_right D.immersion_right D.isChartEmbedding_right (x, 0) (hcoreR x hx)
  have haLne : ∀ x ∈ Icc (-1 : ℝ) 1, aL x ≠ 0 := fun x hx h =>
    h10r ((hTLinj x hx).1 (h.trans (map_zero _).symm))
  have hdenL : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < B (α x) (aL x) (aL x) := fun x hx =>
    hB.pos _ _ ((hTLinj x hx).2 _) (haLne x hx)
  have hν1m : ∀ x ∈ Icc (-1 : ℝ) 1, Ann.normalUpper x ∈ A.tangent (β x) := by
    intro x hx
    have h := Ann.normalUpper_mem x hx 1 0
    rw [one_smul, map_zero, add_zero, Ann.apply_upper x hx] at h
    exact h
  have hFrm : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ (t : ℝ) (w : EuclideanSpace ℝ (Fin r)),
      t • Ann.normalUpper x + Ann.frameUpper x w ∈ A.tangent (β x) := by
    intro x hx t w
    have h := Ann.normalUpper_mem x hx t w
    rwa [Ann.apply_upper x hx] at h
  have hν1ne : ∀ x ∈ Icc (-1 : ℝ) 1, Ann.normalUpper x ≠ 0 := by
    intro x hx h
    have h1 := Ann.normalUpper_injective x hx 1 0 (by rw [h, smul_zero, zero_add, map_zero])
    exact one_ne_zero h1.1
  have hdenR : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < B (β x) (Ann.normalUpper x) (Ann.normalUpper x) :=
    fun x hx => hB.pos _ _ (hν1m x hx) (hν1ne x hx)
  have hαs : ∀ x, (x, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft →
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ α x := by
    intro x hx
    have h1 : ContMDiffAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EV) ∞ (i ∘ D.tubeLeft) (x, 0) :=
      D.contMDiff_left.contMDiffAt.comp _ (D.isChartEmbedding_left.contMDiffOn.contMDiffAt
        (D.isChartEmbedding_left.isOpen.mem_nhds hx))
    have h2 : ContDiff ℝ ∞ fun u : ℝ => ((u, 0) : SheetModel r) :=
      contDiff_id.prodMk contDiff_const
    exact (ContMDiffAt.comp x (g := i ∘ D.tubeLeft) (f := fun u : ℝ => ((u, 0) : SheetModel r))
      h1 h2.contMDiff.contMDiffAt :)
  have hβs : ∀ x, (x, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight →
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ β x := by
    intro x hx
    have h1 : ContMDiffAt 𝓘(ℝ, SheetModel s) 𝓘(ℝ, EV) ∞ (j ∘ D.tubeRight) (x, 0) :=
      D.contMDiff_right.contMDiffAt.comp _ (D.isChartEmbedding_right.contMDiffOn.contMDiffAt
        (D.isChartEmbedding_right.isOpen.mem_nhds hx))
    have h2 : ContDiff ℝ ∞ fun u : ℝ => ((u, 0) : SheetModel s) :=
      contDiff_id.prodMk contDiff_const
    exact (ContMDiffAt.comp x (g := j ∘ D.tubeRight) (f := fun u : ℝ => ((u, 0) : SheetModel s))
      h1 h2.contMDiff.contMDiffAt :)
  have hdom0L : IsOpen {x : ℝ | (x, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft} :=
    D.isChartEmbedding_left.isOpen.preimage (continuous_id.prodMk continuous_const)
  have hdom0R : IsOpen {x : ℝ | (x, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight} :=
    D.isChartEmbedding_right.isOpen.preimage (continuous_id.prodMk continuous_const)
  have hTLs : ∀ x, (x, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft → ContDiffAt ℝ ∞ TL x := by
    intro x hx
    have h1 : ContDiffOn ℝ ∞ (A.e ∘ (i ∘ D.tubeLeft)) D.domainLeft :=
      A.contDiffOn_comp_e (D.contMDiff_left.comp_contMDiffOn D.isChartEmbedding_left.contMDiffOn)
    have h2 := (h1.fderiv_of_isOpen (m := ∞) D.isChartEmbedding_left.isOpen (by simp)).contDiffAt
      (D.isChartEmbedding_left.isOpen.mem_nhds hx)
    have h3 : ContDiff ℝ ∞ fun u : ℝ => ((u, 0) : SheetModel r) :=
      contDiff_id.prodMk contDiff_const
    exact ContDiffAt.comp x (g := fderiv ℝ (A.e ∘ (i ∘ D.tubeLeft)))
      (f := fun u : ℝ => ((u, 0) : SheetModel r)) h2 h3.contDiffAt
  have hTRs : ∀ x, (x, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight → ContDiffAt ℝ ∞ TR x := by
    intro x hx
    have h1 : ContDiffOn ℝ ∞ (A.e ∘ (j ∘ D.tubeRight)) D.domainRight :=
      A.contDiffOn_comp_e (D.contMDiff_right.comp_contMDiffOn D.isChartEmbedding_right.contMDiffOn)
    have h2 := (h1.fderiv_of_isOpen (m := ∞) D.isChartEmbedding_right.isOpen (by simp)).contDiffAt
      (D.isChartEmbedding_right.isOpen.mem_nhds hx)
    have h3 : ContDiff ℝ ∞ fun u : ℝ => ((u, 0) : SheetModel s) :=
      contDiff_id.prodMk contDiff_const
    exact ContDiffAt.comp x (g := fderiv ℝ (A.e ∘ (j ∘ D.tubeRight)))
      (f := fun u : ℝ => ((u, 0) : SheetModel s)) h2 h3.contDiffAt
  have hBα : ∀ x, (x, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft →
      ContDiffAt ℝ ∞ (fun y => B (α y)) x := fun x hx =>
    contMDiffAt_iff_contDiffAt.mp (hB.contMDiff.contMDiffAt.comp x (hαs x hx))
  have hBβ : ∀ x, (x, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight →
      ContDiffAt ℝ ∞ (fun y => B (β y)) x := fun x hx =>
    contMDiffAt_iff_contDiffAt.mp (hB.contMDiff.contMDiffAt.comp x (hβs x hx))
  have hΞ0s : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Ξ0 y := by
    intro x hx
    have hden : ∀ᶠ y in 𝓝 x, (y, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft ∧
        B (α y) (aL y) (aL y) ≠ 0 := by
      have h1 : ContinuousAt (fun y => B (α y) (aL y) (aL y)) x := by
        have h2 : ContinuousAt aL x :=
          ((hTLs x (hcoreL x hx)).clm_apply contDiffAt_const).continuousAt
        exact ((hBα x (hcoreL x hx)).continuousAt.clm_apply h2).clm_apply h2
      exact (show ∀ᶠ y in 𝓝 x, (y, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft from
        hdom0L.mem_nhds (hcoreL x hx)).and (h1.eventually_ne (hdenL x hx).ne')
    filter_upwards [hden] with y hy
    have ha : ContDiffAt ℝ ∞ aL y := (hTLs y hy.1).clm_apply contDiffAt_const
    have hraw : ContDiffAt ℝ ∞ rawL y := (hTLs y hy.1).clm_comp contDiffAt_const
    have hb : ContDiffAt ℝ ∞ (fun z => B (α z) (aL z)) y := (hBα y hy.1).clm_apply ha
    have hd : ContDiffAt ℝ ∞ (fun z => (B (α z) (aL z) (aL z))⁻¹) y :=
      (hb.clm_apply ha).inv hy.2
    exact hraw.sub ((hb.clm_comp hraw).smulRight (hd.smul ha))
  have hΞ1s : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Ξ1 y := by
    intro x hx
    have hν : ContDiff ℝ ∞ Ann.normalUpper := Ann.contDiff_normalUpper
    have hF : ContDiff ℝ ∞ Ann.frameUpper := Ann.contDiff_frameUpper
    have hden : ∀ᶠ y in 𝓝 x, (y, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight ∧
        B (β y) (Ann.normalUpper y) (Ann.normalUpper y) ≠ 0 := by
      have h1 : ContinuousAt (fun y => B (β y) (Ann.normalUpper y) (Ann.normalUpper y)) x :=
        ((hBβ x (hcoreR x hx)).continuousAt.clm_apply hν.continuous.continuousAt).clm_apply
          hν.continuous.continuousAt
      exact (show ∀ᶠ y in 𝓝 x, (y, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight from
        hdom0R.mem_nhds (hcoreR x hx)).and (h1.eventually_ne (hdenR x hx).ne')
    filter_upwards [hden] with y hy
    have hb : ContDiffAt ℝ ∞ (fun z => B (β z) (Ann.normalUpper z)) y :=
      (hBβ y hy.1).clm_apply hν.contDiffAt
    have hd : ContDiffAt ℝ ∞ (fun z => (B (β z) (Ann.normalUpper z) (Ann.normalUpper z))⁻¹) y :=
      (hb.clm_apply hν.contDiffAt).inv hy.2
    exact hF.contDiffAt.sub ((hb.clm_comp hF.contDiffAt).smulRight (hd.smul hν.contDiffAt))
  set J : Set ℝ := interior {x | ContDiffAt ℝ ∞ Ξ0 x} ∩ interior {x | ContDiffAt ℝ ∞ Ξ1 x}
    with hJ
  have hJo : IsOpen J := isOpen_interior.inter isOpen_interior
  have hIJ : Icc (-1 : ℝ) 1 ⊆ J := fun x hx =>
    ⟨mem_interior_iff_mem_nhds.mpr (hΞ0s x hx), mem_interior_iff_mem_nhds.mpr (hΞ1s x hx)⟩
  set c := Planar.centre with hc
  set lc : SheetModel r →L[ℝ] SheetModel r × SheetModel s :=
    ContinuousLinearMap.inl ℝ (SheetModel r) (SheetModel s) with hlc'
  set ic : EuclideanSpace ℝ (Fin r) →L[ℝ] SheetModel r × SheetModel s :=
    lc.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin r))) with hic'
  set Λm : ℝ × ℝ → SheetModel r × SheetModel s := fun u =>
    ((u.1 - u.2 + 1, 0), (u.2, 0)) with hΛm
  set Λp : ℝ × ℝ → SheetModel r × SheetModel s := fun u =>
    ((1 - u.1 - u.2, 0), (u.2, 0)) with hΛp
  set cP : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun u =>
    (fderiv ℝ (A.e ∘ D.cornerNeg) (Λm u)).comp ic with hcP
  set cQ : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun u =>
    (fderiv ℝ (A.e ∘ D.cornerPos) (Λp u)).comp ic with hcQ
  have chartd : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W →
      ∀ X ∈ W, MDifferentiableAt 𝓘(ℝ, SheetModel r × SheetModel s) 𝓘(ℝ, EV) h X :=
    fun h k W hc X hX =>
      (hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hX)).mdifferentiableAt (by simp)
  have flatB : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W → ball 0 δ ⊆ W →
      (∀ x ∈ h '' ball 0 δ, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B x a b = A.pullForm (cornerForm r s) k x a b) →
      ∀ X ∈ ball (0 : SheetModel r × SheetModel s) δ, ∀ u u',
        B (h X) (fderiv ℝ (A.e ∘ h) X u) (fderiv ℝ (A.e ∘ h) X u') = cornerForm r s u u' := by
    intro h k W hc hδW hfl X hX u u'
    have hXW := hδW hX
    rw [hfl _ (mem_image_of_mem _ hX) _ (A.fderiv_mem_tangent (chartd h k W hc X hXW) u) _
      (A.fderiv_mem_tangent (chartd h k W hc X hXW) u')]
    change cornerForm r s (A.pullDeriv k (h X) _) (A.pullDeriv k (h X) _) = _
    rw [A.pullDeriv_param hc hXW, A.pullDeriv_param hc hXW]
  have hBm := flatB _ _ _ hm.isChartEmbedding hδm hfm
  have hBp := flatB _ _ _ hp.isChartEmbedding hδp hfp
  have hzero1 : ∀ (p : ℝ) (w : EuclideanSpace ℝ (Fin r)),
      cornerForm r s (((p, 0), 0) : SheetModel r × SheetModel s) (((0, w), 0)) = 0 := by
    intro p w
    rw [cornerForm_apply, sheetForm_apply, sheetForm_apply]
    simp
  have sheetd : ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
      (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W →
      ∀ (κ0 : ℝ × EuclideanSpace ℝ (Fin r) → V) (L : SheetModel r →L[ℝ] SheetModel r × SheetModel s)
        (a0 : SheetModel r × SheetModel s) (z : SheetModel r), a0 + L z ∈ W →
      (κ0 =ᶠ[𝓝 z] fun y => h (a0 + L y)) → ∀ v,
      fderiv ℝ (A.e ∘ κ0) z v = fderiv ℝ (A.e ∘ h) (a0 + L z) (L v) := by
    intro h k W hc κ0 L a0 z hz he v
    have h1 : (A.e ∘ κ0) =ᶠ[𝓝 z] (A.e ∘ h) ∘ fun y => a0 + L y :=
      he.mono fun y hy => congrArg A.e hy
    have h2 : DifferentiableAt ℝ (A.e ∘ h) (a0 + L z) :=
      (contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp _
        (hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hz)))).differentiableAt (by simp)
    have h3 : HasFDerivAt (fun y => a0 + L y) L z := L.hasFDerivAt.const_add a0
    rw [h1.fderiv_eq, (h2.hasFDerivAt.comp z h3).fderiv]
    rfl
  have cornL : ∀ x : ℝ, (((x + 1, 0), 0) : SheetModel r × SheetModel s) ∈ ball 0 δ → ∀ v,
      TL x v = fderiv ℝ (A.e ∘ D.cornerNeg) (((x + 1, 0), 0)) (v, 0) := by
    intro x hx v
    set a0 : SheetModel r × SheetModel s := (((1, 0) : SheetModel r), 0) with ha0
    have h1 : a0 + lc (x, 0) = ((x + 1, 0), 0) := by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change (1 : ℝ) + x = x + 1
        ring
      · change (0 : EuclideanSpace ℝ (Fin r)) + 0 = 0
        rw [add_zero]
      · change (0 : SheetModel s) + 0 = 0
        rw [add_zero]
    have hW : a0 + lc (x, 0) ∈ D.cornerNegDomain := h1 ▸ hδm hx
    have h2 : (i ∘ D.tubeLeft) =ᶠ[𝓝 (x, 0)] fun y => D.cornerNeg (a0 + lc y) := by
      have h3 : ∀ᶠ y in 𝓝 ((x, 0) : SheetModel r), a0 + lc y ∈ D.cornerNegDomain :=
        (continuous_const.add lc.continuous).continuousAt.preimage_mem_nhds
          (hm.isChartEmbedding.isOpen.mem_nhds hW)
      filter_upwards [h3] with y hy
      have h4 : a0 + lc y = ((y.1 + 1, y.2), 0) := by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change (1 : ℝ) + y.1 = y.1 + 1
          ring
        · change (0 : EuclideanSpace ℝ (Fin r)) + y.2 = y.2
          rw [zero_add]
        · change (0 : SheetModel s) + 0 = 0
          rw [add_zero]
      rw [h4] at hy ⊢
      have h5 := hm.apply_left (y.1 + 1, y.2) hy
      refine Eq.trans ?_ h5.symm
      change i (D.tubeLeft y) = i (D.tubeLeft (-1 + (y.1 + 1), y.2))
      rw [neg_add_cancel_comm_assoc]
    have h6 := sheetd _ _ _ hm.isChartEmbedding (i ∘ D.tubeLeft) lc a0 (x, 0) hW h2 v
    rw [h1] at h6
    exact h6
  have cornR : ∀ x : ℝ, (((1 - x, 0), 0) : SheetModel r × SheetModel s) ∈ ball 0 δ → ∀ v,
      TL x v = fderiv ℝ (A.e ∘ D.cornerPos) (((1 - x, 0), 0)) (negFirst r v, 0) := by
    intro x hx v
    set a0 : SheetModel r × SheetModel s := (((1, 0) : SheetModel r), 0) with ha0
    set L : SheetModel r →L[ℝ] SheetModel r × SheetModel s :=
      lc.comp (negFirst r : SheetModel r →L[ℝ] SheetModel r) with hL
    have hLy : ∀ y : SheetModel r, a0 + L y = ((1 - y.1, y.2), 0) := by
      intro y
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · change (1 : ℝ) + -y.1 = 1 - y.1
        ring
      · change (0 : EuclideanSpace ℝ (Fin r)) + y.2 = y.2
        rw [zero_add]
      · change (0 : SheetModel s) + 0 = 0
        rw [add_zero]
    have h1 : a0 + L (x, 0) = ((1 - x, 0), 0) := hLy (x, 0)
    have hW : a0 + L (x, 0) ∈ D.cornerPosDomain := h1 ▸ hδp hx
    have h2 : (i ∘ D.tubeLeft) =ᶠ[𝓝 (x, 0)] fun y => D.cornerPos (a0 + L y) := by
      have h3 : ∀ᶠ y in 𝓝 ((x, 0) : SheetModel r), a0 + L y ∈ D.cornerPosDomain :=
        (continuous_const.add L.continuous).continuousAt.preimage_mem_nhds
          (hp.isChartEmbedding.isOpen.mem_nhds hW)
      filter_upwards [h3] with y hy
      rw [hLy] at hy ⊢
      have h5 := hp.apply_left (1 - y.1, y.2) hy
      refine Eq.trans ?_ h5.symm
      change i (D.tubeLeft y) = i (D.tubeLeft (1 - (1 - y.1), y.2))
      rw [sub_sub_cancel]
    have h6 := sheetd _ _ _ hp.isChartEmbedding (i ∘ D.tubeLeft) L a0 (x, 0) hW h2 v
    rw [h1] at h6
    exact h6
  have germN : ∀ᶠ x in 𝓝 (-1 : ℝ), (((x + 1, 0), 0) : SheetModel r × SheetModel s) ∈ ball 0 δ ∧
      ((0, (x + 1, 0)) : SheetModel r × SheetModel s) ∈ ball 0 δ ∧
      (∀ w, Ξ0 x w = fderiv ℝ (A.e ∘ D.cornerNeg) (((x + 1, 0), 0)) (ic w)) ∧
      ∀ w, Ξ1 x w = fderiv ℝ (A.e ∘ D.cornerNeg) (0, (x + 1, 0)) (ic w) := by
    have h1 : ∀ᶠ x in 𝓝 (-1 : ℝ),
        (((x + 1, 0), 0) : SheetModel r × SheetModel s) ∈ ball 0 δ := by
      have h : Continuous fun x : ℝ => (((x + 1, 0), 0) : SheetModel r × SheetModel s) := by
        fun_prop
      refine h.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
      rw [neg_add_cancel]
      exact mem_ball_self hδ
    have h2 : ∀ᶠ x in 𝓝 (-1 : ℝ),
        ((0, (x + 1, 0)) : SheetModel r × SheetModel s) ∈ ball 0 δ := by
      have h : Continuous fun x : ℝ => ((0, (x + 1, 0)) : SheetModel r × SheetModel s) := by
        fun_prop
      refine h.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
      rw [neg_add_cancel]
      exact mem_ball_self hδ
    filter_upwards [h1, h2, Ann.eventually_frame_neg] with x h1 h2 h3
    refine ⟨h1, h2, fun w => ?_, fun w => ?_⟩
    · have hraw : rawL x w = fderiv ℝ (A.e ∘ D.cornerNeg) (((x + 1, 0), 0)) (ic w) :=
        cornL x h1 (0, w)
      have ha : aL x = fderiv ℝ (A.e ∘ D.cornerNeg) (((x + 1, 0), 0)) (((1, 0), 0)) :=
        cornL x h1 (1, 0)
      have hαx : α x = D.cornerNeg (((x + 1, 0), 0)) := by
        have h4 := hm.apply_left (x + 1, 0) (hδm h1)
        refine Eq.trans ?_ h4.symm
        change i (D.tubeLeft (x, 0)) = i (D.tubeLeft (-1 + (x + 1), 0))
        rw [neg_add_cancel_comm_assoc]
      have h0 : B (α x) (aL x) (rawL x w) = 0 := by
        rw [hαx, ha, hraw, hBm _ h1]
        exact hzero1 1 w
      have ht : tL x w = 0 := by
        change B (α x) (aL x) (rawL x w) * _ = 0
        rw [h0, zero_mul]
      rw [hΞ0v, ht, neg_zero]
      exact hraw
    · have hβx : β x = D.cornerNeg (0, (x + 1, 0)) := by
        have h4 := hm.apply_right (x + 1, 0) (hδm h2)
        refine Eq.trans ?_ h4.symm
        change j (D.tubeRight (x, 0)) = j (D.tubeRight (-1 + (x + 1), 0))
        rw [neg_add_cancel_comm_assoc]
      have h0 : B (β x) (Ann.normalUpper x) (Ann.frameUpper x w) = 0 := by
        rw [hβx, h3.1, h3.2, hBm _ h2, cornerForm_apply, sheetForm_apply, sheetForm_apply]
        simp
      have h4 : Ξ1 x w = Ann.frameUpper x w := by
        change Ann.frameUpper x w - B (β x) (Ann.normalUpper x) (Ann.frameUpper x w) • _ = _
        rw [h0, zero_smul, sub_zero]
      rw [h4, h3.2]
      rfl
  have germP : ∀ᶠ x in 𝓝 (1 : ℝ), (((1 - x, 0), 0) : SheetModel r × SheetModel s) ∈ ball 0 δ ∧
      ((0, (1 - x, 0)) : SheetModel r × SheetModel s) ∈ ball 0 δ ∧
      (∀ w, Ξ0 x w = fderiv ℝ (A.e ∘ D.cornerPos) (((1 - x, 0), 0)) (ic w)) ∧
      ∀ w, Ξ1 x w = fderiv ℝ (A.e ∘ D.cornerPos) (0, (1 - x, 0)) (ic w) := by
    have h1 : ∀ᶠ x in 𝓝 (1 : ℝ),
        (((1 - x, 0), 0) : SheetModel r × SheetModel s) ∈ ball 0 δ := by
      have h : Continuous fun x : ℝ => (((1 - x, 0), 0) : SheetModel r × SheetModel s) := by
        fun_prop
      refine h.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
      rw [sub_self]
      exact mem_ball_self hδ
    have h2 : ∀ᶠ x in 𝓝 (1 : ℝ),
        ((0, (1 - x, 0)) : SheetModel r × SheetModel s) ∈ ball 0 δ := by
      have h : Continuous fun x : ℝ => ((0, (1 - x, 0)) : SheetModel r × SheetModel s) := by
        fun_prop
      refine h.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
      rw [sub_self]
      exact mem_ball_self hδ
    filter_upwards [h1, h2, Ann.eventually_frame_pos] with x h1 h2 h3
    refine ⟨h1, h2, fun w => ?_, fun w => ?_⟩
    · have hraw : rawL x w = fderiv ℝ (A.e ∘ D.cornerPos) (((1 - x, 0), 0)) (ic w) := by
        refine (cornR x h1 (0, w)).trans ?_
        congr 1
        change (((-0, w), 0) : SheetModel r × SheetModel s) = ((0, w), 0)
        rw [neg_zero]
      have ha : aL x = fderiv ℝ (A.e ∘ D.cornerPos) (((1 - x, 0), 0)) (((-1, 0), 0)) :=
        cornR x h1 (1, 0)
      have hαx : α x = D.cornerPos (((1 - x, 0), 0)) := by
        have h4 := hp.apply_left (1 - x, 0) (hδp h1)
        refine Eq.trans ?_ h4.symm
        change i (D.tubeLeft (x, 0)) = i (D.tubeLeft (1 - (1 - x), 0))
        rw [sub_sub_cancel]
      have h0 : B (α x) (aL x) (rawL x w) = 0 := by
        rw [hαx, ha, hraw, hBp _ h1]
        exact hzero1 (-1) w
      have ht : tL x w = 0 := by
        change B (α x) (aL x) (rawL x w) * _ = 0
        rw [h0, zero_mul]
      rw [hΞ0v, ht, neg_zero]
      exact hraw
    · have hβx : β x = D.cornerPos (0, (1 - x, 0)) := by
        have h4 := hp.apply_right (1 - x, 0) (hδp h2)
        refine Eq.trans ?_ h4.symm
        change j (D.tubeRight (x, 0)) = j (D.tubeRight (1 - (1 - x), 0))
        rw [sub_sub_cancel]
      have h0 : B (β x) (Ann.normalUpper x) (Ann.frameUpper x w) = 0 := by
        rw [hβx, h3.1, h3.2, hBp _ h2, cornerForm_apply, sheetForm_apply, sheetForm_apply]
        simp
      have h4 : Ξ1 x w = Ann.frameUpper x w := by
        change Ann.frameUpper x w - B (β x) (Ann.normalUpper x) (Ann.frameUpper x w) • _ = _
        rw [h0, zero_smul, sub_zero]
      rw [h4, h3.2]
      rfl
  obtain ⟨η, hη, hgN⟩ := Metric.eventually_nhds_iff.mp germN
  obtain ⟨η', hη', hgP⟩ := Metric.eventually_nhds_iff.mp germP
  set ρ : ℝ := min (min η η') (min (δ / 8) (1 / 8)) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hη hη') (lt_min (by positivity) (by norm_num))
  have hρ1 : ρ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ η' := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set R : ℝ := ρ / 4 with hR
  have hR0 : 0 < R := by positivity
  let χm : ContDiffBump ((-1, 0) : ℝ × ℝ) := ⟨R, 2 * R, hR0, by linarith⟩
  let χp : ContDiffBump ((1, 0) : ℝ × ℝ) := ⟨R, 2 * R, hR0, by linarith⟩
  set lam : ℝ × ℝ → ℝ := fun u =>
    Real.smoothTransition ((u.2 - Planar.height u.1 / 2) * (8 / R) + 1 / 2) with hlam
  set E3 : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun u =>
    χm u • cP u + χp u • cQ u +
      (1 - χm u - χp u) • (lam u • Ξ1 u.1 + (1 - lam u) • Ξ0 u.1) with hE3
  have hΛmc : ContDiff ℝ ∞ Λm :=
    (((contDiff_fst.sub contDiff_snd).add contDiff_const).prodMk contDiff_const).prodMk
      (contDiff_snd.prodMk contDiff_const)
  have hΛpc : ContDiff ℝ ∞ Λp :=
    (((contDiff_const.sub contDiff_fst).sub contDiff_snd).prodMk contDiff_const).prodMk
      (contDiff_snd.prodMk contDiff_const)
  have hbump : ∀ (p : ℝ × ℝ) (χ : ContDiffBump p), χ.rOut = 2 * R →
      ∀ (Λ : ℝ × ℝ → SheetModel r × SheetModel s), ContDiff ℝ ∞ Λ →
      (∀ u, dist u p ≤ 2 * R → Λ u ∈ ball 0 δ) →
      ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
        (W : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k W →
        ball 0 δ ⊆ W → ContDiff ℝ ∞ fun u => χ u • (fderiv ℝ (A.e ∘ h) (Λ u)).comp ic := by
    intro p χ hχ Λ hΛ hΛb h k W hc hδW
    have hWp : IsOpen (Λ ⁻¹' W) := hc.isOpen.preimage hΛ.continuous
    refine contDiff_cutoff_smul χ.contDiff hWp ?_ ?_
    · have h1 : (Λ ⁻¹' W)ᶜ ⊆ (closedBall p (2 * R))ᶜ := fun u hu h2 =>
        hu (hδW (hΛb u (mem_closedBall.mp h2)))
      refine mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhdsSet.mpr h1) fun u hu => ?_
      exact χ.zero_of_le_dist (by
        rw [hχ]
        exact (not_le.mp fun h2 => hu (mem_closedBall.mpr h2)).le)
    · have h1 : ContDiffOn ℝ ∞ (A.e ∘ h) W := A.contDiffOn_comp_e hc.contMDiffOn
      have h2 := h1.fderiv_of_isOpen (m := ∞) hc.isOpen (by simp)
      exact (h2.comp hΛ.contDiffOn fun u hu => hu).clm_comp contDiffOn_const
  have hdist : ∀ (u : ℝ × ℝ) (x0 : ℝ), dist u (x0, 0) = max |u.1 - x0| |u.2| := by
    intro u x0
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
  have hballΛ : ∀ (a c' : ℝ), |a| < δ → |c'| < δ →
      (((a, 0), (c', 0)) : SheetModel r × SheetModel s) ∈ ball 0 δ := by
    intro a c' ha hc'
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
      max_eq_left (norm_nonneg _), max_eq_left (norm_nonneg _), Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact max_lt ha hc'
  have hΛmb : ∀ u, dist u (-1, 0) ≤ 2 * R → Λm u ∈ ball 0 δ := by
    intro u hu
    rw [hdist, max_le_iff, sub_neg_eq_add] at hu
    have h1 := abs_le.mp hu.1
    have h2 := abs_le.mp hu.2
    refine hballΛ _ _ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hΛpb : ∀ u, dist u (1, 0) ≤ 2 * R → Λp u ∈ ball 0 δ := by
    intro u hu
    rw [hdist, max_le_iff] at hu
    have h1 := abs_le.mp hu.1
    have h2 := abs_le.mp hu.2
    refine hballΛ _ _ (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hcPs : ContDiff ℝ ∞ fun u => χm u • cP u :=
    hbump _ χm rfl Λm hΛmc hΛmb _ _ _ hm.isChartEmbedding hδm
  have hcQs : ContDiff ℝ ∞ fun u => χp u • cQ u :=
    hbump _ χp rfl Λp hΛpc hΛpb _ _ _ hp.isChartEmbedding hδp
  have hlams : ContDiff ℝ ∞ lam :=
    Real.smoothTransition.contDiff.comp (((contDiff_snd.sub
      ((Planar.contDiff_height.comp contDiff_fst).div_const 2)).mul contDiff_const).add
      contDiff_const)
  set V1 : Set (ℝ × ℝ) := Prod.fst ⁻¹' J with hV1
  have hV1o : IsOpen V1 := hJo.preimage continuous_fst
  have hE3s : ContDiffOn ℝ ∞ E3 V1 := by
    intro u hu
    have h0 : ContDiffAt ℝ ∞ Ξ0 u.1 := interior_subset (s := {x | ContDiffAt ℝ ∞ Ξ0 x}) hu.1
    have h1 : ContDiffAt ℝ ∞ Ξ1 u.1 := interior_subset (s := {x | ContDiffAt ℝ ∞ Ξ1 x}) hu.2
    have h0' : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => Ξ0 u.1) u := h0.comp u contDiffAt_fst
    have h1' : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ => Ξ1 u.1) u := h1.comp u contDiffAt_fst
    refine ContDiffAt.contDiffWithinAt ?_
    refine (hcPs.contDiffAt.add hcQs.contDiffAt).add ?_
    exact ((contDiffAt_const.sub χm.contDiff.contDiffAt).sub χp.contDiff.contDiffAt).smul
      ((hlams.contDiffAt.smul h1').add ((contDiffAt_const.sub hlams.contDiffAt).smul h0'))
  have hfarp : ∀ u : ℝ × ℝ, dist u (-1, 0) < 2 * R → χp u = 0 := by
    intro u hu
    refine χp.zero_of_le_dist ?_
    have h1 := dist_triangle ((-1, 0) : ℝ × ℝ) u (1, 0)
    have h2 : dist ((-1, 0) : ℝ × ℝ) (1, 0) = 2 := by
      rw [hdist]
      norm_num
    rw [dist_comm ((-1, 0) : ℝ × ℝ) u] at h1
    change 2 * R ≤ dist u (1, 0)
    linarith
  have hfarm : ∀ u : ℝ × ℝ, dist u (1, 0) < 2 * R → χm u = 0 := by
    intro u hu
    refine χm.zero_of_le_dist ?_
    have h1 := dist_triangle ((1, 0) : ℝ × ℝ) u (-1, 0)
    have h2 : dist ((1, 0) : ℝ × ℝ) (-1, 0) = 2 := by
      rw [hdist]
      norm_num
    rw [dist_comm ((1, 0) : ℝ × ℝ) u] at h1
    change 2 * R ≤ dist u (-1, 0)
    linarith
  have glue : ∀ (u : ℝ × ℝ) (T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N)),
      (dist u (-1, 0) < 2 * R → cP u = T) → (dist u (1, 0) < 2 * R → cQ u = T) →
      (χm u ≠ 1 → χp u ≠ 1 → lam u • Ξ1 u.1 + (1 - lam u) • Ξ0 u.1 = T) → E3 u = T := by
    intro u T h1 h2 h3
    have e1 : χm u • cP u = χm u • T := by
      by_cases h : χm u = 0
      · rw [h, zero_smul, zero_smul]
      · have : u ∈ support χm := h
        rw [χm.support_eq] at this
        rw [h1 this]
    have e2 : χp u • cQ u = χp u • T := by
      by_cases h : χp u = 0
      · rw [h, zero_smul, zero_smul]
      · have : u ∈ support χp := h
        rw [χp.support_eq] at this
        rw [h2 this]
    have e3 : (1 - χm u - χp u) • (lam u • Ξ1 u.1 + (1 - lam u) • Ξ0 u.1) =
        (1 - χm u - χp u) • T := by
      by_cases hm1 : χm u = 1
      · have h4 : χp u = 0 := by
          have h5 : u ∈ support χm := by
            change χm u ≠ 0
            rw [hm1]
            exact one_ne_zero
          rw [χm.support_eq] at h5
          exact hfarp u h5
        rw [hm1, h4, sub_self, sub_zero, zero_smul, zero_smul]
      by_cases hp1 : χp u = 1
      · have h4 : χm u = 0 := by
          have h5 : u ∈ support χp := by
            change χp u ≠ 0
            rw [hp1]
            exact one_ne_zero
          rw [χp.support_eq] at h5
          exact hfarm u h5
        rw [hp1, h4, sub_zero, sub_self, zero_smul, zero_smul]
      rw [h3 hm1 hp1]
    change χm u • cP u + χp u • cQ u + _ = T
    rw [e1, e2, e3, ← add_smul, ← add_smul]
    have h4 : χm u + χp u + (1 - χm u - χp u) = 1 := by ring
    rw [h4, one_smul]
  have hmid : ∀ (u : ℝ × ℝ), u.1 ∈ Icc (-1 : ℝ) 1 → (u.2 = 0 ∨ u.2 = Planar.height u.1) →
      χm u ≠ 1 → χp u ≠ 1 → u.1 ∈ Icc (-1 + R / 2) (1 - R / 2) := by
    intro u hu h2 hm1 hp1
    have key : ∀ x0 : ℝ, |x0| = 1 → |u.1 - x0| < R / 2 → dist u (x0, 0) ≤ R := by
      intro x0 hx0 h
      rw [hdist]
      refine max_le (h.le.trans (by linarith)) ?_
      rcases h2 with h2 | h2
      · rw [h2, abs_zero]
        exact hR0.le
      · have h3 := abs_lt.mp h
        rcases abs_eq (zero_le_one' ℝ) |>.mp hx0 with rfl | rfl
        · rw [h2, Planar.height_of_ge (by linarith), abs_le]
          constructor <;> linarith [hu.2]
        · rw [h2, Planar.height_of_le (by linarith), abs_le]
          constructor <;> linarith [hu.1]
    constructor
    · by_contra h
      have h1 : |u.1 - -1| < R / 2 := by
        rw [abs_lt]
        constructor <;> linarith [hu.1, not_le.mp h]
      exact hm1 (χm.one_of_mem_closedBall (mem_closedBall.mpr (key (-1) (by norm_num) h1)))
    · by_contra h
      have h1 : |u.1 - 1| < R / 2 := by
        rw [abs_lt]
        constructor <;> linarith [hu.2, not_le.mp h]
      exact hp1 (χp.one_of_mem_closedBall (mem_closedBall.mpr (key 1 (by norm_num) h1)))
  have E3low : ∀ x ∈ Icc (-1 : ℝ) 1, E3 (x, 0) = Ξ0 x := by
    intro x hx
    refine glue (x, 0) (Ξ0 x) (fun h => ?_) (fun h => ?_) (fun h1 h2 => ?_)
    · rw [hdist, max_lt_iff, sub_neg_eq_add] at h
      have h3 := (hgN (show dist x (-1) < η by
        rw [Real.dist_eq, sub_neg_eq_add]
        exact lt_of_lt_of_le h.1 (by linarith))).2.2.1
      refine ContinuousLinearMap.ext fun w => ?_
      rw [h3 w]
      change fderiv ℝ (A.e ∘ D.cornerNeg) (((x - 0 + 1, 0), (0, 0))) (ic w) = _
      rw [sub_zero]
      rfl
    · rw [hdist, max_lt_iff] at h
      have h3 := (hgP (show dist x 1 < η' by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le h.1 (by linarith))).2.2.1
      refine ContinuousLinearMap.ext fun w => ?_
      rw [h3 w]
      change fderiv ℝ (A.e ∘ D.cornerPos) (((1 - x - 0, 0), (0, 0))) (ic w) = _
      rw [sub_zero]
      rfl
    · have h3 := hmid (x, 0) hx (Or.inl rfl) h1 h2
      have h4 := Planar.half_le_height (a := R / 2) (by linarith) h3
      have h5 : lam (x, 0) = 0 := by
        refine Real.smoothTransition.zero_of_nonpos ?_
        change (0 - Planar.height x / 2) * (8 / R) + 1 / 2 ≤ 0
        have h6 : 2 ≤ Planar.height x / 2 * (8 / R) := by
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          change R / 2 ≤ Planar.height x at h4
          linarith
        linarith
      rw [h5, zero_smul, zero_add, sub_zero, one_smul]
  have E3up : ∀ x ∈ Icc (-1 : ℝ) 1, E3 (x, Planar.height x) = Ξ1 x := by
    intro x hx
    refine glue (x, Planar.height x) (Ξ1 x) (fun h => ?_) (fun h => ?_) (fun h1 h2 => ?_)
    · rw [hdist, max_lt_iff, sub_neg_eq_add] at h
      have h' := abs_lt.mp h.1
      have hh : Planar.height x = 1 + x := Planar.height_of_le (by
        change -(2 * R) < x + 1 ∧ x + 1 < 2 * R at h'
        linarith)
      have h3 := (hgN (show dist x (-1) < η by
        rw [Real.dist_eq, sub_neg_eq_add]
        exact lt_of_lt_of_le h.1 (by linarith))).2.2.2
      refine ContinuousLinearMap.ext fun w => ?_
      rw [h3 w]
      change fderiv ℝ (A.e ∘ D.cornerNeg)
        (((x - Planar.height x + 1, 0), (Planar.height x, 0))) (ic w) = _
      have h4 : x - (1 + x) + 1 = 0 := by ring
      rw [hh, h4, add_comm 1 x]
      rfl
    · rw [hdist, max_lt_iff] at h
      have h' := abs_lt.mp h.1
      have hh : Planar.height x = 1 - x := Planar.height_of_ge (by
        change -(2 * R) < x - 1 ∧ x - 1 < 2 * R at h'
        linarith)
      have h3 := (hgP (show dist x 1 < η' by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le h.1 (by linarith))).2.2.2
      refine ContinuousLinearMap.ext fun w => ?_
      rw [h3 w]
      change fderiv ℝ (A.e ∘ D.cornerPos)
        (((1 - x - Planar.height x, 0), (Planar.height x, 0))) (ic w) = _
      rw [hh, sub_self]
      rfl
    · have h3 := hmid (x, Planar.height x) hx (Or.inr rfl) h1 h2
      have h4 := Planar.half_le_height (a := R / 2) (by linarith) h3
      have h5 : lam (x, Planar.height x) = 1 := by
        refine Real.smoothTransition.one_of_one_le ?_
        change 1 ≤ (Planar.height x - Planar.height x / 2) * (8 / R) + 1 / 2
        have h6 : 2 ≤ (Planar.height x - Planar.height x / 2) * (8 / R) := by
          have h7 : Planar.height x - Planar.height x / 2 = Planar.height x / 2 := by ring
          rw [h7, div_mul_div_comm, le_div_iff₀ (by positivity)]
          change R / 2 ≤ Planar.height x at h4
          linarith
        linarith
      rw [h5, one_smul, sub_self, zero_smul, add_zero]
  have hφat : ∀ u ∈ U3, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ φ3 u := fun u hu =>
    hφs.contMDiffAt (hU3.mem_nhds hu)
  have hmapat : ∀ u ∈ Planar.base, Planar.level u = 1 →
      DifferentiableAt ℝ (A.e ∘ Ann.map) u := by
    intro u hu hl
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ Ann.map u :=
      (hφat u (hbU hu)).congr_of_eventuallyEq (hφg u hl).symm
    exact (contMDiffAt_iff_contDiffAt.mp
      (A.contMDiff.contMDiffAt.comp u h1)).differentiableAt (by simp)
  have hbl : ∀ x ∈ Icc (-1 : ℝ) 1, ((x, 0) : ℝ × ℝ) ∈ Planar.base := fun x hx =>
    Planar.level_le_one.mp (Planar.level_lower hx).le
  have hbu : ∀ x ∈ Icc (-1 : ℝ) 1, (x, Planar.height x) ∈ Planar.base := fun x hx =>
    Planar.level_le_one.mp (Planar.level_upper hx).le
  have hdφ : ∀ u, Planar.level u = 1 → fderiv ℝ (A.e ∘ φ3) u = fderiv ℝ (A.e ∘ Ann.map) u := by
    intro u hl
    have h : (A.e ∘ φ3) =ᶠ[𝓝 u] (A.e ∘ Ann.map) := (hφg u hl).mono fun y hy => congrArg A.e hy
    exact h.fderiv_eq
  have along : ∀ (x : ℝ), x ∈ Icc (-1 : ℝ) 1 → ∀ (γ : ℝ → ℝ × ℝ) (γ' : ℝ × ℝ)
      (f : ℝ → V) (f' : EuclideanSpace ℝ (Fin A.N)), HasDerivAt γ γ' x →
      DifferentiableAt ℝ (A.e ∘ Ann.map) (γ x) → (∀ y ∈ Icc (-1 : ℝ) 1, Ann.map (γ y) = f y) →
      HasDerivAt (A.e ∘ f) f' x → fderiv ℝ (A.e ∘ Ann.map) (γ x) γ' = f' := by
    intro x hx γ γ' f f' hγ hd he hf
    have h1 := (hd.hasFDerivAt.comp_hasDerivAt x hγ).hasDerivWithinAt (s := Icc (-1 : ℝ) 1)
    have h2 : HasDerivWithinAt (A.e ∘ f) (fderiv ℝ (A.e ∘ Ann.map) (γ x) γ') (Icc (-1) 1) x :=
      h1.congr (fun y hy => (congrArg A.e (he y hy)).symm) (congrArg A.e (he x hx)).symm
    exact (uniqueDiffOn_Icc (by norm_num) x hx).eq_deriv _ h2 hf.hasDerivWithinAt
  have hαd : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (A.e ∘ α) (aL x) x := by
    intro x hx
    have h1 : DifferentiableAt ℝ (A.e ∘ (i ∘ D.tubeLeft)) ((x, 0) : SheetModel r) :=
      (contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp _
        (D.contMDiff_left.contMDiffAt.comp _ (D.isChartEmbedding_left.contMDiffOn.contMDiffAt
          (D.isChartEmbedding_left.isOpen.mem_nhds (hcoreL x hx)))))).differentiableAt (by simp)
    have h2 : HasDerivAt (fun u : ℝ => ((u, 0) : SheetModel r)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
    exact h1.hasFDerivAt.comp_hasDerivAt x h2
  have hβd : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (A.e ∘ β) (aR x) x := by
    intro x hx
    have h1 : DifferentiableAt ℝ (A.e ∘ (j ∘ D.tubeRight)) ((x, 0) : SheetModel s) :=
      (contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp _
        (D.contMDiff_right.contMDiffAt.comp _ (D.isChartEmbedding_right.contMDiffOn.contMDiffAt
          (D.isChartEmbedding_right.isOpen.mem_nhds (hcoreR x hx)))))).differentiableAt (by simp)
    have h2 : HasDerivAt (fun u : ℝ => ((u, 0) : SheetModel s)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x 0)
    exact h1.hasFDerivAt.comp_hasDerivAt x h2
  have dlow : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ v : ℝ × ℝ, fderiv ℝ (A.e ∘ φ3) (x, 0) v =
      v.1 • aL x + v.2 • (Ann.normalLower x - Planar.slope x • aL x) := by
    intro x hx v
    have hd := hmapat _ (hbl x hx) (Planar.level_lower hx)
    have h1 : fderiv ℝ (A.e ∘ Ann.map) (x, 0) (1, 0) = aL x :=
      along x hx (fun y => (y, 0)) (1, 0) α (aL x)
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x 0)) hd Ann.apply_lower (hαd x hx)
    have h2 := Ann.fderiv_lower x hx
    rw [h1] at h2
    have h3 : v = v.1 • (1, 0) + v.2 • (0, 1) := by
      simp
    rw [hdφ _ (Planar.level_lower hx)]
    conv_lhs => rw [h3]
    rw [map_add, map_smul, map_smul, h1, h2]
  have dup : ∀ x ∈ Icc (-1 : ℝ) 1,
      fderiv ℝ (A.e ∘ φ3) (x, Planar.height x) (1, Planar.slope x) = aR x ∧
      fderiv ℝ (A.e ∘ φ3) (x, Planar.height x) (Planar.slope x, -Planar.lift' x) =
        Ann.normalUpper x := by
    intro x hx
    have hd := hmapat _ (hbu x hx) (Planar.level_upper hx)
    rw [hdφ _ (Planar.level_upper hx)]
    exact ⟨along x hx (fun y => (y, Planar.height y)) (1, Planar.slope x) β (aR x)
      ((hasDerivAt_id x).prodMk (Planar.hasDerivAt_height x)) hd Ann.apply_upper (hβd x hx),
      Ann.fderiv_upper x hx⟩
  have hφα : ∀ x ∈ Icc (-1 : ℝ) 1, φ3 (x, 0) = α x := fun x hx =>
    ((hφg _ (Planar.level_lower hx)).self_of_nhds).trans (Ann.apply_lower x hx)
  have hφβ : ∀ x ∈ Icc (-1 : ℝ) 1, φ3 (x, Planar.height x) = β x := fun x hx =>
    ((hφg _ (Planar.level_upper hx)).self_of_nhds).trans (Ann.apply_upper x hx)
  have condlow : ∀ x ∈ Icc (-1 : ℝ) 1, Injective (Ξ0 x) ∧ (∀ a, Ξ0 x a ∈ A.tangent (α x)) ∧
      ∀ v a, B (α x) (fderiv ℝ (A.e ∘ φ3) (x, 0) v) (Ξ0 x a) = 0 := by
    intro x hx
    have htan : ∀ a, Ξ0 x a ∈ A.tangent (α x) := fun a => by
      rw [hΞ0v]
      exact (hTLinj x hx).2 _
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => ?_, htan, fun v a => ?_⟩
    · rw [hΞ0v] at hw
      have h1 := (hTLinj x hx).1 (hw.trans (map_zero _).symm)
      exact congrArg Prod.snd h1
    have haa : B (α x) (aL x) (Ξ0 x a) = 0 := by
      change B (α x) (aL x) (rawL x a -
        B (α x) (aL x) (rawL x a) • ((B (α x) (aL x) (aL x))⁻¹ • aL x)) = 0
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        inv_mul_cancel₀ (hdenL x hx).ne', mul_one, sub_self]
    have hmapx : Ann.map (x, 0) = α x := Ann.apply_lower x hx
    have hνm : Ann.normalLower x ∈ A.tangent (α x) := hmapx ▸ Ann.normalLower_mem x hx
    have hνa : B (α x) (Ann.normalLower x) (Ξ0 x a) = 0 := by
      have h1 := Ann.normalLower_orthogonal x hx (-(tL x a), a)
      rw [hmapx] at h1
      change B (α x) (TL x (-(tL x a), a)) (Ann.normalLower x) = 0 at h1
      rw [← hΞ0v] at h1
      rw [hB.symm (α x) _ hνm _ (htan a)]
      exact h1
    rw [dlow x hx]
    simp only [map_add, map_smul, map_sub, add_apply, smul_apply, sub_apply, haa, hνa,
      smul_zero, sub_zero, add_zero]
  have condup : ∀ x ∈ Icc (-1 : ℝ) 1, Injective (Ξ1 x) ∧ (∀ a, Ξ1 x a ∈ A.tangent (β x)) ∧
      ∀ v a, B (β x) (fderiv ℝ (A.e ∘ φ3) (x, Planar.height x) v) (Ξ1 x a) = 0 := by
    intro x hx
    set t1 : EuclideanSpace ℝ (Fin r) → ℝ := fun a =>
      B (β x) (Ann.normalUpper x) (Ann.frameUpper x a) *
        (B (β x) (Ann.normalUpper x) (Ann.normalUpper x))⁻¹ with ht1
    have hv : ∀ a, Ξ1 x a = (-(t1 a)) • Ann.normalUpper x + Ann.frameUpper x a := by
      intro a
      change Ann.frameUpper x a - B (β x) (Ann.normalUpper x) (Ann.frameUpper x a) •
        ((B (β x) (Ann.normalUpper x) (Ann.normalUpper x))⁻¹ • Ann.normalUpper x) = _
      rw [smul_smul, neg_smul]
      exact (neg_add_eq_sub _ _).symm
    have htan : ∀ a, Ξ1 x a ∈ A.tangent (β x) := fun a => by
      rw [hv]
      exact hFrm x hx _ a
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => ?_, htan, fun v a => ?_⟩
    · rw [hv] at hw
      exact (Ann.normalUpper_injective x hx _ w hw).2
    have hmapx : Ann.map (x, Planar.height x) = β x := Ann.apply_upper x hx
    have hR : ∀ (t : ℝ) (w : EuclideanSpace ℝ (Fin r)),
        B (β x) (aR x) (t • Ann.normalUpper x + Ann.frameUpper x w) = 0 := by
      intro t w
      have h := Ann.normalUpper_orthogonal x hx (1, 0) t w
      rwa [hmapx] at h
    have h1 : B (β x) (aR x) (Ξ1 x a) = 0 := by
      rw [hv]
      exact hR _ _
    have h2 : B (β x) (Ann.normalUpper x) (Ξ1 x a) = 0 := by
      change B (β x) (Ann.normalUpper x) (Ann.frameUpper x a -
        B (β x) (Ann.normalUpper x) (Ann.frameUpper x a) •
          ((B (β x) (Ann.normalUpper x) (Ann.normalUpper x))⁻¹ • Ann.normalUpper x)) = 0
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        inv_mul_cancel₀ (hdenR x hx).ne', mul_one, sub_self]
    set so := Planar.slope x with hso
    set mu := Planar.lift' x with hmu
    have hd : mu + so ^ 2 ≠ 0 := (Planar.lift'_add_sq_slope_pos x).ne'
    have hdec : v = ((mu * v.1 + so * v.2) / (mu + so ^ 2)) • (1, so) +
        ((so * v.1 - v.2) / (mu + so ^ 2)) • (so, -mu) := by
      refine Prod.ext ?_ ?_
      · change v.1 = (mu * v.1 + so * v.2) / (mu + so ^ 2) * 1 +
          (so * v.1 - v.2) / (mu + so ^ 2) * so
        field_simp
        ring
      · change v.2 = (mu * v.1 + so * v.2) / (mu + so ^ 2) * so +
          (so * v.1 - v.2) / (mu + so ^ 2) * -mu
        field_simp
        ring
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, map_smul, (dup x hx).1, (dup x hx).2, map_add, map_smul, map_smul,
      add_apply, smul_apply, smul_apply, h1, h2, smul_zero, smul_zero, add_zero]
  set κ : ℝ × ℝ → V := fun z => φ3 (z + c) with hκ
  set Uk : Set (ℝ × ℝ) := (fun z => z + c) ⁻¹' U3 with hUk
  have hUko : IsOpen Uk := hU3.preimage (continuous_id.add continuous_const)
  have hKU : Planar.shifted ⊆ Uk := by
    rintro _ ⟨w, hw, rfl⟩
    change w - c + c ∈ U3
    rw [sub_add_cancel]
    exact hbU hw
  have hκs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ κ Uk := by
    have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => z + c := contDiff_id.add contDiff_const
    exact hφs.comp h.contMDiff.contMDiffOn fun z hz => hz
  have hTκ : ∀ z, A.tangentMap κ z = fderiv ℝ (A.e ∘ φ3) (z + c) := fun z =>
    fderiv_comp_add_right (f := A.e ∘ φ3) c
  have hκimm : ∀ z ∈ Uk, Injective (A.tangentMap κ z) := by
    intro z hz
    rw [hTκ]
    exact (A.injective_mfderiv_iff_fderiv (hφat _ hz)).mp (hφi _ hz)
  have hκα : ∀ x ∈ Icc (-1 : ℝ) 1, κ ((x, 0) - c) = α x := fun x hx => by
    change φ3 ((x, 0) - c + c) = α x
    rw [sub_add_cancel]
    exact hφα x hx
  have hfr : ∀ z, Planar.level (z + c) = 1 → ∃ x ∈ Icc (-1 : ℝ) 1,
      z + c = (x, 0) ∨ z + c = (x, Planar.height x) := by
    intro z hz
    obtain ⟨t, ht⟩ := Planar.exists_boundaryLoop_eq hz
    rcases Planar.boundaryLoop_cases t with ⟨x, hx, h, -⟩ | ⟨x, hx, h, -⟩
    · exact ⟨x, hx, Or.inl (ht.symm.trans h)⟩
    · exact ⟨x, hx, Or.inr (ht.symm.trans h)⟩
  set E0 : ℝ × ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
    fun z => E3 (z + c) with hE0
  have hE0s : ContDiffOn ℝ ∞ E0 ((fun z => z + c) ⁻¹' V1) := by
    have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => z + c := contDiff_id.add contDiff_const
    exact hE3s.comp h.contDiffOn fun z hz => hz
  have hFV : ∀ z, Planar.level (z + c) = 1 → z ∈ (fun z => z + c) ⁻¹' V1 := by
    intro z hz
    obtain ⟨x, hx, h | h⟩ := hfr z hz
    · change (z + c).1 ∈ J
      rw [h]
      exact hIJ hx
    · change (z + c).1 ∈ J
      rw [h]
      exact hIJ hx
  have hE0b : ∀ z, Planar.level (z + c) = 1 → Injective (E0 z) ∧
      (∀ a, E0 z a ∈ A.tangent (κ z)) ∧ ∀ v a, B (κ z) (A.tangentMap κ z v) (E0 z a) = 0 := by
    intro z hz
    rw [hTκ]
    change Injective (E3 (z + c)) ∧ (∀ a, E3 (z + c) a ∈ A.tangent (φ3 (z + c))) ∧
      ∀ v a, B (φ3 (z + c)) (fderiv ℝ (A.e ∘ φ3) (z + c) v) (E3 (z + c) a) = 0
    obtain ⟨x, hx, h | h⟩ := hfr z hz
    · rw [h, E3low x hx, hφα x hx]
      exact condlow x hx
    · rw [h, E3up x hx, hφβ x hx]
      exact condup x hx
  obtain ⟨n, O, hns, hOo, hKO, hOU, hnO, hnF⟩ := A.exists_diskFrame hB hUko hKU hκs hκimm
    (r := r) (s := s) hs hVrs (hV1o.preimage (continuous_id.add continuous_const)) hFV hE0s hE0b
  set τ : EuclideanSpace ℝ (Fin (r + s)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]) with hτ
  set n' : ℝ × ℝ → EuclideanSpace ℝ (Fin (r + s)) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun z =>
    (n z).comp (τ : EuclideanSpace ℝ (Fin (r + s)) →L[ℝ]
      EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)) with hn'
  have hκinj : InjOn κ Planar.shifted := by
    intro a ha b hb h
    have h1 : ∀ z ∈ Planar.shifted, z + c ∈ Planar.base := by
      rintro _ ⟨w, hw, rfl⟩
      rwa [sub_add_cancel]
    exact add_right_cancel (hφinj (hbU (h1 a ha)) (hbU (h1 b hb)) h)
  obtain ⟨W, g, ν, hW, hKW, -, -, hνeq, -⟩ := A.exists_tube hB hUko hκs hκimm (s := r + s)
    (by rw [hVrs, finrank_prod, finrank_self]) (n := n') (hns.clm_comp contDiff_const) hOo hOU
    (fun z hz => by
      obtain ⟨h1, h2, h3, -⟩ := hnO z hz
      exact ⟨h1.comp τ.injective, fun w => h2 _, fun w v => h3 _ _⟩)
    Planar.isCompact_shifted hKO hκinj
  set lm : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin (r + s)) := fun q => (q.1 - c, τ.symm q.2) with hlm
  set li : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (r + s)) →
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) :=
    fun q => (q.1 + c, τ q.2) with hli
  have hΦ := hW.comp_diffeo (φ := lm) (ψ := li)
    ((contDiff_fst.sub contDiff_const).prodMk (τ.symm.contDiff.comp contDiff_snd))
    ((contDiff_fst.add contDiff_const).prodMk (τ.contDiff.comp contDiff_snd))
    (fun x => Prod.ext (add_sub_cancel_right _ _) (τ.symm_apply_apply _))
    (fun x => Prod.ext (sub_add_cancel _ _) (τ.apply_symm_apply _))
  set Φ : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) → V := ν ∘ lm with hΦd
  set W' : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)) := lm ⁻¹' W
    with hW'
  have hΦv : ∀ q ∈ W', Φ q = A.expA (A.formMetric hB) (φ3 q.1) (n (q.1 - c) q.2) := by
    intro q hq
    change ν (q.1 - c, τ.symm q.2) = _
    rw [hνeq _ _ hq]
    change A.expA (A.formMetric hB) (φ3 (q.1 - c + c)) (n (q.1 - c) (τ (τ.symm q.2))) = _
    rw [sub_add_cancel, τ.apply_symm_apply]
  have hbaseW : ∀ y ∈ Planar.base, ((y, 0, 0) :
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)) ∈ W' := by
    intro y hy
    change (y - c, τ.symm 0) ∈ W
    rw [map_zero]
    exact hKW ⟨mem_image_of_mem _ hy, rfl⟩
  have hΦ0 : ∀ y ∈ Planar.base, Φ (y, 0, 0) = φ3 y := by
    intro y hy
    rw [hΦv _ (hbaseW y hy)]
    change A.expA (A.formMetric hB) (φ3 y) (n (y - c) 0) = φ3 y
    rw [map_zero, A.expA_zero]
  have hΦc : ∀ q ∈ W', ContinuousAt Φ q := fun q hq =>
    hΦ.contMDiffOn.continuousOn.continuousAt (hΦ.isOpen.mem_nhds hq)
  have hsub : ∀ y ∈ Planar.base, y - c ∈ Planar.shifted := fun y hy => mem_image_of_mem _ hy
  have away : ∀ y0 ∈ Planar.base, ∀ Z : Set V, IsClosed Z → φ3 y0 ∉ Z →
      ∀ᶠ q in 𝓝 ((y0, 0, 0) :
        (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)), Φ q ∉ Z := by
    intro y0 hy0 Z hZ h
    refine (hΦc _ (hbaseW y0 hy0)).preimage_mem_nhds (hZ.isOpen_compl.mem_nhds ?_)
    rwa [hΦ0 y0 hy0]
  have cornercase : ∀ (y0 : ℝ × ℝ), y0 ∈ Planar.base → Planar.level y0 = 1 → y0.2 = 0 →
      ∀ (h : SheetModel r × SheetModel s → V) (k : V → SheetModel r × SheetModel s)
        (Wc : Set (SheetModel r × SheetModel s)), IsChartEmbedding (EV := EV) h k Wc →
      (∀ z ∈ Wc, h z ∈ range i ↔ z.2 = 0) → (∀ z ∈ Wc, h z ∈ range j ↔ z.1 = 0) →
      ball 0 δ ⊆ Wc → (∀ x ∈ h '' ball 0 δ, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x,
        B x a b = A.pullForm (cornerForm r s) k x a b) →
      ∀ (ℓ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ℓ → ∀ σ : ℝ, σ ≠ 0 →
      (∀ y, fderiv ℝ ℓ y = σ • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ) →
      ℓ y0 = 0 →
      (φ3 =ᶠ[𝓝 y0] fun y => h (((ℓ y, 0) : SheetModel r), ((y.2, 0) : SheetModel s))) →
      (∀ᶠ y in 𝓝 y0, E3 y = (fderiv ℝ (A.e ∘ h) (((ℓ y, 0), (y.2, 0)))).comp ic) →
      (∀ᶠ y in 𝓝 y0, (((ℓ y, 0), (y.2, 0)) : SheetModel r × SheetModel s) ∈ ball 0 δ) →
      (∀ᶠ y in 𝓝 y0, y.2 = Planar.height y.1 ↔ ℓ y = 0) →
      ∀ᶠ q in 𝓝 ((y0, 0, 0) :
          (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)),
        (Φ q ∈ range i ↔ q.1.2 = 0 ∧ q.2.2 = 0) ∧
          (Φ q ∈ range j ↔ q.1.2 = Planar.height q.1.1 ∧ q.2.1 = 0) := by
    intro y0 hy0 hl0 hy02 h k Wc hc hri hrj hδW hfl ℓ hℓc σ hσ hℓ hℓ0 hφh hE3h hΛb hheight
    have hz0 : Planar.level (y0 - c + c) = 1 := by rwa [sub_add_cancel]
    have hfr0 := hnF _ hz0
    have hsh : Tendsto (fun y : ℝ × ℝ => y - c) (𝓝 y0) (𝓝 (y0 - c)) :=
      (continuous_id.sub continuous_const).tendsto y0
    have hO0 : ∀ᶠ y in 𝓝 y0, y - c ∈ O := hsh.eventually (hOo.mem_nhds (hKO (hsub y0 hy0)))
    have hU0 : ∀ᶠ y in 𝓝 y0, y ∈ U3 := hU3.mem_nhds (hbU hy0)
    have hfr' : ∀ᶠ y in 𝓝 y0, Injective (n (y - c)) ∧
        (∀ w, n (y - c) w ∈ A.tangent (φ3 y)) ∧
        (∀ w v, B (φ3 y) (fderiv ℝ (A.e ∘ φ3) y v) (n (y - c) w) = 0) ∧
        (∀ a b, B (φ3 y) (n (y - c) (a, 0)) (n (y - c) (0, b)) = 0) ∧
        ∀ a, n (y - c) (a, 0) = fderiv ℝ (A.e ∘ h)
          (((ℓ y, 0) : SheetModel r), ((y.2, 0) : SheetModel s))
          (((0, a) : SheetModel r), (0 : SheetModel s)) := by
      filter_upwards [hsh.eventually hfr0, hO0, hU0, hφh.eventuallyEq_nhds, hE3h, hΛb]
        with y h1 h2 h3 h4 h5 h6
      have hyc : y - c + c = y := sub_add_cancel _ _
      have hκy : κ (y - c) = φ3 y := congrArg φ3 hyc
      have hTy : A.tangentMap κ (y - c) = fderiv ℝ (A.e ∘ φ3) y := by
        rw [hTκ, hyc]
      obtain ⟨n1, n2, n3, n4⟩ := hnO _ h2
      rw [hκy] at n2 n3 n4
      rw [hTy] at n3
      refine ⟨n1, n2, n3, n4, fun a => ?_⟩
      set X : SheetModel r × SheetModel s := ((ℓ y, 0), (y.2, 0)) with hX
      have hXW : X ∈ Wc := hδW h6
      have hφy : φ3 y = h X := h4.self_of_nhds
      have hE0y : E0 (y - c) a = fderiv ℝ (A.e ∘ h) X (ic a) := by
        change E3 (y - c + c) a = _
        rw [hyc, h5]
        rfl
      have hdφy : ∀ v : ℝ × ℝ, fderiv ℝ (A.e ∘ φ3) y v =
          fderiv ℝ (A.e ∘ h) X (((σ * v.1 - v.2, 0), (v.2, 0))) := by
        intro v
        have e1 : (A.e ∘ φ3) =ᶠ[𝓝 y] (A.e ∘ h) ∘
            fun y => (((ℓ y, 0) : SheetModel r), ((y.2, 0) : SheetModel s)) :=
          h4.mono fun z hz => congrArg A.e hz
        have e2 : DifferentiableAt ℝ (A.e ∘ h) X :=
          (contMDiffAt_iff_contDiffAt.mp (A.contMDiff.contMDiffAt.comp X
            (hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hXW)))).differentiableAt (by simp)
        have e3 : HasFDerivAt
            (fun y => (((ℓ y, 0) : SheetModel r), ((y.2, 0) : SheetModel s)))
            (((fderiv ℝ ℓ y).prod 0).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) y :=
          (((hℓc.differentiable (by simp) y).hasFDerivAt).prodMk (hasFDerivAt_const _ _)).prodMk
            (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
        rw [e1.fderiv_eq, (e2.hasFDerivAt.comp y e3).fderiv]
        change fderiv ℝ (A.e ∘ h) X (((fderiv ℝ ℓ y v, 0), (v.2, 0))) = _
        rw [hℓ]
        rfl
      rw [← show ic a = (((0, a) : SheetModel r), (0 : SheetModel s)) from rfl, ← hE0y]
      refine h1 a ?_ fun v => ?_
      · rw [hE0y, hκy, hφy]
        exact A.fderiv_mem_tangent (chartd h k Wc hc X hXW) _
      · rw [hκy, hTy, hE0y, hdφy, hφy, flatB h k Wc hc hδW hfl X h6, cornerForm_apply]
        change sheetForm r (σ * v.1 - v.2, 0) (0, a) + sheetForm s (v.2, 0) 0 = 0
        rw [sheetForm_apply, sheetForm_apply]
        simp
    have hform := A.corner_normal_form hB hc hdimF.symm hδ hδW hfl hℓc hσ hℓ hℓ0 hy02 hφh
      (n := fun y => n (y - c)) (hns.continuous.comp (continuous_id.sub continuous_const)) hfr'
    have hW0 : ∀ᶠ q in 𝓝 ((y0, 0, 0) :
        (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)), q ∈ W' :=
      hΦ.isOpen.mem_nhds (hbaseW y0 hy0)
    filter_upwards [hform, hW0, (continuous_fst.tendsto ((y0, 0, 0) :
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s))).eventually hheight]
      with q h1 h2 h3
    obtain ⟨b', hb', hmem, he⟩ := h1
    have hΦq : Φ q = h ((ℓ q.1, q.2.1), (q.1.2, b')) := (hΦv q h2).trans he
    rw [hΦq, hri _ hmem, hrj _ hmem]
    constructor
    · rw [Prod.ext_iff]
      exact and_congr Iff.rfl hb'
    · rw [Prod.ext_iff]
      exact and_congr h3.symm Iff.rfl
  have sheetcase : ∀ (x0 : ℝ), x0 ∈ Ioo (-1 : ℝ) 1 → ∀ (k : ℝ → ℝ), ContDiff ℝ ∞ k →
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
        (ι : F →L[ℝ] EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)), Injective ι →
      ∀ (pr : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) → ℝ × F),
        Continuous pr → (∀ p : ℝ × F, pr (((p.1, k p.1), ι p.2)) = p) →
      (x0, k x0) ∈ Planar.base → Planar.level (x0, k x0) = 1 →
      ∀ (a' : EuclideanSpace ℝ (Fin A.N)),
        HasDerivAt (A.e ∘ fun x => φ3 (x, k x)) a' x0 → a' ≠ 0 →
        a' ∈ A.tangent (φ3 (x0, k x0)) →
        (∀ w, B (φ3 (x0, k x0)) a' (n ((x0, k x0) - c) w) = 0) →
      ∀ (Z : Set V),
        (∀ᶠ p in 𝓝 ((x0, 0) : ℝ × F),
          A.expA (A.formMetric hB) (φ3 (p.1, k p.1)) (n ((p.1, k p.1) - c) (ι p.2)) ∈ Z) →
        (∀ σ : ℝ × F → V, (∀ᶠ p in 𝓝 ((x0, 0) : ℝ × F),
            ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, EV) ∞ σ p) → σ (x0, 0) = φ3 (x0, k x0) →
          (∀ᶠ p in 𝓝 ((x0, 0) : ℝ × F), σ p ∈ Z) →
          Injective (fderiv ℝ (A.e ∘ σ) (x0, 0)) →
          ∀ S ∈ 𝓝 ((x0, 0) : ℝ × F), ∀ᶠ v in 𝓝 (σ (x0, 0)), v ∈ Z → v ∈ σ '' S) →
      ∀ᶠ q in 𝓝 (((x0, k x0), 0, 0) :
          (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)),
        (Φ q ∈ Z ↔ q = (((pr q).1, k (pr q).1), ι (pr q).2)) := by
    intro x0 hx0 k hk F _ _ _ ι hι pr hpr hps hb0 hl0 a' ha' ha'0 ha't hperp Z hZ hsurj
    set y0 : ℝ × ℝ := (x0, k x0) with hy0
    set slice : ℝ × F → (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) :=
      fun p => ((p.1, k p.1), ι p.2) with hslice
    have hslc : Continuous slice :=
      (continuous_fst.prodMk (hk.continuous.comp continuous_fst)).prodMk
        (ι.continuous.comp continuous_snd)
    have hsl0 : slice (x0, 0) = (y0, 0, 0) := by
      change ((x0, k x0), ι 0) = (y0, 0, 0)
      rw [map_zero]
      rfl
    have hsW : slice (x0, 0) ∈ W' := hsl0 ▸ hbaseW y0 hb0
    set Zf : ℝ → F →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun x => (n ((x, k x) - c)).comp ι with hZf
    set αk : ℝ → V := fun x => φ3 (x, k x) with hαk
    set σ : ℝ × F → V := fun p => A.expA (A.formMetric hB) (αk p.1) (Zf p.1 p.2) with hσ
    have hZfs : ContDiff ℝ ∞ Zf :=
      (hns.comp ((contDiff_id.prodMk hk).sub contDiff_const)).clm_comp contDiff_const
    have hαks : ∀ᶠ x in 𝓝 x0, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ αk x := by
      have h1 : ContDiff ℝ ∞ fun x => ((x, k x) : ℝ × ℝ) := contDiff_id.prodMk hk
      have h2 : ∀ᶠ x in 𝓝 x0, (x, k x) ∈ U3 :=
        h1.continuous.continuousAt.preimage_mem_nhds (hU3.mem_nhds (hbU hb0))
      filter_upwards [h2] with x hx
      exact (hφat _ hx).comp x h1.contMDiff.contMDiffAt
    have hσs := A.eventually_contMDiffAt_expA_frame (A.formMetric hB) hαks hZfs
    have hZt : ∀ a, Zf x0 a ∈ A.tangent (αk x0) := by
      intro a
      have h1 := (hnO _ (hKO (hsub y0 hb0))).2.1 (ι a)
      have h2 : κ (y0 - c) = φ3 y0 := congrArg φ3 (sub_add_cancel _ _)
      rwa [h2] at h1
    have hσ0 : σ (x0, 0) = φ3 y0 := by
      change A.expA (A.formMetric hB) (φ3 y0) (Zf x0 0) = φ3 y0
      rw [map_zero, A.expA_zero]
    have hσd : Injective (fderiv ℝ (A.e ∘ σ) (x0, 0)) := by
      refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
      have h1 := A.fderiv_e_expA_frame (A.formMetric hB) ha' hZt hσs.self_of_nhds p.1 p.2
      have h2 : p.1 • a' + Zf x0 p.2 = 0 := h1.symm.trans hp
      have h3 := congrArg (B (φ3 y0) a') h2
      rw [map_add, map_smul, map_zero, smul_eq_mul] at h3
      have h4 : B (φ3 y0) a' (Zf x0 p.2) = 0 := hperp _
      rw [h4, add_zero] at h3
      have h5 : p.1 = 0 :=
        (mul_eq_zero.mp h3).resolve_right (hB.pos _ _ ha't ha'0).ne'
      rw [h5, zero_smul, zero_add] at h2
      have h6 := (hnO _ (hKO (hsub y0 hb0))).1
      have h7 : ι p.2 = 0 := h6 (h2.trans (map_zero _).symm)
      exact Prod.ext h5 (hι (h7.trans (map_zero ι).symm))
    have hΦσ : ∀ᶠ p in 𝓝 ((x0, 0) : ℝ × F), Φ (slice p) = σ p := by
      filter_upwards [hslc.continuousAt.preimage_mem_nhds (hΦ.isOpen.mem_nhds hsW)] with p hp
      exact hΦv _ hp
    have hmem : ∀ᶠ p in 𝓝 ((x0, 0) : ℝ × F), Φ (slice p) ∈ Z := by
      filter_upwards [hΦσ, hZ] with p h1 h2
      rw [h1]
      exact h2
    have hsur : ∀ S ∈ 𝓝 ((x0, 0) : ℝ × F), ∀ᶠ v in 𝓝 (Φ (slice (x0, 0))), v ∈ Z →
        v ∈ (Φ ∘ slice) '' S := by
      intro S hS
      have h1 := hsurj σ hσs hσ0 hZ hσd (S ∩ {p | Φ (slice p) = σ p}) (Filter.inter_mem hS hΦσ)
      rw [hΦσ.self_of_nhds]
      filter_upwards [h1] with v hv hvZ
      obtain ⟨p, hp, hpv⟩ := hv hvZ
      exact ⟨p, hp.1, hp.2.trans hpv⟩
    have h := mem_iff_of_slice (Φ := Φ) (Φi := li ∘ g) hΦ.isOpen hΦ.left_inv hslc hpr hps hsW
      (hΦc _ hsW) hmem hsur
    rwa [hsl0] at h
  have hlocal : ∀ y0 ∈ Planar.base, ∀ᶠ q in 𝓝 ((y0, 0, 0) :
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)),
      (Φ q ∈ range i ↔ q.1.2 = 0 ∧ q.2.2 = 0) ∧
        (Φ q ∈ range j ↔ q.1.2 = Planar.height q.1.1 ∧ q.2.1 = 0) := by
    intro y0 hy0
    have hx0 : y0.1 ∈ Icc (-1 : ℝ) 1 := (Planar.base_subset hy0).1
    have hf1 : Tendsto (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) =>
        q.1) (𝓝 (y0, 0, 0)) (𝓝 y0) := continuous_fst.tendsto _
    have hhc : Continuous fun y : ℝ × ℝ => Planar.height y.1 :=
      Planar.contDiff_height.continuous.comp continuous_fst
    have off : ∀ (f g' : ℝ × ℝ → ℝ), Continuous f → Continuous g' → f y0 ≠ g' y0 →
        ∀ᶠ q in 𝓝 ((y0, 0, 0) :
          (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)), f q.1 ≠ g' q.1 := by
      intro f g' hf hg' h
      have h1 : IsOpen {y | f y ≠ g' y} := (isClosed_eq hf hg').isOpen_compl
      exact hf1.eventually (h1.mem_nhds h)
    by_cases h2 : y0.2 = 0
    · have hy0e : y0 = (y0.1, 0) := Prod.ext rfl h2
      rcases hx0.1.eq_or_lt with hm1 | hm1
      · have hp0 : y0 = (-1, 0) := by rw [hy0e, ← hm1]
        have hℓd : ∀ y : ℝ × ℝ, fderiv ℝ (fun y : ℝ × ℝ => y.1 - y.2 + 1) y =
            (1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ := by
          intro y
          rw [one_smul]
          exact ((hasFDerivAt_fst.sub hasFDerivAt_snd).add_const 1).fderiv
        have hℓ0 : y0.1 - y0.2 + 1 = 0 := by
          rw [hp0]
          norm_num
        have hΛc : Continuous fun y : ℝ × ℝ =>
            (((y.1 - y.2 + 1, 0), (y.2, 0)) : SheetModel r × SheetModel s) := hΛmc.continuous
        have hΛ0 : (((y0.1 - y0.2 + 1, 0), (y0.2, 0)) : SheetModel r × SheetModel s) = 0 := by
          rw [hℓ0, h2]
          rfl
        have hΛb : ∀ᶠ y in 𝓝 y0, (((y.1 - y.2 + 1, 0), (y.2, 0)) :
            SheetModel r × SheetModel s) ∈ ball 0 δ := by
          refine hΛc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
          rw [hΛ0]
          exact mem_ball_self hδ
        refine cornercase y0 hy0 (by rw [hp0]; exact Planar.level_lower h1I) h2 _ _ _
          hm.isChartEmbedding hm.mem_range_left hm.mem_range_right hδm hfm
          (fun y => y.1 - y.2 + 1) ((contDiff_fst.sub contDiff_snd).add contDiff_const) 1
          one_ne_zero hℓd hℓ0 ?_ ?_ hΛb ?_
        · have h3 := hφg y0 (by rw [hp0]; exact Planar.level_lower h1I)
          refine h3.trans ?_
          rw [hp0]
          exact Ann.eventually_neg
        · have h3 : ∀ᶠ y in 𝓝 y0, χm y = 1 := by
            rw [hp0]
            exact χm.eventuallyEq_one
          have h4 : ∀ᶠ y in 𝓝 y0, χp y = 0 := by
            have h5 : ∀ᶠ y in 𝓝 y0, dist y (-1, 0) < 2 * R := by
              rw [hp0]
              exact ball_mem_nhds _ (by positivity)
            exact h5.mono fun y hy => hfarp y hy
          filter_upwards [h3, h4] with y h3 h4
          change χm y • cP y + χp y • cQ y + (1 - χm y - χp y) • _ = _
          rw [h3, h4, one_smul, zero_smul, add_zero, sub_self, sub_zero, zero_smul, add_zero]
        · have h3 : ∀ᶠ y in 𝓝 y0, y.1 < -(1 / 2) :=
            continuous_fst.continuousAt.eventually_lt continuousAt_const
              (by rw [hp0]; norm_num)
          filter_upwards [h3] with y hy
          rw [Planar.height_of_le hy.le]
          constructor <;> intro h <;> linarith
      rcases hx0.2.eq_or_lt with hp1 | hp1
      · have hp0 : y0 = (1, 0) := by rw [hy0e, hp1]
        have hℓd : ∀ y : ℝ × ℝ, fderiv ℝ (fun y : ℝ × ℝ => 1 - y.1 - y.2) y =
            (-1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ := by
          intro y
          rw [neg_one_smul]
          exact ((hasFDerivAt_fst.const_sub 1).sub hasFDerivAt_snd).fderiv
        have hℓ0 : 1 - y0.1 - y0.2 = 0 := by
          rw [hp0]
          norm_num
        have hΛc : Continuous fun y : ℝ × ℝ =>
            (((1 - y.1 - y.2, 0), (y.2, 0)) : SheetModel r × SheetModel s) := hΛpc.continuous
        have hΛ0 : (((1 - y0.1 - y0.2, 0), (y0.2, 0)) : SheetModel r × SheetModel s) = 0 := by
          rw [hℓ0, h2]
          rfl
        have hΛb : ∀ᶠ y in 𝓝 y0, (((1 - y.1 - y.2, 0), (y.2, 0)) :
            SheetModel r × SheetModel s) ∈ ball 0 δ := by
          refine hΛc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
          rw [hΛ0]
          exact mem_ball_self hδ
        refine cornercase y0 hy0 (by rw [hp0]; exact Planar.level_lower h2I) h2 _ _ _
          hp.isChartEmbedding hp.mem_range_left hp.mem_range_right hδp hfp
          (fun y => 1 - y.1 - y.2) ((contDiff_const.sub contDiff_fst).sub contDiff_snd) (-1)
          (neg_ne_zero.mpr one_ne_zero) hℓd hℓ0 ?_ ?_ hΛb ?_
        · have h3 := hφg y0 (by rw [hp0]; exact Planar.level_lower h2I)
          refine h3.trans ?_
          rw [hp0]
          exact Ann.eventually_pos
        · have h3 : ∀ᶠ y in 𝓝 y0, χp y = 1 := by
            rw [hp0]
            exact χp.eventuallyEq_one
          have h4 : ∀ᶠ y in 𝓝 y0, χm y = 0 := by
            have h5 : ∀ᶠ y in 𝓝 y0, dist y (1, 0) < 2 * R := by
              rw [hp0]
              exact ball_mem_nhds _ (by positivity)
            exact h5.mono fun y hy => hfarm y hy
          filter_upwards [h3, h4] with y h3 h4
          change χm y • cP y + χp y • cQ y + (1 - χm y - χp y) • _ = _
          rw [h3, h4, one_smul, zero_smul, zero_add, sub_zero, sub_self, zero_smul, add_zero]
        · have h3 : ∀ᶠ y in 𝓝 y0, 1 / 2 < y.1 :=
            continuousAt_const.eventually_lt continuous_fst.continuousAt
              (by rw [hp0]; norm_num)
          filter_upwards [h3] with y hy
          rw [Planar.height_of_ge hy.le]
          constructor <;> intro h <;> linarith
      have hx : y0.1 ∈ Ioo (-1 : ℝ) 1 := ⟨hm1, hp1⟩
      have hxI : y0.1 ∈ Icc (-1 : ℝ) 1 := hx0
      have hhx := Planar.height_pos hx
      have hjn : φ3 y0 ∉ range j := by
        rw [hy0e, hφα _ hxI]
        exact D.miss_left _ hx
      have hj := away y0 hy0 (range j) hjc hjn
      have hne := off (fun y => y.2) (fun y => Planar.height y.1) continuous_snd hhc
        (show y0.2 ≠ Planar.height y0.1 by
          rw [h2]
          exact hhx.ne)
      set pr : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →
          ℝ × EuclideanSpace ℝ (Fin r) := fun q => (q.1.1, q.2.1) with hpr
      have hbase0 : ((y0.1, (0 : ℝ)) : ℝ × ℝ) ∈ Planar.base := hbl _ hxI
      have hnA : ∀ a, n ((y0.1, 0) - c) (a, 0) = Ξ0 y0.1 a := by
        intro a
        have hz : Planar.level ((y0.1, 0) - c + c) = 1 := by
          rw [sub_add_cancel]
          exact Planar.level_lower hxI
        have h3 := (hnF _ hz).self_of_nhds a
        have h4 : E0 ((y0.1, 0) - c) = Ξ0 y0.1 := by
          change E3 ((y0.1, 0) - c + c) = Ξ0 y0.1
          rw [sub_add_cancel]
          exact E3low _ hxI
        rw [h4] at h3
        obtain ⟨-, c2, c3⟩ := condlow _ hxI
        refine h3 ?_ fun v => ?_
        · rw [hκα _ hxI]
          exact c2 a
        · rw [hκα _ hxI, hTκ, sub_add_cancel]
          exact c3 v a
      have hperp : ∀ w, B (φ3 (y0.1, 0)) (aL y0.1) (n ((y0.1, 0) - c) w) = 0 := by
        intro w
        have h3 := (hnO _ (hKO (hsub _ hbase0))).2.2.1 w (1, 0)
        have h4 : κ ((y0.1, 0) - c) = φ3 (y0.1, 0) := congrArg φ3 (sub_add_cancel _ _)
        have h5 : A.tangentMap κ ((y0.1, 0) - c) (1, 0) = aL y0.1 := by
          rw [hTκ, sub_add_cancel, dlow _ hxI]
          simp
        rwa [h4, h5] at h3
      have hsheet := sheetcase y0.1 hx (fun _ => 0) contDiff_const (EuclideanSpace ℝ (Fin r))
        (ContinuousLinearMap.inl ℝ _ _) (fun a b h => congrArg Prod.fst h) pr
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
        (fun p => rfl) hbase0 (Planar.level_lower hxI) (aL y0.1)
        (by
          refine (hαd _ hxI).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x hx'
          exact congrArg A.e (hφα x (Ioo_subset_Icc_self hx')))
        (haLne _ hxI)
        (by
          rw [hφα _ hxI]
          exact (hTLinj _ hxI).2 _)
        hperp (range i)
        (by
          have hgeo := hgi y0.1 hxI
          have hΓ : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin r) => (α p.1, Ξ0 p.1 p.2))
              (𝓝 (y0.1, 0)) (𝓝 (D.pointLeft y0.1, 0)) := by
            have h1 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin r) => (α p.1, Ξ0 p.1 p.2))
                (y0.1, 0) := by
              have h2' : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin r) => α p.1) (y0.1, 0) :=
                ContinuousAt.comp (x := (y0.1, (0 : EuclideanSpace ℝ (Fin r)))) (f := Prod.fst)
                  (hαs _ (hcoreL _ hxI)).continuousAt continuousAt_fst
              have h3' : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin r) => Ξ0 p.1) (y0.1, 0) :=
                ContinuousAt.comp (x := (y0.1, (0 : EuclideanSpace ℝ (Fin r)))) (f := Prod.fst)
                  (hΞ0s _ hxI).self_of_nhds.continuousAt continuousAt_fst
              exact h2'.prodMk (h3'.clm_apply continuousAt_snd)
            have h4' := h1.tendsto
            rwa [map_zero] at h4'
          have hdomL : ∀ᶠ p in 𝓝 ((y0.1, 0) : ℝ × EuclideanSpace ℝ (Fin r)),
              (p.1, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft ∧ p.1 ∈ Ioo (-1 : ℝ) 1 :=
            (continuous_fst.tendsto ((y0.1, 0) : ℝ × EuclideanSpace ℝ (Fin r))).eventually
              ((show ∀ᶠ x in 𝓝 y0.1, (x, (0 : EuclideanSpace ℝ (Fin r))) ∈ D.domainLeft from
                hdom0L.mem_nhds (hcoreL _ hxI)).and (Ioo_mem_nhds hx.1 hx.2))
          filter_upwards [hΓ.eventually hgeo, hdomL] with p h1 h2'
          have hpI := Ioo_subset_Icc_self h2'.2
          have h3 : n ((p.1, 0) - c) (p.2, 0) = Ξ0 p.1 p.2 := by
            have hz : Planar.level ((p.1, 0) - c + c) = 1 := by
              rw [sub_add_cancel]
              exact Planar.level_lower hpI
            have h3 := (hnF _ hz).self_of_nhds p.2
            have h4 : E0 ((p.1, 0) - c) = Ξ0 p.1 := by
              change E3 ((p.1, 0) - c + c) = Ξ0 p.1
              rw [sub_add_cancel]
              exact E3low _ hpI
            rw [h4] at h3
            obtain ⟨-, c2, c3⟩ := condlow _ hpI
            refine h3 ?_ fun v => ?_
            · rw [hκα _ hpI]
              exact c2 _
            · rw [hκα _ hpI, hTκ, sub_add_cancel]
              exact c3 v _
          change A.expA (A.formMetric hB) (φ3 (p.1, 0)) (n ((p.1, 0) - c) (p.2, 0)) ∈ range i
          rw [h3, hφα _ hpI]
          have hκd : MDifferentiableAt 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (p.1, 0) :=
            (D.isChartEmbedding_left.contMDiffOn.contMDiffAt
              (D.isChartEmbedding_left.isOpen.mem_nhds h2'.1)).mdifferentiableAt (by simp)
          have h5 := mfderiv_comp ((p.1, 0) : SheetModel r) (g := A.e ∘ i) (f := D.tubeLeft)
            ((A.contMDiff.comp D.contMDiff_left).mdifferentiableAt
              (x := D.tubeLeft (p.1, 0)) (by simp)) hκd
          rw [mfderiv_eq_fderiv] at h5
          refine h1 (D.tubeLeft (p.1, 0)) ((show SheetModel r →L[ℝ] EM from
            mfderiv 𝓘(ℝ, SheetModel r) 𝓘(ℝ, EM) D.tubeLeft (p.1, 0)) (-(tL p.1 p.2), p.2)) rfl ?_
          rw [hΞ0v]
          exact (DFunLike.congr_fun h5 _).symm)
        (fun σ h1 h2' h3 h4 => Θ.eventually_mem_image D.embedding_left D.isChartEmbedding_left
          (Θ.core_subset ⟨⟨hxI, rfl⟩, rfl⟩) h1 (h2'.trans (hφα _ hxI)) h3 h4)
      rw [← hy0e] at hsheet
      filter_upwards [hj, hne, hsheet] with q h3 h4 h5
      refine ⟨h5.trans ?_, iff_of_false h3 fun h => h4 h.1⟩
      constructor
      · intro h
        rw [h]
        exact ⟨rfl, rfl⟩
      · intro h
        exact Prod.ext (Prod.ext rfl h.1) (Prod.ext rfl h.2)
    by_cases h3 : y0.2 = Planar.height y0.1
    · have hy0e : y0 = (y0.1, Planar.height y0.1) := Prod.ext rfl h3
      have hx : y0.1 ∈ Ioo (-1 : ℝ) 1 := by
        refine ⟨hx0.1.lt_of_ne fun h => h2 ?_, hx0.2.lt_of_ne fun h => h2 ?_⟩
        · rw [h3, ← h, Planar.height_neg_one]
        · rw [h3, h, Planar.height_one]
      have hxI : y0.1 ∈ Icc (-1 : ℝ) 1 := hx0
      have hin : φ3 y0 ∉ range i := by
        rw [hy0e, hφβ _ hxI]
        exact D.miss_right _ hx
      have hi := away y0 hy0 (range i) hic hin
      have hne := off (fun y => y.2) (fun _ => 0) continuous_snd continuous_const h2
      set pr : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →
          ℝ × EuclideanSpace ℝ (Fin s) := fun q => (q.1.1, q.2.2) with hpr
      have hbase0 : (y0.1, Planar.height y0.1) ∈ Planar.base := hbu _ hxI
      have hzb : ∀ x ∈ Icc (-1 : ℝ) 1, κ ((x, Planar.height x) - c) = β x := fun x hx => by
        change φ3 ((x, Planar.height x) - c + c) = β x
        rw [sub_add_cancel]
        exact hφβ x hx
      have hHj : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ b : EuclideanSpace ℝ (Fin s),
          n ((x, Planar.height x) - c) (0, b) ∈ LinearMap.range (TR x).toLinearMap := by
        intro x hx b
        set z : ℝ × ℝ := (x, Planar.height x) - c with hz
        have hzl : Planar.level (z + c) = 1 := by
          rw [hz, sub_add_cancel]
          exact Planar.level_upper hx
        have hzO : z ∈ O := hKO (hsub _ (hbu x hx))
        obtain ⟨-, n2, n3, n4⟩ := hnO z hzO
        have hκz : κ z = β x := hzb x hx
        have hTz : A.tangentMap κ z = fderiv ℝ (A.e ∘ φ3) (x, Planar.height x) := by
          rw [hTκ, hz, sub_add_cancel]
        set h := n z (0, b) with hh
        have hht : h ∈ A.tangent (β x) := hκz ▸ n2 _
        have hperpd : ∀ v, B (β x) (fderiv ℝ (A.e ∘ φ3) (x, Planar.height x) v) h = 0 := by
          intro v
          have h1 := n3 (0, b) v
          rwa [hκz, hTz] at h1
        have hΞn : ∀ a, n z (a, 0) = Ξ1 x a := by
          intro a
          have h1 := (hnF _ hzl).self_of_nhds a
          have h2' : E0 z = Ξ1 x := by
            change E3 (z + c) = Ξ1 x
            rw [hz, sub_add_cancel]
            exact E3up _ hx
          rw [h2'] at h1
          obtain ⟨-, c2, c3⟩ := condup _ hx
          refine h1 ?_ fun v => ?_
          · rw [hκz]
            exact c2 _
          · rw [hκz, hTz]
            exact c3 v _
        have hhΞ : ∀ a, B (β x) h (Ξ1 x a) = 0 := by
          intro a
          have h1 := n4 a b
          rw [hκz, hΞn] at h1
          rw [hB.symm _ _ hht _ ((condup x hx).2.1 a)]
          exact h1
        have hhν : B (β x) h (Ann.normalUpper x) = 0 := by
          have h1 := hperpd (Planar.slope x, -Planar.lift' x)
          rw [(dup x hx).2] at h1
          rw [hB.symm _ _ hht _ (hν1m x hx)]
          exact h1
        set Ψ : ℝ × EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
          (ContinuousLinearMap.toSpanSingleton ℝ (Ann.normalUpper x)).coprod (Ann.frameUpper x)
          with hΨ
        have hΨv : ∀ u : ℝ × EuclideanSpace ℝ (Fin r),
            Ψ u = u.1 • Ann.normalUpper x + Ann.frameUpper x u.2 := fun u => rfl
        refine A.mem_of_orthogonal_complement hB (LinearMap.range (TR x).toLinearMap)
          (by rintro _ ⟨v, rfl⟩; exact (hTRinj x hx).2 v) Ψ
          (fun u => by rw [hΨv]; exact hFrm x hx _ _)
          ((injective_iff_map_eq_zero _).mpr fun u hu => by
            rw [hΨv] at hu
            have h1 := Ann.normalUpper_injective x hx _ _ hu
            exact Prod.ext h1.1 h1.2)
          (by
            rintro _ ⟨v, rfl⟩ u
            have h1 := Ann.normalUpper_orthogonal x hx v u.1 u.2
            rw [Ann.apply_upper x hx] at h1
            exact h1)
          (by
            have h1 : finrank ℝ (A.tangent (β x)) = finrank ℝ EV :=
              LinearMap.finrank_range_of_inj (A.injective_mfderiv (β x))
            rw [h1, LinearMap.finrank_range_of_inj (hTRinj x hx).1, D.dim_eq]
            simp only [finrank_prod, finrank_self, finrank_euclideanSpace_fin]
            ring)
          hht fun u => ?_
        have h1 : Ann.frameUpper x u.2 = Ξ1 x u.2 +
            (B (β x) (Ann.normalUpper x) (Ann.frameUpper x u.2) *
              (B (β x) (Ann.normalUpper x) (Ann.normalUpper x))⁻¹) • Ann.normalUpper x := by
          change _ = Ann.frameUpper x u.2 -
            B (β x) (Ann.normalUpper x) (Ann.frameUpper x u.2) •
              ((B (β x) (Ann.normalUpper x) (Ann.normalUpper x))⁻¹ • Ann.normalUpper x) + _
          rw [smul_smul, sub_add_cancel]
        rw [hΨv, h1, map_add, map_add, map_smul, map_smul, hhν, hhΞ, smul_zero, smul_zero,
          add_zero, add_zero]
      have haRne : aR y0.1 ≠ 0 := fun h =>
        h10s ((hTRinj _ hxI).1 (h.trans (map_zero _).symm))
      have hperp : ∀ w, B (φ3 (y0.1, Planar.height y0.1)) (aR y0.1)
          (n ((y0.1, Planar.height y0.1) - c) w) = 0 := by
        intro w
        have h4 := (hnO _ (hKO (hsub _ hbase0))).2.2.1 w (1, Planar.slope y0.1)
        have h5 : A.tangentMap κ ((y0.1, Planar.height y0.1) - c) (1, Planar.slope y0.1) =
            aR y0.1 := by
          rw [hTκ, sub_add_cancel]
          exact (dup _ hxI).1
        have h6 : κ ((y0.1, Planar.height y0.1) - c) = φ3 (y0.1, Planar.height y0.1) :=
          congrArg φ3 (sub_add_cancel _ _)
        rwa [h6, h5] at h4
      have hsheet := sheetcase y0.1 hx Planar.height Planar.contDiff_height
        (EuclideanSpace ℝ (Fin s)) (ContinuousLinearMap.inr ℝ _ _)
        (fun a b h => congrArg Prod.snd h) pr
        ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
        (fun p => rfl) hbase0 (Planar.level_upper hxI) (aR y0.1)
        (by
          refine (hβd _ hxI).congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x hx'
          exact congrArg A.e (hφβ x (Ioo_subset_Icc_self hx')))
        haRne
        (by
          rw [hφβ _ hxI]
          exact (hTRinj _ hxI).2 _)
        hperp (range j)
        (by
          have hgeo := hgj y0.1 hxI
          have hΓ : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin s) =>
              (β p.1, n ((p.1, Planar.height p.1) - c) (0, p.2)))
              (𝓝 (y0.1, 0)) (𝓝 (D.pointRight y0.1, 0)) := by
            have h1 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin s) =>
                (β p.1, n ((p.1, Planar.height p.1) - c) (0, p.2))) (y0.1, 0) := by
              have h2' : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin s) => β p.1) (y0.1, 0) :=
                ContinuousAt.comp (x := (y0.1, (0 : EuclideanSpace ℝ (Fin s)))) (f := Prod.fst)
                  (hβs _ (hcoreR _ hxI)).continuousAt continuousAt_fst
              have h3' : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin s) =>
                  n ((p.1, Planar.height p.1) - c) (0, p.2) :=
                (hns.continuous.comp ((continuous_fst.prodMk
                  (Planar.contDiff_height.continuous.comp continuous_fst)).sub
                    continuous_const)).clm_apply (continuous_const.prodMk continuous_snd)
              exact h2'.prodMk h3'.continuousAt
            have h4' := h1.tendsto
            have h5 : n ((y0.1, Planar.height y0.1) - c) (0, 0) = 0 :=
              map_zero (n ((y0.1, Planar.height y0.1) - c))
            rwa [h5] at h4'
          have hdomR : ∀ᶠ p in 𝓝 ((y0.1, 0) : ℝ × EuclideanSpace ℝ (Fin s)),
              (p.1, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight ∧ p.1 ∈ Ioo (-1 : ℝ) 1 :=
            (continuous_fst.tendsto ((y0.1, 0) : ℝ × EuclideanSpace ℝ (Fin s))).eventually
              ((show ∀ᶠ x in 𝓝 y0.1, (x, (0 : EuclideanSpace ℝ (Fin s))) ∈ D.domainRight from
                hdom0R.mem_nhds (hcoreR _ hxI)).and (Ioo_mem_nhds hx.1 hx.2))
          filter_upwards [hΓ.eventually hgeo, hdomR] with p h1 h2'
          have hpI := Ioo_subset_Icc_self h2'.2
          obtain ⟨v, hv⟩ := hHj p.1 hpI p.2
          change A.expA (A.formMetric hB) (φ3 (p.1, Planar.height p.1))
            (n ((p.1, Planar.height p.1) - c) (0, p.2)) ∈ range j
          rw [hφβ _ hpI]
          have hκd : MDifferentiableAt 𝓘(ℝ, SheetModel s) 𝓘(ℝ, EN) D.tubeRight (p.1, 0) :=
            (D.isChartEmbedding_right.contMDiffOn.contMDiffAt
              (D.isChartEmbedding_right.isOpen.mem_nhds h2'.1)).mdifferentiableAt (by simp)
          have h5 := mfderiv_comp ((p.1, 0) : SheetModel s) (g := A.e ∘ j) (f := D.tubeRight)
            ((A.contMDiff.comp D.contMDiff_right).mdifferentiableAt
              (x := D.tubeRight (p.1, 0)) (by simp)) hκd
          rw [mfderiv_eq_fderiv] at h5
          refine h1 (D.tubeRight (p.1, 0)) ((show SheetModel s →L[ℝ] EN from
            mfderiv 𝓘(ℝ, SheetModel s) 𝓘(ℝ, EN) D.tubeRight (p.1, 0)) v) rfl ?_
          rw [← hv]
          exact (DFunLike.congr_fun h5 v).symm)
        (fun σ h1 h2' h3' h4 => Θ'.eventually_mem_image D.embedding_right D.isChartEmbedding_right
          (Θ'.core_subset ⟨⟨hxI, rfl⟩, rfl⟩) h1 (h2'.trans (hφβ _ hxI)) h3' h4)
      rw [← hy0e] at hsheet
      filter_upwards [hi, hne, hsheet] with q h4 h5 h6
      refine ⟨iff_of_false h4 fun h => h5 h.1, h6.trans ?_⟩
      constructor
      · intro h
        rw [h]
        exact ⟨rfl, rfl⟩
      · intro h
        exact Prod.ext (Prod.ext rfl h.1) (Prod.ext h.2 rfl)
    have hin : φ3 y0 ∉ range i := fun h => h2 ((hφmi y0 (hbU hy0)).mp h)
    have hjn : φ3 y0 ∉ range j := fun h => h3 ((hφmj y0 (hbU hy0)).mp h)
    have hne1 := off (fun y => y.2) (fun _ => 0) continuous_snd continuous_const h2
    have hne2 := off (fun y => y.2) (fun y => Planar.height y.1) continuous_snd hhc h3
    filter_upwards [away y0 hy0 (range i) hic hin, away y0 hy0 (range j) hjc hjn, hne1, hne2]
      with q h4 h5 h6 h7
    exact ⟨iff_of_false h4 fun h => h6 h.1, iff_of_false h5 fun h => h7 h.1⟩
  set G : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)) :=
    interior {q | (Φ q ∈ range i ↔ q.1.2 = 0 ∧ q.2.2 = 0) ∧
      (Φ q ∈ range j ↔ q.1.2 = Planar.height q.1.1 ∧ q.2.1 = 0)} ∩ W' with hG
  have hGo : IsOpen G := isOpen_interior.inter hΦ.isOpen
  have hbG : Planar.base ×ˢ {((0 : EuclideanSpace ℝ (Fin r)), (0 : EuclideanSpace ℝ (Fin s)))}
      ⊆ G := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    obtain rfl : w = (0, 0) := hw
    exact ⟨mem_interior_iff_mem_nhds.mpr (hlocal y hy), hbaseW y hy⟩
  obtain ⟨U1, U2, hU1, hU2, hbU1, h0U2, hprod⟩ := generalized_tube_lemma Planar.isCompact_base
    isCompact_singleton hGo hbG
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU2 (0, 0) (h0U2 rfl)
  obtain ⟨sa, sai, hsa, hsai, hsab, hsal, hsar, hsa0, hsaz⟩ :=
    exists_scaling (EuclideanSpace ℝ (Fin r)) hε
  obtain ⟨sb, sbi, hsb, hsbi, hsbb, hsbl, hsbr, hsb0, hsbz⟩ :=
    exists_scaling (EuclideanSpace ℝ (Fin s)) hε
  set Uf : Set (ℝ × ℝ) := Planar.straighten ⁻¹' U1 with hUf
  have hUfo : IsOpen Uf := hU1.preimage Planar.contDiff_straighten.continuous
  set sc : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) :=
    fun q => (Planar.straighten q.1, sa q.2.1, sb q.2.2) with hsc
  set sci : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) →
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s) :=
    fun q => (Planar.unstraighten q.1, sai q.2.1, sbi q.2.2) with hsci
  have hscs : ContDiff ℝ ∞ sc :=
    (Planar.contDiff_straighten.comp contDiff_fst).prodMk
      ((hsa.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (hsb.comp (contDiff_snd.comp contDiff_snd)))
  set Bx : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)) :=
    U1 ×ˢ (ball 0 ε ×ˢ ball 0 ε) with hBx
  have hBxG : Bx ⊆ G := by
    rintro ⟨y, a, b⟩ ⟨hy, ha, hb⟩
    refine hprod ⟨hy, hεU ?_⟩
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ha hb
  have hBxo : IsOpen Bx := hU1.prod (isOpen_ball.prod isOpen_ball)
  have hscB : ∀ q ∈ Uf ×ˢ (univ : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s))),
      sc q ∈ Bx := fun q hq => ⟨hq.1, hsab _, hsbb _⟩
  have hsci_sc : ∀ q, sci (sc q) = q := fun q =>
    Prod.ext (Planar.unstraighten_straighten _) (Prod.ext (hsal _) (hsbl _))
  have hsc_sci : ∀ q ∈ Bx, sc (sci q) = q ∧
      sci q ∈ Uf ×ˢ (univ : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s))) := by
    intro q hq
    refine ⟨Prod.ext (Planar.straighten_unstraighten _)
      (Prod.ext (hsar _ hq.2.1) (hsbr _ hq.2.2)), ?_, mem_univ _⟩
    change Planar.straighten (Planar.unstraighten q.1) ∈ U1
    rw [Planar.straighten_unstraighten]
    exact hq.1
  have himage : (Φ ∘ sc) '' (Uf ×ˢ univ) = Φ '' Bx := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨sc q, hscB q hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨sci q, (hsc_sci q hq).2, congrArg Φ (hsc_sci q hq).1⟩
  have hBxW : Bx ⊆ W' := fun q hq => (hBxG hq).2
  have hchart : IsChartEmbedding (EV := EV) (Φ ∘ sc) (sci ∘ (li ∘ g)) (Uf ×ˢ univ) := by
    refine ⟨hUfo.prod isOpen_univ, ?_, ?_, ?_, ?_⟩
    · rw [himage]
      exact hΦ.isOpen_image_of_subset hBxo hBxW
    · exact hΦ.contMDiffOn.comp hscs.contMDiff.contMDiffOn fun q hq => hBxW (hscB q hq)
    · rw [himage]
      have h1 : ContMDiffOn 𝓘(ℝ, EV)
          𝓘(ℝ, (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)) ∞ (li ∘ g)
          (Φ '' Bx) := hΦ.contMDiffOn_inv.mono (image_mono hBxW)
      have h2 : ContDiffOn ℝ ∞ sci Bx := by
        have e1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
            EuclideanSpace ℝ (Fin s) => sai q.2.1) Bx :=
          hsai.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun q hq => hq.2.1
        have e2 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin r) ×
            EuclideanSpace ℝ (Fin s) => sbi q.2.2) Bx :=
          hsbi.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun q hq => hq.2.2
        exact (Planar.contDiff_unstraighten.comp contDiff_fst).contDiffOn.prodMk (e1.prodMk e2)
      refine h2.contMDiffOn.comp h1 ?_
      rintro _ ⟨q, hq, rfl⟩
      change (li ∘ g) (Φ q) ∈ Bx
      rw [hΦ.left_inv q (hBxW hq)]
      exact hq
    · intro q hq
      change sci ((li ∘ g) (Φ (sc q))) = q
      rw [hΦ.left_inv _ (hBxW (hscB q hq)), hsci_sc]
  have hmemb : ∀ q ∈ Uf ×ˢ (univ : Set (EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s))),
      ((Φ ∘ sc) q ∈ range i ↔ q.1.2 = 0 ∧ q.2.2 = 0) ∧
      ((Φ ∘ sc) q ∈ range j ↔ q.1.2 = 1 - q.1.1 ^ 2 ∧ q.2.1 = 0) := by
    intro q hq
    have h1 := interior_subset (s := {q | (Φ q ∈ range i ↔ q.1.2 = 0 ∧ q.2.2 = 0) ∧
      (Φ q ∈ range j ↔ q.1.2 = Planar.height q.1.1 ∧ q.2.1 = 0)}) (hBxG (hscB q hq)).1
    have hf := Planar.factor_pos q.1.1
    have e1 : (sc q).1.2 = 0 ↔ q.1.2 = 0 := by
      change q.1.2 * Planar.factor q.1.1 = 0 ↔ q.1.2 = 0
      rw [mul_eq_zero, or_iff_left hf.ne']
    have e2 : (sc q).1.2 = Planar.height (sc q).1.1 ↔ q.1.2 = 1 - q.1.1 ^ 2 := by
      change q.1.2 * Planar.factor q.1.1 = Planar.height q.1.1 ↔ q.1.2 = 1 - q.1.1 ^ 2
      rw [Planar.height_eq_factor, mul_comm q.1.2]
      exact mul_right_inj' hf.ne'
    exact ⟨h1.1.trans (and_congr e1 (hsb0 _)), h1.2.trans (and_congr e2 (hsa0 _))⟩
  have hDsub : whitneyDisc ⊆ Uf := by
    intro w hw
    refine hbU1 ?_
    have hf := Planar.factor_pos w.1
    change 0 ≤ w.2 * Planar.factor w.1 ∧ w.2 * Planar.factor w.1 ≤ Planar.height w.1
    refine ⟨mul_nonneg hw.1 hf.le, ?_⟩
    rw [Planar.height_eq_factor, mul_comm w.2]
    exact mul_le_mul_of_nonneg_left hw.2 hf.le
  have hend : ∀ x : ℝ, x = -1 ∨ x = 1 → (Φ ∘ sc) ((x, 0), 0, 0) = i (D.tubeLeft (x, 0)) := by
    intro x hx
    have hxI : x ∈ Icc (-1 : ℝ) 1 := by
      rcases hx with rfl | rfl
      · exact h1I
      · exact h2I
    have h1 : sc ((x, 0), 0, 0) = ((x, 0), 0, 0) := by
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext hsaz hsbz)
      change 0 * Planar.factor x = 0
      rw [zero_mul]
    change Φ (sc ((x, 0), 0, 0)) = _
    rw [h1, hΦ0 _ (hbl x hxI)]
    exact hφα x hxI
  exact ⟨Uf, Φ ∘ sc, sci ∘ (li ∘ g), hUfo, hDsub, hchart, fun q hq => (hmemb q hq).1,
    fun q hq => (hmemb q hq).2, hend (-1) (Or.inl rfl), hend 1 (Or.inr rfl)⟩

end Novikov.SmoothCobordism.Whitney
