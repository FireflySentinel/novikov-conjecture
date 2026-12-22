module

public import Novikov.HomotopySphere.EvenSurgery.SphereSumFrame
public import Novikov.SmoothCobordism.SphereSum.Move

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.SphereSum (disc discPoint)

universe u

local instance factFinrankSetup (m : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 3))) = m + 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n m : ℕ} {V : Type u} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace (Fin (n + 1) → ℝ) V] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]

theorem chartVector_inversion (d : ℕ) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) {c : ℝ}
    (hc : c ≠ 0) :
    chartVector d 1 ((c * (‖y‖ ^ 2)⁻¹) • y) = chartVector d (-1) (c⁻¹ • y) := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h1 : ‖(c * (‖y‖ ^ 2)⁻¹) • y‖ ^ 2 = c ^ 2 * (‖y‖ ^ 2)⁻¹ := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  have h2 : ‖c⁻¹ • y‖ ^ 2 = c⁻¹ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h3 : c ^ 2 + ‖y‖ ^ 2 ≠ 0 := by positivity
  have h4 : ‖y‖ ^ 2 + c ^ 2 ≠ 0 := by positivity
  rw [chartVector_eq, chartVector_eq, h1, h2, smul_smul, smul_smul]
  congr 1
  · congr 2
    field_simp
    ring
  · congr 1
    field_simp
    ring

structure SumChart (n m : ℕ) [ChartedSpace (Fin (n + 1) → ℝ) V]
    (f g : C(HandleSphere (m + 3), V)) where
  scale : ℝ
  scale_pos : 0 < scale
  chart : PartialDiffeomorph 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
    𝓘(ℝ, Fin (n + 1) → ℝ) (SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) V ∞
  segment_mem : ∀ t ∈ Icc (0 : ℝ) 2,
    ((0, t, 0) : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) ∈ chart.source
  disc_subset : disc (m + 2) (m + 1) ⊆ chart.source
  disjoint_left : Disjoint (range f) (chart '' disc (m + 2) (m + 1))
  apply_discPoint : ∀ y : EuclideanSpace ℝ (Fin (m + 2)), 4 ≤ ‖y‖ →
    chart (discPoint (m + 1) y) = g (chartPointSphere (-1) neg_one_sq (scale⁻¹ • y))
  apply_south : chart (0, 2, 0) = g (chartPointSphere 1 (one_pow 2) 0)
  tube : Set V
  isOpen_tube : IsOpen tube
  isPreconnected_tube : IsPreconnected tube
  base_mem : f (chartPointSphere (-1) neg_one_sq 0) ∈ tube
  zero_mem : chart 0 ∈ tube
  disjoint_tube : Disjoint tube (chart '' disc (m + 2) (m + 1))
  outer : Set V
  isOpen_outer : IsOpen outer
  tube_subset : tube ⊆ outer
  segment_outer : ∀ t ∈ Icc (0 : ℝ) 2, chart (0, t, 0) ∈ outer
  notMem_outer : ∀ y : EuclideanSpace ℝ (Fin (m + 2)), ‖y‖ ≤ 4 →
    g (chartPointSphere (-1) neg_one_sq (scale⁻¹ • y)) ∉ outer

omit [SecondCountableTopology V] in
theorem nonempty_sumChart [PreconnectedSpace V] (hm : 1 ≤ m) (hn : m + 2 + (m + 2) = n + 1)
    {f g : C(HandleSphere (m + 3), V)} (hg : IsSphereImmersion n g)
    (hdisj : Disjoint (range f) (range g)) :
    Nonempty (SumChart n m f g) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h11 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hm1 : (-1 : ℝ) ^ 2 = 1 := neg_one_sq
  have hdim : finrank ℝ (Fin (n + 1) → ℝ) = m + 2 + 1 + (m + 1) := by
    rw [finrank_fin_fun]
    omega
  have hmdim : finrank ℝ (SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) =
      finrank ℝ (Fin (n + 1) → ℝ) := by
    rw [finrank_fin_fun, finrank_prod, finrank_prod, finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  have hcodim : m + 2 + 2 ≤ finrank ℝ (Fin (n + 1) → ℝ) := by
    rw [finrank_fin_fun]
    omega
  have hsemb : Manifold.IsSmoothEmbedding (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ g :=
    isSmoothEmbedding_of_injective_mfderiv hg.contMDiff hg.injective hg.injective_mfderiv
  obtain ⟨j, hj, hjd, hj0⟩ := SmoothCobordism.SphereSum.exists_thickening hdim hsemb
    (sphereStereo (m := m) 1 h11) (mem_univ 0)
  replace hj0 : ∀ᶠ y : EuclideanSpace ℝ (Fin (m + 2)) in 𝓝 0,
      j (y, 0, 0) = g (chartPointSphere 1 h11 y) := hj0
  obtain ⟨⟨N₁, hN₁, hinj₁⟩, himg⟩ := exists_injOn_nhds hmdim hj hjd
  have hj00 : j 0 = g (chartPointSphere 1 h11 0) := hj0.self_of_nhds
  have hjc : ContinuousAt j 0 := hj.self_of_nhds.continuousAt
  have hfar : j 0 ∉ range f := hj00 ▸ disjoint_right.1 hdisj (mem_range_self _)
  have hfc : IsClosed (range f) := (isCompact_range f.continuous).isClosed
  have hgc : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  have hmain : ∀ᶠ z in 𝓝 (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)),
      ContMDiffAt 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
        𝓘(ℝ, Fin (n + 1) → ℝ) ∞ j z ∧ z ∈ N₁ ∧
      j (z.1, 0, 0) = g (chartPointSphere 1 h11 z.1) ∧ j z ∉ range f := by
    have h1 : ∀ᶠ z in 𝓝 (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)),
        j (z.1, 0, 0) = g (chartPointSphere 1 h11 z.1) :=
      (continuous_fst.tendsto (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1))).eventually hj0
    exact hj.and (Filter.Eventually.and hN₁ (h1.and
      (hjc.eventually (hfc.isOpen_compl.mem_nhds hfar))))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1 hmain
  have hK₀c : IsClosed (g '' (chartPointSphere (m := m) 1 h11 '' ball 0 δ₁)ᶜ) := by
    have h1 : IsOpen (chartPointSphere (m := m) 1 h11 '' ball 0 δ₁) :=
      (sphereStereo (m := m) 1 h11).toOpenPartialHomeomorph.isOpen_image_of_subset_source
        isOpen_ball (subset_univ _)
    exact (h1.isClosed_compl.isCompact.image g.continuous).isClosed
  have h0K₀ : j 0 ∉ g '' (chartPointSphere (m := m) 1 h11 '' ball 0 δ₁)ᶜ := by
    rintro ⟨t, ht, h1⟩
    exact ht ⟨0, mem_ball_self hδ₁, (hg.injective (h1.trans hj00)).symm⟩
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1
    (hjc.eventually (hK₀c.isOpen_compl.mem_nhds h0K₀))
  obtain ⟨δ, hδ, hle₁, hle₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ :=
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min_le_left _ _, min_le_right _ _⟩
  have hsub₁ : ball (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) δ ⊆ ball 0 δ₁ :=
    ball_subset_ball hle₁
  have hplane : ∀ z ∈ ball (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) δ,
      j z ∈ range g → z.2 = 0 := by
    rintro z hz ⟨t, ht⟩
    have h1 : t ∈ chartPointSphere (m := m) 1 h11 '' ball 0 δ₁ := by
      by_contra hc
      exact hball₂ z (ball_subset_ball hle₂ hz) ⟨t, hc, ht⟩
    obtain ⟨y, hy, rfl⟩ := h1
    have hy' : ((y, 0, 0) : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) ∈ ball 0 δ₁ := by
      rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero, max_self,
        max_eq_left (norm_nonneg y)]
      exact mem_ball_zero_iff.1 hy
    have h2 : j (y, 0, 0) = j z := ((hball₁ _ hy').2.2.1).trans ht
    have h3 := hinj₁ (hball₁ _ hy').2.1 (hball₁ z (hsub₁ hz)).2.1 h2
    rw [← h3]
    rfl
  have haxis (s : ℝ) (hs : |s| < δ) :
      ((0, s, 0) : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) ∈ ball 0 δ := by
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
      max_eq_left (norm_nonneg s), max_eq_right (norm_nonneg s), Real.norm_eq_abs]
    exact hs
  have haxis_not (s : ℝ) (hs : |s| < δ) (hs0 : s ≠ 0) : j (0, s, 0) ∉ range g := fun hc =>
    hs0 (Prod.ext_iff.1 (hplane _ (haxis s hs) hc)).1
  have hz₁s : |-(δ / 2)| < δ := by
    rw [abs_neg, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hx₀g : f (chartPointSphere (-1) hm1 0) ∉ range g :=
    Set.disjoint_left.1 hdisj (mem_range_self _)
  have : LocallyConnectedSpace V := ChartedSpace.locallyConnectedSpace (Fin (n + 1) → ℝ) V
  have : LocallyPathConnectedSpace V :=
    ChartedSpace.locallyPathConnectedSpace (Fin (n + 1) → ℝ) V
  have hCo : IsOpen (connectedComponentIn (range g)ᶜ (f (chartPointSphere (-1) hm1 0))) :=
    hgc.isOpen_compl.connectedComponentIn
  have hx₀C := mem_connectedComponentIn (F := (range g)ᶜ) hx₀g
  have hz₁C : j (0, -(δ / 2), 0) ∈
      connectedComponentIn (range g)ᶜ (f (chartPointSphere (-1) hm1 0)) := by
    have hcl : j 0 ∈ closure
        (connectedComponentIn (range g)ᶜ (f (chartPointSphere (-1) hm1 0))) := by
      rw [hj00]
      exact mem_closure_connectedComponentIn_compl_range hsemb hcodim hgc hx₀g _
    obtain ⟨w, ⟨z, hz, rfl⟩, hwC⟩ := mem_closure_iff_nhds.1 hcl _ (himg _ (ball_mem_nhds 0 hδ))
    have hzn : j z ∉ range g := connectedComponentIn_subset _ _ hwC
    have hz2 : z.2 ≠ 0 := fun h0 => by
      refine hzn ⟨chartPointSphere 1 h11 z.1, ?_⟩
      have h1 : z = (z.1, 0, 0) := Prod.ext rfl h0
      exact ((hball₁ z (hsub₁ hz)).2.2.1).symm.trans (congrArg j h1.symm)
    have hSc : IsPreconnected
        (ball (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) δ \ {z | z.2 = 0}) :=
      isPreconnected_ball_diff_plane (by omega) hδ
    have hjS := hSc.image j fun z hz => (hball₁ z (hsub₁ hz.1)).1.continuousAt.continuousWithinAt
    have hjSg : j '' (ball (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) δ \
        {z | z.2 = 0}) ⊆ (range g)ᶜ := by
      rintro _ ⟨z', hz', rfl⟩ hc
      exact hz'.2 (hplane z' hz'.1 hc)
    have hsubC := hjS.subset_connectedComponentIn (F := (range g)ᶜ)
      (mem_image_of_mem j (show z ∈ ball (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) δ \
        {z | z.2 = 0} from ⟨hz, hz2⟩)) hjSg
    rw [← connectedComponentIn_eq hwC] at hsubC
    refine hsubC (mem_image_of_mem j ⟨haxis _ hz₁s, fun h0 => ?_⟩)
    have h1 : -(δ / 2) = 0 := (Prod.ext_iff.1 h0).1
    linarith
  have hjoin := (hCo.isConnected_iff_isPathConnected.1
      ⟨⟨_, hx₀C⟩, isPreconnected_connectedComponentIn⟩).joinedIn _ hx₀C _ hz₁C
  obtain ⟨γ, hγC⟩ := hjoin
  have hΓg : range γ ⊆ (range g)ᶜ := by
    rintro _ ⟨t, rfl⟩
    exact connectedComponentIn_subset _ _ (hγC t)
  have h0Γ : j 0 ∉ range γ := fun hc => hΓg hc ⟨_, hj00.symm⟩
  have hW : ball (0 : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) δ ∩ j ⁻¹' (range γ)ᶜ ∈
      𝓝 0 :=
    inter_mem (ball_mem_nhds 0 hδ)
      (hjc.preimage_mem_nhds ((isCompact_range γ.continuous).isClosed.isOpen_compl.mem_nhds h0Γ))
  obtain ⟨ε, hε, Θ, hseg, hdisc, hΘW, hΘ⟩ := exists_modelChart hmdim hj hjd hW
  have hΔc : IsCompact (Θ '' disc (m + 2) (m + 1)) :=
    (SmoothCobordism.HandleSlide.isCompact_disc _ _).image_of_continuousOn
      (Θ.contMDiffOn_toFun.continuousOn.mono hdisc)
  have hfΔ : Disjoint (range f) (Θ '' disc (m + 2) (m + 1)) := by
    refine Set.disjoint_right.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hΘ z (hdisc hz)]
    exact (hball₁ _ (hsub₁ (hΘW z (hdisc hz)).1)).2.2.2
  have hGo : IsOpen (range g ∪ Θ '' disc (m + 2) (m + 1))ᶜ :=
    (hgc.union hΔc.isClosed).isOpen_compl
  have hx₀G : f (chartPointSphere (-1) hm1 0) ∈ (range g ∪ Θ '' disc (m + 2) (m + 1))ᶜ :=
    fun hc => hc.elim hx₀g fun h1 => Set.disjoint_left.1 hfΔ (mem_range_self _) h1
  have hΓG : range γ ⊆ (range g ∪ Θ '' disc (m + 2) (m + 1))ᶜ := by
    intro w hw hc
    rcases hc with hc | ⟨z, hz, rfl⟩
    · exact hΓg hw hc
    · rw [hΘ z (hdisc hz)] at hw
      exact (hΘW z (hdisc hz)).2 hw
  have hΓU := (isPreconnected_range γ.continuous).subset_connectedComponentIn
    (x := f (chartPointSphere (-1) hm1 0)) ⟨0, γ.source⟩ hΓG
  have h00 : ((0, 0, 0) : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) ∈ Θ.source :=
    hseg 0 ⟨le_rfl, zero_le_two⟩
  have hbend (t : ℝ) : ε • bend (m + 2) (m + 1) (0, t, 0) = (0, ε * (t - 2), 0) := by
    rw [bend_axis]
    exact Prod.ext (smul_zero _) (Prod.ext rfl (smul_zero _))
  have h2ε : 2 * ε < δ := by
    have h1 := (hΘW _ h00).1
    rw [hbend, mem_ball_zero_iff] at h1
    have h2 : |ε * (0 - 2)| ≤ ‖((0, ε * (0 - 2), 0) :
        SmoothCobordism.SphereSum.Model (m + 2) (m + 1))‖ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 : |ε * (0 - 2)| = 2 * ε := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [h3] at h2
    exact h2.trans_lt h1
  have hΘ0 : Θ 0 = j (0, -(2 * ε), 0) := by
    change Θ (0, 0, 0) = _
    rw [hΘ _ h00, hbend]
    exact congrArg j (Prod.ext rfl (Prod.ext (show ε * (0 - 2) = -(2 * ε) by ring) rfl))
  have hΘU : Θ 0 ∈ connectedComponentIn (range g ∪ Θ '' disc (m + 2) (m + 1))ᶜ
      (f (chartPointSphere (-1) hm1 0)) := by
    have hI₀s : ∀ s ∈ uIcc (-(δ / 2)) (-(2 * ε)), |s| < δ ∧ s < 0 := by
      intro s hs
      have h1 : -δ < s ∧ s < 0 := by
        rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      exact ⟨abs_lt.2 ⟨h1.1, h1.2.trans hδ⟩, h1.2⟩
    have hcc : ContinuousOn (fun s : ℝ => j (0, s, 0)) (uIcc (-(δ / 2)) (-(2 * ε))) :=
      fun s hs => by
      refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt j (0, s, 0) :=
        (hball₁ _ (hsub₁ (haxis s (hI₀s s hs).1))).1.continuousAt
      exact h1.comp (f := fun s : ℝ =>
        ((0, s, 0) : SmoothCobordism.SphereSum.Model (m + 2) (m + 1))) (by fun_prop)
    have hcG : (fun s : ℝ => j (0, s, 0)) '' uIcc (-(δ / 2)) (-(2 * ε)) ⊆
        (range g ∪ Θ '' disc (m + 2) (m + 1))ᶜ := by
      rintro _ ⟨s, hs, rfl⟩ hcon
      obtain ⟨hsa, hs0⟩ := hI₀s s hs
      rcases hcon with hcon | ⟨z, hz, h1⟩
      · exact haxis_not s hsa hs0.ne hcon
      · rw [hΘ z (hdisc hz)] at h1
        have h2 := hinj₁ (hball₁ _ (hsub₁ (hΘW z (hdisc hz)).1)).2.1
          (hball₁ _ (hsub₁ (haxis s hsa))).2.1 h1
        have h3 : ε * (bend (m + 2) (m + 1) z).2.1 = s := (Prod.ext_iff.1 (Prod.ext_iff.1 h2).2).1
        have h4 := mul_nonneg hε.le (bend_disc hz).1
        linarith
    have h1 := (isPreconnected_uIcc.image _ hcc).union (j (0, -(δ / 2), 0))
      (mem_image_of_mem (fun s : ℝ => j (0, s, 0)) left_mem_uIcc)
      (show j (0, -(δ / 2), 0) ∈ range γ from ⟨1, γ.target⟩)
      (isPreconnected_range γ.continuous)
    have h2 := h1.subset_connectedComponentIn
      (F := (range g ∪ Θ '' disc (m + 2) (m + 1))ᶜ)
      (x := f (chartPointSphere (-1) hm1 0)) (Or.inr ⟨0, γ.source⟩) (union_subset hcG hΓG)
    rw [hΘ0]
    exact h2 (Or.inl (mem_image_of_mem (fun s : ℝ => j (0, s, 0)) right_mem_uIcc))
  have hOo : IsOpen (g '' ((fun y : EuclideanSpace ℝ (Fin (m + 2)) =>
      chartPointSphere (-1) hm1 (ε⁻¹ • y)) '' closedBall 0 4))ᶜ := by
    have h1 : Continuous fun y : EuclideanSpace ℝ (Fin (m + 2)) =>
        chartPointSphere (-1) hm1 (ε⁻¹ • y) :=
      (contMDiff_chartPointSphere (-1) hm1).continuous.comp (continuous_id.const_smul ε⁻¹)
    exact (((isCompact_closedBall _ _).image h1).image g.continuous).isClosed.isOpen_compl
  have hgO : (range g)ᶜ ⊆ (g '' ((fun y : EuclideanSpace ℝ (Fin (m + 2)) =>
      chartPointSphere (-1) hm1 (ε⁻¹ • y)) '' closedBall 0 4))ᶜ :=
    compl_subset_compl.2 (image_subset_range _ _)
  have hsegO : ∀ t ∈ Icc (0 : ℝ) 2, Θ (0, t, 0) ∈
      (g '' ((fun y : EuclideanSpace ℝ (Fin (m + 2)) =>
        chartPointSphere (-1) hm1 (ε⁻¹ • y)) '' closedBall 0 4))ᶜ := by
    intro t ht
    have hz := hseg t ht
    rw [hΘ _ hz, hbend]
    rintro ⟨_, ⟨y, -, rfl⟩, h1⟩
    have hmem := (hΘW _ hz).1
    rw [hbend] at hmem
    have h2 : ε * (t - 2) = 0 := (Prod.ext_iff.1 (hplane _ hmem ⟨_, h1⟩)).1
    rw [h2] at h1
    have h3 : chartPointSphere (m := m) 1 h11 0 = chartPointSphere (-1) hm1 (ε⁻¹ • y) :=
      (hg.injective (h1.trans hj00)).symm
    have h4 : chartVector (m + 2) 1 0 0 = (chartPointSphere (m := m) (-1) hm1 (ε⁻¹ • y)).1 0 :=
      congrArg (fun s : HandleSphere (m + 3) => s.1 0) h3
    rw [chartVector_zero, chartPointSphere_zero, norm_zero] at h4
    have h5 := neg_one_lt_capHeight ‖ε⁻¹ • y‖
    norm_num at h4
    linarith
  refine ⟨⟨ε, hε, Θ, hseg, hdisc, hfΔ, fun y hy => ?_, ?_, _, hGo.connectedComponentIn,
    isPreconnected_connectedComponentIn, mem_connectedComponentIn hx₀G, hΘU,
    Set.disjoint_left.2 fun w hw hc => connectedComponentIn_subset _ _ hw (Or.inr hc), _, hOo,
    ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_union_left)).trans hgO,
    hsegO, fun y hy h1 => ?_⟩⟩
  · have hy0 : y ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) hy)
    have hsrc := hdisc (SmoothCobordism.SphereSum.discPoint_mem_disc (m + 1) y)
    have hbd := (hΘW _ hsrc).1
    have hb : ε • bend (m + 2) (m + 1) (discPoint (m + 1) y) =
        ((ε * (‖y‖ ^ 2)⁻¹) • y, 0, 0) := by
      rw [bend_discPoint hy]
      exact Prod.ext (smul_smul _ _ _) (Prod.ext (smul_zero _) (smul_zero _))
    rw [hΘ _ hsrc, hb]
    rw [hb] at hbd
    refine ((hball₁ _ (hsub₁ hbd)).2.2.1).trans (congrArg g (Subtype.ext ?_))
    exact chartVector_inversion _ hy0 hε.ne'
  · have h02 : ((0, 2, 0) : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) ∈ Θ.source :=
      hseg 2 ⟨zero_le_two, le_rfl⟩
    rw [hΘ _ h02, hbend, sub_self, mul_zero]
    exact hj00
  · exact h1 ⟨_, ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩, rfl⟩

end Novikov.HomotopySphere.EvenSurgery
