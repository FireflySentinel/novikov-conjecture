module

public import Novikov.WallSurgery.Immersion.DiscImmersionCharts

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {q p n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

variable [IsManifold (closedModel n) ∞ M]

theorem exists_discGridCharts [T2Space M] {U : Set 𝔽} (hU : IsOpen U) (hKU : discCore q p ⊆ U)
    (Φ : FrameFieldOn n (M := M) U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : ℝ) (V : GridFace q → Set M) (Pm : GridFace q → Parametrisation n M),
      0 < s ∧ s * (q + 1) < δ / 2 ∧
      (∀ σ : GridFace q, σ.set s ⊆ closedBall 0 1 → range (Pm σ).toFun = V σ) ∧
      (∀ σ : GridFace q, σ.set s ⊆ closedBall 0 1 → ∀ y ∈ σ.set s, fieldBase Φ (y, 0) ∈ V σ) ∧
      ∀ σ τ : GridFace q, σ.set s ⊆ closedBall 0 1 → τ.set s ⊆ closedBall 0 1 →
        σ.set s ⊆ τ.set s → σ ≠ τ → V σ ⊆ V τ := by
  classical
  have hdc : IsCompact (discCore q p) := (isCompact_closedBall _ _).prod isCompact_singleton
  set b0 : 𝔽 → M := fieldBase Φ with hb0
  have hb0c : ContinuousOn b0 U := continuousOn_fieldBase Φ
  have hchart : ∀ z : M, ∃ ε : ℝ, 0 < ε ∧
      closedBall (euclideanChart n z z) (4 * ε) ⊆ chartTarget n z := by
    intro z
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_chartTarget (n := n) z) _
      (euclideanChart_mem_target (mem_extChartAt_source z))
    exact ⟨ε / 8, by linarith, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose ε hε hεt using hchart
  set G : 𝔽 → Set 𝔽 := fun x => U ∩ b0 ⁻¹' chartBall n (b0 x) (euclideanChart n (b0 x) (b0 x))
    (ε (b0 x)) with hG
  have hchartBall : ∀ (z : M) (w : 𝔼 n) (R : ℝ), IsOpen (chartBall n z w R) := fun z w R =>
    (continuousOn_euclideanChart z).isOpen_inter_preimage (isOpen_chartSource z) isOpen_ball
  obtain ⟨T, hTc, hTcov⟩ := hdc.elim_nhds_subcover G fun x hx =>
    ((hb0c.isOpen_inter_preimage hU (hchartBall _ _ _)).mem_nhds
      ⟨hKU hx, mem_extChartAt_source _, mem_ball_self (hε _)⟩)
  have hTne : T.Nonempty := by
    have h0 : ((0, 0) : 𝔽) ∈ discCore q p := ⟨mem_closedBall_self zero_le_one, rfl⟩
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hTcov h0)
    exact ⟨x, hx⟩
  set z : T → M := fun k => b0 k with hz
  set ψ : T → M → 𝔼 n := fun k => euclideanChart n (z k) with hψ
  set C : T → ℝ → Set M := fun k R =>
    chartInverse n (z k) '' closedBall (ψ k (z k)) (R * ε (z k)) with hC
  have hCt : ∀ k : T, ∀ R ≤ 4, closedBall (ψ k (z k)) (R * ε (z k)) ⊆ chartTarget n (z k) :=
    fun k R hR => (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right hR (hε _).le)).trans (hεt _)
  have hCc : ∀ k : T, ∀ R ≤ 4, IsCompact (C k R) := fun k R hR =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_chartInverse _).mono (hCt k R hR))
  have hCs : ∀ k : T, ∀ R ≤ 4, C k R ⊆ chartSource n (z k) := by
    rintro k R hR _ ⟨w, hw, rfl⟩
    exact (extChartAt (closedModel n) (z k)).map_target (hCt k R hR hw)
  have hCm : ∀ k : T, ∀ R y, y ∈ chartSource n (z k) →
      dist (ψ k y) (ψ k (z k)) ≤ R * ε (z k) → y ∈ C k R := fun k R y hy hd =>
    ⟨ψ k y, hd, chartInverse_euclideanChart hy⟩
  have htr : ∀ kl : T × T, ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ y ∈ C kl.1 2 ∩ C kl.2 2,
      ∀ y' ∈ chartSource n (z kl.1), dist (ψ kl.1 y') (ψ kl.1 y) < r →
        y' ∈ chartSource n (z kl.2) ∧
          dist (ψ kl.2 y') (ψ kl.2 y) ≤ K * dist (ψ kl.1 y') (ψ kl.1 y) := fun kl =>
    exists_transition _ _ ((hCc _ 2 (by norm_num)).inter (hCc _ 2 (by norm_num)))
      fun y hy => ⟨hCs _ 2 (by norm_num) hy.1, hCs _ 2 (by norm_num) hy.2⟩
  choose Kt rt hKt hrt htr using htr
  have : Nonempty T := hTne.to_subtype
  have hTT : (Finset.univ : Finset (T × T)).Nonempty := Finset.univ_nonempty
  set K : ℝ := Finset.univ.sup' hTT Kt with hK
  set r₀ : ℝ := Finset.univ.inf' hTT rt with hr₀
  set ε₀ : ℝ := Finset.univ.inf' (Finset.univ_nonempty (α := T)) (fun k => ε (z k)) with hε₀
  have hKge : ∀ kl, Kt kl ≤ K := fun kl => Finset.le_sup' Kt (Finset.mem_univ kl)
  have hK1 : 1 ≤ K := by
    obtain ⟨kl⟩ : Nonempty (T × T) := inferInstance
    exact (hKt kl).trans (hKge kl)
  have hr₀0 : 0 < r₀ := (Finset.lt_inf'_iff _).2 fun kl _ => hrt kl
  have hr₀le : ∀ kl, r₀ ≤ rt kl := fun kl => Finset.inf'_le rt (Finset.mem_univ kl)
  have hε₀0 : 0 < ε₀ := (Finset.lt_inf'_iff _).2 fun k _ => hε _
  have hε₀le : ∀ k : T, ε₀ ≤ ε (z k) := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  set R0 : ℝ := min r₀ ε₀ / (2 * (K + 1) ^ q) with hR0
  have hKq : 0 < (K + 1) ^ q := pow_pos (by linarith) _
  have hR00 : 0 < R0 := div_pos (lt_min hr₀0 hε₀0) (by positivity)
  set R : ℕ → ℝ := fun i => R0 * (K + 1) ^ i with hR
  have hR0le : ∀ i, R0 ≤ R i := fun i => le_mul_of_one_le_right hR00.le (one_le_pow₀ (by linarith))
  have hRq : ∀ i ≤ q, R i ≤ min r₀ ε₀ / 2 := by
    intro i hi
    have h1 : R i ≤ R0 * (K + 1) ^ q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hi) hR00.le
    refine h1.trans_eq ?_
    rw [hR0]
    field_simp
  have hRstep : ∀ i j, i < j → K * R i + R0 ≤ R j := by
    intro i j hij
    have h1 : R (i + 1) ≤ R j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hij) hR00.le
    have h2 : R (i + 1) = K * R i + R i := by
      simp only [hR, pow_succ]
      ring
    linarith [hR0le i]
  have hleb : ∀ k : T, ∃ d : ℝ, 0 < d ∧ ∀ x ∈ discCore q p, b0 x ∈ C k 1 → ∀ x' : 𝔽,
      dist x x' < d → x' ∈ U ∧ b0 x' ∈ chartSource n (z k) ∧
        dist (ψ k (b0 x')) (ψ k (z k)) < 2 * ε (z k) ∧
          dist (ψ k (b0 x')) (ψ k (b0 x)) < R0 / 2 := by
    intro k
    set Mk : Set 𝔽 := discCore q p ∩ b0 ⁻¹' C k 1 with hMk
    set Gk : Set 𝔽 := U ∩ b0 ⁻¹' chartBall n (z k) (ψ k (z k)) (2 * ε (z k)) with hGk
    have hMkc : IsCompact Mk := by
      refine hdc.of_isClosed_subset ?_ inter_subset_left
      exact (hb0c.mono hKU).preimage_isClosed_of_isClosed hdc.isClosed
        (hCc k 1 (by norm_num)).isClosed
    have hGko : IsOpen Gk := hb0c.isOpen_inter_preimage hU (hchartBall _ _ _)
    have hMG : Mk ⊆ Gk := by
      rintro x ⟨hx, w, hw, hwx⟩
      have h1 := hCt k 1 (by norm_num) hw
      have h2 : b0 x ∈ chartSource n (z k) := hwx ▸
        (extChartAt (closedModel n) (z k)).map_target h1
      refine ⟨hKU hx, h2, ?_⟩
      change dist (ψ k (b0 x)) (ψ k (z k)) < 2 * ε (z k)
      have h3 : ψ k (b0 x) = w := by
        rw [← hwx]
        change (EuclideanSpace.equiv (Fin n) ℝ).symm (extChartAt (closedModel n) (z k)
          ((extChartAt (closedModel n) (z k)).symm (EuclideanSpace.equiv (Fin n) ℝ w))) = w
        rw [(extChartAt (closedModel n) (z k)).right_inv h1,
          ContinuousLinearEquiv.symm_apply_apply]
      rw [h3]
      rw [mem_closedBall, one_mul] at hw
      linarith [hε (z k)]
    obtain ⟨d, hd, hsub⟩ := hMkc.exists_cthickening_subset_open hGko hMG
    have hfc : ContinuousOn (fun x => ψ k (b0 x)) (cthickening d Mk) :=
      (continuousOn_euclideanChart (z k)).comp (hb0c.mono fun x hx => (hsub hx).1)
        fun x hx => (hsub hx).2.1
    obtain ⟨d', hd', huc⟩ := Metric.uniformContinuousOn_iff.1
      (hMkc.cthickening.uniformContinuousOn_of_continuous hfc) (R0 / 2) (by linarith)
    refine ⟨min d d', lt_min hd hd', fun x hx hxC x' hxx => ?_⟩
    have hxM : x ∈ Mk := ⟨hx, hxC⟩
    have hx'c : x' ∈ cthickening d Mk := mem_cthickening_of_dist_le _ x _ _ hxM
      (by rw [dist_comm]; exact (lt_of_lt_of_le hxx (min_le_left _ _)).le)
    have hxc : x ∈ cthickening d Mk := self_subset_cthickening _ hxM
    refine ⟨(hsub hx'c).1, (hsub hx'c).2.1, (hsub hx'c).2.2, ?_⟩
    exact huc x' hx'c x hxc (by rw [dist_comm]; exact lt_of_lt_of_le hxx (min_le_right _ _))
  choose dk hdk hleb using hleb
  set d₀ : ℝ := Finset.univ.inf' (Finset.univ_nonempty (α := T)) dk with hd₀
  have hd₀0 : 0 < d₀ := (Finset.lt_inf'_iff _).2 fun k _ => hdk k
  have hd₀le : ∀ k, d₀ ≤ dk k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  obtain ⟨s, hs, hsδ, hsd⟩ : ∃ s : ℝ, 0 < s ∧ s * (q + 1) < δ / 2 ∧ s * (q + 1) < d₀ := by
    have hq1 : (0 : ℝ) < q + 1 := by positivity
    refine ⟨min (δ / 2) d₀ / (2 * (q + 1)), div_pos (lt_min (by linarith) hd₀0) (by positivity),
      ?_, ?_⟩
    all_goals
      have h1 : min (δ / 2) d₀ / (2 * (q + 1)) * (q + 1) = min (δ / 2) d₀ / 2 := by
        field_simp
      rw [h1]
    · linarith [min_le_left (δ / 2) d₀]
    · linarith [min_le_right (δ / 2) d₀]
  set Kf : Finset (GridFace q) := (finite_gridFace (q := q) hs 1).toFinset with hKf
  have hKfm : ∀ σ, σ ∈ Kf ↔ σ.set s ⊆ closedBall 0 1 := fun σ => by
    rw [hKf, Finite.mem_toFinset]
    rfl
  have hdim : ∀ σ : GridFace q, σ.dim ≤ q := fun σ =>
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  have hcenter : ∀ σ : GridFace q, σ.center s ∈ σ.set s := fun σ =>
    σ.inner_subset ((GridFace.center_mem hs.le σ).resolve_right hs.ne')
  have hcore : ∀ σ ∈ Kf, ∀ y ∈ σ.set s, ((y, 0) : 𝔽) ∈ discCore q p := fun σ hσ y hy =>
    ⟨(hKfm σ).1 hσ hy, rfl⟩
  have hdist : ∀ (σ : GridFace q) (y y' : 𝔼 q), y ∈ σ.set s → y' ∈ σ.set s →
      ∀ k : T, dist ((y, 0) : 𝔽) (y', 0) < dk k := by
    intro σ y y' hy hy' k
    rw [dist_prod_same_right]
    exact lt_of_le_of_lt (GridFace.dist_le hs.le hy hy') (lt_of_lt_of_le hsd (hd₀le k))
  have hidx : ∀ σ : GridFace q, ∃ k : T, σ ∈ Kf →
      b0 (σ.center s, 0) ∈ chartSource n (z k) ∧
        dist (ψ k (b0 (σ.center s, 0))) (ψ k (z k)) < ε (z k) := by
    intro σ
    by_cases hσ : σ ∈ Kf
    · obtain ⟨x, hx, hxG⟩ := mem_iUnion₂.1 (hTcov (hcore σ hσ _ (hcenter σ)))
      exact ⟨⟨x, hx⟩, fun _ => ⟨hxG.2.1, hxG.2.2⟩⟩
    · exact ⟨Classical.arbitrary T, fun h => absurd h hσ⟩
  choose kf hkf using hidx
  set cen : GridFace q → 𝔼 n := fun σ => ψ (kf σ) (b0 (σ.center s, 0)) with hcen
  set V : GridFace q → Set M := fun σ => chartBall n (z (kf σ)) (cen σ) (R σ.dim) with hV
  have hMk : ∀ σ ∈ Kf, b0 (σ.center s, 0) ∈ C (kf σ) 1 := fun σ hσ =>
    hCm _ 1 _ (hkf σ hσ).1 (by
      rw [one_mul]
      exact (hkf σ hσ).2.le)
  have hinit : ∀ σ ∈ Kf, ∀ y ∈ σ.set s, b0 (y, 0) ∈ V σ := by
    intro σ hσ y hy
    have h1 := hleb (kf σ) _ (hcore σ hσ _ (hcenter σ)) (hMk σ hσ) (y, 0)
      (hdist σ _ _ (hcenter σ) hy _)
    refine ⟨h1.2.1, ?_⟩
    exact lt_of_lt_of_le h1.2.2.2 (le_trans (by linarith) (hR0le _))
  have hnest : ∀ σ ∈ Kf, ∀ τ ∈ Kf, σ.set s ⊆ τ.set s → σ ≠ τ → V σ ⊆ V τ := by
    intro σ hσ τ hτ hsub hne y' hy'
    have hd : σ.dim < τ.dim := by
      refine Finset.card_lt_card (lt_of_le_of_ne (GridFace.dim_le_of_subset hs hsub) fun h => ?_)
      exact hne (GridFace.eq_of_subset hs hsub h)
    have h1 := hleb (kf τ) _ (hcore τ hτ _ (hcenter τ)) (hMk τ hτ) (σ.center s, 0)
      (hdist τ _ _ (hcenter τ) (hsub (hcenter σ)) _)
    set y0 : M := b0 (σ.center s, 0) with hy0
    have hy0k : y0 ∈ C (kf σ) 2 := hCm _ 2 _ (hkf σ hσ).1 (by
      have := hε (z (kf σ))
      exact (hkf σ hσ).2.le.trans (by linarith))
    have hy0l : y0 ∈ C (kf τ) 2 := hCm _ 2 _ h1.2.1 h1.2.2.1.le
    have hlt : dist (ψ (kf σ) y') (ψ (kf σ) y0) < rt (kf σ, kf τ) := by
      refine lt_of_lt_of_le hy'.2 ((hRq _ (hdim σ)).trans (le_trans ?_ (hr₀le _)))
      have := min_le_left r₀ ε₀
      linarith
    obtain ⟨h2, h3⟩ := htr (kf σ, kf τ) y0 ⟨hy0k, hy0l⟩ y' hy'.1 hlt
    refine ⟨h2, ?_⟩
    change dist (ψ (kf τ) y') (cen τ) < R τ.dim
    have h4 : dist (ψ (kf τ) y') (ψ (kf τ) y0) ≤ K * R σ.dim :=
      h3.trans (mul_le_mul (hKge _) (le_of_lt hy'.2) dist_nonneg (by linarith))
    have h5 := dist_triangle (ψ (kf τ) y') (ψ (kf τ) y0) (cen τ)
    have h6 : dist (ψ (kf τ) y0) (cen τ) < R0 / 2 := h1.2.2.2
    linarith [hRstep _ _ hd]
  have hpar : ∀ σ : GridFace q, ∃ P : Parametrisation n M, σ ∈ Kf → range P.toFun = V σ := by
    intro σ
    by_cases hσ : σ ∈ Kf
    · have hR1 : R σ.dim ≤ ε (z (kf σ)) := by
        refine (hRq _ (hdim σ)).trans ?_
        have h1 := min_le_right r₀ ε₀
        have h2 := hε₀le (kf σ)
        linarith
      obtain ⟨P, hP⟩ := exists_parametrisation (n := n) (z (kf σ)) (cen σ)
        (lt_of_lt_of_le hR00 (hR0le σ.dim)) fun a ha => by
          refine hεt (z (kf σ)) ?_
          have h1 := dist_triangle a (cen σ) (ψ (kf σ) (z (kf σ)))
          have h2 : dist (cen σ) (ψ (kf σ) (z (kf σ))) < ε (z (kf σ)) := (hkf σ hσ).2
          rw [mem_ball] at ha
          change dist a (ψ (kf σ) (z (kf σ))) ≤ 4 * ε (z (kf σ))
          linarith [hε (z (kf σ))]
      exact ⟨P, fun _ => hP⟩
    · obtain ⟨P, -⟩ := exists_parametrisation (n := n) (z (kf σ)) (ψ (kf σ) (z (kf σ)))
        (hε (z (kf σ))) fun a ha => by
          refine hεt (z (kf σ)) ?_
          rw [mem_ball] at ha
          change dist a (ψ (kf σ) (z (kf σ))) ≤ 4 * ε (z (kf σ))
          linarith [hε (z (kf σ))]
      exact ⟨P, fun h => absurd h hσ⟩
  choose Pm hPm using hpar
  exact ⟨s, V, Pm, hs, hsδ, fun σ hσ => hPm σ ((hKfm σ).2 hσ),
    fun σ hσ => hinit σ ((hKfm σ).2 hσ),
    fun σ τ hσ hτ => hnest σ ((hKfm σ).2 hσ) τ ((hKfm τ).2 hτ)⟩

end Novikov.WallSurgery
