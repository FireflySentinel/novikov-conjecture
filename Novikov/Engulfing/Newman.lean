module

public import Novikov.Engulfing.Step

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.Engulfing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem exists_simplex_parametrization (S0 : Finset E) {k : ℕ} (hc : S0.card = k + 1)
    (hi : AffineIndependent ℝ (fun p : S0 => (p : E))) :
    ∃ α : (Fin k → ℝ) →ᵃ[ℝ] E, Injective α ∧
      α '' orderedSimplex k = convexHull ℝ (S0 : Set E) := by
  classical
  set e := S0.equivFinOfCardEq hc with he
  set s : ℕ → E := fun j => if h : j < k + 1 then (e.symm ⟨j, h⟩ : E) else 0 with hs
  set L : (Fin k → ℝ) →ₗ[ℝ] E :=
    Fintype.linearCombination ℝ (fun i : Fin k => s (k - i) - s (k - i - 1)) with hL
  set α : (Fin k → ℝ) →ᵃ[ℝ] E := L.toAffineMap + AffineMap.const ℝ (Fin k → ℝ) (s 0) with hα
  have αapp : ∀ y, α y = L y + s 0 := fun _ => rfl
  set z : ℕ → Fin k → ℝ := fun j i => if k - j ≤ (i : ℕ) then 1 else 0 with hz
  have zΔ : ∀ j, z j ∈ orderedSimplex k := by
    intro j
    refine ⟨fun a b hab => ?_, fun i => ?_⟩
    · have hab' : (a : ℕ) ≤ b := hab
      simp only [hz]
      split
      · rw [ite_eq_left (by omega)]
      · split <;> norm_num
    · simp only [hz]
      split <;> norm_num
  have αz : ∀ j ≤ k, α (z j) = s j := by
    intro j hj
    have h1 : L (z j) = s j - s 0 := by
      set f : ℕ → E := fun m => if m < j then s (m + 1) - s m else 0 with hf
      have h2 : L (z j) = ∑ i ∈ Finset.range k, f (k - 1 - i) := by
        rw [hL, Fintype.linearCombination_apply, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hik := i.2
        simp only [hz, hf]
        by_cases h : k - j ≤ (i : ℕ)
        · rw [ite_eq_left h, one_smul, ite_eq_left (by omega),
            show k - 1 - (i : ℕ) + 1 = k - i by omega,
            show k - 1 - (i : ℕ) = k - i - 1 by omega]
        · rw [ite_eq_right h, zero_smul, ite_eq_right (by omega)]
      rw [h2, Finset.sum_range_reflect f k, ← Finset.sum_range_sub s j]
      simp only [hf]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [αapp, h1, sub_add_cancel]
  have smem : ∀ j ≤ k, s j ∈ S0 := by
    intro j hj
    simp only [hs, dite_eq_left (show j < k + 1 by omega)]
    exact (e.symm _).2
  have surj : ∀ x ∈ S0, ∃ j ≤ k, s j = x := by
    intro x hx
    refine ⟨(e ⟨x, hx⟩ : ℕ), by have := (e ⟨x, hx⟩).2; omega, ?_⟩
    simp only [hs, dite_eq_left (e ⟨x, hx⟩).2, Fin.eta, Equiv.symm_apply_apply]
  have verts : ∀ w ∈ orderedSimplex k, (∀ i, w i = 0 ∨ w i = 1) → ∃ j ≤ k, w = z j := by
    intro w hw h01
    set T := Finset.univ.filter fun i => w i = 1 with hT
    have Tk : T.card ≤ k := (Finset.card_le_univ _).trans (by simp)
    refine ⟨T.card, Tk, ?_⟩
    have up : ∀ a ∈ T, ∀ b, a ≤ b → b ∈ T := by
      intro a ha b hab
      have h1 := (Finset.mem_filter.1 ha).2
      have h2 := hw.1 hab
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (h01 b).resolve_left fun h => ?_⟩
      rw [h1, h] at h2
      linarith
    have key : ∀ i : Fin k, i ∈ T ↔ k - T.card ≤ (i : ℕ) := by
      intro i
      constructor
      · intro hi'
        have : Finset.Ici i ⊆ T := fun b hb => up i hi' b (Finset.mem_Ici.1 hb)
        have := Finset.card_le_card this
        rw [Fin.card_Ici] at this
        omega
      · intro hle
        by_contra hi'
        have : T ⊆ Finset.Ioi i := fun b hb => Finset.mem_Ioi.2 (lt_of_not_ge fun hbi =>
          hi' (up b hb i hbi))
        have := Finset.card_le_card this
        rw [Fin.card_Ioi] at this
        have := i.2
        omega
    funext i
    simp only [hz]
    by_cases h : k - T.card ≤ (i : ℕ)
    · rw [ite_eq_left h]
      exact (Finset.mem_filter.1 ((key i).2 h)).2
    · rw [ite_eq_right h]
      exact (h01 i).resolve_right fun h1 =>
        h ((key i).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩))
  have intpts : ∀ y ∈ orderedSimplex k, y ∈ convexHull ℝ {w | ∃ j ≤ k, w = z j} := by
    intro y hy
    refine convexHull_mono ?_ (mem_convexHull_gridSupport y)
    rintro _ ⟨a, ha, rfl⟩
    have h := (isMeshSimplex_gridSupport (m := 1) one_pos hy).2 a (by simpa using ha)
    rw [Nat.cast_one, inv_one, one_smul] at h
    refine verts _ h fun i => ?_
    have h1 := (h.2 i).1
    have h2 := (h.2 i).2
    change (0 : ℝ) ≤ (a i : ℝ) at h1
    change (a i : ℝ) ≤ 1 at h2
    change (a i : ℝ) = 0 ∨ (a i : ℝ) = 1
    have h3 : 0 ≤ a i := by exact_mod_cast h1
    have h4 : a i ≤ 1 := by exact_mod_cast h2
    rcases (show a i = 0 ∨ a i = 1 by omega) with h | h <;> simp [h]
  have image : α '' orderedSimplex k = convexHull ℝ (S0 : Set E) := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      have h := mem_image_of_mem α (intpts y hy)
      rw [α.image_convexHull] at h
      refine convexHull_mono ?_ h
      rintro _ ⟨w, ⟨j, hj, rfl⟩, rfl⟩
      rw [αz j hj]
      exact smem j hj
    · refine convexHull_min ?_ (convex_orderedSimplex.affine_image α)
      intro x hx
      obtain ⟨j, hj, rfl⟩ := surj x hx
      exact ⟨z j, zΔ j, αz j hj⟩
  refine ⟨α, ?_, image⟩
  have range : vectorSpan ℝ (S0 : Set E) ≤ LinearMap.range L := by
    have s0 : s 0 ∈ (S0 : Set E) := smem 0 (Nat.zero_le _)
    rw [vectorSpan_eq_span_vsub_set_right ℝ s0, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := surj x hx
    refine ⟨z j, ?_⟩
    have := αz j hj
    rw [αapp] at this
    change L (z j) = s j - s 0
    rw [← this, add_sub_cancel_right]
  have dim : finrank ℝ (vectorSpan ℝ (S0 : Set E)) = k := by
    have h := hi.finrank_vectorSpan (n := k) (by rw [Fintype.card_coe, hc])
    rwa [Subtype.range_coe_subtype] at h
  have inj : Injective L := by
    have h1 := Submodule.finrank_mono range
    have h2 := L.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at h2
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    omega
  intro a b h
  rw [αapp, αapp] at h
  exact inj (add_right_cancel h)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem ZoneModulus.mono {c : M} {o : E} {r ε δ η δ' : ℝ} (h : ZoneModulus c o r ε δ η)
    (h0 : 0 < δ') (hle : δ' ≤ δ) : ZoneModulus c o r ε δ' η :=
  ⟨h.etaPos, h.etaRadius, h0, hle.trans h.deltaEpsilon,
    fun x hx x' hd => h.chart x hx x' (hd.trans hle), h.inverse⟩

theorem gridInterp_eq_one {d : ℕ} (a : (Fin d → ℤ) → ℝ) (x : Fin d → ℝ)
    (ha : ∀ z ∈ gridSupport x, a z ≤ 1) (h : gridInterp a x = 1) :
    ∀ z ∈ gridSupport x, a z = 1 := by
  have h1 := sum_hat_gridSupport x
  have h2 : ∑ z ∈ gridSupport x, hat (x - gridPoint z) * (1 - a z) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, h1]
    change 1 - gridInterp a x = 0
    rw [h, sub_self]
  intro z hz
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
    mul_nonneg (hat_nonneg _) (sub_nonneg.2 (ha w hw))).1 h2 z hz
  have h4 := (mul_eq_zero.1 h3).resolve_left (mem_gridSupport.1 hz).ne'
  linarith

theorem engulfs_simplex {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐) {k : ℕ}
    (IH : Engulfs E M 𝔐 k) (hk : k + 3 ≤ finrank ℝ E)
    (V C : Set M) (hV : IsOpen V) (hC : IsClosed C) (hCV : C ⊆ V) (hsink : IsSink V C)
    (A : Finset (M × Finset E)) (hA : ∀ p ∈ A, PieceValid p) (hAV : ∀ p ∈ A, pieceImage p ⊆ V)
    (c0 : M) (S0 : Finset E) (h0 : PieceValid (c0, S0))
    (h0c : PiecesCompatible (insert (c0, S0) (A : Set (M × Finset E))))
    (hcard : S0.card = k + 1) (hind : AffineIndependent ℝ (fun p : S0 => (p : E)))
    (ι : Type) [Finite ι] (P : ι → Patch M)
    (hP : ∀ i, (P i).Admissible (A : Set (M × Finset E)) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Motion 𝓘(ℝ, E) M, 𝔐 h ∧ h.Fixes C ∧ (∀ p ∈ A, pieceImage p ⊆ h.homeomorph '' V) ∧
      pieceImage (c0, S0) ⊆ h.homeomorph '' V ∧
      ∃ Λ : ∀ i, (Fin (P i).dim → ℝ) → M, ∀ i, (P i).Follows (h.homeomorph '' V) (Λ i) ε := by
  classical
  obtain ⟨α, αinj, αim⟩ := exists_simplex_parametrization S0 hcard hind
  set φ0 := chartAt E c0 with hφ0
  have αc : Continuous α := α.continuous_of_finiteDimensional
  have αmem : MapsTo α (orderedSimplex k) (convexHull ℝ (S0 : Set E)) := fun y hy =>
    αim ▸ mem_image_of_mem α hy
  have αt : ∀ y ∈ orderedSimplex k, α y ∈ φ0.target := fun y hy => h0.1 (αmem hy)
  set f : (Fin k → ℝ) → M := fun y => φ0.symm (α y) with hf
  set Ω := α ⁻¹' φ0.target with hΩ
  have Ωo : IsOpen Ω := φ0.open_target.preimage αc
  have fc : ContinuousOn f Ω := φ0.continuousOn_symm.comp αc.continuousOn fun _ h => h
  have ΔΩ : orderedSimplex k ⊆ Ω := αt
  have pc : ∀ p ∈ A, IsClosed (pieceImage p) := by
    intro p hp
    exact ((p.2.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      ((chartAt E p.1).continuousOn_symm.mono (hA p hp).1)).isClosed
  set R := C ∪ ⋃ p ∈ A, pieceImage p with hR
  have Rc : IsClosed R := hC.union (A.finite_toSet.isClosed_biUnion pc)
  have RV : R ⊆ V := union_subset hCV (iUnion₂_subset hAV)
  set Z := orderedSimplex k ∩ f ⁻¹' R with hZdef
  have Zc : IsCompact Z := by
    refine isCompact_orderedSimplex.of_isClosed_subset ?_ inter_subset_left
    exact (fc.mono ΔΩ).preimage_isClosed_of_isClosed isCompact_orderedSimplex.isClosed Rc
  obtain ⟨δ0, δ00, hδ0⟩ : ∃ δ0 > 0, ∀ y, ∀ z ∈ Z, dist y z < 4 * δ0 → y ∈ Ω ∧ f y ∈ V := by
    have Wo : IsOpen (Ω ∩ f ⁻¹' V) := fc.isOpen_inter_preimage Ωo hV
    obtain ⟨d, d0, h⟩ := Zc.exists_thickening_subset_open Wo
      fun z hz => ⟨ΔΩ hz.1, RV hz.2⟩
    refine ⟨d / 4, by positivity, fun y z hz hd => h (mem_thickening_iff.2 ⟨z, hz, ?_⟩)⟩
    linarith
  set l0 : (Fin k → ℝ) → ℝ := fun y =>
    if Z.Nonempty then max 0 (min 1 (infDist y Z / δ0 - 1)) else 1 with hl0
  have l0c : Continuous l0 := by
    by_cases h : Z.Nonempty
    · simp only [hl0, ite_eq_left h]
      exact continuous_const.max (continuous_const.min
        (((continuous_infDist_pt Z).div_const _).sub continuous_const))
    · simp only [hl0, ite_eq_right h]
      exact continuous_const
  have l01 : ∀ y, l0 y ∈ Icc (0 : ℝ) 1 := by
    intro y
    simp only [hl0]
    split
    · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have l0pos : ∀ y, 0 < l0 y → ∀ z ∈ Z, δ0 < dist y z := by
    intro y h z hz
    simp only [hl0, ite_eq_left (show Z.Nonempty from ⟨z, hz⟩)] at h
    have h1 : 0 < min 1 (infDist y Z / δ0 - 1) := by
      rcases lt_max_iff.1 h with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    have h2 := (lt_min_iff.1 h1).2
    rw [sub_pos, one_lt_div δ00] at h2
    exact h2.trans_le (infDist_le_dist_of_mem hz)
  have l0lt : ∀ y, l0 y < 1 → ∃ z ∈ Z, dist y z < 3 * δ0 := by
    intro y h
    by_cases hZ : Z.Nonempty
    swap
    · simp only [hl0, ite_eq_right hZ] at h
      exact absurd h (lt_irrefl _)
    simp only [hl0, ite_eq_left hZ] at h
    have h1 := (max_lt_iff.1 h).2
    have h2 : infDist y Z / δ0 - 1 < 1 := by
      rcases min_lt_iff.1 h1 with h | h
      · exact absurd h (lt_irrefl _)
      · exact h
    have h3 : infDist y Z < 3 * δ0 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ δ00] at h2
      linarith
    exact (infDist_lt_iff hZ).1 h3
  obtain ⟨D, Dc, D0, D1, DV, DC⟩ := hsink
  set F0 : (Fin k → ℝ) × ℝ → M := fun p => D ((1 - p.2) * l0 p.1) (f p.1) with hF0
  have F0c : ContinuousOn F0 (Ω ×ˢ univ) := by
    refine Dc.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact ((continuous_const.sub continuous_snd).mul (l0c.comp continuous_fst)).continuousOn
    · exact fc.comp continuous_fst.continuousOn fun p hp => hp.1
  set I01 := Icc (0 : ℝ) 1 with hI
  have fΔc : IsCompact (f '' orderedSimplex k) :=
    isCompact_orderedSimplex.image_of_continuousOn (fc.mono ΔΩ)
  set Y0 := orderedSimplex k ∩ {y | ∀ z ∈ Z, δ0 / 2 ≤ dist y z} with hY0
  have Y0c : IsCompact Y0 := by
    refine isCompact_orderedSimplex.inter_right ?_
    have : {y : Fin k → ℝ | ∀ z ∈ Z, δ0 / 2 ≤ dist y z} =
        ⋂ z ∈ Z, {y | δ0 / 2 ≤ dist y z} := by
      ext y
      simp
    rw [this]
    exact isClosed_biInter fun z _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  set K0 := (fun p : ℝ × M => D p.1 p.2) '' (I01 ×ˢ (f '' Y0)) with hK0
  have K0c : IsCompact K0 :=
    (isCompact_Icc.prod (Y0c.image_of_continuousOn
      (fc.mono (inter_subset_left.trans ΔΩ)))).image Dc
  have K0C : K0 ⊆ Cᶜ := by
    rintro _ ⟨⟨s, x⟩, ⟨hs, y, hy, rfl⟩, rfl⟩ h
    have h1 := DC s hs _ h
    have h2 := hy.2 y ⟨hy.1, Or.inl h1⟩
    rw [dist_self] at h2
    linarith
  obtain ⟨γ, γ0, hγ⟩ : ∃ γ > 0, ∀ x ∈ K0, ∀ w ∈ C, γ ≤ dist x w := by
    obtain ⟨γ, γ0, h⟩ := K0c.exists_thickening_subset_open hC.isOpen_compl K0C
    refine ⟨γ, γ0, fun x hx w hw => not_lt.1 fun hlt => h (mem_thickening_iff.2 ⟨x, hx, ?_⟩) hw⟩
    rwa [dist_comm]
  set 𝒜 : Finset (M × Finset E) := insert (c0, S0) A with h𝒜
  have 𝒜set : (𝒜 : Set (M × Finset E)) = insert (c0, S0) (A : Set (M × Finset E)) :=
    Finset.coe_insert _ _
  have 𝒜v : ∀ p ∈ 𝒜, PieceValid p := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    exacts [h0, hA p hp]
  have 𝒜c : ∀ p ∈ 𝒜, IsClosed (pieceImage p) := fun p hp =>
    ((p.2.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      ((chartAt E p.1).continuousOn_symm.mono (𝒜v p hp).1)).isClosed
  have zone : ∀ x : M, ∃ (c : M) (r : ℝ), 0 < r ∧ x ∈ (chartAt E c).source ∧
      closedBall (chartAt E c x) r ⊆ (chartAt E c).target ∧
      ∀ p ∈ 𝒜, p.1 ≠ c →
        Disjoint (pieceImage p) ((chartAt E c).symm '' closedBall (chartAt E c x) r) := by
    intro x
    obtain ⟨c, hxs, hx⟩ : ∃ c : M, x ∈ (chartAt E c).source ∧
        ∀ p ∈ 𝒜, p.1 ≠ c → x ∉ pieceImage p := by
      by_cases h : ∃ p ∈ 𝒜, x ∈ pieceImage p
      · obtain ⟨p, hp, hxp⟩ := h
        refine ⟨p.1, ?_, fun q hq hne hxq => ?_⟩
        · obtain ⟨w, hw, rfl⟩ := hxp
          exact (chartAt E p.1).map_target ((𝒜v p hp).1 hw)
        · rcases h0c q (𝒜set ▸ Finset.mem_coe.2 hq) p (𝒜set ▸ Finset.mem_coe.2 hp) with h | h
          · exact h.le_bot ⟨hxq, hxp⟩
          · exact hne h
      · exact ⟨x, mem_chart_source E x, fun p hp _ hxp => h ⟨p, hp, hxp⟩⟩
    set φ := chartAt E c with hφ
    set B := ⋃ p ∈ 𝒜.filter (fun p => p.1 ≠ c), pieceImage p with hB
    have Bc : IsClosed B := (𝒜.filter fun p => p.1 ≠ c).finite_toSet.isClosed_biUnion
      fun p hp => 𝒜c p (Finset.mem_filter.1 hp).1
    have xB : x ∉ B := by
      intro h
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact hx p h1 h2 hxp
    have Oo : IsOpen (φ.target ∩ φ.symm ⁻¹' Bᶜ) := φ.isOpen_inter_preimage_symm Bc.isOpen_compl
    have mem : φ x ∈ φ.target ∩ φ.symm ⁻¹' Bᶜ := by
      refine ⟨φ.map_source hxs, ?_⟩
      rw [mem_preimage, φ.left_inv hxs]
      exact xB
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 Oo _ mem
    have sub : closedBall (φ x) (r / 2) ⊆ φ.target ∩ φ.symm ⁻¹' Bᶜ :=
      (closedBall_subset_ball (half_lt_self r0)).trans hr
    refine ⟨c, r / 2, half_pos r0, hxs, sub.trans inter_subset_left, fun p hp hne => ?_⟩
    refine Set.disjoint_left.2 fun y hy => ?_
    rintro ⟨w, hw, rfl⟩
    exact (sub hw).2 (mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, hne⟩, hy⟩)
  choose cz rz rz0 zsrc zsub zdis using zone
  set oz : M → E := fun x => chartAt E (cz x) x with hoz
  set Wz : M → Set M := fun x =>
    (chartAt E (cz x)).source ∩ chartAt E (cz x) ⁻¹' ball (oz x) (rz x / 8) with hWz
  have Wo : ∀ x, IsOpen (Wz x) := fun x =>
    (chartAt E (cz x)).isOpen_inter_preimage isOpen_ball
  have xW : ∀ x, x ∈ Wz x := fun x => ⟨zsrc x, mem_ball_self (by have := rz0 x; positivity)⟩
  have F0K : IsCompact (F0 '' (orderedSimplex k ×ˢ I01)) :=
    (isCompact_orderedSimplex.prod isCompact_Icc).image_of_continuousOn
      (F0c.mono (prod_mono ΔΩ (subset_univ _)))
  obtain ⟨t, -, ht⟩ := F0K.elim_nhds_subcover Wz fun x _ => (Wo x).mem_nhds (xW x)
  obtain ⟨δ2, δ20, hδ2⟩ : ∃ δ2 > 0, ∀ p ∈ orderedSimplex k ×ˢ I01, ∃ i ∈ t,
      ∀ q, dist q p < δ2 → q.1 ∈ Ω ∧ F0 q ∈ Wz i := by
    have cov : orderedSimplex k ×ˢ I01 ⊆ ⋃ i : t, (Ω ×ˢ univ) ∩ F0 ⁻¹' Wz i := by
      intro p hp
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem F0 hp))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, ⟨ΔΩ hp.1, mem_univ _⟩, h⟩
    obtain ⟨d, d0, h⟩ := lebesgue_number_lemma_of_metric
      (isCompact_orderedSimplex.prod isCompact_Icc)
      (fun i : t => F0c.isOpen_inter_preimage (Ωo.prod isOpen_univ) (Wo i)) cov
    refine ⟨d, d0, fun p hp => ?_⟩
    obtain ⟨i, hi⟩ := h p hp
    refine ⟨i, i.2, fun q hq => ?_⟩
    have := hi (mem_ball.2 hq)
    exact ⟨this.1.1, this.2⟩
  have ebound : ∀ i : M, ∃ e > 0, ∀ x ∈ (chartAt E (cz i)).symm '' closedBall (oz i) (rz i / 8),
      ∀ x', dist x x' ≤ e → x' ∈ (chartAt E (cz i)).source ∧
        dist (chartAt E (cz i) x) (chartAt E (cz i) x') < rz i / 16 := by
    intro i
    have r0 := rz0 i
    obtain ⟨e, e0, h⟩ := exists_chart_modulus (cz i) (oz i) r0 (zsub i)
      (show 0 < rz i / 16 by positivity)
    exact ⟨e, e0, fun x hx => h x (image_mono (closedBall_subset_closedBall (by linarith)) hx)⟩
  choose ez ez0 hez using ebound
  have sbound : ∀ i : M, ∃ s > 0, s ≤ rz i / 40 ∧
      ∀ a ∈ closedBall (oz i) (9 / 10 * rz i), ∀ b ∈ closedBall (oz i) (9 / 10 * rz i),
        dist a b ≤ 3 * s →
          dist ((chartAt E (cz i)).symm a) ((chartAt E (cz i)).symm b) < γ / 2 := by
    intro i
    have r0 := rz0 i
    obtain ⟨η, η0, h⟩ := exists_symm_modulus (cz i) (oz i) r0 (zsub i)
      (show 0 < γ / 2 by positivity)
    refine ⟨min (η / 4) (rz i / 40), lt_min (by positivity) (by positivity), min_le_right _ _,
      fun a ha b hb hab => h a ha b hb (hab.trans_lt ?_)⟩
    have := min_le_left (η / 4) (rz i / 40)
    linarith
  choose sz sz0 szr hsz using sbound
  have mbound : ∀ i : M, ∃ m > 0, ∀ x ∈ (chartAt E (cz i)).symm '' closedBall (oz i)
      (9 / 10 * rz i), ∀ x', dist x x' ≤ m → x' ∈ (chartAt E (cz i)).source ∧
        dist (chartAt E (cz i) x) (chartAt E (cz i) x') < sz i := fun i =>
    exists_chart_modulus (cz i) (oz i) (rz0 i) (zsub i) (sz0 i)
  choose mz mz0 hmz using mbound
  obtain ⟨e0, e00, he0, heγ⟩ : ∃ e0 > 0, (∀ i ∈ t, e0 ≤ ez i ∧ e0 ≤ mz i) ∧ e0 ≤ γ := by
    have small : ∀ b : ℝ, 0 < b → ∀ᶠ e in 𝓝[>] (0 : ℝ), e ≤ b := fun b hb =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hb)
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i ∈ t, e ≤ ez i ∧ e ≤ mz i :=
      (eventually_all_finset t).2 fun i _ => (small _ (ez0 i)).and (small _ (mz0 i))
    obtain ⟨e, h2, h3, h4⟩ := (eventually_mem_nhdsWithin.and (h1.and (small γ γ0))).exists
    exact ⟨e, h2, h3, h4⟩
  obtain ⟨δD, δD0, hδD⟩ : ∃ δD > 0, ∀ s ∈ I01, ∀ s' ∈ I01, |s - s'| ≤ δD →
      ∀ y ∈ orderedSimplex k, dist (D s (f y)) (D s' (f y)) < e0 / 8 := by
    have h := (isCompact_Icc.prod fΔc).uniformContinuousOn_of_continuous
      (Dc.continuousOn (s := I01 ×ˢ (f '' orderedSimplex k)))
    obtain ⟨d, d0, h⟩ := Metric.uniformContinuousOn_iff.1 h (e0 / 8) (by positivity)
    refine ⟨d / 2, half_pos d0, fun s hs s' hs' hd y hy => ?_⟩
    refine h (s, f y) ⟨hs, mem_image_of_mem f hy⟩ (s', f y) ⟨hs', mem_image_of_mem f hy⟩ ?_
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    linarith
  obtain ⟨δl, δl0, hδl⟩ : ∃ δl > 0, ∀ y ∈ orderedSimplex k, ∀ y' ∈ orderedSimplex k,
      dist y y' < δl → dist (l0 y) (l0 y') < δD := by
    have h := isCompact_orderedSimplex.uniformContinuousOn_of_continuous (l0c.continuousOn
      (s := orderedSimplex k))
    obtain ⟨d, d0, h⟩ := Metric.uniformContinuousOn_iff.1 h δD δD0
    exact ⟨d, d0, fun y hy y' hy' hd => h y hy y' hy' hd⟩
  obtain ⟨N, N0, N2, N3, N4, N5⟩ : ∃ N : ℕ, 0 < N ∧ (N : ℝ)⁻¹ < δ2 / 2 ∧ (N : ℝ)⁻¹ < δ0 / 4 ∧
      (N : ℝ)⁻¹ < δl ∧ (N : ℝ)⁻¹ < δD := by
    have lim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    obtain ⟨N, h⟩ := ((eventually_gt_atTop 0).and
      ((lim.eventually_lt_const (show (0 : ℝ) < δ2 / 2 by positivity)).and
      ((lim.eventually_lt_const (show (0 : ℝ) < δ0 / 4 by positivity)).and
      ((lim.eventually_lt_const δl0).and (lim.eventually_lt_const δD0))))).exists
    exact ⟨N, h⟩
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  set lN : (Fin k → ℝ) → ℝ := fun y =>
    gridInterp (fun w => l0 ((N : ℝ)⁻¹ • gridPoint w)) ((N : ℝ) • y) with hlN
  have lNc : Continuous lN :=
    (continuous_gridInterp _).comp (continuous_const_smul (N : ℝ))
  have lN01 : ∀ y, lN y ∈ I01 := by
    intro y
    have h := gridInterp_mem_convexHull (fun w => l0 ((N : ℝ)⁻¹ • gridPoint w))
      ((N : ℝ) • y) _ Subset.rfl
    refine convexHull_min ?_ (convex_Icc (0 : ℝ) 1) h
    rintro _ ⟨w, -, rfl⟩
    exact l01 _
  have supΔ : ∀ y ∈ orderedSimplex k, ∀ w ∈ gridSupport ((N : ℝ) • y),
      (N : ℝ)⁻¹ • gridPoint w ∈ orderedSimplex k ∧
        dist y ((N : ℝ)⁻¹ • gridPoint w) ≤ (N : ℝ)⁻¹ := fun y hy w hw =>
    ⟨(isMeshSimplex_gridSupport N0 hy).2 w hw, dist_le_of_hat_pos N0 (mem_gridSupport.1 hw)⟩
  have lNclose : ∀ y ∈ orderedSimplex k, |lN y - l0 y| ≤ δD := by
    intro y hy
    rw [← Real.dist_eq]
    refine dist_gridInterp_le _ _ fun w hw => ?_
    obtain ⟨h1, h2⟩ := supΔ y hy w hw
    rw [dist_comm] at h2
    exact (hδl _ h1 y hy (h2.trans_lt N4)).le
  have lNpos : ∀ y ∈ orderedSimplex k, 0 < lN y → y ∈ Y0 := by
    intro y hy h
    refine ⟨hy, fun z hz => ?_⟩
    obtain ⟨w, hw, hpos⟩ : ∃ w ∈ gridSupport ((N : ℝ) • y),
        0 < l0 ((N : ℝ)⁻¹ • gridPoint w) := by
      by_contra hn
      push Not at hn
      refine h.not_ge ?_
      refine Finset.sum_nonpos fun w hw => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (hat_nonneg _) (hn w hw)
    have h1 := l0pos _ hpos z hz
    have h2 := (supΔ y hy w hw).2
    have := dist_triangle ((N : ℝ)⁻¹ • gridPoint w) y z
    rw [dist_comm ((N : ℝ)⁻¹ • gridPoint w) y] at this
    linarith
  have lNlt : ∀ y ∈ orderedSimplex k, lN y < 1 → f y ∈ V := by
    intro y hy h
    obtain ⟨w, hw, hlt⟩ : ∃ w ∈ gridSupport ((N : ℝ) • y),
        l0 ((N : ℝ)⁻¹ • gridPoint w) < 1 := by
      by_contra hn
      push Not at hn
      refine h.not_ge ?_
      calc (1 : ℝ) = ∑ w ∈ gridSupport ((N : ℝ) • y), hat ((N : ℝ) • y - gridPoint w) * 1 := by
            simp [sum_hat_gridSupport]
        _ ≤ lN y := Finset.sum_le_sum fun w hw =>
            mul_le_mul_of_nonneg_left (hn w hw) (hat_nonneg _)
    obtain ⟨z, hz, hd⟩ := l0lt _ hlt
    have h2 := (supΔ y hy w hw).2
    have := dist_triangle y ((N : ℝ)⁻¹ • gridPoint w) z
    exact (hδ0 y z hz (by linarith)).2
  set Fm : (Fin k → ℝ) → ℝ → M := fun y s => D ((1 - s) * lN y) (f y) with hFm
  have prod01 : ∀ a b : ℝ, a ∈ I01 → b ∈ I01 → (1 - a) * b ∈ I01 := fun a b ha hb =>
    ⟨mul_nonneg (by linarith [ha.2]) hb.1,
      (mul_le_mul (by linarith [ha.1]) hb.2 hb.1 zero_le_one).trans_eq (mul_one 1)⟩
  have FmF0 : ∀ y ∈ orderedSimplex k, ∀ s ∈ I01, dist (Fm y s) (F0 (y, s)) < e0 / 8 := by
    intro y hy s hs
    refine hδD _ (prod01 _ _ hs (lN01 y)) _ (prod01 _ _ hs (l01 y)) ?_ y hy
    rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ 1 - s by linarith [hs.2])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans (lNclose y hy)
  have Fms : ∀ y ∈ orderedSimplex k, ∀ s ∈ I01, ∀ s' ∈ I01, |s - s'| ≤ (N : ℝ)⁻¹ →
      dist (Fm y s) (Fm y s') < e0 / 8 := by
    intro y hy s hs s' hs' hd
    refine hδD _ (prod01 _ _ hs (lN01 y)) _ (prod01 _ _ hs' (lN01 y)) ?_ y hy
    rw [← sub_mul, abs_mul, abs_of_nonneg (lN01 y).1,
      show 1 - s - (1 - s') = -(s - s') by ring, abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (lN01 y).2).trans (hd.trans N5.le)
  set Vc : Finset (Fin k → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) N).filter
    fun w => (N : ℝ)⁻¹ • gridPoint w ∈ orderedSimplex k with hVc
  have memVc : ∀ w, w ∈ Vc ↔ (N : ℝ)⁻¹ • gridPoint w ∈ orderedSimplex k := by
    intro w
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 := (h.2 i).1
    have h2 := (h.2 i).2
    change 0 ≤ (N : ℝ)⁻¹ * (w i : ℝ) at h1
    change (N : ℝ)⁻¹ * (w i : ℝ) ≤ 1 at h2
    rw [inv_mul_le_one₀ N0'] at h2
    have h3 := nonneg_of_mul_nonneg_right h1 (inv_pos.2 N0')
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h2⟩
  have supVc : ∀ y ∈ orderedSimplex k, gridSupport ((N : ℝ) • y) ⊆ Vc := fun y hy w hw =>
    (memVc w).2 (supΔ y hy w hw).1
  set S := N * Vc.card with hS
  set eo := ε / ((S : ℝ) + 1) with heo
  have S1 : (0 : ℝ) < (S : ℝ) + 1 := Nat.cast_add_one_pos _
  have eo0 : 0 < eo := div_pos hε S1
  have dstep : ∀ e' : ℝ, 0 < e' → ∃ δ > 0, ∀ i ∈ t, ∃ η,
      ZoneModulus (E := E) (cz i) (oz i) (rz i) e' δ η := by
    intro e' he'
    have h : ∀ i : M, ∃ δ η, ZoneModulus (E := E) (cz i) (oz i) (rz i) e' δ η := fun i =>
      exists_zoneModulus (cz i) (oz i) (rz0 i) (zsub i) he'
    choose dz hz hZ using h
    have small : ∀ b : ℝ, 0 < b → ∀ᶠ e in 𝓝[>] (0 : ℝ), e ≤ b := fun b hb =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hb)
    have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i ∈ t, e ≤ dz i :=
      (eventually_all_finset t).2 fun i _ => small _ (hZ i).deltaPos
    obtain ⟨e, h2, h3⟩ := (eventually_mem_nhdsWithin.and h1).exists
    exact ⟨e, h2, fun i hi => ⟨hz i, (hZ i).mono h2 (h3 i hi)⟩⟩
  choose! dz dz0 hdz using dstep
  set β : ℕ → ℝ := fun n => Nat.rec (e0 / 8) (fun _ b => min (dz (min b eo)) b) n with hβ
  have β0 : β 0 = e0 / 8 := rfl
  have βs : ∀ n, β (n + 1) = min (dz (min (β n) eo)) (β n) := fun _ => rfl
  have βpos : ∀ n, 0 < β n := by
    intro n
    induction n with
    | zero => rw [β0]; positivity
    | succ n ih => rw [βs]; exact lt_min (dz0 _ (lt_min ih eo0)) ih
  have βle : ∀ n, β n ≤ e0 / 8 := by
    intro n
    induction n with
    | zero => rw [β0]
    | succ n ih => rw [βs]; exact (min_le_right _ _).trans ih
  set τ : ((Fin k → ℤ) → ℕ) → (Fin k → ℝ) → ℝ := fun lv y =>
    gridInterp (fun w => (lv w : ℝ) / N) ((N : ℝ) • y) with hτ
  have τc : ∀ lv, Continuous (τ lv) := fun lv =>
    (continuous_gridInterp _).comp (continuous_const_smul (N : ℝ))
  set μ : ((Fin k → ℤ) → ℕ) → ℕ := fun lv => ∑ w ∈ Vc, (N - lv w) with hμ
  set good : ((Fin k → ℤ) → ℕ) → Prop := fun lv =>
    (∀ w ∈ Vc, lv w ≤ N) ∧ ∀ v ∈ Vc, ∀ w ∈ Vc, lv v ≤ lv w + 1 with hgood
  have τ01 : ∀ lv, good lv → ∀ y ∈ orderedSimplex k, τ lv y ∈ I01 := by
    intro lv hlv y hy
    have h := gridInterp_mem_convexHull (fun w => (lv w : ℝ) / N) ((N : ℝ) • y) _ Subset.rfl
    refine convexHull_min ?_ (convex_Icc (0 : ℝ) 1) h
    rintro _ ⟨w, hw, rfl⟩
    have h1 : (lv w : ℝ) ≤ N := by exact_mod_cast hlv.1 w (supVc y hy hw)
    exact ⟨by positivity, (div_le_one N0').2 h1⟩
  have Fmc : ∀ lv, good lv → ContinuousOn (fun y => Fm y (τ lv y)) (orderedSimplex k) := by
    intro lv _
    refine Dc.comp_continuousOn (ContinuousOn.prodMk ?_ (fc.mono ΔΩ))
    exact ((continuous_const.sub (τc lv)).mul lNc).continuousOn
  set State : ((Fin k → ℤ) → ℕ) → Prop := fun lv => ∃ (h : Motion 𝓘(ℝ, E) M) (Γ : (Fin k → ℝ) → M)
    (Λ : ∀ i, (Fin (P i).dim → ℝ) → M), 𝔐 h ∧ h.Fixes C ∧
      (∀ p ∈ A, pieceImage p ⊆ h.homeomorph '' V) ∧ ContinuousOn Γ (orderedSimplex k) ∧
      MapsTo Γ (orderedSimplex k) (h.homeomorph '' V) ∧
      (∀ y ∈ orderedSimplex k, dist (Γ y) (Fm y (τ lv y)) ≤ β (μ lv)) ∧
      (∀ y ∈ orderedSimplex k, lN y = 0 ∨ τ lv y = 1 → Γ y = f y) ∧
      ∀ i, ContinuousOn (Λ i) (orderedSimplex (P i).dim) ∧
        MapsTo (Λ i) (orderedSimplex (P i).dim) (h.homeomorph '' V) ∧
        (∀ y ∈ orderedSimplex (P i).dim, dist (Λ i y) ((P i).map y) ≤ ((S : ℝ) - μ lv) * eo) ∧
        ∀ r ∈ (P i).fixed, EqOn (Λ i) (P i).map (gridSimplex r.1 r.2) with hState
  have run : ∀ n ≤ S, ∃ lv, good lv ∧ μ lv + n = S ∧ State lv := by
    intro n
    induction n with
    | zero =>
      intro _
      have μ0 : μ (fun _ => 0) = S := by
        simp only [hμ, Nat.sub_zero, Finset.sum_const, smul_eq_mul]
        rw [mul_comm]
      have τ0 : ∀ y, τ (fun _ => 0) y = 0 := by
        intro y
        simp [hτ, gridInterp]
      have img : (Motion.refl : Motion 𝓘(ℝ, E) M).homeomorph '' V = V := Motion.image_refl V
      have g0 : good fun _ => 0 := ⟨fun _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _⟩
      refine ⟨fun _ => 0, g0, by rw [μ0, Nat.add_zero], Motion.refl, fun y => Fm y 0,
        fun i => (P i).map, h𝔐.refl, Motion.fixes_refl C, fun p hp => by rw [img]; exact hAV p hp,
        ?_, ?_, fun y _ => ?_, fun y hy h => ?_,
        fun i => ⟨(hP i).2.1, by rw [img]; exact (hP i).2.2.1,
          fun y _ => ?_, fun _ _ => eqOn_refl _ _⟩⟩
      · have h := Fmc _ g0
        simp only [τ0] at h
        exact h
      · intro y hy
        rw [img]
        change D ((1 - 0) * lN y) (f y) ∈ V
        rw [sub_zero, one_mul]
        rcases (lN01 y).2.lt_or_eq with h | h
        · exact DV _ (lN01 y) _ (lNlt y hy h)
        · rw [h]
          exact D1 _
      · rw [τ0, dist_self]
        exact (βpos _).le
      · rcases h with h | h
        · change D ((1 - 0) * lN y) (f y) = f y
          rw [h, mul_zero, D0]
        · rw [τ0] at h
          exact absurd h zero_ne_one
      · rw [dist_self, μ0, sub_self, zero_mul]
    | succ n ih =>
      intro hn
      obtain ⟨lv, hlv, hμn, h, Γ, Λ, h𝔪, hfix, hAim, Γc, ΓV, Γd, Γex, hΛ⟩ := ih (by omega)
      have μpos : 0 < μ lv := by omega
      obtain ⟨w0, hw0, hw0'⟩ : ∃ w ∈ Vc, lv w < N := by
        obtain ⟨w, hw, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero μpos.ne'
        exact ⟨w, hw, by omega⟩
      obtain ⟨v, hv, vmin⟩ := Vc.exists_min_image lv ⟨w0, hw0⟩
      set m := lv v with hm
      have mN : m < N := (vmin w0 hw0).trans_lt hw0'
      set lv' := update lv v (m + 1) with hlv'
      have lv'v : lv' v = m + 1 := update_self ..
      have lv'ne : ∀ w, w ≠ v → lv' w = lv w := fun w hw => update_of_ne hw _ _
      have rng : ∀ w ∈ Vc, m ≤ lv w ∧ lv w ≤ m + 1 := fun w hw => ⟨vmin w hw, hlv.2 w hw v hv⟩
      have rng' : ∀ w ∈ Vc, m ≤ lv' w ∧ lv' w ≤ m + 1 := by
        intro w hw
        by_cases h : w = v
        · subst h
          rw [lv'v]
          exact ⟨by omega, le_rfl⟩
        · rw [lv'ne w h]
          exact rng w hw
      have g' : good lv' := by
        refine ⟨fun w hw => ?_, fun a ha b hb => ?_⟩
        · by_cases h : w = v
          · subst h
            rw [lv'v]
            omega
          · rw [lv'ne w h]
            exact hlv.1 w hw
        · have := (rng' a ha).2
          have := (rng' b hb).1
          omega
      have μ' : μ lv' + 1 = μ lv := by
        simp only [hμ]
        rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ (fun w => N - lv w) hv]
        have : ∑ w ∈ Vc.erase v, (N - lv' w) = ∑ w ∈ Vc.erase v, (N - lv w) :=
          Finset.sum_congr rfl fun w hw => by rw [lv'ne w (Finset.mem_erase.1 hw).1]
        rw [this, lv'v, ← hm]
        omega
      have τ' : ∀ y, τ lv' y = τ lv y + hat ((N : ℝ) • y - gridPoint v) / N := by
        intro y
        have e : (fun w => (lv' w : ℝ) / N) =
            update (fun w => (lv w : ℝ) / N) v (((m + 1 : ℕ) : ℝ) / N) := by
          funext w
          by_cases h : w = v
          · subst h
            rw [update_self, lv'v]
          · rw [update_of_ne h, lv'ne w h]
        have h := gridInterp_update (fun w => (lv w : ℝ) / N) v (((m + 1 : ℕ) : ℝ) / N)
          ((N : ℝ) • y)
        rw [← e] at h
        simp only [hτ]
        rw [h, smul_eq_mul, ← hm, Nat.cast_add, Nat.cast_one]
        ring
      have τnear : ∀ lv'' : (Fin k → ℤ) → ℕ, (∀ w ∈ Vc, m ≤ lv'' w ∧ lv'' w ≤ m + 1) →
          ∀ y ∈ orderedSimplex k, dist (τ lv'' y) ((m : ℝ) / N) ≤ (N : ℝ)⁻¹ := by
        intro lv'' h y hy
        refine dist_gridInterp_le _ _ fun w hw => ?_
        obtain ⟨h1, h2⟩ := h w (supVc y hy hw)
        have c1 : (m : ℝ) ≤ lv'' w := by exact_mod_cast h1
        have c2 : (lv'' w : ℝ) ≤ m + 1 := by exact_mod_cast h2
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos N0', abs_of_nonneg (by linarith),
          inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith) N0'.le
      have vΔ : (N : ℝ)⁻¹ • gridPoint v ∈ orderedSimplex k := (memVc v).1 hv
      have mI : (m : ℝ) / N ∈ I01 := by
        have : (m : ℝ) ≤ N := by exact_mod_cast mN.le
        exact ⟨by positivity, (div_le_one N0').2 this⟩
      obtain ⟨i, hi, hzone⟩ := hδ2 ((N : ℝ)⁻¹ • gridPoint v, (m : ℝ) / N) ⟨vΔ, mI⟩
      set μn := μ lv' with hμn'
      have εs0 : 0 < min (β μn) eo := lt_min (βpos _) eo0
      obtain ⟨η, hZM⟩ := hdz _ εs0 i hi
      have r0 := rz0 i
      set φ := chartAt E (cz i) with hφ
      set o := oz i with ho
      set r := rz i with hr
      set G : (Fin k → ℝ) → M := fun y => Fm y (τ lv' y) with hG
      have Gc : ContinuousOn G (orderedSimplex k) := Fmc lv' g'
      have inball : ∀ y ∈ orderedSimplex k, 0 < hat ((N : ℝ) • y - gridPoint v) →
          ∀ s ∈ I01, dist s ((m : ℝ) / N) ≤ (N : ℝ)⁻¹ → F0 (y, s) ∈ Wz i := by
        intro y _ hpos s _ hs
        refine (hzone (y, s) ?_).2
        rw [Prod.dist_eq]
        refine max_lt ?_ (hs.trans_lt (by linarith))
        exact (dist_le_of_hat_pos N0 hpos).trans_lt (by linarith)
      have βμ : β (μ lv) ≤ e0 / 8 := βle _
      have near : ∀ y ∈ orderedSimplex k, 0 < hat ((N : ℝ) • y - gridPoint v) →
          ∀ x : M, ∀ s ∈ I01, dist s ((m : ℝ) / N) ≤ (N : ℝ)⁻¹ → dist x (Fm y s) ≤ e0 / 8 →
          x ∈ φ.source ∧ dist (φ x) o < r / 4 := by
        intro y hy hpos x s hs hsm hx
        obtain ⟨h1, h2⟩ := inball y hy hpos s hs hsm
        have d1 := FmF0 y hy s hs
        have d2 := dist_triangle x (Fm y s) (F0 (y, s))
        have h2' := mem_ball.1 h2
        obtain ⟨h3, h4⟩ := hez i (F0 (y, s)) ⟨φ (F0 (y, s)), h2'.le, φ.left_inv h1⟩ x
          (by rw [dist_comm]; linarith [(he0 i hi).1])
        refine ⟨h3, ?_⟩
        have := dist_triangle (φ x) (φ (F0 (y, s))) o
        rw [dist_comm (φ x) (φ (F0 (y, s)))] at this
        linarith
      have vsupp : ∀ y ∈ orderedSimplex k, 0 < hat ((N : ℝ) • y - gridPoint v) →
          dist (τ lv y) ((m : ℝ) / N) ≤ (N : ℝ)⁻¹ ∧ dist (τ lv' y) ((m : ℝ) / N) ≤ (N : ℝ)⁻¹ :=
        fun y hy _ => ⟨τnear lv rng y hy, τnear lv' rng' y hy⟩
      set Rc : ((Fin k → ℤ) → ℕ) → Finset (Finset (Fin k → ℤ)) := fun lv'' =>
        Vc.powerset.filter fun ρ => IsGridChain ρ ∧
          ((∀ w ∈ ρ, l0 ((N : ℝ)⁻¹ • gridPoint w) = 0) ∨ ∀ w ∈ ρ, lv'' w = N) with hRc
      have memRc : ∀ lv'' ρ, ρ ∈ Rc lv'' ↔ ρ ⊆ Vc ∧ IsGridChain ρ ∧
          ((∀ w ∈ ρ, l0 ((N : ℝ)⁻¹ • gridPoint w) = 0) ∨ ∀ w ∈ ρ, lv'' w = N) := by
        intro lv'' ρ
        exact Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)
      have Rmesh : ∀ lv'', ∀ ρ ∈ Rc lv'', IsMeshSimplex N ρ := fun lv'' ρ hρ =>
        ⟨((memRc lv'' ρ).1 hρ).2.1, fun w hw => (memVc w).1 (((memRc lv'' ρ).1 hρ).1 hw)⟩
      have Rval : ∀ lv'', ∀ ρ ∈ Rc lv'', ∀ y ∈ gridSimplex N ρ, lN y = 0 ∨ τ lv'' y = 1 := by
        intro lv'' ρ hρ y hy
        obtain ⟨-, hch, h | h⟩ := (memRc lv'' ρ).1 hρ
        · left
          have sub := gridSupport_subset_of_mem_gridSimplex N0 hch hy
          exact Finset.sum_eq_zero fun w hw => by simp [h w (sub hw)]
        · right
          have sub := gridSupport_subset_of_mem_gridSimplex N0 hch hy
          have : τ lv'' y = gridInterp (fun _ => (1 : ℝ)) ((N : ℝ) • y) := by
            refine gridInterp_congr _ _ _ fun w hw => ?_
            rw [h w (sub hw), div_self N0'.ne']
          rw [this]
          simpa [gridInterp] using sum_hat_gridSupport ((N : ℝ) • y)
      have Gf : ∀ y, lN y = 0 ∨ τ lv' y = 1 → G y = f y := by
        intro y h
        change D ((1 - τ lv' y) * lN y) (f y) = f y
        rcases h with h | h
        · rw [h, mul_zero, D0]
        · rw [h, sub_self, zero_mul, D0]
      have inRc : ∀ lv'', ∀ y ∈ orderedSimplex k, lN y = 0 →
          gridSupport ((N : ℝ) • y) ∈ Rc lv'' := by
        intro lv'' y hy h
        refine (memRc _ _).2 ⟨supVc y hy, isGridChain_gridSupport _, Or.inl fun w hw => ?_⟩
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
          smul_nonneg (hat_nonneg _) (l01 _).1).1 h w hw
        exact (smul_eq_zero.1 h1).resolve_left (mem_gridSupport.1 hw).ne'
      have pos_of_new : ∀ y ∈ orderedSimplex k, (∀ ρ ∈ Rc lv, y ∉ gridSimplex N ρ) →
          y ∈ Y0 := by
        intro y hy hn
        refine lNpos y hy ((lN01 y).1.lt_of_ne fun h => ?_)
        exact hn _ (inRc lv y hy h.symm) (mem_gridSimplex_gridSupport N0 y)
      obtain ⟨h', h'𝔪, h'fix, h'A, ⟨Λ', hΛ'⟩, Γ', Γ'c, Γ'V, Γ'd, Γ'ex⟩ :=
        engulf_step h𝔐 IH hk (cz i) o r0 (zsub i) hZM εs0 (h.homeomorph '' V) C
          (h.homeomorph.isOpenMap V hV) hC (fun x hx => ⟨x, hCV hx, hfix.homeomorph_apply hx⟩)
          (IsSink.image ⟨D, Dc, D0, D1, DV, DC⟩ h hfix) A hA hAim
          (fun p hp => zdis i p (Finset.mem_insert_of_mem hp)) c0 S0 h0 h0c
          (zdis i (c0, S0) (Finset.mem_insert_self _ _)) α αinj αmem ι
          (fun j => ⟨(P j).dim, Λ j, (P j).fixed⟩)
          (fun j => by
            refine ⟨(hP j).1, (hΛ j).1, (hΛ j).2.1, fun rc hrc => ?_⟩
            obtain ⟨a1, a2, p, hp, a, ha, heq⟩ := (hP j).2.2.2 rc hrc
            exact ⟨a1, a2, p, hp, a, ha, fun y hy => ((hΛ j).2.2.2 rc hrc hy).trans (heq y hy)⟩)
          Γ G Γc Gc ΓV N N0 v (Rc lv) (Rc lv')
          (fun ρ hρ => ⟨Rmesh lv ρ hρ, fun y hy =>
            Γex y ((Rmesh lv ρ hρ).subset hy) (Rval lv ρ hρ y hy)⟩)
          (fun ρ hρ => ⟨Rmesh lv' ρ hρ, fun y hy => Gf y (Rval lv' ρ hρ y hy)⟩)
          (fun ρ hρ y hy => by
            have yΔ := (Rmesh lv ρ hρ).subset hy
            rw [Γex y yΔ (Rval lv ρ hρ y hy)]
            refine Gf y ?_
            obtain ⟨hsub', hch, h | h⟩ := (memRc lv ρ).1 hρ
            · exact Rval lv' ρ ((memRc _ _).2 ⟨hsub', hch, Or.inl h⟩) y hy
            · refine Rval lv' ρ ((memRc _ _).2 ⟨hsub', hch, Or.inr fun w hw => ?_⟩) y hy
              have : w ≠ v := fun e => by
                have := h w hw
                rw [e] at this
                omega
              rw [lv'ne w this]
              exact h w hw)
          (fun ρ hρ y hy h0' => by
            have yΔ := (Rmesh lv' ρ hρ).subset hy
            obtain ⟨hsub', hch, h⟩ := (memRc lv' ρ).1 hρ
            have sub := gridSupport_subset_of_mem_gridSimplex N0 hch hy
            refine ⟨gridSupport ((N : ℝ) • y), (memRc _ _).2
              ⟨supVc y yΔ, isGridChain_gridSupport _, ?_⟩, mem_gridSimplex_gridSupport N0 y⟩
            rcases h with h | h
            · exact Or.inl fun w hw => h w (sub hw)
            · refine Or.inr fun w hw => ?_
              have : w ≠ v := fun e => (mem_gridSupport.1 (e ▸ hw)).ne' h0'
              rw [← lv'ne w this]
              exact h w (sub hw))
          (fun y hy hpos => by
            obtain ⟨a, b⟩ := vsupp y hy hpos
            obtain ⟨s1, s2⟩ := near y hy hpos (Γ y) _ (τ01 lv hlv y hy) a ((Γd y hy).trans βμ)
            obtain ⟨s3, s4⟩ := near y hy hpos (G y) _ (τ01 lv' g' y hy) b
              (by change dist (Fm y (τ lv' y)) (Fm y (τ lv' y)) ≤ _; rw [dist_self]; positivity)
            exact ⟨s1, s3, s2, s4⟩)
          Z (κ := δ0 / 2) (by positivity)
          (fun p hp hpc y hy hα => by
            refine ⟨hy, Or.inr (mem_iUnion₂.2 ⟨p, hp, α y, hα, ?_⟩)⟩
            rw [hpc])
          (fun y hy _ hn => (pos_of_new y hy hn).2)
          (s := sz i) (sz0 i)
          (fun y hy hpos hn => by
            obtain ⟨a, b⟩ := vsupp y hy hpos
            have s1 := τ01 lv hlv y hy
            have s2 := τ01 lv' g' y hy
            obtain ⟨Γs, Γo⟩ := near y hy hpos (Γ y) _ s1 a ((Γd y hy).trans βμ)
            have dτ : |τ lv y - τ lv' y| ≤ (N : ℝ)⁻¹ := by
              rw [τ', sub_add_cancel_left, abs_neg, abs_of_nonneg
                (div_nonneg (hat_nonneg _) N0'.le), inv_eq_one_div]
              refine div_le_div_of_nonneg_right ?_ N0'.le
              have : 0 ≤ gridGauge ((N : ℝ) • y - gridPoint v) :=
                (norm_nonneg _).trans (norm_le_gridGauge _)
              exact max_le zero_le_one (by linarith)
            have dFm := Fms y hy _ s1 _ s2 dτ
            have dΓG : dist (Γ y) (G y) ≤ e0 := by
              have := dist_triangle (Γ y) (Fm y (τ lv y)) (G y)
              have := Γd y hy
              change dist (Fm y (τ lv y)) (G y) < e0 / 8 at dFm
              linarith
            obtain ⟨-, dφ⟩ := hmz i (Γ y) ⟨φ (Γ y), mem_closedBall.2 (by linarith), φ.left_inv Γs⟩
              (G y) (dΓG.trans (he0 i hi).2)
            refine ⟨dφ, fun x _ hxd hxC => ?_⟩
            have x9 : x ∈ closedBall o (9 / 10 * r) := by
              have := dist_triangle x (φ (Γ y)) o
              have := szr i
              exact mem_closedBall.2 (by linarith)
            have h1 := hsz i x x9 (φ (Γ y)) (mem_closedBall.2 (by linarith)) hxd
            rw [← hφ, φ.left_inv Γs] at h1
            have inK : Fm y (τ lv y) ∈ K0 :=
              ⟨((1 - τ lv y) * lN y, f y), ⟨prod01 _ _ s1 (lN01 y),
                mem_image_of_mem f (pos_of_new y hy hn)⟩, rfl⟩
            have h2 := hγ _ inK _ hxC
            have := dist_triangle4_right (Fm y (τ lv y)) (φ.symm x) (Γ y) (Γ y)
            have h3 := dist_triangle (Fm y (τ lv y)) (Γ y) (φ.symm x)
            rw [dist_comm (Fm y (τ lv y)) (Γ y), dist_comm (Γ y) (φ.symm x)] at h3
            have := Γd y hy
            linarith)
          (fun y hy h0' => by
            have e : τ lv' y = τ lv y := by rw [τ', h0', zero_div, add_zero]
            change dist (Γ y) (Fm y (τ lv' y)) ≤ _
            rw [e]
            refine (Γd y hy).trans ?_
            rw [← μ', βs]
            exact min_le_left _ _)
      refine ⟨lv', g', by omega, h.trans h', Γ', Λ', h𝔐.trans _ _ h𝔪 h'𝔪, hfix.trans h'fix, ?_⟩
      have img : (h.trans h').homeomorph '' V = h'.homeomorph '' (h.homeomorph '' V) :=
        Motion.image_trans h h' V
      rw [img]
      refine ⟨h'A, Γ'c, Γ'V, fun y hy => ((Γ'd y hy).trans_le (min_le_left _ _)).le,
        fun y hy h => ?_, fun j => ?_⟩
      · have mem : gridSupport ((N : ℝ) • y) ∈ Rc lv' := by
          rcases h with h | h
          · exact inRc lv' y hy h
          refine (memRc _ _).2 ⟨supVc y hy, isGridChain_gridSupport _, Or.inr fun w hw => ?_⟩
          have le : ∀ u ∈ gridSupport ((N : ℝ) • y), (lv' u : ℝ) / N ≤ 1 := fun u hu => by
            have : (lv' u : ℝ) ≤ N := by exact_mod_cast g'.1 u (supVc y hy hu)
            exact (div_le_one N0').2 this
          have h1 := gridInterp_eq_one _ _ le h w hw
          rw [div_eq_one_iff_eq N0'.ne'] at h1
          exact_mod_cast h1
        exact Γ'ex _ mem y (mem_gridSimplex_gridSupport N0 y)
      · obtain ⟨a1, a2, a3, a4⟩ := hΛ' j
        refine ⟨a1, a2, fun y hy => ?_, fun rc hrc => (a4 rc hrc).trans ((hΛ j).2.2.2 rc hrc)⟩
        have b1 : dist (Λ' j y) (Λ j y) ≤ eo := ((a3 y hy).trans_le (min_le_right _ _)).le
        have b2 := (hΛ j).2.2.1 y hy
        have e : (μ lv : ℝ) = (μn : ℝ) + 1 := by exact_mod_cast μ'.symm
        have := dist_triangle (Λ' j y) (Λ j y) ((P j).map y)
        rw [e] at b2
        have r : ((S : ℝ) - μn) * eo = eo + ((S : ℝ) - ((μn : ℝ) + 1)) * eo := by ring
        rw [r]
        linarith
  obtain ⟨lv, hlv, hμS, h, Γ, Λ, h𝔪, hfix, hAim, -, ΓV, -, Γex, hΛ⟩ := run S le_rfl
  have μ0 : μ lv = 0 := by omega
  have full : ∀ w ∈ Vc, lv w = N := by
    intro w hw
    have h1 : N - lv w = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).1 μ0 w hw
    have h2 := hlv.1 w hw
    omega
  have τ1 : ∀ y ∈ orderedSimplex k, τ lv y = 1 := by
    intro y hy
    have : τ lv y = gridInterp (fun _ => (1 : ℝ)) ((N : ℝ) • y) := by
      refine gridInterp_congr _ _ _ fun w hw => ?_
      rw [full w (supVc y hy hw), div_self N0'.ne']
    rw [this]
    simpa [gridInterp] using sum_hat_gridSupport ((N : ℝ) • y)
  refine ⟨h, h𝔪, hfix, hAim, ?_, Λ, fun i => ?_⟩
  · unfold pieceImage
    rintro _ ⟨x, hx, rfl⟩
    rw [← αim] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have h1 := ΓV hy
    rwa [Γex y hy (Or.inr (τ1 y hy))] at h1
  · obtain ⟨a1, a2, a3, a4⟩ := hΛ i
    refine ⟨a1, a2, fun y hy => (a3 y hy).trans_lt ?_, a4⟩
    rw [μ0, Nat.cast_zero, sub_zero, heo, ← mul_div_assoc, div_lt_iff₀ S1]
    linarith

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem engulfs_zero {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐) :
    Engulfs E M 𝔐 0 := by
  intro V C _ _ _ _ A N _ _ hAV hN ι _ P hP ε hε
  have img : (Motion.refl : Motion 𝓘(ℝ, E) M).homeomorph '' V = V := Motion.image_refl V
  refine ⟨Motion.refl, h𝔐.refl, Motion.fixes_refl C, fun p hp => ?_, fun i => (P i).map, fun i =>
    ⟨(hP i).2.1, by rw [img]; exact (hP i).2.2.1, fun y _ => by rwa [dist_self],
      fun _ _ => eqOn_refl _ _⟩⟩
  rw [img]
  rcases hp with hp | hp
  · exact hAV p hp
  · have : p.2 = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hN p hp))
    simp [pieceImage, this]

theorem engulfs_succ {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐) {k : ℕ}
    (IH : Engulfs E M 𝔐 k) (hk : k + 3 ≤ finrank ℝ E) : Engulfs E M 𝔐 (k + 1) := by
  classical
  intro V C hV hC hCV hsink A N hval hcompat hAV hN ι _ P hP ε hε
  have main : ∀ N : Finset (M × Finset E), ∀ V : Set M, IsOpen V → C ⊆ V → IsSink V C →
      ∀ A : Finset (M × Finset E), (∀ p, p ∈ A ∨ p ∈ N → PieceValid p) →
      PiecesCompatible ((A : Set (M × Finset E)) ∪ N) → (∀ p ∈ A, pieceImage p ⊆ V) →
      (∀ p ∈ N, p.2.card ≤ k + 1) → ∀ P : ι → Patch M,
      (∀ i, (P i).Admissible (A : Set (M × Finset E)) V) → ∀ ε > (0 : ℝ),
      ∃ h : Motion 𝓘(ℝ, E) M, 𝔐 h ∧ h.Fixes C ∧
        (∀ p, p ∈ A ∨ p ∈ N → pieceImage p ⊆ h.homeomorph '' V) ∧
        ∃ Λ : ∀ i, (Fin (P i).dim → ℝ) → M, ∀ i, (P i).Follows (h.homeomorph '' V) (Λ i) ε := by
    clear hval hcompat hAV hN hP hε hV hCV hsink
    intro N
    induction N using Finset.induction with
    | empty =>
    intro V hV hCV hsink A hval hcompat hAV hN P hP ε hε
    have img : (Motion.refl : Motion 𝓘(ℝ, E) M).homeomorph '' V = V := Motion.image_refl V
    refine ⟨Motion.refl, h𝔐.refl, Motion.fixes_refl C, fun p hp => ?_, fun i => (P i).map,
      fun i => ⟨(hP i).2.1, by rw [img]; exact (hP i).2.2.1, fun y _ => by rwa [dist_self],
        fun _ _ => eqOn_refl _ _⟩⟩
    rw [img]
    exact hAV p (hp.resolve_right (Finset.notMem_empty p))
    | insert p N hpN ih =>
    intro V hV hCV hsink A hval hcompat hAV hN P hP ε hε
    have pval : PieceValid p := hval p (Or.inr (Finset.mem_insert_self _ _))
    have pcard : p.2.card ≤ k + 1 := hN p (Finset.mem_insert_self _ _)
    have compat1 : PiecesCompatible (insert p (A : Set (M × Finset E))) := by
      intro a ha b hb
      refine hcompat a ?_ b ?_
      · rcases ha with rfl | ha
        exacts [Or.inr (Finset.mem_insert_self _ _), Or.inl ha]
      · rcases hb with rfl | hb
        exacts [Or.inr (Finset.mem_insert_self _ _), Or.inl hb]
    have one : ∃ h : Motion 𝓘(ℝ, E) M, 𝔐 h ∧ h.Fixes C ∧
        (∀ q ∈ A, pieceImage q ⊆ h.homeomorph '' V) ∧
        pieceImage p ⊆ h.homeomorph '' V ∧ ∃ Λ : ∀ i, (Fin (P i).dim → ℝ) → M,
          ∀ i, (P i).Follows (h.homeomorph '' V) (Λ i) (ε / 2) := by
      have small : ∀ T : Finset (M × Finset E), (∀ q ∈ T, q.1 = p.1 ∧ q.2 ⊆ p.2 ∧ q.2.card ≤ k) →
          ∃ h : Motion 𝓘(ℝ, E) M, 𝔐 h ∧ h.Fixes C ∧
            (∀ q, q ∈ A ∨ q ∈ T → pieceImage q ⊆ h.homeomorph '' V) ∧
            ∃ Λ : ∀ i, (Fin (P i).dim → ℝ) → M,
              ∀ i, (P i).Follows (h.homeomorph '' V) (Λ i) (ε / 2) := by
        intro T hT
        have sub : ∀ q ∈ T, pieceImage q ⊆ pieceImage p := by
          intro q hq
          obtain ⟨h1, h2, -⟩ := hT q hq
          unfold pieceImage
          rw [h1]
          exact image_mono (convexHull_mono (Finset.coe_subset.2 h2))
        refine IH V C hV hC hCV hsink A T (fun q hq => ?_) ?_ hAV (fun q hq => (hT q hq).2.2)
          ι P hP (ε / 2) (half_pos hε)
        · rcases hq with hq | hq
          · exact hval q (Or.inl hq)
          obtain ⟨h1, h2, h3⟩ := hT q hq
          refine ⟨?_, by omega⟩
          rw [h1]
          exact (convexHull_mono (Finset.coe_subset.2 h2)).trans pval.1
        · have cls : ∀ a ∈ (A : Set (M × Finset E)) ∪ T,
              ∃ b ∈ insert p (A : Set (M × Finset E)), a.1 = b.1 ∧ pieceImage a ⊆ pieceImage b := by
            rintro a (ha | ha)
            · exact ⟨a, Or.inr ha, rfl, Subset.rfl⟩
            · exact ⟨p, Or.inl rfl, (hT a ha).1, sub a ha⟩
          intro a ha b hb
          obtain ⟨a', ha', ea, sa⟩ := cls a ha
          obtain ⟨b', hb', eb, sb⟩ := cls b hb
          rcases compat1 a' ha' b' hb' with h | h
          · exact Or.inl (h.mono sa sb)
          · exact Or.inr (ea.trans (h.trans eb.symm))
      by_cases hsmall : p.2.card ≤ k
      · obtain ⟨h, h0, h1, h2, h3⟩ := small {p} fun q hq => by
          rw [Finset.mem_singleton] at hq
          subst hq
          exact ⟨rfl, Subset.rfl, hsmall⟩
        exact ⟨h, h0, h1, fun q hq => h2 q (Or.inl hq),
          h2 p (Or.inr (Finset.mem_singleton_self _)), h3⟩
      have card : p.2.card = k + 1 := by omega
      by_cases hind : AffineIndependent ℝ (fun x : p.2 => (x : E))
      · exact engulfs_simplex h𝔐 IH hk V C hV hC hCV hsink A (fun q hq => hval q (Or.inl hq)) hAV
          p.1 p.2 pval compat1 card hind ι P hP (half_pos hε)
      set T := (p.2.powerset.filter fun t : Finset E =>
        AffineIndependent ℝ (fun x : t => (x : E))).image
        (Prod.mk p.1) with hT
      obtain ⟨h, h0, h1, h2, h3⟩ := small T fun q hq => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
        rw [Finset.mem_powerset] at ht1
        refine ⟨rfl, ht1, ?_⟩
        have lt : t.card < p.2.card := by
          refine Finset.card_lt_card (lt_of_le_of_ne ht1 fun e => hind ?_)
          subst e
          exact ht2
        change t.card ≤ k
        omega
      refine ⟨h, h0, h1, fun q hq => h2 q (Or.inl hq), ?_, h3⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [convexHull_eq_union] at hx
      simp only [mem_iUnion] at hx
      obtain ⟨t, ht1, ht2, hx⟩ := hx
      have mem : (p.1, t) ∈ T := Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.coe_subset.1 ht1), ht2⟩)
      exact h2 (p.1, t) (Or.inr mem) ⟨x, hx, rfl⟩
    obtain ⟨h1, h1𝔪, h1fix, h1A, h1p, Λ1, hΛ1⟩ := one
    set P1 : ι → Patch M := fun i => ⟨(P i).dim, Λ1 i, (P i).fixed⟩ with hP1
    have sets : ∀ q, q ∈ Insert.insert p A ∨ q ∈ N → q ∈ A ∨ q ∈ Insert.insert p N := by
      rintro q (hq | hq)
      · rcases Finset.mem_insert.1 hq with rfl | hq
        exacts [Or.inr (Finset.mem_insert_self _ _), Or.inl hq]
      · exact Or.inr (Finset.mem_insert_of_mem hq)
    obtain ⟨h2, h2𝔪, h2fix, h2A, Λ2, hΛ2⟩ := ih (h1.homeomorph '' V) (h1.homeomorph.isOpenMap V hV)
      (fun x hx => ⟨x, hCV hx, h1fix.homeomorph_apply hx⟩) (hsink.image h1 h1fix)
      (Insert.insert p A) (fun q hq => hval q (sets q hq))
      (by
        intro a ha b hb
        have conv : ∀ q ∈ ((Insert.insert p A : Finset (M × Finset E)) : Set (M × Finset E)) ∪ N,
            q ∈ (A : Set (M × Finset E)) ∪ (Insert.insert p N : Finset (M × Finset E)) :=
          fun q hq => sets q hq
        exact hcompat a (conv a ha) b (conv b hb))
      (fun q hq => by
        rcases Finset.mem_insert.1 hq with rfl | hq
        exacts [h1p, h1A q hq])
      (fun q hq => hN q (Finset.mem_insert_of_mem hq))
      P1
      (fun i => by
        refine ⟨(hP i).1, (hΛ1 i).1, (hΛ1 i).2.1, fun rc hrc => ?_⟩
        obtain ⟨a1, a2, q, hq, a, ha, heq⟩ := (hP i).2.2.2 rc hrc
        exact ⟨a1, a2, q, Finset.mem_insert_of_mem hq, a, ha,
          fun y hy => ((hΛ1 i).2.2.2 rc hrc hy).trans (heq y hy)⟩)
      (ε / 2) (half_pos hε)
    have img : (h1.trans h2).homeomorph '' V = h2.homeomorph '' (h1.homeomorph '' V) :=
      Motion.image_trans h1 h2 V
    refine ⟨h1.trans h2, h𝔐.trans _ _ h1𝔪 h2𝔪, h1fix.trans h2fix, fun q hq => ?_, Λ2,
      fun i => ?_⟩
    · rw [img]
      refine h2A q ?_
      rcases hq with hq | hq
      · exact Or.inl (Finset.mem_insert_of_mem hq)
      rcases Finset.mem_insert.1 hq with rfl | hq
      exacts [Or.inl (Finset.mem_insert_self _ _), Or.inr hq]
    · rw [img]
      obtain ⟨a1, a2, a3, a4⟩ := hΛ2 i
      refine ⟨a1, a2, fun y hy => ?_, fun rc hrc => (a4 rc hrc).trans ((hΛ1 i).2.2.2 rc hrc)⟩
      have b1 : dist (Λ2 i y) (Λ1 i y) < ε / 2 := a3 y hy
      have b2 := (hΛ1 i).2.2.1 y hy
      have := dist_triangle (Λ2 i y) (Λ1 i y) ((P i).map y)
      linarith
  exact main N V hV hCV hsink A hval hcompat hAV hN P hP ε hε

theorem engulfs {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐) (k : ℕ)
    (hk : k + 2 ≤ finrank ℝ E) : Engulfs E M 𝔐 k := by
  induction k with
  | zero => exact engulfs_zero h𝔐
  | succ k ih => exact engulfs_succ h𝔐 (ih (by omega)) (by omega)

end Novikov.Engulfing
