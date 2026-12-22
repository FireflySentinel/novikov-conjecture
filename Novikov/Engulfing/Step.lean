module

public import Novikov.Engulfing.Zone

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.Engulfing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem gridSimplex_inter_subset {d m : ℕ} (hm : 0 < m) {S T : Finset (Fin d → ℤ)}
    [DecidableEq (Fin d → ℤ)] (hS : IsGridChain S) (hT : IsGridChain T) :
    gridSimplex m S ∩ gridSimplex m T ⊆ gridSimplex m (S ∩ T) := by
  rintro y ⟨h1, h2⟩
  have a := gridSupport_subset_of_mem_gridSimplex hm hS h1
  have b := gridSupport_subset_of_mem_gridSimplex hm hT h2
  refine convexHull_mono (image_mono (Finset.coe_subset.2 (Finset.subset_inter a b))) ?_
  exact mem_gridSimplex_gridSupport hm y

omit [FiniteDimensional ℝ E] in
theorem exists_coordinate_of_affineIndependent (B : Finset E)
    (h : AffineIndependent ℝ (fun p : B => (p : E))) {q : E} (hq : q ∈ B) :
    ∃ μ : E →ᵃ[ℝ] ℝ, μ q = 1 ∧ ∀ b ∈ B, b ≠ q → μ b = 0 := by
  obtain ⟨t, hBt, ht, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top
    (k := ℝ) (s := (B : Set E)) h
  let b : AffineBasis t ℝ E := ⟨fun p => p, ht, by rwa [Subtype.range_coe]⟩
  refine ⟨b.coord ⟨q, hBt hq⟩, b.coord_apply_eq _, fun x hx hne => ?_⟩
  exact b.coord_apply_ne (j := ⟨x, hBt hx⟩) fun e => hne (congrArg Subtype.val e).symm

@[reducible] def frontPatches {ι : Type} {k : ℕ} (Γ : (Fin k → ℝ) → M)
    (R : Finset (ℕ × Finset (Fin k → ℤ))) (P : ι → Patch M) : Option ι → Patch M
  | none => ⟨k, Γ, R⟩
  | some i => P i

theorem gridSimplex_mono {d m : ℕ} {S T : Finset (Fin d → ℤ)} (h : S ⊆ T) :
    gridSimplex m S ⊆ gridSimplex m T :=
  convexHull_mono (image_mono (Finset.coe_subset.2 h))

theorem engulf_step {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐) {k : ℕ}
    (IH : Engulfs E M 𝔐 k) (hk : k + 3 ≤ finrank ℝ E)
    (c : M) (o : E) {r : ℝ} (hr : 0 < r) (hsub : closedBall o r ⊆ (chartAt E c).target)
    {ε δ η : ℝ} (hZM : ZoneModulus (E := E) c o r ε δ η) (hε : 0 < ε)
    (V C : Set M) (hV : IsOpen V) (hC : IsClosed C) (hCV : C ⊆ V) (hsink : IsSink V C)
    (A : Finset (M × Finset E)) (hA : ∀ p ∈ A, PieceValid p)
    (hAV : ∀ p ∈ A, pieceImage p ⊆ V)
    (hAz : ∀ p ∈ A, p.1 ≠ c → Disjoint (pieceImage p) ((chartAt E c).symm '' closedBall o r))
    (c0 : M) (S0 : Finset E) (h0 : PieceValid (c0, S0))
    (h0c : PiecesCompatible (insert (c0, S0) (A : Set (M × Finset E))))
    (h0z : c0 ≠ c → Disjoint (pieceImage (c0, S0)) ((chartAt E c).symm '' closedBall o r))
    (α : (Fin k → ℝ) →ᵃ[ℝ] E) (hαi : Injective α)
    (hα : MapsTo α (orderedSimplex k) (convexHull ℝ (S0 : Set E)))
    (ι : Type) [Finite ι] (P : ι → Patch M)
    (hP : ∀ i, (P i).Admissible (A : Set (M × Finset E)) V)
    (Γ G : (Fin k → ℝ) → M) (hΓ : ContinuousOn Γ (orderedSimplex k))
    (hG : ContinuousOn G (orderedSimplex k)) (hΓV : MapsTo Γ (orderedSimplex k) V)
    (N : ℕ) (hN : 0 < N) (v : Fin k → ℤ) (Rold Rnew : Finset (Finset (Fin k → ℤ)))
    (hRold : ∀ ρ ∈ Rold, IsMeshSimplex N ρ ∧
      ∀ y ∈ gridSimplex N ρ, Γ y = (chartAt E c0).symm (α y))
    (hRnew : ∀ ρ ∈ Rnew, IsMeshSimplex N ρ ∧
      ∀ y ∈ gridSimplex N ρ, G y = (chartAt E c0).symm (α y))
    (hRR : ∀ ρ ∈ Rold, ∀ y ∈ gridSimplex N ρ, G y = Γ y)
    (hRv : ∀ ρ ∈ Rnew, ∀ y ∈ gridSimplex N ρ, hat ((N : ℝ) • y - gridPoint v) = 0 →
      ∃ ρ' ∈ Rold, y ∈ gridSimplex N ρ')
    (hzone : ∀ y ∈ orderedSimplex k, 0 < hat ((N : ℝ) • y - gridPoint v) →
      Γ y ∈ (chartAt E c).source ∧ G y ∈ (chartAt E c).source ∧
        dist (chartAt E c (Γ y)) o < r / 4 ∧ dist (chartAt E c (G y)) o < r / 4)
    (Zs : Set (Fin k → ℝ)) {κ : ℝ} (hκ : 0 < κ)
    (hZ : ∀ p ∈ A, p.1 = c0 → ∀ y ∈ orderedSimplex k, α y ∈ convexHull ℝ (p.2 : Set E) → y ∈ Zs)
    (hfar : ∀ y ∈ orderedSimplex k, 0 < hat ((N : ℝ) • y - gridPoint v) →
      (∀ ρ ∈ Rold, y ∉ gridSimplex N ρ) → ∀ z ∈ Zs, κ ≤ dist y z)
    {s : ℝ} (hs : 0 < s)
    (hchord : ∀ y ∈ orderedSimplex k, 0 < hat ((N : ℝ) • y - gridPoint v) →
      (∀ ρ ∈ Rold, y ∉ gridSimplex N ρ) →
      dist (chartAt E c (Γ y)) (chartAt E c (G y)) < s ∧
        ∀ x ∈ closedBall o r, dist x (chartAt E c (Γ y)) ≤ 3 * s → (chartAt E c).symm x ∉ C)
    (hclose : ∀ y ∈ orderedSimplex k, hat ((N : ℝ) • y - gridPoint v) = 0 →
      dist (Γ y) (G y) ≤ δ) :
    ∃ h : Motion 𝓘(ℝ, E) M, 𝔐 h ∧ h.Fixes C ∧ (∀ p ∈ A, pieceImage p ⊆ h.homeomorph '' V) ∧
      (∃ Λ : ∀ i, (Fin (P i).dim → ℝ) → M,
        ∀ i, (P i).Follows (h.homeomorph '' V) (Λ i) ε) ∧
      ∃ Γ' : (Fin k → ℝ) → M, ContinuousOn Γ' (orderedSimplex k) ∧
        MapsTo Γ' (orderedSimplex k) (h.homeomorph '' V) ∧
        (∀ y ∈ orderedSimplex k, dist (Γ' y) (G y) < ε) ∧
        ∀ ρ ∈ Rnew, ∀ y ∈ gridSimplex N ρ, Γ' y = (chartAt E c0).symm (α y) := by
  classical
  cases nonempty_fintype ι
  set φ := chartAt E c with hφ
  set φ0 := chartAt E c0 with hφ0
  have n1 : 1 ≤ finrank ℝ E := by omega
  let Q : Option ι → Patch M := frontPatches Γ (Rold.image (Prod.mk N)) P
  set A' : Set (M × Finset E) := insert (c0, S0) (A : Set (M × Finset E)) with hA'
  have hzA' : ∀ p ∈ A', p.1 ≠ c → Disjoint (pieceImage p) (φ.symm '' closedBall o r) := by
    rintro p (rfl | hp) h
    · exact h0z h
    · exact hAz p hp h
  have Qdim : ∀ j, (Q j).dim + 3 ≤ finrank ℝ E := by
    rintro (_ | i)
    · exact hk
    · exact (hP i).1
  have Qcont : ∀ j, ContinuousOn (Q j).map (orderedSimplex (Q j).dim) := by
    rintro (_ | i)
    · exact hΓ
    · exact (hP i).2.1
  have QV : ∀ j, MapsTo (Q j).map (orderedSimplex (Q j).dim) V := by
    rintro (_ | i)
    · exact hΓV
    · exact (hP i).2.2.1
  have αsub : ∀ y ∈ orderedSimplex k, α y ∈ φ0.target := fun y hy => h0.1 (hα hy)
  have oldrec : ∀ ρ ∈ Rold, IsFixedOn {(c0, S0)} Γ (N, ρ) := by
    intro ρ hρ
    obtain ⟨hm, heq⟩ := hRold ρ hρ
    set β : (Fin k → ℝ) →ᵃ[ℝ] E := α.comp ((N : ℝ)⁻¹ • LinearMap.id :
      (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)).toAffineMap with hβ
    refine ⟨hN, hm, (c0, S0), rfl, fun z => β (gridPoint z), fun z hz => ?_, fun y hy => ?_⟩
    · exact hα (hm.2 z hz)
    · have e : gridInterp (fun z => β (gridPoint z)) ((N : ℝ) • y) = α y := by
        rw [gridInterp_affine β]
        change α ((N : ℝ)⁻¹ • (N : ℝ) • y) = α y
        rw [inv_smul_smul₀ (by exact_mod_cast hN.ne')]
      rw [heq y hy, e]
  have Qrec : ∀ j, ∀ rc ∈ (Q j).fixed, IsFixedOn A' (Q j).map rc := by
    rintro (_ | i) rc hrc
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hrc
      obtain ⟨h1, h2, p, hp, h3⟩ := oldrec ρ hρ
      exact ⟨h1, h2, p, Or.inl hp, h3⟩
    · obtain ⟨h1, h2, p, hp, h3⟩ := (hP i).2.2.2 rc hrc
      exact ⟨h1, h2, p, Or.inr hp, h3⟩
  set L0 := N * ∏ j, ∏ rc ∈ (Q j).fixed, rc.1 with hL0
  have L0pos : 0 < L0 := Nat.mul_pos hN (Finset.prod_pos fun j _ =>
    Finset.prod_pos fun rc hrc => (Qrec j rc hrc).1)
  have recdvd : ∀ j, ∀ rc ∈ (Q j).fixed, rc.1 ∣ L0 := fun j rc hrc =>
    Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem (fun rc => rc.1) hrc).trans
      (Finset.dvd_prod_of_mem (fun j => ∏ rc ∈ (Q j).fixed, rc.1) (Finset.mem_univ j))) _
  obtain ⟨μ, μ0, hμ⟩ : ∃ μ > 0, ∀ j, ∀ y ∈ orderedSimplex (Q j).dim, ∀ x,
      dist ((Q j).map y) x < μ → x ∈ V := by
    have Kc : IsCompact (⋃ j, (Q j).map '' orderedSimplex (Q j).dim) :=
      isCompact_iUnion fun j => isCompact_orderedSimplex.image_of_continuousOn (Qcont j)
    obtain ⟨μ, μ0, h⟩ := Kc.exists_thickening_subset_open hV
      (iUnion_subset fun j => (QV j).image_subset)
    refine ⟨μ, μ0, fun j y hy x hx => h (mem_thickening_iff.2
      ⟨_, mem_iUnion.2 ⟨j, y, hy, rfl⟩, by rwa [dist_comm]⟩)⟩
  obtain ⟨γ, γ0, hγ⟩ : ∃ γ > 0, ∀ y ∈ orderedSimplex k, (∀ z ∈ Zs, κ / 2 ≤ dist y z) →
      ∀ p ∈ A, p.1 = c0 → ∀ w ∈ convexHull ℝ (p.2 : Set E), γ ≤ dist (α y) w := by
    set Y := orderedSimplex k ∩ {y | ∀ z ∈ Zs, κ / 2 ≤ dist y z} with hY
    set W := ⋃ p ∈ A.filter (fun p => p.1 = c0), convexHull ℝ (p.2 : Set E) with hW
    have Yc : IsCompact Y := by
      refine isCompact_orderedSimplex.inter_right ?_
      have : {y : Fin k → ℝ | ∀ z ∈ Zs, κ / 2 ≤ dist y z} =
          ⋂ z ∈ Zs, {y | κ / 2 ≤ dist y z} := by
        ext y
        simp
      rw [this]
      exact isClosed_biInter fun z _ =>
        isClosed_le continuous_const (continuous_id.dist continuous_const)
    have Wc : IsCompact W := by
      rw [hW]
      exact (A.filter fun p => p.1 = c0).isCompact_biUnion
        (f := fun p => convexHull ℝ (p.2 : Set E)) fun p _ =>
          p.2.finite_toSet.isCompact_convexHull ℝ
    have dis : ∀ y ∈ Y, α y ∉ W := by
      rintro y ⟨hy, hfy⟩ h
      obtain ⟨p, hp, hw⟩ := mem_iUnion₂.1 h
      obtain ⟨hpA, hpc⟩ := Finset.mem_filter.1 hp
      have := hfy y (hZ p hpA hpc y hy hw)
      rw [dist_self] at this
      linarith
    have key : ∃ γ > 0, ∀ y ∈ Y, ∀ w ∈ W, γ ≤ dist (α y) w := by
      rcases (Y ×ˢ W).eq_empty_or_nonempty with h | h
      · refine ⟨1, one_pos, fun y hy w hw => ?_⟩
        have : (y, w) ∈ Y ×ˢ W := ⟨hy, hw⟩
        rw [h] at this
        exact this.elim
      have cont : Continuous fun p : (Fin k → ℝ) × E => dist (α p.1) p.2 :=
        (α.continuous_of_finiteDimensional.comp continuous_fst).dist continuous_snd
      obtain ⟨p, hp, hmin⟩ := (Yc.prod Wc).exists_isMinOn h cont.continuousOn
      refine ⟨dist (α p.1) p.2, dist_pos.2 fun e => dis p.1 hp.1 (e ▸ hp.2), fun y hy w hw => ?_⟩
      exact hmin (show (y, w) ∈ Y ×ˢ W from ⟨hy, hw⟩)
    obtain ⟨γ, γ0, h⟩ := key
    exact ⟨γ, γ0, fun y hy hfy p hp hpc w hw => h y ⟨hy, hfy⟩ w
      (mem_iUnion₂.2 ⟨p, Finset.mem_filter.2 ⟨hp, hpc⟩, hw⟩)⟩
  obtain ⟨θ1, θ10, hθ1⟩ := exists_symm_modulus c o hr hsub (show 0 < μ / 2 by positivity)
  obtain ⟨θ, θ0, tη, ts, tγ, tr, tμ⟩ : ∃ θ > 0, θ ≤ η / 2 ∧ θ ≤ s / 2 ∧ θ ≤ γ / 8 ∧
      θ ≤ r / 100 ∧ θ ≤ θ1 / 3 := by
    have := hZM.etaPos
    refine ⟨min (η / 2) (min (s / 2) (min (γ / 8) (min (r / 100) (θ1 / 3)))), ?_,
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  have ηr := hZM.etaRadius
  have η0 := hZM.etaPos
  obtain ⟨ρm, ρm0, hρm⟩ := exists_chart_modulus c o hr hsub θ0
  set K9 := φ.symm '' closedBall o (9 / 10 * r) with hK9
  have sub9 : closedBall o (9 / 10 * r) ⊆ φ.target :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have memK9 : ∀ x, x ∈ φ.source → dist (φ x) o ≤ 9 / 10 * r → x ∈ K9 := fun x hx hd =>
    ⟨φ x, hd, φ.left_inv hx⟩
  have uc : ∀ {d : ℕ} (f : (Fin d → ℝ) → M), ContinuousOn f (orderedSimplex d) →
      ∃ δu > 0, ∀ y ∈ orderedSimplex d, ∀ y' ∈ orderedSimplex d, dist y y' < δu →
        dist (f y) (f y') < ρm := by
    intro d f hf
    obtain ⟨δu, h0, h⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_orderedSimplex.uniformContinuousOn_of_continuous hf) ρm ρm0
    exact ⟨δu, h0, fun y hy y' hy' d => h y hy y' hy' d⟩
  obtain ⟨t, t0, htQ, htG, htκ⟩ : ∃ t : ℕ, 0 < t ∧
      (∀ j, ∀ y ∈ orderedSimplex (Q j).dim, ∀ y' ∈ orderedSimplex (Q j).dim,
        dist y y' ≤ 2 * ((L0 * t : ℕ) : ℝ)⁻¹ → dist ((Q j).map y) ((Q j).map y') < ρm) ∧
      (∀ y ∈ orderedSimplex k, ∀ y' ∈ orderedSimplex k,
        dist y y' ≤ 2 * ((L0 * t : ℕ) : ℝ)⁻¹ → dist (G y) (G y') < ρm) ∧
      ((L0 * t : ℕ) : ℝ)⁻¹ ≤ κ / 2 := by
    have lim : Tendsto (fun t : ℕ => ((L0 * t : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ?_)
      exact tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t L0pos) tendsto_id
    have small : ∀ b : ℝ, 0 < b → ∀ᶠ t : ℕ in atTop, 2 * ((L0 * t : ℕ) : ℝ)⁻¹ < b := by
      intro b hb
      have h2 := lim.const_mul (2 : ℝ)
      rw [mul_zero] at h2
      exact h2.eventually_lt_const hb
    have e1 : ∀ᶠ t : ℕ in atTop, ∀ j, ∀ y ∈ orderedSimplex (Q j).dim,
        ∀ y' ∈ orderedSimplex (Q j).dim, dist y y' ≤ 2 * ((L0 * t : ℕ) : ℝ)⁻¹ →
          dist ((Q j).map y) ((Q j).map y') < ρm := by
      refine eventually_all.2 fun j => ?_
      obtain ⟨δu, h0, h⟩ := uc _ (Qcont j)
      exact (small δu h0).mono fun t ht y hy y' hy' d => h y hy y' hy' (d.trans_lt ht)
    have e2 : ∀ᶠ t : ℕ in atTop, ∀ y ∈ orderedSimplex k, ∀ y' ∈ orderedSimplex k,
        dist y y' ≤ 2 * ((L0 * t : ℕ) : ℝ)⁻¹ → dist (G y) (G y') < ρm := by
      obtain ⟨δu, h0, h⟩ := uc _ hG
      exact (small δu h0).mono fun t ht y hy y' hy' d => h y hy y' hy' (d.trans_lt ht)
    have e3 : ∀ᶠ t : ℕ in atTop, ((L0 * t : ℕ) : ℝ)⁻¹ ≤ κ / 2 :=
      lim.eventually_le_const (show (0 : ℝ) < κ / 2 by positivity)
    obtain ⟨t, h⟩ := ((eventually_gt_atTop 0).and (e1.and (e2.and e3))).exists
    exact ⟨t, h⟩
  set m := L0 * t with hm
  have m0 : 0 < m := Nat.mul_pos L0pos t0
  have m0' : (0 : ℝ) < m := by exact_mod_cast m0
  have Ndvd : N ∣ m := Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_refl N) _) _
  have recdvdm : ∀ j, ∀ rc ∈ (Q j).fixed, rc.1 ∣ m := fun j rc hrc =>
    (recdvd j rc hrc).mul_right _
  let pos : ∀ d : ℕ, (Fin d → ℤ) → (Fin d → ℝ) := fun d z => (m : ℝ)⁻¹ • gridPoint z
  let Vert : ∀ d : ℕ, Finset (Fin d → ℤ) := fun d =>
    (Fintype.piFinset fun _ => Finset.Icc (0 : ℤ) m).filter fun z => pos d z ∈ orderedSimplex d
  have memVert : ∀ d z, z ∈ Vert d ↔ pos d z ∈ orderedSimplex d := by
    intro d z
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 := (h.2 i).1
    have h2 := (h.2 i).2
    change 0 ≤ (m : ℝ)⁻¹ * (z i : ℝ) at h1
    change (m : ℝ)⁻¹ * (z i : ℝ) ≤ 1 at h2
    rw [inv_mul_le_one₀ m0'] at h2
    have h3 := nonneg_of_mul_nonneg_right h1 (inv_pos.2 m0')
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h2⟩
  have supVert : ∀ d, ∀ y ∈ orderedSimplex d, gridSupport ((m : ℝ) • y) ⊆ Vert d := by
    intro d y hy z hz
    exact (memVert d z).2 ((isMeshSimplex_gridSupport m0 hy).2 z hz)
  have supDist : ∀ d, ∀ y : Fin d → ℝ, ∀ z ∈ gridSupport ((m : ℝ) • y),
      dist y (pos d z) ≤ (m : ℝ)⁻¹ := fun d y z hz =>
    dist_le_of_hat_pos m0 (mem_gridSupport.1 hz)
  have inv0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.2 m0'.le
  have supNe : ∀ d, ∀ y : Fin d → ℝ, (gridSupport ((m : ℝ) • y)).Nonempty := by
    intro d y
    refine Finset.nonempty_of_ne_empty fun h => ?_
    have := sum_hat_gridSupport ((m : ℝ) • y)
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  let near : ∀ j : Option ι, (Fin (Q j).dim → ℤ) → Prop := fun j z =>
    pos _ z ∈ orderedSimplex (Q j).dim ∧ (Q j).map (pos _ z) ∈ φ.source ∧
      dist (φ ((Q j).map (pos _ z))) o ≤ 9 / 10 * r
  let fixedV : ∀ j : Option ι, (Fin (Q j).dim → ℤ) → Prop := fun j z =>
    ∃ rc ∈ (Q j).fixed, pos _ z ∈ gridSimplex rc.1 rc.2
  let X : Set ((Σ j : Option ι, Fin (Q j).dim → ℤ) ⊕ E) :=
    {x | Sum.elim (fun jz => fixedV jz.1 jz.2) (fun _ => True) x}
  let P0 : (Σ j : Option ι, Fin (Q j).dim → ℤ) ⊕ E → E :=
    Sum.elim (fun jz => φ ((Q jz.1).map (pos _ jz.2))) id
  let E0 : Finset E := (Vert k).image (fun z => α (pos k z)) ∪
    (A.filter fun p => p.1 = c).biUnion Prod.snd
  let I : Finset ((Σ j : Option ι, Fin (Q j).dim → ℤ) ⊕ E) :=
    (Finset.univ.sigma fun j => (Vert (Q j).dim).filter (near j)).image Sum.inl ∪
      E0.image Sum.inr
  obtain ⟨P1, P1X, P1d, P1g⟩ := IsGeneric.extend (X := X) P0 I θ0
  set pts := I.image P1 with hpts
  set exact := (I.filter (· ∈ X)).image P1 with hexact
  have gen0 : IsGeneric id (exact : Set E) pts := P1g.image
  have exact_pts : exact ⊆ pts := Finset.image_subset_image (Finset.filter_subset _ _)
  let Q0 : ∀ j : Option ι, (Fin (Q j).dim → ℤ) → E := fun j z => P1 (Sum.inl ⟨j, z⟩)
  have q1 : ∀ j z, dist (Q0 j z) (φ ((Q j).map (pos _ z))) < θ := fun j z => P1d _
  have q2 : ∀ j z, fixedV j z → Q0 j z = φ ((Q j).map (pos _ z)) := fun j z h => P1X _ h
  have inI : ∀ j z, near j z → (Sum.inl ⟨j, z⟩ : (Σ j : Option ι, Fin (Q j).dim → ℤ) ⊕ E) ∈ I :=
    fun j z h => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_sigma.2
      ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨(memVert _ z).2 h.1, h⟩⟩))
  have q3 : ∀ j z, near j z → Q0 j z ∈ pts := fun j z h => Finset.mem_image_of_mem _ (inI j z h)
  have q3' : ∀ j z, near j z → fixedV j z → Q0 j z ∈ exact := fun j z h hf =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨inI j z h, hf⟩)
  have E0exact : ∀ e ∈ E0, e ∈ exact := by
    intro e he
    have : P1 (Sum.inr e) = e := P1X _ trivial
    rw [← this]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), trivial⟩)
  have q4 : ∀ z ∈ Vert k, α (pos k z) ∈ exact := fun z hz =>
    E0exact _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  have q4' : ∀ p ∈ A, p.1 = c → ∀ e ∈ p.2, e ∈ exact := fun p hp hpc e he =>
    E0exact _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨p, Finset.mem_filter.2 ⟨hp, hpc⟩, he⟩))
  have nontop : ∀ x : E, affineSpan ℝ (id '' (({x} : Finset E) : Set E)) ≠ ⊤ := fun x =>
    affineSpan_image_ne_top id {x} (by simpa using n1)
  have q5 : ∀ j z, near j z → ¬ fixedV j z → Q0 j z ∉ exact := by
    intro j z hn hf hx
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 hx
    obtain ⟨hwI, hwX⟩ := Finset.mem_filter.1 hw
    have h1 : affineSpan ℝ (P1 '' (({w} : Finset _) : Set _)) ≠ ⊤ := by
      rw [Finset.coe_singleton, image_singleton, hwe]
      have := nontop (Q0 j z)
      rwa [Finset.coe_singleton, image_singleton] at this
    refine P1g (Sum.inl ⟨j, z⟩) (inI j z hn) hf {w} (by simpa using hwI)
      (fun h => hf (by rw [Finset.mem_singleton] at h; subst h; exact hwX)) h1 ?_
    rw [Finset.coe_singleton, image_singleton, AffineSubspace.mem_affineSpan_singleton]
    exact hwe.symm
  have pieceZone : ∀ p ∈ A', ∀ x ∈ pieceImage p, ∀ w ∈ closedBall o r, φ.symm w = x →
      p.1 = c := by
    intro p hp x hx w hw he
    by_contra h
    exact (hzA' p hp h).le_bot ⟨hx, w, hw, he⟩
  have pieceZone' : ∀ p ∈ A', ∀ x ∈ pieceImage p, x ∈ φ.source → dist (φ x) o ≤ r → p.1 = c :=
    fun p hp x hx hs hd => pieceZone p hp x hx (φ x) hd (φ.left_inv hs)
  have recval : ∀ {d : ℕ} (f : (Fin d → ℝ) → M) (rc : ℕ × Finset (Fin d → ℤ)),
      IsFixedOn A' f rc → ∀ y ∈ gridSimplex rc.1 rc.2, f y ∈ φ.source → dist (φ (f y)) o ≤ r →
      ∃ p ∈ A', p.1 = c ∧ φ (f y) ∈ convexHull ℝ (p.2 : Set E) := by
    intro d f rc hrc y hy hs hd
    obtain ⟨h1, h2, p, hp, a, ha, heq⟩ := hrc
    have hw : gridInterp a ((rc.1 : ℝ) • y) ∈ convexHull ℝ (p.2 : Set E) := by
      have h := gridInterp_mem_convexHull a _ rc.2
        (gridSupport_subset_of_mem_gridSimplex h1 h2.1 hy)
      exact convexHull_min (image_subset_iff.2 ha) (convex_convexHull ℝ _) h
    have hpA : PieceValid p := by
      rcases hp with rfl | hp
      · exact h0
      · exact hA p hp
    have hx : f y ∈ pieceImage p := ⟨_, hw, (heq y hy).symm⟩
    have hpc := pieceZone' p hp _ hx hs hd
    refine ⟨p, hp, hpc, ?_⟩
    have ht : gridInterp a ((rc.1 : ℝ) • y) ∈ φ.target := by
      have := hpA.1 hw
      rwa [hpc] at this
    rw [heq y hy, hpc, ← hφ, φ.right_inv ht]
    exact hw
  set W : ∀ j : Option ι, (Fin (Q j).dim → ℝ) → E := fun j y => gridInterp (Q0 j) ((m : ℝ) • y)
    with hW
  set Λ1 : ∀ j : Option ι, (Fin (Q j).dim → ℝ) → M := fun j y =>
    if (Q j).map y ∈ φ.source ∧ dist (φ ((Q j).map y)) o < r then
      φ.symm (φ ((Q j).map y) + zoneCut o r (φ ((Q j).map y)) • (W j y - φ ((Q j).map y)))
    else (Q j).map y with hΛ1
  have nbr : ∀ j, ∀ y ∈ orderedSimplex (Q j).dim, ∀ z ∈ gridSupport ((m : ℝ) • y),
      (Q j).map y ∈ φ.source → dist (φ ((Q j).map y)) o ≤ 17 / 20 * r →
      near j z ∧ dist (φ ((Q j).map y)) (φ ((Q j).map (pos _ z))) < θ := by
    intro j y hy z hz hs hd
    have hzΔ := (memVert _ z).1 (supVert _ y hy hz)
    have h1 := htQ j y hy _ hzΔ ((supDist _ y z hz).trans (by linarith))
    obtain ⟨h2, h3⟩ := hρm _ (memK9 _ hs (hd.trans (by linarith))) _ h1.le
    refine ⟨⟨hzΔ, h2, ?_⟩, h3⟩
    have := dist_triangle (φ ((Q j).map (pos _ z))) (φ ((Q j).map y)) o
    rw [dist_comm (φ ((Q j).map (pos _ z))) (φ ((Q j).map y))] at this
    linarith
  have Wclose : ∀ j, ∀ y ∈ orderedSimplex (Q j).dim, (Q j).map y ∈ φ.source →
      dist (φ ((Q j).map y)) o ≤ 17 / 20 * r → dist (W j y) (φ ((Q j).map y)) ≤ 2 * θ := by
    intro j y hy hs hd
    refine dist_gridInterp_le _ _ fun z hz => ?_
    obtain ⟨-, h⟩ := nbr j y hy z hz hs hd
    have := dist_triangle (Q0 j z) (φ ((Q j).map (pos _ z))) (φ ((Q j).map y))
    rw [dist_comm (φ ((Q j).map (pos _ z)))] at this
    have := q1 j z
    linarith
  have Λ1_off : ∀ j y, ¬ ((Q j).map y ∈ φ.source ∧ dist (φ ((Q j).map y)) o < 4 / 5 * r) →
      Λ1 j y = (Q j).map y := by
    intro j y h
    simp only [hΛ1]
    split
    · rename_i h1
      have h2 : 4 / 5 * r ≤ dist (φ ((Q j).map y)) o := not_lt.1 fun h3 => h ⟨h1.1, h3⟩
      rw [zoneCut_eq_zero hr h2, zero_smul, add_zero, φ.left_inv h1.1]
    · rfl
  have Λ1_form : ∀ j y, (Q j).map y ∈ φ.source → dist (φ ((Q j).map y)) o < r →
      Λ1 j y = φ.symm (φ ((Q j).map y) +
        zoneCut o r (φ ((Q j).map y)) • (W j y - φ ((Q j).map y))) := by
    intro j y h1 h2
    simp only [hΛ1]
    exact ite_eq_left ⟨h1, h2⟩
  have formv : ∀ j, ∀ y ∈ orderedSimplex (Q j).dim, (Q j).map y ∈ φ.source →
      dist (φ ((Q j).map y)) o < 17 / 20 * r →
      dist (φ ((Q j).map y) + zoneCut o r (φ ((Q j).map y)) • (W j y - φ ((Q j).map y)))
        (φ ((Q j).map y)) ≤ 2 * θ := by
    intro j y hy h1 h2
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (zoneCut_nonneg _ _ _)]
    have := Wclose j y hy h1 h2.le
    rw [dist_eq_norm] at this
    exact (mul_le_of_le_one_left (norm_nonneg _) (zoneCut_le_one _ _ _)).trans this
  have mem9 : ∀ (a b : E) (R : ℝ), dist a o ≤ R → dist b a ≤ 2 * θ → R + 2 * θ ≤ 9 / 10 * r →
      b ∈ closedBall o (9 / 10 * r) := by
    intro a b R h1 h2 h3
    have := dist_triangle b a o
    exact mem_closedBall.2 (by linarith)
  have Λ1close : ∀ j, ∀ y ∈ orderedSimplex (Q j).dim,
      dist (Λ1 j y) ((Q j).map y) < μ / 2 ∧ dist (Λ1 j y) ((Q j).map y) < ε / 4 := by
    intro j y hy
    by_cases h : (Q j).map y ∈ φ.source ∧ dist (φ ((Q j).map y)) o < 4 / 5 * r
    swap
    · rw [Λ1_off j y h, dist_self]
      exact ⟨by positivity, by positivity⟩
    obtain ⟨h1, h2⟩ := h
    have hv := formv j y hy h1 (h2.trans (by linarith))
    have a9 : φ ((Q j).map y) ∈ closedBall o (9 / 10 * r) := mem_closedBall.2 (by linarith)
    have b9 := mem9 _ _ _ h2.le hv (by linarith)
    have e : φ.symm (φ ((Q j).map y)) = (Q j).map y := φ.left_inv h1
    rw [Λ1_form j y h1 (h2.trans (by linarith))]
    constructor
    · have := hθ1 _ b9 _ a9 (hv.trans_lt (by linarith))
      rwa [← hφ, e] at this
    · have := hZM.inverse _ b9 _ a9 (hv.trans_lt (by linarith))
      rwa [← hφ, e] at this
  have Λ1cont : ∀ j, ContinuousOn (Λ1 j) (orderedSimplex (Q j).dim) := by
    intro j y hy
    have fc := Qcont j y hy
    by_cases h : (Q j).map y ∈ φ.symm '' closedBall o (41 / 50 * r)
    · obtain ⟨w, hw, he⟩ := h
      rw [mem_closedBall] at hw
      have wt : w ∈ φ.target := hsub (mem_closedBall.2 (by linarith))
      have h1 : (Q j).map y ∈ φ.source := he ▸ φ.map_target wt
      have h2 : dist (φ ((Q j).map y)) o < 17 / 20 * r := by
        rw [← he, φ.right_inv wt]
        linarith
      have c1 : ContinuousWithinAt (fun y => φ ((Q j).map y)) (orderedSimplex (Q j).dim) y :=
        (φ.continuousAt h1).comp_continuousWithinAt fc
      have c2 : ContinuousWithinAt (fun y => φ ((Q j).map y) +
          zoneCut o r (φ ((Q j).map y)) • (W j y - φ ((Q j).map y)))
          (orderedSimplex (Q j).dim) y := by
        refine c1.add (((continuous_zoneCut o r).continuousAt.comp_continuousWithinAt c1).smul
          (ContinuousWithinAt.sub ?_ c1))
        exact ((continuous_gridInterp _).comp (continuous_const_smul (m : ℝ))).continuousWithinAt
      have hv := formv j y hy h1 h2
      have b9 := mem9 _ _ _ h2.le hv (by linarith)
      have c3 : ContinuousWithinAt (fun y => φ.symm (φ ((Q j).map y) +
          zoneCut o r (φ ((Q j).map y)) • (W j y - φ ((Q j).map y))))
          (orderedSimplex (Q j).dim) y :=
        Filter.Tendsto.comp (φ.continuousAt_symm (sub9 b9)) c2
      have ev : ∀ᶠ y' in 𝓝[orderedSimplex (Q j).dim] y,
          (Q j).map y' ∈ φ.source ∧ dist (φ ((Q j).map y')) o < 17 / 20 * r :=
        (fc.eventually_mem (φ.open_source.mem_nhds h1)).and
          (c1.eventually (show ∀ᶠ a in 𝓝 (φ ((Q j).map y)), dist a o < 17 / 20 * r from
            (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds h2))
      refine c3.congr_of_eventuallyEq ?_ (Λ1_form j y h1 (h2.trans (by linarith)))
      filter_upwards [ev] with y' hy'
      exact Λ1_form j y' hy'.1 (hy'.2.trans (by linarith))
    · have cl : IsClosed (φ.symm '' closedBall o (41 / 50 * r)) :=
        ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono
          ((closedBall_subset_closedBall (by linarith)).trans hsub))).isClosed
      have off : ∀ y', (Q j).map y' ∉ φ.symm '' closedBall o (41 / 50 * r) →
          Λ1 j y' = (Q j).map y' := by
        intro y' h'
        refine Λ1_off j y' fun h2 => h' ⟨φ ((Q j).map y'), ?_, φ.left_inv h2.1⟩
        exact mem_closedBall.2 (by linarith [h2.2])
      refine fc.congr_of_eventuallyEq ?_ (off y h)
      filter_upwards [fc.eventually_mem (cl.isOpen_compl.mem_nhds h)] with y' hy'
      exact off y' hy'
  have Λ1V : ∀ j, MapsTo (Λ1 j) (orderedSimplex (Q j).dim) V := by
    intro j y hy
    refine hμ j y hy _ ?_
    rw [dist_comm]
    exact (Λ1close j y hy).1.trans (by linarith)
  have Λ1rec : ∀ j, ∀ rc ∈ (Q j).fixed, EqOn (Λ1 j) (Q j).map (gridSimplex rc.1 rc.2) := by
    intro j rc hrc y hy
    obtain ⟨h1, h2, p, hp, a, ha, heq⟩ := Qrec j rc hrc
    have yΔ := h2.subset hy
    by_cases h : (Q j).map y ∈ φ.source ∧ dist (φ ((Q j).map y)) o < 4 / 5 * r
    swap
    · exact Λ1_off j y h
    obtain ⟨hs, hd⟩ := h
    have vals : ∀ y' ∈ gridSimplex rc.1 rc.2, (Q j).map y' ∈ φ.source →
        dist (φ ((Q j).map y')) o ≤ r →
        φ ((Q j).map y') = gridInterp a ((rc.1 : ℝ) • y') := by
      intro y' hy' hs' hd'
      have hw : gridInterp a ((rc.1 : ℝ) • y') ∈ convexHull ℝ (p.2 : Set E) := by
        have h := gridInterp_mem_convexHull a _ rc.2
          (gridSupport_subset_of_mem_gridSimplex h1 h2.1 hy')
        exact convexHull_min (image_subset_iff.2 ha) (convex_convexHull ℝ _) h
      have hpv : PieceValid p := by
        rcases hp with rfl | hp
        · exact h0
        · exact hA p hp
      have hpc := pieceZone' p hp _ ⟨_, hw, (heq y' hy').symm⟩ hs' hd'
      have ht : gridInterp a ((rc.1 : ℝ) • y') ∈ φ.target := by
        have := hpv.1 hw
        rwa [hpc] at this
      rw [heq y' hy', hpc, ← hφ, φ.right_inv ht]
    have We : W j y = φ ((Q j).map y) := by
      rw [vals y hy hs (hd.le.trans (by linarith))]
      refine gridInterp_mesh_refine h1 m0 (recdvdm j rc hrc) h2.1 a (Q0 j) hy fun w hw => ?_
      have wfine : (m : ℝ)⁻¹ • gridPoint w ∈ gridSimplex rc.1 rc.2 := by
        obtain ⟨r', hr'⟩ := recdvdm j rc hrc
        have r0 : 0 < r' := Nat.pos_of_mul_pos_left (hr' ▸ m0)
        have := gridSupport_fine h1 r0 h2.1 hy (w := w) (by rwa [← hr'])
        rwa [← hr'] at this
      obtain ⟨hn, -⟩ := nbr j y yΔ w hw hs (hd.le.trans (by linarith))
      rw [q2 j w ⟨rc, hrc, wfine⟩]
      exact vals _ wfine hn.2.1 (hn.2.2.trans (by linarith))
    rw [Λ1_form j y hs (hd.trans (by linarith)), We, sub_self, smul_zero, add_zero,
      φ.left_inv hs]
  let Near : ∀ j : Option ι, Finset (Finset (Fin (Q j).dim → ℤ)) := fun j =>
    (Vert (Q j).dim).powerset.filter fun ρ => IsGridChain ρ ∧ ∀ z ∈ ρ,
      (Q j).map (pos _ z) ∈ φ.source ∧ dist (φ ((Q j).map (pos _ z))) o ≤ 3 / 5 * r
  have memNear : ∀ j ρ, ρ ∈ Near j ↔ ρ ⊆ Vert (Q j).dim ∧ IsGridChain ρ ∧ ∀ z ∈ ρ,
      (Q j).map (pos _ z) ∈ φ.source ∧ dist (φ ((Q j).map (pos _ z))) o ≤ 3 / 5 * r := by
    intro j ρ
    exact Finset.mem_filter.trans (and_congr_left' Finset.mem_powerset)
  have nearMesh : ∀ j, ∀ ρ ∈ Near j, IsMeshSimplex m ρ := fun j ρ hρ =>
    ⟨((memNear j ρ).1 hρ).2.1, fun z hz => (memVert _ z).1 (((memNear j ρ).1 hρ).1 hz)⟩
  have nearV : ∀ j, ∀ ρ ∈ Near j, ∀ z ∈ ρ, near j z := by
    intro j ρ hρ z hz
    have h := ((memNear j ρ).1 hρ).2.2 z hz
    exact ⟨(nearMesh j ρ hρ).2 z hz, h.1, h.2.trans (by linarith)⟩
  have n1' : ∀ j, ∀ ρ ∈ Near j, ∀ y ∈ gridSimplex m ρ,
      (Q j).map y ∈ φ.source ∧ dist (φ ((Q j).map y)) o ≤ 13 / 20 * r ∧
        Λ1 j y = φ.symm (W j y) := by
    intro j ρ hρ y hy
    have hm' := nearMesh j ρ hρ
    have yΔ := hm'.subset hy
    obtain ⟨z, hz⟩ : ρ.Nonempty := by
      refine Finset.nonempty_of_ne_empty fun h => ?_
      rw [h] at hy
      simp [gridSimplex] at hy
    have h := ((memNear j ρ).1 hρ).2.2 z hz
    have h1 := htQ j _ (hm'.2 z hz) y yΔ (by
      rw [dist_comm]
      exact (dist_le_of_mem_gridSimplex m0 hm'.1 hy hz).trans (by linarith))
    obtain ⟨h2, h3⟩ := hρm _ (memK9 _ h.1 (h.2.trans (by linarith))) _ h1.le
    have h4 : dist (φ ((Q j).map y)) o ≤ 13 / 20 * r := by
      have := dist_triangle (φ ((Q j).map y)) (φ ((Q j).map (pos _ z))) o
      rw [dist_comm (φ ((Q j).map y)) (φ ((Q j).map (pos _ z)))] at this
      linarith [h.2]
    refine ⟨h2, h4, ?_⟩
    rw [Λ1_form j y h2 (h4.trans_lt (by linarith)), zoneCut_eq_one hr (h4.trans (by linarith)),
      one_smul, add_sub_cancel]
  have supNear : ∀ j, ∀ y ∈ orderedSimplex (Q j).dim, (Q j).map y ∈ φ.source →
      dist (φ ((Q j).map y)) o ≤ 11 / 20 * r → gridSupport ((m : ℝ) • y) ∈ Near j := by
    intro j y hy hs hd
    refine (memNear j _).2 ⟨supVert _ y hy, isGridChain_gridSupport _, fun z hz => ?_⟩
    obtain ⟨hn, h⟩ := nbr j y hy z hz hs (hd.trans (by linarith))
    refine ⟨hn.2.1, ?_⟩
    have := dist_triangle (φ ((Q j).map (pos _ z))) (φ ((Q j).map y)) o
    rw [dist_comm (φ ((Q j).map (pos _ z))) (φ ((Q j).map y))] at this
    linarith
  have n2 : ∀ j, ∀ y ∈ orderedSimplex (Q j).dim, Λ1 j y ∈ φ.source →
      dist (φ (Λ1 j y)) o ≤ 1 / 2 * r → gridSupport ((m : ℝ) • y) ∈ Near j := by
    intro j y hy hs hd
    by_cases h : (Q j).map y ∈ φ.source ∧ dist (φ ((Q j).map y)) o < 4 / 5 * r
    swap
    · rw [Λ1_off j y h] at hs hd
      exact supNear j y hy hs (hd.trans (by linarith))
    obtain ⟨h1, h2⟩ := h
    have hv := formv j y hy h1 (h2.trans (by linarith))
    have b9 := mem9 _ _ _ h2.le hv (by linarith)
    rw [Λ1_form j y h1 (h2.trans (by linarith)), φ.right_inv (sub9 b9)] at hd
    refine supNear j y hy h1 ?_
    have := dist_triangle (φ ((Q j).map y)) (φ ((Q j).map y) +
      zoneCut o r (φ ((Q j).map y)) • (W j y - φ ((Q j).map y))) o
    rw [dist_comm (φ ((Q j).map y)) (_ + _)] at this
    linarith
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin k → ℤ), U = (Vert k).filter fun u =>
    0 < hat ((N : ℝ) • pos k u - gridPoint v) ∧ ¬ fixedV none u := ⟨_, rfl⟩
  obtain ⟨e1, e10, e1sum⟩ : ∃ e1 : ℝ, 0 < e1 ∧ ((U.card : ℝ) + 1) * e1 = min ρm (ε / 4) := by
    have c0 : (0 : ℝ) < (U.card : ℝ) + 1 := Nat.cast_add_one_pos _
    exact ⟨min ρm (ε / 4) / ((U.card : ℝ) + 1), div_pos (lt_min ρm0 (by linarith)) c0,
      mul_div_cancel₀ _ c0.ne'⟩
  have memU : ∀ u ∈ U, pos k u ∈ orderedSimplex k ∧
      0 < hat ((N : ℝ) • pos k u - gridPoint v) ∧ ¬ fixedV none u := by
    intro u hu
    rw [hU] at hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact ⟨(memVert _ u).1 h1, h2⟩
  have notold : ∀ u : Fin k → ℤ, ¬ fixedV none u → ∀ ρ ∈ Rold, pos k u ∉ gridSimplex N ρ :=
    fun u h ρ hρ h' => h ⟨(N, ρ), Finset.mem_image_of_mem _ hρ, h'⟩
  have front_fixed : ∀ z : Fin k → ℤ, fixedV none z → Γ (pos k z) ∈ φ.source →
      dist (φ (Γ (pos k z))) o ≤ r → c0 = c ∧ φ (Γ (pos k z)) = α (pos k z) := by
    rintro z ⟨rc, hrc, hz⟩ hs hd
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hrc
    have zΔ : pos k z ∈ orderedSimplex k := (hRold ρ hρ).1.subset hz
    have e : Γ (pos k z) = φ0.symm (α (pos k z)) := (hRold ρ hρ).2 _ hz
    have hc : c0 = c := pieceZone' (c0, S0) (Or.inl rfl) _
      ⟨_, hα zΔ, e.symm⟩ hs hd
    refine ⟨hc, ?_⟩
    have ht := αsub _ zΔ
    rw [hφ0, hc] at ht
    rw [e, hφ0, hc, ← hφ, φ.right_inv ht]
  have G_fixed : ∀ y : Fin k → ℝ, y ∈ orderedSimplex k → G y = φ0.symm (α y) →
      G y ∈ φ.source → dist (φ (G y)) o ≤ r → c0 = c ∧ φ (G y) = α y := by
    intro y yΔ e hs hd
    have hc : c0 = c := pieceZone' (c0, S0) (Or.inl rfl) _ ⟨_, hα yΔ, e.symm⟩ hs hd
    refine ⟨hc, ?_⟩
    have ht := αsub _ yΔ
    rw [hφ0, hc] at ht
    rw [e, hφ0, hc, ← hφ, φ.right_inv ht]
  have αpos : Injective fun z : Fin k → ℤ => α (pos k z) := by
    intro a b h
    have h' := smul_right_injective (Fin k → ℝ) (inv_ne_zero m0'.ne') (hαi h)
    exact funext fun i => Int.cast_injective (α := ℝ) (congrFun h' i)
  have allNear : ∀ u ∈ U, ∀ ρ : Finset (Fin k → ℤ), ρ ⊆ Vert k → IsGridChain ρ → u ∈ ρ →
      ρ ∈ Near none := by
    intro u hu ρ hρ hc huρ
    refine (memNear none ρ).2 ⟨hρ, hc, fun z hz => ?_⟩
    obtain ⟨uΔ, uhat, -⟩ := memU u hu
    obtain ⟨hs, -, hd, -⟩ := hzone _ uΔ uhat
    have zΔ := (memVert _ z).1 (hρ hz)
    have h1 := htQ none _ uΔ _ zΔ ((dist_le_of_mem_gridSimplex m0 hc
      (subset_convexHull ℝ _ ⟨u, huρ, rfl⟩) hz).trans (by linarith))
    obtain ⟨h2, h3⟩ := hρm _ (memK9 _ hs (hd.le.trans (by linarith))) _ h1.le
    refine ⟨h2, ?_⟩
    change dist (φ (Γ (pos k u))) (φ (Γ (pos k z))) < θ at h3
    change dist (φ (Γ (pos k z))) o ≤ 3 / 5 * r
    have := dist_triangle (φ (Γ (pos k z))) (φ (Γ (pos k u))) o
    rw [dist_comm (φ (Γ (pos k z))) (φ (Γ (pos k u)))] at this
    linarith
  let Qf : (Fin k → ℤ) → E → ((Fin k → ℤ) → E) → ∀ j : Option ι, (Fin (Q j).dim → ℤ) → E :=
    fun _ _ Q' j => Option.rec (motive := fun j => (Fin (Q j).dim → ℤ) → E) Q'
      (fun i => Q0 (some i)) j
  let Qg : ((Fin k → ℤ) → E) → ∀ j : Option ι, (Fin (Q j).dim → ℤ) → E := Qf 0 0
  have key : ∀ Pd : Finset (Fin k → ℤ), Pd ⊆ U → ∃ (h : Motion 𝓘(ℝ, E) M)
      (L' : ∀ j : Option ι, (Fin (Q j).dim → ℝ) → M) (Q' : (Fin k → ℤ) → E) (pts' : Finset E),
      𝔐 h ∧ h.Fixes C ∧
      (∀ j, ContinuousOn (L' j) (orderedSimplex (Q j).dim) ∧
        MapsTo (L' j) (orderedSimplex (Q j).dim) (h.homeomorph '' V)) ∧
      (∀ p ∈ A, pieceImage p ⊆ h.homeomorph '' V) ∧
      IsGeneric id (exact : Set E) pts' ∧ pts ⊆ pts' ∧
      (∀ z ∉ Pd, Q' z = Q0 none z) ∧
      (∀ u ∈ Pd, Q' u ∈ pts' ∧ dist (Q' u) (φ (G (pos k u))) < θ ∧
        (Q' u ∈ exact → Q' u = α (pos k u) ∧ c0 = c) ∧
        ((∃ ρ ∈ Rnew, pos k u ∈ gridSimplex N ρ) → Q' u = α (pos k u))) ∧
      (∀ j, ∀ ρ ∈ Near j, ∀ y ∈ gridSimplex m ρ,
        L' j y = φ.symm (gridInterp (Qg Q' j) ((m : ℝ) • y))) ∧
      (∀ j, ∀ y ∈ orderedSimplex (Q j).dim, (∀ ρ ∈ Near j, y ∉ gridSimplex m ρ) →
        dist (L' j y) (Λ1 j y) ≤ (Pd.card : ℝ) * e1) ∧
      (∀ j, ∀ rc ∈ (Q j).fixed, EqOn (L' j) (Λ1 j) (gridSimplex rc.1 rc.2)) := by
    intro Pd
    induction Pd using Finset.induction with
    | empty =>
      intro _
      have img : (Motion.refl : Motion 𝓘(ℝ, E) M).homeomorph '' V = V := Motion.image_refl V
      refine ⟨Motion.refl, Λ1, Q0 none, pts, h𝔐.refl, Motion.fixes_refl C,
        fun j => ⟨Λ1cont j, by rw [img]; exact Λ1V j⟩, fun p hp => by rw [img]; exact hAV p hp,
        gen0, Subset.rfl, fun _ _ => rfl, fun u hu => by simp at hu, fun j ρ hρ y hy => ?_,
        fun j y _ _ => by simp, fun _ _ _ => eqOn_refl _ _⟩
      have e : Qg (Q0 none) j = Q0 j := by cases j <;> rfl
      rw [e]
      exact (n1' j ρ hρ y hy).2.2
    | insert u Pd huP ih =>
      intro hsubU
      have huU : u ∈ U := hsubU (Finset.mem_insert_self _ _)
      obtain ⟨h, L', Q', pts', h𝔪, hfix, hL, hAim, gen, ptsub, hQout, hQin, hnear, hdrift,
        hrec⟩ := ih fun x hx => hsubU (Finset.mem_insert_of_mem hx)
      obtain ⟨uΔ, uhat, unfix⟩ := memU u huU
      have uVert : u ∈ Vert k := (memVert _ u).2 uΔ
      obtain ⟨Γs, Gs, Γd, Gd⟩ := hzone _ uΔ uhat
      obtain ⟨uchord, uC⟩ := hchord _ uΔ uhat (notold u unfix)
      have unear : near none u := ⟨uΔ, Γs, show dist (φ (Γ (pos k u))) o ≤ 9 / 10 * r by
        linarith⟩
      set p := Q' u with hp
      have pQ : p = Q0 none u := hQout u huP
      have pex : p ∉ exact := pQ ▸ q5 none u unear unfix
      have ppts : p ∈ pts' := by
        rw [pQ]
        exact ptsub (q3 none u unear)
      obtain ⟨p', p'd, p'case⟩ : ∃ p' : E, dist p' (φ (G (pos k u))) < θ ∧
          ((p' = α (pos k u) ∧ c0 = c ∧ p' ∈ exact ∧
              ∃ ρ ∈ Rnew, pos k u ∈ gridSimplex N ρ) ∨
            ((∀ A0 : Finset E, A0 ⊆ pts' → affineSpan ℝ (id '' (A0 : Set E)) ≠ ⊤ →
              p' ∉ affineSpan ℝ (id '' (A0 : Set E))) ∧ p' ∉ pts' ∧
              ¬ ∃ ρ ∈ Rnew, pos k u ∈ gridSimplex N ρ)) := by
        by_cases hnew : ∃ ρ ∈ Rnew, pos k u ∈ gridSimplex N ρ
        · obtain ⟨ρ, hρ, hu⟩ := hnew
          obtain ⟨hc, he⟩ := G_fixed _ uΔ ((hRnew ρ hρ).2 _ hu) Gs (by linarith)
          refine ⟨α (pos k u), ?_, Or.inl ⟨rfl, hc, q4 u uVert, ρ, hρ, hu⟩⟩
          rw [he, dist_self]
          exact θ0
        · obtain ⟨q, hq, hqa⟩ := exists_avoid_affine id pts' (φ (G (pos k u))) θ0
          refine ⟨q, hq, Or.inr ⟨hqa, fun hmem => ?_, hnew⟩⟩
          refine hqa {q} (by simpa using hmem) (nontop q) ?_
          rw [Finset.coe_singleton, image_singleton, AffineSubspace.mem_affineSpan_singleton]
          rfl
      have p'p : p' ≠ p := by
        intro e
        rcases p'case with ⟨-, -, h1, -⟩ | ⟨-, h1, -⟩
        · exact pex (e ▸ h1)
        · exact h1 (e ▸ ppts)
      set pts'' := insert p' pts' with hpts''
      have gen'' : IsGeneric id (exact : Set E) pts'' := by
        rcases p'case with ⟨-, -, h1, -⟩ | ⟨h1, h2, -⟩
        · rwa [hpts'', Finset.insert_eq_of_mem (ptsub (exact_pts h1))]
        · have h3 := gen.insert h2 h1
          have e : update (id : E → E) p' p' = id := update_eq_self p' (id : E → E)
          rwa [e] at h3
      set Star := (Near none).filter fun ρ => u ∈ ρ with hStar
      let B : Finset (Fin k → ℤ) → Finset E := fun ρ => insert p' (ρ.image Q')
      set Tset : Finset (Finset E) :=
        (Finset.univ.sigma Near).image (fun jρ => jρ.2.image (Qg Q' jρ.1)) ∪
          (A.filter fun q => q.1 = c).image Prod.snd with hTset
      have Qgn : Qg Q' none = Q' := rfl
      have Qgs : ∀ i, Qg Q' (some i) = Q0 (some i) := fun _ => rfl
      have Qpts : ∀ j, ∀ ρ ∈ Near j, ∀ z ∈ ρ, Qg Q' j z ∈ pts' := by
        rintro (_ | i) ρ hρ z hz
        · rw [Qgn]
          by_cases hzP : z ∈ Pd
          · exact (hQin z hzP).1
          · rw [hQout z hzP]
            exact ptsub (q3 none z (nearV _ ρ hρ z hz))
        · exact ptsub (q3 _ z (nearV _ ρ hρ z hz))
      have Uzone : ∀ z ∈ Pd, G (pos k z) ∈ φ.source ∧ dist (φ (G (pos k z))) o < r / 4 := by
        intro z hz
        obtain ⟨zΔ, zhat, -⟩ := memU z (hsubU (Finset.mem_insert_of_mem hz))
        exact ⟨(hzone _ zΔ zhat).2.1, (hzone _ zΔ zhat).2.2.2⟩
      have Qball : ∀ j, ∀ ρ ∈ Near j, ∀ z ∈ ρ, dist (Qg Q' j z) o ≤ 13 / 20 * r := by
        have base : ∀ j, ∀ ρ ∈ Near j, ∀ z ∈ ρ, dist (Q0 j z) o ≤ 13 / 20 * r := by
          intro j ρ hρ z hz
          have h1 := (((memNear j ρ).1 hρ).2.2 z hz).2
          have h2 := q1 j z
          have := dist_triangle (Q0 j z) (φ ((Q j).map (pos _ z))) o
          linarith
        rintro (_ | i) ρ hρ z hz
        · rw [Qgn]
          by_cases hzP : z ∈ Pd
          · have h1 := (hQin z hzP).2.1
            have h2 := (Uzone z hzP).2
            have := dist_triangle (Q' z) (φ (G (pos k z))) o
            linarith
          · rw [hQout z hzP]
            exact base none ρ hρ z hz
        · exact base _ ρ hρ z hz
      have Starmem : ∀ ρ ∈ Star, ρ ∈ Near none ∧ u ∈ ρ := fun ρ hρ => Finset.mem_filter.1 hρ
      set g := φ (Γ (pos k u)) with hg
      have Bg : ∀ ρ ∈ Star, ∀ b ∈ B ρ, dist b g ≤ s + 2 * θ ∧ dist b o ≤ 3 / 10 * r := by
        intro ρ hρ b hb
        obtain ⟨hρN, huρ⟩ := Starmem ρ hρ
        have gG : dist (φ (G (pos k u))) g < s := by rw [dist_comm]; exact uchord
        rcases Finset.mem_insert.1 hb with rfl | hb
        · have t1 := dist_triangle b (φ (G (pos k u))) g
          have t2 := dist_triangle b (φ (G (pos k u))) o
          exact ⟨by linarith, by linarith⟩
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
        have hmz := nearMesh none ρ hρN
        have dzu : dist (pos k u) (pos k z) ≤ 2 * (m : ℝ)⁻¹ :=
          (dist_le_of_mem_gridSimplex m0 hmz.1 (subset_convexHull ℝ _ ⟨u, huρ, rfl⟩) hz).trans
            (by linarith)
        have zΔ : pos k z ∈ orderedSimplex k := hmz.2 z hz
        by_cases hzP : z ∈ Pd
        · have h1 := htG _ uΔ _ zΔ dzu
          obtain ⟨-, h3⟩ := hρm _ (memK9 _ Gs (by linarith)) _ h1.le
          rw [dist_comm] at h3
          have h4 := (hQin z hzP).2.1
          have t1 := dist_triangle (Q' z) (φ (G (pos k z))) (φ (G (pos k u)))
          have t2 := dist_triangle (Q' z) (φ (G (pos k u))) g
          have t3 := dist_triangle (Q' z) (φ (G (pos k u))) o
          exact ⟨by linarith, by linarith⟩
        · have h1 := htQ none _ uΔ _ zΔ dzu
          obtain ⟨-, h3⟩ := hρm _ (memK9 _ Γs (by linarith)) _ h1.le
          change dist g (φ (Γ (pos k z))) < θ at h3
          rw [dist_comm] at h3
          rw [hQout z hzP]
          have h4 : dist (Q0 none z) (φ (Γ (pos k z))) < θ := q1 none z
          have t1 := dist_triangle (Q0 none z) (φ (Γ (pos k z))) g
          have t2 := dist_triangle (Q0 none z) g o
          exact ⟨by linarith, by linarith⟩
      have Bpts : ∀ ρ ∈ Star, B ρ ⊆ pts'' := by
        intro ρ hρ b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact Finset.mem_insert_self _ _
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
        exact Finset.mem_insert_of_mem (Qpts none ρ (Starmem ρ hρ).1 z hz)
      have Bcard : ∀ ρ ∈ Star, (B ρ).card ≤ k + 2 := by
        intro ρ hρ
        have h1 := ((memNear none ρ).1 (Starmem ρ hρ).1).2.1.card_le
        change ρ.card ≤ k + 1 at h1
        exact (Finset.card_insert_le _ _).trans (by
          have := Finset.card_image_le (s := ρ) (f := Q')
          omega)
      have frontex : ∀ ρ ∈ Near none, ∀ z ∈ ρ, Q' z ∈ exact → c0 = c ∧ Q' z = α (pos k z) := by
        intro ρ hρ z hz hx
        by_cases hzP : z ∈ Pd
        · exact ((hQin z hzP).2.2.1 hx).symm
        rw [hQout z hzP] at hx ⊢
        have hn := nearV none ρ hρ z hz
        have hf : fixedV none z := by
          by_contra hf
          exact q5 none z hn hf hx
        obtain ⟨hc, he⟩ := front_fixed z hf hn.2.1 (hn.2.2.trans (by linarith))
        exact ⟨hc, (q2 none z hf).trans he⟩
      have Bex : ∀ ρ ∈ Star, ∀ b ∈ B ρ, b ∈ exact → c0 = c ∧ ∃ z ∈ ρ, b = α (pos k z) := by
        intro ρ hρ b hb hx
        rcases Finset.mem_insert.1 hb with rfl | hb
        · rcases p'case with ⟨h1, h2, -, -⟩ | ⟨-, h2, -⟩
          · exact ⟨h2, u, (Starmem ρ hρ).2, h1⟩
          · exact absurd (ptsub (exact_pts hx)) h2
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
        obtain ⟨hc, he⟩ := frontex ρ (Starmem ρ hρ).1 z hz hx
        exact ⟨hc, z, hz, he⟩
      have αconv : ∀ S : Finset (Fin k → ℤ),
          convexHull ℝ ((fun z => α (pos k z)) '' (S : Set (Fin k → ℤ))) =
            α '' gridSimplex m S := by
        intro S
        rw [gridSimplex, α.image_convexHull, image_image]
      have Bind : ∀ ρ ∈ Star, AffineIndependent ℝ (fun b : B ρ => (b : E)) := by
        intro ρ hρ
        refine gen''.affineIndependent (Bpts ρ hρ) ((Bcard ρ hρ).trans (by omega)) ?_
        set SB := ρ.filter fun z => α (pos k z) ∈ B ρ with hSB
        have hch : IsGridChain SB :=
          (((memNear none ρ).1 (Starmem ρ hρ).1).2.1).mono (Finset.filter_subset _ _)
        have ai : AffineIndependent ℝ fun z : SB => α (pos k z) := by
          have h1 := affineIndependent_gridPoint hch
          set β : (Fin k → ℝ) →ᵃ[ℝ] E := α.comp ((m : ℝ)⁻¹ • LinearMap.id :
            (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)).toAffineMap with hβ
          have βi : Injective β := hαi.comp (smul_right_injective _ (inv_ne_zero m0'.ne'))
          exact h1.map' β βi
        refine ai.range.mono fun b hb => ?_
        obtain ⟨hbB, hbx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
        obtain ⟨-, z, hz, rfl⟩ := Bex ρ hρ b hbB hbx
        exact ⟨⟨z, Finset.mem_filter.2 ⟨hz, hbB⟩⟩, rfl⟩
      have p'T : ∀ j, ∀ ρ ∈ Near j, p' ∉ ρ.image (Qg Q' j) := by
        intro j ρ hρ hmem
        obtain ⟨z, hz, he⟩ := Finset.mem_image.1 hmem
        rcases p'case with ⟨h1, hc, h2, -⟩ | ⟨-, h2, -⟩
        swap
        · exact h2 (he ▸ Qpts j ρ hρ z hz)
        have hex : Qg Q' j z ∈ exact := he ▸ h2
        rcases j with _ | i
        · rw [Qgn] at he hex
          have h3 := (frontex ρ hρ z hz hex).2
          have : z = u := αpos (show α (pos k z) = α (pos k u) by rw [← h3, he, h1])
          subst this
          rw [hQout z huP] at hex
          exact q5 none z unear unfix hex
        · rw [Qgs] at he hex
          have hn := nearV _ ρ hρ z hz
          have hf : fixedV (some i) z := by
            by_contra hf
            exact q5 _ z hn hf hex
          obtain ⟨rc, hrc, hzr⟩ := hf
          have hrecA : IsFixedOn (A : Set (M × Finset E)) (P i).map rc := (hP i).2.2.2 rc hrc
          obtain ⟨h1r, h2r, q, hqA, a, ha, heq⟩ := hrecA
          have hw : gridInterp a ((rc.1 : ℝ) • pos _ z) ∈ convexHull ℝ (q.2 : Set E) := by
            have h := gridInterp_mem_convexHull a _ rc.2
              (gridSupport_subset_of_mem_gridSimplex h1r h2r.1 hzr)
            exact convexHull_min (image_subset_iff.2 ha) (convex_convexHull ℝ _) h
          have hqc : q.1 = c := pieceZone' q (Or.inr hqA) _ ⟨_, hw, (heq _ hzr).symm⟩ hn.2.1
            (hn.2.2.trans (by linarith))
          have hqt : gridInterp a ((rc.1 : ℝ) • pos _ z) ∈ φ.target := by
            have := (hA q hqA).1 hw
            rwa [hqc] at this
          have hval : Q0 (some i) z = gridInterp a ((rc.1 : ℝ) • pos _ z) := by
            rw [q2 _ z ⟨rc, hrc, hzr⟩]
            change φ ((P i).map (pos _ z)) = _
            rw [heq _ hzr, hqc, ← hφ, φ.right_inv hqt]
          have h4 : α (pos k u) ∈ convexHull ℝ (q.2 : Set E) := by
            rw [← h1, ← he, hval]
            exact hw
          have h5 := hZ q hqA (hqc.trans hc.symm) _ uΔ h4
          have := hfar _ uΔ uhat (notold u unfix) _ h5
          rw [dist_self] at this
          linarith
      have p'A : ∀ q ∈ A, q.1 = c → p' ∉ q.2 := by
        intro q hq hqc hmem
        rcases p'case with ⟨h1, hc, -, -⟩ | ⟨-, h2, -⟩
        swap
        · exact h2 (ptsub (exact_pts (q4' q hq hqc _ hmem)))
        have h4 : α (pos k u) ∈ convexHull ℝ (q.2 : Set E) := h1 ▸ subset_convexHull ℝ _ hmem
        have h5 := hZ q hq (hqc.trans hc.symm) _ uΔ h4
        have := hfar _ uΔ uhat (notold u unfix) _ h5
        rw [dist_self] at this
        linarith
      have p'Q : ∀ ρ ∈ Star, p' ∉ ρ.image Q' := fun ρ hρ => p'T none ρ (Starmem ρ hρ).1
      have Tmem : ∀ T ∈ Tset, (∃ j, ∃ ρ ∈ Near j, T = ρ.image (Qg Q' j)) ∨
          ∃ q ∈ A, q.1 = c ∧ T = q.2 := by
        intro T hT
        rcases Finset.mem_union.1 hT with hT | hT
        · obtain ⟨⟨j, ρ⟩, h1, rfl⟩ := Finset.mem_image.1 hT
          exact Or.inl ⟨j, ρ, (Finset.mem_sigma.1 h1).2, rfl⟩
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hT
          obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
          exact Or.inr ⟨q, hq1, hq2, rfl⟩
      have Tpts : ∀ T ∈ Tset, T ⊆ pts'' := by
        intro T hT e he
        refine Finset.mem_insert_of_mem ?_
        rcases Tmem T hT with ⟨j, ρ, hρ, rfl⟩ | ⟨q, hq, hqc, rfl⟩
        · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
          exact Qpts j ρ hρ z hz
        · exact ptsub (exact_pts (q4' q hq hqc e he))
      have Tcard : ∀ T ∈ Tset, T.card + 2 ≤ finrank ℝ E := by
        intro T hT
        rcases Tmem T hT with ⟨j, ρ, hρ, rfl⟩ | ⟨q, hq, hqc, rfl⟩
        · have h1 := ((memNear j ρ).1 hρ).2.1.card_le
          have h2 := Finset.card_image_le (s := ρ) (f := Qg Q' j)
          have := Qdim j
          omega
        · exact (hA q hq).2
      have GP : ∀ ρ ∈ Star, ∀ T ∈ Tset,
          affineSpan ℝ (id '' ((B ρ ∪ T : Finset E) : Set E)) ≠ ⊤ →
          convexHull ℝ (B ρ : Set E) ∩ convexHull ℝ (T : Set E) ⊆
            convexHull ℝ ((B ρ ∩ T : Finset E) : Set E) := by
        intro ρ hρ T hT htop
        have hX : convexHull ℝ (id '' ((B ρ).filter (· ∈ (exact : Set E)) : Set E)) ∩
            convexHull ℝ (id '' (T.filter (· ∈ (exact : Set E)) : Set E)) ⊆
            convexHull ℝ (id '' ((B ρ ∩ T : Finset E) : Set E)) := by
          simp only [image_id]
          rintro x ⟨x1, x2⟩
          obtain ⟨hρN, huρ⟩ := Starmem ρ hρ
          have hρc := ((memNear none ρ).1 hρN).2.1
          set SB := ρ.filter fun z => α (pos k z) ∈ B ρ with hSB
          have sub1 : (((B ρ).filter (· ∈ (exact : Set E)) : Finset E) : Set E) ⊆
              (fun z => α (pos k z)) '' (SB : Set (Fin k → ℤ)) := by
            intro b hb
            obtain ⟨hbB, hbx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
            obtain ⟨-, z, hz, rfl⟩ := Bex ρ hρ b hbB hbx
            exact ⟨z, Finset.mem_filter.2 ⟨hz, hbB⟩, rfl⟩
          have x1' := convexHull_mono sub1 x1
          have c0c : c0 = c := by
            have ne : ((B ρ).filter (· ∈ (exact : Set E))).Nonempty := by
              refine Finset.nonempty_of_ne_empty fun h => ?_
              rw [h] at x1
              simp at x1
            obtain ⟨b, hb⟩ := ne
            obtain ⟨hbB, hbx⟩ := Finset.mem_filter.1 hb
            exact (Bex ρ hρ b hbB hbx).1
          have SBch : IsGridChain SB := hρc.mono (Finset.filter_subset _ _)
          rw [αconv] at x1'
          rcases Tmem T hT with ⟨j, ρ2, hρ2, rfl⟩ | ⟨q, hq, hqc, rfl⟩
          swap
          · obtain ⟨y, hy, rfl⟩ := x1'
            have yρ : y ∈ gridSimplex m ρ :=
              gridSimplex_mono (Finset.filter_subset _ _) hy
            have yΔ := (nearMesh none ρ hρN).subset yρ
            have yfar : ∀ z ∈ Zs, κ / 2 ≤ dist y z := by
              intro z hz
              have h1 := hfar _ uΔ uhat (notold u unfix) z hz
              have h2 : dist y (pos k u) ≤ (m : ℝ)⁻¹ :=
                dist_le_of_mem_gridSimplex m0 hρc yρ huρ
              have := dist_triangle (pos k u) y z
              rw [dist_comm (pos k u) y] at this
              linarith
            have x3 : α y ∈ convexHull ℝ (q.2 : Set E) :=
              convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) x2
            have := hγ y yΔ yfar q hq (hqc.trans c0c.symm) _ x3
            rw [dist_self] at this
            linarith
          rcases j with _ | i
          · have hρ2c := ((memNear none ρ2).1 hρ2).2.1
            set ST := ρ2.filter fun z => α (pos k z) ∈ ρ2.image (Qg Q' none) with hST
            have sub2 : (((ρ2.image (Qg Q' none)).filter (· ∈ (exact : Set E)) : Finset E) : Set E)
                ⊆ (fun z => α (pos k z)) '' (ST : Set (Fin k → ℤ)) := by
              intro b hb
              obtain ⟨hbB, hbx⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hbB
              have e := (frontex ρ2 hρ2 z hz hbx).2
              refine ⟨z, Finset.mem_filter.2 ⟨hz, Finset.mem_image.2 ⟨z, hz, e⟩⟩, e.symm⟩
            have x2' := convexHull_mono sub2 x2
            rw [αconv] at x2'
            have STch : IsGridChain ST := hρ2c.mono (Finset.filter_subset _ _)
            obtain ⟨y1, hy1, rfl⟩ := x1'
            obtain ⟨y2, hy2, e⟩ := x2'
            rw [hαi e] at hy2
            have h3 := gridSimplex_inter_subset m0 SBch STch ⟨hy1, hy2⟩
            have h4 : α y1 ∈ α '' gridSimplex m (SB ∩ ST) := ⟨y1, h3, rfl⟩
            rw [← αconv] at h4
            refine convexHull_mono ?_ h4
            rintro _ ⟨z, hz, rfl⟩
            obtain ⟨z1, z2⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hz)
            exact Finset.mem_coe.2 (Finset.mem_inter.2
              ⟨(Finset.mem_filter.1 z1).2, (Finset.mem_filter.1 z2).2⟩)
          · obtain ⟨y, hy, rfl⟩ := x1'
            have yρ : y ∈ gridSimplex m ρ :=
              gridSimplex_mono (Finset.filter_subset _ _) hy
            have yΔ := (nearMesh none ρ hρN).subset yρ
            have yfar : ∀ z ∈ Zs, κ / 2 ≤ dist y z := by
              intro z hz
              have h1 := hfar _ uΔ uhat (notold u unfix) z hz
              have h2 : dist y (pos k u) ≤ (m : ℝ)⁻¹ :=
                dist_le_of_mem_gridSimplex m0 hρc yρ huρ
              have := dist_triangle (pos k u) y z
              rw [dist_comm (pos k u) y] at this
              linarith
            have ne : ((ρ2.image (Qg Q' (some i))).filter (· ∈ (exact : Set E))).Nonempty := by
              refine Finset.nonempty_of_ne_empty fun h => ?_
              rw [h] at x2
              simp at x2
            obtain ⟨b, hb⟩ := ne
            obtain ⟨hbB, hbx⟩ := Finset.mem_filter.1 hb
            obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.1 hbB
            rw [Qgs] at hbx
            have hn := nearV _ ρ2 hρ2 z0 hz0
            have hf : fixedV (some i) z0 := by
              by_contra hf
              exact q5 _ z0 hn hf hbx
            obtain ⟨rc, hrc, hzr⟩ := hf
            have hrecA : IsFixedOn (A : Set (M × Finset E)) (P i).map rc := (hP i).2.2.2 rc hrc
            obtain ⟨h1r, h2r, q, hqA, a, ha, heq⟩ := hrecA
            have hw : gridInterp a ((rc.1 : ℝ) • pos _ z0) ∈ convexHull ℝ (q.2 : Set E) := by
              have h := gridInterp_mem_convexHull a _ rc.2
                (gridSupport_subset_of_mem_gridSimplex h1r h2r.1 hzr)
              exact convexHull_min (image_subset_iff.2 ha) (convex_convexHull ℝ _) h
            have hqc : q.1 = c := pieceZone' q (Or.inr hqA) _ ⟨_, hw, (heq _ hzr).symm⟩ hn.2.1
              (hn.2.2.trans (by linarith))
            have hqt : gridInterp a ((rc.1 : ℝ) • pos _ z0) ∈ φ.target := by
              have := (hA q hqA).1 hw
              rwa [hqc] at this
            have hval : Q0 (some i) z0 = gridInterp a ((rc.1 : ℝ) • pos _ z0) := by
              rw [q2 _ z0 ⟨rc, hrc, hzr⟩]
              change φ ((P i).map (pos _ z0)) = _
              rw [heq _ hzr, hqc, ← hφ, φ.right_inv hqt]
            have diam : α y ∈ closedBall (Q0 (some i) z0) (4 * θ) := by
              refine convexHull_min ?_ (convex_closedBall _ _)
                (convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _)) x2)
              intro b hb
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
              rw [Qgs, mem_closedBall]
              have hmz := nearMesh _ ρ2 hρ2
              have h1 := htQ (some i) _ (hmz.2 z0 hz0) _ (hmz.2 z hz)
                ((dist_le_of_mem_gridSimplex m0 hmz.1 (subset_convexHull ℝ _ ⟨z0, hz0, rfl⟩)
                  hz).trans (by linarith))
              obtain ⟨-, h3⟩ := hρm _ (memK9 _ hn.2.1 hn.2.2) _ h1.le
              rw [dist_comm] at h3
              have h4 := q1 (some i) z
              have h5 := q1 (some i) z0
              rw [dist_comm] at h5
              have t1 := dist_triangle4 (Q0 (some i) z) (φ ((Q (some i)).map (pos _ z)))
                (φ ((Q (some i)).map (pos _ z0))) (Q0 (some i) z0)
              linarith
            have := hγ y yΔ yfar q hqA (hqc.trans c0c.symm) _ (hval ▸ hw)
            rw [mem_closedBall] at diam
            linarith
        have := gen''.convexHull_inter_subset (Bpts ρ hρ) (Tpts T hT) htop (by
          exact hX)
        simpa only [image_id] using this
      set w := p' - p with hw
      have w0 : w ≠ 0 := sub_ne_zero.2 p'p
      have shadow : ∀ ρ ∈ Star, ∀ T ∈ Tset, ∃ (K : Set E) (𝒮 : Finset (Finset E)),
          IsCompact K ∧ K ⊆ convexHull ℝ (B ρ : Set E) ∧
          (∀ x ∈ K, ∀ θ' : ℝ, x + θ' • w ∈ convexHull ℝ (B ρ : Set E) → x + θ' • w ∈ K) ∧
          (∀ S ∈ 𝒮, S.card ≤ k ∧ convexHull ℝ (S : Set E) ⊆ ball o (7 / 20 * r)) ∧
          (K ⊆ ⋃ S ∈ 𝒮, convexHull ℝ (S : Set E)) ∧
          (affineSpan ℝ (id '' ((B ρ ∪ T : Finset E) : Set E)) = ⊤ →
            convexHull ℝ (B ρ : Set E) ∩ convexHull ℝ (T : Set E) ⊆ K) := by
        intro ρ hρ T hT
        by_cases h : affineSpan ℝ (id '' ((B ρ ∪ T : Finset E) : Set E)) = ⊤ ∧
            ∃ a, a ∈ affineSpan ℝ (B ρ : Set E) ∧ a ∈ affineSpan ℝ (T : Set E)
        swap
        · refine ⟨∅, ∅, isCompact_empty, empty_subset _, fun x hx => hx.elim,
            fun S hS => by simp at hS, empty_subset _, fun htop x hx => ?_⟩
          exact absurd ⟨htop, x, convexHull_subset_affineSpan _ hx.1,
            convexHull_subset_affineSpan _ hx.2⟩ h
        obtain ⟨htop, a, haB, haT⟩ := h
        set D := (affineSpan ℝ (B ρ : Set E) ⊓ affineSpan ℝ (T : Set E)).direction with hD
        set W' := D ⊔ Submodule.span ℝ {w} with hW'
        set K := convexHull ℝ (B ρ : Set E) ∩ {x | x - a ∈ W'} with hK
        have Kc : IsCompact K :=
          ((B ρ).finite_toSet.isCompact_convexHull ℝ).inter_right
            (W'.closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
        have dimD : finrank ℝ D + 2 ≤ k := by
          have v1 : ∀ S : Finset E, S.Nonempty →
              finrank ℝ (vectorSpan ℝ (S : Set E)) + 1 ≤ S.card := by
            intro S hS
            have h := finrank_vectorSpan_image_finset_le ℝ (id : E → E) S
              (n := S.card - 1) (by have := hS.card_pos; omega)
            rw [Finset.image_id] at h
            have := hS.card_pos
            omega
          have Bne : (B ρ).Nonempty := Finset.insert_nonempty _ _
          have Tne : T.Nonempty := by
            refine Finset.nonempty_of_ne_empty fun h => ?_
            rw [h, Finset.coe_empty, AffineSubspace.span_empty] at haT
            exact (AffineSubspace.notMem_bot ℝ E a) haT
          have h := finrank_direction_inf_le (v1 _ Bne) (v1 _ Tne)
            (by rwa [image_id, Finset.coe_union] at htop) haB haT
          rw [← hD] at h
          have := Bcard ρ hρ
          have := Tcard T hT
          omega
        have dimW : finrank ℝ W' + 1 ≤ k := by
          have h1 := Submodule.finrank_add_le_finrank_add_finrank D (Submodule.span ℝ {w})
          rw [finrank_span_singleton w0, ← hW'] at h1
          omega
        have KO : K ⊆ ball o (7 / 20 * r) := fun x hx => by
          have h := convexHull_min (s := (B ρ : Set E)) (t := closedBall o (3 / 10 * r))
            (fun b hb => mem_closedBall.2 (Bg ρ hρ b hb).2) (convex_closedBall _ _) hx.1
          exact mem_ball.2 ((mem_closedBall.1 h).trans_lt (by linarith))
        obtain ⟨𝒮, h𝒮, hcov⟩ := exists_simplices_cover_flat Kc isOpen_ball KO a W'
          fun x hx => hx.2
        refine ⟨K, 𝒮, Kc, inter_subset_left, fun x hx θ' hmem => ⟨hmem, ?_⟩,
          fun S hS => ⟨(h𝒮 S hS).1.trans dimW, (h𝒮 S hS).2⟩, hcov, fun _ x hx => ⟨hx.1, ?_⟩⟩
        · have e : x + θ' • w - a = (x - a) + θ' • w := by abel
          change x + θ' • w - a ∈ W'
          rw [e]
          exact add_mem hx.2 (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)))
        · have hx1 : x ∈ affineSpan ℝ (B ρ : Set E) ⊓ affineSpan ℝ (T : Set E) :=
            ⟨convexHull_subset_affineSpan _ hx.1, convexHull_subset_affineSpan _ hx.2⟩
          have ha1 : a ∈ affineSpan ℝ (B ρ : Set E) ⊓ affineSpan ℝ (T : Set E) := ⟨haB, haT⟩
          exact Submodule.mem_sup_left (AffineSubspace.vsub_mem_direction hx1 ha1)
      choose! Ksh 𝒮 Kc KB Kline 𝒮card Kcov Kmeet using shadow
      set N' : Finset (M × Finset E) :=
        (Star ×ˢ Tset).biUnion fun ρT => (𝒮 ρT.1 ρT.2).image (Prod.mk c) with hN'
      set nearP : Finset (M × Finset E) :=
        (Finset.univ.sigma Near).image fun jρ => (c, jρ.2.image (Qg Q' jρ.1)) with hnearP
      set oldP : Finset (M × Finset E) :=
        Rold.image fun ρ => (c0, ρ.image fun z => α ((N : ℝ)⁻¹ • gridPoint z)) with holdP
      set Arec := A ∪ nearP ∪ oldP with hArec
      set V1 := h.homeomorph '' V with hV1
      have memN' : ∀ q ∈ N', q.1 = c ∧ q.2.card ≤ k ∧
          convexHull ℝ (q.2 : Set E) ⊆ ball o (7 / 20 * r) := by
        intro q hq
        obtain ⟨⟨ρ, T⟩, h1, h2⟩ := Finset.mem_biUnion.1 hq
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 h2
        obtain ⟨hρ, hT⟩ := Finset.mem_product.1 h1
        exact ⟨rfl, 𝒮card ρ hρ T hT S hS⟩
      have nearConv : ∀ j, ∀ ρ ∈ Near j,
          convexHull ℝ ((ρ.image (Qg Q' j) : Finset E) : Set E) ⊆ closedBall o (13 / 20 * r) := by
        intro j ρ hρ
        refine convexHull_min (fun b hb => ?_) (convex_closedBall _ _)
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        exact mem_closedBall.2 (Qball j ρ hρ z hz)
      have sub65 : closedBall o (13 / 20 * r) ⊆ φ.target :=
        (closedBall_subset_closedBall (by linarith)).trans hsub
      have nearImg : ∀ j, ∀ ρ ∈ Near j,
          pieceImage (c, ρ.image (Qg Q' j)) = L' j '' gridSimplex m ρ := by
        intro j ρ hρ
        unfold pieceImage
        rw [Finset.coe_image, ← gridInterp_image_gridSimplex m0
          (((memNear j ρ).1 hρ).2.1) (Qg Q' j), image_image]
        exact image_congr fun y hy => (hnear j ρ hρ y hy).symm
      have oldImg : ∀ ρ ∈ Rold,
          pieceImage (c0, ρ.image fun z => α ((N : ℝ)⁻¹ • gridPoint z)) =
            Γ '' gridSimplex N ρ := by
        intro ρ hρ
        unfold pieceImage
        have e : convexHull ℝ ((ρ.image fun z => α ((N : ℝ)⁻¹ • gridPoint z) : Finset E) : Set E) =
            α '' gridSimplex N ρ := by
          rw [gridSimplex, α.image_convexHull, image_image, Finset.coe_image]
        rw [e, image_image]
        exact image_congr fun y hy => ((hRold ρ hρ).2 y hy).symm
      have oldSub : ∀ ρ ∈ Rold,
          pieceImage (c0, ρ.image fun z => α ((N : ℝ)⁻¹ • gridPoint z)) ⊆
            pieceImage (c0, S0) := by
        intro ρ hρ
        unfold pieceImage
        refine image_mono (convexHull_min (fun b hb => ?_) (convex_convexHull ℝ _))
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        exact hα ((hRold ρ hρ).1.2 z hz)
      have Ldom : ∀ ρ ∈ Rold, gridSimplex N ρ ⊆ orderedSimplex k := fun ρ hρ =>
        (hRold ρ hρ).1.subset
      have L'old : ∀ ρ ∈ Rold, EqOn (L' none) Γ (gridSimplex N ρ) := by
        intro ρ hρ y hy
        have hrc : (N, ρ) ∈ (Q none).fixed := Finset.mem_image_of_mem _ hρ
        exact (hrec none _ hrc hy).trans (Λ1rec none _ hrc hy)
      have ArecV : ∀ q ∈ Arec, pieceImage q ⊆ V1 := by
        intro q hq
        rcases Finset.mem_union.1 hq with hq | hq
        rcases Finset.mem_union.1 hq with hq | hq
        · exact hAim q hq
        · obtain ⟨⟨j, ρ⟩, h1, rfl⟩ := Finset.mem_image.1 hq
          have hρ := (Finset.mem_sigma.1 h1).2
          rw [nearImg j ρ hρ]
          exact ((hL j).2.mono_left (nearMesh j ρ hρ).subset).image_subset
        · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hq
          rw [oldImg ρ hρ, ← (L'old ρ hρ).image_eq]
          exact ((hL none).2.mono_left (Ldom ρ hρ)).image_subset
      have ArecValid : ∀ q, q ∈ Arec ∨ q ∈ N' → PieceValid q := by
        rintro q (hq | hq)
        swap
        · obtain ⟨h1, h2, h3⟩ := memN' q hq
          refine ⟨?_, by omega⟩
          rw [h1]
          exact h3.trans (ball_subset_closedBall.trans
            ((closedBall_subset_closedBall (by linarith)).trans hsub))
        rcases Finset.mem_union.1 hq with hq | hq
        rcases Finset.mem_union.1 hq with hq | hq
        · exact hA q hq
        · obtain ⟨⟨j, ρ⟩, h1, rfl⟩ := Finset.mem_image.1 hq
          have hρ := (Finset.mem_sigma.1 h1).2
          refine ⟨(nearConv j ρ hρ).trans sub65, ?_⟩
          exact Tcard _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨j, ρ⟩, h1, rfl⟩))
        · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hq
          refine ⟨(convexHull_min (fun b hb => ?_) (convex_convexHull ℝ _)).trans h0.1, ?_⟩
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
            exact hα ((hRold ρ hρ).1.2 z hz)
          · have h1 : ρ.card ≤ k + 1 := (hRold ρ hρ).1.1.card_le
            exact (Nat.add_le_add_right (Finset.card_image_le.trans h1) 2).trans (by omega)
      have compat : PiecesCompatible ((Arec : Set (M × Finset E)) ∪ N') := by
        have inzone : ∀ q, q ∈ nearP ∨ q ∈ N' →
            q.1 = c ∧ pieceImage q ⊆ φ.symm '' closedBall o r := by
          rintro q (hq | hq)
          · obtain ⟨⟨j, ρ⟩, h1, rfl⟩ := Finset.mem_image.1 hq
            have hρ := (Finset.mem_sigma.1 h1).2
            exact ⟨rfl, image_mono ((nearConv j ρ hρ).trans
              (closedBall_subset_closedBall (by linarith)))⟩
          · obtain ⟨h1, -, h3⟩ := memN' q hq
            refine ⟨h1, ?_⟩
            unfold pieceImage
            rw [h1]
            exact image_mono (h3.trans (ball_subset_closedBall.trans
              (closedBall_subset_closedBall (by linarith))))
        have cls : ∀ q ∈ (Arec : Set (M × Finset E)) ∪ N', q ∈ (A : Set (M × Finset E)) ∨
            (q.1 = c ∧ pieceImage q ⊆ φ.symm '' closedBall o r) ∨
            (q.1 = c0 ∧ pieceImage q ⊆ pieceImage (c0, S0)) := by
          rintro q (hq | hq)
          swap
          · exact Or.inr (Or.inl (inzone q (Or.inr hq)))
          rcases Finset.mem_union.1 hq with hq | hq
          rcases Finset.mem_union.1 hq with hq | hq
          · exact Or.inl hq
          · exact Or.inr (Or.inl (inzone q (Or.inl hq)))
          · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hq
            exact Or.inr (Or.inr ⟨rfl, oldSub ρ hρ⟩)
        have AA : ∀ a ∈ A, ∀ b ∈ A, Disjoint (pieceImage a) (pieceImage b) ∨ a.1 = b.1 :=
          fun a ha b hb => h0c a (Or.inr ha) b (Or.inr hb)
        have AZ : ∀ a ∈ A, ∀ b : M × Finset E, b.1 = c →
            pieceImage b ⊆ φ.symm '' closedBall o r →
            Disjoint (pieceImage a) (pieceImage b) ∨ a.1 = b.1 := by
          intro a ha b hb hsubb
          by_cases h : a.1 = c
          · exact Or.inr (h.trans hb.symm)
          · exact Or.inl ((hAz a ha h).mono_right hsubb)
        have A0 : ∀ a ∈ A, ∀ b : M × Finset E, b.1 = c0 → pieceImage b ⊆ pieceImage (c0, S0) →
            Disjoint (pieceImage a) (pieceImage b) ∨ a.1 = b.1 := by
          intro a ha b hb hsubb
          rcases h0c a (Or.inr ha) (c0, S0) (Or.inl rfl) with h | h
          · exact Or.inl (h.mono_right hsubb)
          · exact Or.inr (h.trans hb.symm)
        have Z0 : ∀ a b : M × Finset E, a.1 = c → pieceImage a ⊆ φ.symm '' closedBall o r →
            b.1 = c0 → pieceImage b ⊆ pieceImage (c0, S0) →
            Disjoint (pieceImage a) (pieceImage b) ∨ a.1 = b.1 := by
          intro a b ha hsa hb hsb
          by_cases h : c0 = c
          · exact Or.inr (ha.trans (h.symm.trans hb.symm))
          · exact Or.inl ((h0z h).symm.mono hsa hsb)
        have symm' : ∀ a b : M × Finset E,
            (Disjoint (pieceImage a) (pieceImage b) ∨ a.1 = b.1) →
            Disjoint (pieceImage b) (pieceImage a) ∨ b.1 = a.1 := fun a b h =>
          h.imp (fun d => d.symm) Eq.symm
        intro a ha b hb
        rcases cls a ha with a1 | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
          rcases cls b hb with b1 | ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact AA a a1 b b1
        · exact AZ a a1 b b1 b2
        · exact A0 a a1 b b1 b2
        · exact symm' _ _ (AZ b b1 a a1 a2)
        · exact Or.inr (a1.trans b1.symm)
        · exact Z0 a b a1 a2 b1 b2
        · exact symm' _ _ (A0 b b1 a a1 a2)
        · exact symm' _ _ (Z0 b a b1 b2 a1 a2)
        · exact Or.inr (a1.trans b1.symm)
      let Prec : Option ι → Patch M := fun j =>
        ⟨(Q j).dim, L' j, (Q j).fixed ∪ (Near j).image (Prod.mk m)⟩
      have Padm : ∀ j, (Prec j).Admissible (Arec : Set (M × Finset E)) V1 := by
        intro j
        refine ⟨Qdim j, (hL j).1, (hL j).2, fun rc hrc => ?_⟩
        rcases Finset.mem_union.1 hrc with hrc | hrc
        swap
        · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hrc
          refine ⟨m0, nearMesh j ρ hρ, (c, ρ.image (Qg Q' j)), ?_, Qg Q' j, fun z hz => ?_,
            fun y hy => hnear j ρ hρ y hy⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
              ⟨⟨j, ρ⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hρ⟩, rfl⟩))
          · exact subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hz)
        rcases j with _ | i
        · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hrc
          refine ⟨hN, (hRold ρ hρ).1,
            (c0, ρ.image fun z => α ((N : ℝ)⁻¹ • gridPoint z)),
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρ),
            fun z => α ((N : ℝ)⁻¹ • gridPoint z), fun z hz =>
              subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hz), fun y hy => ?_⟩
          set β : (Fin k → ℝ) →ᵃ[ℝ] E := α.comp ((N : ℝ)⁻¹ • LinearMap.id :
            (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)).toAffineMap with hβ
          have e : gridInterp (fun z => α ((N : ℝ)⁻¹ • gridPoint z)) ((N : ℝ) • y) = α y := by
            change gridInterp (fun z => β (gridPoint z)) ((N : ℝ) • y) = α y
            rw [gridInterp_affine β]
            change α ((N : ℝ)⁻¹ • (N : ℝ) • y) = α y
            rw [inv_smul_smul₀ (by exact_mod_cast hN.ne')]
          change L' none y = _
          rw [L'old ρ hρ hy, (hRold ρ hρ).2 y hy]
          exact (congrArg _ e).symm
        · obtain ⟨h1r, h2r, q, hqA, a, ha, heq⟩ := (hP i).2.2.2 rc hrc
          refine ⟨h1r, h2r, q, Finset.mem_union_left _ (Finset.mem_union_left _ hqA), a, ha,
            fun y hy => ?_⟩
          change L' (some i) y = _
          rw [hrec (some i) rc hrc hy, Λ1rec (some i) rc hrc hy]
          exact heq y hy
      have CV1 : C ⊆ V1 := fun x hx => ⟨x, hCV hx, hfix.homeomorph_apply hx⟩
      obtain ⟨h1, h1𝔪, h1fix, h1p, L'', hL''⟩ := IH V1 C (h.homeomorph.isOpenMap V hV) hC CV1
        (hsink.image h hfix) Arec N' ArecValid compat ArecV (fun q hq => (memN' q hq).2.1)
        (Option ι) Prec Padm e1 e10
      set V2 := h1.homeomorph '' V1 with hV2
      set Zset : Set E := (closedBall o r ∩ φ.symm ⁻¹' C) ∪
        (⋃ jρ ∈ Finset.univ.sigma Near,
          convexHull ℝ ((jρ.2.image (Qg Q' jρ.1) : Finset E) : Set E)) ∪
        (⋃ q ∈ A.filter fun q => q.1 = c, convexHull ℝ (q.2 : Set E)) with hZset
      have Zcl : IsClosed Zset := by
        refine (IsClosed.union ?_ ?_).union ?_
        · exact (φ.continuousOn_symm.mono hsub).preimage_isClosed_of_isClosed isClosed_closedBall hC
        · exact (Finset.univ.sigma Near).finite_toSet.isClosed_biUnion fun jρ _ =>
            (jρ.2.image (Qg Q' jρ.1)).finite_toSet.isClosed_convexHull ℝ
        · exact (A.filter fun q => q.1 = c).finite_toSet.isClosed_biUnion fun q _ =>
            q.2.finite_toSet.isClosed_convexHull ℝ
      have Znear : ∀ j, ∀ ρ ∈ Near j,
          convexHull ℝ ((ρ.image (Qg Q' j) : Finset E) : Set E) ⊆ Zset := by
        intro j ρ hρ x hx
        refine Or.inl (Or.inr (mem_iUnion₂.2 ⟨⟨j, ρ⟩, ?_, hx⟩))
        exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, hρ⟩
      have ZA : ∀ q ∈ A, q.1 = c → convexHull ℝ (q.2 : Set E) ⊆ Zset := by
        intro q hq hqc x hx
        exact Or.inr (mem_iUnion₂.2 ⟨q, Finset.mem_filter.2 ⟨hq, hqc⟩, hx⟩)
      obtain ⟨ρf, ρsupp, ρsm, ρrange⟩ :=
        (isOpen_ball.sdiff Zcl : IsOpen (ball o (2 / 5 * r) \ Zset)).exists_contDiff_support_eq
          (n := ⊤)
      have ρ0 : ∀ x, 0 ≤ ρf x := fun x => (ρrange (mem_range_self x)).1
      have ρts : tsupport ρf ⊆ closedBall o (2 / 5 * r) := by
        refine closure_minimal ?_ isClosed_closedBall
        rw [ρsupp]
        exact sdiff_subset.trans ball_subset_closedBall
      have ρc : HasCompactSupport ρf :=
        (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) ρts
      have ρzero : ∀ x, x ∈ Zset ∨ x ∉ ball o (2 / 5 * r) → ρf x = 0 := by
        intro x hx
        refine notMem_support.1 fun h => ?_
        rw [ρsupp] at h
        rcases hx with hx | hx
        · exact h.2 hx
        · exact hx h.1
      have ρsm' : ContDiff ℝ ∞ ρf := ρsm
      obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) w0
      obtain ⟨Φ⟩ := nonempty_directionalFlow ρsm' ρc w
      have push : ∀ ρ ∈ Star, ∃ T0 : ℝ, 0 < T0 ∧ ∀ T, T0 ≤ T →
          ∀ x ∈ convexHull ℝ (B ρ : Set E), Φ.map x (-T) ∈ φ.target ∩ φ.symm ⁻¹' V2 := by
        intro ρ hρ
        obtain ⟨hρN, huρ⟩ := Starmem ρ hρ
        have p'B : p' ∈ B ρ := Finset.mem_insert_self _ _
        have pB : p ∈ B ρ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huρ)
        obtain ⟨μf, μ1, μz⟩ := exists_coordinate_of_affineIndependent (B ρ) (Bind ρ hρ) p'B
        have rep : ∀ x ∈ convexHull ℝ (B ρ : Set E), ∃ wt : E → ℝ, (∀ b ∈ B ρ, 0 ≤ wt b) ∧
            ∑ b ∈ B ρ, wt b = 1 ∧ ∑ b ∈ B ρ, wt b • b = x ∧ μf x = wt p' := by
          intro x hx
          obtain ⟨wt, a, b, c'⟩ := convexHull_image_eq_sum (id : E → E) (B ρ)
            (show x ∈ convexHull ℝ (id '' (B ρ : Set E)) by rwa [image_id])
          refine ⟨wt, a, b, c', ?_⟩
          have h := (B ρ).map_affineCombination (id : E → E) wt b μf
          rw [(B ρ).affineCombination_eq_linear_combination _ _ b,
            (B ρ).affineCombination_eq_linear_combination _ _ b] at h
          simp only [id_eq, comp_apply] at h c'
          rw [c'] at h
          rw [h, Finset.sum_eq_single_of_mem p' p'B]
          · rw [μ1, smul_eq_mul, mul_one]
          · intro b' hb' hne
            rw [μz b' hb' hne, smul_zero]
        have shift : ∀ x ∈ convexHull ℝ (B ρ : Set E), ∀ θ' ∈ Icc 0 (μf x),
            x - θ' • w ∈ convexHull ℝ (B ρ : Set E) ∧ μf (x - θ' • w) = μf x - θ' := by
          intro x hx θ' hθ'
          obtain ⟨wt, a, b, c', d⟩ := rep x hx
          set wt' : E → ℝ := fun e => wt e + (if e = p then θ' else 0) -
            (if e = p' then θ' else 0) with hwt'
          have s1 : ∑ e ∈ B ρ, wt' e = 1 := by
            simp only [hwt', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
              pB, p'B, ite_true, b]
            ring
          have s2 : ∑ e ∈ B ρ, wt' e • e = x - θ' • w := by
            simp only [hwt', sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, Finset.sum_ite_eq', pB, p'B, ite_true, c']
            rw [hw, smul_sub]
            abel
          have s0 : ∀ e ∈ B ρ, 0 ≤ wt' e := by
            intro e he
            change 0 ≤ wt e + (if e = p then θ' else 0) - (if e = p' then θ' else 0)
            by_cases h : e = p'
            · subst h
              rw [ite_eq_right p'p, ite_eq_left rfl, add_zero]
              have := hθ'.2
              rw [d] at this
              linarith
            · rw [ite_eq_right h, sub_zero]
              refine add_nonneg (a e he) ?_
              split
              · exact hθ'.1
              · exact le_rfl
          have mem : x - θ' • w ∈ convexHull ℝ (B ρ : Set E) := by
            rw [← s2]
            exact (convex_convexHull ℝ _).sum_mem s0 s1 fun e he => subset_convexHull ℝ _ he
          refine ⟨mem, ?_⟩
          have h := (B ρ).map_affineCombination (id : E → E) wt' s1 μf
          rw [(B ρ).affineCombination_eq_linear_combination _ _ s1,
            (B ρ).affineCombination_eq_linear_combination _ _ s1] at h
          simp only [id_eq, comp_apply] at h
          rw [s2] at h
          rw [h, Finset.sum_eq_single_of_mem p' p'B]
          · rw [μ1, smul_eq_mul, mul_one, d]
            simp only [hwt', ite_eq_right p'p, ite_eq_left, add_zero]
          · intro b' hb' hne
            rw [μz b' hb' hne, smul_zero]
        have μ0' : ∀ x ∈ convexHull ℝ (B ρ : Set E), 0 ≤ μf x := by
          intro x hx
          obtain ⟨wt, a, -, -, d⟩ := rep x hx
          exact d ▸ a p' p'B
        have base : ∀ x ∈ convexHull ℝ (B ρ : Set E),
            x - μf x • w ∈ convexHull ℝ ((ρ.image Q' : Finset E) : Set E) := by
          intro x hx
          obtain ⟨hmem, hμ'⟩ := shift x hx (μf x) ⟨μ0' x hx, le_rfl⟩
          obtain ⟨wt, a, b, c', d⟩ := rep _ hmem
          rw [hμ', sub_self] at d
          have e1' : ∑ e ∈ (B ρ).erase p', wt e = 1 := by
            rw [Finset.sum_erase _ d.symm]
            exact b
          have e2' : ∑ e ∈ (B ρ).erase p', wt e • e = x - μf x • w := by
            rw [Finset.sum_erase _ (by rw [← d, zero_smul])]
            exact c'
          rw [← e2']
          refine (convex_convexHull ℝ _).sum_mem (fun e he => a e (Finset.mem_of_mem_erase he)) e1'
            fun e he => subset_convexHull ℝ _ ?_
          obtain ⟨hne, heB⟩ := Finset.mem_erase.1 he
          exact (Finset.mem_insert.1 heB).resolve_left hne
        set K := ⋃ T ∈ Tset, Ksh ρ T with hK
        have Kcpt : IsCompact K := by
          rw [hK]
          exact Tset.isCompact_biUnion (f := Ksh ρ) fun T hT => Kc ρ hρ T hT
        have ρN' : ∀ T ∈ Tset, ∀ S ∈ 𝒮 ρ T, (c, S) ∈ N' := fun T hT S hS =>
          Finset.mem_biUnion.2 ⟨(ρ, T), Finset.mem_product.2 ⟨hρ, hT⟩,
            Finset.mem_image_of_mem _ hS⟩
        have nearIn : (c, ρ.image Q') ∈ Arec :=
          Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
            ⟨⟨none, ρ⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, hρN⟩, rfl⟩))
        have opn : IsOpen (φ.target ∩ φ.symm ⁻¹' V2) :=
          φ.isOpen_inter_preimage_symm (h1.homeomorph.isOpenMap _ (h.homeomorph.isOpenMap V hV))
        have B3 : convexHull ℝ (B ρ : Set E) ⊆ closedBall o (3 / 10 * r) :=
          convexHull_min (fun b hb => mem_closedBall.2 (Bg ρ hρ b hb).2) (convex_closedBall _ _)
        have Bs : convexHull ℝ (B ρ : Set E) ⊆ closedBall g (3 * s) :=
          convexHull_min (fun b hb => mem_closedBall.2 ((Bg ρ hρ b hb).1.trans (by linarith)))
            (convex_closedBall _ _)
        refine Φ.exists_push ρ0 ρsm'.continuous ℓ hℓ (C := convexHull ℝ (B ρ : Set E)) (K := K)
          (μ := μf) ((B ρ).finite_toSet.isCompact_convexHull ℝ)
          μf.continuous_of_finiteDimensional μ0' shift ?_ ?_ opn ?_ ?_
        · intro x hx θ' hmem
          obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
          exact mem_iUnion₂.2 ⟨T, hT, Kline ρ hρ T hT x hxT θ' hmem⟩
        · intro x hx
          obtain ⟨T, hT, hxT⟩ := mem_iUnion₂.1 hx
          obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.1 (Kcov ρ hρ T hT hxT)
          have hball := (𝒮card ρ hρ T hT S hS).2 hxS
          refine ⟨(closedBall_subset_closedBall (by linarith)).trans hsub
            (ball_subset_closedBall hball), ?_⟩
          exact h1p (c, S) (Or.inr (ρN' T hT S hS)) ⟨x, hxS, rfl⟩
        · intro x hx
          have hb := base x hx
          have hz : x - μf x • w ∈ Zset := Znear none ρ hρN hb
          refine ⟨ρzero _ (Or.inl hz), sub65 (nearConv none ρ hρN hb), ?_⟩
          exact h1p (c, ρ.image Q') (Or.inl nearIn) ⟨_, hb, rfl⟩
        · intro x hx hxK hμx
          refine (ρ0 x).lt_of_ne fun e => ?_
          have hsupp : x ∈ ball o (2 / 5 * r) \ Zset := by
            refine ⟨mem_ball.2 ((mem_closedBall.1 (B3 hx)).trans_lt (by linarith)), fun hz => ?_⟩
            have baseμ : x ∈ convexHull ℝ ((ρ.image Q' : Finset E) : Set E) → False := by
              intro hxb
              have : μf x = 0 := by
                have h := convexHull_min (s := ((ρ.image Q' : Finset E) : Set E))
                  (t := μf ⁻¹' {0}) (fun b hb => μz b (Finset.mem_insert_of_mem hb)
                    (fun e => p'Q ρ hρ (e ▸ hb))) ((convex_singleton 0).affine_preimage μf) hxb
                exact h
              linarith
            have viaT : ∀ T ∈ Tset, p' ∉ T → x ∈ convexHull ℝ (T : Set E) → False := by
              intro T hT hpT hxT
              by_cases htop : affineSpan ℝ (id '' ((B ρ ∪ T : Finset E) : Set E)) = ⊤
              · exact hxK (mem_iUnion₂.2 ⟨T, hT, Kmeet ρ hρ T hT htop ⟨hx, hxT⟩⟩)
              refine baseμ (convexHull_mono ?_ (GP ρ hρ T hT htop ⟨hx, hxT⟩))
              intro b hb
              obtain ⟨hbB, hbT⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hb)
              exact (Finset.mem_insert.1 hbB).resolve_left fun e => hpT (e ▸ hbT)
            rcases hz with (⟨hxr, hxC⟩ | hz) | hz
            · exact uC x hxr (mem_closedBall.1 (Bs hx)) hxC
            · obtain ⟨⟨j, ρ2⟩, h2, hx2⟩ := mem_iUnion₂.1 hz
              have hρ2 := (Finset.mem_sigma.1 h2).2
              exact viaT _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨j, ρ2⟩, h2, rfl⟩))
                (p'T j ρ2 hρ2) hx2
            · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hz
              obtain ⟨hqA, hqc⟩ := Finset.mem_filter.1 hq
              exact viaT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
                (p'A q hqA hqc) hxq
          rw [← ρsupp] at hsupp
          exact hsupp e.symm
      choose! T0 T00 hT0 using push
      set T := (∑ ρ ∈ Star, T0 ρ) with hT
      have Tle : ∀ ρ ∈ Star, T0 ρ ≤ T := fun ρ hρ =>
        Finset.single_le_sum (fun ρ' hρ' => (T00 ρ' hρ').le) hρ
      have ρt : tsupport ρf ⊆ φ.target :=
        ρts.trans ((closedBall_subset_closedBall (by linarith)).trans hsub)
      obtain ⟨ψ, ψspec, ψapp, -, ψfix⟩ := exists_chart_motion c Φ ρc ρt T
      have ψ𝔪 : 𝔐 ψ := h𝔐.chart c ρf w Φ ρc ρt T ψ ψspec
      set hnew := (h.trans h1).trans ψ with hhnew
      have himg : hnew.homeomorph '' V = ψ.homeomorph '' V2 := by
        rw [hhnew, Motion.image_trans, Motion.image_trans]
      have ψid : ∀ x ∈ V2, (x ∈ φ.source → ρf (φ x) = 0) → x ∈ ψ.homeomorph '' V2 :=
        fun x hx h => ⟨x, hx, ψfix x h 1⟩
      have hψC : ψ.Fixes C := by
        intro t' x hx
        refine ψfix x (fun hxs => ?_) t'
        by_cases hb : φ x ∈ ball o (2 / 5 * r)
        swap
        · exact ρzero _ (Or.inr hb)
        refine ρzero _ (Or.inl (Or.inl (Or.inl
          ⟨(closedBall_subset_closedBall (by linarith)) (ball_subset_closedBall hb), ?_⟩)))
        change φ.symm (φ x) ∈ C
        rwa [φ.left_inv hxs]
      set Q'' := update Q' u p' with hQ''
      have interp'' : ∀ x : Fin k → ℝ, gridInterp Q'' x =
          gridInterp Q' x + hat (x - gridPoint u) • w := fun x => gridInterp_update Q' u p' x
      set Lf : (Fin k → ℝ) → M := fun y =>
        if 0 < hat ((m : ℝ) • y - gridPoint u) then φ.symm (gridInterp Q'' ((m : ℝ) • y))
        else L'' none y with hLf
      let Lnew : ∀ j : Option ι, (Fin (Q j).dim → ℝ) → M := fun j =>
        Option.rec (motive := fun j => (Fin (Q j).dim → ℝ) → M) Lf (fun i => L'' (some i)) j
      have L''L' : ∀ j, ∀ ρ ∈ Near j, ∀ y ∈ gridSimplex m ρ, L'' j y = L' j y := by
        intro j ρ hρ y hy
        exact (hL'' j).2.2.2 (m, ρ) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρ)) hy
      have L''rec : ∀ j, ∀ rc ∈ (Q j).fixed, EqOn (L'' j) (L' j) (gridSimplex rc.1 rc.2) :=
        fun j rc hrc => (hL'' j).2.2.2 rc (Finset.mem_union_left _ hrc)
      have L''near : ∀ j, ∀ ρ ∈ Near j, ∀ y ∈ gridSimplex m ρ,
          L'' j y = φ.symm (gridInterp (Qg Q' j) ((m : ℝ) • y)) := fun j ρ hρ y hy =>
        (L''L' j ρ hρ y hy).trans (hnear j ρ hρ y hy)
      have inStar : ∀ y ∈ orderedSimplex k, 0 < hat ((m : ℝ) • y - gridPoint u) →
          gridSupport ((m : ℝ) • y) ∈ Star := by
        intro y hy h
        have hu : u ∈ gridSupport ((m : ℝ) • y) := mem_gridSupport.2 h
        exact Finset.mem_filter.2
          ⟨allNear u huU _ (supVert _ y hy) (isGridChain_gridSupport _) hu, hu⟩
      have Q''sub : ∀ ρ ∈ Star, ((ρ : Set (Fin k → ℤ)).image Q'') ⊆ (B ρ : Set E) := by
        rintro ρ hρ _ ⟨z, hz, rfl⟩
        by_cases h : z = u
        · subst h
          rw [hQ'', update_self]
          exact Finset.mem_insert_self _ _
        · rw [hQ'', update_of_ne h]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz)
      have Q''conv : ∀ ρ ∈ Star, ∀ y ∈ gridSimplex m ρ,
          gridInterp Q'' ((m : ℝ) • y) ∈ convexHull ℝ (B ρ : Set E) := by
        intro ρ hρ y hy
        have h := gridInterp_mem_convexHull Q'' _ ρ
          (gridSupport_subset_of_mem_gridSimplex m0 ((memNear none ρ).1 (Starmem ρ hρ).1).2.1 hy)
        exact convexHull_mono (Q''sub ρ hρ) h
      have B40 : ∀ ρ ∈ Star, convexHull ℝ (B ρ : Set E) ⊆ φ.target := fun ρ hρ =>
        (convexHull_min (fun b hb => mem_closedBall.2 (Bg ρ hρ b hb).2)
          (convex_closedBall _ _)).trans
          ((closedBall_subset_closedBall (by linarith)).trans hsub)
      have Lfon : ∀ ρ ∈ Star, ∀ y ∈ gridSimplex m ρ,
          Lf y = φ.symm (gridInterp Q'' ((m : ℝ) • y)) := by
        intro ρ hρ y hy
        by_cases h : 0 < hat ((m : ℝ) • y - gridPoint u)
        · exact ite_eq_left h
        have h0' : hat ((m : ℝ) • y - gridPoint u) = 0 := le_antisymm (not_lt.1 h) (hat_nonneg _)
        rw [interp'', h0', zero_smul, add_zero]
        exact (ite_eq_right h).trans (L''near none ρ (Starmem ρ hρ).1 y hy)
      have Lfoff : ∀ y, hat ((m : ℝ) • y - gridPoint u) = 0 → Lf y = L'' none y := by
        intro y h
        exact ite_eq_right (by rw [h]; exact lt_irrefl _)
      have Lfcont : ContinuousOn Lf (orderedSimplex k) := by
        set K1 := ⋃ ρ ∈ Star, gridSimplex m ρ with hK1
        set K2 := orderedSimplex k ∩ {y | hat ((m : ℝ) • y - gridPoint u) = 0} with hK2
        have K1c : IsClosed K1 := by
          rw [hK1]
          exact Star.finite_toSet.isClosed_biUnion (f := fun ρ => gridSimplex m ρ) fun ρ _ =>
            ((ρ.finite_toSet.image _).isClosed_convexHull ℝ)
        have K2c : IsClosed K2 := isCompact_orderedSimplex.isClosed.inter
          (isClosed_eq (continuous_hat.comp
            ((continuous_const_smul (m : ℝ)).sub continuous_const)) continuous_const)
        have c1 : ContinuousOn Lf K1 := by
          refine ContinuousOn.congr (f := fun y => φ.symm (gridInterp Q'' ((m : ℝ) • y))) ?_ ?_
          · refine φ.continuousOn_symm.comp
              ((continuous_gridInterp _).comp (continuous_const_smul (m : ℝ))).continuousOn
              fun y hy => ?_
            obtain ⟨ρ, hρ, hyρ⟩ := mem_iUnion₂.1 hy
            exact B40 ρ hρ (Q''conv ρ hρ y hyρ)
          · intro y hy
            obtain ⟨ρ, hρ, hyρ⟩ := mem_iUnion₂.1 hy
            exact Lfon ρ hρ y hyρ
        have c2 : ContinuousOn Lf K2 :=
          ((hL'' none).1.mono inter_subset_left).congr fun y hy => Lfoff y hy.2
        refine (c1.union_of_isClosed c2 K1c K2c).mono fun y hy => ?_
        by_cases h : 0 < hat ((m : ℝ) • y - gridPoint u)
        · exact Or.inl (mem_iUnion₂.2 ⟨_, inStar y hy h, mem_gridSimplex_gridSupport m0 y⟩)
        · exact Or.inr ⟨hy, le_antisymm (not_lt.1 h) (hat_nonneg _)⟩
      have Lnewcont : ∀ j, ContinuousOn (Lnew j) (orderedSimplex (Q j).dim) := by
        rintro (_ | i)
        · exact Lfcont
        · exact (hL'' (some i)).1
      have farfix : ∀ j, ∀ y ∈ orderedSimplex (Q j).dim, (∀ ρ ∈ Near j, y ∉ gridSimplex m ρ) →
          dist (L'' j y) (Λ1 j y) ≤ ((insert u Pd).card : ℝ) * e1 := by
        intro j y hy hfar'
        have a1 : dist (L'' j y) (L' j y) < e1 := (hL'' j).2.2.1 y hy
        have a2 := hdrift j y hy hfar'
        have := dist_triangle (L'' j y) (L' j y) (Λ1 j y)
        rw [Finset.card_insert_of_notMem huP]
        push_cast
        linarith
      have cardle : ((insert u Pd).card : ℝ) * e1 ≤ min ρm (ε / 4) := by
        rw [← e1sum]
        refine mul_le_mul_of_nonneg_right ?_ e10.le
        have := Finset.card_le_card hsubU
        have : ((insert u Pd).card : ℝ) ≤ U.card := by exact_mod_cast this
        linarith
      have Lnewmaps : ∀ j, MapsTo (Lnew j) (orderedSimplex (Q j).dim) (ψ.homeomorph '' V2) := by
        have other : ∀ j, ∀ y ∈ orderedSimplex (Q j).dim, L'' j y ∈ ψ.homeomorph '' V2 := by
          intro j y hy
          refine ψid _ ((hL'' j).2.1 hy) fun hs' => ?_
          by_cases hn : ∃ ρ ∈ Near j, y ∈ gridSimplex m ρ
          · obtain ⟨ρ, hρ, hyρ⟩ := hn
            refine ρzero _ (Or.inl (Znear j ρ hρ ?_))
            have h := gridInterp_mem_convexHull (Qg Q' j) _ ρ
              (gridSupport_subset_of_mem_gridSimplex m0 ((memNear j ρ).1 hρ).2.1 hyρ)
            have h' : gridInterp (Qg Q' j) ((m : ℝ) • y) ∈
                convexHull ℝ ((ρ.image (Qg Q' j) : Finset E) : Set E) := by
              rwa [Finset.coe_image]
            rw [L''near j ρ hρ y hyρ, φ.right_inv (sub65 (nearConv j ρ hρ h'))]
            exact h'
          · push Not at hn
            refine ρzero _ (Or.inr fun hb => ?_)
            have h1' := farfix j y hy hn
            have x9 : L'' j y ∈ K9 := memK9 _ hs'
              ((mem_ball.1 hb).le.trans (by linarith))
            obtain ⟨h2, h3⟩ := hρm _ x9 _ (h1'.trans (cardle.trans (min_le_left _ _)))
            have h4 : dist (φ (Λ1 j y)) o ≤ 1 / 2 * r := by
              have := dist_triangle (φ (Λ1 j y)) (φ (L'' j y)) o
              rw [dist_comm (φ (Λ1 j y)) (φ (L'' j y))] at this
              have := mem_ball.1 hb
              linarith
            exact hn _ (n2 j y hy h2 h4) (mem_gridSimplex_gridSupport m0 y)
        rintro (_ | i) y hy
        swap
        · exact other (some i) y hy
        by_cases h : 0 < hat ((m : ℝ) • y - gridPoint u)
        swap
        · change Lf y ∈ _
          rw [Lfoff y (le_antisymm (not_lt.1 h) (hat_nonneg _))]
          exact other none y hy
        have hρ := inStar y hy h
        have hyρ := mem_gridSimplex_gridSupport m0 y
        set ρ := gridSupport ((m : ℝ) • y) with hρdef
        have hx := Q''conv ρ hρ y hyρ
        set x := gridInterp Q'' ((m : ℝ) • y) with hxdef
        have hz := hT0 ρ hρ T (Tle ρ hρ) x hx
        set z := Φ.map x (-T) with hzdef
        have zs := φ.map_target hz.1
        refine ⟨φ.symm z, hz.2, ?_⟩
        change ψ.homeomorph (φ.symm z) = Lf y
        rw [ψapp _ zs, ← hφ, φ.right_inv hz.1, hzdef, Φ.map_map_neg]
        exact (Lfon ρ hρ y hyρ).symm
      refine ⟨hnew, Lnew, Q'', pts'', h𝔐.trans _ _ (h𝔐.trans _ _ h𝔪 h1𝔪) ψ𝔪,
        (hfix.trans h1fix).trans hψC,
        fun j => ⟨Lnewcont j, by rw [himg]; exact Lnewmaps j⟩, fun q hq => ?_, gen'',
        ptsub.trans (Finset.subset_insert _ _), fun z hz => ?_, fun z hz => ?_,
        fun j ρ hρ y hy => ?_, fun j y hy hfar' => ?_, fun j rc hrc y hy => ?_⟩
      · rw [himg]
        intro x hx
        have hx2 : x ∈ V2 :=
          h1p q (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ hq))) hx
        refine ψid x hx2 fun hs' => ?_
        by_cases hqc : q.1 = c
        · obtain ⟨e, he, rfl⟩ := hx
          have ht : e ∈ φ.target := by
            have := (hA q hq).1 he
            rwa [hqc] at this
          refine ρzero _ (Or.inl (ZA q hq hqc ?_))
          rw [hqc, ← hφ, φ.right_inv ht]
          exact he
        · refine ρzero _ (Or.inr fun hb => ?_)
          exact (hAz q hq hqc).le_bot ⟨hx, φ x,
            (closedBall_subset_closedBall (by linarith)) (ball_subset_closedBall hb),
            φ.left_inv hs'⟩
      · rw [Finset.mem_insert, not_or] at hz
        rw [hQ'', update_of_ne hz.1]
        exact hQout z hz.2
      · rcases Finset.mem_insert.1 hz with rfl | hz
        · rw [hQ'', update_self]
          refine ⟨Finset.mem_insert_self _ _, p'd, fun hx => ?_, fun hnew' => ?_⟩
          · rcases p'case with ⟨a1, a2, -, -⟩ | ⟨-, a2, -⟩
            · exact ⟨a1, a2⟩
            · exact absurd (ptsub (exact_pts hx)) a2
          · rcases p'case with ⟨a1, -, -, -⟩ | ⟨-, -, a2⟩
            · exact a1
            · exact absurd hnew' a2
        · have hzu : z ≠ u := fun e => huP (e ▸ hz)
          rw [hQ'', update_of_ne hzu]
          obtain ⟨a1, a2, a3, a4⟩ := hQin z hz
          exact ⟨Finset.mem_insert_of_mem a1, a2, a3, a4⟩
      · rcases j with _ | i
        swap
        · exact L''near (some i) ρ hρ y hy
        change Lf y = φ.symm (gridInterp Q'' ((m : ℝ) • y))
        by_cases h : 0 < hat ((m : ℝ) • y - gridPoint u)
        · exact ite_eq_left h
        have h0' : hat ((m : ℝ) • y - gridPoint u) = 0 := le_antisymm (not_lt.1 h) (hat_nonneg _)
        rw [interp'', h0', zero_smul, add_zero, Lfoff y h0']
        exact L''near none ρ hρ y hy
      · rcases j with _ | i
        swap
        · exact farfix (some i) y hy hfar'
        change dist (Lf y) (Λ1 none y) ≤ _
        have h0' : hat ((m : ℝ) • y - gridPoint u) = 0 := by
          refine le_antisymm (not_lt.1 fun h => ?_) (hat_nonneg _)
          exact hfar' _ (Finset.mem_filter.1 (inStar y hy h)).1 (mem_gridSimplex_gridSupport m0 y)
        rw [Lfoff y h0']
        exact farfix none y hy hfar'
      · rcases j with _ | i
        swap
        · exact (L''rec (some i) rc hrc hy).trans (hrec (some i) rc hrc hy)
        have h0' : hat ((m : ℝ) • y - gridPoint u) = 0 := by
          obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hrc
          refine le_antisymm (not_lt.1 fun h => unfix ?_) (hat_nonneg _)
          obtain ⟨r', hr'⟩ := Ndvd
          have r0 : 0 < r' := Nat.pos_of_mul_pos_left (hr' ▸ m0)
          have hu : u ∈ gridSupport (((N * r' : ℕ) : ℝ) • y) := by
            rw [← hr']
            exact mem_gridSupport.2 h
          have := gridSupport_fine hN r0 (hRold ρ hρ).1.1 hy hu
          rw [← hr'] at this
          exact ⟨(N, ρ), Finset.mem_image_of_mem _ hρ, this⟩
        change Lf y = Λ1 none y
        rw [Lfoff y h0']
        exact (L''rec none rc hrc hy).trans (hrec none rc hrc hy)
  obtain ⟨h, L', Q', pts', h𝔪, hfix, hL, hAim, gen, ptsub, hQout, hQin, hnear, hdrift, hrec⟩ :=
    key U Subset.rfl
  have Ub : (U.card : ℝ) * e1 ≤ ε / 4 := by
    refine le_trans ?_ (min_le_right ρm (ε / 4))
    rw [← e1sum]
    exact mul_le_mul_of_nonneg_right (by linarith) e10.le
  have δε := hZM.deltaEpsilon
  have nearfront : ∀ y ∈ orderedSimplex k, 0 < hat ((N : ℝ) • y - gridPoint v) →
      gridSupport ((m : ℝ) • y) ∈ Near none := by
    intro y hy h
    obtain ⟨hs', -, hd, -⟩ := hzone y hy h
    exact supNear none y hy hs' (show dist (φ (Γ y)) o ≤ 11 / 20 * r by linarith)
  refine ⟨h, h𝔪, hfix, hAim, ⟨fun i => L' (some i), fun i => ?_⟩, L' none, (hL none).1,
    (hL none).2, fun y hy => ?_, fun ρ hρ y hy => ?_⟩
  · refine ⟨(hL (some i)).1, (hL (some i)).2, fun y hy => ?_, fun rc hrc y hy => ?_⟩
    · change dist (L' (some i) y) ((Q (some i)).map y) < ε
      have a1 := (Λ1close (some i) y hy).2
      by_cases hn : ∃ ρ ∈ Near (some i), y ∈ gridSimplex m ρ
      · obtain ⟨ρ, hρ, hyρ⟩ := hn
        have e : L' (some i) y = Λ1 (some i) y :=
          (hnear _ ρ hρ y hyρ).trans (n1' _ ρ hρ y hyρ).2.2.symm
        rw [e]
        linarith
      · push Not at hn
        have a2 := hdrift (some i) y hy hn
        have := dist_triangle (L' (some i) y) (Λ1 (some i) y) ((Q (some i)).map y)
        linarith
    · exact (hrec (some i) rc hrc hy).trans (Λ1rec (some i) rc hrc hy)
  · by_cases hn : ∃ ρ ∈ Near none, y ∈ gridSimplex m ρ
    swap
    · push Not at hn
      have h0' : hat ((N : ℝ) • y - gridPoint v) = 0 := by
        refine le_antisymm (not_lt.1 fun h => ?_) (hat_nonneg _)
        exact hn _ (nearfront y hy h) (mem_gridSimplex_gridSupport m0 y)
      have a0 := hclose y hy h0'
      have a1 : dist (Λ1 none y) (Γ y) < ε / 4 := (Λ1close none y hy).2
      have a2 := hdrift none y hy hn
      have := dist_triangle4 (L' none y) (Λ1 none y) (Γ y) (G y)
      linarith
    obtain ⟨ρ, hρ, hyρ⟩ := hn
    have hmρ := nearMesh none ρ hρ
    have each : ∀ z ∈ gridSupport ((m : ℝ) • y), G (pos k z) ∈ φ.source ∧
        dist (φ (G (pos k z))) o ≤ 7 / 10 * r ∧ dist (Q' z) (φ (G (pos k z))) ≤ θ + η ∧
        dist (G (pos k z)) (G y) < ρm := by
      intro z hz
      have hzρ : z ∈ ρ := gridSupport_subset_of_mem_gridSimplex m0 hmρ.1 hyρ hz
      have zΔ : pos k z ∈ orderedSimplex k := hmρ.2 z hzρ
      have zn := ((memNear none ρ).1 hρ).2.2 z hzρ
      change Γ (pos k z) ∈ φ.source ∧ dist (φ (Γ (pos k z))) o ≤ 3 / 5 * r at zn
      have gcl : dist (G (pos k z)) (G y) < ρm := by
        refine htG _ zΔ _ hy ?_
        rw [dist_comm]
        exact (supDist _ y z hz).trans (by linarith)
      have main : G (pos k z) ∈ φ.source ∧ dist (φ (G (pos k z))) o ≤ 7 / 10 * r ∧
          dist (Q' z) (φ (G (pos k z))) ≤ θ + η := by
        by_cases hzU : z ∈ U
        · obtain ⟨-, zhat, -⟩ := memU z hzU
          obtain ⟨-, gs, -, gd⟩ := hzone _ zΔ zhat
          exact ⟨gs, by linarith, by have := (hQin z hzU).2.1; linarith⟩
        rw [hQout z hzU]
        have h4 : dist (Q0 none z) (φ (Γ (pos k z))) < θ := q1 none z
        by_cases hzf : fixedV none z
        · have e : G (pos k z) = Γ (pos k z) := by
            obtain ⟨rc, hrc, hzr⟩ := hzf
            obtain ⟨ρ', hρ', rfl⟩ := Finset.mem_image.1 hrc
            exact hRR ρ' hρ' _ hzr
          rw [e]
          exact ⟨zn.1, zn.2.trans (by linarith), by linarith⟩
        have zhat : hat ((N : ℝ) • pos k z - gridPoint v) = 0 := by
          refine le_antisymm (not_lt.1 fun h => hzU ?_) (hat_nonneg _)
          rw [hU]
          exact Finset.mem_filter.2 ⟨(memVert _ z).2 zΔ, h, hzf⟩
        obtain ⟨gs, gd⟩ := hZM.chart _ (memK9 _ zn.1 (zn.2.trans (by linarith))) _
          (hclose _ zΔ zhat)
        rw [← hφ] at gs gd
        refine ⟨gs, ?_, ?_⟩
        · have := dist_triangle (φ (G (pos k z))) (φ (Γ (pos k z))) o
          rw [dist_comm (φ (G (pos k z))) (φ (Γ (pos k z)))] at this
          linarith [zn.2]
        · have := dist_triangle (Q0 none z) (φ (Γ (pos k z))) (φ (G (pos k z)))
          linarith
      exact ⟨main.1, main.2.1, main.2.2, gcl⟩
    have toY : ∀ z ∈ gridSupport ((m : ℝ) • y), G y ∈ φ.source ∧
        dist (φ (G (pos k z))) (φ (G y)) < θ := by
      intro z hz
      obtain ⟨a, b, -, d⟩ := each z hz
      exact hρm _ (memK9 _ a (b.trans (by linarith))) _ d.le
    obtain ⟨z0, hz0⟩ := supNe _ y
    have Gs := (toY z0 hz0).1
    have Gd : dist (φ (G y)) o ≤ 9 / 10 * r := by
      have := dist_triangle (φ (G y)) (φ (G (pos k z0))) o
      rw [dist_comm (φ (G y)) (φ (G (pos k z0)))] at this
      linarith [(toY z0 hz0).2, (each z0 hz0).2.1]
    have interpclose : dist (gridInterp Q' ((m : ℝ) • y)) (φ (G y)) ≤ 2 * θ + η := by
      refine dist_gridInterp_le _ _ fun z hz => ?_
      have := dist_triangle (Q' z) (φ (G (pos k z))) (φ (G y))
      linarith [(toY z hz).2, (each z hz).2.2.1]
    have conv9 : gridInterp Q' ((m : ℝ) • y) ∈ closedBall o (9 / 10 * r) := by
      have h := dist_gridInterp_le (v := o) (r := 4 / 5 * r) Q' ((m : ℝ) • y) fun z hz => by
        have := dist_triangle (Q' z) (φ (G (pos k z))) o
        linarith [(each z hz).2.1, (each z hz).2.2.1]
      exact mem_closedBall.2 (h.trans (by linarith))
    have e : L' none y = φ.symm (gridInterp Q' ((m : ℝ) • y)) := hnear none ρ hρ y hyρ
    have := hZM.inverse _ conv9 _ (mem_closedBall.2 Gd) (interpclose.trans_lt (by linarith))
    rw [← hφ, φ.left_inv Gs] at this
    rw [e]
    linarith
  · by_cases h0' : hat ((N : ℝ) • y - gridPoint v) = 0
    · obtain ⟨ρ', hρ', hy'⟩ := hRv ρ hρ y hy h0'
      have hrc : (N, ρ') ∈ (Q none).fixed := Finset.mem_image_of_mem _ hρ'
      rw [hrec none _ hrc hy', Λ1rec none _ hrc hy']
      exact (hRold ρ' hρ').2 y hy'
    have vpos : 0 < hat ((N : ℝ) • y - gridPoint v) := (hat_nonneg _).lt_of_ne (Ne.symm h0')
    have yΔ := (hRnew ρ hρ).1.subset hy
    have hnr := nearfront y yΔ vpos
    have hyS := mem_gridSimplex_gridSupport m0 y
    obtain ⟨-, gs, -, gd⟩ := hzone y yΔ vpos
    obtain ⟨hc, -⟩ := G_fixed y yΔ ((hRnew ρ hρ).2 y hy) gs (by linarith)
    have allα : ∀ z ∈ gridSupport ((m : ℝ) • y), Q' z = α (pos k z) := by
      intro z hz
      have zfine : pos k z ∈ gridSimplex N ρ := by
        obtain ⟨r', hr'⟩ := Ndvd
        have r0 : 0 < r' := Nat.pos_of_mul_pos_left (hr' ▸ m0)
        have hz' : z ∈ gridSupport (((N * r' : ℕ) : ℝ) • y) := by rwa [← hr']
        have := gridSupport_fine hN r0 (hRnew ρ hρ).1.1 hy hz'
        rwa [← hr'] at this
      by_cases hzU : z ∈ U
      · exact (hQin z hzU).2.2.2 ⟨ρ, hρ, zfine⟩
      have zn := nearV none _ hnr z hz
      have hzf : fixedV none z := by
        by_contra hzf
        have zhat : hat ((N : ℝ) • pos k z - gridPoint v) = 0 := by
          refine le_antisymm (not_lt.1 fun h => hzU ?_) (hat_nonneg _)
          rw [hU]
          exact Finset.mem_filter.2 ⟨(memVert _ z).2 zn.1, h, hzf⟩
        obtain ⟨ρ', hρ', hz'⟩ := hRv ρ hρ _ zfine zhat
        exact hzf ⟨(N, ρ'), Finset.mem_image_of_mem _ hρ', hz'⟩
      rw [hQout z hzU, q2 none z hzf]
      exact (front_fixed z hzf zn.2.1 (zn.2.2.trans (by linarith))).2
    have interpα : gridInterp Q' ((m : ℝ) • y) = α y := by
      set β : (Fin k → ℝ) →ᵃ[ℝ] E := α.comp ((m : ℝ)⁻¹ • LinearMap.id :
        (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)).toAffineMap with hβ
      rw [gridInterp_congr Q' (fun z => β (gridPoint z)) _ allα, gridInterp_affine β]
      change α ((m : ℝ)⁻¹ • (m : ℝ) • y) = α y
      rw [inv_smul_smul₀ m0'.ne']
    have e : L' none y = φ.symm (gridInterp Q' ((m : ℝ) • y)) := hnear none _ hnr y hyS
    rw [e, interpα, hφ0, hc]

end Novikov.Engulfing
