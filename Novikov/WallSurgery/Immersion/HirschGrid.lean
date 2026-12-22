module

public import Novikov.WallSurgery.Immersion.HirschParam
public import Novikov.WallSurgery.Immersion.DiscImmersion

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

universe u

variable {q p n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

theorem Parametrisation.exists_transition [T2Space M] [IsManifold (closedModel n) ∞ M]
    (c d : Parametrisation n M) :
    ∃ K r : ℝ, 1 ≤ K ∧ 0 < r ∧ ∀ a ∈ closedBall (0 : 𝔼 n) 2, c.toFun a ∈ d.toFun '' closedBall 0 2 →
      ∀ b : 𝔼 n, dist b a ≤ r → c.toFun b ∈ range d.toFun ∧
        dist (d.inv (c.toFun b)) (d.inv (c.toFun a)) ≤ K * dist b a := by
  set Ω : Set (𝔼 n) := c.toFun ⁻¹' range d.toFun with hΩ
  have hΩo : IsOpen Ω := d.isOpen_range.preimage c.contMDiff.continuous
  set Ψ : 𝔼 n → 𝔼 n := fun a => d.inv (c.toFun a) with hΨ
  have hΨs : ContDiffOn ℝ ∞ Ψ Ω :=
    contMDiffOn_iff_contDiffOn.1 (d.contMDiffOn_inv.comp c.contMDiff.contMDiffOn fun w hw => hw)
  set C : Set (𝔼 n) := closedBall 0 2 ∩ c.toFun ⁻¹' (d.toFun '' closedBall 0 2) with hC
  have hCc : IsCompact C := (isCompact_closedBall _ _).inter_right
    (((isCompact_closedBall _ _).image d.contMDiff.continuous).isClosed.preimage
      c.contMDiff.continuous)
  have hCΩ : C ⊆ Ω := fun a ha => image_subset_range _ _ ha.2
  obtain ⟨r, hr, hsub⟩ := hCc.exists_cthickening_subset_open hΩo hCΩ
  obtain ⟨K, hK⟩ := (hCc.cthickening (r := r)).exists_bound_of_continuousOn
    ((hΨs.continuousOn_fderiv_of_isOpen hΩo (by simp)).mono hsub)
  refine ⟨max K 1, r, le_max_right _ _, hr, fun a ha ha' b hb => ?_⟩
  have aC : a ∈ C := ⟨ha, ha'⟩
  have ball_sub : closedBall a r ⊆ cthickening r C := closedBall_subset_cthickening aC r
  have bm : b ∈ closedBall a r := mem_closedBall.2 hb
  refine ⟨hsub (ball_sub bm), ?_⟩
  have h := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le (f := Ψ) (C := max K 1)
    (fun x hx => (hΨs.contDiffAt (hΩo.mem_nhds (hsub (ball_sub hx)))).differentiableAt (by simp))
    (fun x hx => (hK x (ball_sub hx)).trans (le_max_left _ _)) (mem_closedBall_self hr.le) bm
  rwa [dist_eq_norm, dist_eq_norm]

theorem exists_hirschGridData [T2Space M] [IsManifold (closedModel n) ∞ M] {U : Set 𝔽}
    (hU : IsOpen U) (hKU : discCore q p ⊆ U) {b0 : I → 𝔽 → M}
    (hb0c : ContinuousOn (fun w : I × 𝔽 => b0 w.1 w.2) (univ ×ˢ U)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : ℝ) (N : ℕ) (τ : ℕ → I) (c : GridFace q → ℕ → Parametrisation n M) (r : ℝ),
      0 < s ∧ s * (q + 1) < δ / 2 ∧ 0 < r ∧ r ≤ 1 / 2 ∧ τ 0 = 0 ∧ τ (N + 1) = 1 ∧
      (∀ j ≤ N, τ j < τ (j + 1)) ∧
      (∀ σf : GridFace q, σf.set s ⊆ closedBall 0 1 → ∀ j ≤ N, ∀ t ∈ Icc (τ j) (τ (j + 1)),
        ∀ y ∈ σf.set s, b0 t (y, 0) ∈ (c σf j).toFun '' ball 0 (r / 2)) ∧
      (∀ σf τf : GridFace q, σf.set s ⊆ closedBall 0 1 → τf.set s ⊆ closedBall 0 1 →
        σf.set s ⊆ τf.set s → σf ≠ τf → ∀ j ≤ N, ∀ j' ≤ N, j ≤ j' + 1 → j' ≤ j + 1 →
          range (c σf j').toFun ⊆ (c τf j).toFun '' ball 0 (r / 2)) ∧
      ∀ σf : GridFace q, σf.set s ⊆ closedBall 0 1 → ∀ j < N,
        (c σf j).toFun '' closedBall 0 r ⊆ (c σf (j + 1)).toFun '' ball 0 (1 / 2) := by
  classical
  have hdc : IsCompact (discCore q p) := (isCompact_closedBall _ _).prod isCompact_singleton
  choose P hP using fun y : M => Parametrisation.exists_centred (n := n) y
  have hx0 : ((0, 0) : 𝔽) ∈ discCore q p := ⟨mem_closedBall_self zero_le_one, rfl⟩
  set base : I × 𝔽 → M := fun w => b0 w.1 w.2 with hbase
  have bopen : ∀ (O : Set M), IsOpen O → IsOpen ((univ ×ˢ U) ∩ base ⁻¹' O) := fun O hO =>
    hb0c.isOpen_inter_preimage (isOpen_univ.prod hU) hO
  have ob : ∀ y : M, IsOpen ((P y).toFun '' ball 0 1) := by
    intro y
    have e : (P y).toFun '' ball 0 1 = range (P y).toFun ∩ (P y).inv ⁻¹' ball 0 1 := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨mem_range_self _, by rwa [mem_preimage, (P y).left_inv]⟩
      · rintro ⟨h, h'⟩
        exact ⟨_, h', (P y).right_inv h⟩
    rw [e]
    exact (P y).contMDiffOn_inv.continuousOn.isOpen_inter_preimage (P y).isOpen_range isOpen_ball
  obtain ⟨T, hT⟩ := (isCompact_univ.prod hdc).elim_finite_subcover
    (fun y : M => (univ ×ˢ U) ∩ base ⁻¹' ((P y).toFun '' ball 0 1)) (fun y => bopen _ (ob y))
    fun w hw => mem_iUnion.2 ⟨base w, ⟨mem_univ _, hKU hw.2⟩, 0, mem_ball_self one_pos, hP _⟩
  have hTne : Nonempty T := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hT (show ((0 : I), ((0, 0) : 𝔽)) ∈ univ ×ˢ discCore q p from
      ⟨mem_univ _, hx0⟩))
    exact ⟨⟨y, hy⟩⟩
  have htr := fun kl : T × T => (P kl.1.1).exists_transition (P kl.2.1)
  choose Kt rt hKt hrt htr using htr
  have hTT : (Finset.univ : Finset (T × T)).Nonempty := Finset.univ_nonempty
  obtain ⟨L, r₀, hL1, hr₀0, hLge, hr₀le⟩ : ∃ L r₀ : ℝ, 1 ≤ L ∧ 0 < r₀ ∧ (∀ kl, Kt kl ≤ L) ∧
      ∀ kl, r₀ ≤ rt kl := by
    refine ⟨Finset.univ.sup' hTT Kt, Finset.univ.inf' hTT rt, ?_,
      (Finset.lt_inf'_iff _).2 fun kl _ => hrt kl,
      fun kl => Finset.le_sup' Kt (Finset.mem_univ kl),
      fun kl => Finset.inf'_le rt (Finset.mem_univ kl)⟩
    obtain ⟨kl⟩ : Nonempty (T × T) := inferInstance
    exact (hKt kl).trans (Finset.le_sup' Kt (Finset.mem_univ kl))
  have L0 : 0 < L := lt_of_lt_of_le one_pos hL1
  set Λ : ℝ := 128 * L ^ 2 with hΛ
  have Λ1 : 1 ≤ Λ := by
    have : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    linarith
  have Λ0 : 0 < Λ := lt_of_lt_of_le one_pos Λ1
  set R0 : ℝ := min r₀ 1 / (10 * L * Λ ^ q) with hR0
  have R00 : 0 < R0 := div_pos (lt_min hr₀0 one_pos) (by positivity)
  set R : ℕ → ℝ := fun i => R0 * Λ ^ i with hR
  have Rpos : ∀ i, 0 < R i := fun i => mul_pos R00 (pow_pos Λ0 _)
  have R0le : ∀ i, R0 ≤ R i := fun i => le_mul_of_one_le_right R00.le (one_le_pow₀ Λ1)
  have Rq : ∀ i ≤ q, R i ≤ min r₀ 1 / (10 * L) := by
    intro i hi
    have a : R i ≤ R0 * Λ ^ q := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Λ1 hi) R00.le
    refine a.trans_eq ?_
    have b : Λ ^ q ≠ 0 := (pow_pos Λ0 _).ne'
    rw [hR0]
    field_simp
  have Rr : ∀ i ≤ q, R i ≤ r₀ ∧ R i ≤ 1 / 10 := by
    intro i hi
    have a := Rq i hi
    have m0 : 0 ≤ min r₀ 1 := (lt_min hr₀0 one_pos).le
    have b : min r₀ 1 / (10 * L) ≤ min r₀ 1 / 10 :=
      div_le_div_of_nonneg_left m0 (by norm_num) (by linarith)
    constructor
    · have d := min_le_left r₀ 1
      linarith
    · have d := min_le_right r₀ 1
      linarith
  have Rstep : ∀ i j, i < j → R i * Λ ≤ R j := by
    intro i j hij
    have a : R0 * Λ ^ (i + 1) ≤ R0 * Λ ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ Λ1 hij) R00.le
    rw [pow_succ, ← mul_assoc] at a
    exact a
  set r : ℝ := 1 / (16 * L) with hr
  have r0 : 0 < r := by positivity
  have r16 : r ≤ 1 / 16 := by
    rw [hr]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set δ₀ : ℝ := R0 * r / 16 with hδ₀
  have δ₀0 : 0 < δ₀ := by positivity
  have hunif : ∀ k : T, ∃ d : ℝ, 0 < d ∧ ∀ w : I × 𝔽, w.2 ∈ discCore q p →
      base w ∈ (P k.1).toFun '' closedBall 0 1 → ∀ w' : I × 𝔽, w'.2 ∈ discCore q p →
        dist w' w ≤ d → base w' ∈ range (P k.1).toFun ∧
          dist ((P k.1).inv (base w')) ((P k.1).inv (base w)) < δ₀ := by
    intro k
    set c := P k.1 with hc
    set E : Set (I × 𝔽) := (univ ×ˢ discCore q p) ∩ base ⁻¹' (c.toFun '' closedBall 0 1) with hE
    have Ec : IsCompact E := by
      refine (isCompact_univ.prod hdc).of_isClosed_subset ?_ inter_subset_left
      exact (hb0c.mono (prod_mono_right hKU)).preimage_isClosed_of_isClosed
        (isCompact_univ.prod hdc).isClosed
        ((isCompact_closedBall _ _).image c.contMDiff.continuous).isClosed
    set G : Set (I × 𝔽) := (univ ×ˢ U) ∩ base ⁻¹' range c.toFun with hG
    have Go : IsOpen G := bopen _ c.isOpen_range
    have EG : E ⊆ G := fun w hw => ⟨⟨mem_univ _, hKU hw.1.2⟩, image_subset_range _ _ hw.2⟩
    obtain ⟨d, hd, hsub⟩ := Ec.exists_cthickening_subset_open Go EG
    have fc : ContinuousOn (fun w => c.inv (base w)) (cthickening d E) :=
      c.contMDiffOn_inv.continuousOn.comp (hb0c.mono fun w hw => (hsub hw).1)
        fun w hw => (hsub hw).2
    obtain ⟨d', hd', huc⟩ := Metric.uniformContinuousOn_iff.1
      (Ec.cthickening.uniformContinuousOn_of_continuous fc) δ₀ δ₀0
    refine ⟨min d (d' / 2), lt_min hd (half_pos hd'), fun w hw hwc w' _ hww => ?_⟩
    have wE : w ∈ E := ⟨⟨mem_univ _, hw⟩, hwc⟩
    have w'c : w' ∈ cthickening d E :=
      mem_cthickening_of_dist_le _ _ _ _ wE (hww.trans (min_le_left _ _))
    have wc : w ∈ cthickening d E := self_subset_cthickening _ wE
    have h5 : dist w' w < d' := lt_of_le_of_lt (hww.trans (min_le_right _ _)) (half_lt_self hd')
    exact ⟨(hsub w'c).2, huc w' w'c w wc h5⟩
  choose dk hdk hunif using hunif
  set d : ℝ := Finset.univ.inf' (Finset.univ_nonempty (α := T)) dk with hd
  have d0 : 0 < d := (Finset.lt_inf'_iff _).2 fun k _ => hdk k
  have dle : ∀ k, d ≤ dk k := fun k => Finset.inf'_le dk (Finset.mem_univ k)
  obtain ⟨s, hs, hsδ, hsd⟩ : ∃ s : ℝ, 0 < s ∧ s * (q + 1) < δ / 2 ∧ s * (q + 1) ≤ d := by
    have hq1 : (0 : ℝ) < q + 1 := by positivity
    have hm : 0 < min (δ / 2) d := lt_min (by linarith) d0
    refine ⟨min (δ / 2) d / (2 * (q + 1)), div_pos hm (by positivity), ?_, ?_⟩
    all_goals
      have h1 : min (δ / 2) d / (2 * (q + 1)) * (q + 1) = min (δ / 2) d / 2 := by field_simp
      rw [h1]
    · linarith [min_le_left (δ / 2) d]
    · linarith [min_le_right (δ / 2) d]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / d)
  have N1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have Nd : 1 / ((N : ℝ) + 1) ≤ d := by
    rw [div_le_iff₀ N1]
    rw [div_lt_iff₀ d0] at hN
    nlinarith
  set τ : ℕ → I := fun j => projIcc 0 1 zero_le_one ((j : ℝ) / (N + 1)) with hτ
  have τv : ∀ j ≤ N + 1, ((τ j : I) : ℝ) = j / (N + 1) := by
    intro j hj
    have a : (j : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one N1).2 ?_⟩
      exact_mod_cast hj
    change ((projIcc (0 : ℝ) 1 zero_le_one ((j : ℝ) / (N + 1)) : I) : ℝ) = _
    rw [projIcc_of_mem zero_le_one a]
  have τstep : ∀ j ≤ N, ((τ (j + 1) : I) : ℝ) = τ j + 1 / (N + 1) := by
    intro j hj
    rw [τv _ (by omega), τv _ (by omega), Nat.cast_add, Nat.cast_one, add_div]
  have τ0 : τ 0 = 0 := Subtype.ext (by
    rw [τv 0 (by omega), Nat.cast_zero, zero_div]
    rfl)
  have τ1 : τ (N + 1) = 1 := Subtype.ext (by
    rw [τv _ le_rfl, Nat.cast_add, Nat.cast_one, div_self N1.ne']
    rfl)
  have τm : ∀ j ≤ N, τ j < τ (j + 1) := by
    intro j hj
    change ((τ j : I) : ℝ) < (τ (j + 1) : I)
    rw [τstep j hj]
    have : (0 : ℝ) < 1 / (N + 1) := by positivity
    linarith
  have hdim : ∀ σf : GridFace q, σf.dim ≤ q := fun σf =>
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  have hcenter : ∀ σf : GridFace q, σf.center s ∈ σf.set s := fun σf =>
    σf.inner_subset ((GridFace.center_mem hs.le σf).resolve_right hs.ne')
  have hcore : ∀ σf : GridFace q, σf.set s ⊆ closedBall 0 1 → ∀ y ∈ σf.set s,
      ((y, 0) : 𝔽) ∈ discCore q p := fun σf hσ y hy => ⟨hσ hy, rfl⟩
  have near : ∀ (t t' : I) (y y' : 𝔼 q) (σf : GridFace q), y ∈ σf.set s → y' ∈ σf.set s →
      dist (t' : ℝ) t ≤ 1 / (N + 1) → ∀ k : T,
        dist ((t', ((y', 0) : 𝔽)) : I × 𝔽) (t, (y, 0)) ≤ dk k := by
    intro t t' y y' σf hy hy' ht k
    rw [Prod.dist_eq]
    refine max_le ((ht.trans Nd).trans (dle k)) ?_
    change dist ((y', 0) : 𝔽) (y, 0) ≤ dk k
    rw [dist_prod_same_right]
    exact ((GridFace.dist_le hs.le hy' hy).trans hsd).trans (dle k)
  have hidx : ∀ (σf : GridFace q) (j : ℕ), ∃ k : T, σf.set s ⊆ closedBall 0 1 →
      b0 (τ j) (σf.center s, 0) ∈ (P k.1).toFun '' ball 0 1 := by
    intro σf j
    by_cases hσ : σf.set s ⊆ closedBall 0 1
    · obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (hT (show (τ j, ((σf.center s, 0) : 𝔽)) ∈
        univ ×ˢ discCore q p from ⟨mem_univ _, hcore σf hσ _ (hcenter σf)⟩))
      exact ⟨⟨y, hy⟩, fun _ => h.2⟩
    · exact ⟨Classical.arbitrary T, fun h => absurd h hσ⟩
  choose kf hkf using hidx
  set a : GridFace q → ℕ → 𝔼 n := fun σf j => (P (kf σf j).1).inv (b0 (τ j) (σf.center s, 0))
    with ha
  have av : ∀ σf j, σf.set s ⊆ closedBall 0 1 → ‖a σf j‖ < 1 ∧
      (P (kf σf j).1).toFun (a σf j) = b0 (τ j) (σf.center s, 0) := by
    intro σf j hσ
    obtain ⟨z, hz, e⟩ := hkf σf j hσ
    have f : a σf j = z := by
      change (P (kf σf j).1).inv (b0 (τ j) (σf.center s, 0)) = z
      rw [← e, (P (kf σf j).1).left_inv]
    rw [f]
    exact ⟨mem_ball_zero_iff.1 hz, e⟩
  set c : GridFace q → ℕ → Parametrisation n M := fun σf j =>
    (P (kf σf j).1).ball (a σf j) (Rpos σf.dim) with hc
  have close : ∀ (σf : GridFace q), σf.set s ⊆ closedBall 0 1 → ∀ (j : ℕ) (t : I),
      dist (t : ℝ) (τ j : I) ≤ 1 / (N + 1) → ∀ (τf : GridFace q), τf.set s ⊆ σf.set s →
      ∀ y ∈ τf.set s, b0 t (y, 0) ∈ range (P (kf σf j).1).toFun ∧
        dist ((P (kf σf j).1).inv (b0 t (y, 0))) (a σf j) < δ₀ := by
    intro σf hσ j t ht τf hsub y hy
    refine hunif (kf σf j) (τ j, (σf.center s, 0)) (hcore σf hσ _ (hcenter σf))
      (image_mono ball_subset_closedBall (hkf σf j hσ)) (t, (y, 0))
      (hcore σf hσ _ (hsub hy)) ?_
    exact near (τ j) t (σf.center s) y σf (hcenter σf) (hsub hy) ht (kf σf j)
  refine ⟨s, N, τ, c, r, hs, hsδ, r0, r16.trans (by norm_num), τ0, τ1, τm, ?_, ?_, ?_⟩
  · intro σf hσ j hj t ht y hy
    have td : dist (t : ℝ) (τ j : I) ≤ 1 / (N + 1) := by
      have a1 : ((τ j : I) : ℝ) ≤ t := ht.1
      have a2 : (t : ℝ) ≤ (τ (j + 1) : I) := ht.2
      rw [τstep j hj] at a2
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ 1 / (N + 1) by positivity]
    obtain ⟨h1, h2⟩ := close σf hσ j t td σf Subset.rfl y hy
    refine Parametrisation.subset_image_ball (P (kf σf j).1) (a σf j) (Rpos σf.dim)
      (by positivity : 0 < r / 2) (by linarith) ⟨_, ?_, (P (kf σf j).1).right_inv h1⟩
    rw [mem_closedBall]
    refine h2.le.trans ?_
    have b := mul_le_mul_of_nonneg_right (R0le σf.dim) r0.le
    have e : R σf.dim * (r / 2) / 2 = R σf.dim * r / 4 := by ring
    rw [e, hδ₀]
    have f : 0 ≤ R0 * r := by positivity
    linarith
  · intro σf τf hσ hτ hsub hne j hj j' hj' hjj hjj' w hw
    have hdimlt : σf.dim < τf.dim := by
      refine Finset.card_lt_card (lt_of_le_of_ne (GridFace.dim_le_of_subset hs hsub) fun h => ?_)
      exact hne (GridFace.eq_of_subset hs hsub h)
    rw [hc, Parametrisation.range_ball] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    set k := kf τf j with hk
    set k' := kf σf j' with hk'
    have td : dist (τ j' : ℝ) (τ j : I) ≤ 1 / (N + 1) := by
      rw [τv _ (by omega), τv _ (by omega), Real.dist_eq, div_sub_div_same, abs_div,
        abs_of_pos N1]
      refine div_le_div_of_nonneg_right ?_ N1.le
      rw [abs_le]
      have a1 : (j : ℝ) ≤ j' + 1 := by exact_mod_cast hjj
      have a2 : (j' : ℝ) ≤ j + 1 := by exact_mod_cast hjj'
      constructor <;> linarith
    obtain ⟨h1, h2⟩ := close τf hτ j (τ j') td σf hsub (σf.center s) (hcenter σf)
    obtain ⟨a'1, a'2⟩ := av σf j' hσ
    set p' := b0 (τ j') (σf.center s, 0) with hp'
    have δR : δ₀ ≤ R τf.dim / (256 * L) := by
      have e : δ₀ = R0 / (256 * L) := by
        rw [hδ₀, hr]
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (R0le _) (by positivity)
    have δ1 : δ₀ ≤ 1 := by
      have b := (Rr τf.dim (hdim τf)).2
      have d : R τf.dim / (256 * L) ≤ R τf.dim := div_le_self (Rpos _).le (by linarith)
      linarith
    have m2 : p' ∈ (P k.1).toFun '' closedBall 0 2 := by
      refine ⟨(P k.1).inv p', mem_closedBall_zero_iff.2 ?_, (P k.1).right_inv h1⟩
      have b := norm_le_norm_add_norm_sub' ((P k.1).inv p') (a τf j)
      rw [← dist_eq_norm] at b
      have d := (av τf j hτ).1
      have e : dist ((P k.1).inv p') (a τf j) < δ₀ := h2
      linarith
    have a'm : a σf j' ∈ closedBall (0 : 𝔼 n) 2 :=
      mem_closedBall_zero_iff.2 (by linarith)
    have zr : dist z (a σf j') ≤ rt (k', k) := by
      refine (mem_ball.1 hz).le.trans (((Rr _ (hdim σf)).1).trans (hr₀le _))
    obtain ⟨g1, g2⟩ := htr (k', k) (a σf j') a'm (by rw [a'2]; exact m2) z zr
    rw [a'2] at g2
    refine Parametrisation.subset_image_ball (P k.1) (a τf j) (Rpos τf.dim)
      (by positivity : 0 < r / 2) (by linarith) ⟨_, ?_, (P k.1).right_inv g1⟩
    rw [mem_closedBall]
    have t1 := dist_triangle ((P k.1).inv ((P k'.1).toFun z)) ((P k.1).inv p') (a τf j)
    have t2 : dist ((P k.1).inv ((P k'.1).toFun z)) ((P k.1).inv p') ≤ L * R σf.dim :=
      g2.trans (mul_le_mul (hLge _) (mem_ball.1 hz).le dist_nonneg L0.le)
    have t3 : L * R σf.dim ≤ R τf.dim / (128 * L) := by
      have b := Rstep _ _ hdimlt
      rw [le_div_iff₀ (by positivity)]
      calc L * R σf.dim * (128 * L) = R σf.dim * Λ := by rw [hΛ]; ring
        _ ≤ R τf.dim := b
    have e : R τf.dim * (r / 2) / 2 = R τf.dim / (64 * L) := by
      rw [hr]
      field_simp
      ring
    have f : R τf.dim / (128 * L) + R τf.dim / (256 * L) ≤ R τf.dim / (64 * L) := by
      have g : 0 ≤ R τf.dim / (256 * L) := div_nonneg (Rpos _).le (by positivity)
      have h128 : R τf.dim / (128 * L) = 2 * (R τf.dim / (256 * L)) := by
        field_simp
        ring
      have h64 : R τf.dim / (64 * L) = 4 * (R τf.dim / (256 * L)) := by
        field_simp
        ring
      linarith
    have h2' : dist ((P k.1).inv p') (a τf j) < δ₀ := h2
    rw [e]
    linarith
  · intro σf hσ j hj w hw
    have w' := Parametrisation.image_ball_subset (P (kf σf j).1) (a σf j) (Rpos σf.dim) r hw
    obtain ⟨z, hz, rfl⟩ := w'
    set k := kf σf j with hk
    set k' := kf σf (j + 1) with hk'
    have td : dist (τ j : ℝ) (τ (j + 1) : I) ≤ 1 / (N + 1) := by
      rw [τstep j (by omega), Real.dist_eq, abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ 1 / (N + 1) by positivity]
    obtain ⟨h1, h2⟩ := close σf hσ (j + 1) (τ j) td σf Subset.rfl (σf.center s) (hcenter σf)
    obtain ⟨a1, a2⟩ := av σf j hσ
    set p₀ := b0 (τ j) (σf.center s, 0) with hp₀
    have δR : δ₀ ≤ R σf.dim / 16 := by
      have b := mul_le_mul (R0le σf.dim) r16 r0.le (Rpos _).le
      have d : δ₀ ≤ R σf.dim * (1 / 16) / 16 := by
        rw [hδ₀]
        exact div_le_div_of_nonneg_right b (by norm_num)
      have e := (Rpos σf.dim).le
      linarith
    have m2 : p₀ ∈ (P k'.1).toFun '' closedBall 0 2 := by
      refine ⟨(P k'.1).inv p₀, mem_closedBall_zero_iff.2 ?_, (P k'.1).right_inv h1⟩
      have b := norm_le_norm_add_norm_sub' ((P k'.1).inv p₀) (a σf (j + 1))
      rw [← dist_eq_norm] at b
      have d := (av σf (j + 1) hσ).1
      have e : dist ((P k'.1).inv p₀) (a σf (j + 1)) < δ₀ := h2
      have f := (Rr σf.dim (hdim σf)).2
      linarith
    have am : a σf j ∈ closedBall (0 : 𝔼 n) 2 := mem_closedBall_zero_iff.2 (by linarith)
    have zr : dist z (a σf j) ≤ rt (k, k') := by
      have b := mem_closedBall.1 hz
      have d : R σf.dim * r ≤ R σf.dim := mul_le_of_le_one_right (Rpos _).le (by linarith)
      exact b.trans (d.trans (((Rr _ (hdim σf)).1).trans (hr₀le _)))
    obtain ⟨g1, g2⟩ := htr (k, k') (a σf j) am (by rw [a2]; exact m2) z zr
    rw [a2] at g2
    refine Parametrisation.subset_image_ball (P k'.1) (a σf (j + 1)) (Rpos σf.dim)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ⟨_, ?_, (P k'.1).right_inv g1⟩
    rw [mem_closedBall]
    have t1 := dist_triangle ((P k'.1).inv ((P k.1).toFun z)) ((P k'.1).inv p₀) (a σf (j + 1))
    have t2 : dist ((P k'.1).inv ((P k.1).toFun z)) ((P k'.1).inv p₀) ≤ R σf.dim / 16 := by
      have b := g2.trans (mul_le_mul (hLge _) (mem_closedBall.1 hz) dist_nonneg L0.le)
      have e : L * (R σf.dim * r) = R σf.dim / 16 := by
        rw [hr]
        field_simp
      rwa [e] at b
    have h2' : dist ((P k'.1).inv p₀) (a σf (j + 1)) < δ₀ := h2
    have e := (Rpos σf.dim).le
    linarith

end Novikov.WallSurgery
