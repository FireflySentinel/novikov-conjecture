module

public import Novikov.WallSurgery.Immersion.CellFamily

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Novikov.Serre Novikov.WallSurgery.Smale
open scoped ContDiff unitInterval Manifold

namespace Novikov.WallSurgery

theorem exists_thickening_of_lift {i n : ℕ} (hin : i < n)
    {h b : I → 𝔼 n → 𝔼 n} {L : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n} {g₀ : 𝔼 n → 𝔼 n} {A U : Set (𝔼 n)}
    (hA : IsOpen A) (hrim : roundRim i n ⊆ A) (hU : IsOpen U) (hcore : roundCore i n ⊆ U)
    (hh : SmoothFamily h A) (hhi : ∀ t, ∀ x ∈ A, Injective (fderiv ℝ (h t) x))
    (hL : ContinuousOn (fun w : I × 𝔼 n => L w.1 w.2) (univ ×ˢ U))
    (hLi : ∀ t, ∀ x ∈ U, Injective (L t x))
    (hbh : ∀ t, ∀ x ∈ A ∩ U, b t x = h t x ∧ L t x = fderiv ℝ (h t) x)
    (hg₀ : ContDiff ℝ ∞ g₀) (h0 : ∀ x ∈ U, b 0 x = g₀ x ∧ L 0 x = fderiv ℝ g₀ x) :
    ∃ (Ωg : Set (𝔼 n)) (G : I → 𝔼 n → 𝔼 n),
      IsOpen Ωg ∧ (∀ u : 𝔼 i, ‖u‖ ≤ 1 → coordinateInclusion i n u ∈ Ωg) ∧ SmoothFamily G Ωg ∧
      G 0 = g₀ ∧ (∀ t (y : Disk i), Injective (fderiv ℝ (G t) (coordinateInclusion i n y))) ∧
      ∀ t (x : Sphere i), G t (coordinateInclusion i n x) = h t (coordinateInclusion i n x) ∧
        fderiv ℝ (G t) (coordinateInclusion i n x) =
          fderiv ℝ (h t) (coordinateInclusion i n x) := by
  classical
  set ι := coordinateInclusion i n with hι
  set π := prCoords hin.le with hπ
  set N := cellNormal i n hin.le with hN
  have hπι : ∀ u, π (ι u) = u := prCoords_coordinateInclusion hin.le
  have hNι : ∀ u, N (ι u) = 0 := cellNormal_coordinateInclusion hin.le
  have hsplit : ∀ x, ι (π x) + N x = x := add_cellNormal hin.le
  have hNN : ∀ x, N (N x) = N x := fun x => by
    change N x - ι (π (N x)) = N x
    have h2 : π (N x) = 0 := by
      change π (x - ι (π x)) = 0
      rw [map_sub, hπι, sub_self]
    rw [h2, map_zero, sub_zero]
  have hπN : ∀ x, π (N x) = 0 := fun x => by
    change π (x - ι (π x)) = 0
    rw [map_sub, hπι, sub_self]
  have hπn1 : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun x =>
    (norm_prCoords_le hin.le x).trans_eq (one_mul _).symm
  have hNn : ‖N‖ ≤ 1 := N.opNorm_le_bound zero_le_one fun x =>
    (norm_cellNormal_le hin.le x).trans_eq (one_mul _).symm
  have hcoreU : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ι y ∈ U := fun y hy =>
    hcore ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩
  have hrimA : ∀ y : 𝔼 i, ‖y‖ = 1 → ι y ∈ A := fun y hy =>
    hrim ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  have hat : ∀ t, ∀ x ∈ A, ContDiffAt ℝ ∞ (h t) x := fun t x hx => hh.contDiffAt t x hx
  set Ωi : Set (𝔼 i) := ι ⁻¹' (A ∩ U) with hΩi
  have hΩio : IsOpen Ωi := (hA.inter hU).preimage ι.continuous
  have hSΩi : sphere (0 : 𝔼 i) 1 ⊆ Ωi := fun y hy => by
    have h1 := mem_sphere_zero_iff_norm.1 hy
    exact ⟨hrimA y h1, hcoreU y h1.le⟩
  set F : I → 𝔼 i → 𝔼 n := fun t y => h t (ι y) with hF
  have hFs : SmoothFamily F Ωi :=
    hh.comp (SmoothFamily.of_contDiff ι.contDiff) fun _ y hy => hy.1
  have hDF : ∀ t, ∀ y ∈ Ωi, ∀ w, fderiv ℝ (F t) y w = fderiv ℝ (h t) (ι y) (ι w) := by
    intro t y hy w
    have h1 := fderiv_comp y ((hat t _ hy.1).differentiableAt (by simp)) ι.differentiableAt
    change fderiv ℝ (h t ∘ ι) y w = _
    rw [h1, ContinuousLinearMap.comp_apply, ι.fderiv]
  have hDhc : ContinuousOn (fun w : I × 𝔼 n => fderiv ℝ (h w.1) w.2) (univ ×ˢ A) :=
    hh.fderiv.continuousOn_eval
  set ψ : I → Sphere i → 𝔼 n →L[ℝ] 𝔼 n := fun t x => fderiv ℝ (h t) (ι x) with hψ
  have hψc : Continuous fun w : I × Sphere i => ψ w.1 w.2 :=
    hDhc.comp_continuous (f := fun w : I × Sphere i => (w.1, ι w.2))
      (continuous_fst.prodMk (ι.continuous.comp (continuous_subtype_val.comp continuous_snd)))
      fun w => ⟨mem_univ _, (hSΩi w.2.2).1⟩
  have hψi : ∀ t x, Injective (ψ t x) := fun t x => hhi t _ (hSΩi x.2).1
  obtain ⟨Y, hY⟩ := exists_germData F hSΩi hFs ψ hin hψc hψi
    fun t x w => hDF t x (hSΩi x.2) w
  have hge : ∀ (g : 𝔼 n → 𝔼 n), ContDiff ℝ ∞ g → ∀ e : I,
      (∀ x ∈ U, b e x = g x ∧ L e x = fderiv ℝ g x) → ∃ z : TransversalDisk i n n,
        transversalRestriction z = Y e ∧ (∀ x : Disk i, z.1.2.1 x = L e (ι x)) ∧
          ∀ x : Disk i, z.1.1 x = g (ι x) := by
    intro g hg e he
    have hgι : ContDiff ℝ ∞ (g ∘ ι) := hg.comp ι.contDiff
    have hDg : ∀ y, fderiv ℝ (g ∘ ι) y = fderiv ℝ g (ι y) ∘L ι := fun y => by
      rw [fderiv_comp y (hg.differentiable (by simp) _) ι.differentiableAt, ι.fderiv]
    have hLD : ∀ x : Disk i, L e (ι x) = fderiv ℝ g (ι x) := fun x =>
      (he _ (hcoreU _ (mem_closedBall_zero_iff.1 x.2))).2
    have hgi : ∀ y ∈ closedBall (0 : 𝔼 i) 1, Injective (fderiv ℝ (g ∘ ι) y) := by
      intro y hy
      have hyU := hcoreU y (mem_closedBall_zero_iff.1 hy)
      rw [hDg, ← (he _ hyU).2]
      refine (hLi e _ hyU).comp fun a c hac => ?_
      rw [← hπι a, ← hπι c]
      exact congrArg π hac
    set zd : DiskImm i n := ⟨fun x => g (ι x), g ∘ ι, hgι, fun _ => rfl, hgi⟩ with hzd
    have hzderiv : ∀ x : Disk i, zd.deriv x = fderiv ℝ g (ι x) ∘L ι := fun x => by
      rw [zd.deriv_eq_fderiv hgι (fun _ => rfl) x, hDg]
    have hLc : Continuous fun x : Disk i => L e (ι x) :=
      hL.comp_continuous (f := fun x : Disk i => (e, ι x))
        (continuous_const.prodMk (ι.continuous.comp continuous_subtype_val))
        fun x => ⟨mem_univ _, hcoreU _ (mem_closedBall_zero_iff.1 x.2)⟩
    let z : TransversalDisk i n n := ⟨(zd, ⟨⟨fun x => L e (ι x), hLc⟩, fun x =>
      hLi e _ (hcoreU _ (mem_closedBall_zero_iff.1 x.2))⟩), fun x => by
        change L e (ι x) ∘L ι = zd.deriv x
        rw [hzderiv, hLD]⟩
    refine ⟨z, ?_, fun _ => rfl, fun _ => rfl⟩
    refine TransversalSphere.ext_of_data _ _ ?_ fun x => ?_
    · change (fun x : Sphere i => g (ι x)) = (Y e).1.1.g
      rw [(hY e).1]
      funext x
      have hx : ι x ∈ A ∩ U := hSΩi x.2
      exact (he _ hx.2).1.symm.trans (hbh e _ hx).1
    · change L e (ι x) = (Y e).1.2.1 x
      rw [(hY e).2 x]
      exact (hbh e _ (hSΩi x.2)).2
  obtain ⟨z₀, hz₀, hz₀L, hz₀g⟩ := hge g₀ hg₀ 0 h0
  obtain ⟨K, hK, hK0⟩ := isSerreFibration_transversalRestriction (k := i) (q := n) (n := n) hin
    0 (ContinuousMap.const _ z₀) (Y.comp ContinuousMap.snd) fun _ => hz₀.symm
  set Z : C(I, TransversalDisk i n n) :=
    K.comp ⟨fun t => (fun j => j.elim0, t), continuous_const.prodMk continuous_id⟩ with hZ
  have hZr : ∀ t, transversalRestriction (Z t) = Y t := fun t => hK _
  have hZ0 : Z 0 = z₀ := hK0 _
  set zd : I → DiskImm i n := fun t => (Z t).1.1 with hzd
  have hzdc : Continuous zd :=
    continuous_fst.comp (continuous_subtype_val.comp Z.continuous)
  have hφc : Continuous fun w : I × Disk i => (Z w.1).1.2.1 w.2 :=
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (Z.continuous.comp continuous_fst)))).eval continuous_snd
  set φ : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun w => (Z w.1).1.2.1 w.2, hφc⟩ with hφ
  have hφi : ∀ w, Injective (φ w) := fun w => (Z w.1).1.2.2 w.2
  have hφι : ∀ t (y : Disk i), φ (t, y) ∘L ι = (zd t).deriv y := fun t y => (Z t).2 y
  have hzg : ∀ t (x : Sphere i), zd t (sphereToDisk x) = h t (ι x) := by
    intro t x
    have h1 := congrArg (fun w : TransversalSphere i n n => w.1.1.g x) (hZr t)
    change zd t (sphereToDisk x) = (Y t).1.1.g x at h1
    rw [h1, (hY t).1]
  have hzψ : ∀ t (x : Sphere i), φ (t, sphereToDisk x) = fderiv ℝ (h t) (ι x) := by
    intro t x
    have h1 := congrArg (fun w : TransversalSphere i n n => w.1.2.1 x) (hZr t)
    change φ (t, sphereToDisk x) = (Y t).1.2.1 x at h1
    rw [h1, (hY t).2 x]
  have : CompactSpace (Disk i) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨ε, hε, hεi⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ (y : I × Disk i) (M : 𝔼 n →L[ℝ] 𝔼 n), ‖M‖ < ε →
      Injective ⇑(φ y + M : 𝔼 n →L[ℝ] 𝔼 n) := by
    have h1 : ∀ᶠ M in 𝓝 (0 : 𝔼 n →L[ℝ] 𝔼 n), ∀ y ∈ (univ : Set (I × Disk i)),
        Injective ⇑(φ y + M : 𝔼 n →L[ℝ] 𝔼 n) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun p : (𝔼 n →L[ℝ] 𝔼 n) × (I × Disk i) => φ p.2 + p.1 :=
        (φ.continuous.comp continuous_snd).add continuous_fst
      refine hc.continuousAt.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      change Injective ⇑(φ y + 0 : 𝔼 n →L[ℝ] 𝔼 n)
      rw [add_zero]
      exact hφi y
    obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun y M hM => hb' (by rwa [dist_zero_right]) y (mem_univ _)⟩
  obtain ⟨r₀, hr₀0, hr₀1, hr₀⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 2 ∧
      ∀ y : 𝔼 i, 1 - r₀ ≤ ‖y‖ → ‖y‖ ≤ 1 + r₀ → y ∈ Ωi := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : 𝔼 i) 1).exists_cthickening_subset_open hΩio hSΩi
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun y h1 h2 => hsub ?_⟩
    have h3 := min_le_left δ (1 / 4)
    have h4 := min_le_right δ (1 / 4)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h1
      linarith
    refine mem_cthickening_of_dist_le y (‖y‖⁻¹ • y) δ _
      (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hy0)) ?_
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have h5 : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
    have h6 : ‖y - ‖y‖⁻¹ • y‖ = |‖y‖ - 1| := by
      rw [h5, norm_smul, Real.norm_eq_abs]
      nth_rewrite 2 [← abs_of_pos hn]
      rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hn.ne']
    rw [dist_eq_norm, h6]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hzs : SmoothFamily (fun t => (zd t).ext) (closedBall (0 : 𝔼 i) 1) := smoothFamily_ext hzdc
  have hFD : ∀ t, ∀ y ∈ Ωi, DifferentiableAt ℝ (F t) y := fun t y hy =>
    (hFs.contDiffAt t y hy).differentiableAt (by simp)
  have hzD : ∀ t (y : 𝔼 i), DifferentiableAt ℝ (zd t).ext y := fun t y =>
    (zd t).contDiff_ext.differentiable (by simp) y
  obtain ⟨Cκ, hCκ0, hCκ⟩ := norm_fderiv_rimCutoff_le (k := i)
  set ε' : ℝ := ε / 4 / (1 + 2 * Cκ) with hε'
  have hC1 : (0 : ℝ) < 1 + 2 * Cκ := by linarith
  have hε'0 : 0 < ε' := div_pos (by linarith) hC1
  obtain ⟨η, hη0, hη1, hηr, hηd⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 2 * η ≤ r₀ ∧
      ∀ t, ∀ y : 𝔼 i, ‖y‖ ≤ 1 → 1 - 2 * η ≤ ‖y‖ → y ∈ Ωi ∧
        ‖fderiv ℝ (F t) y - fderiv ℝ (zd t).ext y‖ ≤ ε' ∧
          ‖F t y - (zd t).ext y‖ ≤ ε' * (2 * η) := by
    have hsph : ∀ t, ∀ x : Sphere i, F t x = (zd t).ext x ∧
        fderiv ℝ (F t) x = fderiv ℝ (zd t).ext x := by
      intro t x
      refine ⟨((hzg t x).symm.trans ((zd t).ext_apply (sphereToDisk x)).symm), ?_⟩
      have h1 : fderiv ℝ (zd t).ext x = φ (t, sphereToDisk x) ∘L ι := (hφι t (sphereToDisk x)).symm
      rw [h1, hzψ]
      ext1 u
      exact hDF t x (hSΩi x.2) u
    obtain ⟨δ₁, hδ₁, hsub⟩ :=
      (isCompact_sphere (0 : 𝔼 i) 1).exists_cthickening_subset_open hΩio hSΩi
    set K : Set (𝔼 i) := closedBall 0 1 ∩ cthickening δ₁ (sphere 0 1) with hK
    have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_cthickening
    set dD : I × 𝔼 i → 𝔼 i →L[ℝ] 𝔼 n := fun w =>
      fderiv ℝ (F w.1) w.2 - fderiv ℝ (zd w.1).ext w.2 with hdD
    have hdc : ContinuousOn dD (univ ×ˢ K) :=
      (hFs.fderiv.continuousOn_eval.mono (prod_mono_right fun y hy => hsub hy.2)).sub
        (hzs.fderiv.continuousOn_eval.mono (prod_mono_right inter_subset_left))
    obtain ⟨δu, hδu, huc⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_univ.prod hKc).uniformContinuousOn_of_continuous hdc) ε' hε'0
    obtain ⟨η, hη0, hη1, hηδ, hηu, hηr⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 2 * η ≤ δ₁ ∧
        2 * η < δu ∧ 2 * η ≤ r₀ := by
      refine ⟨min (min (1 / 4) (δ₁ / 2)) (min (δu / 3) (r₀ / 2)), lt_min (lt_min (by norm_num)
        (by linarith)) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_, ?_⟩
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · linarith [min_le_left (min (1 / 4) (δ₁ / 2)) (min (δu / 3) (r₀ / 2)),
          min_le_right (1 / 4 : ℝ) (δ₁ / 2)]
      · linarith [min_le_right (min (1 / 4) (δ₁ / 2)) (min (δu / 3) (r₀ / 2)),
          min_le_left (δu / 3) (r₀ / 2)]
      · linarith [min_le_right (min (1 / 4) (δ₁ / 2)) (min (δu / 3) (r₀ / 2)),
          min_le_right (δu / 3) (r₀ / 2)]
    refine ⟨η, hη0, hη1, hηr, fun t y hy1 hy2 => ?_⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hy2
      linarith
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    set p : 𝔼 i := ‖y‖⁻¹ • y with hp
    have hp1 : ‖p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy0
    have hpS : p ∈ sphere (0 : 𝔼 i) 1 := mem_sphere_zero_iff_norm.2 hp1
    have hyp : y = ‖y‖ • p := (smul_inv_smul₀ hn.ne' y).symm
    have hseg : ∀ q ∈ segment ℝ p y, q ∈ K ∧ dist q p ≤ 2 * η := by
      intro q hq
      have h1 : q ∈ closedBall (0 : 𝔼 i) 1 := (convex_closedBall (0 : 𝔼 i) 1).segment_subset
        (mem_closedBall_zero_iff.2 hp1.le) (mem_closedBall_zero_iff.2 hy1) hq
      have h2 : dist q p ≤ 2 * η := by
        have h3 : dist y p ≤ 2 * η := by
          have h4 : y - p = (‖y‖ - 1) • p := by
            conv_lhs => arg 1; rw [hyp]
            rw [sub_smul, one_smul]
          rw [dist_eq_norm, h4, norm_smul, hp1, mul_one, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]
          linarith
        have h5 := (convex_closedBall p (2 * η)).segment_subset
          (mem_closedBall_self (by linarith)) (mem_closedBall.2 h3) hq
        exact mem_closedBall.1 h5
      exact ⟨⟨h1, mem_cthickening_of_dist_le _ p _ _ hpS (h2.trans hηδ)⟩, h2⟩
    have hbound : ∀ q ∈ segment ℝ p y, ‖dD (t, q)‖ ≤ ε' := by
      intro q hq
      obtain ⟨h1, h2⟩ := hseg q hq
      have h3 : dD (t, p) = 0 := sub_eq_zero.2 (hsph t ⟨p, hpS⟩).2
      have hpK : p ∈ K := (hseg p (left_mem_segment ℝ p y)).1
      have h4 := huc (t, q) ⟨mem_univ _, h1⟩ (t, p) ⟨mem_univ _, hpK⟩ (by
        rw [dist_prod_same_left]
        exact h2.trans_lt hηu)
      rw [h3, dist_zero_right] at h4
      exact h4.le
    have hyK := (hseg y (right_mem_segment ℝ p y)).1
    refine ⟨hsub hyK.2, hbound y (right_mem_segment ℝ p y), ?_⟩
    have h1 := (convex_segment p y).norm_image_sub_le_of_norm_fderiv_le
      (f := F t - (zd t).ext) (C := ε')
      (fun q hq => (hFD t q (hsub (hseg q hq).1.2)).sub (hzD t q))
      (fun q hq => by
        rw [fderiv_sub (hFD t q (hsub (hseg q hq).1.2)) (hzD t q)]
        exact hbound q hq) (left_mem_segment ℝ p y) (right_mem_segment ℝ p y)
    have h2 : (F t - (zd t).ext) p = 0 := sub_eq_zero.2 (hsph t ⟨p, hpS⟩).1
    rw [h2, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hε'0.le)
    rw [← dist_eq_norm]
    exact (hseg y (right_mem_segment ℝ p y)).2
  set κ : 𝔼 i → ℝ := rimCutoff η with hκ
  have hκs : ContDiff ℝ ∞ κ := contDiff_rimCutoff η
  have hsqle : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ‖y‖ ^ 2 ≤ ‖y‖ := fun y hy => by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hy
  set zf : I → 𝔼 i → 𝔼 n := fun t y => (zd t).ext y + κ y • (F t y - (zd t).ext y) with hzf
  set Ωz : Set (𝔼 i) := ball 0 1 ∪ (Ωi ∩ {y | 1 - η / 2 < ‖y‖}) with hΩz
  have hΩzo : IsOpen Ωz := isOpen_ball.union (hΩio.inter (isOpen_lt continuous_const continuous_norm))
  have hdiskz : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → y ∈ Ωz := by
    intro y hy
    rcases lt_or_eq_of_le hy with h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · refine Or.inr ⟨hSΩi (mem_sphere_zero_iff_norm.2 h), ?_⟩
      change 1 - η / 2 < ‖y‖
      linarith
  have hsq : Continuous fun y : 𝔼 i => ‖y‖ ^ 2 := continuous_norm.pow 2
  have hκ1 : ∀ y : 𝔼 i, 1 - η < ‖y‖ ^ 2 → ∀ t, zf t =ᶠ[𝓝 y] F t := by
    intro y hy t
    filter_upwards [(isOpen_lt continuous_const hsq).mem_nhds hy] with w hw
    have h1 : κ w = 1 := rimCutoff_of_ge hη0 (le_of_lt hw)
    simp only [hzf, h1, one_smul, add_sub_cancel]
  have hκ0 : ∀ y : 𝔼 i, ‖y‖ ^ 2 < 1 - 2 * η → ∀ t, zf t =ᶠ[𝓝 y] (zd t).ext := by
    intro y hy t
    filter_upwards [(isOpen_lt hsq continuous_const).mem_nhds hy] with w hw
    have h1 : κ w = 0 := rimCutoff_of_le hη0 (le_of_lt hw)
    simp only [hzf, h1, zero_smul, add_zero]
  have hzfs : SmoothFamily zf Ωz := by
    refine smoothFamily_of_local fun y hy => ?_
    by_cases h1 : y ∈ ball (0 : 𝔼 i) 1
    · have h1' := mem_ball_zero_iff.1 h1
      by_cases h2 : ‖y‖ ^ 2 < 1 - 2 * η
      · refine ⟨fun t => (zd t).ext, closedBall 0 1, hzs, mem_nhdsWithin_of_mem_nhds
          (Filter.mem_of_superset (isOpen_ball.mem_nhds h1) ball_subset_closedBall), ?_,
          ball_subset_closedBall h1⟩
        filter_upwards [(isOpen_lt hsq continuous_const).mem_nhds h2] with w hw t
        exact (hκ0 w hw t).eq_of_nhds
      · have h3 : y ∈ Ωi := (hηd 0 y h1'.le (by linarith [hsqle y h1'.le, not_lt.1 h2])).1
        refine ⟨zf, Ωi ∩ ball 0 1, ?_, mem_nhdsWithin_of_mem_nhds
          ((hΩio.inter isOpen_ball).mem_nhds ⟨h3, h1⟩), Filter.Eventually.of_forall
          fun _ _ => rfl, h3, h1⟩
        exact (hzs.mono (inter_subset_right.trans ball_subset_closedBall)).add
          ((SmoothFamily.of_contDiff hκs).smul ((hFs.mono inter_subset_left).sub
            (hzs.mono (inter_subset_right.trans ball_subset_closedBall))))
    · have h2 := hy.resolve_left h1
      have h3 : 1 - η < ‖y‖ ^ 2 := by
        have h4 : 1 - η / 2 < ‖y‖ := h2.2
        have h5 : (1 - η / 2) ^ 2 < ‖y‖ ^ 2 :=
          pow_lt_pow_left₀ h4 (by linarith) two_ne_zero
        nlinarith
      refine ⟨F, Ωi, hFs, mem_nhdsWithin_of_mem_nhds (hΩio.mem_nhds h2.1), ?_, h2.1⟩
      filter_upwards [(isOpen_lt continuous_const hsq).mem_nhds h3] with w hw t
      exact (hκ1 w hw t).eq_of_nhds
  have hzfD : ∀ t, ∀ y ∈ Ωz, DifferentiableAt ℝ (zf t) y := fun t y hy =>
    (hzfs.contDiffAt t y hy).differentiableAt (by simp)
  set δz : C(I × Disk i, 𝔼 i →L[ℝ] 𝔼 n) := ⟨fun w => fderiv ℝ (zf w.1) w.2 - (zd w.1).deriv w.2,
    (hzfs.fderiv.continuousOn_eval.comp_continuous (f := fun w : I × Disk i => (w.1, (w.2 : 𝔼 i)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun w => ⟨mem_univ _, hdiskz _ (mem_closedBall_zero_iff.1 w.2.2)⟩).sub
    (DiskImm.continuous_deriv.comp
      ((hzdc.comp continuous_fst).prodMk continuous_snd))⟩ with hδz
  have hδε : ∀ w, ‖δz w‖ ≤ ε / 4 := by
    rintro ⟨t, y⟩
    have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    change ‖fderiv ℝ (zf t) y - fderiv ℝ (zd t).ext y‖ ≤ ε / 4
    by_cases h2 : ‖(y : 𝔼 i)‖ ^ 2 < 1 - 2 * η
    · rw [(hκ0 _ h2 t).fderiv_eq, sub_self, norm_zero]
      linarith
    have h3 : 1 - 2 * η ≤ ‖(y : 𝔼 i)‖ := by linarith [hsqle _ hy1, not_lt.1 h2]
    obtain ⟨h4, h5, h6⟩ := hηd t y hy1 h3
    have h7 : HasFDerivAt (zf t) (fderiv ℝ (zd t).ext y +
        (κ y • (fderiv ℝ (F t) y - fderiv ℝ (zd t).ext y) +
          (fderiv ℝ κ y).smulRight (F t y - (zd t).ext y))) y :=
      (hzD t y).hasFDerivAt.add ((hκs.differentiable (by simp) (y : 𝔼 i)).hasFDerivAt.smul
        ((hFD t y h4).hasFDerivAt.sub (hzD t y).hasFDerivAt))
    rw [h7.fderiv, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    have h8 : ‖κ y • (fderiv ℝ (F t) y - fderiv ℝ (zd t).ext y)‖ ≤ ε' := by
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ κ y from Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans h5
    have h9 : ‖(fderiv ℝ κ y).smulRight (F t y - (zd t).ext y)‖ ≤ Cκ / η * (ε' * (2 * η)) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hCκ η hη0 y hy1) h6 (norm_nonneg _) (div_nonneg hCκ0 hη0.le)
    have h10 : Cκ / η * (ε' * (2 * η)) = 2 * Cκ * ε' := by
      field_simp
    have h11 : ε' * (1 + 2 * Cκ) = ε / 4 := div_mul_cancel₀ _ hC1.ne'
    linarith
  set β : 𝔼 i → ℝ := fun y => radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) *
    radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) with hβ
  have hβ0 : ∀ y : 𝔼 i, ‖y‖ ≤ 1 - r₀ + r₀ / 9 → β y = 0 := fun y hy => by
    have h1 : radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) = 0 := radialStep_of_le (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    simp only [hβ, h1, zero_mul]
  have hβ0' : ∀ y : 𝔼 i, 1 + r₀ - r₀ / 9 ≤ ‖y‖ → β y = 0 := fun y hy => by
    have h1 : radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) = 0 := radialStep_of_le (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    simp only [hβ, h1, mul_zero]
  have hβ1 : ∀ y : 𝔼 i, 1 - r₀ / 3 ≤ ‖y‖ → ‖y‖ ≤ 1 → β y = 1 := fun y hy hy' => by
    have h1 : radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) = 1 := radialStep_of_ge (by
      rw [le_div_iff₀ (by positivity)]
      linarith)
    have h2 : radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) = 1 := radialStep_of_ge (by
      rw [le_div_iff₀ (by positivity)]
      linarith)
    simp only [hβ, h1, h2, mul_one]
  have hβs : ∀ y : 𝔼 i, y ≠ 0 → ContDiffAt ℝ ∞ β y := fun y hy => by
    have hn : ContDiffAt ℝ ∞ (fun y : 𝔼 i => ‖y‖) y := contDiffAt_id.norm ℝ hy
    exact ((contDiff_radialStep (n := ⊤)).contDiffAt.comp y
      ((hn.sub contDiffAt_const).div_const _)).mul
      ((contDiff_radialStep (n := ⊤)).contDiffAt.comp y
        ((contDiffAt_const.sub hn).div_const _))
  have hβz : ∀ y : 𝔼 i, y ∉ Ωi ∨ y = 0 → β =ᶠ[𝓝 y] 0 := by
    intro y hy
    by_cases h1 : ‖y‖ < 1 - r₀ + r₀ / 9
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with w hw
      exact hβ0 w (le_of_lt hw)
    have h2 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h1
      exact h1 (by linarith)
    have hy' : y ∉ Ωi := hy.resolve_right h2
    have h3 : 1 + r₀ < ‖y‖ := by
      by_contra h4
      exact hy' (hr₀ y (by linarith [not_lt.1 h1]) (not_lt.1 h4))
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show 1 + r₀ - r₀ / 9 < ‖y‖ by linarith)] with w hw
    exact hβ0' w (le_of_lt hw)
  set γ : I → 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n := fun t y => β y • (fderiv ℝ (h t) (ι y) ∘L N) with hγ
  have hγs : SmoothFamily γ univ := by
    refine smoothFamily_of_local fun y _ => ?_
    by_cases hy : y ∈ Ωi ∧ y ≠ 0
    · have ho : IsOpen (Ωi ∩ {0}ᶜ) := hΩio.inter isOpen_compl_singleton
      refine ⟨γ, Ωi ∩ {0}ᶜ, ?_, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy),
        Filter.Eventually.of_forall fun _ _ => rfl, hy⟩
      have h1 : SmoothFamily (fun t y => fderiv ℝ (h t) (ι y)) Ωi :=
        hh.fderiv.comp (SmoothFamily.of_contDiff ι.contDiff) fun _ y hy => hy.1
      exact (SmoothFamily.of_contDiffAt fun y hy => hβs y hy.2).smul
        ((h1.mono inter_subset_left).map (t := univ) (φ := fun M : 𝔼 n →L[ℝ] 𝔼 n => M ∘L N)
          (fun _ _ => contDiffAt_id.clm_comp contDiffAt_const) fun _ => mapsTo_univ _ _)
    · have h1 : y ∉ Ωi ∨ y = 0 := by
        rcases not_and_or.1 hy with h | h
        · exact Or.inl h
        · exact Or.inr (not_not.1 h)
      refine ⟨fun _ _ => 0, univ, SmoothFamily.of_contDiff contDiff_const, Filter.univ_mem, ?_,
        mem_univ _⟩
      filter_upwards [hβz y h1] with w hw t
      ext1 u
      change β w • fderiv ℝ (h t) (ι w) (N u) = 0
      rw [show β w = 0 from hw]
      exact zero_smul ℝ _
  have hγN : ∀ t y x, γ t y (N x) = γ t y x := by
    intro t y x
    change β y • fderiv ℝ (h t) (ι y) (N (N x)) = β y • fderiv ℝ (h t) (ι y) (N x)
    rw [hNN]
  set v : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun w => φ w ∘L N - γ w.1 w.2,
    (φ.continuous.clm_comp continuous_const).sub (hγs.continuousOn_eval.comp_continuous
      (f := fun w : I × Disk i => (w.1, (w.2 : 𝔼 i)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun _ => ⟨mem_univ _, mem_univ _⟩)⟩ with hv
  have hvS : ∀ t (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → v (t, y) = 0 := by
    intro t y hy
    have h1 := mem_sphere_zero_iff_norm.1 hy
    have h2 : φ (t, y) = fderiv ℝ (h t) (ι y) := hzψ t ⟨y, hy⟩
    change φ (t, y) ∘L N - β y • (fderiv ℝ (h t) (ι y) ∘L N) = 0
    rw [h2, hβ1 _ (by linarith) h1.le, one_smul, sub_self]
  have hend : ∀ (g : 𝔼 n → 𝔼 n), ContDiff ℝ ∞ g → ∀ e : I,
      (∀ x ∈ U, b e x = g x ∧ L e x = fderiv ℝ g x) → (∀ y : Disk i, φ (e, y) = L e (ι y)) →
      ∃ w₀ : 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n, ContDiff ℝ ∞ w₀ ∧ (∀ y : Disk i, w₀ y = v (e, y)) ∧
        ∀ y, 1 - r₀ / 16 ≤ ‖y‖ → w₀ y = 0 := by
    intro g hg e he hφe
    set χ : 𝔼 i → ℝ := fun y => 1 - rimCutoff (r₀ / 8) y with hχ
    have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub (contDiff_rimCutoff _)
    have hγc : ContDiff ℝ ∞ (γ e) :=
      contDiff_iff_contDiffAt.2 fun y => hγs.contDiffAt e y (mem_univ _)
    have hDg : ContDiff ℝ ∞ fun y => fderiv ℝ g (ι y) :=
      (hg.fderiv_right (m := ∞) (mod_cast le_rfl)).comp ι.contDiff
    refine ⟨fun y => χ y • (fderiv ℝ g (ι y) ∘L N - γ e y),
      hχs.smul ((hDg.clm_comp contDiff_const).sub hγc), fun y => ?_, fun y hy => ?_⟩
    · have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
      have hyU := hcoreU _ hy1
      have h1 : φ (e, y) = fderiv ℝ g (ι y) := (hφe y).trans (he _ hyU).2
      change χ y • (fderiv ℝ g (ι y) ∘L N - γ e y) = φ (e, y) ∘L N - γ e y
      rw [h1]
      rcases le_or_gt ‖(y : 𝔼 i)‖ (1 - r₀ / 3) with h2 | h2
      · have h3 : χ y = 1 := by
          have h4 : rimCutoff (r₀ / 8) (y : 𝔼 i) = 0 :=
            rimCutoff_of_le (by linarith) (by linarith [hsqle _ hy1])
          simp only [hχ, h4, sub_zero]
        rw [h3, one_smul]
      · have h3 : ι y ∈ A := (hr₀ y (by linarith) (by linarith)).1
        have h4 : fderiv ℝ g (ι y) = fderiv ℝ (h e) (ι y) :=
          (he _ hyU).2.symm.trans (hbh e _ ⟨h3, hyU⟩).2
        have h5 : fderiv ℝ g (ι y) ∘L N - γ e y = 0 := by
          change fderiv ℝ g (ι y) ∘L N - β y • (fderiv ℝ (h e) (ι y) ∘L N) = 0
          rw [h4, hβ1 _ h2.le hy1, one_smul, sub_self]
        ext1 u
        rw [h5]
        change χ y • (0 : 𝔼 n) = 0
        exact smul_zero _
    · have h1 : rimCutoff (r₀ / 8) y = 1 := by
        refine rimCutoff_of_ge (by linarith) ?_
        have h2 : (1 - r₀ / 16) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
        nlinarith
      have h3 : χ y = 0 := by simp only [hχ, h1, sub_self]
      ext1 u
      change χ y • (fderiv ℝ g (ι y) (N u) - γ e y u) = 0
      rw [h3]
      exact zero_smul ℝ _
  obtain ⟨w₀, hw₀s, hw₀v, hw₀z⟩ := hend g₀ hg₀ 0 h0 fun y => by
    change (Z 0).1.2.1 y = _
    rw [hZ0, hz₀L]
  obtain ⟨ηv, v', hηv0, hηv1, hv's, hv'z, hv'v⟩ := exists_smooth_vanishing_family v hvS
    (show 0 < min (r₀ / 16) (ε / 16) by exact lt_min (by linarith) (by linarith))
  set w : I → 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n := fun t y => v' t y + (1 - (t : ℝ)) • (w₀ y - v' 0 y) with hw
  set ηw : ℝ := min ηv (r₀ / 16) with hηw
  have hηw0 : 0 < ηw := lt_min hηv0 (by linarith)
  have hηw1 : ηw < 1 := (min_le_left _ _).trans_lt hηv1
  have hws : SmoothFamily w univ :=
    hv's.add ((SmoothFamily.param (by fun_prop)).smul
      ((SmoothFamily.of_contDiff hw₀s).sub (hv's.reindex (continuous_const (y := (0 : I))))))
  have hwz : ∀ t y, 1 - ηw ≤ ‖y‖ → w t y = 0 := by
    intro t y hy
    have h1 : 1 - ηv ≤ ‖y‖ := by linarith [min_le_left ηv (r₀ / 16)]
    have h2 : 1 - r₀ / 16 ≤ ‖y‖ := by linarith [min_le_right ηv (r₀ / 16)]
    change v' t y + (1 - (t : ℝ)) • (w₀ y - v' 0 y) = 0
    rw [hv'z t y h1, hv'z 0 y h1, hw₀z y h2, sub_zero]
    ext1 u
    change (0 : 𝔼 n) + (1 - (t : ℝ)) • (0 : 𝔼 n) = 0
    rw [smul_zero, add_zero]
  have hwv : ∀ t (y : Disk i), ‖w t y - v (t, y)‖ < ε / 4 := by
    intro t y
    have h1 : ‖w₀ y - v' 0 y‖ ≤ ε / 16 := by
      rw [hw₀v y, norm_sub_rev]
      exact ((hv'v 0 y).trans_le (min_le_right _ _)).le
    have h2 : ‖(1 - (t : ℝ)) • (w₀ y - v' 0 y)‖ ≤ ε / 16 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.2.1)).trans h1
    have h3 : w t y - v (t, y) = (v' t y - v (t, y)) + (1 - (t : ℝ)) • (w₀ y - v' 0 y) := by
      simp only [hw]
      abel
    rw [h3]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    linarith [(hv'v t y).trans_le (min_le_right (r₀ / 16) (ε / 16))]
  have hwv0 : ∀ y : Disk i, w 0 y = v (0, y) := fun y => by
    rw [← hw₀v y]
    simp only [hw, Set.Icc.coe_zero, sub_zero, one_smul, add_sub_cancel]
  set Θ : I → 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n := fun t y => γ t y + w t y ∘L N with hΘ
  have hΘs : SmoothFamily Θ univ :=
    hγs.add (hws.map (t := univ) (φ := fun M : 𝔼 n →L[ℝ] 𝔼 n => M ∘L N)
      (fun _ _ => contDiffAt_id.clm_comp contDiffAt_const) fun _ => mapsTo_univ _ _)
  have hΘN : ∀ t y x, Θ t y (N x) = Θ t y x := by
    intro t y x
    change γ t y (N x) + w t y (N (N x)) = γ t y x + w t y (N x)
    rw [hγN, hNN]
  have hΘι : ∀ t y u, Θ t y (ι u) = 0 := fun t y u => by
    rw [← hΘN, hNι, map_zero]
  set Ωg : Set (𝔼 n) := π ⁻¹' Ωz with hΩg
  have hΩgo : IsOpen Ωg := hΩzo.preimage π.continuous
  set G₀ : I → 𝔼 n → 𝔼 n := fun t x => zf t (π x) + Θ t (π x) x with hG₀
  have hG₀s : SmoothFamily G₀ Ωg :=
    (hzfs.comp (SmoothFamily.of_contDiff π.contDiff) fun _ _ hx => hx).add
      (((hΘs.comp (SmoothFamily.of_contDiff π.contDiff) fun _ => mapsTo_univ _ _).clm_apply
        (SmoothFamily.of_contDiff contDiff_id)))
  have hDG₀ : ∀ t, ∀ y : Disk i,
      HasFDerivAt (G₀ t) (fderiv ℝ (zf t) y ∘L π + Θ t y) (ι y) := by
    intro t y
    have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have hΘt : ContDiff ℝ ∞ (Θ t) :=
      contDiff_iff_contDiffAt.2 fun y => hΘs.contDiffAt t y (mem_univ _)
    have h1 : HasFDerivAt (zf t ∘ π) (fderiv ℝ (zf t) y ∘L π) (ι y) := by
      have h2 : HasFDerivAt (zf t) (fderiv ℝ (zf t) y) (π (ι y)) := by
        rw [hπι]
        exact (hzfD t y (hdiskz _ hy1)).hasFDerivAt
      exact h2.comp (ι y) π.hasFDerivAt
    have h2 := ((hΘt.differentiable (by simp) (π (ι y))).hasFDerivAt.comp (ι y)
      π.hasFDerivAt).clm_apply (hasFDerivAt_id (ι (y : 𝔼 i)))
    have h3 := h1.add h2
    refine h3.congr_fderiv ?_
    ext1 u
    change fderiv ℝ (zf t) y (π u) +
      (Θ t (π (ι y)) u + fderiv ℝ (Θ t) (π (ι y)) (π u) (ι y)) =
        fderiv ℝ (zf t) y (π u) + Θ t y u
    have h4 : fderiv ℝ (Θ t) y (π u) (ι y) = 0 := by
      have h5 : (fun y' => Θ t y' (ι y)) = fun _ => 0 := funext fun y' => hΘι t y' y
      have h6 := (hΘt.differentiable (by simp) (y : 𝔼 i)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (ι (y : 𝔼 i)) (y : 𝔼 i))
      rw [h5] at h6
      have h7 := DFunLike.congr_fun ((hasFDerivAt_const (0 : 𝔼 n) (y : 𝔼 i)).unique h6) (π u)
      simpa using h7.symm
    rw [hπι, h4, add_zero]
  have hG₀core : ∀ t (y : 𝔼 i), G₀ t (ι y) = zf t y := fun t y => by
    simp only [hG₀, hπι, hΘι, add_zero]
  have hend' : ∀ (g : 𝔼 n → 𝔼 n), ContDiff ℝ ∞ g → ∀ e : I,
      (∀ x ∈ U, b e x = g x ∧ L e x = fderiv ℝ g x) → (∀ y : Disk i, zd e y = g (ι y)) →
      (∀ y : Disk i, φ (e, y) = L e (ι y)) → (∀ y : Disk i, w e y = v (e, y)) →
      ∀ y : Disk i, fderiv ℝ (zf e) y = (zd e).deriv y ∧ g (ι y) = G₀ e (ι y) ∧
        fderiv ℝ g (ι y) = fderiv ℝ (G₀ e) (ι y) := by
    intro g hg e he hzde hφe hwe y
    have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have hext : ∀ z : 𝔼 i, ‖z‖ ≤ 1 → (zd e).ext z = g (ι z) := fun z hz =>
      ((zd e).ext_apply ⟨z, mem_closedBall_zero_iff.2 hz⟩).trans (hzde _)
    have hFg : ∀ z ∈ Ωi, F e z = g (ι z) := fun z hz =>
      (hbh e _ hz).1.symm.trans (he _ hz.2).1
    have heq : EqOn (zf e) (g ∘ ι) Ωz := by
      intro z hz
      change (zd e).ext z + κ z • (F e z - (zd e).ext z) = g (ι z)
      rcases hz with hz | hz
      · have hz1 := (mem_ball_zero_iff.1 hz).le
        by_cases h2 : ‖z‖ ^ 2 < 1 - 2 * η
        · have h3 : κ z = 0 := rimCutoff_of_le hη0 h2.le
          rw [h3, zero_smul, add_zero, hext z hz1]
        · have h3 := hηd e z hz1 (by linarith [hsqle z hz1, not_lt.1 h2])
          rw [hFg z h3.1, hext z hz1, sub_self, smul_zero, add_zero]
      · have h3 : κ z = 1 := by
          refine rimCutoff_of_ge hη0 ?_
          have h4 : 1 - η / 2 < ‖z‖ := hz.2
          have h5 : (1 - η / 2) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) h4.le 2
          nlinarith
        rw [h3, one_smul, add_sub_cancel, hFg z hz.1]
    have hDgι : ∀ z, fderiv ℝ (g ∘ ι) z = fderiv ℝ g (ι z) ∘L ι := fun z => by
      rw [fderiv_comp z (hg.differentiable (by simp) _) ι.differentiableAt, ι.fderiv]
    have hDzf : fderiv ℝ (zf e) y = fderiv ℝ g (ι y) ∘L ι := by
      rw [← hDgι]
      exact (heq.eventuallyEq_of_mem (hΩzo.mem_nhds (hdiskz _ hy1))).fderiv_eq
    have hDz : (zd e).deriv y = fderiv ℝ g (ι y) ∘L ι := by
      have h2 : ContDiff ℝ ∞ (g ∘ ι) := hg.comp ι.contDiff
      rw [(zd e).deriv_eq_fderiv h2 (fun z => (hzde z).symm) y, hDgι]
    refine ⟨hDzf.trans hDz.symm, ?_, ?_⟩
    · rw [hG₀core]
      exact (heq (hdiskz _ hy1)).symm
    · rw [(hDG₀ e y).fderiv, hDzf]
      ext1 u
      have h2 : w e y = fderiv ℝ g (ι y) ∘L N - γ e y := by
        rw [hwe]
        change φ (e, y) ∘L N - γ e y = _
        rw [hφe, (he _ (hcoreU _ hy1)).2]
      change fderiv ℝ g (ι y) u = fderiv ℝ g (ι y) (ι (π u)) + (γ e y u + w e y (N u))
      rw [h2]
      change fderiv ℝ g (ι y) u = fderiv ℝ g (ι y) (ι (π u)) +
        (γ e y u + (fderiv ℝ g (ι y) (N (N u)) - γ e y (N u)))
      rw [hNN, hγN, add_sub_cancel, ← map_add, hsplit]
  have hE0 := hend' g₀ hg₀ 0 h0
    (fun y => by
      change (Z 0).1.1 y = _
      rw [hZ0, hz₀g])
    (fun y => by
      change (Z 0).1.2.1 y = _
      rw [hZ0, hz₀L]) hwv0
  set G : I → 𝔼 n → 𝔼 n := fun t x => G₀ t x + (1 - (t : ℝ)) • (g₀ x - G₀ 0 x) with hG
  have hG₀c : SmoothFamily (fun _ : I => G₀ 0) Ωg := hG₀s.reindex (continuous_const (y := (0 : I)))
  have hGs : SmoothFamily G Ωg :=
    hG₀s.add ((SmoothFamily.param (by fun_prop)).smul
      ((SmoothFamily.of_contDiff hg₀).sub hG₀c))
  have hGz0 : G 0 = g₀ := funext fun x => by
    simp only [hG, Set.Icc.coe_zero, sub_zero, one_smul, add_sub_cancel]
  have hcoreg : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ι y ∈ Ωg := fun y hy => by
    change π (ι y) ∈ Ωz
    rw [hπι]
    exact hdiskz y hy
  have hGcore : ∀ t (y : Disk i), G t (ι y) = zf t y := by
    intro t y
    change G₀ t (ι y) + (1 - (t : ℝ)) • (g₀ (ι y) - G₀ 0 (ι y)) = zf t y
    rw [(hE0 y).2.1, sub_self, smul_zero, add_zero, hG₀core]
  set Q : I → Disk i → 𝔼 n →L[ℝ] 𝔼 n := fun t y => fderiv ℝ (zf t) y ∘L π + Θ t y with hQ
  have hDG : ∀ t, ∀ y : Disk i, fderiv ℝ (G t) (ι y) = Q t y := by
    intro t y
    have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have h2 : HasFDerivAt (fun x => g₀ x - G₀ 0 x) (0 : 𝔼 n →L[ℝ] 𝔼 n) (ι y) := by
      have h3 := ((hG₀s.contDiffAt 0 _ (hcoreg y hy1)).differentiableAt (by simp)).hasFDerivAt
      have h4 := (hg₀.differentiable (by simp) (ι y)).hasFDerivAt.sub h3
      rwa [(hE0 y).2.2, sub_self] at h4
    have h3 := (hDG₀ t y).add (h2.const_smul (1 - (t : ℝ)))
    rw [smul_zero, add_zero] at h3
    exact h3.fderiv
  have hQeq : ∀ t (y : Disk i), Q t y = φ (t, y) + (δz (t, y) ∘L π + (w t y - v (t, y)) ∘L N) := by
    intro t y
    ext1 u
    have h1 : φ (t, y) (ι (π u)) = (zd t).deriv y (π u) := DFunLike.congr_fun (hφι t y) (π u)
    have h2 : φ (t, y) u = φ (t, y) (ι (π u)) + φ (t, y) (N u) := by rw [← map_add, hsplit]
    have h3 : v (t, y) (N u) = φ (t, y) (N u) - γ t y u := by
      change φ (t, y) (N (N u)) - γ t y (N u) = _
      rw [hNN, hγN]
    change fderiv ℝ (zf t) y (π u) + (γ t y u + w t y (N u)) = φ (t, y) u +
      ((fderiv ℝ (zf t) y (π u) - (zd t).deriv y (π u)) + (w t y (N u) - v (t, y) (N u)))
    rw [h3, h2, h1]
    abel
  have hsmall : ∀ t (y : Disk i), ‖δz (t, y) ∘L π + (w t y - v (t, y)) ∘L N‖ < ε := by
    intro t y
    refine (norm_add_le _ _).trans_lt ?_
    have h1 : ‖δz (t, y) ∘L π‖ ≤ ε / 4 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hπn1).trans (hδε _))
    have h2 : ‖(w t y - v (t, y)) ∘L N‖ ≤ ε / 4 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hNn).trans (hwv t y).le)
    linarith
  have hQi : ∀ t y, Injective (Q t y) := fun t y => by
    rw [hQeq]
    exact hεi (t, y) _ (hsmall t y)
  have hδS : ∀ t (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → δz (t, y) = 0 := by
    intro t y hy
    have h1 := mem_sphere_zero_iff_norm.1 hy
    change fderiv ℝ (zf t) y - (zd t).deriv y = 0
    rw [(hκ1 y (by rw [h1]; linarith) t).fderiv_eq]
    have h2 : (zd t).deriv y = φ (t, y) ∘L ι := (hφι t y).symm
    have h3 : φ (t, y) = fderiv ℝ (h t) (ι y) := hzψ t ⟨y, hy⟩
    rw [h2, h3, sub_eq_zero]
    ext1 u
    exact hDF t y (hSΩi hy) u
  have hwS : ∀ t (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → w t y = 0 := fun t y hy =>
    hwz _ _ (by rw [mem_sphere_zero_iff_norm.1 hy]; linarith)
  have hQS : ∀ t (x : Sphere i), Q t (sphereToDisk x) = fderiv ℝ (h t) (ι x) := by
    intro t x
    have h1 : w t x = 0 := hwS t (sphereToDisk x) x.2
    have h2 : v (t, sphereToDisk x) = 0 := hvS t _ x.2
    have h3 : δz (t, sphereToDisk x) = 0 := hδS t _ x.2
    rw [hQeq]
    change φ (t, sphereToDisk x) + (δz (t, sphereToDisk x) ∘L π +
      (w t x - v (t, sphereToDisk x)) ∘L N) = _
    rw [h1, h2, h3, sub_self, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
      add_zero, add_zero, hzψ]
  have hGS : ∀ t (x : Sphere i), G t (ι x) = h t (ι x) ∧
      fderiv ℝ (G t) (ι x) = fderiv ℝ (h t) (ι x) := by
    intro t x
    refine ⟨?_, (hDG t (sphereToDisk x)).trans (hQS t x)⟩
    have h1 : κ x = 1 := rimCutoff_of_ge hη0 (by
      rw [mem_sphere_zero_iff_norm.1 x.2]
      linarith)
    refine (hGcore t (sphereToDisk x)).trans ?_
    change (zd t).ext x + κ x • (F t x - (zd t).ext x) = h t (ι x)
    rw [h1, one_smul, add_sub_cancel]
  exact ⟨Ωg, G, hΩgo, hcoreg, hGs, hGz0, fun t y => hDG t y ▸ hQi t y, hGS⟩

end Novikov.WallSurgery
