module

public import Novikov.WallSurgery.Immersion.HirschLiftThicken
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Filter Novikov.WallSurgery.Smale
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

theorem exists_cellLiftFamily {i n : ℕ} (hin : i < n)
    {h b : I → 𝔼 n → 𝔼 n} {L : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n} {g₀ : 𝔼 n → 𝔼 n} {A U : Set (𝔼 n)}
    (hA : IsOpen A) (hrim : roundRim i n ⊆ A) (hU : IsOpen U) (hcore : roundCore i n ⊆ U)
    (hh : SmoothFamily h A) (hhi : ∀ t, ∀ x ∈ A, Injective (fderiv ℝ (h t) x))
    (hL : ContinuousOn (fun w : I × 𝔼 n => L w.1 w.2) (univ ×ˢ U))
    (hLi : ∀ t, ∀ x ∈ U, Injective (L t x))
    (hbh : ∀ t, ∀ x ∈ A ∩ U, b t x = h t x ∧ L t x = fderiv ℝ (h t) x)
    (hg₀ : ContDiffOn ℝ ∞ g₀ U) (h0 : ∀ x ∈ U, b 0 x = g₀ x ∧ L 0 x = fderiv ℝ g₀ x) :
    ∃ (W B : Set (𝔼 n)) (G : I → 𝔼 n → 𝔼 n), IsOpen W ∧ roundCore i n ⊆ W ∧ W ⊆ U ∧ IsOpen B ∧
      roundRim i n ⊆ B ∧ B ⊆ A ∩ W ∧ (∀ x ∈ W, 1 ≤ ‖prCoords hin.le x‖ → x ∈ B) ∧
      SmoothFamily G W ∧ (∀ t, ∀ x ∈ W, Injective (fderiv ℝ (G t) x)) ∧
      (∀ t, EqOn (G t) (h t) B) ∧ EqOn (G 0) g₀ W := by
  classical
  obtain ⟨g, U', hg, hU', hcore', hU'U, hgg⟩ : ∃ (g : 𝔼 n → 𝔼 n) (U' : Set (𝔼 n)),
      ContDiff ℝ ∞ g ∧ IsOpen U' ∧ roundCore i n ⊆ U' ∧ U' ⊆ U ∧ EqOn g g₀ U' := by
    have hKc : IsCompact (roundCore i n) :=
      (isCompact_closedBall _ _).image (coordinateInclusion i n).continuous
    obtain ⟨δ, hδ, hsub⟩ := hKc.exists_cthickening_subset_open hU hcore
    obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
      𝓘(ℝ, 𝔼 n) hKc.isClosed (t := cthickening δ (roundCore i n))
      ((self_subset_thickening hδ _).trans (interior_maximal
        (thickening_subset_cthickening _ _) isOpen_thickening))
    obtain ⟨V, hVo, hcV, hV⟩ := eventually_nhdsSet_iff_exists.1 hχ1
    have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
    refine ⟨fun x => χ x • g₀ x, V ∩ U, ?_, hVo.inter hU, subset_inter hcV hcore,
      inter_subset_right, fun x hx => ?_⟩
    · refine contDiff_iff_contDiffAt.2 fun x => ?_
      by_cases hx : x ∈ cthickening δ (roundCore i n)
      · exact hχs.contDiffAt.smul (hg₀.contDiffAt (hU.mem_nhds (hsub hx)))
      · refine (contDiffAt_const (c := (0 : 𝔼 n))).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hx] with y hy
        rw [hχ0 y hy, zero_smul]
    · change χ x • g₀ x = g₀ x
      rw [hV x hx.1, one_smul]
  have h0' : ∀ x ∈ U', b 0 x = g x ∧ L 0 x = fderiv ℝ g x := by
    intro x hx
    have he : g =ᶠ[𝓝 x] g₀ := hgg.eventuallyEq_of_mem (hU'.mem_nhds hx)
    rw [he.fderiv_eq, hgg hx]
    exact h0 x (hU'U hx)
  obtain ⟨Ωg, G, hΩgo, hcoreg, hGs, hGz0, hGi, hGS⟩ := exists_thickening_of_lift hin hA hrim
    hU' hcore' hh hhi (hL.mono (prod_mono_right hU'U)) (fun t x hx => hLi t x (hU'U hx))
    (fun t x hx => hbh t x ⟨hx.1, hU'U hx.2⟩) hg h0'
  set ι := coordinateInclusion i n with hι
  set π := prCoords hin.le with hπ
  set N := cellNormal i n hin.le with hN
  have hπι : ∀ u, π (ι u) = u := prCoords_coordinateInclusion hin.le
  have hNι : ∀ u, N (ι u) = 0 := cellNormal_coordinateInclusion hin.le
  have hsplit : ∀ x, ι (π x) + N x = x := add_cellNormal hin.le
  set box : ℝ → Set (𝔼 n) := fun η => {x | |‖π x‖ - 1| ≤ η ∧ ‖N x‖ ≤ η} with hbox
  have hboxK : ∀ (O : Set (𝔼 n)), IsOpen O → roundRim i n ⊆ O →
      ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ box η ⊆ O := by
    intro O hO hKO
    have hK : IsCompact (roundRim i n) := (isCompact_sphere _ _).image ι.continuous
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hO hKO
    refine ⟨min (δ / 2) (1 / 8), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun x hx => hsub ?_⟩
    have h1 := min_le_left (δ / 2) (1 / 8)
    have h2 := min_le_right (δ / 2) (1 / 8)
    have h3 := abs_le.1 hx.1
    have h4 : π x ≠ 0 := by
      intro h
      rw [h, norm_zero] at h3
      linarith [h3.1]
    set u : 𝔼 i := ‖π x‖⁻¹ • π x with hu
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h4
    refine mem_cthickening_of_dist_le x (ι u) δ _ ⟨u, mem_sphere_zero_iff_norm.2 hu1, rfl⟩ ?_
    have h5 : x - ι u = ι (π x - u) + N x := by
      rw [map_sub]
      conv_lhs => rw [← hsplit x]
      abel
    have h6 : ‖ι (π x - u)‖ = |‖π x‖ - 1| := by
      have hn : 0 < ‖π x‖ := norm_pos_iff.2 h4
      have h7 : π x - u = (‖π x‖ - 1) • u := by
        rw [sub_smul, one_smul, hu, smul_inv_smul₀ hn.ne']
      have h8 : ∀ a : 𝔼 i, ‖ι a‖ = ‖a‖ := by
        intro a
        have h9 := norm_sq_coordinateInclusion hin.le a
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h9
      rw [h8, h7, norm_smul, hu1, mul_one, Real.norm_eq_abs]
    rw [dist_eq_norm, h5]
    refine (norm_add_le _ _).trans ?_
    rw [h6]
    linarith [hx.1, hx.2]
  have hboxC : ∀ (O : Set (𝔼 n)), IsOpen O → roundCore i n ⊆ O →
      ∃ η : ℝ, 0 < η ∧ {x : 𝔼 n | ‖π x‖ ≤ 1 + η ∧ ‖N x‖ ≤ η} ⊆ O := by
    intro O hO hKO
    have hK : IsCompact (roundCore i n) := (isCompact_closedBall _ _).image ι.continuous
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hO hKO
    refine ⟨δ / 2, by linarith, fun x hx => hsub ?_⟩
    set u : 𝔼 i := (max 1 ‖π x‖)⁻¹ • π x with hu
    have hm : 0 < max 1 ‖π x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm, mul_one]
      exact le_max_right _ _
    refine mem_cthickening_of_dist_le x (ι u) δ _ ⟨u, mem_closedBall_zero_iff.2 hu1, rfl⟩ ?_
    have h5 : x - ι u = ι (π x - u) + N x := by
      rw [map_sub]
      conv_lhs => rw [← hsplit x]
      abel
    have h6 : ‖ι (π x - u)‖ ≤ δ / 2 := by
      have h8 : ∀ a : 𝔼 i, ‖ι a‖ = ‖a‖ := fun a =>
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (norm_sq_coordinateInclusion hin.le a)
      rw [h8]
      rcases le_or_gt ‖π x‖ 1 with h | h
      · have h9 : u = π x := by rw [hu, max_eq_left h, inv_one, one_smul]
        rw [h9, sub_self, norm_zero]
        linarith
      have h9 : π x - u = (‖π x‖ - 1) • u := by
        rw [sub_smul, one_smul, hu, max_eq_right h.le,
          smul_inv_smul₀ (lt_trans one_pos h).ne']
      rw [h9, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_right (by linarith) hu1).trans (by linarith [hx.1])
    rw [dist_eq_norm, h5]
    refine (norm_add_le _ _).trans ?_
    linarith [hx.2]
  have hDGc : ContinuousOn (fun w : I × 𝔼 n => fderiv ℝ (G w.1) w.2) (univ ×ˢ Ωg) :=
    hGs.fderiv.continuousOn_eval
  set Ωi' : Set (𝔼 n) := {x | x ∈ Ωg ∧ ∀ t, Injective (fderiv ℝ (G t) x)} with hΩi'
  have hΩi'o : IsOpen Ωi' := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have h1 : ∀ᶠ z in 𝓝 x, ∀ t ∈ (univ : Set I), Injective ⇑(fderiv ℝ (G t) z) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have h2 : ContinuousAt (fun q : 𝔼 n × I => fderiv ℝ (G q.2) q.1) (x, t) :=
        ContinuousAt.comp_of_eq (g := fun w : I × 𝔼 n => fderiv ℝ (G w.1) w.2)
          (f := fun q : 𝔼 n × I => (q.2, q.1)) (y := (t, x))
          (hDGc.continuousAt ((isOpen_univ.prod hΩgo).mem_nhds ⟨mem_univ _, hx.1⟩))
          (continuous_snd.prodMk continuous_fst).continuousAt rfl
      exact h2.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds (hx.2 t))
    filter_upwards [hΩgo.mem_nhds hx.1, h1] with z hz h2
    exact ⟨hz, fun t => h2 t (mem_univ _)⟩
  have hrimi : ∀ u : 𝔼 i, ‖u‖ ≤ 1 → ι u ∈ Ωi' := fun u hu =>
    ⟨hcoreg u hu, fun t => hGi t ⟨u, mem_closedBall_zero_iff.2 hu⟩⟩
  set Ω : Set (𝔼 n) := A ∩ Ωi' with hΩ
  have hΩo : IsOpen Ω := hA.inter hΩi'o
  have hKΩ : roundRim i n ⊆ Ω := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hrim ⟨u, hu, rfl⟩, hrimi u (mem_sphere_zero_iff_norm.1 hu).le⟩
  obtain ⟨η₁, hη₁0, hη₁4, hη₁⟩ := hboxK Ω hΩo hKΩ
  set W₀ : Set (𝔼 n) := {x | 1 - η₁ / 2 < ‖π x‖ ∧ ‖π x‖ < 1 + η₁ / 2 ∧ ‖N x‖ < η₁} ∩ Ω with hW₀
  have hπn : Continuous fun x : 𝔼 n => ‖π x‖ := continuous_norm.comp π.continuous
  have hNc : Continuous fun x : 𝔼 n => ‖N x‖ := continuous_norm.comp N.continuous
  have hW₀o : IsOpen W₀ := ((isOpen_lt continuous_const hπn).inter
    ((isOpen_lt hπn continuous_const).inter (isOpen_lt hNc continuous_const))).inter hΩo
  have hKW₀ : roundRim i n ⊆ W₀ := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hu
    refine ⟨?_, hKΩ ⟨u, hu, rfl⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hπι, h1]
      linarith
    · rw [hπι, h1]
      linarith
    · rw [hNι, norm_zero]
      exact hη₁0
  set χ : 𝔼 i → ℝ := radialCutoff 0 (1 / 2) with hχ
  set ν : 𝔼 n → 𝔼 n := fun x => x - (χ (π x) / ‖π x‖) • ι (π x) with hν
  have hχ0 : ∀ y : 𝔼 i, ‖y‖ ≤ 1 / 6 → χ y = 0 := fun y hy =>
    radialCutoff_eq_zero (by norm_num) (by rw [sub_zero]; linarith)
  have hχ1 : ∀ y : 𝔼 i, 1 / 2 ≤ ‖y‖ → χ y = 1 := fun y hy =>
    radialCutoff_eq_one (by norm_num) (by rwa [sub_zero])
  have hsc : ContDiff ℝ ∞ fun y : 𝔼 i => χ y / ‖y‖ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y = 0
    · subst hy
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : 𝔼 i) (show (0 : ℝ) < 1 / 6 by norm_num)] with w hw
      rw [hχ0 w (mem_ball_zero_iff.1 hw).le, zero_div]
    · exact (contDiff_radialCutoff (p := (0 : 𝔼 i)) (by norm_num : (0 : ℝ) < 1 / 2)
        (n := ⊤)).contDiffAt.div (contDiffAt_id.norm ℝ hy) (norm_ne_zero_iff.2 hy)
  have hνs : ContDiff ℝ ∞ ν := contDiff_id.sub
    ((hsc.comp π.contDiff).smul (ι.contDiff.comp π.contDiff))
  have hνn : ∀ x : 𝔼 n, 1 / 2 ≤ ‖π x‖ → x - ν x = ι (‖π x‖⁻¹ • π x) := fun x hx => by
    simp only [hν, sub_sub_cancel, hχ1 _ hx, one_div, map_smul]
  have hνK : ∀ x ∈ roundRim i n, ν x = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hu
    have h2 := hνn (ι u) (by rw [hπι, h1]; norm_num)
    rw [hπι, h1, inv_one, one_smul] at h2
    exact sub_eq_self.1 h2
  have hbig : ∀ x : 𝔼 n, x - ν x ∈ roundRim i n → ‖ν x‖ < 1 / 4 → 3 / 4 ≤ ‖π x‖ ∧ ‖x‖ ≤ 2 := by
    intro x h1 h2
    obtain ⟨u, hu, he⟩ := h1
    have h3 := mem_sphere_zero_iff_norm.1 hu
    have h4 : π x - π (ν x) = u := by rw [← map_sub, ← he, hπι]
    have h5 : ‖π (ν x)‖ < 1 / 4 := (norm_prCoords_le hin.le _).trans_lt h2
    have h6 := norm_sub_norm_le u (π x)
    have h7 : ‖u - π x‖ = ‖π (ν x)‖ := by
      rw [← h4, show π x - π (ν x) - π x = -π (ν x) by abel, norm_neg]
    have h8 : ‖x‖ ≤ ‖x - ν x‖ + ‖ν x‖ := by
      have := norm_add_le (x - ν x) (ν x)
      rwa [sub_add_cancel] at this
    have h9 : ‖x - ν x‖ = 1 := by
      rw [← he, ← h3]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (norm_sq_coordinateInclusion hin.le u)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Cν, hCν⟩ := (isCompact_closedBall (0 : 𝔼 n) 2).exists_bound_of_continuousOn
    (hνs.continuous_fderiv (by simp)).continuousOn
  have hΩg : Ω ⊆ Ωg := fun x hx => hx.2.1
  have hhΩ : SmoothFamily h Ω := hh.mono inter_subset_left
  have hGΩ : SmoothFamily G Ω := hGs.mono hΩg
  have hFfam : ImmersionFamily ⊤ h Ω :=
    ⟨fun t x hx => (hhΩ.contDiffAt t x hx).contDiffWithinAt, fun t x hx => hhi t x hx.1,
      hhΩ.continuousOn_eval, hhΩ.fderiv.continuousOn_eval⟩
  have hGfam : ImmersionFamily ⊤ G Ω :=
    ⟨fun t x hx => (hGΩ.contDiffAt t x hx).contDiffWithinAt, fun t x hx => hx.2.2 t,
      hGΩ.continuousOn_eval, hGΩ.fderiv.continuousOn_eval⟩
  have heqK : ∀ t, ∀ x ∈ roundRim i n, h t x = G t x ∧ fderiv ℝ (h t) x = fderiv ℝ (G t) x := by
    rintro t _ ⟨u, hu, rfl⟩
    exact ⟨(hGS t ⟨u, hu⟩).1.symm, (hGS t ⟨u, hu⟩).2.symm⟩
  obtain ⟨H, hH⟩ := exists_pinch hFfam hGfam le_top hΩo hνs (Cν := max Cν 1) (δZ := 1 / 4)
    (lt_max_of_lt_right one_pos) (by norm_num) (Z := roundRim i n) (K := roundRim i n) (W := W₀)
    (U := ∅) ((isCompact_sphere _ _).image ι.continuous) hνK
    (fun x h1 h2 => by
      have h3 := (hbig x h1 h2).1
      filter_upwards [(isOpen_lt continuous_const hπn).mem_nhds
        (show 1 / 2 < ‖π x‖ by linarith)] with w hw
      rw [hνn w (le_of_lt hw)]
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1
        (lt_trans (by norm_num) hw))), rfl⟩)
    (fun x h1 h2 => (hCν x (mem_closedBall_zero_iff.2 (hbig x h1 h2).2)).trans (le_max_left _ _))
    hKΩ hW₀o hKW₀ isOpen_empty (fun _ => eqOn_empty _ _)
    (fun x _ h1 => by
      rw [Set.sdiff_self] at h1
      change x ∈ closure (∅ : Set (𝔼 n)) at h1
      rw [closure_empty] at h1
      exact h1.elim)
    (fun t x hx => (heqK t x hx).1) (fun t x hx => (heqK t x hx).2)
  obtain ⟨O, hO, hKO, -, hOΩ, hOh⟩ := hH.near
  obtain ⟨η₂, hη₂0, -, hη₂⟩ := hboxK O hO hKO
  obtain ⟨η₃, hη₃0, hη₃⟩ := hboxC (U' ∩ Ωi') (hU'.inter hΩi'o) (by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hcore' ⟨u, hu, rfl⟩, hrimi u (mem_closedBall_zero_iff.1 hu)⟩)
  set δ : ℝ := min η₂ η₃ with hδ
  have hδ0 : 0 < δ := lt_min hη₂0 hη₃0
  set W : Set (𝔼 n) := {x | ‖π x‖ < 1 + δ ∧ ‖N x‖ < δ} with hW
  set B : Set (𝔼 n) := {x | |‖π x‖ - 1| < δ ∧ ‖N x‖ < δ} with hB
  have hWsub : W ⊆ U' ∩ Ωi' := fun x hx => hη₃ ⟨hx.1.le.trans
    (add_le_add le_rfl (min_le_right _ _)), hx.2.le.trans (min_le_right _ _)⟩
  have hBO : B ⊆ O := fun x hx => hη₂ ⟨hx.1.le.trans (min_le_left _ _),
    hx.2.le.trans (min_le_left _ _)⟩
  set G' : I → 𝔼 n → 𝔼 n := fun t x => if x ∈ Ω then H 1 t x else G t x with hG'
  have hin' : ∀ x ∈ Ω, ∀ᶠ z in 𝓝 x, ∀ t, G' t z = H 1 t z := fun x hx => by
    filter_upwards [hΩo.mem_nhds hx] with z hz t
    exact ite_eq_left hz
  have hout : ∀ x ∉ Ω, ∀ᶠ z in 𝓝 x, ∀ t, G' t z = G t z := by
    intro x hx
    have hbc : IsClosed (box η₁) :=
      (isClosed_le ((hπn.sub continuous_const).abs) continuous_const).inter
        (isClosed_le hNc continuous_const)
    filter_upwards [hbc.isOpen_compl.mem_nhds fun h => hx (hη₁ h)] with z hz t
    by_cases hzΩ : z ∈ Ω
    · have hzW : z ∉ W₀ := by
        intro h
        refine hz ⟨abs_le.2 ⟨by linarith [h.1.1], by linarith [h.1.2.1]⟩, h.1.2.2.le⟩
      exact (ite_eq_left hzΩ).trans (hH.outside 1 t z ⟨hzΩ, hzW⟩).1
    · exact ite_eq_right hzΩ
  have hHs : SmoothFamily (fun t => H 1 t) Ω :=
    (hH.smoothFamily hhΩ hGΩ).reindex (continuous_const.prodMk continuous_id :
      Continuous fun t : I => ((1 : I), t))
  refine ⟨W, B, G', ?_, ?_, fun x hx => hU'U (hWsub hx).1, ?_, ?_, ?_, fun x hx h1 => ?_, ?_,
    fun t x hx => ?_, fun t x hx => ?_, fun x hx => ?_⟩
  · exact (isOpen_lt hπn continuous_const).inter (isOpen_lt hNc continuous_const)
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hπι]
      exact (mem_closedBall_zero_iff.1 hu).trans_lt (lt_add_of_pos_right 1 hδ0)
    · rw [hNι, norm_zero]
      exact hδ0
  · exact (isOpen_lt ((hπn.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt hNc continuous_const)
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hπι, mem_sphere_zero_iff_norm.1 hu, sub_self, abs_zero]
      exact hδ0
    · rw [hNι, norm_zero]
      exact hδ0
  · intro x hx
    refine ⟨(hOΩ (hBO hx)).1, ?_, hx.2⟩
    linarith [(abs_lt.1 hx.1).2]
  · refine ⟨?_, hx.2⟩
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    linarith [hx.1]
  · refine smoothFamily_of_local fun x hx => ?_
    by_cases hxΩ : x ∈ Ω
    · exact ⟨fun t => H 1 t, Ω, hHs, mem_nhdsWithin_of_mem_nhds (hΩo.mem_nhds hxΩ),
        hin' x hxΩ, hxΩ⟩
    · have h2 : x ∈ Ωg := (hWsub hx).2.1
      exact ⟨G, Ωg, hGs, mem_nhdsWithin_of_mem_nhds (hΩgo.mem_nhds h2), hout x hxΩ, h2⟩
  · by_cases hxΩ : x ∈ Ω
    · have he : G' t =ᶠ[𝓝 x] H 1 t := (hin' x hxΩ).mono fun z hz => hz t
      rw [he.fderiv_eq]
      exact hH.family.injective_fderiv (1, t) x hxΩ
    · have he : G' t =ᶠ[𝓝 x] G t := (hout x hxΩ).mono fun z hz => hz t
      rw [he.fderiv_eq]
      exact (hWsub hx).2.2 t
  · exact (ite_eq_left (hOΩ (hBO hx))).trans (hOh t (hBO hx))
  · have hg0 : G 0 x = g₀ x := by
      rw [hGz0]
      exact hgg (hWsub hx).1
    by_cases hxΩ : x ∈ Ω
    · have hxU : x ∈ U' := (hWsub hx).1
      have hxAU : x ∈ A ∩ U := ⟨hxΩ.1, hU'U hxU⟩
      have h1 : G 0 x = h 0 x := by
        rw [hGz0]
        exact (h0' x hxU).1.symm.trans (hbh 0 x hxAU).1
      have h2 : fderiv ℝ (G 0) x = fderiv ℝ (h 0) x := by
        rw [hGz0]
        exact (h0' x hxU).2.symm.trans (hbh 0 x hxAU).2
      exact (ite_eq_left hxΩ).trans ((hH.agree 1 0 x hxΩ h1 h2).1.trans hg0)
    · exact (ite_eq_right hxΩ).trans hg0

end Novikov.WallSurgery
