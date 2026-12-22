module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped NNReal

namespace Novikov.HomotopySphere.Framed

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Type*} [TopologicalSpace W] [T2Space W]
  [CompactSpace W]

omit [T2Space W] in
theorem exists_normal_lower_bound {Q : W → V →L[ℝ] V} {L : W → V →L[ℝ] F} (hQ : Continuous Q)
    (hL : Continuous L) (hinj : ∀ w u, Q w u = u → L w u = 0 → u = 0) :
    ∃ κ > (0 : ℝ), ∀ w u, Q w u = u → 2 * κ * ‖u‖ ≤ ‖L w u‖ := by
  set S : Set (W × V) := (univ ×ˢ sphere 0 1) ∩ {p | Q p.1 p.2 = p.2} with hS
  have hSc : IsCompact S :=
    (isCompact_univ.prod (isCompact_sphere _ _)).inter_right
      (isClosed_eq ((hQ.comp continuous_fst).clm_apply continuous_snd) continuous_snd)
  have hc : Continuous fun p : W × V => ‖L p.1 p.2‖ :=
    ((hL.comp continuous_fst).clm_apply continuous_snd).norm
  have hex : ∃ m > 0, ∀ p ∈ S, m ≤ ‖L p.1 p.2‖ := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun p hp => absurd hp (he ▸ notMem_empty p)⟩
    · obtain ⟨p, hp, hmin⟩ := hSc.exists_isMinOn hne hc.continuousOn
      refine ⟨‖L p.1 p.2‖, norm_pos_iff.2 fun h => ?_, fun q hq => hmin hq⟩
      have h0 := hinj p.1 p.2 hp.2 h
      have h1 := hp.1.2
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at h1
      exact zero_ne_one h1
  obtain ⟨m, hm, hle⟩ := hex
  refine ⟨m / 2, half_pos hm, fun w u hu => ?_⟩
  rcases eq_or_ne u 0 with rfl | h0
  · simp
  have hn : 0 < ‖u‖ := norm_pos_iff.2 h0
  have hmem : (w, ‖u‖⁻¹ • u) ∈ S := by
    refine ⟨⟨mem_univ _, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h0)⟩, ?_⟩
    change Q w (‖u‖⁻¹ • u) = ‖u‖⁻¹ • u
    rw [map_smul, hu]
  have h := hle _ hmem
  change m ≤ ‖L w (‖u‖⁻¹ • u)‖ at h
  rw [map_smul, norm_smul, norm_inv, norm_norm, le_inv_mul_iff₀ hn] at h
  linarith

omit [TopologicalSpace W] [T2Space W] [CompactSpace W] in
theorem exists_glued {ι : Type*} [Fintype ι] {f : W → V} (hf : IsClosed (range f))
    {Q : W → V →L[ℝ] V} {L : W → V →L[ℝ] F} {κ η : ℝ} (hκ : 0 < κ)
    (hlow : ∀ w u, Q w u = u → 2 * κ * ‖u‖ ≤ ‖L w u‖) {O : ι → Set V} (hO : ∀ i, IsOpen (O i))
    {G : ι → V → F} (hG : ∀ i, ContinuousOn (G i) (O i)) (hcov : ∀ w, ∃ i, f w ∈ O i)
    (hest : ∀ i w u, Q w u = u → ‖u‖ < η → f w + u ∈ O i → ‖G i (f w + u) - L w u‖ ≤ κ * ‖u‖) :
    ∃ (U : Set V) (Γ : V → F), IsOpen U ∧ range f ⊆ U ∧ ContinuousOn Γ U ∧
      (∀ w u, Q w u = u → ‖u‖ < η → f w + u ∈ U → (Γ (f w + u) = 0 ↔ u = 0)) ∧
      (∀ z ∈ U, ∀ j, (∀ i, z ∈ O i → i = j) → Γ z = G j z) ∧ U ⊆ ⋃ i, O i := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hf O hO (by
    rintro _ ⟨w, rfl⟩
    exact mem_iUnion.2 (hcov w))
  set σ : V → ℝ := fun z => ∑ i, ρ i z with hσ
  have hσc : Continuous σ := continuous_finsetSum _ fun i _ => (ρ i).continuous
  set U : Set V := {z | 1 / 2 < σ z} with hU
  set Γ : V → F := fun z => (σ z)⁻¹ • ∑ i, ρ i z • G i z with hΓ
  have hmem : ∀ i z, ρ i z ≠ 0 → z ∈ O i := fun i z h => hρ i (subset_tsupport _ h)
  have hterm : ∀ i, Continuous fun z => ρ i z • G i z := by
    intro i
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport (ρ i)
    · exact (ρ i).continuous.continuousAt.smul
        ((hG i).continuousAt ((hO i).mem_nhds (hρ i hz)))
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy, Pi.zero_apply, zero_smul]
  have hσ1 : ∀ w, σ (f w) = 1 := fun w => by
    have h := ρ.sum_eq_one (mem_range_self w)
    rwa [finsum_eq_sum_of_fintype] at h
  have hpos : ∀ z ∈ U, 0 < σ z := fun z hz => lt_trans (by norm_num) (show 1 / 2 < σ z from hz)
  have hsum : ∀ z ∈ U, ∀ v : F, (σ z)⁻¹ • ∑ i, ρ i z • v = v := fun z hz v => by
    rw [← Finset.sum_smul, inv_smul_smul₀ (hpos z hz).ne']
  have hbound : ∀ w u, Q w u = u → ‖u‖ < η → f w + u ∈ U →
      ‖Γ (f w + u) - L w u‖ ≤ κ * ‖u‖ := by
    intro w u hu hn hz
    set z := f w + u with hzdef
    have h1 : Γ z - L w u = (σ z)⁻¹ • ∑ i, ρ i z • (G i z - L w u) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [hsum z hz]
    have h2 : ‖∑ i, ρ i z • (G i z - L w u)‖ ≤ σ z * (κ * ‖u‖) := by
      refine (norm_sum_le _ _).trans ?_
      rw [hσ, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg i z)]
      rcases eq_or_ne (ρ i z) 0 with h | h
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hest i w u hu hn (hmem i z h)) (ρ.nonneg i z)
    rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg (hpos z hz).le,
      inv_mul_le_iff₀ (hpos z hz)]
    exact h2
  have hfU : range f ⊆ U := by
    rintro _ ⟨w, rfl⟩
    change 1 / 2 < σ (f w)
    rw [hσ1]
    norm_num
  refine ⟨U, Γ, isOpen_lt continuous_const hσc, hfU, ?_, fun w u hu hn hz => ⟨fun h => ?_, ?_⟩,
    fun z hz j hj => ?_, fun z hz => ?_⟩
  · exact (hσc.continuousOn.inv₀ fun z hz => (hpos z hz).ne').smul
      (continuous_finsetSum _ fun i _ => hterm i).continuousOn
  · have h1 := hbound w u hu hn hz
    rw [h, zero_sub, norm_neg] at h1
    have h2 := hlow w u hu
    have h3 : κ * ‖u‖ ≤ 0 := by linarith
    exact norm_le_zero_iff.1 (le_of_not_gt fun h4 => (mul_pos hκ h4).not_ge h3)
  · rintro rfl
    have h1 := hbound w 0 hu hn hz
    rwa [map_zero, sub_zero, norm_zero, mul_zero, norm_le_zero_iff] at h1
  · have h : ∀ i, ρ i z • G i z = ρ i z • G j z := fun i => by
      rcases eq_or_ne (ρ i z) 0 with h | h
      · rw [h, zero_smul, zero_smul]
      · rw [hj i (hmem i z h)]
    change (σ z)⁻¹ • ∑ i, ρ i z • G i z = G j z
    simp only [h]
    exact hsum z hz _
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpos z hz).ne'
    exact mem_iUnion.2 ⟨i, hmem i z hi⟩

omit [T2Space W] in
theorem exists_local_normal_map {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {f : W → V} (hf : Continuous f) (hfi : Injective f)
    {Q : W → V →L[ℝ] V} {L : W → V →L[ℝ] F} (hL : Continuous L) {p : Y → W} {g : Y → V}
    {a₀ : Y} {A : Set Y} (hA : IsOpen A) (ha₀ : a₀ ∈ A) (hg : ContDiffOn ℝ 1 g A)
    (hgp : ∀ a ∈ A, f (p a) = g a) (hp : ContinuousOn p A)
    (hpo : ∀ B ⊆ A, IsOpen B → a₀ ∈ B → p '' B ∈ 𝓝 (p a₀))
    (hinj : Injective (fderiv ℝ g a₀)) (hLg : ∀ a ∈ A, (L (p a)).comp (fderiv ℝ g a) = 0)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (O : Set V) (G : V → F) (η : ℝ), IsOpen O ∧ g a₀ ∈ O ∧ 0 < η ∧ ContinuousOn G O ∧
      (∀ z ∈ O, ∃ w, dist z (f w) < η ∧ w ∈ p '' A) ∧
      ∀ w u, Q w u = u → ‖u‖ < η → f w + u ∈ O → ‖G (f w + u) - L w u‖ ≤ κ * ‖u‖ := by
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  set D₀ := fderiv ℝ g a₀ with hD₀
  obtain ⟨Λ, hΛ⟩ := D₀.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  set Λc : V →L[ℝ] Y := Λ.toContinuousLinearMap with hΛc
  have hΛD : Λc.comp D₀ = ContinuousLinearMap.id ℝ Y :=
    ContinuousLinearMap.ext fun y => LinearMap.congr_fun hΛ y
  have hgs : HasStrictFDerivAt g D₀ a₀ :=
    (hg.contDiffAt (hA.mem_nhds ha₀)).hasStrictFDerivAt one_ne_zero
  set k : Y → Y := fun a => Λc (g a) with hk
  have hks : HasStrictFDerivAt k ((ContinuousLinearEquiv.refl ℝ Y : Y ≃L[ℝ] Y) : Y →L[ℝ] Y)
      a₀ := by
    have h := (Λc.hasStrictFDerivAt (x := g a₀)).comp a₀ hgs
    rw [hΛD] at h
    exact h
  set h := hks.localInverse k _ a₀ with hh
  have hleft : ∀ᶠ a in 𝓝 a₀, h (k a) = a := hks.eventually_left_inverse
  have hright : ∀ᶠ b in 𝓝 (k a₀), k (h b) = b := hks.eventually_right_inverse
  have hha : h (k a₀) = a₀ := hks.localInverse_apply_image
  have hht : Tendsto h (𝓝 (k a₀)) (𝓝 a₀) := hks.localInverse_tendsto
  set M : ℝ := ‖L (p a₀)‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  set C : ℝ := 1 + (‖D₀‖ + 1) * (2 * ‖Λc‖) with hC
  have hC0 : 0 < C := by positivity
  set ε₁ : ℝ := κ / (2 * C) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  set ε₂ : ℝ := min (κ / (8 * M * (‖Λc‖ + 1))) (min 1 (1 / (2 * (‖Λc‖ + 1)))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (by positivity) (lt_min one_pos (by positivity))
  have happ := hgs.isLittleO.def (c := ε₂) hε₂0
  rw [nhds_prod_eq] at happ
  obtain ⟨S₁, hS₁, happ⟩ := (Filter.eventually_prod_self_iff
    (r := fun a b => ‖g a - g b - D₀ (a - b)‖ ≤ ε₂ * ‖a - b‖)).1 happ
  have hderiv : ∀ᶠ a in 𝓝 a₀, ‖fderiv ℝ g a - D₀‖ < ε₂ := by
    have hc : ContinuousAt (fderiv ℝ g) a₀ :=
      (hg.continuousOn_fderiv_of_isOpen hA le_rfl).continuousAt (hA.mem_nhds ha₀)
    have := Metric.tendsto_nhds.1 hc ε₂ hε₂0
    simpa only [dist_eq_norm] using this
  have hLp : ∀ᶠ a in 𝓝 a₀, ‖L (p a) - L (p a₀)‖ < min (ε₁ / 2) 1 := by
    have hc : ContinuousAt (fun a => L (p a)) a₀ :=
      hL.continuousAt.comp (hp.continuousAt (hA.mem_nhds ha₀))
    have := Metric.tendsto_nhds.1 hc (min (ε₁ / 2) 1) (lt_min (half_pos hε₁0) one_pos)
    simpa only [dist_eq_norm] using this
  have hgood : ∀ᶠ a in 𝓝 a₀, a ∈ A ∧ a ∈ S₁ ∧ h (k a) = a ∧ ‖fderiv ℝ g a - D₀‖ < ε₂ ∧
      ‖L (p a) - L (p a₀)‖ < min (ε₁ / 2) 1 := by
    filter_upwards [hA.mem_nhds ha₀, hS₁, hleft, hderiv, hLp] with a h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨B, hBsub, hBo, ha₀B⟩ := _root_.mem_nhds_iff.1 hgood
  have hBA : B ⊆ A := fun a ha => (hBsub ha).1
  have hN : f '' (p '' B)ᶜ ⊆ f '' (interior (p '' B))ᶜ :=
    image_mono (compl_subset_compl.2 interior_subset)
  set N : Set V := (f '' (interior (p '' B))ᶜ)ᶜ with hNdef
  have hNo : IsOpen N :=
    ((isOpen_interior.isClosed_compl.isCompact).image hf).isClosed.isOpen_compl
  have hfpa₀ : f (p a₀) = g a₀ := hgp a₀ ha₀
  have hgN : g a₀ ∈ N := by
    rintro ⟨w, hw, he⟩
    rw [← hfpa₀] at he
    exact hw (hfi he ▸ mem_interior_iff_mem_nhds.2 (hpo B hBA hBo ha₀B))
  have hfN : ∀ w, f w ∈ N → w ∈ p '' B := fun w hw =>
    interior_subset (s := p '' B) (by_contra fun hc => hw (mem_image_of_mem f hc))
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 hNo (g a₀) hgN
  have hc : Tendsto (fun z => h (Λc z)) (𝓝 (g a₀)) (𝓝 a₀) :=
    hht.comp (Λc.continuous.tendsto (g a₀))
  have hOgood : ∀ᶠ z in 𝓝 (g a₀),
      h (Λc z) ∈ B ∧ k (h (Λc z)) = Λc z ∧ dist z (g a₀) < min (r / 2) 1 := by
    have h1 := hc.eventually (hBo.mem_nhds ha₀B)
    have h2 := (Λc.continuous.tendsto (g a₀)).eventually hright
    filter_upwards [h1, h2, ball_mem_nhds (g a₀) (lt_min (half_pos hr) one_pos)] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨O, hOsub, hOo, hgO⟩ := _root_.mem_nhds_iff.1 hOgood
  have hhc : ContinuousOn (fun z => h (Λc z)) O := by
    intro z hz
    obtain ⟨h1, h2, -⟩ := hOsub hz
    have h3 := (hBsub h1)
    have h4 : HasStrictFDerivAt k (fderiv ℝ k (h (Λc z))) (h (Λc z)) := by
      refine ContDiffAt.hasStrictFDerivAt (n := 1) ?_ one_ne_zero
      exact Λc.contDiff.contDiffAt.comp _ (hg.contDiffAt (hA.mem_nhds h3.1))
    have hkd : fderiv ℝ k (h (Λc z)) = Λc.comp (fderiv ℝ g (h (Λc z))) :=
      (Λc.hasFDerivAt.comp _ ((hg.contDiffAt (hA.mem_nhds h3.1)).differentiableAt
        one_ne_zero).hasFDerivAt).fderiv
    have hsmall : ‖Λc.comp (fderiv ℝ g (h (Λc z))) - ContinuousLinearMap.id ℝ Y‖ < 1 := by
      rw [← hΛD, ← ContinuousLinearMap.comp_sub]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
      have h5 : ε₂ ≤ 1 / (2 * (‖Λc‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h6 := (h3.2.2.2.1.trans_le h5).le
      refine (mul_le_mul_of_nonneg_left h6 (norm_nonneg _)).trans_lt ?_
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [norm_nonneg Λc]
    have hbij : IsUnit (fderiv ℝ k (h (Λc z))) := by
      rw [hkd]
      have h7 : ‖1 - Λc.comp (fderiv ℝ g (h (Λc z)))‖ < 1 := by
        rw [norm_sub_rev]
        exact hsmall
      have h8 := (Units.oneSub _ h7).isUnit
      rwa [Units.val_oneSub, sub_sub_cancel] at h8
    obtain ⟨v, hv⟩ := hbij
    have h9 : HasStrictFDerivAt k
        ((ContinuousLinearEquiv.ofUnit v : Y ≃L[ℝ] Y) : Y →L[ℝ] Y) (h (Λc z)) := by
      have : ((ContinuousLinearEquiv.ofUnit v : Y ≃L[ℝ] Y) : Y →L[ℝ] Y) =
          fderiv ℝ k (h (Λc z)) := hv
      rw [this]
      exact h4
    set h' := h9.localInverse k _ (h (Λc z)) with hh'
    have h10 : ∀ᶠ z' in 𝓝 z, h (Λc z') = h' (Λc z') := by
      have h11 : Tendsto h' (𝓝 (Λc z)) (𝓝 (h (Λc z))) := by
        have := h9.localInverse_tendsto
        rwa [h2] at this
      have h12 : ∀ᶠ b in 𝓝 (Λc z), k (h' b) = b := by
        have := h9.eventually_right_inverse
        rwa [h2] at this
      have h13 := Λc.continuous.tendsto z
      filter_upwards [h13.eventually (h11.eventually (hBo.mem_nhds h1)), h13.eventually h12,
        hOo.mem_nhds hz] with z' e1 e2 e3
      have h14 := (hBsub e1).2.2.1
      rw [e2] at h14
      exact h14
    have h15 : ContinuousAt h' (Λc z) := by
      have := h9.to_localInverse.hasFDerivAt.continuousAt
      rwa [h2] at this
    refine ContinuousAt.continuousWithinAt ?_
    exact (h15.comp Λc.continuous.continuousAt).congr
      (h10.mono fun _ e => e.symm)
  refine ⟨O, fun z => L (p (h (Λc z))) (z - g (h (Λc z))), min (r / 2) 1, hOo, hgO,
    lt_min (half_pos hr) one_pos, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun z => p (h (Λc z))) O :=
      hp.comp hhc fun z hz => hBA (hOsub hz).1
    have h2 : ContinuousOn (fun z => g (h (Λc z))) O :=
      hg.continuousOn.comp hhc fun z hz => hBA (hOsub hz).1
    exact (hL.comp_continuousOn h1).clm_apply (continuousOn_id.sub h2)
  · intro z hz
    refine ⟨p a₀, ?_, mem_image_of_mem p ha₀⟩
    rw [hfpa₀]
    exact (hOsub hz).2.2
  · intro w u hu hn hz
    set z := f w + u with hzdef
    obtain ⟨ha'B, hka', hzr⟩ := hOsub hz
    set a' := h (Λc z) with ha'
    have hwN : f w ∈ N := by
      refine hrN (mem_ball.2 ?_)
      have h1 : dist (f w) z < r / 2 := by
        rw [hzdef, dist_self_add_right]
        exact hn.trans_le (min_le_left _ _)
      linarith [dist_triangle (f w) z (g a₀), min_le_left (r / 2) 1]
    obtain ⟨a, haB, haw⟩ := hfN w hwN
    have hfw : f w = g a := by rw [← haw, hgp a (hBA haB)]
    have hbad := hBsub haB
    have hbad' := hBsub ha'B
    have hsmall : ‖g a' - g a - D₀ (a' - a)‖ ≤ ε₂ * ‖a' - a‖ := happ a' hbad'.2.1 a hbad.2.1
    have hka : k a' - k a = Λc u := by
      rw [hka', hzdef, hfw]
      change Λc (g a + u) - Λc (g a) = Λc u
      rw [map_add, add_sub_cancel_left]
    have hdiff : ‖a' - a‖ ≤ 2 * ‖Λc‖ * ‖u‖ := by
      have h1 : Λc (g a' - g a - D₀ (a' - a)) = Λc u - (a' - a) := by
        rw [map_sub, map_sub, ← hka]
        congr 1
        exact DFunLike.congr_fun hΛD (a' - a)
      have h2 : ‖Λc u - (a' - a)‖ ≤ ‖a' - a‖ / 2 := by
        rw [← h1]
        refine (Λc.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hsmall (norm_nonneg _)).trans ?_)
        have h3 : ε₂ ≤ 1 / (2 * (‖Λc‖ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
        have h4 : ‖Λc‖ * ε₂ ≤ 1 / 2 := by
          refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans ?_
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith [norm_nonneg Λc]
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans_eq ?_
        ring
      have h5 := norm_sub_norm_le (a' - a) (Λc u)
      rw [norm_sub_rev (a' - a) (Λc u)] at h5
      have h6 := Λc.le_opNorm u
      linarith
    have hgd : ‖g a' - g a‖ ≤ (‖D₀‖ + 1) * ‖a' - a‖ := by
      have h1 : ε₂ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := norm_le_insert' (g a' - g a) (D₀ (a' - a))
      have h3 := D₀.le_opNorm (a' - a)
      have h4 := hsmall.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      rw [add_mul]
      linarith
    have hLw : L w = L (p a) := by rw [haw]
    have hzero : L w (fderiv ℝ g a (a' - a)) = 0 := by
      rw [hLw]
      exact DFunLike.congr_fun (hLg a (hBA haB)) (a' - a)
    have hz' : z - g a' = u - (g a' - g a) := by
      rw [hzdef, hfw]
      abel
    have hsplit : L (p a') (z - g a') - L w u =
        (L (p a') - L w) (u - (g a' - g a)) -
          L w (g a' - g a - fderiv ℝ g a (a' - a)) := by
      rw [hz', sub_apply, map_sub (L w) (g a' - g a), hzero, sub_zero, map_sub (L w)]
      abel
    have h1 : ‖L (p a') - L w‖ ≤ ε₁ := by
      have h2 := (hbad'.2.2.2.2.trans_le (min_le_left _ _)).le
      have h3 := (hbad.2.2.2.2.trans_le (min_le_left _ _)).le
      rw [hLw, ← sub_sub_sub_cancel_right _ _ (L (p a₀))]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have h2 : ‖u - (g a' - g a)‖ ≤ C * ‖u‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [hC, add_mul, one_mul, mul_assoc]
      exact add_le_add le_rfl (hgd.trans (mul_le_mul_of_nonneg_left hdiff (by positivity)))
    have h3 : ‖L w‖ ≤ M := by
      rw [hLw]
      have h4 := (hbad.2.2.2.2.trans_le (min_le_right _ _)).le
      have h5 := norm_le_insert' (L (p a)) (L (p a₀))
      rw [hM]
      linarith
    have h4 : ‖g a' - g a - fderiv ℝ g a (a' - a)‖ ≤ 2 * ε₂ * ‖a' - a‖ := by
      have h5 : g a' - g a - fderiv ℝ g a (a' - a) =
          (g a' - g a - D₀ (a' - a)) - (fderiv ℝ g a - D₀) (a' - a) := by
        rw [sub_apply]
        abel
      rw [h5]
      refine (norm_sub_le _ _).trans ?_
      have h6 := (fderiv ℝ g a - D₀).le_opNorm (a' - a)
      have h7 := mul_le_mul_of_nonneg_right hbad.2.2.2.1.le (norm_nonneg (a' - a))
      linarith
    change ‖L (p a') (z - g a') - L w u‖ ≤ κ * ‖u‖
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have t1 : ‖(L (p a') - L w) (u - (g a' - g a))‖ ≤ κ / 2 * ‖u‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul h1 h2 (norm_nonneg _) hε₁0.le).trans_eq ?_
      rw [hε₁]
      field_simp
    have t2 : ‖L w (g a' - g a - fderiv ℝ g a (a' - a))‖ ≤ κ / 2 * ‖u‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h5 : ε₂ ≤ κ / (8 * M * (‖Λc‖ + 1)) := min_le_left _ _
      have h6 : ‖g a' - g a - fderiv ℝ g a (a' - a)‖ ≤
          2 * (κ / (8 * M * (‖Λc‖ + 1))) * (2 * (‖Λc‖ + 1) * ‖u‖) := by
        refine h4.trans (mul_le_mul (by linarith) (hdiff.trans ?_) (norm_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      refine (mul_le_mul h3 h6 (norm_nonneg _) hM0.le).trans_eq ?_
      field_simp
      ring
    linarith

end Novikov.HomotopySphere.Framed
