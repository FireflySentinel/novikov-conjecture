module

public import Novikov.SmoothStructure.Basic
public import Novikov.StableHomeomorphism.Germ.Global
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings
public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section

noncomputable section

open Set Filter Topology Metric Function WithLp
open OAI.GeometricTopology.InvarianceOfDomain

namespace Novikov

section Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem continuous_inversionConj (G : E ≃ₜ E) (h0 : G 0 = 0) :
    Continuous (sphereInversion ∘ G ∘ sphereInversion) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine Metric.continuousAt_iff.mpr fun ε hε => ?_
    obtain ⟨R, hR0, hR⟩ := ((isCompact_closedBall (0 : E) ε⁻¹).image
      G.symm.continuous).isBounded.exists_pos_norm_le
    refine ⟨R⁻¹, inv_pos.mpr hR0, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    simp only [comp_apply, sphereInversion_zero, h0, dist_zero_right, norm_sphereInversion]
    rcases eq_or_ne y 0 with rfl | hy0
    · rwa [sphereInversion_zero, h0, norm_zero, inv_zero]
    refine inv_lt_of_inv_lt₀ hε (not_le.mp fun hc => ?_)
    have h1 := hR _ (mem_image_of_mem G.symm (mem_closedBall_zero_iff.mpr hc))
    rw [G.symm_apply_apply, norm_sphereInversion] at h1
    exact hy.not_ge (inv_le_of_inv_le₀ (norm_pos_iff.mpr hy0) h1)
  have h1 : G (sphereInversion z) ≠ 0 := fun hc =>
    hz (sphereInversion_eq_zero.mp (G.injective (hc.trans h0.symm)))
  have h2 : ∀ w : E, w ≠ 0 → ContinuousAt sphereInversion w := fun w hw =>
    continuousOn_sphereInversion.continuousAt (isOpen_compl_singleton.mem_nhds hw)
  exact ContinuousAt.comp (g := sphereInversion) (f := G ∘ sphereInversion) (h2 _ h1)
    (ContinuousAt.comp (g := G) (f := sphereInversion) G.continuous.continuousAt (h2 z hz))

def inversionConj (G : E ≃ₜ E) (h0 : G 0 = 0) : E ≃ₜ E where
  toFun := sphereInversion ∘ G ∘ sphereInversion
  invFun := sphereInversion ∘ G.symm ∘ sphereInversion
  left_inv z := by
    simp only [comp_apply, sphereInversion_involutive (G _), G.symm_apply_apply,
      sphereInversion_involutive z]
  right_inv z := by
    simp only [comp_apply, sphereInversion_involutive (G.symm _), G.apply_symm_apply,
      sphereInversion_involutive z]
  continuous_toFun := continuous_inversionConj G h0
  continuous_invFun :=
    continuous_inversionConj G.symm (by rw [← h0, G.symm_apply_apply, h0])

end Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev UpperHalf (E : Type*) [NormedAddCommGroup E] : Set (WithLp 1 (E × ℝ)) :=
  {z | 0 ≤ z.snd}

omit [NormedSpace ℝ E] in
theorem isClosed_upperHalf : IsClosed (UpperHalf E) :=
  isClosed_le continuous_const (WithLp.prod_continuous_ofLp 1 E ℝ).snd

omit [NormedSpace ℝ E] in
theorem norm_eq_norm_fst_add_abs_snd (z : WithLp 1 (E × ℝ)) : ‖z‖ = ‖z.fst‖ + |z.snd| :=
  WithLp.prod_norm_eq_of_L1 z

theorem exists_absorb_collar [FiniteDimensional ℝ E] {h δ : E → ℝ} (hh : Continuous h)
    (hδ : Continuous δ) (hδ0 : ∀ w, 0 ≤ δ w) (hδh : ∀ w, δ w ≤ h w / 2) (hh1 : ∀ w, h w ≤ 1)
    (hpos : ∀ w, 0 < h w → 0 < δ w) :
    ∃ θ : {z : WithLp 1 (E × ℝ) | -h z.fst ≤ z.snd} ≃ₜ UpperHalf E, ∀ z,
      (θ z : WithLp 1 (E × ℝ)).fst = (z : WithLp 1 (E × ℝ)).fst ∧
      (θ z : WithLp 1 (E × ℝ)).snd = max (z : WithLp 1 (E × ℝ)).snd
        (δ (z : WithLp 1 (E × ℝ)).fst * ((z : WithLp 1 (E × ℝ)).snd +
          h (z : WithLp 1 (E × ℝ)).fst) /
          (δ (z : WithLp 1 (E × ℝ)).fst + h (z : WithLp 1 (E × ℝ)).fst)) := by
  set Ω : Set (WithLp 1 (E × ℝ)) := {z | -h z.fst ≤ z.snd} with hΩ
  have hfst : Continuous fun z : WithLp 1 (E × ℝ) => z.fst :=
    (WithLp.prod_continuous_ofLp 1 E ℝ).fst
  have hsnd : Continuous fun z : WithLp 1 (E × ℝ) => z.snd :=
    (WithLp.prod_continuous_ofLp 1 E ℝ).snd
  have hh0 : ∀ w, 0 ≤ h w := fun w => by linarith [hδ0 w, hδh w]
  set lam : E → ℝ := fun w => δ w / (δ w + h w) with hlam
  have hlam0 : ∀ w, 0 ≤ lam w := fun w => div_nonneg (hδ0 w) (add_nonneg (hδ0 w) (hh0 w))
  have hlam1 : ∀ w, lam w ≤ 1 := fun w =>
    div_le_one_of_le₀ (le_add_of_nonneg_right (hh0 w)) (add_nonneg (hδ0 w) (hh0 w))
  set c : WithLp 1 (E × ℝ) → ℝ := fun z =>
    max 0 (lam z.fst * (z.snd + h z.fst) - z.snd) with hc
  have hc0 : ∀ z, 0 ≤ c z := fun z => le_max_left _ _
  have hch : ∀ z ∈ Ω, c z ≤ h z.fst := by
    intro z hz
    refine max_le (hh0 _) ?_
    have h1 : 0 ≤ (1 - lam z.fst) * (z.snd + h z.fst) :=
      mul_nonneg (sub_nonneg.mpr (hlam1 _)) (neg_le_iff_add_nonneg.mp hz)
    linarith
  have hcc : ContinuousOn c Ω := by
    intro z hz
    rcases (hh0 z.fst).eq_or_lt with h0 | h0
    · have h1 : c z = 0 := le_antisymm (h0.symm ▸ hch z hz) (hc0 z)
      rw [ContinuousWithinAt, h1]
      refine squeeze_zero' (Eventually.of_forall hc0) (eventually_mem_nhdsWithin.mono hch) ?_
      have h2 : Tendsto (fun y : WithLp 1 (E × ℝ) => h y.fst) (𝓝[Ω] z) (𝓝 (h z.fst)) :=
        (hh.comp hfst).continuousWithinAt
      rwa [← h0] at h2
    have h1 : ContinuousAt (fun y : WithLp 1 (E × ℝ) => lam y.fst) z :=
      (hδ.comp hfst).continuousAt.div ((hδ.comp hfst).add (hh.comp hfst)).continuousAt
        (add_pos_of_nonneg_of_pos (hδ0 _) h0).ne'
    have h2 : ContinuousAt (fun y : WithLp 1 (E × ℝ) => lam y.fst * (y.snd + h y.fst) - y.snd) z :=
      (h1.mul (hsnd.add (hh.comp hfst)).continuousAt).sub hsnd.continuousAt
    exact (continuous_max.continuousAt.comp
      ((continuousAt_const (y := (0 : ℝ))).prodMk h2)).continuousWithinAt
  set τ : WithLp 1 (E × ℝ) → WithLp 1 (E × ℝ) := fun z => toLp 1 (z.fst, z.snd + c z) with hτ
  have hτsnd : ∀ z, (τ z).snd = max z.snd (lam z.fst * (z.snd + h z.fst)) := by
    intro z
    change z.snd + max 0 _ = _
    rw [← max_add_add_left, add_zero, add_sub_cancel]
  have hτH : ∀ z ∈ Ω, τ z ∈ UpperHalf E := by
    intro z hz
    change 0 ≤ (τ z).snd
    rw [hτsnd]
    exact le_max_of_le_right (mul_nonneg (hlam0 _) (neg_le_iff_add_nonneg.mp hz))
  set θ : Ω → UpperHalf E := fun z => ⟨τ z, hτH z z.2⟩ with hθ
  have hθc : Continuous θ := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun z : Ω => c z := continuousOn_iff_continuous_domRestrict.mp hcc
    exact (WithLp.prod_continuous_toLp 1 E ℝ).comp
      ((hfst.comp continuous_subtype_val).prodMk ((hsnd.comp continuous_subtype_val).add h1))
  have hθi : Injective θ := by
    intro a b hab
    have h1 : τ a = τ b := congrArg Subtype.val hab
    have h2 := congrArg (fun z : WithLp 1 (E × ℝ) => z.fst) h1
    change (a : WithLp 1 (E × ℝ)).fst = (b : WithLp 1 (E × ℝ)).fst at h2
    have h3 := congrArg (fun z : WithLp 1 (E × ℝ) => z.snd) h1
    simp only [hτsnd, ← h2] at h3
    set w : E := (a : WithLp 1 (E × ℝ)).fst with hw
    have ha : -h w ≤ (a : WithLp 1 (E × ℝ)).snd := a.2
    have hb : -h w ≤ (b : WithLp 1 (E × ℝ)).snd := h2.symm ▸ b.2
    have h4 : (a : WithLp 1 (E × ℝ)).snd = (b : WithLp 1 (E × ℝ)).snd := by
      rcases (hh0 w).eq_or_lt with h0 | h0
      · have h5 : lam w = 0 := by
          have h6 : δ w = 0 := le_antisymm (by linarith [hδh w]) (hδ0 w)
          rw [hlam]
          simp only [h6, zero_div]
        rw [← h0, neg_zero] at ha hb
        rwa [h5, zero_mul, zero_mul, max_eq_left ha, max_eq_left hb] at h3
      have h5 : 0 < lam w := div_pos (hpos w h0) (add_pos_of_nonneg_of_pos (hδ0 _) h0)
      have hm : StrictMono fun t => max t (lam w * (t + h w)) := fun s t hst =>
        max_lt_max hst (mul_lt_mul_of_pos_left (add_lt_add_left hst _) h5)
      exact hm.injective h3
    exact Subtype.ext ((WithLp.ofLp_injective 1) (Prod.ext h2 h4))
  have hθs : Surjective θ := by
    intro y
    have hy : 0 ≤ (y : WithLp 1 (E × ℝ)).snd := y.2
    set w : E := (y : WithLp 1 (E × ℝ)).fst with hw
    set s : ℝ := (y : WithLp 1 (E × ℝ)).snd with hs
    suffices ∃ t, -h w ≤ t ∧ max t (lam w * (t + h w)) = s by
      obtain ⟨t, ht, hts⟩ := this
      refine ⟨⟨toLp 1 (w, t), ht⟩, Subtype.ext ?_⟩
      refine (WithLp.ofLp_injective 1) (Prod.ext rfl ?_)
      change (τ (toLp 1 (w, t))).snd = s
      rw [hτsnd]
      exact hts
    have hd : 0 ≤ δ w + h w := add_nonneg (hδ0 w) (hh0 w)
    by_cases hsδ : δ w ≤ s
    · refine ⟨s, by linarith [hh0 w], max_eq_left ?_⟩
      rw [hlam]
      dsimp only
      rw [div_mul_eq_mul_div]
      refine div_le_of_le_mul₀ hd hy ?_
      nlinarith [mul_le_mul_of_nonneg_right hsδ (hh0 w)]
    have hδw : 0 < δ w := hy.trans_lt (not_le.mp hsδ)
    have hhw : 0 < h w := by linarith [hδh w]
    have h1 : lam w * (s * (δ w + h w) / δ w - h w + h w) = s := by
      have h2 : δ w + h w ≠ 0 := (add_pos hδw hhw).ne'
      rw [hlam]
      field_simp
      ring
    refine ⟨s * (δ w + h w) / δ w - h w,
      by linarith [div_nonneg (mul_nonneg hy hd) hδw.le], ?_⟩
    rw [h1, max_eq_right]
    rw [sub_le_iff_le_add, div_le_iff₀ hδw]
    nlinarith [mul_le_mul_of_nonneg_right (not_le.mp hsδ).le hhw.le]
  have hθp : IsProperMap θ := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hθc, fun C hC => ?_⟩
    have : ProperSpace Ω := by
      have h1 : IsClosed Ω := isClosed_le (hh.comp hfst).neg hsnd
      exact ProperSpace.of_isClosed h1
    obtain ⟨R, -, hR⟩ := (hC.image continuous_subtype_val).isBounded.exists_pos_norm_le
    have h0 : (0 : WithLp 1 (E × ℝ)) ∈ Ω := neg_nonpos.mpr (hh0 _)
    refine (isCompact_closedBall (⟨0, h0⟩ : Ω) (R + 1)).of_isClosed_subset
      (hC.isClosed.preimage hθc) fun z hz => mem_closedBall.mpr ?_
    rw [Subtype.dist_eq, dist_zero_right]
    have h1 : ‖τ z‖ ≤ R := hR _ (mem_image_of_mem Subtype.val (show θ z ∈ C from hz))
    have h2 : (z : WithLp 1 (E × ℝ)) = τ z - toLp 1 (0, c z) := by
      refine (WithLp.ofLp_injective 1) (Prod.ext ?_ ?_)
      · change (z : WithLp 1 (E × ℝ)).fst = (z : WithLp 1 (E × ℝ)).fst - 0
        rw [sub_zero]
      · change (z : WithLp 1 (E × ℝ)).snd = (z : WithLp 1 (E × ℝ)).snd + c z - c z
        rw [add_sub_cancel_right]
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
    rw [norm_eq_norm_fst_add_abs_snd]
    change ‖(0 : E)‖ + |c z| ≤ 1
    rw [norm_zero, zero_add, abs_of_nonneg (hc0 _)]
    exact (hch z z.2).trans (hh1 _)
  refine ⟨(Equiv.ofBijective θ ⟨hθi, hθs⟩).toHomeomorphOfContinuousClosed hθc hθp.isClosedMap,
    fun z => ⟨rfl, ?_⟩⟩
  change (τ z).snd = _
  rw [hτsnd, div_mul_eq_mul_div]

theorem exists_upperHalf_homeomorph_eqOn_closedBall [FiniteDimensional ℝ E] [Nontrivial E]
    {g : WithLp 1 (E × ℝ) → WithLp 1 (E × ℝ)} (hgc : ContinuousOn g (ball 0 2))
    (hgi : InjOn g (ball 0 2)) (hfix : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, z.snd ≤ 0 → g z = z)
    (hup : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, 0 < z.snd → 0 < (g z).snd) :
    ∃ F : UpperHalf E ≃ₜ UpperHalf E, ∀ z : UpperHalf E, ‖(z : WithLp 1 (E × ℝ))‖ ≤ 1 →
      (F z : WithLp 1 (E × ℝ)) = g z := by
  have hfst : Continuous fun z : WithLp 1 (E × ℝ) => z.fst :=
    (WithLp.prod_continuous_ofLp 1 E ℝ).fst
  have hcb : closedBall (0 : WithLp 1 (E × ℝ)) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hmem : ∀ z : WithLp 1 (E × ℝ), ‖z‖ ≤ 1 → z ∈ ball (0 : WithLp 1 (E × ℝ)) 2 := fun z hz =>
    hcb (mem_closedBall_zero_iff.mpr hz)
  have hg0 : g 0 = 0 := hfix 0 (mem_ball_self two_pos) le_rfl
  have hgH : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, 0 ≤ z.snd → 0 ≤ (g z).snd := by
    intro z hz h0
    rcases h0.eq_or_lt with h1 | h1
    · rw [hfix z hz h1.symm.le]
      exact h0
    · exact (hup z hz h1).le
  have hrank : 1 < Module.rank ℝ (WithLp 1 (E × ℝ)) := by
    rw [(WithLp.linearEquiv 1 ℝ (E × ℝ)).rank_eq]
    refine Module.one_lt_rank_of_one_lt_finrank ?_
    rw [Module.finrank_prod, Module.finrank_self]
    exact Nat.lt_add_of_pos_left Module.finrank_pos
  obtain ⟨G, hG⟩ := exists_homeomorph_eqOn_closedBall hrank hgc hgi
    (fun V hV hVo => open_eqdim rfl (hgc.mono hV) (hgi.mono hV) hVo) hg0
  have hG' : ∀ z : WithLp 1 (E × ℝ), ‖z‖ ≤ 1 → G z = g z := fun z hz =>
    hG (mem_closedBall_zero_iff.mpr hz)
  have hG0 : G 0 = 0 := by rw [hG' 0 (by rw [norm_zero]; exact zero_le_one), hg0]
  set ψ := inversionConj G hG0 with hψ
  have hψv : ∀ z, ψ z = sphereInversion (G (sphereInversion z)) := fun _ => rfl
  have hinvH : ∀ z : WithLp 1 (E × ℝ), 0 ≤ z.snd → 0 ≤ (sphereInversion z).snd := fun z hz =>
    mul_nonneg (inv_nonneg.mpr (sq_nonneg ‖z‖)) hz
  have hinvL : ∀ z : WithLp 1 (E × ℝ), z.snd ≤ 0 → (sphereInversion z).snd ≤ 0 := fun z hz =>
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg ‖z‖)) hz
  have hinvn : ∀ z : WithLp 1 (E × ℝ), 1 ≤ ‖z‖ → ‖sphereInversion z‖ ≤ 1 := fun z hz => by
    rw [norm_sphereInversion]
    exact inv_le_one_of_one_le₀ hz
  have hψlow : ∀ z : WithLp 1 (E × ℝ), 1 ≤ ‖z‖ → z.snd ≤ 0 → ψ z = z := by
    intro z hz h0
    rw [hψv, hG' _ (hinvn z hz), hfix _ (hmem _ (hinvn z hz)) (hinvL z h0),
      sphereInversion_involutive]
  have hψsph : ∀ z : WithLp 1 (E × ℝ), ‖z‖ = 1 → ψ z = sphereInversion (g z) := by
    intro z hz
    rw [hψv, sphereInversion_of_norm_eq_one hz, hG' z hz.le]
  have hψsymm : ∀ u, ψ.symm (sphereInversion (G u)) = sphereInversion u := by
    intro u
    rw [ψ.symm_apply_eq, hψv, sphereInversion_involutive]
  have hlower : ∀ z : WithLp 1 (E × ℝ), ‖z‖ ≤ 1 → z.snd ≤ 0 → ‖ψ.symm z‖ ≤ 1 := by
    intro z hz h0
    rcases hz.eq_or_lt with h1 | h1
    · rw [show ψ.symm z = z from ψ.symm_apply_eq.mpr (hψlow z h1.ge h0).symm]
      exact hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [show ψ.symm (0 : WithLp 1 (E × ℝ)) = 0 from ψ.symm_apply_eq.mpr
        (by rw [hψv, sphereInversion_zero, hG0, sphereInversion_zero]), norm_zero]
      exact zero_le_one
    set a : WithLp 1 (E × ℝ) := G.symm (sphereInversion z) with ha
    have hGa : G a = sphereInversion z := G.apply_symm_apply _
    have h2 : ψ.symm z = sphereInversion a := by
      have h3 := hψsymm a
      rwa [hGa, sphereInversion_involutive] at h3
    rw [h2]
    refine hinvn a (not_lt.mp fun hc => ?_)
    have h3 : g a = sphereInversion z := (hG' a hc.le).symm.trans hGa
    have h4 : a.snd ≤ 0 := not_lt.mp fun h5 =>
      (hup a (hmem a hc.le) h5).not_ge (h3 ▸ hinvL z h0)
    have h5 : a = sphereInversion z := (hfix a (hmem a hc.le) h4).symm.trans h3
    rw [h5, norm_sphereInversion] at hc
    exact h1.not_ge (le_of_lt ((inv_lt_one₀ (norm_pos_iff.mpr hz0)).mp hc))
  set S : Set (WithLp 1 (E × ℝ)) := ψ '' (sphere 0 1 ∩ UpperHalf E) with hS
  have hSc : IsClosed S :=
    (((isCompact_sphere 0 1).inter_right isClosed_upperHalf).image ψ.continuous).isClosed
  have hSne : S.Nonempty := by
    refine Set.Nonempty.image _ ⟨toLp 1 (0, 1), ?_, zero_le_one' ℝ⟩
    rw [mem_sphere_zero_iff_norm, norm_eq_norm_fst_add_abs_snd]
    change ‖(0 : E)‖ + |(1 : ℝ)| = 1
    rw [norm_zero, zero_add, abs_one]
  have hSH : ∀ y ∈ S, 0 ≤ y.snd := by
    rintro _ ⟨z, ⟨hz, h0⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hψsph z hz]
    exact hinvH _ (hgH z (hmem z hz.le) h0)
  set h : E → ℝ := fun w => max 0 (1 - ‖w‖) with hhdef
  set δ : E → ℝ := fun w => min (h w / 2) (infDist (toLp 1 (w, 0)) S / 2) with hδdef
  have hhc : Continuous h := continuous_const.max (continuous_const.sub continuous_norm)
  have hδc : Continuous δ :=
    (hhc.div_const 2).min (((continuous_infDist_pt S).comp
      ((WithLp.prod_continuous_toLp 1 E ℝ).comp (continuous_id.prodMk continuous_const))).div_const
      2)
  have hh0 : ∀ w, 0 ≤ h w := fun w => le_max_left _ _
  have hh1 : ∀ w, h w ≤ 1 := fun w => max_le zero_le_one (sub_le_self _ (norm_nonneg w))
  have hδ0 : ∀ w, 0 ≤ δ w := fun w =>
    le_min (div_nonneg (hh0 w) zero_le_two) (div_nonneg infDist_nonneg zero_le_two)
  have hδh : ∀ w, δ w ≤ h w / 2 := fun w => min_le_left _ _
  have hhpos : ∀ w, 0 < h w → ‖w‖ < 1 ∧ h w = 1 - ‖w‖ := by
    intro w hw
    have h1 : ‖w‖ < 1 := by
      refine not_le.mp fun hc => hw.not_ge (max_le le_rfl (sub_nonpos.mpr hc))
    exact ⟨h1, max_eq_right (sub_nonneg.mpr h1.le)⟩
  have hflat : ∀ w : E, ‖w‖ < 1 → toLp 1 (w, (0 : ℝ)) ∉ S := by
    rintro w hw ⟨z, ⟨hz, h0⟩, he⟩
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hψsph z hz] at he
    have h1 : g z = sphereInversion (toLp 1 (w, 0)) := by
      rw [← he, sphereInversion_involutive]
    have h2 : z.snd ≤ 0 := not_lt.mp fun h3 => by
      have h4 := hup z (hmem z hz.le) h3
      rw [h1] at h4
      exact h4.not_ge (hinvL _ le_rfl)
    rw [hfix z (hmem z hz.le) h2] at h1
    rw [h1, norm_sphereInversion, inv_eq_one, norm_eq_norm_fst_add_abs_snd] at hz
    change ‖w‖ + |(0 : ℝ)| = 1 at hz
    rw [abs_zero, add_zero] at hz
    exact hw.ne hz
  have hδpos : ∀ w, 0 < h w → 0 < δ w := fun w hw =>
    lt_min (half_pos hw) (half_pos ((hSc.notMem_iff_infDist_pos hSne).mp
      (hflat w (hhpos w hw).1)))
  have hδS : ∀ y ∈ S, δ y.fst ≤ y.snd / 2 := by
    intro y hy
    refine (min_le_right _ _).trans (div_le_div_of_nonneg_right ?_ zero_le_two)
    refine (infDist_le_dist_of_mem hy).trans_eq ?_
    rw [dist_eq_norm, norm_eq_norm_fst_add_abs_snd]
    change ‖y.fst - y.fst‖ + |0 - y.snd| = y.snd
    rw [sub_self, norm_zero, zero_add, zero_sub, abs_neg, abs_of_nonneg (hSH y hy)]
  have hθex := exists_absorb_collar hhc hδc hδ0 hδh hh1 hδpos
  set Ω : Set (WithLp 1 (E × ℝ)) := {z | -h z.fst ≤ z.snd} with hΩ
  obtain ⟨θ, hθ⟩ := hθex
  have hHΩ : ∀ z : WithLp 1 (E × ℝ), 0 ≤ z.snd → z ∈ Ω := fun z hz =>
    (neg_nonpos.mpr (hh0 _)).trans hz
  have hlowΩ : ∀ z : WithLp 1 (E × ℝ), ‖z‖ ≤ 1 → z.snd ≤ 0 → z ∈ Ω := by
    intro z hz h0
    change -h z.fst ≤ z.snd
    rw [norm_eq_norm_fst_add_abs_snd, abs_of_nonpos h0] at hz
    have h1 : 1 - ‖z.fst‖ ≤ h z.fst := le_max_right _ _
    linarith
  have hθfix : ∀ z : Ω, δ (z : WithLp 1 (E × ℝ)).fst ≤ (z : WithLp 1 (E × ℝ)).snd →
      (θ z : WithLp 1 (E × ℝ)) = z := by
    intro z hz
    refine (WithLp.ofLp_injective 1) (Prod.ext (hθ z).1 ((hθ z).2.trans (max_eq_left ?_)))
    refine div_le_of_le_mul₀ (add_nonneg (hδ0 _) (hh0 _)) ((hδ0 _).trans hz) ?_
    nlinarith [mul_le_mul_of_nonneg_right hz (hh0 (z : WithLp 1 (E × ℝ)).fst)]
  have hθA : ∀ A : Set (WithLp 1 (E × ℝ)),
      (∀ w t, ‖w‖ < 1 → 0 ≤ t → t ≤ δ w → toLp 1 (w, t) ∈ A) →
      (∀ z : WithLp 1 (E × ℝ), ‖z‖ ≤ 1 → z.snd ≤ 0 → z ∈ A) →
      ∀ z : Ω, (θ z : WithLp 1 (E × ℝ)) ∈ A ↔ (z : WithLp 1 (E × ℝ)) ∈ A := by
    intro A hcollar hlow z
    rcases le_or_gt (δ (z : WithLp 1 (E × ℝ)).fst) (z : WithLp 1 (E × ℝ)).snd with h1 | h1
    · rw [hθfix z h1]
    have hz : -h (z : WithLp 1 (E × ℝ)).fst ≤ (z : WithLp 1 (E × ℝ)).snd := z.2
    have hhz : 0 < h (z : WithLp 1 (E × ℝ)).fst := by
      refine (hh0 _).lt_of_ne fun h0 => ?_
      have h2 := hδh (z : WithLp 1 (E × ℝ)).fst
      rw [← h0] at h2 hz
      linarith
    obtain ⟨hw, hhw⟩ := hhpos _ hhz
    have h2 : (θ z : WithLp 1 (E × ℝ)) ∈ A := by
      have h3 : 0 ≤ (θ z : WithLp 1 (E × ℝ)).snd := (θ z).2
      have h4 : (θ z : WithLp 1 (E × ℝ)).snd ≤ δ (z : WithLp 1 (E × ℝ)).fst := by
        rw [(hθ z).2]
        refine max_le h1.le (div_le_of_le_mul₀ (add_nonneg (hδ0 _) (hh0 _)) (hδ0 _) ?_)
        exact mul_le_mul_of_nonneg_left (by linarith) (hδ0 _)
      have h5 := hcollar _ _ hw h3 h4
      rwa [← (hθ z).1] at h5
    refine iff_of_true h2 ?_
    rcases le_or_gt 0 (z : WithLp 1 (E × ℝ)).snd with h3 | h3
    · exact hcollar _ _ hw h3 h1.le
    refine hlow _ ?_ h3.le
    rw [norm_eq_norm_fst_add_abs_snd, abs_of_neg h3]
    linarith
  set B : Set (WithLp 1 (E × ℝ)) := closedBall 0 1 with hB
  set A : Set (WithLp 1 (E × ℝ)) := ψ.symm ⁻¹' B with hA
  have hAm : ∀ z, z ∈ A ↔ ‖ψ.symm z‖ ≤ 1 := fun z => mem_closedBall_zero_iff
  have hBm : ∀ z, z ∈ B ↔ ‖z‖ ≤ 1 := fun z => mem_closedBall_zero_iff
  have hcollarn : ∀ w : E, ∀ t, ‖w‖ < 1 → 0 ≤ t → t ≤ δ w → ‖toLp 1 (w, t)‖ < 1 := by
    intro w t hw h0 ht
    rw [norm_eq_norm_fst_add_abs_snd]
    change ‖w‖ + |t| < 1
    have h1 : h w = 1 - ‖w‖ := max_eq_right (sub_nonneg.mpr hw.le)
    have h2 := hδh w
    rw [abs_of_nonneg h0]
    linarith
  have hBiff : ∀ z : Ω, (θ z : WithLp 1 (E × ℝ)) ∈ B ↔ (z : WithLp 1 (E × ℝ)) ∈ B :=
    hθA B (fun w t hw h0 ht => (hBm _).mpr (hcollarn w t hw h0 ht).le)
      fun z hz _ => (hBm _).mpr hz
  have hAiff : ∀ z : Ω, (θ z : WithLp 1 (E × ℝ)) ∈ A ↔ (z : WithLp 1 (E × ℝ)) ∈ A := by
    refine hθA A (fun w t hw h0 ht => (hAm _).mpr ?_) fun z hz h1 => (hAm _).mpr (hlower z hz h1)
    have hhw : h w = 1 - ‖w‖ := max_eq_right (sub_nonneg.mpr hw.le)
    set p : ℝ → ℝ := fun s => ‖ψ.symm (toLp 1 (w, s))‖ with hp
    have hpc : Continuous p := (ψ.symm.continuous.comp
      ((WithLp.prod_continuous_toLp 1 E ℝ).comp (continuous_const.prodMk continuous_id))).norm
    have hne : ∀ s ∈ Icc 0 t, p s ≠ 1 := by
      intro s hs hc
      set y : WithLp 1 (E × ℝ) := ψ.symm (toLp 1 (w, s)) with hy
      have hψy : ψ y = toLp 1 (w, s) := ψ.apply_symm_apply _
      rcases le_total y.snd 0 with h1 | h1
      · have h2 : y = toLp 1 (w, s) := (hψlow y hc.ge h1).symm.trans hψy
        have h3 := hcollarn w s hw hs.1 (hs.2.trans ht)
        exact h3.ne (h2 ▸ hc)
      have h2 : toLp 1 (w, s) ∈ S := hψy ▸ mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.mpr hc, h1⟩
      have h3 : δ w ≤ s / 2 := hδS _ h2
      have h4 : s = 0 := by linarith [hs.1, hs.2]
      exact hflat w hw (h4 ▸ h2)
    have hp0 : p 0 < 1 := by
      refine lt_of_le_of_ne (hlower _ ?_ le_rfl) (hne 0 (left_mem_Icc.mpr h0))
      exact (hcollarn w 0 hw le_rfl (hδ0 w)).le
    refine not_lt.mp fun hc => ?_
    obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc h0 hpc.continuousOn ⟨hp0.le, hc.le⟩
    exact hne s hs hs1
  have hAΩ : ∀ z ∈ A, z ∈ Ω := by
    intro z hz
    rcases le_total 0 z.snd with h0 | h0
    · exact hHΩ z h0
    refine hlowΩ z (not_lt.mp fun hc => ?_) h0
    rw [hAm, show ψ.symm z = z from ψ.symm_apply_eq.mpr (hψlow z hc.le h0).symm] at hz
    exact hc.not_ge hz
  have hBΩ : ∀ z ∈ B, z ∈ Ω := by
    intro z hz
    rcases le_total 0 z.snd with h0 | h0
    · exact hHΩ z h0
    exact hlowΩ z ((hBm z).mp hz) h0
  set C : Set (UpperHalf E) := {y | ‖(y : WithLp 1 (E × ℝ))‖ ≤ 1} with hC
  have hsymmB : ∀ y : C, (θ.symm y.1 : WithLp 1 (E × ℝ)) ∈ B := fun y =>
    (hBiff (θ.symm y.1)).mp (by rw [θ.apply_symm_apply]; exact (hBm _).mpr y.2)
  have hψA : ∀ z ∈ B, ψ z ∈ A := fun z hz => by
    change ψ.symm (ψ z) ∈ B
    rwa [ψ.symm_apply_apply]
  set m : C → Ω := fun y => ⟨ψ (θ.symm y.1), hAΩ _ (hψA _ (hsymmB y))⟩ with hm
  set Φ : C → UpperHalf E := fun y => θ (m y) with hΦ
  have hΦc : Continuous Φ := θ.continuous.comp
    ((ψ.continuous.comp (continuous_subtype_val.comp
      (θ.symm.continuous.comp continuous_subtype_val))).subtype_mk _)
  have hΦi : Injective Φ := fun a b hab => by
    have h1 : ψ (θ.symm a.1) = ψ (θ.symm b.1) := congrArg Subtype.val (θ.injective hab)
    exact Subtype.ext (θ.symm.injective (Subtype.ext (ψ.injective h1)))
  have hΦA : ∀ y, (Φ y : WithLp 1 (E × ℝ)) ∈ A := fun y =>
    (hAiff (m y)).mpr (hψA _ (hsymmB y))
  have hΦs : ∀ u : UpperHalf E, (u : WithLp 1 (E × ℝ)) ∈ A → ∃ y, Φ y = u := by
    intro u hu
    have h1 : (θ.symm u : WithLp 1 (E × ℝ)) ∈ A :=
      (hAiff (θ.symm u)).mp (by rw [θ.apply_symm_apply]; exact hu)
    have h2 : ψ.symm (θ.symm u) ∈ B := h1
    set z : Ω := ⟨ψ.symm (θ.symm u), hBΩ _ h2⟩ with hz
    have h3 : ‖(θ z : WithLp 1 (E × ℝ))‖ ≤ 1 := (hBm _).mp ((hBiff z).mpr h2)
    refine ⟨⟨θ z, h3⟩, ?_⟩
    change θ (m _) = u
    rw [show m ⟨θ z, h3⟩ = θ.symm u from Subtype.ext (by
      change ψ (θ.symm (θ z)) = _
      rw [θ.symm_apply_apply]
      exact ψ.apply_symm_apply _), θ.apply_symm_apply]
  have hΦflat : ∀ y : C, (y.1 : WithLp 1 (E × ℝ)).snd = 0 → Φ y = y.1 := by
    intro y hy
    set w : E := (y.1 : WithLp 1 (E × ℝ)).fst with hw
    have hyn : ‖w‖ ≤ 1 := by
      have h1 : ‖(y.1 : WithLp 1 (E × ℝ))‖ ≤ 1 := y.2
      rwa [norm_eq_norm_fst_add_abs_snd, hy, abs_zero, add_zero] at h1
    have hhw : h w = 1 - ‖w‖ := max_eq_right (sub_nonneg.mpr hyn)
    have h1 : -h w ≤ -h w := le_rfl
    set z : Ω := ⟨toLp 1 (w, -h w), h1⟩ with hz
    have h2 : θ z = y.1 := by
      refine Subtype.ext ((WithLp.ofLp_injective 1) (Prod.ext (hθ z).1 ?_))
      refine (hθ z).2.trans (Eq.trans ?_ hy.symm)
      change max (-h w) (δ w * (-h w + h w) / (δ w + h w)) = 0
      rw [neg_add_cancel, mul_zero, zero_div, max_eq_right (neg_nonpos.mpr (hh0 w))]
    have h3 : ψ (toLp 1 (w, -h w)) = toLp 1 (w, -h w) := by
      refine hψlow _ (le_of_eq ?_) (neg_nonpos.mpr (hh0 w))
      rw [norm_eq_norm_fst_add_abs_snd]
      change 1 = ‖w‖ + |-h w|
      rw [abs_neg, abs_of_nonneg (hh0 w), hhw, add_sub_cancel]
    change θ (m y) = y.1
    have h4 : θ.symm y.1 = z := by rw [← h2, θ.symm_apply_apply]
    rw [show m y = z from Subtype.ext (by
      change ψ (θ.symm y.1) = _
      rw [h4]
      exact h3), h2]
  have hΦsph : ∀ y : C, ‖(y.1 : WithLp 1 (E × ℝ))‖ = 1 →
      (Φ y : WithLp 1 (E × ℝ)) = ψ (y.1 : WithLp 1 (E × ℝ)) := by
    intro y hy
    have h0 : 0 ≤ (y.1 : WithLp 1 (E × ℝ)).snd := y.1.2
    set z : Ω := ⟨(y.1 : WithLp 1 (E × ℝ)), hHΩ _ h0⟩ with hz
    have h1 : (θ z : WithLp 1 (E × ℝ)) = z := by
      refine hθfix z ?_
      change δ (y.1 : WithLp 1 (E × ℝ)).fst ≤ (y.1 : WithLp 1 (E × ℝ)).snd
      rw [norm_eq_norm_fst_add_abs_snd, abs_of_nonneg h0] at hy
      have h2 := hδh (y.1 : WithLp 1 (E × ℝ)).fst
      have h3 : h (y.1 : WithLp 1 (E × ℝ)).fst = (y.1 : WithLp 1 (E × ℝ)).snd := by
        have h4 : 1 - ‖(y.1 : WithLp 1 (E × ℝ)).fst‖ = (y.1 : WithLp 1 (E × ℝ)).snd := by
          linarith
        change max 0 (1 - ‖(y.1 : WithLp 1 (E × ℝ)).fst‖) = _
        rw [h4, max_eq_right h0]
      linarith
    have h2 : θ.symm y.1 = z := by
      rw [θ.symm_apply_eq]
      exact Subtype.ext h1.symm
    have h3 : ψ (y.1 : WithLp 1 (E × ℝ)) ∈ S :=
      mem_image_of_mem _ ⟨mem_sphere_zero_iff_norm.mpr hy, h0⟩
    have h4 : (m y : WithLp 1 (E × ℝ)) = ψ (y.1 : WithLp 1 (E × ℝ)) := by
      change ψ (θ.symm y.1) = _
      rw [h2]
    change (θ (m y) : WithLp 1 (E × ℝ)) = _
    rw [hθfix (m y), h4]
    rw [h4]
    exact (hδS _ h3).trans (half_le_self (hSH _ h3))
  have h0C : ‖((⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩ : UpperHalf E) : WithLp 1 (E × ℝ))‖ ≤ 1 := by
    change ‖(0 : WithLp 1 (E × ℝ))‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  set o : C := ⟨⟨0, show (0 : ℝ) ≤ 0 from le_rfl⟩, h0C⟩ with ho
  have hΦ0 : (Φ o : WithLp 1 (E × ℝ)) = 0 := congrArg Subtype.val (hΦflat o rfl)
  have hΦ0' : ∀ y : C, (Φ y : WithLp 1 (E × ℝ)) = 0 → (y.1 : WithLp 1 (E × ℝ)) = 0 :=
    fun y hy => by
      have h1 : y = o := hΦi (Subtype.ext (hy.trans hΦ0.symm))
      rw [h1]
  have hinvC : ∀ z : UpperHalf E, 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖ →
      ‖((⟨sphereInversion (z : WithLp 1 (E × ℝ)), hinvH _ z.2⟩ : UpperHalf E) :
        WithLp 1 (E × ℝ))‖ ≤ 1 := fun z hz => hinvn _ hz
  set ι : UpperHalf E → C := fun z =>
    if hz : 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖ then ⟨⟨_, hinvH _ z.2⟩, hinvC z hz⟩ else o with hι
  have hιv : ∀ z : UpperHalf E, 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖ →
      ((ι z).1 : WithLp 1 (E × ℝ)) = sphereInversion (z : WithLp 1 (E × ℝ)) := fun z hz => by
    simp only [hι, dite_eq_left hz]
  set F₀ : UpperHalf E → WithLp 1 (E × ℝ) := fun z =>
    if ‖(z : WithLp 1 (E × ℝ))‖ ≤ 1 then g z else sphereInversion (Φ (ι z) : WithLp 1 (E × ℝ))
    with hF₀
  have hFin : ∀ z : UpperHalf E, ‖(z : WithLp 1 (E × ℝ))‖ ≤ 1 → F₀ z = g z := fun z hz =>
    ite_eq_left hz
  have hFout : ∀ z : UpperHalf E, 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖ →
      F₀ z = sphereInversion (Φ (ι z) : WithLp 1 (E × ℝ)) := by
    intro z hz
    rcases hz.eq_or_lt with h1 | h1
    · have h2 : ((ι z).1 : WithLp 1 (E × ℝ)) = z := by
        rw [hιv z hz, sphereInversion_of_norm_eq_one h1.symm]
      rw [hFin z h1.ge, hΦsph (ι z) (h2.symm ▸ h1.symm), h2, hψsph _ h1.symm,
        sphereInversion_involutive]
    · exact ite_eq_right h1.not_ge
  have hFH : ∀ z, F₀ z ∈ UpperHalf E := by
    intro z
    rcases le_total ‖(z : WithLp 1 (E × ℝ))‖ 1 with h1 | h1
    · rw [hFin z h1]
      exact hgH _ (hmem _ h1) z.2
    · rw [hFout z h1]
      exact hinvH _ (Φ (ι z)).2
  set F : UpperHalf E → UpperHalf E := fun z => ⟨F₀ z, hFH z⟩ with hF
  have hιne : ∀ z : UpperHalf E, 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖ →
      ((ι z).1 : WithLp 1 (E × ℝ)) ≠ 0 := by
    intro z hz hc
    rw [hιv z hz, sphereInversion_eq_zero] at hc
    rw [hc, norm_zero] at hz
    exact zero_lt_one.not_ge hz
  have hFc : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    have h1 : ContinuousOn F₀ {z | ‖(z : WithLp 1 (E × ℝ))‖ ≤ 1} := by
      refine ContinuousOn.congr (f := fun z : UpperHalf E => g z) ?_ fun z hz => hFin z hz
      exact hgc.comp continuous_subtype_val.continuousOn fun z hz => hmem _ hz
    have h2 : ContinuousOn F₀ {z | 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖} := by
      refine ContinuousOn.congr
        (f := fun z => sphereInversion (Φ (ι z) : WithLp 1 (E × ℝ))) ?_ fun z hz => hFout z hz
      have h3 : ContinuousOn ι {z | 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖} := by
        refine IsInducing.subtypeVal.continuousOn_iff.mpr
          (IsInducing.subtypeVal.continuousOn_iff.mpr ?_)
        have h4 : MapsTo (fun z : UpperHalf E => (z : WithLp 1 (E × ℝ)))
            {z | 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖} {0}ᶜ := by
          intro z hz
          refine mem_compl_singleton_iff.mpr fun hc => ?_
          have h5 : 1 ≤ ‖(z : WithLp 1 (E × ℝ))‖ := hz
          have h6 : (z : WithLp 1 (E × ℝ)) = 0 := hc
          rw [h6, norm_zero] at h5
          exact zero_lt_one.not_ge h5
        exact (continuousOn_sphereInversion.comp continuous_subtype_val.continuousOn h4).congr
          fun z hz => hιv z hz
      exact continuousOn_sphereInversion.comp
        ((continuous_subtype_val.comp hΦc).comp_continuousOn h3) fun z hz hc =>
          hιne z hz (hΦ0' _ hc)
    have h3 := h1.union_of_isClosed h2
      (isClosed_le continuous_subtype_val.norm continuous_const)
      (isClosed_le continuous_const continuous_subtype_val.norm)
    rw [← continuousOn_univ]
    exact h3.mono fun z _ => le_total ‖(z : WithLp 1 (E × ℝ))‖ 1
  have hout : ∀ z : UpperHalf E, 1 < ‖(z : WithLp 1 (E × ℝ))‖ →
      ∀ a : UpperHalf E, ‖(a : WithLp 1 (E × ℝ))‖ ≤ 1 → F₀ z ≠ g a := by
    intro z hz a ha he
    set y : C := ι z with hy
    have hyn : ‖(y.1 : WithLp 1 (E × ℝ))‖ < 1 := by
      rw [hy, hιv z hz.le, norm_sphereInversion]
      exact inv_lt_one_of_one_lt₀ hz
    rw [hFout z hz.le] at he
    have h1 : (Φ y : WithLp 1 (E × ℝ)) = sphereInversion (g a) := by
      rw [← he, sphereInversion_involutive]
    rcases ha.eq_or_lt with h2 | h2
    · have h3 : Φ y = Φ ⟨a, ha⟩ := by
        refine Subtype.ext (h1.trans ?_)
        rw [hΦsph ⟨a, ha⟩ h2, hψsph _ h2]
      rw [hΦi h3] at hyn
      exact hyn.ne h2
    rcases eq_or_ne (a : WithLp 1 (E × ℝ)) 0 with h3 | h3
    · rw [h3, hg0, sphereInversion_zero] at h1
      exact hιne z hz.le (hΦ0' _ h1)
    have h4 := (hAm _).mp (hΦA y)
    rw [h1, ← hG' _ ha, hψsymm, norm_sphereInversion] at h4
    exact h2.not_ge ((inv_le_one₀ (norm_pos_iff.mpr h3)).mp h4)
  have hFi : Injective F := by
    intro a b hab
    have h1 : F₀ a = F₀ b := congrArg Subtype.val hab
    rcases le_or_gt ‖(a : WithLp 1 (E × ℝ))‖ 1 with ha | ha <;>
      rcases le_or_gt ‖(b : WithLp 1 (E × ℝ))‖ 1 with hb | hb
    · rw [hFin a ha, hFin b hb] at h1
      exact Subtype.ext (hgi (hmem _ ha) (hmem _ hb) h1)
    · rw [hFin a ha] at h1
      exact absurd h1.symm (hout b hb a ha)
    · rw [hFin b hb] at h1
      exact absurd h1 (hout a ha b hb)
    · rw [hFout a ha.le, hFout b hb.le] at h1
      have h2 : ι a = ι b :=
        hΦi (Subtype.ext (sphereInversion_involutive.injective h1))
      have h3 := congrArg (fun y : C => (y.1 : WithLp 1 (E × ℝ))) h2
      simp only [hιv a ha.le, hιv b hb.le] at h3
      exact Subtype.ext (sphereInversion_involutive.injective h3)
  have hFs : Surjective F := by
    intro v
    by_cases hv : ∃ a : UpperHalf E, ‖(a : WithLp 1 (E × ℝ))‖ ≤ 1 ∧ g a = v
    · obtain ⟨a, ha, he⟩ := hv
      exact ⟨a, Subtype.ext ((hFin a ha).trans he)⟩
    have hv0 : (v : WithLp 1 (E × ℝ)) ≠ 0 := fun hc => hv ⟨o.1, o.2, hg0.trans hc.symm⟩
    set u : UpperHalf E := ⟨sphereInversion (v : WithLp 1 (E × ℝ)), hinvH _ v.2⟩ with hu
    have huA : (u : WithLp 1 (E × ℝ)) ∈ A := by
      set a : WithLp 1 (E × ℝ) := G.symm v with ha
      have hGa : G a = v := G.apply_symm_apply _
      have h1 : ψ.symm (sphereInversion (v : WithLp 1 (E × ℝ))) = sphereInversion a := by
        rw [← hGa, hψsymm]
      rw [hAm]
      change ‖ψ.symm (sphereInversion (v : WithLp 1 (E × ℝ)))‖ ≤ 1
      rw [h1]
      refine hinvn a (not_lt.mp fun hc => hv ?_)
      have h2 : g a = v := (hG' a hc.le).symm.trans hGa
      have h3 : 0 ≤ a.snd := not_lt.mp fun h4 => by
        rw [hfix a (hmem a hc.le) h4.le] at h2
        exact h4.not_ge (h2 ▸ v.2)
      exact ⟨⟨a, h3⟩, hc.le, h2⟩
    obtain ⟨y, hy⟩ := hΦs u huA
    have hyv : (Φ y : WithLp 1 (E × ℝ)) = sphereInversion (v : WithLp 1 (E × ℝ)) :=
      congrArg Subtype.val hy
    have hy0 : (y.1 : WithLp 1 (E × ℝ)) ≠ 0 := by
      intro hc
      have h1 : y = o := Subtype.ext (Subtype.ext hc)
      rw [h1, hΦ0] at hyv
      exact hv0 (sphereInversion_eq_zero.mp hyv.symm)
    have hy1 : ‖(y.1 : WithLp 1 (E × ℝ))‖ < 1 := by
      refine lt_of_le_of_ne y.2 fun hc => hv ⟨y.1, y.2, ?_⟩
      rw [hΦsph y hc, hψsph _ hc] at hyv
      exact sphereInversion_involutive.injective hyv
    have hz : 1 < ‖sphereInversion (y.1 : WithLp 1 (E × ℝ))‖ := by
      rw [norm_sphereInversion]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hy0)).mpr hy1
    set z : UpperHalf E := ⟨sphereInversion (y.1 : WithLp 1 (E × ℝ)), hinvH _ y.1.2⟩ with hzdef
    have h1 : ι z = y :=
      Subtype.ext (Subtype.ext (by rw [hιv z hz.le, sphereInversion_involutive]))
    refine ⟨z, Subtype.ext ?_⟩
    change F₀ z = v
    rw [hFout z hz.le, h1, hyv, sphereInversion_involutive]
  have hFp : IsProperMap F := by
    have : ProperSpace (UpperHalf E) := ProperSpace.of_isClosed isClosed_upperHalf
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hFc, fun K hK => ?_⟩
    obtain ⟨R, hR0, hR⟩ := (hK.image continuous_subtype_val).isBounded.exists_pos_norm_le
    have hCc : ContinuousAt (fun y : C => (Φ y : WithLp 1 (E × ℝ))) o :=
      (continuous_subtype_val.comp hΦc).continuousAt
    obtain ⟨ε, hε, hεΦ⟩ := Metric.continuousAt_iff.mp hCc R⁻¹ (inv_pos.mpr hR0)
    refine (isCompact_closedBall o.1 (max 1 ε⁻¹)).of_isClosed_subset
      (hK.isClosed.preimage hFc) fun z hz => mem_closedBall.mpr ?_
    change dist (z : WithLp 1 (E × ℝ)) 0 ≤ max 1 ε⁻¹
    rw [dist_zero_right]
    rcases le_or_gt ‖(z : WithLp 1 (E × ℝ))‖ 1 with h1 | h1
    · exact h1.trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h2 : ‖F₀ z‖ ≤ R := hR _ (mem_image_of_mem Subtype.val (show F z ∈ K from hz))
    rw [hFout z h1.le, norm_sphereInversion] at h2
    have h3 : (Φ (ι z) : WithLp 1 (E × ℝ)) ≠ 0 := fun hc => hιne z h1.le (hΦ0' _ hc)
    have h4 : R⁻¹ ≤ ‖(Φ (ι z) : WithLp 1 (E × ℝ))‖ := inv_le_of_inv_le₀ (norm_pos_iff.mpr h3) h2
    have h5 : ε ≤ ‖(z : WithLp 1 (E × ℝ))‖⁻¹ := by
      refine not_lt.mp fun hc => h4.not_gt ?_
      have h6 := @hεΦ (ι z) (by
        change dist ((ι z).1 : WithLp 1 (E × ℝ)) 0 < ε
        rw [dist_zero_right, hιv z h1.le, norm_sphereInversion]
        exact hc)
      rwa [hΦ0, dist_zero_right] at h6
    exact le_inv_of_le_inv₀ hε h5
  exact ⟨(Equiv.ofBijective F ⟨hFi, hFs⟩).toHomeomorphOfContinuousClosed hFc hFp.isClosedMap,
    fun z hz => hFin z hz⟩

theorem exists_upperHalf_homeomorph_eventuallyEq [FiniteDimensional ℝ E]
    (hrank : 1 < Module.rank ℝ E) {U : Set (UpperHalf E)} (hU : IsOpen U) {f : U → UpperHalf E}
    (hf : IsOpenEmbedding f) (x : U) (hx : (x.1 : WithLp 1 (E × ℝ)).snd = 0) :
    ∃ F : UpperHalf E ≃ₜ UpperHalf E, ∀ᶠ y : U in 𝓝 x, F y = f y := by
  have : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).mp (lt_trans one_pos hrank)
  have hsnd : Continuous fun z : WithLp 1 (E × ℝ) => z.snd :=
    (WithLp.prod_continuous_ofLp 1 E ℝ).snd
  have hfst : Continuous fun z : WithLp 1 (E × ℝ) => z.fst :=
    (WithLp.prod_continuous_ofLp 1 E ℝ).fst
  have hinner : ∀ V : Set (WithLp 1 (E × ℝ)), IsOpen V → V ⊆ UpperHalf E →
      ∀ v ∈ V, 0 < v.snd := by
    intro V hV hVH v hv
    refine lt_of_le_of_ne (hVH hv) fun h0 => ?_
    have h1 : Continuous fun t : ℝ => v - toLp 1 (0, t) :=
      continuous_const.sub ((WithLp.prod_continuous_toLp 1 E ℝ).comp
        (continuous_const.prodMk continuous_id))
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, v - toLp 1 (0, t) ∈ V := by
      refine h1.continuousAt.preimage_mem_nhds (hV.mem_nhds ?_)
      change v - 0 ∈ V
      rwa [sub_zero]
    obtain ⟨ε, hε, hεV⟩ := Metric.eventually_nhds_iff.mp h2
    have h3 : 0 ≤ v.snd - ε / 2 := hVH (hεV (by
      rw [dist_zero_right, Real.norm_of_nonneg (half_pos hε).le]
      exact half_lt_self hε))
    linarith
  set p : E × ℝ → WithLp 1 (E × ℝ) := toLp 1 with hp
  classical
  set f₁ : WithLp 1 (E × ℝ) → WithLp 1 (E × ℝ) := fun z =>
    if h : ∃ h0 : z ∈ UpperHalf E, (⟨z, h0⟩ : UpperHalf E) ∈ U then f ⟨⟨z, h.1⟩, h.2⟩ else 0
    with hf₁
  set Û : Set (WithLp 1 (E × ℝ)) := Subtype.val '' U with hÛ
  have hf₁v : ∀ u : U, f₁ u.1 = f u := by
    intro u
    have h : ∃ h0 : (u.1 : WithLp 1 (E × ℝ)) ∈ UpperHalf E,
        (⟨(u.1 : WithLp 1 (E × ℝ)), h0⟩ : UpperHalf E) ∈ U := ⟨u.1.2, u.2⟩
    exact dite_eq_left h
  have hÛm : ∀ z ∈ Û, ∃ u : U, (u.1 : WithLp 1 (E × ℝ)) = z := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have hf₁c : ContinuousOn f₁ Û := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    set j : Û → U := fun z => ⟨⟨z.1, by
      obtain ⟨u, hu⟩ := hÛm z.1 z.2
      exact hu ▸ u.1.2⟩, by
      obtain ⟨u, hu⟩ := hÛm z.1 z.2
      have h1 : u.1 ∈ U := u.2
      exact (congrArg (· ∈ U) (Subtype.ext hu)).mp h1⟩ with hj
    have h1 : Û.domRestrict f₁ = fun z => (f (j z) : WithLp 1 (E × ℝ)) :=
      funext fun z => hf₁v (j z)
    rw [h1]
    exact continuous_subtype_val.comp (hf.continuous.comp
      ((continuous_subtype_val.subtype_mk _).subtype_mk _))
  have hf₁i : InjOn f₁ Û := by
    intro a ha b hb hab
    obtain ⟨u, rfl⟩ := hÛm a ha
    obtain ⟨v, rfl⟩ := hÛm b hb
    rw [hf₁v, hf₁v] at hab
    rw [hf.injective (Subtype.ext hab)]
  have hint : ∀ u : U, 0 < (u.1 : WithLp 1 (E × ℝ)).snd →
      0 < (f u : WithLp 1 (E × ℝ)).snd := by
    intro u hu
    set O : Set (WithLp 1 (E × ℝ)) := Û ∩ {z | 0 < z.snd} with hO
    have hOo : IsOpen O := by
      obtain ⟨T, hT, hTU⟩ := isOpen_induced_iff.mp hU
      have h1 : O = T ∩ {z | 0 < z.snd} := by
        ext z
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, h0⟩
          rw [← hTU] at hv
          exact ⟨hv, h0⟩
        · rintro ⟨hz, h0⟩
          refine ⟨⟨⟨z, show 0 ≤ z.snd from le_of_lt h0⟩, ?_, rfl⟩, h0⟩
          rw [← hTU]
          exact hz
      rw [h1]
      exact hT.inter (isOpen_lt continuous_const hsnd)
    have h1 : IsOpen (f₁ '' O) :=
      open_eqdim rfl (hf₁c.mono inter_subset_left) (hf₁i.mono inter_subset_left) hOo
    refine hinner _ h1 ?_ _ ⟨u.1, ⟨mem_image_of_mem _ u.2, hu⟩, hf₁v u⟩
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    obtain ⟨v, rfl⟩ := hÛm z hz
    rw [hf₁v]
    exact (f v).2
  have hbdry : ∀ u : U, (u.1 : WithLp 1 (E × ℝ)).snd = 0 →
      (f u : WithLp 1 (E × ℝ)).snd = 0 := by
    intro u hu
    refine le_antisymm (not_lt.mp fun hc => ?_) (f u).2
    obtain ⟨T, hT, hTf⟩ := isOpen_induced_iff.mp hf.isOpen_range
    set V : Set (WithLp 1 (E × ℝ)) := T ∩ {z | 0 < z.snd} with hV
    have hVo : IsOpen V := hT.inter (isOpen_lt continuous_const hsnd)
    have hVf : ∀ z ∈ V, ∃ v : U, (f v : WithLp 1 (E × ℝ)) = z := by
      intro z hz
      have h1 : (⟨z, show 0 ≤ z.snd from le_of_lt hz.2⟩ : UpperHalf E) ∈ range f := by
        rw [← hTf]
        exact hz.1
      obtain ⟨v, hv⟩ := h1
      exact ⟨v, congrArg Subtype.val hv⟩
    choose k hk using hVf
    set e := hf.isEmbedding.toHomeomorph with he
    set k₁ : WithLp 1 (E × ℝ) → WithLp 1 (E × ℝ) := fun z =>
      if h : z ∈ V then (k z h).1 else 0 with hk₁
    have hk₁v : ∀ z (h : z ∈ V), k₁ z = (k z h).1 := fun z h => dite_eq_left h
    have hk₁c : ContinuousOn k₁ V := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      set j : V → range f := fun z => ⟨f (k z.1 z.2), mem_range_self _⟩ with hj
      have h1 : V.domRestrict k₁ = fun z => ((e.symm (j z)).1 : WithLp 1 (E × ℝ)) := by
        funext z
        have h2 : e.symm (j z) = k z.1 z.2 := e.symm_apply_eq.mpr rfl
        rw [h2]
        exact hk₁v z.1 z.2
      rw [h1]
      have hjc : Continuous j := by
        refine Continuous.subtype_mk ?_ _
        have h2 : (fun z : V => f (k z.1 z.2)) =
            fun z : V => (⟨z.1, show 0 ≤ z.1.snd from le_of_lt z.2.2⟩ : UpperHalf E) :=
          funext fun z => Subtype.ext (hk z.1 z.2)
        rw [h2]
        exact continuous_subtype_val.subtype_mk _
      exact continuous_subtype_val.comp
        (continuous_subtype_val.comp (e.symm.continuous.comp hjc))
    have hk₁i : InjOn k₁ V := by
      intro a ha b hb hab
      rw [hk₁v a ha, hk₁v b hb] at hab
      have h1 : k a ha = k b hb := Subtype.ext (Subtype.ext hab)
      rw [← hk a ha, ← hk b hb, h1]
    have huV : (f u : WithLp 1 (E × ℝ)) ∈ V := by
      refine ⟨?_, hc⟩
      have h1 : f u ∈ Subtype.val ⁻¹' T := hTf.symm ▸ mem_range_self u
      exact h1
    have h1 : IsOpen (k₁ '' V) := open_eqdim rfl hk₁c hk₁i hVo
    have h2 : k₁ (f u) = u.1 := by
      rw [hk₁v _ huV, hf.injective (Subtype.ext (hk _ huV))]
    refine (hinner _ h1 ?_ _ ⟨_, huV, h2⟩).ne' hu
    rintro _ ⟨z, hz, rfl⟩
    rw [hk₁v z hz]
    exact (k z hz).1.2
  have hb0 : ∀ e : E, p (e, 0) ∈ UpperHalf E := fun _ => le_refl (0 : ℝ)
  set b : E → UpperHalf E := fun e => ⟨p (e, 0), hb0 e⟩ with hb
  have hbc : Continuous b := ((WithLp.prod_continuous_toLp 1 E ℝ).comp
    (continuous_id.prodMk continuous_const)).subtype_mk _
  set Ub : Set E := b ⁻¹' U with hUb
  have hUbo : IsOpen Ub := hU.preimage hbc
  set fb : Ub → E := fun e => (f ⟨b e.1, e.2⟩ : WithLp 1 (E × ℝ)).fst with hfb
  have hfbemb : IsOpenEmbedding fb := by
    have hfbc : Continuous fb := hfst.comp (continuous_subtype_val.comp
      (hf.continuous.comp ((hbc.comp continuous_subtype_val).subtype_mk _)))
    have hfbi : Injective fb := by
      intro a c hac
      have h1 : (f ⟨b a.1, a.2⟩ : WithLp 1 (E × ℝ)) = f ⟨b c.1, c.2⟩ := by
        refine (WithLp.ofLp_injective 1) (Prod.ext hac ?_)
        change (f ⟨b a.1, a.2⟩ : WithLp 1 (E × ℝ)).snd = (f ⟨b c.1, c.2⟩ : WithLp 1 (E × ℝ)).snd
        rw [hbdry ⟨b a.1, a.2⟩ rfl, hbdry ⟨b c.1, c.2⟩ rfl]
      have h2 := congrArg (fun u : U => (u.1 : WithLp 1 (E × ℝ)).fst)
        (hf.injective (Subtype.ext h1))
      exact Subtype.ext h2
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hfbc hfbi fun V hV => ?_
    set t : E → E := fun e => if h : e ∈ Ub then fb ⟨e, h⟩ else 0 with ht
    have htv : ∀ e : Ub, t e.1 = fb e := fun e => dite_eq_left e.2
    have h1 : fb '' V = t '' (Subtype.val '' V) := by
      rw [image_image]
      exact image_congr fun e _ => (htv e).symm
    have hVU : Subtype.val '' V ⊆ Ub := by
      rintro _ ⟨e, -, rfl⟩
      exact e.2
    have htc : ContinuousOn t Ub := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have h2 : Ub.domRestrict t = fb := funext htv
      rwa [h2]
    have hti : InjOn t Ub := fun a ha c hc hac => by
      rw [htv ⟨a, ha⟩, htv ⟨c, hc⟩] at hac
      exact congrArg Subtype.val (hfbi hac)
    rw [h1]
    exact open_eqdim rfl (htc.mono hVU) (hti.mono hVU) (hUbo.isOpenMap_subtype_val V hV)
  have hxb : b (x.1 : WithLp 1 (E × ℝ)).fst = x.1 := by
    refine Subtype.ext ((WithLp.ofLp_injective 1) (Prod.ext rfl ?_))
    exact hx.symm
  have hxUb : (x.1 : WithLp 1 (E × ℝ)).fst ∈ Ub := by
    change b _ ∈ U
    rw [hxb]
    exact x.2
  obtain ⟨K, hK⟩ := exists_homeomorph_eventuallyEq hrank hUbo hfbemb ⟨_, hxUb⟩
  set q := (WithLp.prodContinuousLinearEquiv 1 ℝ E ℝ).toHomeomorph with hq
  set Kw : WithLp 1 (E × ℝ) ≃ₜ WithLp 1 (E × ℝ) :=
    (q.trans (K.prodCongr (Homeomorph.refl ℝ))).trans q.symm with hKw
  set Kh : UpperHalf E ≃ₜ UpperHalf E := Kw.subtype fun _ => Iff.rfl with hKh
  obtain ⟨N, hN, hNo, hxN⟩ := _root_.mem_nhds_iff.mp
    (hUbo.isOpenMap_subtype_val.image_mem_nhds hK)
  obtain ⟨r₁, hr₁, hr₁N⟩ := Metric.isOpen_iff.mp hNo _ hxN
  obtain ⟨T, hT, hTU⟩ := isOpen_induced_iff.mp hU
  have hxT : (x.1 : WithLp 1 (E × ℝ)) ∈ T := by
    have h1 : x.1 ∈ Subtype.val ⁻¹' T := hTU.symm ▸ x.2
    exact h1
  obtain ⟨r₂, hr₂, hr₂T⟩ := Metric.isOpen_iff.mp hT _ hxT
  set ε : ℝ := min r₁ r₂ / 2 with hε
  have hε0 : 0 < ε := half_pos (lt_min hr₁ hr₂)
  have h2ε : 2 * ε = min r₁ r₂ := by rw [hε]; ring
  set A : WithLp 1 (E × ℝ) ≃ₜ WithLp 1 (E × ℝ) :=
    (Homeomorph.smulOfNeZero ε hε0.ne').trans (Homeomorph.addLeft (x.1 : WithLp 1 (E × ℝ)))
    with hA
  have hAv : ∀ z, A z = x.1 + ε • z := fun _ => rfl
  have hAsnd : ∀ z, (A z).snd = ε * z.snd := by
    intro z
    change (x.1 : WithLp 1 (E × ℝ)).snd + ε * z.snd = _
    rw [hx, zero_add]
  have hAH : ∀ z, z ∈ UpperHalf E ↔ A z ∈ UpperHalf E := by
    intro z
    change 0 ≤ z.snd ↔ 0 ≤ (A z).snd
    rw [hAsnd, mul_nonneg_iff_of_pos_left hε0]
  set Ah : UpperHalf E ≃ₜ UpperHalf E := A.subtype hAH with hAh
  have hsmall : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, ‖ε • z‖ < min r₁ r₂ := by
    intro z hz
    rw [norm_smul, Real.norm_of_nonneg hε0.le, ← h2ε, mul_comm 2]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hε0
  have hAU : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, ∀ h0 : z ∈ UpperHalf E,
      (⟨A z, (hAH z).mp h0⟩ : UpperHalf E) ∈ U := by
    intro z hz h0
    rw [← hTU]
    refine hr₂T (show A z ∈ ball (x.1 : WithLp 1 (E × ℝ)) r₂ from ?_)
    rw [mem_ball, dist_eq_norm, hAv, add_sub_cancel_left]
    exact (hsmall z hz).trans_le (min_le_right _ _)
  have hAÛ : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, z ∈ UpperHalf E → A z ∈ Û :=
    fun z hz h0 => ⟨_, hAU z hz h0, rfl⟩
  set g₁ : WithLp 1 (E × ℝ) → WithLp 1 (E × ℝ) := fun z => A.symm (Kw.symm (f₁ (A z))) with hg₁
  have hg₁v : ∀ z (hz : z ∈ ball (0 : WithLp 1 (E × ℝ)) 2) (h0 : z ∈ UpperHalf E),
      g₁ z = A.symm (Kw.symm (f ⟨_, hAU z hz h0⟩)) := fun z hz h0 =>
    congrArg (fun w => A.symm (Kw.symm w)) (hf₁v ⟨_, hAU z hz h0⟩)
  have hg₁0 : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, z.snd = 0 → g₁ z = z := by
    intro z hz h0
    have h0' : z ∈ UpperHalf E := h0.symm.le
    have hAz : (A z).snd = 0 := by rw [hAsnd, h0, mul_zero]
    have h1 : (A z).fst ∈ N := by
      refine hr₁N ?_
      rw [mem_ball, dist_eq_norm]
      have h2 : (A z).fst - (x.1 : WithLp 1 (E × ℝ)).fst = (ε • z).fst := by
        change (x.1 : WithLp 1 (E × ℝ)).fst + (ε • z).fst - _ = _
        rw [add_sub_cancel_left]
      rw [h2]
      refine lt_of_le_of_lt ?_ ((hsmall z hz).trans_le (min_le_left _ _))
      rw [norm_eq_norm_fst_add_abs_snd (ε • z)]
      exact le_add_of_nonneg_right (abs_nonneg _)
    obtain ⟨e, he, heq⟩ := hN h1
    have h3 : b e.1 = ⟨A z, (hAH z).mp h0'⟩ := by
      refine Subtype.ext ((WithLp.ofLp_injective 1) (Prod.ext heq ?_))
      exact hAz.symm
    have h4 : (f ⟨_, hAU z hz h0'⟩ : WithLp 1 (E × ℝ)) = Kw (A z) := by
      have h5 : (⟨b e.1, e.2⟩ : U) = ⟨_, hAU z hz h0'⟩ := Subtype.ext h3
      refine (WithLp.ofLp_injective 1) (Prod.ext ?_ ?_)
      · change (f ⟨_, hAU z hz h0'⟩ : WithLp 1 (E × ℝ)).fst = K (A z).fst
        rw [← h5, ← heq]
        exact he.symm
      · change (f ⟨_, hAU z hz h0'⟩ : WithLp 1 (E × ℝ)).snd = (A z).snd
        rw [hbdry ⟨_, hAU z hz h0'⟩ hAz, hAz]
    rw [hg₁v z hz h0', h4, Kw.symm_apply_apply, A.symm_apply_apply]
  have hg₁pos : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, 0 < z.snd → 0 < (g₁ z).snd := by
    intro z hz h0
    have h0' : z ∈ UpperHalf E := le_of_lt h0
    have h1 := hint ⟨_, hAU z hz h0'⟩ (by
      change 0 < (A z).snd
      rw [hAsnd]
      exact mul_pos hε0 h0)
    rw [hg₁v z hz h0']
    set w := Kw.symm (f ⟨_, hAU z hz h0'⟩ : WithLp 1 (E × ℝ)) with hw
    have h2 : w.snd = (f ⟨_, hAU z hz h0'⟩ : WithLp 1 (E × ℝ)).snd := rfl
    have h3 := hAsnd (A.symm w)
    rw [A.apply_symm_apply, h2] at h3
    exact pos_of_mul_pos_right (h3 ▸ h1) hε0.le
  set P : WithLp 1 (E × ℝ) → WithLp 1 (E × ℝ) := fun z => p (z.fst, max z.snd 0) with hP
  set g : WithLp 1 (E × ℝ) → WithLp 1 (E × ℝ) := fun z => g₁ (P z) + p (0, min z.snd 0)
    with hg
  have hPup : ∀ z : WithLp 1 (E × ℝ), 0 ≤ z.snd → P z = z := by
    intro z hz
    change p (z.fst, max z.snd 0) = z
    rw [max_eq_left hz]
    rfl
  have hPH : ∀ z, P z ∈ UpperHalf E := fun z => le_max_right z.snd (0 : ℝ)
  have hPb : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, P z ∈ ball (0 : WithLp 1 (E × ℝ)) 2 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    refine lt_of_le_of_lt ?_ hz
    rw [norm_eq_norm_fst_add_abs_snd, norm_eq_norm_fst_add_abs_snd z]
    refine add_le_add le_rfl ?_
    change |max z.snd 0| ≤ |z.snd|
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgup : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, 0 ≤ z.snd → g z = g₁ z := by
    intro z _ h0
    change g₁ (P z) + p (0, min z.snd 0) = g₁ z
    rw [hPup z h0, min_eq_right h0]
    exact add_zero _
  have hfix : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, z.snd ≤ 0 → g z = z := by
    intro z hz h0
    have h1 : (P z).snd = 0 := max_eq_right h0
    change g₁ (P z) + p (0, min z.snd 0) = z
    rw [hg₁0 _ (hPb z hz) h1, min_eq_left h0]
    refine (WithLp.ofLp_injective 1) (Prod.ext (add_zero _) ?_)
    change max z.snd 0 + z.snd = z.snd
    rw [max_eq_right h0, zero_add]
  have hup : ∀ z ∈ ball (0 : WithLp 1 (E × ℝ)) 2, 0 < z.snd → 0 < (g z).snd := by
    intro z hz h0
    rw [hgup z hz h0.le]
    exact hg₁pos z hz h0
  have hg₁c : ContinuousOn g₁ (ball 0 2 ∩ UpperHalf E) :=
    (A.symm.continuous.comp Kw.symm.continuous).comp_continuousOn
      (hf₁c.comp A.continuous.continuousOn fun z hz => hAÛ z hz.1 hz.2)
  have hgc : ContinuousOn g (ball 0 2) := by
    have hPc : Continuous P := (WithLp.prod_continuous_toLp 1 E ℝ).comp
      (hfst.prodMk (hsnd.max continuous_const))
    refine (hg₁c.comp hPc.continuousOn fun z hz => ⟨hPb z hz, hPH z⟩).add ?_
    exact ((WithLp.prod_continuous_toLp 1 E ℝ).comp
      (continuous_const.prodMk (hsnd.min continuous_const))).continuousOn
  have hg₁i : InjOn g₁ (ball 0 2 ∩ UpperHalf E) := by
    intro a ha c hc hac
    have h1 : f₁ (A a) = f₁ (A c) := Kw.symm.injective (A.symm.injective hac)
    exact A.injective (hf₁i (hAÛ a ha.1 ha.2) (hAÛ c hc.1 hc.2) h1)
  have hgi : InjOn g (ball 0 2) := by
    intro a ha c hc hac
    rcases le_or_gt a.snd 0 with h1 | h1 <;> rcases le_or_gt c.snd 0 with h2 | h2
    · rwa [hfix a ha h1, hfix c hc h2] at hac
    · rw [hfix a ha h1] at hac
      exact absurd (hac ▸ hup c hc h2) h1.not_gt
    · rw [hfix c hc h2] at hac
      exact absurd (hac ▸ hup a ha h1) h2.not_gt
    · rw [hgup a ha h1.le, hgup c hc h2.le] at hac
      exact hg₁i ⟨ha, h1.le⟩ ⟨hc, h2.le⟩ hac
  obtain ⟨F, hF⟩ := exists_upperHalf_homeomorph_eqOn_closedBall hgc hgi hfix hup
  refine ⟨((Ah.symm.trans F).trans Ah).trans Kh, ?_⟩
  have h1 : ∀ᶠ y : U in 𝓝 x, A.symm (y.1 : WithLp 1 (E × ℝ)) ∈ ball (0 : WithLp 1 (E × ℝ)) 1 := by
    refine (A.symm.continuous.comp (continuous_subtype_val.comp
      continuous_subtype_val)).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_)
    have h2 : A.symm (x.1 : WithLp 1 (E × ℝ)) = 0 := by
      rw [A.symm_apply_eq, hAv, smul_zero, add_zero]
    change A.symm (x.1 : WithLp 1 (E × ℝ)) ∈ ball (0 : WithLp 1 (E × ℝ)) 1
    rw [h2]
    exact mem_ball_self one_pos
  filter_upwards [h1] with y hy
  set z : UpperHalf E := Ah.symm y.1 with hz
  have hzv : (z : WithLp 1 (E × ℝ)) = A.symm y.1 := rfl
  have hz1 : ‖(z : WithLp 1 (E × ℝ))‖ < 1 := mem_ball_zero_iff.mp hy
  have hz2 : (z : WithLp 1 (E × ℝ)) ∈ ball (0 : WithLp 1 (E × ℝ)) 2 :=
    mem_ball_zero_iff.mpr (hz1.trans one_lt_two)
  have h2 : Ah (F z) = Kh.symm (f y) := by
    refine Subtype.ext ?_
    change A (F z : WithLp 1 (E × ℝ)) = Kw.symm (f y)
    have h3 : f₁ (A z) = f y := by
      rw [hzv, A.apply_symm_apply]
      exact hf₁v y
    rw [hF z hz1.le, hgup _ hz2 z.2]
    change A (A.symm (Kw.symm (f₁ (A z)))) = _
    rw [A.apply_symm_apply, h3]
  change Kh (Ah (F z)) = f y
  rw [h2, Kh.apply_symm_apply]

def manifoldHalfSpaceHomeomorph (m : ℕ) :
    ManifoldHalfSpace (m + 1) ≃ₜ UpperHalf (Fin m → ℝ) where
  toFun v := ⟨toLp 1 (Fin.tail v.1, v.1 0), v.2 0 rfl⟩
  invFun w := ⟨Fin.cons (w : WithLp 1 ((Fin m → ℝ) × ℝ)).snd (w : WithLp 1 ((Fin m → ℝ) × ℝ)).fst,
    fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact w.2⟩
  left_inv v := Subtype.ext (Fin.cons_self_tail v.1)
  right_inv _ := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 1 (Fin m → ℝ) ℝ).comp ?_) _
    exact (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val).prodMk
      ((continuous_apply 0).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.finCons
      ((WithLp.prod_continuous_ofLp 1 (Fin m → ℝ) ℝ).snd.comp continuous_subtype_val)
      ((WithLp.prod_continuous_ofLp 1 (Fin m → ℝ) ℝ).fst.comp continuous_subtype_val)

theorem exists_manifoldHalfSpace_homeomorph_eventuallyEq {m : ℕ} (hm : 3 ≤ m)
    {U : Set (ManifoldHalfSpace m)} (hU : IsOpen U) {f : U → ManifoldHalfSpace m}
    (hf : IsOpenEmbedding f) (x : U) (hx : ∀ i : Fin m, i.val = 0 → x.1.1 i = 0) :
    ∃ F : ManifoldHalfSpace m ≃ₜ ManifoldHalfSpace m, ∀ᶠ y : U in 𝓝 x, F y = f y := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set e := manifoldHalfSpaceHomeomorph n with he
  set V : Set (UpperHalf (Fin n → ℝ)) := e.symm ⁻¹' U with hV
  set j : V ≃ₜ U := e.symm.sets rfl with hj
  have hrank : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast (show 1 < n by omega)
  have hxV : e x.1 ∈ V := by
    change e.symm (e x.1) ∈ U
    rw [e.symm_apply_apply]
    exact x.2
  have hjx : j ⟨e x.1, hxV⟩ = x := Subtype.ext (e.symm_apply_apply _)
  obtain ⟨F, hF⟩ := exists_upperHalf_homeomorph_eventuallyEq hrank (hU.preimage e.symm.continuous)
    ((e.isOpenEmbedding.comp hf).comp j.isOpenEmbedding) ⟨e x.1, hxV⟩ (hx 0 rfl)
  refine ⟨(e.trans F).trans e.symm, ?_⟩
  have h1 : Tendsto j.symm (𝓝 x) (𝓝 ⟨e x.1, hxV⟩) := by
    have h2 : j.symm x = ⟨e x.1, hxV⟩ := j.symm_apply_eq.mpr hjx.symm
    exact h2 ▸ j.symm.continuous.tendsto x
  filter_upwards [h1.eventually hF] with y hy
  have h2 : j.symm y = ⟨e y.1, by
      change e.symm (e y.1) ∈ U
      rw [e.symm_apply_apply]
      exact y.2⟩ :=
    j.symm_apply_eq.mpr (Subtype.ext (e.symm_apply_apply _).symm)
  rw [h2] at hy
  change e.symm (F (e y.1)) = f y
  rw [hy]
  change e.symm (e (f (j ⟨e y.1, _⟩))) = f y
  rw [e.symm_apply_apply]
  exact congrArg f (Subtype.ext (e.symm_apply_apply _))

end Novikov
