module

public import Novikov.HomotopySphere.Framed.Additive.Collapse
public import Novikov.HomotopySphere.Disc.Homotopy
public import OAI.Topology.HomologySphere.HomotopyEquivalence

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open Framed Framed.SumLemma
open OAI.Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Topology.LocalHomology OAI.Topology.HomologySphere

variable {n : ℕ}

theorem exists_radialEmbedding {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) :
    ∃ θ : E → F, IsOpenEmbedding θ ∧ (∀ y, ‖θ y‖ < r ↔ ‖y‖ < 1) ∧ (∀ y, ‖θ y‖ < R) ∧
      ∀ w, ‖w‖ < R → w ∈ range θ := by
  set k : ℝ := R / r - 1 with hk
  have hk0 : 0 < k := by
    rw [hk, sub_pos, one_lt_div hr]
    exact hrR
  have hR : 0 < R := hr.trans hrR
  set θ : E → F := fun y => (R * ‖y‖ / (‖y‖ + k)) • (‖e y‖⁻¹ • e y) with hθ
  set ι : F → E := fun w => (k * ‖w‖ / (R - ‖w‖)) • (‖e.symm w‖⁻¹ • e.symm w) with hι
  have hden : ∀ y : E, 0 < ‖y‖ + k := fun y => add_pos_of_nonneg_of_pos (norm_nonneg _) hk0
  have hunitF : ∀ v : F, v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun v hv => norm_smul_inv_norm hv
  have hunitE : ∀ v : E, v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := fun v hv => norm_smul_inv_norm hv
  have hθn : ∀ y, ‖θ y‖ = R * ‖y‖ / (‖y‖ + k) := by
    intro y
    by_cases hy : y = 0
    · simp [hθ, hy]
    have hey : e y ≠ 0 := fun h => hy (e.injective (h.trans (map_zero e).symm))
    rw [hθ]
    change ‖(R * ‖y‖ / (‖y‖ + k)) • (‖e y‖⁻¹ • e y)‖ = _
    rw [norm_smul, hunitF _ hey, mul_one, Real.norm_of_nonneg
      (div_nonneg (mul_nonneg hR.le (norm_nonneg _)) (hden y).le)]
  have hθR : ∀ y, ‖θ y‖ < R := fun y => by
    rw [hθn, div_lt_iff₀ (hden y)]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hk0) hR
  have hιn : ∀ w, ‖w‖ < R → ‖ι w‖ = k * ‖w‖ / (R - ‖w‖) := by
    intro w hw
    by_cases h0 : w = 0
    · simp [hι, h0]
    have h1 : e.symm w ≠ 0 := fun h => h0 (e.symm.injective (h.trans (map_zero e.symm).symm))
    rw [hι]
    change ‖(k * ‖w‖ / (R - ‖w‖)) • (‖e.symm w‖⁻¹ • e.symm w)‖ = _
    rw [norm_smul, hunitE _ h1, mul_one, Real.norm_of_nonneg
      (div_nonneg (mul_nonneg hk0.le (norm_nonneg _)) (sub_pos.mpr hw).le)]
  have hleft : ∀ y, ι (θ y) = y := by
    intro y
    by_cases hy : y = 0
    · simp [hθ, hι, hy]
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hey : e y ≠ 0 := fun h => hy (e.injective (h.trans (map_zero e).symm))
    have hey0 : 0 < ‖e y‖ := norm_pos_iff.mpr hey
    set g := R * ‖y‖ / (‖y‖ + k) with hg
    have hg0 : 0 < g := div_pos (mul_pos hR hy0) (hden y)
    have e1 : e.symm (θ y) = (g * ‖e y‖⁻¹) • y := by
      change e.symm (g • (‖e y‖⁻¹ • e y)) = _
      rw [map_smul, map_smul, e.symm_apply_apply, smul_smul]
    have e2 : ‖e.symm (θ y)‖⁻¹ • e.symm (θ y) = ‖y‖⁻¹ • y := by
      rw [e1, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
      congr 1
      field_simp
    have e3 : k * ‖θ y‖ / (R - ‖θ y‖) = ‖y‖ := by
      rw [hθn, ← hg]
      have h1 : R - g = R * k / (‖y‖ + k) := by
        rw [hg]
        field_simp
        ring
      rw [h1, hg]
      field_simp
    change (k * ‖θ y‖ / (R - ‖θ y‖)) • (‖e.symm (θ y)‖⁻¹ • e.symm (θ y)) = y
    rw [e2, e3, smul_inv_smul₀ hy0.ne']
  have hright : ∀ w, ‖w‖ < R → θ (ι w) = w := by
    intro w hw
    by_cases h0 : w = 0
    · simp [hθ, hι, h0]
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr h0
    have h1 : e.symm w ≠ 0 := fun h => h0 (e.symm.injective (h.trans (map_zero e.symm).symm))
    have h10 : 0 < ‖e.symm w‖ := norm_pos_iff.mpr h1
    set t := k * ‖w‖ / (R - ‖w‖) with ht
    have ht0 : 0 < t := div_pos (mul_pos hk0 hw0) (sub_pos.mpr hw)
    have e1 : e (ι w) = (t * ‖e.symm w‖⁻¹) • w := by
      change e (t • (‖e.symm w‖⁻¹ • e.symm w)) = _
      rw [map_smul, map_smul, e.apply_symm_apply, smul_smul]
    have e2 : ‖e (ι w)‖⁻¹ • e (ι w) = ‖w‖⁻¹ • w := by
      rw [e1, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul]
      congr 1
      field_simp
    have e3 : R * ‖ι w‖ / (‖ι w‖ + k) = ‖w‖ := by
      rw [hιn w hw, ← ht]
      have h2 : t + k = k * R / (R - ‖w‖) := by
        rw [ht]
        have := (sub_pos.mpr hw).ne'
        field_simp
        ring
      rw [h2, ht]
      have := (sub_pos.mpr hw).ne'
      field_simp
    change (R * ‖ι w‖ / (‖ι w‖ + k)) • (‖e (ι w)‖⁻¹ • e (ι w)) = w
    rw [e2, e3, smul_inv_smul₀ hw0.ne']
  have hθc : Continuous θ := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y = 0
    · subst hy
      have h0 : θ 0 = 0 := by simp [hθ]
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      have hc : Continuous fun y : E => R * ‖y‖ / (‖y‖ + k) :=
        (continuous_const.mul continuous_norm).div (continuous_norm.add continuous_const)
          fun y => (hden y).ne'
      have h := hc.tendsto 0
      simp only [norm_zero, mul_zero, zero_div] at h
      exact h.congr fun y => (hθn y).symm
    have hey : e y ≠ 0 := fun h => hy (e.injective (h.trans (map_zero e).symm))
    refine ((continuousAt_const.mul continuousAt_id.norm).div
      (continuousAt_id.norm.add continuousAt_const) (hden y).ne').smul
      ((e.continuous.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr hey)).smul
        e.continuous.continuousAt)
  have hιc : ContinuousOn ι (ball 0 R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h0 : w = 0
    · subst h0
      have h1 : ι 0 = 0 := by simp [hι]
      rw [ContinuousAt, h1, tendsto_zero_iff_norm_tendsto_zero]
      have hc : ContinuousAt (fun w : F => k * ‖w‖ / (R - ‖w‖)) 0 :=
        (continuousAt_const.mul continuousAt_id.norm).div
          (continuousAt_const.sub continuousAt_id.norm) (by simpa using hR.ne')
      have h := hc.tendsto
      simp only [norm_zero, mul_zero, zero_div] at h
      refine h.congr' ?_
      filter_upwards [ball_mem_nhds (0 : F) hR] with z hz
      exact (hιn z (mem_ball_zero_iff.mp hz)).symm
    have h1 : e.symm w ≠ 0 := fun h => h0 (e.symm.injective (h.trans (map_zero e.symm).symm))
    refine ((continuousAt_const.mul continuousAt_id.norm).div
      (continuousAt_const.sub continuousAt_id.norm) (sub_pos.mpr hw).ne').smul
      ((e.symm.continuous.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr h1)).smul
        e.symm.continuous.continuousAt)
  let Θ : OpenPartialHomeomorph E F :=
    { toFun := θ
      invFun := ι
      source := univ
      target := ball 0 R
      map_source' := fun y _ => mem_ball_zero_iff.mpr (hθR y)
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun y _ => hleft y
      right_inv' := fun w hw => hright w (mem_ball_zero_iff.mp hw)
      open_source := isOpen_univ
      open_target := isOpen_ball
      continuousOn_toFun := hθc.continuousOn
      continuousOn_invFun := hιc }
  refine ⟨θ, Θ.isOpenEmbedding rfl, fun y => ?_, hθR, fun w hw => ⟨ι w, hright w hw⟩⟩
  have e1 : r * (1 + k) = R := by
    rw [hk]
    field_simp
    ring
  rw [hθn, div_lt_iff₀ (hden y)]
  constructor
  · intro h
    have h1 : (R - r) * ‖y‖ < r * k := by linear_combination h
    have h2 : R - r = r * k := by linear_combination -e1
    rw [h2] at h1
    exact (mul_lt_mul_iff_of_pos_left (mul_pos hr hk0)).mp (h1.trans_eq (mul_one _).symm)
  · intro h
    have h2 : R - r = r * k := by linear_combination -e1
    have h1 : r * k * ‖y‖ < r * k * 1 := mul_lt_mul_of_pos_left h (mul_pos hr hk0)
    rw [mul_one, ← h2] at h1
    linear_combination h1 + h2

theorem PositiveDisc.exists_inverse (hn : 5 ≤ n) {M : OrientedHomotopySphere.{u} n}
    (D : PositiveDisc M) (x₀ : M.space) (hx₀ : x₀ ∉ D.interior) :
    ∃ a : C(Target n, M.space), (D.collapse.comp a).Homotopic (ContinuousMap.id _) ∧
      a OnePoint.infty = x₀ ∧ ∃ m : C(I × M.space, M.space), (∀ x, m (0, x) = x) ∧
        (∀ x, m (1, x) = a (D.collapse x)) ∧
          ∀ t x, x ∉ D.interior → m (t, x) ∉ D.interior := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 3 := ⟨n - 3, by omega⟩
  set e := modelHomeomorph M with he
  have : SecondCountableTopology (Model M) := e.symm.isInducing.secondCountableTopology
  have : SimplyConnectedSpace (Model M) := simplyConnectedSpace_model M (by omega)
  have : LocallyPathConnectedSpace (Model M) :=
    ChartedSpace.locallyPathConnectedSpace (Fin (d + 3) → ℝ) (Model M)
  have charts : HasCharts (Model M) (d + 2 + 1) :=
    hasCharts_of_chartedSpace (n := d + 3) (Homeomorph.refl (Model M))
  have hom : ∀ i, i + 1 ≠ d + 2 + 1 → Subsingleton (Homology ℤ (Model M) (i + 1)) :=
    fun i hi => subsingleton_homology_model M (by omega) i hi
  set χ := D.chart with hχ
  set u₀ := χ D.center with hu₀
  set r := D.radius with hr
  have hr0 : 0 < r := D.radius_pos
  obtain ⟨R, hrR, hR⟩ : ∃ R > r, ∀ w, euclideanNorm (w - u₀) < R → w ∈ χ.target := by
    have hK := isCompact_weightBall u₀ hr0
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open χ.open_target D.subset
    refine ⟨r + δ, lt_add_of_pos_right _ hδ, fun w hw => hsub ?_⟩
    by_cases c : euclideanNorm (w - u₀) ≤ r
    · exact self_subset_cthickening _ ((weight_le_one_iff hr0 _).mpr c)
    have c' : r < euclideanNorm (w - u₀) := not_le.mp c
    set z := u₀ + (r / euclideanNorm (w - u₀)) • (w - u₀) with hz
    have hn0 : 0 < euclideanNorm (w - u₀) := hr0.trans c'
    have hzn : euclideanNorm (z - u₀) = r := by
      rw [hz, add_sub_cancel_left, euclideanNorm_smul, abs_of_pos (div_pos hr0 hn0),
        div_mul_cancel₀ _ hn0.ne']
    refine mem_cthickening_of_dist_le w z δ _ ((weight_le_one_iff hr0 _).mpr hzn.le) ?_
    rw [dist_eq_norm]
    have h1 : euclideanNorm (w - z) = euclideanNorm (w - u₀) - r := by
      have e1 : w - z = (1 - r / euclideanNorm (w - u₀)) • (w - u₀) := by
        rw [hz]
        module
      have h2 : r / euclideanNorm (w - u₀) ≤ 1 := (div_le_one hn0).mpr c'.le
      rw [e1, euclideanNorm_smul, abs_of_nonneg (sub_nonneg.mpr h2), sub_mul, one_mul,
        div_mul_cancel₀ _ hn0.ne']
    have h3 : ‖w - z‖ ≤ euclideanNorm (w - z) :=
      (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg _)).mpr fun i =>
        PiLp.norm_apply_le (WithLp.toLp 2 (w - z)) i
    linarith
  set f : OAI.Topology.HomologySphere.Model (d + 2) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 3)) :=
    (Fin.consLinearEquiv ℝ fun _ : Fin (d + 3) => ℝ).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (d + 3) => ℝ).symm with hf
  obtain ⟨θ, hθ, hθr, hθlt, hθR⟩ := exists_radialEmbedding f hr0 hrR
  set T : EuclideanSpace ℝ (Fin (d + 3)) ≃ₜ (Fin (d + 3) → ℝ) :=
    (PiLp.homeomorph 2 fun _ : Fin (d + 3) => ℝ).trans (Homeomorph.addLeft u₀) with hT
  have hTv : ∀ y, T y = u₀ + WithLp.ofLp y := fun _ => rfl
  have hTn : ∀ y, euclideanNorm (T y - u₀) = ‖y‖ := fun y => by
    rw [hTv, add_sub_cancel_left]
    rfl
  have hTθ : ∀ y, T (θ y) ∈ χ.target := fun y => hR _ (by rw [hTn]; exact hθlt y)
  set sf : OAI.Topology.HomologySphere.Model (d + 2) → Model M :=
    fun y => e (χ.symm (T (θ y))) with hsf
  have hsfo : IsOpenEmbedding sf := by
    have hTθo : IsOpenEmbedding fun y => T (θ y) := T.isOpenEmbedding.comp hθ
    have h1 : IsOpenEmbedding fun y => χ.symm (T (θ y)) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (χ.continuousOn_symm.comp_continuous hTθo.continuous hTθ)
        (fun a b h => hTθo.injective (χ.symm.injOn (hTθ a) (hTθ b) h)) fun V hV => by
          rw [show (fun y => χ.symm (T (θ y))) = χ.symm ∘ fun y => T (θ y) from rfl, image_comp]
          refine χ.isOpen_image_symm_of_subset_target (hTθo.isOpenMap V hV) ?_
          rintro _ ⟨y, -, rfl⟩
          exact hTθ y
    exact e.isOpenEmbedding.comp h1
  set s : HomologySphere.EuclideanChart d (Model M) := ⟨sf, hsfo⟩ with hs
  have hint : ∀ x : Model M, x ∈ s.interior ↔ e.symm x ∈ D.interior := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_ball_zero_iff] at hy
      change e.symm (e (χ.symm (T (θ y)))) ∈ D.interior
      rw [e.symm_apply_apply]
      refine ⟨χ.map_target (hTθ y), (weight_lt_one_iff hr0 _).mpr ?_⟩
      change euclideanNorm (χ (χ.symm (T (θ y))) - u₀) < r
      rw [χ.right_inv (hTθ y), hTn]
      exact (hθr y).mpr hy
    · rintro ⟨h1, h2⟩
      have h3 := (weight_lt_one_iff hr0 _).mp h2
      change euclideanNorm (χ (e.symm x) - u₀) < r at h3
      set w := T.symm (χ (e.symm x)) with hw
      have hwn : ‖w‖ = euclideanNorm (χ (e.symm x) - u₀) := by
        rw [← hTn, hw, T.apply_symm_apply]
      obtain ⟨y, hy⟩ := hθR w (by rw [hwn]; exact h3.trans hrR)
      refine ⟨y, mem_ball_zero_iff.mpr ((hθr y).mp (by rw [hy, hwn]; exact h3)), ?_⟩
      change e (χ.symm (T (θ y))) = x
      rw [hy, hw, T.apply_symm_apply, χ.left_inv h1, e.apply_symm_apply]
  have hext : ∀ x : Model M, x ∈ s.exterior ↔ e.symm x ∉ D.interior := fun x =>
    not_congr (hint x)
  have hx₀e : e x₀ ∈ s.exterior := (hext _).mpr (by rwa [e.symm_apply_apply])
  set F : C(Model M, Target (d + 3)) := D.collapse.comp ⟨e.symm, e.symm.continuous⟩ with hF
  have hFext : ∀ x ∈ s.exterior, F x = OnePoint.infty := fun x hx =>
    D.toDisc.collapse_of_notMem ((hext x).mp hx)
  have hFid : ∀ x y, F x = F y ↔ x = y ∨ x ∈ s.exterior ∧ y ∈ s.exterior := by
    intro x y
    constructor
    · intro h
      rcases D.toDisc.eq_or_notMem_of_collapse_eq h with h | h
      · exact Or.inl (e.symm.injective h)
      · exact Or.inr ⟨(hext x).mpr h.1, (hext y).mpr h.2⟩
    · rintro (rfl | ⟨hx, hy⟩)
      · rfl
      · rw [hFext x hx, hFext y hy]
  have hFs : Surjective F := (D.toDisc.surjective_collapse hx₀).comp e.symm.surjective
  obtain ⟨p⟩ := s.exterior_contracts charts hom ⟨e x₀, hx₀e⟩
  obtain ⟨m, m0, mP⟩ := s.extend_homotopy (ContinuousMap.id (Model M))
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(s.exterior, Model M)).comp p.toContinuousMap)
    (fun x => congrArg (fun z : s.exterior => z.val) (p.map_zero_left x))
  have hm1 : ∀ x ∈ s.exterior, m (1, x) = e x₀ := fun x hx =>
    (mP 1 ⟨x, hx⟩).trans (congrArg Subtype.val (p.map_one_left ⟨x, hx⟩))
  have hmext : ∀ (t : I) (x : Model M), x ∈ s.exterior → m (t, x) ∈ s.exterior := fun t x hx =>
    mP t ⟨x, hx⟩ ▸ (p (t, ⟨x, hx⟩)).prop
  have qF : IsQuotientMap F := IsQuotientMap.of_surjective_continuous hFs F.continuous
  set L : C(Model M, Model M) := m.comp (ContinuousMap.prodMk (.const _ 1) (.id _)) with hL
  have hLF : FactorsThrough L F := fun x y h => by
    rcases (hFid x y).1 h with h | h
    · rw [h]
    · exact (hm1 x h.1).trans (hm1 y h.2).symm
  set Y := qF.lift L hLF with hY
  have hYF : ∀ x, Y (F x) = m (1, x) := fun x => DFunLike.congr_fun (qF.lift_comp L hLF) x
  set iF : C(I × Model M, I × Target (d + 3)) :=
    ContinuousMap.prodMk .fst (F.comp .snd) with hiF
  have qiF : IsQuotientMap iF := IsQuotientMap.of_surjective_continuous (fun p => by
    obtain ⟨x, h⟩ := hFs p.2
    exact ⟨(p.1, x), Prod.ext rfl h⟩) iF.continuous
  have hMF : FactorsThrough (F.comp m) iF := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    obtain rfl : i = j := congrArg Prod.fst h
    rcases (hFid x y).1 (congrArg Prod.snd h) with h | h
    · rw [h]
    · exact (hFid _ _).2 (Or.inr ⟨hmext i x h.1, hmext i y h.2⟩)
  set Mz := qiF.lift (F.comp m) hMF with hMz
  have hMzF : ∀ (i : I) (x : Model M), Mz (i, F x) = F (m (i, x)) := fun i x =>
    DFunLike.congr_fun (qiF.lift_comp (F.comp m) hMF) (i, x)
  set a : C(Target (d + 3), M.space) := ContinuousMap.comp ⟨e.symm, e.symm.continuous⟩ Y with ha
  set mm : C(I × M.space, M.space) :=
    ⟨fun p => e.symm (m (p.1, e p.2)), e.symm.continuous.comp (m.continuous.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))⟩ with hmm
  have hcoll : ∀ x : M.space, F (e x) = D.collapse x := fun x => by
    change D.collapse (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  refine ⟨a, ?_, ?_, mm, fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · refine ContinuousMap.Homotopic.symm ⟨⟨Mz, fun z => ?_, fun z => ?_⟩⟩
    · obtain ⟨x, rfl⟩ := hFs z
      change Mz (0, F x) = F x
      rw [hMzF, m0]
      rfl
    · obtain ⟨x, rfl⟩ := hFs z
      change Mz (1, F x) = D.collapse (e.symm (Y (F x)))
      rw [hMzF, hYF]
      rfl
  · change e.symm (Y OnePoint.infty) = x₀
    rw [← hFext _ hx₀e, hYF, hm1 _ hx₀e, e.symm_apply_apply]
  · change e.symm (m (0, e x)) = x
    rw [m0]
    exact e.symm_apply_apply x
  · change e.symm (m (1, e x)) = e.symm (Y (D.collapse x))
    rw [← hcoll, hYF]
  · change e.symm (m (t, e x)) ∉ D.interior
    exact (hext _).mp (hmext t _ ((hext _).mpr (by rwa [e.symm_apply_apply])))

def Good (M : OrientedHomotopySphere.{u} n) (a : C(Target n, M.space)) : Prop :=
  ∃ D : PositiveDisc M, (D.collapse.comp a).Homotopic (ContinuousMap.id _)

variable {M : OrientedHomotopySphere.{u} n}

theorem PositiveDisc.exists_notMem_interior [NeZero n] (D : PositiveDisc M) :
    ∃ x₀, x₀ ∉ D.interior := by
  set v : Fin n → ℝ := Pi.single 0 1 with hv
  have hv1 : euclideanNorm v = 1 := by
    rw [euclideanNorm, hv, PiLp.toLp_single, PiLp.norm_single, norm_one]
  have hr := D.radius_pos
  set w := D.chart D.center + D.radius • v with hw
  have hwv : D.toDisc.coordinate w = v := by
    change D.radius⁻¹ • (w - D.chart D.center) = v
    rw [hw, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  have hw1 : radialWeight (D.toDisc.coordinate w) = 1 := by
    rw [hwv, radialWeight_eq_sq, hv1, one_pow]
  have hwt : w ∈ D.chart.target := D.subset (le_of_eq hw1)
  refine ⟨D.chart.symm w, fun h => ?_⟩
  have h2 := h.2
  rw [D.chart.right_inv hwt, hw1] at h2
  exact lt_irrefl _ h2

theorem exists_good (hn : 5 ≤ n) (M : OrientedHomotopySphere.{u} n) : ∃ a, Good M a := by
  have : NeZero n := ⟨by omega⟩
  have := connectedSpace_space (M := M) (by omega)
  obtain ⟨p⟩ := (inferInstance : Nonempty M.space)
  obtain ⟨D, -⟩ := PositiveDisc.exists_at (M := M) (by omega) p
  obtain ⟨x₀, hx₀⟩ := D.exists_notMem_interior
  obtain ⟨a, h, -⟩ := D.exists_inverse hn x₀ hx₀
  exact ⟨a, D, h⟩

theorem Good.collapse_comp (hn : 5 ≤ n) {a : C(Target n, M.space)} (h : Good M a)
    (D : PositiveDisc M) : (D.collapse.comp a).Homotopic (ContinuousMap.id _) := by
  obtain ⟨D', h⟩ := h
  exact ((PositiveDisc.homotopic_collapse (by omega) D D').comp
    (ContinuousMap.Homotopic.refl a)).trans h

theorem Good.comp_collapse (hn : 5 ≤ n) {a : C(Target n, M.space)} (h : Good M a)
    (D : PositiveDisc M) : (a.comp D.collapse).Homotopic (ContinuousMap.id _) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨x₀, hx₀⟩ := D.exists_notMem_interior
  obtain ⟨b, -, -, m, m0, m1, -⟩ := D.exists_inverse hn x₀ hx₀
  have hb : (ContinuousMap.id M.space).Homotopic (b.comp D.collapse) := ⟨⟨m, m0, m1⟩⟩
  have hab : a.Homotopic b := by
    have h1 := hb.comp (ContinuousMap.Homotopic.refl a)
    have h2 := (ContinuousMap.Homotopic.refl b).comp (h.collapse_comp hn D)
    exact h1.trans h2
  exact (hab.comp (ContinuousMap.Homotopic.refl _)).trans hb.symm

theorem Good.homotopic (hn : 5 ≤ n) {a₁ a₂ : C(Target n, M.space)} (h₁ : Good M a₁)
    (h₂ : Good M a₂) : a₁.Homotopic a₂ := by
  obtain ⟨D, h⟩ := h₂
  have h1 := (h₁.comp_collapse hn D).comp (ContinuousMap.Homotopic.refl a₂)
  have h2 := (ContinuousMap.Homotopic.refl a₁).comp h
  exact h2.symm.trans h1

theorem Good.exists_homotopyEquiv (hn : 5 ≤ n) {a : C(Target n, M.space)} (h : Good M a) :
    ∃ e : ContinuousMap.HomotopyEquiv (Target n) M.space, e.toFun = a := by
  obtain ⟨D, h'⟩ := id h
  exact ⟨⟨a, D.collapse, h', h.comp_collapse hn D⟩, rfl⟩

end Novikov.HomotopySphere
