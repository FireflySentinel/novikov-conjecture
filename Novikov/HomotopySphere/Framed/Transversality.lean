module

public import Novikov.HomotopySphere.Framed.Collapse
public import Novikov.HomotopySphere.Framed.RegularLevel
public import OAI.Analysis.Sard.CriticalValues
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open scoped unitInterval Topology.Homotopy Manifold ContDiff

namespace Novikov.HomotopySphere.Framed

variable {n k : ℕ}

def ballChart (v : Fin k → ℝ) : Fin k → ℝ := (1 - radialWeight v)⁻¹ • v

theorem contDiff_radialWeight : ContDiff ℝ ∞ (radialWeight (k := k)) :=
  ContDiff.sum fun i _ =>
    (show ContDiff ℝ ∞ fun v : Fin k → ℝ => v i from contDiff_apply ℝ (fun _ : Fin k => ℝ) i).pow 2

theorem contDiffOn_ballChart : ContDiffOn ℝ ∞ (ballChart (k := k)) {v | radialWeight v < 1} :=
  ((contDiffOn_const.sub contDiff_radialWeight.contDiffOn).inv
    fun _ hv => (sub_pos.mpr hv).ne').smul contDiffOn_id

theorem radialWeight_nonneg (v : Fin k → ℝ) : 0 ≤ radialWeight v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_le_norm_ballChart {v : Fin k → ℝ} (hv : radialWeight v < 1) :
    ‖v‖ ≤ ‖ballChart v‖ := by
  have h1 : 0 < 1 - radialWeight v := sub_pos.mpr hv
  rw [ballChart, norm_smul, norm_inv, Real.norm_of_nonneg h1.le, le_inv_mul_iff₀ h1]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (radialWeight_nonneg v))

theorem ballChart_eq_zero_iff {v : Fin k → ℝ} (hv : radialWeight v < 1) :
    ballChart v = 0 ↔ v = 0 := by
  rw [ballChart, smul_eq_zero]
  exact or_iff_right (inv_ne_zero (sub_pos.mpr hv).ne')

theorem surjective_fderiv_ballChart {v : Fin k → ℝ} (hv : radialWeight v < 1) :
    Surjective (fderiv ℝ ballChart v) := by
  have h1 : 0 < 1 - radialWeight v := sub_pos.mpr hv
  set Q : (Fin k → ℝ) →L[ℝ] ℝ := ∑ i, (2 * v i) • ContinuousLinearMap.proj i with hQ
  have hw : HasFDerivAt radialWeight Q v := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h := (hasFDerivAt_apply (𝕜 := ℝ) i v).pow 2
    simpa using h
  have hinv : HasFDerivAt (fun w : Fin k → ℝ => (1 - radialWeight w)⁻¹)
      (((1 - radialWeight v) ^ 2)⁻¹ • Q) v := by
    have h := (hasDerivAt_inv h1.ne').comp_hasFDerivAt v (hw.const_sub 1)
    rw [neg_smul_neg] at h
    exact h
  have h : HasFDerivAt ballChart
      ((1 - radialWeight v)⁻¹ • ContinuousLinearMap.id ℝ (Fin k → ℝ) +
        (((1 - radialWeight v) ^ 2)⁻¹ • Q).smulRight v) v := hinv.smul (hasFDerivAt_id v)
  have hQv : Q v = 2 * radialWeight v := by
    simp only [hQ, radialWeight, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hinj : Injective (fderiv ℝ ballChart v) := by
    rw [h.fderiv]
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    change (1 - radialWeight v)⁻¹ • x + (((1 - radialWeight v) ^ 2)⁻¹ * Q x) • v = 0 at hx
    have hx' : x = -((1 - radialWeight v)⁻¹ * Q x) • v := by
      have h2 := congrArg ((1 - radialWeight v) • ·) hx
      simp only [smul_add, smul_smul, smul_zero] at h2
      rw [mul_inv_cancel₀ h1.ne', one_smul] at h2
      have e : (1 - radialWeight v) * (((1 - radialWeight v) ^ 2)⁻¹ * Q x) =
          (1 - radialWeight v)⁻¹ * Q x := by
        field_simp
      rw [e] at h2
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h2
    have hQx : Q x = 0 := by
      have h2 := congrArg Q hx'
      rw [map_smul, hQv, smul_eq_mul] at h2
      have h3 : Q x * (1 + radialWeight v) = 0 := by
        have h4 := congrArg (· * (1 - radialWeight v)) h2
        have e : -((1 - radialWeight v)⁻¹ * Q x) * (2 * radialWeight v) * (1 - radialWeight v) =
            -(Q x * (2 * radialWeight v)) := by
          field_simp
        simp only [e] at h4
        linear_combination h4
      exact (mul_eq_zero.mp h3).resolve_right (by linarith [radialWeight_nonneg v])
    rw [hx', hQx, mul_zero, neg_zero, zero_smul]
  exact LinearMap.injective_iff_surjective.mp
    (show Injective (fderiv ℝ ballChart v).toLinearMap from hinj)

theorem exists_open_surjective {N : ℕ} {g : (Fin N → ℝ) → (Fin k → ℝ)} {U Z : Set (Fin N → ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hZ : Z ⊆ U)
    (hs : ∀ y ∈ Z, Surjective (fderiv ℝ g y)) :
    ∃ O, IsOpen O ∧ Z ⊆ O ∧ O ⊆ U ∧ ∀ y ∈ O, Surjective (fderiv ℝ g y) := by
  have hc : ContinuousOn (fderiv ℝ g) U := hg.continuousOn_fderiv_of_isOpen hU (mod_cast le_top)
  let S : ((Fin k → ℝ) →L[ℝ] (Fin N → ℝ)) → Set (Fin N → ℝ) := fun B =>
    U ∩ (fun y => (fderiv ℝ g y).comp B) ⁻¹' {A | IsUnit A}
  have hS : ∀ B, IsOpen (S B) := fun B =>
    (hc.clm_comp continuousOn_const).isOpen_inter_preimage hU Units.isOpen
  refine ⟨⋃ B, S B, isOpen_iUnion hS, fun y hy => ?_, iUnion_subset fun _ => inter_subset_left,
    fun y hy => ?_⟩
  · obtain ⟨B, hB⟩ := (fderiv ℝ g y).toLinearMap.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (hs y hy))
    refine mem_iUnion.mpr ⟨B.toContinuousLinearMap, hZ hy, ?_⟩
    have e : (fderiv ℝ g y).comp B.toContinuousLinearMap = 1 :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hB v
    change IsUnit ((fderiv ℝ g y).comp B.toContinuousLinearMap)
    rw [e]
    exact isUnit_one
  · obtain ⟨B, -, hu⟩ := mem_iUnion.mp hy
    obtain ⟨u, hu⟩ := hu
    refine fun v => ⟨B ((↑u⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) v), ?_⟩
    change ((fderiv ℝ g y).comp B) ((↑u⁻¹ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) v) = v
    have hu' : (u : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) = (fderiv ℝ g y).comp B := hu
    rw [← hu']
    change ((u : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) * ↑u⁻¹) v = v
    rw [Units.mul_inv]
    rfl

theorem exists_regularLevel_of_cls_eq_one (D : Datum (n + k) k)
    (hsm : ContDiffOn ℝ ∞ D.map D.dom) (hsurj : ∀ y ∈ D.zeros, Surjective (fderiv ℝ D.map y))
    (h : D.cls = Quotient.mk _ GenLoop.const) :
    ∃ R : RegularLevel (n + k + 1) n k, R.height = (fun p => p 0) ∧
      (∀ p, (p ∈ R.dom ∧ R.map p = 0 ∧ p 0 = 0) ↔ (p 0 = 0 ∧ Fin.tail p ∈ D.zeros)) ∧
      ∃ ε > (0 : ℝ), ∀ p ∈ R.dom, p 0 ≤ 1 / 10 → R.map p = ballChart (ε⁻¹ • D.map (Fin.tail p)) := by
  classical
  obtain ⟨K, ε, ha⟩ := D.exists_admissible
  rw [Datum.cls_eq ha] at h
  obtain ⟨H⟩ : GenLoop.Homotopic (D.loop ha) GenLoop.const := Quotient.exact h
  have hbdry : ∀ (s : I) (x : I^ Fin (n + k)), x ∈ Cube.boundary (Fin (n + k)) →
      H (s, x) = OnePoint.infty := fun s x hx => (H.eq_fst s hx).trans
    ((D.loop ha).2 x hx)
  set clamp : (Fin (n + k) → ℝ) → (I^ Fin (n + k)) :=
    fun y i => Set.projIcc 0 1 zero_le_one (y i) with hclamp
  have hclampc : Continuous clamp :=
    continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  set Hh : (Fin (n + k + 1) → ℝ) → Target k := fun p =>
    H (Set.projIcc 0 1 zero_le_one (3 * p 0 - 1), clamp (Fin.tail p)) with hHh
  have htail : Continuous (Fin.tail : (Fin (n + k + 1) → ℝ) → Fin (n + k) → ℝ) :=
    continuous_pi fun i => continuous_apply _
  have hHc : Continuous Hh := H.continuous.comp
    ((continuous_projIcc.comp (by fun_prop)).prodMk (hclampc.comp htail))
  have hclampb : ∀ y, y ∉ cubeInterior (n + k) → clamp y ∈ Cube.boundary (Fin (n + k)) := by
    intro y hy
    obtain ⟨i, hi⟩ : ∃ i, y i ∉ Ioo (0 : ℝ) 1 := by
      by_contra hc
      exact hy fun i _ => not_not.mp fun h => hc ⟨i, h⟩
    refine ⟨i, ?_⟩
    rcases le_or_gt (y i) 0 with h0 | h0
    · exact Or.inl (projIcc_of_le_left zero_le_one h0)
    · exact Or.inr (projIcc_of_right_le zero_le_one (not_lt.mp fun h1 => hi ⟨h0, h1⟩))
  have hH_cube : ∀ p : Fin (n + k + 1) → ℝ, Fin.tail p ∉ cubeInterior (n + k) → Hh p = OnePoint.infty :=
    fun p hp => hbdry _ _ (hclampb _ hp)
  have hH_top : ∀ p : Fin (n + k + 1) → ℝ, 2 / 3 ≤ p 0 → Hh p = OnePoint.infty := by
    intro p hp
    have e : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * p 0 - 1) = 1 :=
      projIcc_of_right_le zero_le_one (by linarith)
    change H (_, _) = _
    rw [e, H.apply_one]
    rfl
  have hH_low : ∀ p : Fin (n + k + 1) → ℝ, p 0 ≤ 1 / 3 → Hh p = D.collapse K ε (Fin.tail p) := by
    intro p hp
    by_cases hc : Fin.tail p ∈ cubeInterior (n + k)
    · have e : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * p 0 - 1) = 0 :=
        projIcc_of_le_left zero_le_one (by linarith)
      have ec : cubeVal (clamp (Fin.tail p)) = Fin.tail p := by
        funext i
        have hi := hc i (mem_univ i)
        change ((Set.projIcc (0 : ℝ) 1 zero_le_one (Fin.tail p i) : I) : ℝ) = _
        rw [projIcc_of_mem zero_le_one ⟨hi.1.le, hi.2.le⟩]
      change H (_, _) = _
      rw [e, H.apply_zero]
      change D.collapse K ε (cubeVal (clamp (Fin.tail p))) = _
      rw [ec]
    · rw [hH_cube p hc]
      exact (ite_eq_right fun hm => hc (D.dom_subset (ha.subset_dom hm))).symm
  set W : Set (Fin (n + k + 1) → ℝ) := Hh ⁻¹' range ((↑) : (Fin k → ℝ) → Target k) with hW
  have hWo : IsOpen W := OnePoint.isOpen_range_coe.preimage hHc
  have hce : IsOpenEmbedding ((↑) : (Fin k → ℝ) → Target k) := OnePoint.isOpenEmbedding_coe
  set inv := hce.toOpenPartialHomeomorph ((↑) : (Fin k → ℝ) → Target k) with hinv
  set F : (Fin (n + k + 1) → ℝ) → (Fin k → ℝ) := fun p => inv.symm (Hh p) with hF
  have hFH : ∀ p ∈ W, ((F p : Fin k → ℝ) : Target k) = Hh p := fun p hp =>
    hce.toOpenPartialHomeomorph_right_inv _ hp
  have hFc : ContinuousOn F W := by
    have h2 : ContinuousOn inv.symm (range ((↑) : (Fin k → ℝ) → Target k)) := by
      have := inv.continuousOn_symm
      rwa [show inv.target = range ((↑) : (Fin k → ℝ) → Target k) from
        hce.toOpenPartialHomeomorph_target _] at this
    exact h2.comp hHc.continuousOn fun p hp => hp
  have hlow : ∀ p ∈ W, p 0 ≤ 1 / 3 → Fin.tail p ∈ K ∧
      radialWeight (ε⁻¹ • D.map (Fin.tail p)) < 1 ∧
      F p = ballChart (ε⁻¹ • D.map (Fin.tail p)) := by
    intro p hp h0
    have e := (hFH p hp).trans (hH_low p h0)
    unfold Datum.collapse at e
    by_cases hK : Fin.tail p ∈ K
    · rw [ite_eq_left hK] at e
      by_cases hq : radialWeight (ε⁻¹ • D.map (Fin.tail p)) < 1
      · rw [radial_of_lt hq] at e
        exact ⟨hK, hq, OnePoint.coe_injective e⟩
      · rw [radial_of_le (not_lt.mp hq)] at e
        exact absurd e (OnePoint.coe_ne_infty _)
    · rw [ite_eq_right hK] at e
      exact absurd e (OnePoint.coe_ne_infty _)
  set model : (Fin (n + k + 1) → ℝ) → (Fin k → ℝ) :=
    fun p => ballChart (ε⁻¹ • D.map (Fin.tail p)) with hmodel
  set O₀ : Set (Fin (n + k + 1) → ℝ) := Fin.tail ⁻¹' D.dom ∩
    (fun p => radialWeight (ε⁻¹ • D.map (Fin.tail p))) ⁻¹' Iio 1 with hO₀
  have htailsm : ContDiff ℝ ∞ (Fin.tail : (Fin (n + k + 1) → ℝ) → Fin (n + k) → ℝ) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (n + k + 1) => ℝ) i.succ
  have hgsm : ContDiffOn ℝ ∞ (fun p : Fin (n + k + 1) → ℝ => ε⁻¹ • D.map (Fin.tail p))
      (Fin.tail ⁻¹' D.dom) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : Fin (n + k + 1) → ℝ => D.map (Fin.tail p))
        (Fin.tail ⁻¹' D.dom) := hsm.comp htailsm.contDiffOn fun _ hp => hp
    exact h1.const_smul ε⁻¹
  have hmodelsm : ContDiffOn ℝ ∞ model O₀ :=
    contDiffOn_ballChart.comp (hgsm.mono inter_subset_left) fun _ hp => hp.2
  have hO₀o : IsOpen O₀ := hgsm.continuousOn.isOpen_inter_preimage
    (D.isOpen_dom.preimage htail) (isOpen_lt continuous_radialWeight continuous_const)
  let Wo : TopologicalSpace.Opens (Fin (n + k + 1) → ℝ) := ⟨W, hWo⟩
  have : LocallyCompactSpace Wo := hWo.locallyCompactSpace
  have hfc : Continuous fun p : Wo => F p.1 :=
    continuousOn_iff_continuous_domRestrict.mp hFc
  set S : Set Wo := {p | p.1 0 ≤ 1 / 4} with hS
  set U : Set Wo := {p | p.1 0 < 1 / 3} with hU
  have h0c : Continuous fun p : Wo => p.1 0 := (continuous_apply 0).comp continuous_subtype_val
  have hSc : IsClosed S := isClosed_le h0c continuous_const
  have hUS : U ∈ 𝓝ˢ S := (isOpen_lt h0c continuous_const).mem_nhdsSet.mpr
    fun p hp => show p.1 0 < 1 / 3 from lt_of_le_of_lt hp (by norm_num)
  have hfU : ContMDiffOn 𝓘(ℝ, Fin (n + k + 1) → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
      (fun p : Wo => F p.1) U := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (n + k + 1) → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
        (fun p : Wo => model p.1) U := by
      refine (contMDiffOn_iff_contDiffOn.mpr hmodelsm).comp
        contMDiff_subtype_val.contMDiffOn fun p hp => ?_
      have h := hlow p.1 p.2 (le_of_lt hp)
      exact ⟨ha.subset_dom h.1, h.2.1⟩
    exact h1.congr fun p hp => (hlow p.1 p.2 (le_of_lt hp)).2.2
  obtain ⟨G, hGF, hGS, -⟩ := hfc.exists_contMDiff_approx_and_eqOn
    𝓘(ℝ, Fin (n + k + 1) → ℝ) (⊤ : ℕ∞) (ε := fun _ => 1 / 4) continuous_const
    (fun _ => by norm_num) hSc hUS hfU
  set Gt : (Fin (n + k + 1) → ℝ) → (Fin k → ℝ) :=
    fun p => if hp : p ∈ W then G ⟨p, hp⟩ else 0 with hGt
  have hGtW : ∀ p : Wo, Gt p.1 = G p := fun p => dite_eq_left p.2
  have hGtsm : ContDiffOn ℝ ∞ Gt W := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.mp ?_)
    refine (contMDiffAt_subtype_iff (U := Wo) (x := ⟨p, hp⟩)).mp ?_
    refine (G.contMDiff ⟨p, hp⟩).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    exact hGtW q
  have hbase : ∀ p ∈ W, p 0 ≤ 1 / 4 → Gt p = model p := by
    intro p hp h0
    rw [hGtW ⟨p, hp⟩, hGS (show (⟨p, hp⟩ : Wo) ∈ S from h0)]
    exact (hlow p hp (h0.trans (by norm_num))).2.2
  obtain ⟨O, hOo, hZO, -, hOs⟩ := exists_open_surjective D.isOpen_dom hsm D.zeros_subset_dom
    hsurj
  have hρ : ∃ ρ > 0, ∀ y ∈ K, y ∉ O → ρ ≤ ‖ε⁻¹ • D.map y‖ := by
    have hc : IsCompact (K \ O) := ha.isCompact.diff hOo
    rcases (K \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy hn => absurd (show y ∈ K \ O from ⟨hy, hn⟩)
        (he ▸ notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hc.exists_isMinOn hne
        ((D.continuousOn_map.mono (sdiff_subset.trans ha.subset_dom)).const_smul ε⁻¹).norm
      refine ⟨‖ε⁻¹ • D.map y₀‖, norm_pos_iff.mpr fun h0 => hy₀.2 (hZO ?_),
        fun y hy hn => hmin ⟨hy, hn⟩⟩
      exact ⟨ha.subset_dom hy₀.1, (smul_eq_zero.mp h0).resolve_left (inv_ne_zero ha.pos.ne')⟩
  obtain ⟨ρ, hρ0, hρle⟩ := hρ
  have hsard : volume (Gt '' (W ∩ {p | ¬Surjective (fderiv ℝ Gt p)})) = 0 :=
    OAI.Analysis.Sard.measure_criticalValues volume Gt W hWo
      fun p hp => hGtsm.contDiffAt (hWo.mem_nhds hp)
  obtain ⟨v, hvn, hvc⟩ : ∃ v : Fin k → ℝ, ‖v‖ < min (1 / 4) ρ ∧
      v ∉ Gt '' (W ∩ {p | ¬Surjective (fderiv ℝ Gt p)}) := by
    have hpos : 0 < volume (ball (0 : Fin k → ℝ) (min (1 / 4) ρ)) :=
      measure_ball_pos volume _ (lt_min (by norm_num) hρ0)
    by_contra hc
    refine hpos.ne' (measure_mono_null (fun v hv => ?_) hsard)
    exact not_not.mp fun h => hc ⟨v, mem_ball_zero_iff.mp hv, h⟩
  set β : ℝ → ℝ := fun t => Real.smoothTransition (10 * t - 1) with hβ
  have hβ0 : ∀ t, t ≤ 1 / 10 → β t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ1 : ∀ t, 1 / 5 ≤ t → β t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hβv : ∀ t, ‖β t • v‖ ≤ ‖v‖ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  set Φ : (Fin (n + k + 1) → ℝ) → (Fin k → ℝ) := fun p => Gt p - β (p 0) • v with hΦ
  have hβsm : ContDiff ℝ ∞ fun p : Fin (n + k + 1) → ℝ => β (p 0) • v :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin (n + k + 1) => ℝ) 0)).sub contDiff_const)).smul contDiff_const
  have hΦsm : ContDiffOn ℝ ∞ Φ W := hGtsm.sub hβsm.contDiffOn
  have hzero : ∀ p ∈ W, Φ p = 0 → ‖F p‖ < 1 / 2 := by
    intro p hp h0
    have h1 : Gt p = β (p 0) • v := sub_eq_zero.mp h0
    have h2 : dist (Gt p) (F p) < 1 / 4 := by
      rw [hGtW ⟨p, hp⟩]
      exact hGF ⟨p, hp⟩
    have h3 : ‖Gt p‖ < 1 / 4 := by
      rw [h1]
      exact (hβv _).trans_lt (hvn.trans_le (min_le_left _ _))
    have h4 := norm_le_norm_add_norm_sub' (F p) (Gt p)
    rw [dist_comm, dist_eq_norm] at h2
    linarith
  have hcompact : IsCompact {p | p ∈ W ∧ Φ p = 0 ∧ 0 ≤ p 0} := by
    set box : Set (Fin (n + k + 1) → ℝ) :=
      univ.pi fun _ => Icc (0 : ℝ) 1 with hbox
    set C := box ∩ Hh ⁻¹' (((↑) : (Fin k → ℝ) → Target k) '' closedBall 0 (1 / 2)) with hC
    have hCc : IsCompact C := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      ((((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed).preimage hHc)
    have hCW : C ⊆ W := fun p hp => image_subset_range _ _ hp.2
    have e : {p | p ∈ W ∧ Φ p = 0 ∧ 0 ≤ p 0} = C ∩ Φ ⁻¹' {0} := by
      ext p
      constructor
      · rintro ⟨hp, h0, ht⟩
        have hb := hzero p hp h0
        have hH : Hh p ∈ ((↑) : (Fin k → ℝ) → Target k) '' closedBall 0 (1 / 2) :=
          ⟨F p, mem_closedBall_zero_iff.mpr hb.le, hFH p hp⟩
        have hne : Hh p ≠ OnePoint.infty := by
          rw [← hFH p hp]
          exact OnePoint.coe_ne_infty _
        have hc : Fin.tail p ∈ cubeInterior (n + k) := by
          by_contra hc
          exact hne (hH_cube p hc)
        have h1 : p 0 ≤ 1 := by
          by_contra h1
          exact hne (hH_top p (by linarith [not_le.mp h1]))
        refine ⟨⟨fun i _ => ?_, hH⟩, h0⟩
        refine Fin.cases ⟨ht, h1⟩ (fun j => ?_) i
        have hj := hc j (mem_univ j)
        exact ⟨hj.1.le, hj.2.le⟩
      · rintro ⟨hp, h0⟩
        exact ⟨hCW hp, h0, (hp.1 0 (mem_univ _)).1⟩
    rw [e]
    have hcl : IsClosed (C ∩ Φ ⁻¹' {0}) :=
      (hΦsm.continuousOn.mono hCW).preimage_isClosed_of_isClosed hCc.isClosed isClosed_singleton
    exact hCc.of_isClosed_subset hcl inter_subset_left
  have hysurj : ∀ p ∈ W, Φ p = 0 → p 0 < 1 / 4 → ∀ a, ∀ t : ℝ,
      ∃ w : Fin (n + k + 1) → ℝ, w 0 = t ∧ fderiv ℝ Φ p w = a := by
    intro p hp h0 hlt a t
    have hl := hlow p hp (hlt.le.trans (by norm_num))
    have hpO₀ : p ∈ O₀ := ⟨ha.subset_dom hl.1, hl.2.1⟩
    set y := Fin.tail p with hy
    have hyO : y ∈ O := by
      by_contra hyO
      have h1 := hρle y hl.1 hyO
      have h2 := norm_le_norm_ballChart hl.2.1
      have h3 : model p = β (p 0) • v := by
        rw [← hbase p hp hlt.le]
        exact sub_eq_zero.mp h0
      change ‖ε⁻¹ • D.map y‖ ≤ ‖model p‖ at h2
      rw [h3] at h2
      exact absurd ((h1.trans h2).trans (hβv _)) (not_le.mpr (hvn.trans_le (min_le_right _ _)))
    have hmd : DifferentiableAt ℝ model p :=
      (hmodelsm.contDiffAt (hO₀o.mem_nhds hpO₀)).differentiableAt (by simp)
    have hbd : DifferentiableAt ℝ (fun p : Fin (n + k + 1) → ℝ => β (p 0) • v) p :=
      (hβsm.differentiable (by simp)).differentiableAt
    have heq : Φ =ᶠ[𝓝 p] fun q => model q - β (q 0) • v := by
      have ho : IsOpen (W ∩ {q : Fin (n + k + 1) → ℝ | q 0 < 1 / 4}) :=
        hWo.inter (isOpen_lt (continuous_apply 0) continuous_const)
      filter_upwards [ho.mem_nhds ⟨hp, hlt⟩] with q hq
      change Gt q - _ = _
      rw [hbase q hq.1 (show q 0 < 1 / 4 from hq.2).le]
    set Dβ := fderiv ℝ (fun p : Fin (n + k + 1) → ℝ => β (p 0) • v) p with hDβ
    have hDΦ : fderiv ℝ Φ p = fderiv ℝ model p - Dβ := by
      rw [heq.fderiv_eq]
      exact fderiv_fun_sub hmd hbd
    set L : (Fin (n + k + 1) → ℝ) →L[ℝ] (Fin (n + k) → ℝ) :=
      ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ with hL
    have hgd : HasFDerivAt D.map (fderiv ℝ D.map y) y :=
      ((hsm.contDiffAt (D.isOpen_dom.mem_nhds (ha.subset_dom hl.1))).differentiableAt
        (by simp)).hasFDerivAt
    have hbc : HasFDerivAt ballChart (fderiv ℝ ballChart (ε⁻¹ • D.map y))
        (ε⁻¹ • D.map y) :=
      ((contDiffOn_ballChart.contDiffAt ((isOpen_lt continuous_radialWeight
        continuous_const).mem_nhds hl.2.1)).differentiableAt (by simp)).hasFDerivAt
    have hmder : HasFDerivAt model ((fderiv ℝ ballChart (ε⁻¹ • D.map y)).comp
        ((ε⁻¹ • fderiv ℝ D.map y).comp L)) p := by
      have h1 : HasFDerivAt (fun x => ε⁻¹ • D.map x) (ε⁻¹ • fderiv ℝ D.map y) (L p) :=
        hgd.const_smul ε⁻¹
      have h2 : HasFDerivAt (fun q : Fin (n + k + 1) → ℝ => ε⁻¹ • D.map (L q))
          ((ε⁻¹ • fderiv ℝ D.map y).comp L) p := h1.comp p L.hasFDerivAt
      have h3 : HasFDerivAt ballChart (fderiv ℝ ballChart (ε⁻¹ • D.map y))
          (ε⁻¹ • D.map (L p)) := hbc
      exact h3.comp p h2
    set c : Fin (n + k + 1) → ℝ := Fin.cons t 0 with hc
    obtain ⟨z, hz⟩ := surjective_fderiv_ballChart hl.2.1
      (a - fderiv ℝ Φ p c)
    obtain ⟨u, hu⟩ := hOs y hyO (ε • z)
    set w : Fin (n + k + 1) → ℝ := Fin.cons 0 u with hw
    have hLw : L w = u := funext fun i => by simp [hL, hw]
    have hΦw : fderiv ℝ Φ p w = a - fderiv ℝ Φ p c := by
      have hDw : Dβ w = 0 := by
        have h1 : HasFDerivAt (fun q : Fin (n + k + 1) → ℝ => β (q 0) • v)
            (((fderiv ℝ β (p 0)).comp (ContinuousLinearMap.proj 0)).smulRight v) p := by
          have h2 : DifferentiableAt ℝ β (p 0) :=
            ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
              contDiff_const)).differentiable (n := (⊤ : ℕ∞)) (by simp)).differentiableAt
          exact (h2.hasFDerivAt.comp p (hasFDerivAt_apply (𝕜 := ℝ) 0 p)).smul_const v
        rw [hDβ, h1.fderiv]
        change (fderiv ℝ β (p 0)) (w 0) • v = 0
        rw [show w 0 = 0 from rfl, map_zero, zero_smul]
      rw [hDΦ, _root_.sub_apply, hDw, sub_zero, hmder.fderiv]
      change fderiv ℝ ballChart (ε⁻¹ • D.map y) (ε⁻¹ • fderiv ℝ D.map y (L w)) = _
      rw [hLw, hu, inv_smul_smul₀ ha.pos.ne', hz, hDΦ, hmder.fderiv]
    refine ⟨c + w, by simp [hc, hw], ?_⟩
    rw [map_add, hΦw, add_sub_cancel]
  have hreg : ∀ p ∈ W, Φ p = 0 → 1 / 5 < p 0 → Surjective (fderiv ℝ Φ p) := by
    intro p hp h0 hlt
    have heq : Φ =ᶠ[𝓝 p] fun q => Gt q - v := by
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hlt] with q hq
      change Gt q - β (q 0) • v = _
      rw [hβ1 _ (le_of_lt hq), one_smul]
    rw [heq.fderiv_eq, fderiv_sub_const]
    refine not_not.mp fun hs => hvc ⟨p, ⟨hp, hs⟩, ?_⟩
    have h1 : Gt p = β (p 0) • v := sub_eq_zero.mp h0
    rw [h1, hβ1 _ hlt.le, one_smul]
  have hproj : ∀ p : Fin (n + k + 1) → ℝ,
      fderiv ℝ (fun p : Fin (n + k + 1) → ℝ => p 0) p = ContinuousLinearMap.proj 0 :=
    fun p => (hasFDerivAt_apply (𝕜 := ℝ) 0 p).fderiv
  refine ⟨⟨W, hWo, Φ, fun p => p 0, hΦsm, (contDiff_apply ℝ (fun _ : Fin (n + k + 1) => ℝ) 0).contDiffOn, by omega,
    hcompact, ?_, ?_⟩, rfl, fun p => ?_, ε, ha.pos, fun p hp h0 => ?_⟩
  · intro p hp h0 _
    by_cases hlt : p 0 < 1 / 4
    · intro a
      obtain ⟨w, -, hw⟩ := hysurj p hp h0 hlt a 0
      exact ⟨w, hw⟩
    · exact hreg p hp h0 (lt_of_lt_of_le (by norm_num) (not_lt.mp hlt))
  · rintro p hp h0 ht ⟨a, t⟩
    obtain ⟨w, hw0, hw⟩ := hysurj p hp h0 (by
      rw [show p 0 = 0 from ht]
      norm_num) a t
    refine ⟨w, Prod.ext hw ?_⟩
    change fderiv ℝ (fun p : Fin (n + k + 1) → ℝ => p 0) p w = t
    rw [hproj]
    exact hw0
  · change (p ∈ W ∧ Φ p = 0 ∧ p 0 = 0) ↔ _
    constructor
    · rintro ⟨hp, h0, ht⟩
      have hl := hlow p hp (by rw [ht]; norm_num)
      have h1 : model p = 0 := by
        rw [← hbase p hp (by rw [ht]; norm_num)]
        have h2 := sub_eq_zero.mp h0
        rwa [hβ0 _ (by rw [ht]; norm_num), zero_smul] at h2
      have h3 := (ballChart_eq_zero_iff hl.2.1).mp h1
      exact ⟨ht, ha.subset_dom hl.1, (smul_eq_zero.mp h3).resolve_left (inv_ne_zero ha.pos.ne')⟩
    · rintro ⟨ht, hz⟩
      have hzK : Fin.tail p ∈ K := interior_subset (ha.zeros_subset hz)
      have hg : ε⁻¹ • D.map (Fin.tail p) = 0 := by rw [hz.2, smul_zero]
      have hw0 : radialWeight (0 : Fin k → ℝ) < 1 := by simp [radialWeight]
      have hHp : Hh p = ((0 : Fin k → ℝ) : Target k) := by
        rw [hH_low p (by rw [ht]; norm_num)]
        unfold Datum.collapse
        rw [ite_eq_left hzK, hg, radial_of_lt hw0, smul_zero]
      have hp : p ∈ W := ⟨0, hHp.symm⟩
      refine ⟨hp, ?_, ht⟩
      change Gt p - β (p 0) • v = 0
      rw [hbase p hp (by rw [ht]; norm_num), hβ0 _ (by rw [ht]; norm_num), zero_smul, sub_zero]
      change ballChart (ε⁻¹ • D.map (Fin.tail p)) = 0
      rw [hg, ballChart, smul_zero]
  · change Gt p - β (p 0) • v = _
    rw [hbase p hp (h0.trans (by norm_num)), hβ0 _ h0, zero_smul, sub_zero]

end Novikov.HomotopySphere.Framed
