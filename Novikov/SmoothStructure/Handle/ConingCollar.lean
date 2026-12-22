module

public import Novikov.SmoothStructure.Handle.ConingBox
public import Novikov.LefschetzDuality.Connelly

@[expose] public section

noncomputable section

open Set Function Topology Metric Bornology unitInterval

namespace Novikov

def HasLocalCollar {X : Type*} [TopologicalSpace X] (A : Set X) (p : A) : Prop :=
  ∃ (U K : Set A), IsOpen U ∧ p ∈ U ∧ U ⊆ K ∧ IsCompact K ∧
    ∃ κ : C(K × I, X), Injective κ ∧ (∀ z : K, κ (z, 0) = z.1.1) ∧
      (∀ z : K × I, κ z ∈ A ↔ z.2 = 0) ∧
      IsOpen (κ '' {z | z.1.1 ∈ U ∧ (z.2 : ℝ) < 1})

namespace ConingData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (d : ConingData E)

theorem hasLocalCollar_top (eS : sphere (0 : E × ℝ) 1 ≃ₜ d.face)
    (heS : ∀ s, (eS s).1.1 = d.F (coningBoxPoint d.r d.a s)) (p₀ : d.face)
    (hp₀ : (eS.symm p₀ : E × ℝ) = (0, 1)) : HasLocalCollar d.face p₀ := by
  have eSsymm : ∀ z : d.face, d.F (coningBoxPoint d.r d.a (eS.symm z)) = z.1.1 := fun z => by
    rw [← heS, eS.apply_symm_apply]
  have ha := d.a_pos
  have hab := d.a_lt_b
  have ha1 := d.a_lt_one
  have hr := d.r_pos
  have hr2 := d.r_lt_two_mul
  have : CompactSpace d.ball := isCompact_iff_compactSpace.mp d.isCompact_ball
  have : CompactSpace d.face := isCompact_iff_compactSpace.mp d.isClosed_face.isCompact
  set n : E × ℝ := (0, 1) with hn
  obtain ⟨ε, hε, hfar⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ z : E × I, d.r ≤ ‖z.1‖ → ε ≤ ‖(d.F z).1‖ := by
    obtain ⟨ε, hε, hsmall⟩ := exists_puncturedExtension_norm_lt d.ψ.symm d.symm_bottom hr
    refine ⟨ε, hε, fun z hz => not_lt.mp fun hc => ?_⟩
    have hz0 : z.1 ≠ 0 := norm_pos_iff.mp (hr.trans_le hz)
    rw [F, puncturedExtension_of_ne d.ψ z hz0] at hc
    have h := hsmall _ hc
    rw [d.ψ.symm_apply_apply] at h
    exact hz.not_gt h
  set η : ℝ := min ε (1 - d.a) with hη
  have hη0 : 0 < η := lt_min hε (by linarith)
  have hflat : ∀ p : E × I, ‖p.1‖ < η → 1 - η < (p.2 : ℝ) → d.M p ≤ 1 ∧ (d.M p = 1 ↔ p.2 = 1) := by
    intro p h1 h2
    have h3 : ‖(d.G p).1‖ < d.r := by
      refine not_le.mp fun h => ?_
      have h4 := hfar _ h
      rw [d.F_G] at h4
      exact absurd (h4.trans_lt h1) (not_lt.mpr (min_le_left _ _))
    have h4 : d.a < ((d.G p).2 : ℝ) := by
      refine not_le.mp fun h => ?_
      have h5 : d.G p = p :=
        (d.F_fix _ (h3.trans hr2) (h.trans_lt hab)).symm.trans (d.F_G p)
      rw [h5] at h
      have h6 : η ≤ 1 - d.a := min_le_right _ _
      linarith
    have h5 : d.M p ≤ 1 := (norm_coningBoxCoord_le_iff hr ha1 (d.G p)).mpr ⟨h3.le, h4.le⟩
    have h6 : d.M p < 1 ↔ ((d.G p).2 : ℝ) < 1 :=
      (norm_coningBoxCoord_lt_iff hr ha1 (d.G p)).trans
        ⟨fun h => h.2.2, fun h => ⟨h3, h4, h⟩⟩
    refine ⟨h5, fun h => (d.G_top p).mp (Subtype.ext ?_), fun h => ?_⟩
    · exact le_antisymm (d.G p).2.2.2 (not_lt.mp fun h7 => (h6.mpr h7).ne h)
    · refine le_antisymm h5 (not_lt.mp fun h7 => ?_)
      have h8 := h6.mp h7
      rw [(d.G_top p).mpr h] at h8
      exact lt_irrefl _ h8
  set U : Set d.face := {z | ‖z.1.1.1‖ < η / 2 ∧ 1 - η / 2 < (z.1.1.2 : ℝ)} with hU
  set K : Set d.face := {z | ‖z.1.1.1‖ ≤ η / 2 ∧ z.1.1.2 = 1} with hK
  have hval : Continuous fun z : d.face => z.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hUo : IsOpen U :=
    (isOpen_lt (continuous_fst.comp hval).norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_snd.comp hval)))
  have hKc : IsCompact K :=
    ((isClosed_le (continuous_fst.comp hval).norm continuous_const).inter
      (isClosed_eq (continuous_snd.comp hval) continuous_const)).isCompact
  have htopA : ∀ z ∈ U, z.1.1.2 = 1 := fun z hz =>
    (hflat z.1.1 (by linarith [hz.1]) (by linarith [hz.2])).2.mp z.2
  have hp₀1 : p₀.1.1 = (0, 1) := by
    rw [← eSsymm p₀, hp₀]
    have h1 : coningBoxPoint d.r d.a n = (0, 1) := by
      refine Prod.ext (smul_zero d.r) (Subtype.ext ?_)
      rw [coningBoxPoint_time ha.le ha1 (show ‖n.2‖ ≤ 1 from norm_one.le)]
      change (d.a + 1) / 2 + (1 - d.a) / 2 * 1 = 1
      ring
    rw [h1]
    exact puncturedExtension_of_eq d.ψ _ rfl
  have hp₀U : p₀ ∈ U := by
    change ‖p₀.1.1.1‖ < η / 2 ∧ 1 - η / 2 < (p₀.1.1.2 : ℝ)
    rw [hp₀1]
    refine ⟨by rw [norm_zero]; linarith, ?_⟩
    change 1 - η / 2 < 1
    linarith
  have hUK : U ⊆ K := fun z hz => ⟨hz.1.le, htopA z hz⟩
  let τ : K × I → E × I := fun q =>
    (q.1.1.1.1.1, projIcc 0 1 zero_le_one (1 - η / 2 * (q.2 : ℝ)))
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (by linarith)
  have hτt : ∀ q : K × I, ((τ q).2 : ℝ) = 1 - η / 2 * (q.2 : ℝ) := by
    intro q
    have h1 : 1 - η / 2 * (q.2 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [q.2.2.1, q.2.2.2], by nlinarith [q.2.2.1]⟩
    change (projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
    rw [projIcc_of_mem zero_le_one h1]
  have hτN : ∀ q : K × I, d.M (τ q) ≤ 1 ∧ (d.M (τ q) = 1 ↔ (τ q).2 = 1) := by
    intro q
    have h1 : ‖(τ q).1‖ ≤ η / 2 := q.1.2.1
    refine hflat _ (by linarith) ?_
    rw [hτt]
    nlinarith [q.2.2.2]
  have hτ0 : ∀ q : K × I, (τ q).2 = 1 ↔ q.2 = 0 := by
    intro q
    constructor
    · intro h
      have h1 := hτt q
      rw [h] at h1
      have h2 : η / 2 * (q.2 : ℝ) = 0 := by
        change (1 : ℝ) = 1 - η / 2 * (q.2 : ℝ) at h1
        linarith
      exact Subtype.ext ((mul_eq_zero.mp h2).resolve_left (by positivity))
    · intro h
      refine Subtype.ext ?_
      rw [hτt, h]
      change 1 - η / 2 * 0 = 1
      ring
  have hτc : Continuous τ := by
    have h1 : Continuous fun q : K × I => q.1.1.1.1 :=
      hval.comp (continuous_subtype_val.comp continuous_fst)
    exact (continuous_fst.comp h1).prodMk (continuous_projIcc.comp (continuous_const.sub
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  let κ : C(K × I, d.ball) := ⟨fun q => ⟨τ q, (hτN q).1⟩, hτc.subtype_mk _⟩
  refine ⟨U, K, hUo, hp₀U, hUK, hKc, κ, ?_, ?_, ?_, ?_⟩
  · intro q q' h
    have h1 : τ q = τ q' := congrArg Subtype.val h
    have h2 : q.1.1.1.1.1 = q'.1.1.1.1.1 := by
      have h := congrArg Prod.fst h1
      exact h
    have h3 : q.1.1.1.1.2 = q'.1.1.1.1.2 := q.1.2.2.trans q'.1.2.2.symm
    have h4 := congrArg (fun p : E × I => (p.2 : ℝ)) h1
    simp only [hτt] at h4
    refine Prod.ext (Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext h2 h3))))
      (Subtype.ext (mul_left_cancel₀ (by positivity : η / 2 ≠ 0) ?_))
    linarith
  · intro z
    refine Subtype.ext (Prod.ext rfl ?_)
    change (τ (z, 0)).2 = z.1.1.1.2
    rw [(hτ0 _).mpr rfl, z.2.2]
  · intro q
    exact (hτN q).2.trans (hτ0 q)
  · have he : κ '' {q | q.1.1 ∈ U ∧ (q.2 : ℝ) < 1} =
        Subtype.val ⁻¹' {p : E × I | ‖p.1‖ < η / 2 ∧ 1 - η / 2 < (p.2 : ℝ)} := by
      ext p
      constructor
      · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
        refine ⟨hq.1, ?_⟩
        change 1 - η / 2 < ((τ q).2 : ℝ)
        rw [hτt]
        nlinarith
      · rintro ⟨h1, h2⟩
        have h3 := hflat (p.1.1, 1) (by change ‖p.1.1‖ < η; linarith)
          (by change 1 - η < 1; linarith)
        have h4 : d.M (p.1.1, 1) = 1 := h3.2.mpr rfl
        let z : d.face := ⟨⟨(p.1.1, 1), h3.1⟩, h4⟩
        have hzU : z ∈ U := ⟨h1, by change 1 - η / 2 < 1; linarith⟩
        have h5 : (1 - (p.1.2 : ℝ)) / (η / 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        have h6 : 0 ≤ (1 - (p.1.2 : ℝ)) / (η / 2) :=
          div_nonneg (by linarith [p.1.2.2.2]) (by positivity)
        refine ⟨(⟨z, hUK hzU⟩, ⟨_, h6, h5.le⟩), ⟨hzU, h5⟩,
          Subtype.ext (Prod.ext rfl (Subtype.ext ?_))⟩
        change ((τ _).2 : ℝ) = p.1.2
        rw [hτt]
        change 1 - η / 2 * ((1 - (p.1.2 : ℝ)) / (η / 2)) = p.1.2
        rw [mul_div_cancel₀ _ (by positivity : η / 2 ≠ 0), sub_sub_cancel]
    rw [he]
    exact ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))).preimage
      continuous_subtype_val

theorem hasLocalCollar_side (eS : sphere (0 : E × ℝ) 1 ≃ₜ d.face)
    (heS : ∀ s, (eS s).1.1 = d.F (coningBoxPoint d.r d.a s)) (p₀ : d.face)
    (hp₀ : (eS.symm p₀ : E × ℝ) ≠ (0, 1)) : HasLocalCollar d.face p₀ := by
  have eSsymm : ∀ z : d.face, d.F (coningBoxPoint d.r d.a (eS.symm z)) = z.1.1 := fun z => by
    rw [← heS, eS.apply_symm_apply]
  have ha := d.a_pos
  have hab := d.a_lt_b
  have ha1 := d.a_lt_one
  have hr := d.r_pos
  have hr2 := d.r_lt_two_mul
  have : CompactSpace d.ball := isCompact_iff_compactSpace.mp d.isCompact_ball
  have : CompactSpace d.face := isCompact_iff_compactSpace.mp d.isClosed_face.isCompact
  have hsn : ∀ s : sphere (0 : E × ℝ) 1, ‖(s : E × ℝ)‖ = 1 := norm_unitSphere
  set n : E × ℝ := (0, 1) with hn
  set w₀ : sphere (0 : E × ℝ) 1 := eS.symm p₀ with hw₀
  set η : ℝ := dist (w₀ : E × ℝ) n / 2 with hη
  have hη0 : 0 < η := half_pos (dist_pos.mpr hp₀)
  set δ : ℝ := min (d.b - d.a) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  set U : Set d.face := {z | dist (eS.symm z : E × ℝ) w₀ < η} with hU
  set K : Set d.face := {z | dist (eS.symm z : E × ℝ) w₀ ≤ η} with hK
  have hsv : Continuous fun z : d.face => (eS.symm z : E × ℝ) :=
    continuous_subtype_val.comp eS.symm.continuous
  have hUo : IsOpen U := isOpen_lt (hsv.dist continuous_const) continuous_const
  have hKc : IsCompact K := (isClosed_le (hsv.dist continuous_const) continuous_const).isCompact
  have hp₀U : p₀ ∈ U := by
    change dist (w₀ : E × ℝ) w₀ < η
    rwa [dist_self]
  have hUK : U ⊆ K := fun z (hz : dist _ _ < η) => hz.le
  have hne : ∀ w : E × ℝ, dist w w₀ ≤ η → w ≠ n := by
    intro w hw h
    rw [h, dist_comm] at hw
    linarith
  have hsm : ∀ u : I, 0 < 1 - δ * (u : ℝ) ∧ 1 - δ * (u : ℝ) ≤ 1 := by
    intro u
    constructor
    · nlinarith [u.2.1, u.2.2]
    · nlinarith [u.2.1]
  have hns : ∀ (s : sphere (0 : E × ℝ) 1) (u : I),
      ‖(1 - δ * (u : ℝ)) • (s : E × ℝ)‖ = 1 - δ * (u : ℝ) := by
    intro s u
    rw [norm_smul, Real.norm_of_nonneg (hsm u).1.le, hsn, mul_one]
  have hns1 : ∀ (s : sphere (0 : E × ℝ) 1) (u : I),
      ‖(1 - δ * (u : ℝ)) • (s : E × ℝ)‖ ≤ 1 := fun s u => (hns s u).le.trans (hsm u).2
  have hdom : ∀ (s : sphere (0 : E × ℝ) 1) (u : I), (s : E × ℝ) ≠ n →
      (coningBoxPoint d.r d.a ((1 - δ * (u : ℝ)) • (s : E × ℝ))).1 ≠ 0 ∨
        ((coningBoxPoint d.r d.a ((1 - δ * (u : ℝ)) • (s : E × ℝ))).2 : ℝ) < d.b := by
    intro s u hs
    by_cases hs1 : (s : E × ℝ).1 = 0
    · right
      have h1 := hsn s
      rw [Prod.norm_def, hs1, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs] at h1
      have h2 : (s : E × ℝ).2 = -1 := by
        rcases abs_cases (s : E × ℝ).2 with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact absurd (Prod.ext hs1 (h2.symm.trans h1)) hs
        · linarith
      rw [coningBoxPoint_time ha.le ha1 ((norm_snd_le _).trans (hns1 s u))]
      change (d.a + 1) / 2 + (1 - d.a) / 2 * ((1 - δ * (u : ℝ)) * (s : E × ℝ).2) < d.b
      have h3 : δ ≤ d.b - d.a := min_le_left _ _
      have h4 : δ * (u : ℝ) ≤ δ := mul_le_of_le_one_right hδ0.le u.2.2
      have h5 : (1 - d.a) * (δ * (u : ℝ)) ≤ 1 * δ :=
        mul_le_mul (by linarith) h4 (mul_nonneg hδ0.le u.2.1) zero_le_one
      rw [h2]
      nlinarith
    · left
      exact smul_ne_zero hr.ne' (smul_ne_zero (hsm u).1.ne' hs1)
  let w : K × I → E × ℝ := fun q => (1 - δ * (q.2 : ℝ)) • (eS.symm q.1.1 : E × ℝ)
  have hwc : Continuous w :=
    (continuous_const.sub (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd))).smul
      (hsv.comp (continuous_subtype_val.comp continuous_fst))
  have hw1 : ∀ q : K × I, ‖w q‖ ≤ 1 := fun q => hns1 _ _
  have hwM : ∀ q : K × I, d.M (d.F (coningBoxPoint d.r d.a (w q))) = 1 - δ * (q.2 : ℝ) := fun q =>
    (d.M_F _ (hw1 q)).trans (hns _ _)
  have hτc : Continuous fun q : K × I => d.F (coningBoxPoint d.r d.a (w q)) := by
    refine continuous_iff_continuousAt.mpr fun q => ?_
    exact (d.F_continuousAt _ (hdom (eS.symm q.1.1) q.2 (hne _ q.1.2))).comp
      (f := fun q => coningBoxPoint d.r d.a (w q))
        ((continuous_coningBoxPoint d.r d.a).comp hwc).continuousAt
  let κ : C(K × I, d.ball) := ⟨fun q => ⟨d.F (coningBoxPoint d.r d.a (w q)),
    (hwM q).le.trans (hsm q.2).2⟩, hτc.subtype_mk _⟩
  refine ⟨U, K, hUo, hp₀U, hUK, hKc, κ, ?_, ?_, ?_, ?_⟩
  · intro q q' h
    have h1 : d.F (coningBoxPoint d.r d.a (w q)) = d.F (coningBoxPoint d.r d.a (w q')) :=
      congrArg Subtype.val h
    have h2 := congrArg (fun p => coningBoxCoord d.r d.a (d.G p)) h1
    simp only [d.G_F] at h2
    rw [coningBoxCoord_coningBoxPoint hr ha.le ha1 (hw1 q),
        coningBoxCoord_coningBoxPoint hr ha.le ha1 (hw1 q')] at h2
    have h3 := congrArg norm h2
    simp only [w, hns] at h3
    have h4 : q.2 = q'.2 :=
      Subtype.ext (mul_left_cancel₀ hδ0.ne' (by linarith))
    simp only [w, h4] at h2
    have h5 : (eS.symm q.1.1 : E × ℝ) = eS.symm q'.1.1 :=
      smul_right_injective (E × ℝ) (hsm q'.2).1.ne' h2
    exact Prod.ext (Subtype.ext (eS.symm.injective (Subtype.ext h5))) h4
  · intro z
    refine Subtype.ext ?_
    change d.F (coningBoxPoint d.r d.a ((1 - δ * ((0 : I) : ℝ)) • (eS.symm z.1 : E × ℝ))) = z.1.1.1
    rw [Set.Icc.coe_zero, mul_zero, sub_zero, one_smul, eSsymm]
  · intro q
    change d.M (d.F (coningBoxPoint d.r d.a (w q))) = 1 ↔ q.2 = 0
    rw [hwM]
    constructor
    · intro h
      have h1 : δ * (q.2 : ℝ) = 0 := by linarith
      exact Subtype.ext ((mul_eq_zero.mp h1).resolve_left hδ0.ne')
    · intro h
      rw [h, Set.Icc.coe_zero, mul_zero, sub_zero]
  · set Ω : Set (E × ℝ) := {v | 1 - δ < ‖v‖} ∩
      (fun v => dist (‖v‖⁻¹ • v) (w₀ : E × ℝ)) ⁻¹' Iio η with hΩ
    have hΩo : IsOpen Ω := by
      refine ContinuousOn.isOpen_inter_preimage (fun v hv => ?_)
        (isOpen_lt continuous_const continuous_norm) isOpen_Iio
      have hv0 : ‖v‖ ≠ 0 := by
        have h1 : 1 - δ < ‖v‖ := hv
        intro h2
        linarith
      have h3 : Continuous fun u : E × ℝ => dist u (w₀ : E × ℝ) :=
        continuous_id.dist continuous_const
      exact (h3.continuousAt.comp (f := fun u : E × ℝ => ‖u‖⁻¹ • u)
        ((continuous_norm.continuousAt.inv₀ hv0).smul continuousAt_id)).continuousWithinAt
    have he : κ '' {q | q.1.1 ∈ U ∧ (q.2 : ℝ) < 1} =
        {p : d.ball | coningBoxCoord d.r d.a (d.G p.1) ∈ Ω} := by
      ext p
      constructor
      · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
        change coningBoxCoord d.r d.a (d.G (d.F (coningBoxPoint d.r d.a (w q)))) ∈ Ω
        rw [d.G_F, coningBoxCoord_coningBoxPoint hr ha.le ha1 (hw1 q)]
        have h1 : ‖w q‖ = 1 - δ * (q.2 : ℝ) := hns _ _
        refine ⟨?_, ?_⟩
        · change 1 - δ < ‖w q‖
          rw [h1]
          nlinarith
        · change dist (‖w q‖⁻¹ • w q) w₀ < η
          rw [h1]
          simp only [w]
          rw [inv_smul_smul₀ (hsm q.2).1.ne']
          exact hq
      · intro hp
        set v := coningBoxCoord d.r d.a (d.G p.1) with hv
        have hv1 : ‖v‖ ≤ 1 := p.2
        have hvδ : 1 - δ < ‖v‖ := hp.1
        have hv0 : ‖v‖ ≠ 0 := by
          intro h
          linarith
        have hs : ‖v‖⁻¹ • v ∈ sphere (0 : E × ℝ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
        set s : sphere (0 : E × ℝ) 1 := ⟨_, hs⟩ with hs'
        have hzU : eS s ∈ U := by
          change dist (eS.symm (eS s) : E × ℝ) w₀ < η
          rw [eS.symm_apply_apply]
          exact hp.2
        have h1 : (1 - ‖v‖) / δ < 1 := by
          rw [div_lt_one hδ0]
          linarith
        have h2 : 0 ≤ (1 - ‖v‖) / δ := div_nonneg (by linarith) hδ0.le
        refine ⟨(⟨eS s, hUK hzU⟩, ⟨_, h2, h1.le⟩), ⟨hzU, h1⟩, Subtype.ext ?_⟩
        change d.F (coningBoxPoint d.r d.a ((1 - δ * ((1 - ‖v‖) / δ)) • (eS.symm (eS s) : E × ℝ))) =
          p.1
        rw [eS.symm_apply_apply, mul_div_cancel₀ _ hδ0.ne', sub_sub_cancel]
        change d.F (coningBoxPoint d.r d.a (‖v‖ • ‖v‖⁻¹ • v)) = p.1
        rw [smul_inv_smul₀ hv0, hv, d.F_M]
    rw [he]
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hpd : p.1.1 ≠ 0 ∨ (p.1.2 : ℝ) < d.b := by
      set v := coningBoxCoord d.r d.a (d.G p.1) with hv
      have hv1 : ‖v‖ ≤ 1 := p.2
      have hvδ : 1 - δ < ‖v‖ := hp.1
      have hv0 : ‖v‖ ≠ 0 := by
        intro h
        linarith
      have hs : ‖v‖⁻¹ • v ∈ sphere (0 : E × ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0]
      have hu1 : (1 - ‖v‖) / δ ≤ 1 := by
        rw [div_le_one hδ0]
        linarith
      have hu0 : 0 ≤ (1 - ‖v‖) / δ := div_nonneg (by linarith) hδ0.le
      have h1 := hdom ⟨_, hs⟩ ⟨_, hu0, hu1⟩ (hne _ (le_of_lt hp.2))
      change (coningBoxPoint d.r d.a ((1 - δ * ((1 - ‖v‖) / δ)) • ‖v‖⁻¹ • v)).1 ≠ 0 ∨
        ((coningBoxPoint d.r d.a ((1 - δ * ((1 - ‖v‖) / δ)) • ‖v‖⁻¹ • v)).2 : ℝ) < d.b at h1
      rw [mul_div_cancel₀ _ hδ0.ne', sub_sub_cancel, smul_inv_smul₀ hv0, hv,
        coningBoxPoint_coningBoxCoord hr ha1] at h1
      rcases h1 with h1 | h1
      · exact Or.inl fun h => h1 ((puncturedExtension_fst_eq_zero d.ψ.symm p.1).mpr h)
      · by_cases h2 : p.1.1 = 0
        · have h3 : d.G p.1 = p.1 := puncturedExtension_of_eq d.ψ.symm _ h2
          rw [h3] at h1
          exact Or.inr h1
        · exact Or.inl h2
    have hc : ContinuousAt (fun p : d.ball => coningBoxCoord d.r d.a (d.G p.1)) p :=
      (continuous_coningBoxCoord d.r d.a).continuousAt.comp
        ((d.G_continuousAt _ hpd).comp (f := fun p : d.ball => p.1)
          continuous_subtype_val.continuousAt)
    exact hc.preimage_mem_nhds (hΩo.mem_nhds hp)

theorem exists_collar (eS : sphere (0 : E × ℝ) 1 ≃ₜ d.face)
    (heS : ∀ s, (eS s).1.1 = d.F (coningBoxPoint d.r d.a s)) :
    Nonempty (LefschetzDuality.Collar d.face) := by
  have : CompactSpace d.ball := isCompact_iff_compactSpace.mp d.isCompact_ball
  obtain ⟨C, -⟩ := LefschetzDuality.exists_collar_of_locally d.isClosed_face univ fun p₀ => by
    have h : HasLocalCollar d.face p₀ := by
      by_cases hp₀ : (eS.symm p₀ : E × ℝ) = (0, 1)
      · exact d.hasLocalCollar_top eS heS p₀ hp₀
      · exact d.hasLocalCollar_side eS heS p₀ hp₀
    obtain ⟨U, K, hU, hp, hUK, hK, κ, h1, h2, h3, h4⟩ := h
    exact ⟨U, K, hU, hp, hUK, hK, κ, h1, h2, h3, h4, subset_univ _⟩
  exact ⟨C⟩

omit [FiniteDimensional ℝ E] in
theorem level_mem_of_M_lt (p : E × I) (hp : d.M p < 1) : 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 := by
  obtain ⟨-, h2, h3⟩ := (d.M_lt_iff p).mp hp
  constructor
  · refine lt_of_le_of_ne p.2.2.1 fun h => ?_
    have h4 : (d.G p).2 = 0 := by
      refine puncturedExtension_bottom d.ψ d.bottom (d.G p) ?_
      change (d.F (d.G p)).2 = 0
      rw [d.F_G]
      exact Subtype.ext h.symm
    have h5 : ((d.G p).2 : ℝ) = 0 := by
      rw [h4]
      rfl
    rw [h5] at h2
    exact h2.not_gt d.a_pos
  · refine lt_of_le_of_ne p.2.2.2 fun h => ?_
    have h4 : p.2 = 1 := Subtype.ext h
    rw [(d.G_top p).mpr h4] at h3
    exact lt_irrefl _ h3

theorem isOpen_image_collar (C : LefschetzDuality.Collar d.face) (O : Set (d.face × I))
    (hO : IsOpen O) (h01 : ∀ q ∈ O, q.2 ≠ 0 ∧ (q.2 : ℝ) < 1) :
    IsOpen (Subtype.val '' (C.map '' O)) := by
  have h1 : IsOpen (C.map '' O) := by
    have he : C.map '' O = C.map '' {q | (q.2 : ℝ) < 1} \ C.map '' Oᶜ := by
      rw [← image_sdiff C.closedEmbedding.injective]
      congr 1
      ext q
      exact ⟨fun hq => ⟨(h01 q hq).2, not_not_intro hq⟩, fun hq => not_not.mp hq.2⟩
    rw [he]
    exact C.open_initial.sdiff (C.closedEmbedding.isClosedMap _ hO.isClosed_compl)
  obtain ⟨T, hT, hTe⟩ := isOpen_induced_iff.mp h1
  have h2 : ∀ p ∈ Subtype.val '' (C.map '' O), d.M p < 1 := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact lt_of_le_of_ne (C.map q).2 fun h => (h01 q hq).1 ((C.mem_iff q).mp h)
  have h3 : Subtype.val '' (C.map '' O) = T ∩ {p | d.M p < 1} := by
    refine Subset.antisymm (fun p hp => ⟨?_, h2 p hp⟩) fun p hp => ?_
    · obtain ⟨y, hy, rfl⟩ := hp
      rw [← hTe] at hy
      exact hy
    · refine ⟨⟨p, show d.M p ≤ 1 from le_of_lt hp.2⟩, ?_, rfl⟩
      rw [← hTe]
      exact hp.1
  rw [h3]
  exact hT.inter d.isOpen_M_lt

theorem isCompact_ball_diff_collar (C : LefschetzDuality.Collar d.face) :
    IsCompact (d.ball \ Subtype.val '' (C.map '' {q | (q.2 : ℝ) < 1 / 2})) := by
  have : CompactSpace d.ball := isCompact_iff_compactSpace.mp d.isCompact_ball
  have h1 : IsOpen (C.map '' {q | (q.2 : ℝ) < 1 / 2}) := by
    have he : C.map '' {q | (q.2 : ℝ) < 1 / 2} =
        C.map '' {q | (q.2 : ℝ) < 1} \ C.map '' {q | (q.2 : ℝ) < 1 / 2}ᶜ := by
      rw [← image_sdiff C.closedEmbedding.injective]
      congr 1
      ext q
      refine ⟨fun (hq : (q.2 : ℝ) < 1 / 2) => ⟨?_, not_not_intro hq⟩, fun hq => not_not.mp hq.2⟩
      change (q.2 : ℝ) < 1
      linarith
    rw [he]
    exact C.open_initial.sdiff (C.closedEmbedding.isClosedMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).isClosed_compl)
  have he : d.ball \ Subtype.val '' (C.map '' {q | (q.2 : ℝ) < 1 / 2}) =
      Subtype.val '' (C.map '' {q | (q.2 : ℝ) < 1 / 2})ᶜ := by
    ext p
    constructor
    · rintro ⟨hp, hnp⟩
      exact ⟨⟨p, hp⟩, fun h => hnp (mem_image_of_mem _ h), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, fun ⟨y', hy', he⟩ => hy ?_⟩
      rwa [← Subtype.ext he]
  rw [he]
  exact h1.isClosed_compl.isCompact.image continuous_subtype_val

end ConingData

end Novikov
