module

public import Novikov.SmoothStructure.Handle.ConingExtension

@[expose] public section

noncomputable section

open Set Function Topology Metric Bornology unitInterval

namespace Novikov

variable {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℝ E]

def coningBoxCoord (r a : ℝ) (z : E × I) : E × ℝ :=
  (r⁻¹ • z.1, ((z.2 : ℝ) - (a + 1) / 2) / ((1 - a) / 2))

def coningBoxPoint (r a : ℝ) (w : E × ℝ) : E × I :=
  (r • w.1, projIcc 0 1 zero_le_one ((a + 1) / 2 + (1 - a) / 2 * w.2))

theorem continuous_coningBoxCoord (r a : ℝ) : Continuous (coningBoxCoord (E := E) r a) :=
  (continuous_fst.const_smul r⁻¹).prodMk
    (((continuous_subtype_val.comp continuous_snd).sub continuous_const).div_const _)

theorem continuous_coningBoxPoint (r a : ℝ) : Continuous (coningBoxPoint (E := E) r a) :=
  (continuous_fst.const_smul r).prodMk
    (continuous_projIcc.comp (continuous_const.add (continuous_const.mul continuous_snd)))

theorem coningBoxPoint_coningBoxCoord {r a : ℝ} (hr : 0 < r) (ha : a < 1) (z : E × I) :
    coningBoxPoint r a (coningBoxCoord r a z) = z := by
  refine Prod.ext (smul_inv_smul₀ hr.ne' z.1) ?_
  have h : (a + 1) / 2 + (1 - a) / 2 * (((z.2 : ℝ) - (a + 1) / 2) / ((1 - a) / 2)) = z.2 := by
    rw [mul_div_cancel₀ _ (by linarith : (1 - a) / 2 ≠ 0)]
    ring
  change projIcc 0 1 zero_le_one _ = z.2
  change projIcc 0 1 zero_le_one
    ((a + 1) / 2 + (1 - a) / 2 * (((z.2 : ℝ) - (a + 1) / 2) / ((1 - a) / 2))) = z.2
  rw [h, projIcc_val]

theorem coningBoxPoint_time {r a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) {w : E × ℝ} (hw : ‖w.2‖ ≤ 1) :
    ((coningBoxPoint r a w).2 : ℝ) = (a + 1) / 2 + (1 - a) / 2 * w.2 := by
  rw [Real.norm_eq_abs, abs_le] at hw
  have h1 : (a + 1) / 2 + (1 - a) / 2 * w.2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
  change (projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
  rw [projIcc_of_mem zero_le_one h1]

theorem coningBoxCoord_coningBoxPoint {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha : a < 1) {w : E × ℝ}
    (hw : ‖w‖ ≤ 1) : coningBoxCoord r a (coningBoxPoint r a w) = w := by
  refine Prod.ext (inv_smul_smul₀ hr.ne' w.1) ?_
  change (((coningBoxPoint r a w).2 : ℝ) - (a + 1) / 2) / ((1 - a) / 2) = w.2
  rw [coningBoxPoint_time ha0 ha ((norm_snd_le w).trans hw), add_sub_cancel_left,
    mul_div_cancel_left₀ _ (by linarith : (1 - a) / 2 ≠ 0)]

theorem norm_coningBoxCoord_le_iff {r a : ℝ} (hr : 0 < r) (ha : a < 1) (z : E × I) :
    ‖coningBoxCoord r a z‖ ≤ 1 ↔ ‖z.1‖ ≤ r ∧ a ≤ (z.2 : ℝ) := by
  have h2 : (0 : ℝ) < (1 - a) / 2 := by linarith
  rw [coningBoxCoord, Prod.norm_def, max_le_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    inv_mul_le_one₀ hr, Real.norm_eq_abs, abs_div, abs_of_pos h2, div_le_one h2, abs_le]
  refine and_congr_right fun _ => ⟨fun h => by linarith [h.1], fun h => ?_⟩
  exact ⟨by linarith, by linarith [z.2.2.2]⟩

theorem norm_coningBoxCoord_lt_iff {r a : ℝ} (hr : 0 < r) (ha : a < 1) (z : E × I) :
    ‖coningBoxCoord r a z‖ < 1 ↔ ‖z.1‖ < r ∧ a < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 := by
  have h2 : (0 : ℝ) < (1 - a) / 2 := by linarith
  rw [coningBoxCoord, Prod.norm_def, max_lt_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    inv_mul_lt_one₀ hr, Real.norm_eq_abs, abs_div, abs_of_pos h2, div_lt_one h2, abs_lt]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩

omit [NormedSpace ℝ E] in
theorem norm_unitSphere (s : sphere (0 : E × ℝ) 1) : ‖(s : E × ℝ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp s.2

structure ConingData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ψ : {x : E | x ≠ 0} × I ≃ₜ {x : E | x ≠ 0} × I
  r : ℝ
  a : ℝ
  b : ℝ
  r_pos : 0 < r
  a_pos : 0 < a
  a_lt_b : a < b
  b_lt_one : b < 1
  bottom : ∀ z, z.2 = 0 → ψ z = z
  fixed : ∀ z, ‖(z.1 : E)‖ < 2 * r → (z.2 : ℝ) < b → ψ z = z
  top : ∀ z, (ψ z).2 = 1 ↔ z.2 = 1

namespace ConingData

variable (d : ConingData E)

def F : E × I → E × I := puncturedExtension d.ψ

def G : E × I → E × I := puncturedExtension d.ψ.symm

def M (p : E × I) : ℝ := ‖coningBoxCoord d.r d.a (d.G p)‖

def ball : Set (E × I) := {p | d.M p ≤ 1}

def face : Set d.ball := {p | d.M p.1 = 1}

theorem a_lt_one : d.a < 1 := d.a_lt_b.trans d.b_lt_one

theorem r_lt_two_mul : d.r < 2 * d.r := by linarith [d.r_pos]

theorem two_mul_r_pos : 0 < 2 * d.r := by linarith [d.r_pos]

theorem G_F (z : E × I) : d.G (d.F z) = z := puncturedExtension_leftInverse d.ψ z

theorem F_G (p : E × I) : d.F (d.G p) = p := puncturedExtension_rightInverse d.ψ p

theorem symm_bottom (z : {x : E | x ≠ 0} × I) (hz : z.2 = 0) : d.ψ.symm z = z :=
  d.ψ.symm_apply_eq.mpr (d.bottom z hz).symm

theorem symm_fixed (z : {x : E | x ≠ 0} × I) (h1 : ‖(z.1 : E)‖ < 2 * d.r)
    (h2 : (z.2 : ℝ) < d.b) : d.ψ.symm z = z :=
  d.ψ.symm_apply_eq.mpr (d.fixed z h1 h2).symm

theorem symm_top (z : {x : E | x ≠ 0} × I) : (d.ψ.symm z).2 = 1 ↔ z.2 = 1 := by
  have h := d.top (d.ψ.symm z)
  rw [d.ψ.apply_symm_apply] at h
  exact h.symm

theorem F_fix (z : E × I) (h1 : ‖z.1‖ < 2 * d.r) (h2 : (z.2 : ℝ) < d.b) : d.F z = z :=
  puncturedExtension_fix d.ψ d.fixed z h1 h2

theorem G_fix (z : E × I) (h1 : ‖z.1‖ < 2 * d.r) (h2 : (z.2 : ℝ) < d.b) : d.G z = z :=
  puncturedExtension_fix d.ψ.symm d.symm_fixed z h1 h2

theorem G_top (z : E × I) : (d.G z).2 = 1 ↔ z.2 = 1 :=
  puncturedExtension_top d.ψ.symm d.symm_top z

theorem F_continuousAt (z : E × I) (hz : z.1 ≠ 0 ∨ (z.2 : ℝ) < d.b) : ContinuousAt d.F z :=
  continuousAt_puncturedExtension d.ψ d.ψ.continuous d.two_mul_r_pos d.fixed z hz

theorem G_continuousAt (z : E × I) (hz : z.1 ≠ 0 ∨ (z.2 : ℝ) < d.b) : ContinuousAt d.G z :=
  continuousAt_puncturedExtension d.ψ.symm d.ψ.symm.continuous d.two_mul_r_pos d.symm_fixed z hz

theorem F_topContinuous [ProperSpace E] : Continuous fun x : E => d.F (x, 1) :=
  continuous_puncturedExtension_top d.ψ d.bottom d.top

theorem G_topContinuous [ProperSpace E] : Continuous fun x : E => d.G (x, 1) :=
  continuous_puncturedExtension_top d.ψ.symm d.symm_bottom d.symm_top

theorem M_F (w : E × ℝ) (hw : ‖w‖ ≤ 1) : d.M (d.F (coningBoxPoint d.r d.a w)) = ‖w‖ := by
  rw [M, d.G_F, coningBoxCoord_coningBoxPoint d.r_pos d.a_pos.le d.a_lt_one hw]

theorem F_M (p : E × I) :
    d.F (coningBoxPoint d.r d.a (coningBoxCoord d.r d.a (d.G p))) = p := by
  rw [coningBoxPoint_coningBoxCoord d.r_pos d.a_lt_one, d.F_G]

theorem M_le_iff (p : E × I) : d.M p ≤ 1 ↔ ‖(d.G p).1‖ ≤ d.r ∧ d.a ≤ ((d.G p).2 : ℝ) :=
  norm_coningBoxCoord_le_iff d.r_pos d.a_lt_one (d.G p)

theorem M_lt_iff (p : E × I) : d.M p < 1 ↔
    ‖(d.G p).1‖ < d.r ∧ d.a < ((d.G p).2 : ℝ) ∧ ((d.G p).2 : ℝ) < 1 :=
  norm_coningBoxCoord_lt_iff d.r_pos d.a_lt_one (d.G p)

theorem isOpen_M_lt [ProperSpace E] : IsOpen {p | d.M p < 1} := by
  have hcl : IsClosed (d.G ⁻¹' ({z : E × I | d.r ≤ ‖z.1‖} ∪ {z | (z.2 : ℝ) ≤ d.a})) :=
    isClosed_preimage_puncturedExtension d.ψ d.r_pos d.a_lt_b d.bottom d.fixed
      ((isClosed_le continuous_const continuous_fst.norm).union
        (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const))
      fun z hz => hz
  have hclt : IsClosed {p : E × I | p.2 = 1 ∧ 1 ≤ d.M p} := by
    have he : {p : E × I | p.2 = 1 ∧ 1 ≤ d.M p} =
        {p | p.2 = 1} ∩ {p | 1 ≤ ‖coningBoxCoord d.r d.a (d.G (p.1, 1))‖} := by
      ext p
      refine and_congr_right fun hp => ?_
      change 1 ≤ ‖coningBoxCoord d.r d.a (d.G p)‖ ↔
        1 ≤ ‖coningBoxCoord d.r d.a (d.G (p.1, 1))‖
      rw [show (p.1, (1 : I)) = p from Prod.ext rfl hp.symm]
    rw [he]
    exact (isClosed_eq continuous_snd continuous_const).inter
      (isClosed_le continuous_const
        ((continuous_coningBoxCoord d.r d.a).comp (d.G_topContinuous.comp continuous_fst)).norm)
  have he : {p | d.M p < 1} = (d.G ⁻¹' ({z : E × I | d.r ≤ ‖z.1‖} ∪ {z | (z.2 : ℝ) ≤ d.a}) ∪
      {p : E × I | p.2 = 1 ∧ 1 ≤ d.M p})ᶜ := by
    ext p
    have h1 := d.M_lt_iff p
    constructor
    · intro hp
      obtain ⟨h2, h3, -⟩ := h1.mp hp
      rintro ((h | h) | ⟨-, h'⟩)
      · exact absurd h2 (not_lt.mpr h)
      · exact absurd h3 (not_lt.mpr h)
      · exact absurd hp (not_lt.mpr h')
    · intro hp
      by_contra hc
      have h2 : 1 ≤ d.M p := not_lt.mp hc
      refine hp (Or.inl ?_)
      by_contra h3
      simp only [mem_preimage, mem_union, mem_ofPred_eq, not_or, not_le] at h3
      rcases lt_or_eq_of_le (show ((d.G p).2 : ℝ) ≤ 1 from (d.G p).2.2.2) with h4 | h4
      · exact hc (h1.mpr ⟨h3.1, h3.2, h4⟩)
      · exact hp (Or.inr ⟨(d.G_top p).mp (Subtype.ext h4), h2⟩)
  rw [he]
  exact (hcl.union hclt).isOpen_compl

theorem isClosed_ball : IsClosed d.ball := by
  refine isOpen_compl_iff.mp ?_
  have hW1 : IsOpen ({p : E × I | p.1 ≠ 0} ∩ (fun p => ‖(d.G p).1‖) ⁻¹' Ioi d.r) := by
    refine ContinuousOn.isOpen_inter_preimage (fun p hp => ?_)
      (isOpen_ne_fun continuous_fst continuous_const) isOpen_Ioi
    exact ((d.G_continuousAt p (Or.inl hp)).fst.norm).continuousWithinAt
  have hW2 : IsOpen {p : E × I | ‖p.1‖ < 2 * d.r ∧ (p.2 : ℝ) < d.a} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have he : d.ballᶜ = ({p : E × I | p.1 ≠ 0} ∩ (fun p => ‖(d.G p).1‖) ⁻¹' Ioi d.r) ∪
      {p : E × I | ‖p.1‖ < 2 * d.r ∧ (p.2 : ℝ) < d.a} := by
    ext p
    have h1 := d.M_le_iff p
    constructor
    · intro hp
      by_cases h2 : d.r < ‖(d.G p).1‖
      · refine Or.inl ⟨fun h3 => ?_, h2⟩
        have h4 : (d.G p).1 = 0 := (puncturedExtension_fst_eq_zero d.ψ.symm p).mpr h3
        rw [h4, norm_zero] at h2
        exact h2.not_gt d.r_pos
      · have h3 : ((d.G p).2 : ℝ) < d.a := not_le.mp fun h => hp (h1.mpr ⟨not_lt.mp h2, h⟩)
        have h4 : d.G p = p :=
          (d.F_fix _ ((not_lt.mp h2).trans_lt d.r_lt_two_mul)
            (h3.trans d.a_lt_b)).symm.trans (d.F_G p)
        rw [h4] at h2 h3
        exact Or.inr ⟨(not_lt.mp h2).trans_lt d.r_lt_two_mul, h3⟩
    · rintro (⟨-, h2⟩ | ⟨h2, h3⟩) hp
      · exact absurd (h1.mp hp).1 (not_le.mpr h2)
      · have h4 := (h1.mp hp).2
        rw [d.G_fix p h2 (h3.trans d.a_lt_b)] at h4
        exact absurd h4 (not_le.mpr h3)
  rw [he]
  exact hW1.union hW2

theorem isBounded_ball [ProperSpace E] : IsBounded d.ball := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_puncturedExtension_norm_lt d.ψ d.bottom one_pos
  set K : Set ({x : E | x ≠ 0} × I) :=
    (Subtype.val ⁻¹' (closedBall (0 : E) d.r ∩ {x | δ ≤ ‖x‖})) ×ˢ univ with hK
  have hKc : IsCompact K := by
    refine IsCompact.prod (IsInducing.subtypeVal.isCompact_preimage'
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)) ?_)
      isCompact_univ
    rw [Subtype.range_coe]
    exact fun x hx => norm_pos_iff.mp (hδ.trans_le hx.2)
  obtain ⟨C, hC⟩ := (hKc.image d.ψ.continuous).exists_bound_of_continuousOn
    (f := fun w => (w.1 : E)) (continuous_subtype_val.comp continuous_fst).continuousOn
  refine (IsBounded.prod (isBounded_closedBall (x := (0 : E)) (r := max C 1))
    (isCompact_univ (X := I)).isBounded).subset fun p hp => ⟨?_, mem_univ _⟩
  have h1 := (d.M_le_iff p).mp hp
  rw [mem_closedBall_zero_iff, ← d.F_G p]
  by_cases h2 : (d.G p).1 = 0
  · rw [F, puncturedExtension_of_eq d.ψ _ h2, h2, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rw [F, puncturedExtension_of_ne d.ψ _ h2]
  by_cases h3 : ‖(d.G p).1‖ < δ
  · exact (hsmall _ h3).le.trans (le_max_right _ _)
  · have h4 : ((⟨(d.G p).1, h2⟩, (d.G p).2) : {x : E | x ≠ 0} × I) ∈ K :=
      ⟨⟨mem_closedBall_zero_iff.mpr h1.1, show δ ≤ ‖(d.G p).1‖ from not_lt.mp h3⟩, mem_univ _⟩
    exact (hC _ (mem_image_of_mem d.ψ h4)).trans (le_max_left _ _)

theorem isCompact_ball [ProperSpace E] : IsCompact d.ball :=
  isCompact_of_isClosed_isBounded d.isClosed_ball d.isBounded_ball

theorem isClosed_face [ProperSpace E] : IsClosed d.face := by
  have he : d.face = Subtype.val ⁻¹' {p | d.M p < 1}ᶜ := by
    ext p
    constructor
    · intro h1 h2
      exact (ne_of_lt h2) h1
    · intro h1
      exact le_antisymm p.2 (not_lt.mp h1)
  rw [he]
  exact d.isOpen_M_lt.isClosed_compl.preimage continuous_subtype_val

theorem continuous_sphere [ProperSpace E] :
    Continuous fun s : sphere (0 : E × ℝ) 1 => d.F (coningBoxPoint d.r d.a s) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  have hbc : ContinuousAt (fun s : sphere (0 : E × ℝ) 1 => coningBoxPoint d.r d.a (s : E × ℝ)) s :=
    ((continuous_coningBoxPoint d.r d.a).comp continuous_subtype_val).continuousAt
  by_cases h : (coningBoxPoint d.r d.a (s : E × ℝ)).1 ≠ 0 ∨
      ((coningBoxPoint d.r d.a (s : E × ℝ)).2 : ℝ) < d.b
  · exact (d.F_continuousAt _ h).comp
      (f := fun s : sphere (0 : E × ℝ) 1 => coningBoxPoint d.r d.a (s : E × ℝ)) hbc
  rw [not_or, not_not, not_lt] at h
  have hs1 : (s : E × ℝ).1 = 0 := (smul_eq_zero.mp h.1).resolve_left d.r_pos.ne'
  have hs2 : (s : E × ℝ).2 = 1 := by
    have h1 := norm_unitSphere s
    rw [Prod.norm_def, hs1, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs] at h1
    rcases abs_cases (s : E × ℝ).2 with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [← h2, h1]
    · have h3 : (s : E × ℝ).2 = -1 := by linarith
      have h4 := h.2
      rw [coningBoxPoint_time d.a_pos.le d.a_lt_one (by rw [h3, norm_neg, norm_one]), h3] at h4
      linarith [d.a_lt_b]
  have hev : (fun t : sphere (0 : E × ℝ) 1 => d.F (coningBoxPoint d.r d.a (t : E × ℝ))) =ᶠ[𝓝 s]
      fun t => d.F (d.r • (t : E × ℝ).1, 1) := by
    have hW : IsOpen {t : sphere (0 : E × ℝ) 1 | ‖(t : E × ℝ).1‖ < 1 ∧ 0 < (t : E × ℝ).2} :=
      (isOpen_lt (continuous_fst.comp continuous_subtype_val).norm continuous_const).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
    refine Filter.eventually_of_mem (hW.mem_nhds ⟨by rw [hs1, norm_zero]; exact one_pos,
      by rw [hs2]; exact one_pos⟩) fun t ht => ?_
    have h1 := norm_unitSphere t
    rw [Prod.norm_def] at h1
    have h2 : ‖(t : E × ℝ).2‖ = 1 := by
      rcases max_choice ‖(t : E × ℝ).1‖ ‖(t : E × ℝ).2‖ with h3 | h3
      · rw [h3] at h1
        exact absurd h1 ht.1.ne
      · rwa [h3] at h1
    rw [Real.norm_of_nonneg ht.2.le] at h2
    refine congrArg d.F (Prod.ext rfl (Subtype.ext ?_))
    rw [coningBoxPoint_time d.a_pos.le d.a_lt_one (by rw [h2, norm_one]), h2]
    change (d.a + 1) / 2 + (1 - d.a) / 2 * 1 = 1
    ring
  exact ((d.F_topContinuous.comp ((continuous_fst.comp continuous_subtype_val).const_smul
    d.r)).continuousAt (x := s)).congr hev.symm

theorem exists_sphereHomeomorph [FiniteDimensional ℝ E] :
    ∃ eS : sphere (0 : E × ℝ) 1 ≃ₜ d.face,
      ∀ s, (eS s).1.1 = d.F (coningBoxPoint d.r d.a s) := by
  have hσM : ∀ s : sphere (0 : E × ℝ) 1, d.M (d.F (coningBoxPoint d.r d.a s)) = 1 := fun s =>
    (d.M_F _ (norm_unitSphere s).le).trans (norm_unitSphere s)
  let f : sphere (0 : E × ℝ) 1 → d.face := fun s =>
    ⟨⟨d.F (coningBoxPoint d.r d.a s), (hσM s).le⟩, hσM s⟩
  have hf : Continuous f := (d.continuous_sphere.subtype_mk _).subtype_mk _
  have hfb : Bijective f := by
    constructor
    · intro s t h
      have h1 : d.F (coningBoxPoint d.r d.a s) = d.F (coningBoxPoint d.r d.a t) :=
        congrArg (fun q : d.face => q.1.1) h
      have h2 := congrArg (fun p => coningBoxCoord d.r d.a (d.G p)) h1
      simp only [d.G_F] at h2
      rw [coningBoxCoord_coningBoxPoint d.r_pos d.a_pos.le d.a_lt_one (norm_unitSphere s).le,
        coningBoxCoord_coningBoxPoint d.r_pos d.a_pos.le d.a_lt_one (norm_unitSphere t).le] at h2
      exact Subtype.ext h2
    · intro p
      refine ⟨⟨coningBoxCoord d.r d.a (d.G p.1.1), mem_sphere_zero_iff_norm.mpr p.2⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (d.F_M p.1.1))
  have : CompactSpace (sphere (0 : E × ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace d.ball := isCompact_iff_compactSpace.mp d.isCompact_ball
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hf, fun _ => rfl⟩

end ConingData

end Novikov
