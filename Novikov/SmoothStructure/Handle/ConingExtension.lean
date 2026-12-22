module

public import Novikov.StableHomeomorphism.Schoenflies

@[expose] public section

noncomputable section

open Set Function Topology Metric Bornology unitInterval

namespace Novikov

variable {E : Type*} [NormedAddCommGroup E]

open scoped Classical in
def puncturedExtension (ψ : {x : E | x ≠ 0} × I → {x : E | x ≠ 0} × I) (z : E × I) : E × I :=
  if h : z.1 ≠ 0 then (((ψ (⟨z.1, h⟩, z.2)).1 : E), (ψ (⟨z.1, h⟩, z.2)).2) else z

theorem puncturedExtension_of_ne (ψ : {x : E | x ≠ 0} × I → {x : E | x ≠ 0} × I) (z : E × I)
    (h : z.1 ≠ 0) : puncturedExtension ψ z =
      (((ψ (⟨z.1, h⟩, z.2)).1 : E), (ψ (⟨z.1, h⟩, z.2)).2) := by
  classical exact dite_eq_left h

theorem puncturedExtension_of_eq (ψ : {x : E | x ≠ 0} × I → {x : E | x ≠ 0} × I) (z : E × I)
    (h : z.1 = 0) : puncturedExtension ψ z = z := by
  classical exact dite_eq_right (not_not_intro h)

theorem puncturedExtension_val (ψ : {x : E | x ≠ 0} × I → {x : E | x ≠ 0} × I)
    (p : {x : E | x ≠ 0} × I) :
    puncturedExtension ψ ((p.1 : E), p.2) = (((ψ p).1 : E), (ψ p).2) :=
  puncturedExtension_of_ne ψ _ (show (p.1 : E) ≠ 0 from p.1.2)

theorem puncturedExtension_fst_eq_zero (ψ : {x : E | x ≠ 0} × I → {x : E | x ≠ 0} × I)
    (z : E × I) : (puncturedExtension ψ z).1 = 0 ↔ z.1 = 0 := by
  by_cases h : z.1 = 0
  · rw [puncturedExtension_of_eq ψ z h]
  · rw [puncturedExtension_of_ne ψ z h]
    exact iff_of_false (ψ (⟨z.1, h⟩, z.2)).1.2 h

theorem puncturedExtension_leftInverse (ψ : {x : E | x ≠ 0} × I ≃ₜ {x : E | x ≠ 0} × I) :
    LeftInverse (puncturedExtension ψ.symm) (puncturedExtension ψ) := by
  intro z
  by_cases h : z.1 = 0
  · rw [puncturedExtension_of_eq ψ z h, puncturedExtension_of_eq ψ.symm z h]
  · rw [puncturedExtension_of_ne ψ z h,
      puncturedExtension_val ψ.symm (ψ (⟨z.1, h⟩, z.2)), ψ.symm_apply_apply]

theorem puncturedExtension_rightInverse (ψ : {x : E | x ≠ 0} × I ≃ₜ {x : E | x ≠ 0} × I) :
    RightInverse (puncturedExtension ψ.symm) (puncturedExtension ψ) :=
  puncturedExtension_leftInverse ψ.symm

theorem puncturedExtension_top (ψ : {x : E | x ≠ 0} × I → {x : E | x ≠ 0} × I)
    (htop : ∀ z, (ψ z).2 = 1 ↔ z.2 = 1) (z : E × I) :
    (puncturedExtension ψ z).2 = 1 ↔ z.2 = 1 := by
  by_cases h : z.1 = 0
  · rw [puncturedExtension_of_eq ψ z h]
  · rw [puncturedExtension_of_ne ψ z h]
    exact htop _

theorem puncturedExtension_bottom (ψ : {x : E | x ≠ 0} × I ≃ₜ {x : E | x ≠ 0} × I)
    (h0 : ∀ z, z.2 = 0 → ψ z = z) (z : E × I) (hz : (puncturedExtension ψ z).2 = 0) :
    z.2 = 0 := by
  by_cases h : z.1 = 0
  · rwa [puncturedExtension_of_eq ψ z h] at hz
  · rw [puncturedExtension_of_ne ψ z h] at hz
    have h1 := ψ.injective (h0 (ψ (⟨z.1, h⟩, z.2)) hz)
    exact (congrArg Prod.snd h1).symm.trans hz

theorem puncturedExtension_fix (ψ : {x : E | x ≠ 0} × I → {x : E | x ≠ 0} × I) {R b : ℝ}
    (hfix : ∀ z, ‖(z.1 : E)‖ < R → (z.2 : ℝ) < b → ψ z = z) (z : E × I) (h1 : ‖z.1‖ < R)
    (h2 : (z.2 : ℝ) < b) : puncturedExtension ψ z = z := by
  by_cases h : z.1 = 0
  · exact puncturedExtension_of_eq ψ z h
  · rw [puncturedExtension_of_ne ψ z h, hfix _ h1 h2]

theorem continuousAt_puncturedExtension (ψ : {x : E | x ≠ 0} × I → {x : E | x ≠ 0} × I)
    (hψ : Continuous ψ) {R b : ℝ} (hR : 0 < R)
    (hfix : ∀ z, ‖(z.1 : E)‖ < R → (z.2 : ℝ) < b → ψ z = z) (z : E × I)
    (hz : z.1 ≠ 0 ∨ (z.2 : ℝ) < b) : ContinuousAt (puncturedExtension ψ) z := by
  by_cases h : z.1 = 0
  · have h2 : (z.2 : ℝ) < b := hz.resolve_left (not_not_intro h)
    have hW : IsOpen {w : E × I | ‖w.1‖ < R ∧ (w.2 : ℝ) < b} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    refine continuousAt_id.congr (Filter.eventuallyEq_of_mem (hW.mem_nhds
      ⟨by rwa [h, norm_zero], h2⟩) fun w hw => ?_)
    exact (puncturedExtension_fix ψ hfix w hw.1 hw.2).symm
  · have hW : IsOpen {w : E × I | w.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
    have hc : ContinuousOn (puncturedExtension ψ) {w : E × I | w.1 ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun w : {w : E × I | w.1 ≠ 0} =>
          ψ (⟨w.1.1, w.2⟩, w.1.2) :=
        hψ.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))
      refine ((continuous_subtype_val.comp (continuous_fst.comp h1)).prodMk
        (continuous_snd.comp h1)).congr fun w => ?_
      exact (puncturedExtension_of_ne ψ w.1 w.2).symm
    exact hc.continuousAt (hW.mem_nhds h)

theorem exists_puncturedExtension_norm_lt [ProperSpace E]
    (ψ : {x : E | x ≠ 0} × I ≃ₜ {x : E | x ≠ 0} × I) (h0 : ∀ z, z.2 = 0 → ψ z = z) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : {x : E | x ≠ 0} × I, ‖(z.1 : E)‖ < δ → ‖((ψ z).1 : E)‖ < ε := by
  set K : Set ({x : E | x ≠ 0} × I) := (Subtype.val ⁻¹' sphere (0 : E) ε) ×ˢ univ with hK
  have hKc : IsCompact K := by
    refine IsCompact.prod (IsInducing.subtypeVal.isCompact_preimage' (isCompact_sphere _ _) ?_)
      isCompact_univ
    rw [Subtype.range_coe]
    intro x hx
    exact norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hx).symm ▸ hε)
  have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ ψ.symm '' K, δ ≤ ‖(w.1 : E)‖ := by
    rcases (ψ.symm '' K).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun w hw => absurd (h ▸ hw) (notMem_empty w)⟩
    · obtain ⟨w, -, hw⟩ := (hKc.image ψ.symm.continuous).exists_isMinOn h
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
      exact ⟨‖(w.1 : E)‖, norm_pos_iff.mpr w.1.2, hw⟩
  obtain ⟨δ, hδ, hmin⟩ := hmin
  refine ⟨min δ ε, lt_min hδ hε, fun z hz => ?_⟩
  by_contra hc
  have hcont : Continuous fun t : I => ‖((ψ (z.1, t)).1 : E)‖ :=
    continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp
      (ψ.continuous.comp (continuous_const.prodMk continuous_id))))
  have hbot : ‖((ψ (z.1, 0)).1 : E)‖ ≤ ε := by
    rw [h0 (z.1, 0) rfl]
    exact (hz.trans_le (min_le_right _ _)).le
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) z.2 hcont ⟨hbot, not_lt.mp hc⟩
  have hmem : (z.1, t) ∈ ψ.symm '' K :=
    ⟨ψ (z.1, t), ⟨mem_sphere_zero_iff_norm.mpr ht, mem_univ _⟩, ψ.symm_apply_apply _⟩
  exact ((hmin _ hmem).trans_lt (hz.trans_le (min_le_left _ _))).false

theorem continuous_puncturedExtension_top [ProperSpace E]
    (ψ : {x : E | x ≠ 0} × I ≃ₜ {x : E | x ≠ 0} × I) (h0 : ∀ z, z.2 = 0 → ψ z = z)
    (htop : ∀ z, (ψ z).2 = 1 ↔ z.2 = 1) :
    Continuous fun x : E => puncturedExtension ψ (x, 1) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · have h1 : ∀ y : E, (puncturedExtension ψ (y, 1)).2 = 1 := fun y =>
      (puncturedExtension_top ψ htop (y, 1)).mpr rfl
    have h2 : puncturedExtension ψ (x, 1) = (0, 1) := by
      rw [puncturedExtension_of_eq ψ (x, 1) hx, hx]
    have h3 : Filter.Tendsto (fun y : E => (puncturedExtension ψ (y, 1)).1) (𝓝 x) (𝓝 0) := by
      refine Metric.tendsto_nhds_nhds.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, h⟩ := exists_puncturedExtension_norm_lt ψ h0 hε
      refine ⟨δ, hδ, fun y hy => ?_⟩
      rw [hx, dist_zero_right] at hy
      rw [dist_zero_right]
      by_cases hy0 : y = 0
      · rw [puncturedExtension_of_eq ψ (y, 1) hy0]
        simpa only [hy0, norm_zero] using hε
      · rw [puncturedExtension_of_ne ψ (y, 1) hy0]
        exact h _ hy
    change Filter.Tendsto _ (𝓝 x) (𝓝 (puncturedExtension ψ (x, 1)))
    rw [h2]
    refine h3.prodMk_nhds (tendsto_const_nhds.congr fun y => (h1 y).symm)
  · have hfix : ∀ z : {x : E | x ≠ 0} × I, ‖(z.1 : E)‖ < 1 → (z.2 : ℝ) < 0 → ψ z = z :=
      fun z _ h => absurd h (not_lt.mpr z.2.2.1)
    have hc := continuousAt_puncturedExtension ψ ψ.continuous one_pos hfix (x, 1) (Or.inl hx)
    exact hc.comp (f := fun y : E => (y, (1 : I))) (continuousAt_id.prodMk continuousAt_const)

theorem isClosed_preimage_puncturedExtension [ProperSpace E]
    (ψ : {x : E | x ≠ 0} × I ≃ₜ {x : E | x ≠ 0} × I) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    (h0 : ∀ z, z.2 = 0 → ψ z = z)
    (hfix : ∀ z, ‖(z.1 : E)‖ < 2 * r → (z.2 : ℝ) < b → ψ z = z) {C : Set (E × I)}
    (hC : IsClosed C) (hCs : ∀ z ∈ C, r ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ a) :
    IsClosed (puncturedExtension ψ.symm ⁻¹' C) := by
  have hfix' : ∀ z, ‖(z.1 : E)‖ < 2 * r → (z.2 : ℝ) < b → ψ.symm z = z := fun z h1 h2 =>
    ψ.symm_apply_eq.mpr (hfix z h1 h2).symm
  have hr2 : r < 2 * r := by linarith
  obtain ⟨ε, hε, hsmall⟩ := exists_puncturedExtension_norm_lt ψ.symm
    (fun z hz => ψ.symm_apply_eq.mpr (h0 z hz).symm) hr
  have hfar : ∀ p : E × I, r ≤ ‖(puncturedExtension ψ.symm p).1‖ → ε ≤ ‖p.1‖ := by
    intro p hp
    by_contra hc
    by_cases hp0 : p.1 = 0
    · rw [puncturedExtension_of_eq ψ.symm p hp0, hp0, norm_zero] at hp
      exact hp.not_gt hr
    · rw [puncturedExtension_of_ne ψ.symm p hp0] at hp
      exact hp.not_gt (hsmall _ (not_le.mp hc))
  have he : puncturedExtension ψ.symm ⁻¹' C =
      ({p | ε ≤ ‖p.1‖} ∩ puncturedExtension ψ.symm ⁻¹' (C ∩ {z | r ≤ ‖z.1‖})) ∪
        (C ∩ {z | ‖z.1‖ ≤ r ∧ (z.2 : ℝ) ≤ a}) := by
    ext p
    constructor
    · intro hp
      by_cases h : r ≤ ‖(puncturedExtension ψ.symm p).1‖
      · exact Or.inl ⟨hfar p h, hp, h⟩
      · have h1 : ‖(puncturedExtension ψ.symm p).1‖ ≤ r := (not_le.mp h).le
        have h2 : ((puncturedExtension ψ.symm p).2 : ℝ) ≤ a := (hCs _ hp).resolve_left h
        have h3 : puncturedExtension ψ.symm p = p :=
          (puncturedExtension_fix ψ hfix _ (h1.trans_lt hr2) (h2.trans_lt hab)).symm.trans
            (puncturedExtension_rightInverse ψ p)
        rw [h3] at h1 h2
        exact Or.inr ⟨h3 ▸ (show puncturedExtension ψ.symm p ∈ C from hp), h1, h2⟩
    · rintro (⟨-, hp, -⟩ | ⟨hp, h1, h2⟩)
      · exact hp
      · change puncturedExtension ψ.symm p ∈ C
        rwa [puncturedExtension_fix ψ.symm hfix' p (h1.trans_lt hr2) (h2.trans_lt hab)]
  rw [he]
  refine IsClosed.union ?_ (hC.inter ((isClosed_le continuous_fst.norm continuous_const).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)))
  refine ContinuousOn.preimage_isClosed_of_isClosed (fun p hp => ?_)
    (isClosed_le continuous_const continuous_fst.norm)
    (hC.inter (isClosed_le continuous_const continuous_fst.norm))
  have hp0 : p.1 ≠ 0 := norm_pos_iff.mp (hε.trans_le hp)
  exact (continuousAt_puncturedExtension ψ.symm ψ.symm.continuous (by linarith) hfix' p
    (Or.inl hp0)).continuousWithinAt

end Novikov
