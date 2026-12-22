module

public import Novikov.Transversality.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set Function Topology Filter

namespace Novikov.Transversality

variable {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M] {n : ℕ}

theorem pinching {L E Z D : Set M} (hE : IsOpen E) (hZ : IsClosed Z) (hZE : Z ⊆ E)
    (hD : IsClosed D) (hDL : D ⊆ L) (r : M → M) (g : M → Fin n → ℝ) (hr : ContinuousOn r E)
    (hg : ContinuousOn g E) (hrm : MapsTo r E L) (hre : ∀ x ∈ L, r x = x) (hLE : L ⊆ E)
    (hg0 : ∀ x ∈ L, g x = 0)
    (hemb : IsOpenEmbedding (fun z : E => ((⟨r z, hrm z.2⟩ : L), g z)))
    (ζ : L → ℝ) (hζc : Continuous ζ) (hζ0 : ∀ x, 0 ≤ ζ x) (hζD : ∀ x : L, x.1 ∈ D → 0 < ζ x)
    (hζZ : ∀ x : L, ∀ y : Fin n → ℝ, ‖y‖ < ζ x → ∃ z ∈ Z, r z = x ∧ g z = y) :
    ∃ P : C(unitInterval × M, M),
      (∀ z, P (0, z) = z) ∧
      (∀ t, ∀ z ∈ L, P (t, z) = z) ∧
      (∀ t z, P (t, z) ≠ z → z ∈ Z) ∧
      (∀ t, ∀ z ∈ E, P (t, z) ∈ E ∧ r (P (t, z)) = r z ∧
        ∃ c ∈ Icc (0 : ℝ) 1, g (P (t, z)) = c • g z) ∧
      (∀ t, ∀ z ∈ E, P (t, z) ≠ z → ∃ h : r z ∈ L, ‖g z‖ < ζ ⟨r z, h⟩) ∧
      ∃ N : Set M, IsOpen N ∧ D ⊆ N ∧ N ⊆ E ∧ ∀ z ∈ N, P (1, z) = r z := by
  classical
  have : TopologicalSpace.MetrizableSpace L := IsEmbedding.subtypeVal.metrizableSpace
  let := TopologicalSpace.metrizableSpaceMetric L
  have hZζ : IsClosed (ζ ⁻¹' {0}) := isClosed_singleton.preimage hζc
  have hDL' : IsClosed (Subtype.val ⁻¹' D : Set L) := hD.preimage continuous_subtype_val
  have hdisj : (Subtype.val ⁻¹' D : Set L) ⊆ (ζ ⁻¹' {0})ᶜ := fun x hx h =>
    (hζD x hx).ne' h
  obtain ⟨A, hA, hDA, hAζ⟩ := normal_exists_closure_subset hDL' hZζ.isOpen_compl hdisj
  obtain ⟨B, hB, hDB, hBA⟩ := normal_exists_closure_subset hDL' hA hDA
  obtain ⟨η, hη0, hη1, hηI⟩ := exists_continuous_zero_one_of_isClosed
    (s := Aᶜ) (t := closure B) hA.isClosed_compl isClosed_closure
    (disjoint_compl_left_iff_subset.mpr hBA)
  let ramp (a : ℝ) : ℝ := max 0 (min 1 (3 * a - 1))
  have hramp : Continuous ramp := by
    dsimp only [ramp]
    fun_prop
  have hr0 (a : ℝ) : 0 ≤ ramp a := le_max_left _ _
  have hr1 (a : ℝ) : ramp a ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hr_le (a : ℝ) (ha : a ≤ 1 / 3) : ramp a = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hr_ge (a : ℝ) (ha : 2 / 3 ≤ a) : ramp a = 1 := by
    have h : min 1 (3 * a - 1) = 1 := min_eq_left (by linarith)
    change max 0 (min 1 (3 * a - 1)) = 1
    rw [h, max_eq_right zero_le_one]
  let c (t : unitInterval) (x : L) (y : Fin n → ℝ) : ℝ :=
    1 - (t : ℝ) * η x * (1 - ramp (‖y‖ / ζ x))
  have hc (t : unitInterval) (x : L) (y : Fin n → ℝ) : c t x y ∈ Icc (0 : ℝ) 1 := by
    have h₁ : 0 ≤ (t : ℝ) * η x := mul_nonneg t.2.1 (hηI x).1
    have h₂ : (t : ℝ) * η x ≤ 1 :=
      (mul_le_mul t.2.2 (hηI x).2 (hηI x).1 zero_le_one).trans (one_mul 1).le
    have h₃ : 0 ≤ 1 - ramp (‖y‖ / ζ x) := sub_nonneg.mpr (hr1 _)
    have h₄ : 1 - ramp (‖y‖ / ζ x) ≤ 1 := sub_le_self _ (hr0 _)
    have h₅ := mul_nonneg h₁ h₃
    have h₆ : (t : ℝ) * η x * (1 - ramp (‖y‖ / ζ x)) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h₂ h₄ h₃ zero_le_one
        _ = 1 := one_mul 1
    constructor <;> dsimp only [c] <;> linarith
  have hc1 (t : unitInterval) (x : L) (y : Fin n → ℝ) (h : ζ x ≤ ‖y‖) (hη : η x ≠ 0) :
      c t x y = 1 := by
    have hx : x ∈ A := by
      by_contra hx
      exact hη (hη0 hx)
    have hζx : 0 < ζ x := lt_of_le_of_ne (hζ0 x) (Ne.symm (hAζ (subset_closure hx)))
    have h₁ : ramp (‖y‖ / ζ x) = 1 := hr_ge _ (by
      have : 1 ≤ ‖y‖ / ζ x := (one_le_div hζx).mpr h
      linarith)
    change 1 - (t : ℝ) * η x * (1 - ramp (‖y‖ / ζ x)) = 1
    rw [h₁, sub_self, mul_zero, sub_zero]
  have hmove (t : unitInterval) (x : L) (y : Fin n → ℝ) (h : c t x y • y ≠ y) : ‖y‖ < ζ x := by
    by_contra hy
    apply h
    by_cases hη : η x = 0
    · have : c t x y = 1 := by
        change 1 - (t : ℝ) * η x * (1 - ramp (‖y‖ / ζ x)) = 1
        rw [hη, mul_zero, zero_mul, sub_zero]
      rw [this, one_smul]
    · rw [hc1 t x y (not_lt.mp hy) hη, one_smul]
  have hcc : Continuous fun p : unitInterval × L × (Fin n → ℝ) => c p.1 p.2.1 p.2.2 := by
    have hη : Continuous fun p : unitInterval × L × (Fin n → ℝ) => η p.2.1 :=
      η.continuous.comp (continuous_fst.comp continuous_snd)
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : ζ p.2.1 = 0
    · have h : p.2.1 ∈ (closure A)ᶜ := fun h => hAζ h hp
      have h₁ : ∀ᶠ q : unitInterval × L × (Fin n → ℝ) in 𝓝 p, q.2.1 ∈ (closure A)ᶜ :=
        (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds h)
      refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [h₁] with q hq
      have h₂ : η q.2.1 = 0 := hη0 (fun hA => hq (subset_closure hA))
      change (1 : ℝ) = 1 - (q.1 : ℝ) * η q.2.1 * (1 - ramp (‖q.2.2‖ / ζ q.2.1))
      rw [h₂, mul_zero, zero_mul, sub_zero]
    · have hd : ContinuousAt
          (fun q : unitInterval × L × (Fin n → ℝ) => ‖q.2.2‖ / ζ q.2.1) p :=
        (continuous_snd.comp continuous_snd).norm.continuousAt.div
          (hζc.comp (continuous_fst.comp continuous_snd)).continuousAt hp
      exact continuousAt_const.sub (((continuous_subtype_val.comp continuous_fst).mul
        hη).continuousAt.mul (continuousAt_const.sub (hramp.continuousAt.comp hd)))
  let Φ : E → L × (Fin n → ℝ) := fun z => (⟨r z, hrm z.2⟩, g z)
  let Q (p : unitInterval × E) : L × (Fin n → ℝ) :=
    (⟨r p.2, hrm p.2.2⟩, c p.1 ⟨r p.2, hrm p.2.2⟩ (g p.2) • g p.2)
  have hfind (x : L) (y : Fin n → ℝ) (hy : ‖y‖ < ζ x) : ∃ w : E, w.1 ∈ Z ∧ Φ w = (x, y) := by
    obtain ⟨z, hz, hzr, hzg⟩ := hζZ x y hy
    exact ⟨⟨z, hZE hz⟩, hz, Prod.ext (Subtype.ext hzr) hzg⟩
  have hQ (p : unitInterval × E) : Q p ∈ range Φ := by
    by_cases h : c p.1 ⟨r p.2, hrm p.2.2⟩ (g p.2) • g p.2 = g p.2
    · exact ⟨p.2, Prod.ext rfl h.symm⟩
    have h₁ := hmove _ _ _ h
    have h₂ : ‖c p.1 ⟨r p.2, hrm p.2.2⟩ (g p.2) • g p.2‖ < ζ ⟨r p.2, hrm p.2.2⟩ := by
      refine lt_of_le_of_lt ?_ h₁
      rw [norm_smul, Real.norm_of_nonneg (hc _ _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc _ _ _).2
    obtain ⟨w, -, hw⟩ := hfind _ _ h₂
    exact ⟨w, hw⟩
  let h := hemb.isEmbedding.toHomeomorph
  let R (p : unitInterval × E) : E := h.symm ⟨Q p, hQ p⟩
  have hR (p : unitInterval × E) : Φ (R p) = Q p :=
    congrArg Subtype.val (h.apply_symm_apply ⟨Q p, hQ p⟩)
  have hrc : Continuous fun z : E => r z := continuousOn_iff_continuous_domRestrict.mp hr
  have hgc : Continuous fun z : E => g z := continuousOn_iff_continuous_domRestrict.mp hg
  have hRc : Continuous R := by
    refine h.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    have h₁ : Continuous fun p : unitInterval × E => (⟨r p.2, hrm p.2.2⟩ : L) :=
      (hrc.comp continuous_snd).subtype_mk _
    have h₂ : Continuous fun p : unitInterval × E => g p.2 := hgc.comp continuous_snd
    exact h₁.prodMk ((hcc.comp (continuous_fst.prodMk (h₁.prodMk h₂))).smul h₂)
  have hfixR (p : unitInterval × E)
      (hp : c p.1 ⟨r p.2, hrm p.2.2⟩ (g p.2) • g p.2 = g p.2) : R p = p.2 :=
    hemb.injective ((hR p).trans (Prod.ext rfl hp))
  have hmoved (p : unitInterval × E) (hp : R p ≠ p.2) :
      ‖g p.2‖ < ζ ⟨r p.2, hrm p.2.2⟩ := hmove _ _ _ fun h => hp (hfixR p h)
  have hinZ (p : unitInterval × E) (hp : R p ≠ p.2) : p.2.1 ∈ Z := by
    obtain ⟨w, hw, hwp⟩ := hfind _ _ (hmoved p hp)
    have : w = p.2 := hemb.injective (hwp.trans rfl)
    exact this ▸ hw
  let P (p : unitInterval × M) : M := if hp : p.2 ∈ E then R (p.1, ⟨p.2, hp⟩) else p.2
  have hPE (t : unitInterval) (z : M) (hz : z ∈ E) : P (t, z) = R (t, ⟨z, hz⟩) := dite_eq_left hz
  have hPZ (t : unitInterval) (z : M) (hz : P (t, z) ≠ z) : z ∈ Z := by
    by_cases hzE : z ∈ E
    · rw [hPE t z hzE] at hz
      exact hinZ (t, ⟨z, hzE⟩) fun h => hz (congrArg Subtype.val h)
    · exact (hz (dite_eq_right hzE)).elim
  have hPc : Continuous P := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ E
    · have hopen : IsOpen (Prod.snd ⁻¹' E : Set (unitInterval × M)) := hE.preimage continuous_snd
      have h₁ : ContinuousOn P (Prod.snd ⁻¹' E) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : (Prod.snd ⁻¹' E : Set (unitInterval × M)).domRestrict P =
            fun q => (R (q.1.1, ⟨q.1.2, q.2⟩)).1 := funext fun q => hPE q.1.1 q.1.2 q.2
        rw [e]
        exact continuous_subtype_val.comp (hRc.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
      exact h₁.continuousAt (hopen.mem_nhds hp)
    · have hpZ : p.2 ∈ Zᶜ := fun h => hp (hZE h)
      have h₁ : ∀ᶠ q : unitInterval × M in 𝓝 p, q.2 ∈ Zᶜ :=
        continuous_snd.continuousAt.preimage_mem_nhds (hZ.isOpen_compl.mem_nhds hpZ)
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [h₁] with q hq
      by_contra hne
      exact hq (hPZ q.1 q.2 (Ne.symm hne))
  let N : Set M := Subtype.val ''
    {z : E | (⟨r z, hrm z.2⟩ : L) ∈ B ∧ ‖g z‖ < ζ ⟨r z, hrm z.2⟩ / 3}
  have hN : IsOpen N := by
    refine hE.isOpenMap_subtype_val _ ?_
    have h₁ : Continuous fun z : E => (⟨r z, hrm z.2⟩ : L) := hrc.subtype_mk _
    exact (hB.preimage h₁).inter (isOpen_lt hgc.norm ((hζc.comp h₁).div_const 3))
  refine ⟨⟨P, hPc⟩, fun z => ?_, fun t z hz => ?_, hPZ, fun t z hz => ?_, fun t z hz hne => ?_,
    N, hN, fun z hz => ?_, ?_, ?_⟩
  · change P (0, z) = z
    by_cases hzE : z ∈ E
    · rw [hPE 0 z hzE]
      refine congrArg Subtype.val (hfixR (0, ⟨z, hzE⟩) ?_)
      have : c 0 ⟨r z, hrm hzE⟩ (g z) = 1 := by
        change 1 - ((0 : unitInterval) : ℝ) * _ * _ = 1
        rw [Icc.coe_zero, zero_mul, zero_mul, sub_zero]
      change c 0 ⟨r z, hrm hzE⟩ (g z) • g z = g z
      rw [this, one_smul]
    · exact dite_eq_right hzE
  · change P (t, z) = z
    rw [hPE t z (hLE hz)]
    refine congrArg Subtype.val (hfixR (t, ⟨z, hLE hz⟩) ?_)
    change c t ⟨r z, hrm (hLE hz)⟩ (g z) • g z = g z
    rw [hg0 z hz, smul_zero]
  · change P (t, z) ∈ E ∧ r (P (t, z)) = r z ∧ ∃ a ∈ Icc (0 : ℝ) 1, g (P (t, z)) = a • g z
    rw [hPE t z hz]
    have h₁ := hR (t, ⟨z, hz⟩)
    exact ⟨(R (t, ⟨z, hz⟩)).2, congrArg (fun q : L × (Fin n → ℝ) => q.1.1) h₁, _, hc _ _ _,
      congrArg Prod.snd h₁⟩
  · have hzE : P (t, z) ≠ z := hne
    rw [hPE t z hz] at hzE
    exact ⟨hrm hz, hmoved (t, ⟨z, hz⟩) fun h => hzE (congrArg Subtype.val h)⟩
  · have hzL : z ∈ L := hDL hz
    have h₁ : (⟨r z, hrm (hLE hzL)⟩ : L) = ⟨z, hzL⟩ := Subtype.ext (hre z hzL)
    refine ⟨⟨z, hLE hzL⟩, ⟨?_, ?_⟩, rfl⟩
    · rw [h₁]
      exact hDB (show (⟨z, hzL⟩ : L) ∈ Subtype.val ⁻¹' D from hz)
    · change ‖g z‖ < ζ ⟨r z, hrm (hLE hzL)⟩ / 3
      rw [h₁, hg0 z hzL, norm_zero]
      exact div_pos (hζD ⟨z, hzL⟩ hz) three_pos
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · rintro _ ⟨z, ⟨hzB, hzg⟩, rfl⟩
    change P (1, z.1) = r z.1
    rw [hPE 1 z.1 z.2]
    have hζp : 0 < ζ ⟨r z, hrm z.2⟩ := by
      have := norm_nonneg (g z.1)
      linarith
    have h₁ : c 1 ⟨r z, hrm z.2⟩ (g z) = 0 := by
      have h₂ : η ⟨r z, hrm z.2⟩ = 1 := hη1 (subset_closure hzB)
      have h₃ : ramp (‖g z‖ / ζ ⟨r z, hrm z.2⟩) = 0 := hr_le _ (by
        rw [div_le_iff₀ hζp]
        linarith)
      change 1 - ((1 : unitInterval) : ℝ) * _ * _ = 0
      rw [h₂, h₃, Icc.coe_one]
      ring
    have hrz : r z.1 ∈ L := hrm z.2
    have h₄ : R (1, z) = ⟨r z.1, hLE hrz⟩ := by
      refine hemb.injective ((hR (1, z)).trans (Prod.ext (Subtype.ext (hre _ hrz).symm) ?_))
      change c 1 ⟨r z, hrm z.2⟩ (g z) • g z = g (r z.1)
      rw [h₁, zero_smul, hg0 _ hrz]
    exact congrArg Subtype.val h₄

end Novikov.Transversality
