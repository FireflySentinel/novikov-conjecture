module

public import Novikov.StableHomeomorphism.Schoenflies

@[expose] public section

noncomputable section

open Set Filter Topology Metric Function

namespace Novikov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev openAnnulus (E : Type*) [NormedAddCommGroup E] (a b : ℝ) : Set E :=
  {x | a < ‖x‖ ∧ ‖x‖ < b}

omit [NormedSpace ℝ E] in
theorem isOpen_openAnnulus (a b : ℝ) : IsOpen (openAnnulus E a b) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem isOpenEmbedding_bicollarRadial [ProperSpace E] :
    IsOpenEmbedding (fun p : Bicollar E =>
      (⟨(5 / 4 + (p.2 : ℝ) / 8) • (p.1 : E), by
        have h1 := p.2.2.1
        have h2 := p.2.2.2
        have h3 : 0 ≤ 5 / 4 + (p.2 : ℝ) / 8 := by linarith
        change 1 < ‖_‖ ∧ ‖_‖ < 2
        rw [norm_smul, Real.norm_of_nonneg h3, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
        constructor <;> linarith⟩ : openAnnulus E 1 2)) := by
  set f : Bicollar E → openAnnulus E 1 2 := fun p =>
    ⟨(5 / 4 + (p.2 : ℝ) / 8) • (p.1 : E), by
      have h1 := p.2.2.1
      have h2 := p.2.2.2
      have h3 : 0 ≤ 5 / 4 + (p.2 : ℝ) / 8 := by linarith
      change 1 < ‖_‖ ∧ ‖_‖ < 2
      rw [norm_smul, Real.norm_of_nonneg h3, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
      constructor <;> linarith⟩ with hf
  have hnorm : ∀ p : Bicollar E, ‖(f p : E)‖ = 5 / 4 + (p.2 : ℝ) / 8 := by
    intro p
    have h3 : 0 ≤ 5 / 4 + (p.2 : ℝ) / 8 := by linarith [p.2.2.1]
    change ‖(5 / 4 + (p.2 : ℝ) / 8) • (p.1 : E)‖ = _
    rw [norm_smul, Real.norm_of_nonneg h3, mem_sphere_zero_iff_norm.mp p.1.2, mul_one]
  set T : Set (openAnnulus E 1 2) := {x | 9 / 8 < ‖(x : E)‖ ∧ ‖(x : E)‖ < 11 / 8} with hT
  have hTo : IsOpen T :=
    (isOpen_openAnnulus (E := E) (9 / 8) (11 / 8)).preimage continuous_subtype_val
  have h0 : ∀ x : T, ‖((x : openAnnulus E 1 2) : E)‖ ≠ 0 := fun x =>
    (lt_trans (by norm_num : (0 : ℝ) < 9 / 8) x.2.1).ne'
  have hfT : ∀ p, f p ∈ T := by
    intro p
    refine ⟨?_, ?_⟩ <;> rw [hnorm] <;> linarith [p.2.2.1, p.2.2.2]
  have hdir : ∀ x : T, ‖((x : openAnnulus E 1 2) : E)‖⁻¹ • ((x : openAnnulus E 1 2) : E) ∈
      sphere (0 : E) 1 := fun x =>
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (norm_ne_zero_iff.mp (h0 x)))
  have htime : ∀ x : T, 8 * (‖((x : openAnnulus E 1 2) : E)‖ - 5 / 4) ∈ Ioo (-1 : ℝ) 1 :=
    fun x => ⟨by linarith [x.2.1], by linarith [x.2.2]⟩
  have hc : Continuous fun x : T => ((x : openAnnulus E 1 2) : E) :=
    continuous_subtype_val.comp continuous_subtype_val
  let e : Bicollar E ≃ₜ T :=
    { toFun := fun p => ⟨f p, hfT p⟩
      invFun := fun x => (⟨_, hdir x⟩, ⟨_, htime x⟩)
      left_inv := fun p => by
        have h3 : (0 : ℝ) < 5 / 4 + (p.2 : ℝ) / 8 := by linarith [p.2.2.1]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change ‖(f p : E)‖⁻¹ • (f p : E) = p.1
          rw [hnorm]
          change (5 / 4 + (p.2 : ℝ) / 8)⁻¹ • (5 / 4 + (p.2 : ℝ) / 8) • (p.1 : E) = p.1
          rw [inv_smul_smul₀ h3.ne']
        · change 8 * (‖(f p : E)‖ - 5 / 4) = p.2
          rw [hnorm]
          ring
      right_inv := fun x => by
        refine Subtype.ext (Subtype.ext ?_)
        change (5 / 4 + 8 * (‖((x : openAnnulus E 1 2) : E)‖ - 5 / 4) / 8) •
          (‖((x : openAnnulus E 1 2) : E)‖⁻¹ • ((x : openAnnulus E 1 2) : E)) = _
        have h1 : 5 / 4 + 8 * (‖((x : openAnnulus E 1 2) : E)‖ - 5 / 4) / 8 =
            ‖((x : openAnnulus E 1 2) : E)‖ := by ring
        rw [h1, smul_inv_smul₀ (h0 x)]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const _)).smul
          (continuous_subtype_val.comp continuous_fst)
      continuous_invFun :=
        (Continuous.subtype_mk ((hc.norm.inv₀ h0).smul hc) _).prodMk
          (Continuous.subtype_mk (continuous_const.mul (hc.norm.sub continuous_const)) _) }
  exact hTo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end Novikov
