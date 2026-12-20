module

public import Novikov.ManifoldLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology unitInterval

namespace Novikov

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev outsideClosedBall (R : ℝ) := {x : E // R < ‖x‖}

def outsideClosedBallInclusion (R : ℝ) (hR : 0 ≤ R) : C(outsideClosedBall E R,puncturedSpace E) :=
  ⟨fun x => ⟨x.1,norm_pos_iff.mp (hR.trans_lt x.2)⟩,continuous_subtype_val.subtype_mk _⟩

lemma puncturedRadialExpansion_norm (R : ℝ) (hR : 0 ≤ R) (x : puncturedSpace E) :
    ‖(1 + R / ‖x.1‖) • x.1‖ = ‖x.1‖ + R := by
  have hx := norm_pos_iff.mpr x.2
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),add_mul,one_mul,div_mul_cancel₀ R hx.ne']

def puncturedRadialExpansion (R : ℝ) (hR : 0 ≤ R) : C(puncturedSpace E,outsideClosedBall E R) where
  toFun x := ⟨(1 + R / ‖x.1‖) • x.1,by rw [puncturedRadialExpansion_norm E R hR]; linarith [norm_pos_iff.mpr x.2]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (continuous_const.add (continuous_const.div (continuous_norm.comp continuous_subtype_val) _)).smul continuous_subtype_val
    exact fun x => norm_ne_zero_iff.mpr x.2

lemma puncturedRadialHomotopy_norm (R : ℝ) (hR : 0 ≤ R) (t : I) (x : puncturedSpace E) :
    ‖(1 + (1-(t:ℝ))*R / ‖x.1‖) • x.1‖ = ‖x.1‖+(1-(t:ℝ))*R :=
  puncturedRadialExpansion_norm E ((1-(t:ℝ))*R) (mul_nonneg (sub_nonneg.mpr t.2.2) hR) x

def outsideClosedBallHomotopyEquiv (R : ℝ) (hR : 0 ≤ R) : ContinuousMap.HomotopyEquiv (outsideClosedBall E R) (puncturedSpace E) where
  toFun := outsideClosedBallInclusion E R hR
  invFun := puncturedRadialExpansion E R hR
  left_inv := ⟨{
    toFun p := ⟨(1+(1-(p.1:ℝ))*R / ‖p.2.1‖) • p.2.1,by
      have he := puncturedRadialHomotopy_norm E R hR p.1 (outsideClosedBallInclusion E R hR p.2)
      change ‖(1+(1-(p.1:ℝ))*R / ‖p.2.1‖) • p.2.1‖ = ‖p.2.1‖+(1-(p.1:ℝ))*R at he
      rw [he]
      exact p.2.2.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr p.1.2.2) hR))⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      have hx (p : I × outsideClosedBall E R) : ‖p.2.1‖ ≠ 0 := (hR.trans_lt p.2.2).ne'
      have h₁ : Continuous (fun p : I × outsideClosedBall E R => (1 - (p.1:ℝ))*R) := by fun_prop
      exact (continuous_const.add (h₁.div (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) hx)).smul (continuous_subtype_val.comp continuous_snd)
    map_zero_left := by intro x; apply Subtype.ext; simp [puncturedRadialExpansion,outsideClosedBallInclusion]
    map_one_left := by intro x; apply Subtype.ext; simp
  }⟩
  right_inv := ⟨{
    toFun p := ⟨(1+(1-(p.1:ℝ))*R / ‖p.2.1‖) • p.2.1,by
      apply norm_pos_iff.mp
      rw [puncturedRadialHomotopy_norm E R hR]
      exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr p.2.2) (mul_nonneg (sub_nonneg.mpr p.1.2.2) hR)⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      have hx (p : I × puncturedSpace E) : ‖p.2.1‖ ≠ 0 := norm_ne_zero_iff.mpr p.2.2
      have h₁ : Continuous (fun p : I × puncturedSpace E => (1 - (p.1:ℝ))*R) := by fun_prop
      exact (continuous_const.add (h₁.div (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) hx)).smul (continuous_subtype_val.comp continuous_snd)
    map_zero_left := by intro x; apply Subtype.ext; simp [puncturedRadialExpansion,outsideClosedBallInclusion]
    map_one_left := by intro x; apply Subtype.ext; simp
  }⟩

end Novikov
