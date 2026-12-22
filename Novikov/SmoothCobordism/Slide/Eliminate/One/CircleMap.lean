module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.CirclePerturb

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module Real
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {b₀ b₁ b₂ : ℝ} {L : f.Level b₁} {z : c.total}

variable {S' : HandleSphere (k + 1) → LevelInt L} {A : CircleArc ξ L b₀ b₂ z S'} {Lp : CircleLoop A}

open Classical in
def circleCurve (Pt : CirclePerturbation Lp) : HandleSphere 2 → LevelInt L := fun θ =>
  if 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0 ∧ |(θ : EuclideanSpace ℝ (Fin 2)) 1| < 1 / 2 then
    A.arc (A.ε * (θ : EuclideanSpace ℝ (Fin 2)) 1)
  else (Pt.h θ).1

theorem circle_front_or_back (θ : HandleSphere 2) :
    (0 < (θ : EuclideanSpace ℝ (Fin 2)) 0 ∧ |(θ : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5) ∨
    ((θ : EuclideanSpace ℝ (Fin 2)) 0 < 0 ∨ 11 / 20 < |(θ : EuclideanSpace ℝ (Fin 2)) 1|) := by
  by_cases h1 : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0 ∧
      |(θ : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5
  · exact Or.inl h1
  refine Or.inr ?_
  rcases lt_trichotomy ((θ : EuclideanSpace ℝ (Fin 2)) 0) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ?_
    have hsq := circle_sq θ
    rw [h, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at hsq
    rcases hsq with e | e <;> rw [e] <;> norm_num
  · exact Or.inr (lt_of_lt_of_le (by norm_num) (not_lt.1 fun h' => h1 ⟨h, h'⟩))

theorem circleCurve_eq_arc (Pt : CirclePerturbation Lp) (θ : HandleSphere 2)
    (h0' : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0)
    (h1' : |(θ : EuclideanSpace ℝ (Fin 2)) 1| ≤ Real.sin (π / 4)) :
    circleCurve Pt θ = A.arc (A.ε * (θ : EuclideanSpace ℝ (Fin 2)) 1) := by
  classical
  by_cases hP : |(θ : EuclideanSpace ℝ (Fin 2)) 1| < 1 / 2
  · exact ite_eq_left ⟨h0', hP⟩
  have hL : (θ : EuclideanSpace ℝ (Fin 2)) ∈ circleCore :=
    ⟨norm_eq_of_mem_sphere θ, h0'.le, sin_pi_div_twelve_lt_half.le.trans (not_lt.1 hP), h1'⟩
  exact (ite_eq_right fun h => hP h.2).trans (Pt.core _ hL)

theorem circleCurve_eq_h (Pt : CirclePerturbation Lp) (θ : HandleSphere 2)
    (h : (θ : EuclideanSpace ℝ (Fin 2)) 0 < 0 ∨ 11 / 20 < |(θ : EuclideanSpace ℝ (Fin 2)) 1|) :
    circleCurve Pt θ = (Pt.h θ).1 ∧ (θ : EuclideanSpace ℝ (Fin 2)) ∈ circleOuter := by
  classical
  have hs12 := sin_pi_div_twelve_lt_half
  refine ⟨ite_eq_right fun hP => ?_, norm_eq_of_mem_sphere θ, fun hc => ?_⟩
  · rcases h with h | h
    · exact lt_asymm h hP.1
    · linarith [hP.2]
  · rcases h with h | h
    · exact lt_asymm h hc.1
    · linarith [hc.2]

theorem continuous_circle_coord (i : Fin 2) :
    Continuous fun θ : HandleSphere 2 => (θ : EuclideanSpace ℝ (Fin 2)) i :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

theorem circleCurve_eventuallyEq_arc (Pt : CirclePerturbation Lp) (θ : HandleSphere 2)
    (h0' : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0)
    (h1' : |(θ : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5) :
    circleCurve Pt =ᶠ[𝓝 θ] fun q => A.arc (A.ε * (q : EuclideanSpace ℝ (Fin 2)) 1) := by
  filter_upwards [(continuous_circle_coord 0).continuousAt.eventually_const_lt h0',
    (continuous_circle_coord 1).abs.continuousAt.eventually_lt_const h1'] with q q0 q1
  exact circleCurve_eq_arc Pt q q0 (q1.le.trans three_fifths_le_sin_pi_div_four)

theorem circleCurve_eventuallyEq_h (Pt : CirclePerturbation Lp) (θ : HandleSphere 2)
    (h : (θ : EuclideanSpace ℝ (Fin 2)) 0 < 0 ∨ 11 / 20 < |(θ : EuclideanSpace ℝ (Fin 2)) 1|) :
    circleCurve Pt =ᶠ[𝓝 θ] fun q => (Pt.h q).1 := by
  have ho : IsOpen {q : HandleSphere 2 | (q : EuclideanSpace ℝ (Fin 2)) 0 < 0 ∨
      11 / 20 < |(q : EuclideanSpace ℝ (Fin 2)) 1|} :=
    (isOpen_lt (continuous_circle_coord 0) continuous_const).union
      (isOpen_lt continuous_const (continuous_circle_coord 1).abs)
  filter_upwards [ho.mem_nhds h] with q hq
  exact (circleCurve_eq_h Pt q hq).1

theorem contMDiff_circleCurve (Pt : CirclePerturbation Lp) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (circleCurve Pt) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) := contMDiff_coe_sphere
  intro θ
  rcases circle_front_or_back θ with ⟨h0', h1'⟩ | h'
  · exact (A.contMDiffAt_circle θ (h1'.le.trans three_fifths_le_sin_pi_div_four)
      ).congr_of_eventuallyEq (circleCurve_eventuallyEq_arc Pt θ h0' h1')
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ (circleCurve_eventuallyEq_h Pt θ h')
    exact contMDiff_subtype_val.contMDiffAt.comp θ
      ((Pt.smooth _ (circleCurve_eq_h Pt θ h').2).comp θ hcoe.contMDiffAt)

theorem injective_mfderiv_circleCurve (Pt : CirclePerturbation Lp) (θ : HandleSphere 2) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) (circleCurve Pt) θ) := by
  rcases circle_front_or_back θ with ⟨h0', h1'⟩ | h'
  · rw [(circleCurve_eventuallyEq_arc Pt θ h0' h1').mfderiv_eq]
    exact A.injective_mfderiv_circle θ h0' (h1'.le.trans three_fifths_le_sin_pi_div_four)
  rw [(circleCurve_eventuallyEq_h Pt θ h').mfderiv_eq]
  exact Pt.immersion θ (circleCurve_eq_h Pt θ h').2

theorem CircleArc.arc_injOn (A : CircleArc ξ L b₀ b₂ z S') {t t' : ℝ} (ht : |t| < A.ε)
    (ht' : |t'| < A.ε) (e1 : A.arc t = A.arc t') : t = t' := by
  have h := (A.chart t ht).2
  rw [e1, (A.chart t' ht').2, add_right_inj] at h
  exact (smul_left_injective ℝ A.v_ne h).symm

theorem circleCurve_front_ne_back (Pt : CirclePerturbation Lp)
    (hbase : S' A.s₀ ∉ circleDomain ξ L b₀ b₂) (θ θ' : HandleSphere 2)
    (h0' : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0)
    (h1' : |(θ : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5)
    (hn : ¬(0 < (θ' : EuclideanSpace ℝ (Fin 2)) 0 ∧ |(θ' : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5))
    (e1 : circleCurve Pt θ = circleCurve Pt θ') : False := by
  have hsg35 := three_fifths_le_sin_pi_div_four
  obtain ⟨hv', hθK'⟩ := circleCurve_eq_h Pt θ' ((circle_front_or_back θ').resolve_left hn)
  have hθa := circleCurve_eq_arc Pt θ h0' (h1'.le.trans hsg35)
  have htε := A.abs_mul_lt (h1'.le.trans hsg35)
  by_cases hL : (θ' : EuclideanSpace ℝ (Fin 2)) ∈ circleCore
  · have e2 : A.arc (A.ε * (θ : EuclideanSpace ℝ (Fin 2)) 1) =
        A.arc (A.ε * (θ' : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [← hθa, e1, hv']
      exact Pt.core _ hL
    have h3 := mul_left_cancel₀ A.ε_pos.ne' (A.arc_injOn htε (A.abs_mul_lt hL.2.2.2) e2)
    exact hn ⟨(circleCore_subset_circleSide hL).1, h3 ▸ h1'⟩
  have hhO : (Pt.h θ').1 ∈ circleDomain ξ L b₀ b₂ := (Pt.h θ').2
  have e2 : A.arc (A.ε * (θ : EuclideanSpace ℝ (Fin 2)) 1) = (Pt.h θ').1 := by
    rw [← hθa, e1, hv']
  by_cases hx1 : (θ : EuclideanSpace ℝ (Fin 2)) 1 = 0
  · rw [hx1, mul_zero, A.arc_zero] at e2
    exact hbase (e2 ▸ hhO)
  exact Pt.avoid _ hθK' hL _ (mul_ne_zero A.ε_pos.ne' hx1) htε e2.symm

theorem injective_circleCurve (Pt : CirclePerturbation Lp)
    (hbase : S' A.s₀ ∉ circleDomain ξ L b₀ b₂) : Injective (circleCurve Pt) := by
  have hsg35 := three_fifths_le_sin_pi_div_four
  intro θ θ' e1
  by_cases h1 : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0 ∧
      |(θ : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5
  · by_cases h2' : 0 < (θ' : EuclideanSpace ℝ (Fin 2)) 0 ∧
        |(θ' : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5
    · rw [circleCurve_eq_arc Pt θ h1.1 (h1.2.le.trans hsg35),
        circleCurve_eq_arc Pt θ' h2'.1 (h2'.2.le.trans hsg35)] at e1
      exact circle_ext (mul_left_cancel₀ A.ε_pos.ne' (A.arc_injOn
        (A.abs_mul_lt (h1.2.le.trans hsg35)) (A.abs_mul_lt (h2'.2.le.trans hsg35)) e1))
        h1.1.le h2'.1.le
    · exact (circleCurve_front_ne_back Pt hbase θ θ' h1.1 h1.2 h2' e1).elim
  by_cases h2' : 0 < (θ' : EuclideanSpace ℝ (Fin 2)) 0 ∧
      |(θ' : EuclideanSpace ℝ (Fin 2)) 1| < 3 / 5
  · exact (circleCurve_front_ne_back Pt hbase θ' θ h2'.1 h2'.2 h1 e1.symm).elim
  obtain ⟨hv1, hK1⟩ := circleCurve_eq_h Pt θ ((circle_front_or_back θ).resolve_left h1)
  obtain ⟨hv2, hK2⟩ := circleCurve_eq_h Pt θ' ((circle_front_or_back θ').resolve_left h2')
  have e2 : Pt.h θ = Pt.h θ' := Subtype.ext (by rw [← hv1, ← hv2, e1])
  refine Subtype.ext ?_
  by_cases hL : (θ : EuclideanSpace ℝ (Fin 2)) ∈ circleCore
  swap
  · exact Pt.injective _ hK1 hL _ hK2 e2
  by_cases hL' : (θ' : EuclideanSpace ℝ (Fin 2)) ∈ circleCore
  swap
  · exact (Pt.injective _ hK2 hL' _ hK1 e2.symm).symm
  have e3 : A.arc (A.ε * (θ : EuclideanSpace ℝ (Fin 2)) 1) =
      A.arc (A.ε * (θ' : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [← Pt.core _ hL, ← Pt.core _ hL', e2]
  exact congrArg Subtype.val (circle_ext (mul_left_cancel₀ A.ε_pos.ne' (A.arc_injOn
    (A.abs_mul_lt hL.2.2.2) (A.abs_mul_lt hL'.2.2.2) e3)) hL.2.1 hL'.2.1)

end Novikov.SmoothCobordism.Slide
