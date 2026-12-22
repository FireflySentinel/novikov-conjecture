module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.CircleArc
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Path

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

variable {S' : HandleSphere (k + 1) → LevelInt L}

theorem CircleArc.abs_mul_lt (A : CircleArc ξ L b₀ b₂ z S') {u : ℝ}
    (hu : |u| ≤ Real.sin (π / 4)) : |A.ε * u| < A.ε := by
  rw [abs_mul, abs_of_pos A.ε_pos]
  exact mul_lt_of_lt_one_right A.ε_pos
    (lt_of_le_of_lt hu (sin_pi_div_four_lt_seven_eighths.trans (by norm_num)))

theorem CircleArc.contMDiffAt_circle (A : CircleArc ξ L b₀ b₂ z S') (θ : HandleSphere 2)
    (hθ : |(θ : EuclideanSpace ℝ (Fin 2)) 1| ≤ Real.sin (π / 4)) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
      (fun q : HandleSphere 2 => A.arc (A.ε * (q : EuclideanSpace ℝ (Fin 2)) 1)) θ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) := contMDiff_coe_sphere
  have hy : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => A.ε * y 1 :=
    contDiff_const.mul (contDiff_piLp_apply 2)
  exact ContMDiffAt.comp θ (g := A.arc) (A.smooth _ (A.abs_mul_lt hθ))
    (hy.contMDiff.comp hcoe).contMDiffAt

theorem eq_zero_of_mfderiv_circle_val_apply_one (θ : HandleSphere 2)
    (h0' : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0) (w : EuclideanSpace ℝ (Fin 1))
    (hw : (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) θ w) 1 = 0) : w = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) θ with hD
  change (D w) 1 = 0 at hw
  have hinjD : Injective D :=
    injective_mvfderiv_subtypeVal_sphere (n := 1) (E := EuclideanSpace ℝ (Fin 2)) θ
  have hperp : D w ∈ (ℝ ∙ (θ : EuclideanSpace ℝ (Fin 2)))ᗮ := by
    have h := range_mvfderiv_subtypeVal (n := 1) (E := EuclideanSpace ℝ (Fin 2)) θ
    exact (SetLike.ext_iff.1 h _).1 ⟨w, rfl⟩
  have h1 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 hperp
  rw [PiLp.inner_apply, Fin.sum_univ_two, hw] at h1
  simp only [RCLike.inner_apply, conj_trivial, zero_mul, add_zero] at h1
  have h3 : (D w) 0 = 0 := (mul_eq_zero.1 h1).resolve_right h0'.ne'
  refine hinjD (Eq.trans ?_ (map_zero D).symm)
  ext i
  fin_cases i
  exacts [h3, hw]

theorem CircleArc.mfderiv_chart_circle (A : CircleArc ξ L b₀ b₂ z S') (θ : HandleSphere 2)
    (hθ : |(θ : EuclideanSpace ℝ (Fin 2)) 1| ≤ Real.sin (π / 4))
    (w : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (fun q : HandleSphere 2 => chartAt (Fin (k + 1) → ℝ) (S' A.s₀)
          (A.arc (A.ε * (q : EuclideanSpace ℝ (Fin 2)) 1))) θ w =
      (A.ε * (show EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) θ w) 1) • A.v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) := contMDiff_coe_sphere
  set x₀ : LevelInt L := S' A.s₀ with hx₀
  set φ := chartAt (Fin (k + 1) → ℝ) x₀ with hφ
  set ε : ℝ := A.ε with hεA
  set v := A.v with hvA
  set arc : ℝ → LevelInt L := A.arc with harcA
  have harct : ∀ t : ℝ, |t| < ε → arc t ∈ φ.source ∧ φ (arc t) = φ x₀ + t • v := A.chart
  have hx1le : |ε * (θ : EuclideanSpace ℝ (Fin 2)) 1| < ε := A.abs_mul_lt hθ
  have hx1c : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := PiLp.continuous_apply 2 _ 1
  have hco1 : Continuous fun θ : HandleSphere 2 => (θ : EuclideanSpace ℝ (Fin 2)) 1 :=
    hx1c.comp continuous_subtype_val
  set P : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1 with hP
  set Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin (k + 1) → ℝ) := (ε • P).smulRight v with hQd
  have e : (fun q : HandleSphere 2 => φ (arc (ε * (q : EuclideanSpace ℝ (Fin 2)) 1))) =ᶠ[𝓝 θ]
      (fun y : EuclideanSpace ℝ (Fin 2) => φ x₀ + Q y) ∘ Subtype.val := by
    filter_upwards [(continuous_const.mul hco1).abs.continuousAt.eventually_lt_const
      hx1le] with q hq
    rw [(harct _ (show |ε * (q : EuclideanSpace ℝ (Fin 2)) 1| < ε from hq)).2]
    rfl
  have hQf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => φ x₀ + Q y) Q
      (θ : EuclideanSpace ℝ (Fin 2)) := Q.hasFDerivAt.const_add _
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (I'' := 𝓘(ℝ, Fin (k + 1) → ℝ)) θ (g := fun y : EuclideanSpace ℝ (Fin 2) => φ x₀ + Q y)
    (f := Subtype.val) hQf.differentiableAt.mdifferentiableAt
    (hcoe.mdifferentiableAt (by simp))
  have h3 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun y : EuclideanSpace ℝ (Fin 2) => φ x₀ + Q y) (θ : EuclideanSpace ℝ (Fin 2)) = Q := by
    rw [mfderiv_eq_fderiv]
    exact hQf.fderiv
  rw [h3] at h1
  rw [e.mfderiv_eq]
  exact DFunLike.congr_fun h1 w

theorem CircleArc.injective_mfderiv_circle (A : CircleArc ξ L b₀ b₂ z S') (θ : HandleSphere 2)
    (h0' : 0 < (θ : EuclideanSpace ℝ (Fin 2)) 0)
    (h1' : |(θ : EuclideanSpace ℝ (Fin 2)) 1| ≤ Real.sin (π / 4)) :
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun q : HandleSphere 2 => A.arc (A.ε * (q : EuclideanSpace ℝ (Fin 2)) 1)) θ) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set x₀ : LevelInt L := S' A.s₀ with hx₀
  set φ := chartAt (Fin (k + 1) → ℝ) x₀ with hφ
  set m : HandleSphere 2 → LevelInt L :=
    fun q => A.arc (A.ε * (q : EuclideanSpace ℝ (Fin 2)) 1) with hm
  have hmd : MDifferentiableAt (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) m θ :=
    (A.contMDiffAt_circle θ h1').mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) φ (m θ) :=
    ((mdifferentiable_chart x₀ : (chartAt (Fin (k + 1) → ℝ) x₀).MDifferentiable
      𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ))).mdifferentiableAt
      (A.chart _ (A.abs_mul_lt h1')).1
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, Fin (k + 1) → ℝ))
    (I'' := 𝓘(ℝ, Fin (k + 1) → ℝ)) θ (g := φ) (f := m) hφd hmd
  refine (injective_iff_map_eq_zero _).2 fun w hw =>
    eq_zero_of_mfderiv_circle_val_apply_one θ h0' w ?_
  have h3 := (A.mfderiv_chart_circle θ h1' w).symm.trans (DFunLike.congr_fun h1 w)
  have h4 : (A.ε * (show EuclideanSpace ℝ (Fin 2) from
      mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) θ w) 1) • A.v = 0 := by
    refine h3.trans ?_
    change mfderiv 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) φ (m θ)
      (mfderiv (𝓡 1) 𝓘(ℝ, Fin (k + 1) → ℝ) m θ w) = 0
    rw [hw]
    exact map_zero _
  exact (mul_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right A.v_ne)).resolve_left A.ε_pos.ne'

end Novikov.SmoothCobordism.Slide
