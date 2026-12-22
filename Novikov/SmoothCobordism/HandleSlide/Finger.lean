module

public import Novikov.SmoothCobordism.HandleSlide.SlideTools
public import Novikov.SmoothCobordism.SphereSum.Model
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.HandleSlide

open Whitney SphereSum

variable {q s : ℕ} (φ : HandleSphere (q + 3) ≃ₘ⟮𝓡 (q + 2), 𝓡 (q + 2)⟯ HandleSphere (q + 3))
  (R : EuclideanSpace ℝ (Fin (q + 3)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 3)))
  (τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)))

theorem norm_coe_handleSphere (θ : HandleSphere (q + 3)) :
    ‖(θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 θ.2

theorem map_bdryDir_mem (z : EuclideanSpace ℝ (Fin (q + 2))) :
    R (bdryDir z) ∈ sphere (0 : EuclideanSpace ℝ (Fin (q + 3))) 1 := by
  rw [mem_sphere_zero_iff_norm, R.norm_map]
  exact norm_bdryDir z

def dirSphere (z : EuclideanSpace ℝ (Fin (q + 2))) : HandleSphere (q + 3) :=
  φ.symm ⟨R (bdryDir z), map_bdryDir_mem R z⟩

theorem symm_coe_dirSphere (z : EuclideanSpace ℝ (Fin (q + 2))) :
    R.symm (φ (dirSphere φ R z) : EuclideanSpace ℝ (Fin (q + 3))) = bdryDir z := by
  change R.symm (φ (φ.symm ⟨R (bdryDir z), map_bdryDir_mem R z⟩) :
    EuclideanSpace ℝ (Fin (q + 3))) = _
  rw [φ.apply_symm_apply]
  exact R.symm_apply_apply _

theorem stereoInv_dirSphere (z : EuclideanSpace ℝ (Fin (q + 2))) :
    stereoInv (R.symm (φ (dirSphere φ R z) : EuclideanSpace ℝ (Fin (q + 3)))) = z := by
  rw [symm_coe_dirSphere, stereoInv_bdryDir]

theorem dirSphere_injective : Injective (dirSphere φ R) := fun a b h => by
  rw [← stereoInv_dirSphere φ R a, h, stereoInv_dirSphere]

theorem contMDiff_dirSphere :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2)) ∞ (dirSphere φ R) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact φ.symm.contMDiff.comp (ContMDiff.codRestrict_sphere (n := q + 2)
    (R.toContinuousLinearEquiv.contDiff.comp contDiff_bdryDir).contMDiff (map_bdryDir_mem R))

theorem exists_dirSphere_eq {θ : HandleSphere (q + 3)}
    (h : R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))) ≠ cons (-1) 0) :
    ∃ z, dirSphere φ R z = θ := by
  have hu : ‖R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3)))‖ = 1 := by
    rw [R.symm.norm_map, norm_coe_handleSphere]
  refine ⟨stereoInv (R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3)))), ?_⟩
  have e : R (bdryDir (stereoInv (R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3)))))) =
      (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := by
    rw [bdryDir_stereoInv hu (one_add_head_ne_zero hu h), R.apply_symm_apply]
  have e' : (⟨R (bdryDir (stereoInv (R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3)))))),
      map_bdryDir_mem R _⟩ : HandleSphere (q + 3)) = φ θ := Subtype.ext e
  rw [dirSphere, e', φ.symm_apply_apply]

def capPoint (θ : HandleSphere (q + 3)) : SphereSum.Model (q + 2) (s + 2) :=
  (τ.symm (tail (R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))))),
    (R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3)))) 0 + 3, 0)

theorem cons_capPoint (θ : HandleSphere (q + 3)) :
    cons ((capPoint (s := s) φ R τ θ).2.1 - 3) (τ (capPoint (s := s) φ R τ θ).1) =
      R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))) := by
  change cons ((R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3)))) 0 + 3 - 3)
    (τ (τ.symm (tail (R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))))))) = _
  rw [add_sub_cancel_right, τ.apply_symm_apply, cons_tail]

theorem norm_sq_fingerArg (z : SphereSum.Model (q + 2) (s + 2)) :
    ‖cons (z.2.1 - 3) (τ z.1)‖ ^ 2 = ‖z.1‖ ^ 2 + (z.2.1 - 3) ^ 2 := by
  rw [norm_sq_cons, τ.norm_map, add_comm]

theorem norm_fingerArg_le {z : SphereSum.Model (q + 2) (s + 2)} (hz : z ∈ disc (q + 2) (s + 2)) :
    ‖cons (z.2.1 - 3) (τ z.1)‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [norm_sq_fingerArg, one_pow]; exact hz.2)

theorem capPoint_mem_disc (θ : HandleSphere (q + 3)) :
    capPoint (s := s) φ R τ θ ∈ disc (q + 2) (s + 2) := by
  refine ⟨rfl, ?_⟩
  rw [← norm_sq_fingerArg τ, cons_capPoint, R.symm.norm_map, norm_coe_handleSphere, one_pow]

theorem continuous_capPoint : Continuous (capPoint (s := s) φ R τ) := by
  have h₁ : Continuous fun θ : HandleSphere (q + 3) =>
      R.symm (φ θ : EuclideanSpace ℝ (Fin (q + 3))) :=
    R.symm.continuous.comp (continuous_subtype_val.comp φ.continuous)
  exact (τ.symm.continuous.comp (contDiff_tail.continuous.comp h₁)).prodMk
    ((((EuclideanSpace.proj (0 : Fin (q + 3)) (𝕜 := ℝ)).continuous.comp h₁).add
      continuous_const).prodMk continuous_const)

theorem discPoint_eq_capPoint (z : EuclideanSpace ℝ (Fin (q + 2))) :
    discPoint (s + 2) z = capPoint φ R τ (dirSphere φ R (τ z)) := by
  have e₁ := symm_coe_dirSphere φ R (τ z)
  have h1 : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (2 / (1 + ‖z‖ ^ 2)) • z = τ.symm (tail (R.symm (φ (dirSphere φ R (τ z)) :
        EuclideanSpace ℝ (Fin (q + 3)))))
    rw [e₁, bdryDir, tail_cons, τ.norm_map, map_smul, τ.symm_apply_apply]
  · change 2 + 2 / (1 + ‖z‖ ^ 2) = (R.symm (φ (dirSphere φ R (τ z)) :
        EuclideanSpace ℝ (Fin (q + 3)))) 0 + 3
    rw [e₁, bdryDir, cons_zero, τ.norm_map]
    field_simp
    ring

theorem continuous_discPoint (p n : ℕ) :
    Continuous fun y : EuclideanSpace ℝ (Fin p) => discPoint n y := by
  unfold discPoint
  have hne : ∀ y : EuclideanSpace ℝ (Fin p), (1 : ℝ) + ‖y‖ ^ 2 ≠ 0 := fun y => by positivity
  have h₂ : Continuous fun y : EuclideanSpace ℝ (Fin p) => 2 / (1 + ‖y‖ ^ 2) :=
    continuous_const.div (by fun_prop) hne
  exact (h₂.smul continuous_id).prodMk ((continuous_const.add h₂).prodMk continuous_const)

theorem discPoint_zero (p n : ℕ) : discPoint n (0 : EuclideanSpace ℝ (Fin p)) = (0, 4, 0) := by
  unfold discPoint
  rw [norm_zero]
  norm_num

def fingerDiffeo {ρ : ℝ} (hρ : ρ ≠ 0) :
    SphereSum.Model (q + 2) (s + 2) ≃ₘ⟮𝓘(ℝ, SphereSum.Model (q + 2) (s + 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (s + 2)))⟯
      (EuclideanSpace ℝ (Fin (q + 3)) × EuclideanSpace ℝ (Fin (s + 2))) where
  toFun z := (ρ • R (cons (z.2.1 - 3) (τ z.1)), z.2.2)
  invFun w := (τ.symm (tail (R.symm (ρ⁻¹ • w.1))), (R.symm (ρ⁻¹ • w.1)) 0 + 3, w.2)
  left_inv z := by
    have e : R.symm (ρ⁻¹ • ρ • R (cons (z.2.1 - 3) (τ z.1))) = cons (z.2.1 - 3) (τ z.1) := by
      rw [inv_smul_smul₀ hρ, R.symm_apply_apply]
    change (τ.symm (tail (R.symm (ρ⁻¹ • ρ • R (cons (z.2.1 - 3) (τ z.1))))),
      (R.symm (ρ⁻¹ • ρ • R (cons (z.2.1 - 3) (τ z.1)))) 0 + 3, z.2.2) = z
    rw [e, tail_cons, cons_zero, τ.symm_apply_apply, sub_add_cancel]
  right_inv w := by
    refine Prod.ext ?_ rfl
    change ρ • R (cons ((R.symm (ρ⁻¹ • w.1)) 0 + 3 - 3)
      (τ (τ.symm (tail (R.symm (ρ⁻¹ • w.1)))))) = w.1
    rw [add_sub_cancel_right, τ.apply_symm_apply, cons_tail, R.apply_symm_apply,
      smul_inv_smul₀ hρ]
  contMDiff_toFun := by
    have h₁ : ContDiff ℝ ∞ fun z : SphereSum.Model (q + 2) (s + 2) => (z.2.1 - 3, τ z.1) :=
      ((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk
        (τ.toContinuousLinearEquiv.contDiff.comp contDiff_fst)
    have h₂ : ContDiff ℝ ∞ fun z : SphereSum.Model (q + 2) (s + 2) =>
        (ρ • R (cons (z.2.1 - 3) (τ z.1)), z.2.2) :=
      ((R.toContinuousLinearEquiv.contDiff.comp (contDiff_cons.comp h₁)).const_smul ρ).prodMk
        (contDiff_snd.comp contDiff_snd)
    exact h₂.contMDiff
  contMDiff_invFun := by
    have h₁ : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (q + 3)) ×
        EuclideanSpace ℝ (Fin (s + 2)) => R.symm (ρ⁻¹ • w.1) :=
      R.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_fst.const_smul ρ⁻¹)
    have h₂ : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin (q + 3)) ×
        EuclideanSpace ℝ (Fin (s + 2)) => (R.symm (ρ⁻¹ • w.1)) 0 :=
      (EuclideanSpace.proj (0 : Fin (q + 3)) (𝕜 := ℝ)).contDiff.comp h₁
    exact ((τ.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_tail.comp h₁)).prodMk
      ((h₂.add contDiff_const).prodMk contDiff_snd)).contMDiff

def chartShift (θ₀ : HandleSphere (q + 3)) :
    PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2))
      (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)) ∞ :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have ht : (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).target = univ := by
    change (stereographic' (q + 2) (-θ₀)).target = _
    exact stereographic'_target _
  { toFun := fun z => (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).symm
      (z + chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀ θ₀)
    invFun := fun θ => chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀ θ -
      chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀ θ₀
    source := univ
    target := (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).source
    map_source' := fun _ _ => (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).map_target
      (by rw [ht]; trivial)
    map_target' := fun _ _ => trivial
    left_inv' := fun z _ => by
      rw [(chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).right_inv (by rw [ht]; trivial),
        add_sub_cancel_right]
    right_inv' := fun θ hθ => by
      rw [sub_add_cancel, (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).left_inv hθ]
    open_source := isOpen_univ
    open_target := (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).open_source
    contMDiffOn_toFun := (contMDiffOn_chart_symm (I := 𝓡 (q + 2)) (x := θ₀)).comp
      ((contDiff_id.add contDiff_const).contMDiff.contMDiffOn) fun z _ => by
        change z + chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀ θ₀ ∈
          (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).target
        rw [ht]
        trivial
    contMDiffOn_invFun := (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
      (contMDiffOn_chart (I := 𝓡 (q + 2)) (x := θ₀)) }

theorem chartShift_target (θ₀ : HandleSphere (q + 3)) : (chartShift θ₀).target = {-θ₀}ᶜ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  change (stereographic' (q + 2) (-θ₀)).source = _
  exact stereographic'_source _

theorem mem_chartShift_target (θ₀ : HandleSphere (q + 3)) : θ₀ ∈ (chartShift θ₀).target :=
  mem_chart_source (EuclideanSpace ℝ (Fin (q + 2))) θ₀

theorem chartShift_zero (θ₀ : HandleSphere (q + 3)) : chartShift θ₀ 0 = θ₀ := by
  change (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).symm
    (0 + chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀ θ₀) = θ₀
  rw [zero_add]
  exact (chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).left_inv (mem_chart_source _ θ₀)

theorem chartShift_invFun_self (θ₀ : HandleSphere (q + 3)) : (chartShift θ₀).invFun θ₀ = 0 := by
  change chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀ θ₀ -
    chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀ θ₀ = 0
  rw [sub_self]

theorem injective_chartShift (θ₀ : HandleSphere (q + 3)) : Injective (chartShift θ₀) :=
  fun _ _ h => (chartShift θ₀).toPartialEquiv.injOn trivial trivial h

theorem contMDiff_chartShift (θ₀ : HandleSphere (q + 3)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2)) ∞ (chartShift θ₀) :=
  contMDiffOn_univ.1 (chartShift θ₀).contMDiffOn_toFun

theorem contMDiffAt_chartShift_invFun (θ₀ : HandleSphere (q + 3)) {θ : HandleSphere (q + 3)}
    (hθ : θ ∈ (chartShift θ₀).target) :
    ContMDiffAt (𝓡 (q + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ (chartShift θ₀).invFun θ :=
  (chartShift θ₀).contMDiffOn_invFun.contMDiffAt ((chartShift θ₀).open_target.mem_nhds hθ)

def capMap (θ₀ : HandleSphere (q + 3)) (a : ℝ) (θ : HandleSphere (q + 3)) : HandleSphere (q + 3) :=
  dirSphere φ R (τ (a • (chartShift θ₀).invFun θ))

theorem capMap_chartShift (θ₀ : HandleSphere (q + 3)) (a : ℝ)
    (z : EuclideanSpace ℝ (Fin (q + 2))) :
    capMap φ R τ θ₀ a (chartShift θ₀ z) = dirSphere φ R (τ (a • z)) := by
  have h : (chartShift θ₀).invFun (chartShift θ₀ z) = z :=
    (chartShift θ₀).left_inv' (mem_univ z)
  rw [capMap, h]

theorem contMDiffAt_capMap (θ₀ : HandleSphere (q + 3)) (a : ℝ) {θ : HandleSphere (q + 3)}
    (hθ : θ ∈ (chartShift θ₀).target) :
    ContMDiffAt (𝓡 (q + 2)) (𝓡 (q + 2)) ∞ (capMap φ R τ θ₀ a) θ := by
  have h₁ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ fun z => τ (a • z) :=
    (τ.toContinuousLinearEquiv.contDiff.comp (contDiff_id.const_smul a)).contMDiff
  exact ((contMDiff_dirSphere φ R _).comp _ (h₁ _)).comp θ
    (contMDiffAt_chartShift_invFun θ₀ hθ)

def sphereDet (H : HandleSphere (q + 3) → HandleSphere (q + 3)) (θ : HandleSphere (q + 3)) : ℝ :=
  (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
    mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) H θ).det

theorem sphereDet_capMap_ne_zero (θ₀ : HandleSphere (q + 3)) {a : ℝ} (ha : a ≠ 0)
    {θ : HandleSphere (q + 3)} (hθ : θ ∈ (chartShift θ₀).target) :
    sphereDet (capMap φ R τ θ₀ a) θ ≠ 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set H := capMap φ R τ θ₀ a with hH
  set gl : HandleSphere (q + 3) → HandleSphere (q + 3) := fun θ' =>
    chartShift θ₀ (a⁻¹ • τ.symm (stereoInv (R.symm (φ θ' : EuclideanSpace ℝ (Fin (q + 3))))))
    with hgl
  have hgh : gl ∘ H =ᶠ[𝓝 θ] id := by
    filter_upwards [(chartShift θ₀).open_target.mem_nhds hθ] with θ' hθ'
    change chartShift θ₀ (a⁻¹ • τ.symm (stereoInv (R.symm (φ (dirSphere φ R
      (τ (a • (chartShift θ₀).invFun θ'))) : EuclideanSpace ℝ (Fin (q + 3)))))) = θ'
    rw [stereoInv_dirSphere, τ.symm_apply_apply, inv_smul_smul₀ ha]
    exact (chartShift θ₀).right_inv' hθ'
  have hHd : MDifferentiableAt (𝓡 (q + 2)) (𝓡 (q + 2)) H θ :=
    (contMDiffAt_capMap φ R τ θ₀ a hθ).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt (𝓡 (q + 2)) (𝓡 (q + 2)) gl (H θ) := by
    set z := τ (a • (chartShift θ₀).invFun θ) with hz
    have e₁ : R.symm (φ (H θ) : EuclideanSpace ℝ (Fin (q + 3))) = bdryDir z :=
      symm_coe_dirSphere φ R z
    have h₁ : ContMDiff (𝓡 (q + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 3))) ∞
        fun θ' => R.symm (φ θ' : EuclideanSpace ℝ (Fin (q + 3))) :=
      R.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
        ((contMDiff_coe_sphere (n := q + 2)).comp φ.contMDiff)
    have hne : (1 : ℝ) + (bdryDir z) 0 ≠ 0 := by
      have h : (bdryDir z) 0 = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := cons_zero _ _
      have h1 : (1 : ℝ) + ‖z‖ ^ 2 ≠ 0 := by positivity
      have h2 : 1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) := by
        field_simp
        ring
      rw [h, h2]
      exact div_ne_zero two_ne_zero h1
    have h0' : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin (q + 3)) => u 0) (bdryDir z) :=
      (EuclideanSpace.proj (0 : Fin (q + 3)) (𝕜 := ℝ)).differentiableAt
    have h₂ : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin (q + 3)) =>
        a⁻¹ • τ.symm (stereoInv u)) (bdryDir z) := by
      have h₃ : DifferentiableAt ℝ (stereoInv (p := q + 2)) (bdryDir z) :=
        ((h0'.const_add 1).inv hne).smul (contDiff_tail.differentiable (by simp) _)
      have h₄ : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin (q + 3)) =>
          τ.symm (stereoInv u)) (bdryDir z) :=
        τ.symm.toContinuousLinearEquiv.differentiableAt.comp (bdryDir z) h₃
      exact h₄.const_smul a⁻¹
    have h₅ : MDifferentiableAt (𝓡 (q + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
        (fun θ' => a⁻¹ • τ.symm (stereoInv (R.symm (φ θ' : EuclideanSpace ℝ (Fin (q + 3))))))
        (H θ) :=
      MDifferentiableAt.comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 3))))
        (f := fun θ' => R.symm (φ θ' : EuclideanSpace ℝ (Fin (q + 3))))
        (g := fun u => a⁻¹ • τ.symm (stereoInv u)) (H θ)
        (e₁.symm ▸ h₂.mdifferentiableAt) (h₁.mdifferentiableAt (x := H θ) (by simp))
    exact ((contMDiff_chartShift θ₀).mdifferentiableAt (by simp)).comp (H θ) h₅
  have h := mfderiv_comp θ hgd hHd
  rw [hgh.mfderiv_eq, mfderiv_id] at h
  set A : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
    mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) H θ with hA
  have hAi : Injective A := by
    intro u v huv
    have h₁ := DFunLike.congr_fun h u
    have h₂ := DFunLike.congr_fun h v
    exact h₁.trans ((congrArg _ huv).trans h₂.symm)
  exact (LinearEquiv.ofInjectiveEndo (A : EuclideanSpace ℝ (Fin (q + 2)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin (q + 2))) hAi).isUnit_det'.ne_zero

theorem sphereDet_capMap (θ₀ : HandleSphere (q + 3)) (a : ℝ) :
    sphereDet (capMap φ R τ θ₀ a) θ₀ =
      a ^ (q + 2) * sphereDet (capMap φ R τ θ₀ 1) θ₀ := by
  have hd : ∀ b : ℝ, MDifferentiableAt (𝓡 (q + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      (fun θ => b • (chartShift θ₀).invFun θ) θ₀ := fun b =>
    (((contDiff_id.const_smul b).contMDiff.contMDiffAt).comp θ₀
      (contMDiffAt_chartShift_invFun θ₀ (mem_chartShift_target θ₀))).mdifferentiableAt
      (by simp)
  have hg : ∀ b : ℝ, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2))
      (fun z => dirSphere φ R (τ z)) (b • (chartShift θ₀).invFun θ₀) := fun b =>
    (((contMDiff_dirSphere φ R).comp
      τ.toContinuousLinearEquiv.contDiff.contMDiff).mdifferentiableAt (by simp))
  set B : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
    mfderiv (𝓡 (q + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (chartShift θ₀).invFun θ₀ with hB
  set A : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2))
      (fun z => dirSphere φ R (τ z)) 0 with hA
  have key : ∀ b : ℝ, (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2))
      from mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) (capMap φ R τ θ₀ b) θ₀) = A.comp (b • B) := by
    intro b
    have h := mfderiv_comp θ₀ (hg b) (hd b)
    have e₀ : b • (chartShift θ₀).invFun θ₀ = 0 := by
      rw [chartShift_invFun_self, smul_zero]
    have e₁ : (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2))
          (fun z => dirSphere φ R (τ z)) (b • (chartShift θ₀).invFun θ₀)) = A :=
      congrArg (fun z : EuclideanSpace ℝ (Fin (q + 2)) =>
        (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2))
            (fun z => dirSphere φ R (τ z)) z)) e₀
    have e₂ : (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
        mfderiv (𝓡 (q + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
          (fun θ => b • (chartShift θ₀).invFun θ) θ₀) = b • B :=
      const_smul_mfderiv ((contMDiffAt_chartShift_invFun θ₀
        (mem_chartShift_target θ₀)).mdifferentiableAt (by simp)) b
    rw [← e₁, ← e₂]
    exact h
  have k₁ := key a
  have k₂ := key 1
  rw [one_smul] at k₂
  unfold sphereDet
  rw [k₁, k₂, ContinuousLinearMap.comp_smul]
  unfold ContinuousLinearMap.det
  rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]

theorem exists_capSign (θ₀ : HandleSphere (q + 3)) (ε ε' : ℤˣ) :
    ∃ τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)),
      (ε : ℤ) * (SignType.sign (sphereDet (capMap φ R τ θ₀ 1) θ₀) : ℤ) * (ε' : ℤ) = 1 := by
  set I₀ := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (q + 2))) with hI₀
  set τ₁ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
    (ℝ ∙ (EuclideanSpace.single (0 : Fin (q + 2)) (1 : ℝ)))ᗮ.reflection with hτ₁
  have hτ₁d : LinearMap.det τ₁.toLinearEquiv.toLinearMap = -1 := by
    have h := Submodule.det_reflection (ℝ ∙ (EuclideanSpace.single (0 : Fin (q + 2)) (1 : ℝ)))ᗮ
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by
      intro h0
      have := congrArg norm h0
      rw [PiLp.norm_single, norm_one, norm_zero] at this
      exact one_ne_zero this), pow_one] at h
    exact h
  set B : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
    mfderiv (𝓡 (q + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (chartShift θ₀).invFun θ₀ with hB
  have hflip : sphereDet (capMap φ R τ₁ θ₀ 1) θ₀ = -sphereDet (capMap φ R I₀ θ₀ 1) θ₀ := by
    set A : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2)) (dirSphere φ R) 0 with hA
    have hd : MDifferentiableAt (𝓡 (q + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
        (chartShift θ₀).invFun θ₀ :=
      (contMDiffAt_chartShift_invFun θ₀ (mem_chartShift_target θ₀)).mdifferentiableAt (by simp)
    have key : ∀ τ : EuclideanSpace ℝ (Fin (q + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (q + 2)),
        sphereDet (capMap φ R τ θ₀ 1) θ₀ =
          A.det * LinearMap.det τ.toLinearEquiv.toLinearMap * B.det := by
      intro τ
      set τc : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
        (τ.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
          EuclideanSpace ℝ (Fin (q + 2))) with hτc
      have hin := (τc.hasFDerivAt (x := (chartShift θ₀).invFun θ₀)).hasMFDerivAt.comp θ₀
        hd.hasMFDerivAt
      have e₂ : (τc ∘ (chartShift θ₀).invFun) θ₀ = 0 := by
        change τc ((chartShift θ₀).invFun θ₀) = 0
        rw [chartShift_invFun_self, map_zero]
      have hout := ((contMDiff_dirSphere φ R).mdifferentiableAt
        (x := (τc ∘ (chartShift θ₀).invFun) θ₀) (by simp)).hasMFDerivAt
      have e₃ := (hout.comp θ₀ hin).mfderiv
      have e₄ : (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2)) (dirSphere φ R)
            ((τc ∘ (chartShift θ₀).invFun) θ₀)) = A :=
        congrArg (fun z : EuclideanSpace ℝ (Fin (q + 2)) =>
          (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (𝓡 (q + 2)) (dirSphere φ R) z)) e₂
      have eH : capMap φ R τ θ₀ 1 = dirSphere φ R ∘ (τc ∘ (chartShift θ₀).invFun) := by
        funext θ
        change dirSphere φ R (τ ((1 : ℝ) • (chartShift θ₀).invFun θ)) =
          dirSphere φ R (τ ((chartShift θ₀).invFun θ))
        rw [one_smul]
      have e₅ : (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
          mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) (capMap φ R τ θ₀ 1) θ₀) = A.comp (τc.comp B) := by
        rw [eH, ← e₄]
        exact e₃
      unfold sphereDet
      rw [e₅, mul_assoc]
      unfold ContinuousLinearMap.det
      exact (LinearMap.det_comp _ _).trans (congrArg (A.toLinearMap.det * ·)
        (LinearMap.det_comp _ _))
    have h₀ : LinearMap.det I₀.toLinearEquiv.toLinearMap = 1 := LinearMap.det_id
    rw [key, key, hτ₁d, h₀]
    ring
  have hpm : ∀ z : ℝ, z ≠ 0 → (SignType.sign z : ℤ) = 1 ∨ (SignType.sign z : ℤ) = -1 := by
    intro z hz
    rcases lt_or_gt_of_ne hz with h | h
    · right
      rw [sign_neg h]
      rfl
    · left
      rw [sign_pos h]
      rfl
  have hn := sphereDet_capMap_ne_zero φ R I₀ θ₀ one_ne_zero (mem_chartShift_target θ₀)
  have hunit : ∀ z : ℤ, z = 1 ∨ z = -1 →
      (ε : ℤ) * z * ε' = 1 ∨ (ε : ℤ) * (-z) * ε' = 1 := by
    intro z hz
    rcases Int.units_eq_one_or ε with ha | ha <;>
      rcases Int.units_eq_one_or ε' with hb | hb <;>
        rcases hz with hz | hz <;> simp [ha, hb, hz]
  rcases hunit _ (hpm _ hn) with h | h
  · exact ⟨I₀, h⟩
  · exact ⟨τ₁, by rw [hflip, Left.sign_neg, SignType.coe_neg]; exact h⟩

end Novikov.SmoothCobordism.HandleSlide
