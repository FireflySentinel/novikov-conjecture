module

public import Novikov.SmoothCobordism.Whitney.Statements
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Slide

open Whitney

theorem nonempty_manifoldOrientation_sphere (q : ℕ) :
    Nonempty (ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let E := EuclideanSpace ℝ (Fin (q + 2))
  let F := EuclideanSpace ℝ (Fin (q + 3))
  let S := HandleSphere (q + 3)
  let e : (ℝ × E) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega)
  let φ : S → OpenPartialHomeomorph S E := fun x => chartAt E x
  let ψ : S → E → F := fun x w => ((φ x).symm w : F)
  let M : S → S → (ℝ × E) →L[ℝ] F := fun x y =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (y : F)).coprod (fderiv ℝ (ψ x) (φ x y))
  let δ : S → S → ℝ := fun x y =>
    LinearMap.det ((M x y : ℝ × E →ₗ[ℝ] F) ∘ₗ (e.symm : F →ₗ[ℝ] ℝ × E))
  have hmax : ∀ x, φ x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ S := fun x =>
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) x
  have hsymm : ∀ x, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ x).symm (φ x).target := fun x =>
    contMDiffOn_symm_of_mem_maximalAtlas (hmax x)
  have hψ : ∀ x, ContDiffOn ℝ ∞ (ψ x) (φ x).target := by
    intro x
    rw [← contMDiffOn_iff_contDiffOn]
    exact (contMDiff_coe_sphere (m := ∞) (n := q + 2)).comp_contMDiffOn (hsymm x)
  have hψd : ∀ x w, w ∈ (φ x).target → DifferentiableAt ℝ (ψ x) w := fun x w hw =>
    ((hψ x).contDiffAt ((φ x).open_target.mem_nhds hw)).differentiableAt (by simp)
  have hsymmd : ∀ x w, w ∈ (φ x).target → MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ x).symm w :=
    fun x w hw => ((hsymm x).contMDiffAt ((φ x).open_target.mem_nhds hw)).mdifferentiableAt
      (by simp)
  have hinj : ∀ x y, y ∈ (φ x).source → Injective (M x y) := by
    intro x y hy
    have hw : φ x y ∈ (φ x).target := (φ x).map_source hy
    have hval : (φ x).symm (φ x y) = y := (φ x).left_inv hy
    have horth : ∀ v, ⟪(y : F), fderiv ℝ (ψ x) (φ x y) v⟫ = 0 := by
      intro v
      have hconst : (fun w => ‖ψ x w‖ ^ 2) = fun _ => (1 : ℝ) := by
        funext w
        have h1 : ‖((φ x).symm w : F)‖ = 1 := mem_sphere_zero_iff_norm.mp ((φ x).symm w).2
        change ‖((φ x).symm w : F)‖ ^ 2 = 1
        rw [h1, one_pow]
      have h₁ := (hψd x _ hw).hasFDerivAt.norm_sq
      rw [hconst] at h₁
      have h₂ := DFunLike.congr_fun (h₁.unique (hasFDerivAt_const (1 : ℝ) (φ x y))) v
      have h₃ : ψ x (φ x y) = (y : F) := congrArg Subtype.val hval
      simpa [h₃] using h₂
    have hD : Injective (fderiv ℝ (ψ x) (φ x y)) := by
      have hsphere : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (Subtype.val : S → F)
          ((φ x).symm (φ x y))) := fun a b h =>
        injective_mvfderiv_subtypeVal_sphere (n := q + 2) ((φ x).symm (φ x y))
          (congrArg (NormedSpace.fromTangentSpace _) h)
      have hchart : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ x).symm (φ x y)) := by
        have h₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ x) ((φ x).symm (φ x y)) := by
          rw [hval]
          exact ((contMDiffOn_of_mem_maximalAtlas (hmax x)).contMDiffAt
            ((φ x).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
        have h₂ := h₁.hasMFDerivAt.comp (φ x y) (hsymmd x _ hw).hasMFDerivAt
        have h₃ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ x ∘ (φ x).symm) (φ x y)
            (ContinuousLinearMap.id ℝ E) :=
          (hasMFDerivAt_id (φ x y)).congr_of_eventuallyEq
            ((φ x).eventually_right_inverse hw)
        have h₄ := hasMFDerivAt_unique h₂ h₃
        exact LeftInverse.injective (g := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ x) ((φ x).symm (φ x y)))
          fun v => DFunLike.congr_fun h₄ v
      have hcomp : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (ψ x) (φ x y)) := by
        have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ((Subtype.val : S → F) ∘ (φ x).symm) (φ x y) =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (Subtype.val : S → F) ((φ x).symm (φ x y))).comp
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ x).symm (φ x y)) :=
          mfderiv_comp (φ x y)
            ((contMDiff_coe_sphere (m := ∞) (n := q + 2)).mdifferentiableAt (by simp))
            (hsymmd x _ hw)
        change Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) ((Subtype.val : S → F) ∘ (φ x).symm) (φ x y))
        rw [h]
        exact hsphere.comp hchart
      rw [mfderiv_eq_fderiv] at hcomp
      exact hcomp
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    have hp' : p.1 • (y : F) + fderiv ℝ (ψ x) (φ x y) p.2 = 0 := hp
    have h₁ : p.1 = 0 := by
      have := congrArg (fun z => ⟪(y : F), z⟫) hp'
      simpa [inner_add_right, inner_smul_right, horth, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp y.2] using this
    rw [h₁, zero_smul, zero_add] at hp'
    exact Prod.ext h₁ (hD (hp'.trans (map_zero _).symm))
  have hne : ∀ x y, y ∈ (φ x).source → δ x y ≠ 0 := by
    intro x y hy h
    have hker : Injective ((M x y : ℝ × E →ₗ[ℝ] F) ∘ₗ (e.symm : F →ₗ[ℝ] ℝ × E)) :=
      (hinj x y hy).comp e.symm.injective
    exact (LinearEquiv.ofInjectiveEndo _ hker).isUnit_det'.ne_zero h
  have hcont : ∀ x, ContinuousOn (δ x) (φ x).source := by
    intro x
    have hD : ContinuousOn (fun y => fderiv ℝ (ψ x) (φ x y)) (φ x).source :=
      ((hψ x).continuousOn_fderiv_of_isOpen (φ x).open_target (by simp)).comp (φ x).continuousOn
        (φ x).mapsTo
    have hM : ContinuousOn (M x) (φ x).source := by
      have h₁ : Continuous fun y : S => (ContinuousLinearMap.id ℝ ℝ).smulRight (y : F) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ F (ContinuousLinearMap.id ℝ ℝ)).continuous.comp
          continuous_subtype_val
      have h₂ : ContinuousOn (fun y : S => ((ContinuousLinearMap.id ℝ ℝ).smulRight (y : F)).comp
          (ContinuousLinearMap.fst ℝ ℝ E) + (fderiv ℝ (ψ x) (φ x y)).comp
          (ContinuousLinearMap.snd ℝ ℝ E)) (φ x).source :=
        (h₁.continuousOn.clm_comp continuousOn_const).add (hD.clm_comp continuousOn_const)
      exact h₂.congr fun _ _ => rfl
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (hM.clm_comp (continuousOn_const (c := (e.symm : F →L[ℝ] ℝ × E))))
  have htrans : ∀ x y z, z ∈ (φ x).source → z ∈ (φ y).source →
      δ x z = δ y z * LinearMap.det (fderiv ℝ (φ y ∘ (φ x).symm) (φ x z) : E →ₗ[ℝ] E) ∧
      LinearMap.det (fderiv ℝ (φ y ∘ (φ x).symm) (φ x z) : E →ₗ[ℝ] E) *
        LinearMap.det (fderiv ℝ (φ x ∘ (φ y).symm) (φ y z) : E →ₗ[ℝ] E) = 1 := by
    intro x y z hx hy
    have hwx : φ x z ∈ (φ x).target := (φ x).map_source hx
    have hwy : φ y z ∈ (φ y).target := (φ y).map_source hy
    have hτ : ∀ (x y : S), z ∈ (φ x).source → z ∈ (φ y).source →
        DifferentiableAt ℝ (φ y ∘ (φ x).symm) (φ x z) := by
      intro x y hx hy
      have h₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ y) ((φ x).symm (φ x z)) := by
        rw [(φ x).left_inv hx]
        exact (contMDiffOn_of_mem_maximalAtlas (hmax y)).contMDiffAt
          ((φ y).open_source.mem_nhds hy)
      have h₂ := (hsymm x).contMDiffAt ((φ x).open_target.mem_nhds ((φ x).map_source hx))
      exact (contMDiffAt_iff_contDiffAt.mp (h₁.comp _ h₂)).differentiableAt (by simp)
    have hback : (φ y ∘ (φ x).symm) (φ x z) = φ y z := by
      change φ y ((φ x).symm (φ x z)) = φ y z
      rw [(φ x).left_inv hx]
    have hev : ψ x =ᶠ[𝓝 (φ x z)] ψ y ∘ (φ y ∘ (φ x).symm) := by
      have hcontsymm : ContinuousAt (φ x).symm (φ x z) := (φ x).continuousAt_symm hwx
      have hmem : ∀ᶠ w in 𝓝 (φ x z), (φ x).symm w ∈ (φ y).source := by
        refine hcontsymm.preimage_mem_nhds ((φ y).open_source.mem_nhds ?_)
        rwa [(φ x).left_inv hx]
      filter_upwards [hmem] with w hw
      change ((φ x).symm w : F) = ((φ y).symm (φ y ((φ x).symm w)) : F)
      rw [(φ y).left_inv hw]
    have hD : fderiv ℝ (ψ x) (φ x z) =
        (fderiv ℝ (ψ y) (φ y z)).comp (fderiv ℝ (φ y ∘ (φ x).symm) (φ x z)) := by
      rw [hev.fderiv_eq, fderiv_comp _ (hback ▸ hψd y _ hwy) (hτ x y hx hy), hback]
    have hinv : (fderiv ℝ (φ x ∘ (φ y).symm) (φ y z)).comp
        (fderiv ℝ (φ y ∘ (φ x).symm) (φ x z)) = ContinuousLinearMap.id ℝ E := by
      have h₁ : (φ x ∘ (φ y).symm) ∘ (φ y ∘ (φ x).symm) =ᶠ[𝓝 (φ x z)] id := by
        have hcontsymm : ContinuousAt (φ x).symm (φ x z) := (φ x).continuousAt_symm hwx
        have hmem : ∀ᶠ w in 𝓝 (φ x z), (φ x).symm w ∈ (φ y).source := by
          refine hcontsymm.preimage_mem_nhds ((φ y).open_source.mem_nhds ?_)
          rwa [(φ x).left_inv hx]
        filter_upwards [hmem, (φ x).open_target.mem_nhds hwx] with w hw hw'
        change φ x ((φ y).symm (φ y ((φ x).symm w))) = w
        rw [(φ y).left_inv hw, (φ x).right_inv hw']
      have h₂ := h₁.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (hback ▸ hτ y x hy hx) (hτ x y hx hy), hback, fderiv_id] at h₂
      exact h₂
    constructor
    · have hM : (M x z : ℝ × E →ₗ[ℝ] F) = (M y z : ℝ × E →ₗ[ℝ] F) ∘ₗ
          LinearMap.prodMap LinearMap.id
            (fderiv ℝ (φ y ∘ (φ x).symm) (φ x z) : E →ₗ[ℝ] E) := by
        refine LinearMap.ext fun p => ?_
        change p.1 • (z : F) + fderiv ℝ (ψ x) (φ x z) p.2 =
          p.1 • (z : F) + fderiv ℝ (ψ y) (φ y z) (fderiv ℝ (φ y ∘ (φ x).symm) (φ x z) p.2)
        rw [hD]
        rfl
      set T : E →ₗ[ℝ] E := (fderiv ℝ (φ y ∘ (φ x).symm) (φ x z) : E →ₗ[ℝ] E) with hT
      have hsplit : (M x z : ℝ × E →ₗ[ℝ] F) ∘ₗ (e.symm : F →ₗ[ℝ] ℝ × E) =
          ((M y z : ℝ × E →ₗ[ℝ] F) ∘ₗ (e.symm : F →ₗ[ℝ] ℝ × E)) ∘ₗ
            ((e : (ℝ × E) →ₗ[ℝ] F) ∘ₗ LinearMap.prodMap LinearMap.id T ∘ₗ
              (e.symm : F →ₗ[ℝ] ℝ × E)) := by
        rw [hM]
        refine LinearMap.ext fun v => ?_
        simp
      change LinearMap.det _ = LinearMap.det _ * _
      rw [hsplit, LinearMap.det_comp]
      congr 1
      have hconj := LinearMap.det_conj (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) T)
        e.toLinearEquiv
      refine hconj.trans ?_
      rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    · have h := congrArg (fun L : E →L[ℝ] E => LinearMap.det (L : E →ₗ[ℝ] E)) hinv
      simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        ContinuousLinearMap.coe_id, LinearMap.det_id] at h
      rw [mul_comm]
      exact h
  have hself : ∀ y : S, y ∈ (φ y).source := fun y => mem_chart_source E y
  have hsignne : ∀ y : S, SignType.sign (δ y y) ≠ 0 := fun y => by
    rw [Ne, sign_eq_zero_iff]
    exact hne y y (hself y)
  have hunit : ∀ t : SignType, t ≠ 0 → IsUnit ((t : SignType) : ℤ) := by
    intro t ht
    cases t
    · exact absurd rfl ht
    · exact isUnit_one.neg
    · exact isUnit_one
  refine ⟨⟨fun y => (hunit _ (hsignne y)).unit, fun x => ?_⟩⟩
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ (φ x).source ∧ SignType.sign (δ x y) = SignType.sign (δ x x) := by
    have h₁ : ∀ᶠ y in 𝓝 x, y ∈ (φ x).source := (φ x).open_source.mem_nhds (hself x)
    have h₂ : ContinuousAt (δ x) x := (hcont x).continuousAt ((φ x).open_source.mem_nhds (hself x))
    have h₃ : ContinuousAt (SignType.sign : ℝ → SignType) (δ x x) := by
      rcases lt_or_gt_of_ne (hne x x (hself x)) with h | h
      · exact continuousAt_sign_of_neg h
      · exact continuousAt_sign_of_pos h
    have h₄ : ∀ᶠ y in 𝓝 x, SignType.sign (δ x y) = SignType.sign (δ x x) :=
      (h₃.comp h₂).tendsto.eventually
        ((isOpen_discrete {SignType.sign (δ x x)}).mem_nhds rfl)
    exact h₁.and h₄
  filter_upwards [hnear] with y hy
  obtain ⟨hyx, hsign⟩ := hy
  obtain ⟨hmul, hinv⟩ := htrans x y y hyx (hself y)
  have hm : (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y) =
      fderiv ℝ (φ x ∘ (φ y).symm) (φ y y) := by
    have hdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ x) y :=
      ((contMDiffOn_of_mem_maximalAtlas (hmax x)).contMDiffAt
        ((φ x).open_source.mem_nhds hyx)).mdifferentiableAt (by simp)
    refine hdiff.mfderiv.trans ?_
    change fderivWithin ℝ (φ x ∘ (φ y).symm) (range id) (φ y y) = _
    rw [range_id, fderivWithin_univ]
  change ((SignType.sign (δ y y)) : ℤ) = ((SignType.sign (δ x x)) : ℤ) *
    ((SignType.sign (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y).det : SignType) : ℤ)
  rw [hm, ← hsign, ← SignType.coe_mul, ← sign_mul]
  have hfin : δ y y = δ x y * LinearMap.det (fderiv ℝ (φ x ∘ (φ y).symm) (φ y y) : E →ₗ[ℝ] E) := by
    rw [hmul, mul_assoc, hinv, mul_one]
  exact congrArg (fun r : ℝ => ((SignType.sign r : SignType) : ℤ)) hfin

end Novikov.SmoothCobordism.Slide
