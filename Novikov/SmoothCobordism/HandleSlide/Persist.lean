module

public import Novikov.SmoothCobordism.Whitney.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open Whitney

variable {EV EM EN V M N : Type*}
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]

theorem mdifferentiableAt_chart_of_mem {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {x y : X}
    (h : y ∈ (chartAt E x).source) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y :=
  mdifferentiableAt_atlas (chart_mem_atlas E x) h

theorem mdifferentiableAt_chart_symm_of_mem {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {x : X} {u : E}
    (h : u ∈ (chartAt E x).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm u :=
  mdifferentiableAt_atlas_symm (chart_mem_atlas E x) h

theorem sign_det_chart_symm {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {x y : X} (h : y ∈ (chartAt E x).source) :
    SignType.sign (show E →L[ℝ] E from
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (chartAt E x y)).det =
      SignType.sign (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) y).det := by
  set φ := chartAt E x with hφ
  have hu : φ y ∈ φ.target := φ.map_source h
  have hy : φ.symm (φ y) = y := φ.left_inv h
  have h₁ := (mdifferentiableAt_chart_of_mem (E := E) (x := x) (y := y) h).hasMFDerivAt
  have h₂ := (mdifferentiableAt_chart_symm_of_mem (E := E) (x := x) (u := φ y) hu).hasMFDerivAt
  rw [← hφ] at h₁ h₂
  have h₃ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (φ.symm (φ y))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y) := by
    rw [hy]
    exact h₁
  have h₄ := h₃.comp (φ y) h₂
  have h₅ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ φ.symm) (φ y) (ContinuousLinearMap.id ℝ E) :=
    (hasMFDerivAt_id (φ y)).congr_of_eventuallyEq (by
      filter_upwards [φ.open_target.mem_nhds hu] with z hz
      exact φ.right_inv hz)
  have h₆ := hasMFDerivAt_unique h₄ h₅
  set A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y with hA
  set B : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ y) with hB
  have h₇ : A.comp B = ContinuousLinearMap.id ℝ E := h₆
  have h₈ : A.det * B.det = 1 := by
    have := congrArg (fun T : E →L[ℝ] E => LinearMap.det (T : E →ₗ[ℝ] E)) h₇
    change LinearMap.det ((A : E →ₗ[ℝ] E) ∘ₗ (B : E →ₗ[ℝ] E)) =
      LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) at this
    rw [LinearMap.det_comp, LinearMap.det_id] at this
    exact this
  have h₉ := congrArg SignType.sign h₈
  rw [sign_mul, sign_one] at h₉
  have key : ∀ a b : SignType, a * b = 1 → b = a := by decide
  exact key _ _ h₉

omit [FiniteDimensional ℝ EV] in
theorem det_crossing_change (e : (EM × EN) ≃L[ℝ] EV) (C : EV →L[ℝ] EV) (A : EM × EN →L[ℝ] EV)
    (a : EM →L[ℝ] EM) (b : EN →L[ℝ] EN) :
    LinearMap.det (((C.comp (A.comp (a.prodMap b))) : EM × EN →ₗ[ℝ] EV) ∘ₗ
        (e.symm : EV →ₗ[ℝ] EM × EN)) =
      C.det * LinearMap.det ((A : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) *
        (a.det * b.det) := by
  have h : ((C.comp (A.comp (a.prodMap b))) : EM × EN →ₗ[ℝ] EV) ∘ₗ
        (e.symm : EV →ₗ[ℝ] EM × EN) =
      (C : EV →ₗ[ℝ] EV) ∘ₗ (((A : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) ∘ₗ
        ((e.toLinearEquiv : EM × EN →ₗ[ℝ] EV) ∘ₗ
          ((a : EM →ₗ[ℝ] EM).prodMap (b : EN →ₗ[ℝ] EN)) ∘ₗ
          (e.toLinearEquiv.symm : EV →ₗ[ℝ] EM × EN))) := by
    refine LinearMap.ext fun v => ?_
    change C (A (a.prodMap b (e.symm v))) =
      C (A (e.symm (e (a.prodMap b (e.symm v)))))
    rw [e.symm_apply_apply]
  rw [h, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_prodMap,
    mul_assoc]

theorem exists_local_persistence (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M)
    {j : N → V} (oN : NormalOrientation EN 𝓘(ℝ, EV) j) {G : ℝ → M → V}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, EV) ∞ (uncurry G))
    (hj : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j) (htr : IsTransverse EM EN 𝓘(ℝ, EV) (G 0) j)
    {x₀ : M} {y₀ : N} (h₀ : G 0 x₀ = j y₀) :
    ∃ U : Set (ℝ × M × N), IsOpen U ∧ (0, x₀, y₀) ∈ U ∧ ∃ κ : ℝ → M × N, κ 0 = (x₀, y₀) ∧
      (∀ᶠ μ in 𝓝 (0 : ℝ), ContinuousAt κ μ ∧ G μ (κ μ).1 = j (κ μ).2 ∧
        intersectionSign e oM oN (G μ) (κ μ).1 (κ μ).2 =
          intersectionSign e oM oN (G 0) x₀ y₀ ∧
        Surjective (crossingDerivative EM EN 𝓘(ℝ, EV) (G μ) j (κ μ).1 (κ μ).2)) ∧
      ∀ μ x y, (μ, x, y) ∈ U → G μ x = j y → (x, y) = κ μ := by
  have := FiniteDimensional.complete ℝ EM
  have := FiniteDimensional.complete ℝ EN
  have := FiniteDimensional.complete ℝ EV
  set φ := chartAt EM x₀ with hφ
  set ψ := chartAt EN y₀ with hψ
  set χ := chartAt EV (j y₀) with hχ
  set O : Set (ℝ × EM × EN) := {w | w.2.1 ∈ φ.target ∧ w.2.2 ∈ ψ.target ∧
    G w.1 (φ.symm w.2.1) ∈ χ.source ∧ j (ψ.symm w.2.2) ∈ χ.source} with hO
  set F₁ : ℝ × EM → EV := fun p => χ (G p.1 (φ.symm p.2)) with hF₁
  set F₂ : EN → EV := fun v => χ (j (ψ.symm v)) with hF₂
  set Φ : ℝ × EM × EN → ℝ × EV := fun w => (w.1, F₁ (w.1, w.2.1) - F₂ w.2.2) with hΦ
  have hF₁s : ∀ p : ℝ × EM, p.2 ∈ φ.target → G p.1 (φ.symm p.2) ∈ χ.source →
      ContDiffAt ℝ ∞ F₁ p := by
    intro p hp hs
    have h₁ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, EM)) (𝓘(ℝ).prod 𝓘(ℝ, EM)) ∞
        (fun z : ℝ × EM => (z.1, φ.symm z.2)) p :=
      contMDiffAt_fst.prodMk (ContMDiffAt.comp p
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EM)) (n := ∞) (x := x₀)).contMDiffAt
          (φ.open_target.mem_nhds hp)) contMDiffAt_snd)
    have h₂ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, EV) ∞
        (fun z : ℝ × EM => G z.1 (φ.symm z.2)) p :=
      (hG.contMDiffAt (x := (p.1, φ.symm p.2))).comp p h₁
    have h₃ : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, EV) ∞ F₁ p :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := j y₀)).contMDiffAt
        (χ.open_source.mem_nhds hs)).comp p h₂
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h₃
    exact h₃.contDiffAt
  have hF₂s : ∀ v : EN, v ∈ ψ.target → j (ψ.symm v) ∈ χ.source → ContDiffAt ℝ ∞ F₂ v := by
    intro v hv hs
    have h₁ := (hj.contMDiffAt (x := ψ.symm v)).comp v
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EN)) (n := ∞) (x := y₀)).contMDiffAt
        (ψ.open_target.mem_nhds hv))
    exact (((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := j y₀)).contMDiffAt
      (χ.open_source.mem_nhds hs)).comp v h₁).contDiffAt
  have hOo : IsOpen O := by
    have h₁ : IsOpen {w : ℝ × EM × EN | w.2.1 ∈ φ.target} :=
      φ.open_target.preimage (continuous_fst.comp continuous_snd)
    have h₂ : IsOpen {w : ℝ × EM × EN | w.2.2 ∈ ψ.target} :=
      ψ.open_target.preimage (continuous_snd.comp continuous_snd)
    have h₃ : IsOpen ({w : ℝ × EM × EN | w.2.1 ∈ φ.target} ∩
        (fun w => G w.1 (φ.symm w.2.1)) ⁻¹' χ.source) := by
      refine ContinuousOn.isOpen_inter_preimage ?_ h₁ χ.open_source
      exact hG.continuous.comp_continuousOn (continuousOn_fst.prodMk
        (φ.continuousOn_symm.comp (continuous_fst.comp continuous_snd).continuousOn
          fun _ h => h))
    have h₄ : IsOpen ({w : ℝ × EM × EN | w.2.2 ∈ ψ.target} ∩
        (fun w => j (ψ.symm w.2.2)) ⁻¹' χ.source) := by
      refine ContinuousOn.isOpen_inter_preimage ?_ h₂ χ.open_source
      exact hj.continuous.comp_continuousOn
        (ψ.continuousOn_symm.comp (continuous_snd.comp continuous_snd).continuousOn fun _ h => h)
    have e₁ : O = ({w : ℝ × EM × EN | w.2.1 ∈ φ.target} ∩
          (fun w => G w.1 (φ.symm w.2.1)) ⁻¹' χ.source) ∩
        ({w : ℝ × EM × EN | w.2.2 ∈ ψ.target} ∩ (fun w => j (ψ.symm w.2.2)) ⁻¹' χ.source) := by
      ext w
      exact ⟨fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩,
        fun h => ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩⟩
    rw [e₁]
    exact h₃.inter h₄
  have hΦs : ContDiffOn ℝ ∞ Φ O := by
    intro w hw
    refine ContDiffAt.contDiffWithinAt (contDiffAt_fst.prodMk (ContDiffAt.sub ?_ ?_))
    · have hg : ContDiffAt ℝ ∞ (fun z : ℝ × EM × EN => (z.1, z.2.1)) w :=
        contDiffAt_fst.prodMk contDiffAt_snd.fst
      exact ContDiffAt.comp (g := F₁) (f := fun z : ℝ × EM × EN => (z.1, z.2.1)) w
        (hF₁s (w.1, w.2.1) hw.1 hw.2.2.1) hg
    · have hg : ContDiffAt ℝ ∞ (fun z : ℝ × EM × EN => z.2.2) w := contDiffAt_snd.snd
      exact ContDiffAt.comp (g := F₂) (f := fun z : ℝ × EM × EN => z.2.2) w
        (hF₂s w.2.2 hw.2.1 hw.2.2.2) hg
  set D : ℝ × EM × EN → EM × EN →L[ℝ] EV := fun w =>
    (((ContinuousLinearMap.snd ℝ ℝ EV).comp (fderiv ℝ Φ w)).comp
      ((ContinuousLinearMap.inr ℝ ℝ (EM × EN)).comp (ContinuousLinearMap.inl ℝ EM EN))).coprod
    (-(((ContinuousLinearMap.snd ℝ ℝ EV).comp (fderiv ℝ Φ w)).comp
      ((ContinuousLinearMap.inr ℝ ℝ (EM × EN)).comp (ContinuousLinearMap.inr ℝ EM EN))))
    with hD
  have hDl : ∀ w ∈ O, ∀ du : EM, D w (du, 0) = fderiv ℝ (fun u => F₁ (w.1, u)) w.2.1 du := by
    intro w hw du
    have hd := ((hΦs.contDiffAt (hOo.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have hi : HasFDerivAt (fun u : EM => ((w.1, u, w.2.2) : ℝ × EM × EN))
        ((ContinuousLinearMap.inr ℝ ℝ (EM × EN)).comp (ContinuousLinearMap.inl ℝ EM EN)) w.2.1 := by
      have h : HasFDerivAt (fun u : EM => ((w.1, u, w.2.2) : ℝ × EM × EN))
          ((0 : EM →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ EM).prod (0 : EM →L[ℝ] EN))) w.2.1 :=
        (hasFDerivAt_const w.1 w.2.1).prodMk
          ((hasFDerivAt_id w.2.1).prodMk (hasFDerivAt_const w.2.2 w.2.1))
      exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
    have hc := ((ContinuousLinearMap.snd ℝ ℝ EV).hasFDerivAt.comp w.2.1 (hd.comp w.2.1 hi))
    have hF : DifferentiableAt ℝ (fun u => F₁ (w.1, u)) w.2.1 :=
      ((hF₁s (w.1, w.2.1) hw.1 hw.2.2.1).comp w.2.1
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have h' : HasFDerivAt (fun u => F₁ (w.1, u) - F₂ w.2.2)
        (fderiv ℝ (fun u => F₁ (w.1, u)) w.2.1) w.2.1 := hF.hasFDerivAt.sub_const _
    have := DFunLike.congr_fun (hc.unique h') du
    refine Eq.trans ?_ this
    change (fderiv ℝ Φ w (0, du, 0)).2 + -(fderiv ℝ Φ w (0, 0, 0)).2 = (fderiv ℝ Φ w (0, du, 0)).2
    rw [show ((0, 0, 0) : ℝ × EM × EN) = 0 from rfl, map_zero, Prod.snd_zero, neg_zero, add_zero]
  have hDr : ∀ w ∈ O, ∀ dv : EN, D w (0, dv) = fderiv ℝ F₂ w.2.2 dv := by
    intro w hw dv
    have hd := ((hΦs.contDiffAt (hOo.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
    have hi : HasFDerivAt (fun v : EN => ((w.1, w.2.1, v) : ℝ × EM × EN))
        ((ContinuousLinearMap.inr ℝ ℝ (EM × EN)).comp (ContinuousLinearMap.inr ℝ EM EN)) w.2.2 := by
      have h : HasFDerivAt (fun v : EN => ((w.1, w.2.1, v) : ℝ × EM × EN))
          ((0 : EN →L[ℝ] ℝ).prod ((0 : EN →L[ℝ] EM).prod (ContinuousLinearMap.id ℝ EN))) w.2.2 :=
        (hasFDerivAt_const w.1 w.2.2).prodMk
          ((hasFDerivAt_const w.2.1 w.2.2).prodMk (hasFDerivAt_id w.2.2))
      exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
    have hc := ((ContinuousLinearMap.snd ℝ ℝ EV).hasFDerivAt.comp w.2.2 (hd.comp w.2.2 hi))
    have hF : DifferentiableAt ℝ F₂ w.2.2 :=
      (hF₂s w.2.2 hw.2.1 hw.2.2.2).differentiableAt (by simp)
    have h' : HasFDerivAt (fun v => F₁ (w.1, w.2.1) - F₂ v) (-(fderiv ℝ F₂ w.2.2)) w.2.2 :=
      hF.hasFDerivAt.const_sub _
    have := DFunLike.congr_fun (hc.unique h') dv
    change (fderiv ℝ Φ w (0, 0, 0)).2 + -(fderiv ℝ Φ w (0, 0, dv)).2 = fderiv ℝ F₂ w.2.2 dv
    have h'' : (fderiv ℝ Φ w (0, 0, dv)).2 = -(fderiv ℝ F₂ w.2.2 dv) := this
    rw [show ((0, 0, 0) : ℝ × EM × EN) = 0 from rfl, map_zero, Prod.snd_zero, zero_add, h'',
      neg_neg]
  have hkey : ∀ w ∈ O, G w.1 (φ.symm w.2.1) = j (ψ.symm w.2.2) →
      D w = (show EV →L[ℝ] EV from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j (ψ.symm w.2.2))).comp
        ((crossingDerivative EM EN 𝓘(ℝ, EV) (G w.1) j (φ.symm w.2.1) (ψ.symm w.2.2)).comp
          ((show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) φ.symm w.2.1).prodMap
            (show EN →L[ℝ] EN from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) ψ.symm w.2.2))) := by
    intro w hw hxy
    set x := φ.symm w.2.1 with hx
    set y := ψ.symm w.2.2 with hy
    set C : EV →L[ℝ] EV := mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j y) with hC
    have hχd : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j y) :=
      mdifferentiableAt_chart_of_mem hw.2.2.2
    have hGx : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ (G w.1) :=
      hG.comp (contMDiff_const.prodMk contMDiff_id)
    have hl : ∀ du : EM, fderiv ℝ (fun u => F₁ (w.1, u)) w.2.1 du =
        C ((show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) (G w.1) x)
          ((show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) φ.symm w.2.1) du)) := by
      intro du
      have h₁ := (mdifferentiableAt_chart_symm_of_mem (E := EM) (x := x₀) hw.1).hasMFDerivAt
      have h₂ := (hGx.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
      have h₃ : HasMFDerivAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (G w.1 x)
          (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j y)) := by
        rw [hxy]
        exact hχd.hasMFDerivAt
      have h₄ := h₃.comp w.2.1 (h₂.comp w.2.1 h₁)
      exact DFunLike.congr_fun (mfderiv_eq_fderiv.symm.trans h₄.mfderiv) du
    have hr : ∀ dv : EN, fderiv ℝ F₂ w.2.2 dv =
        C ((show EN →L[ℝ] EV from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EV) j y)
          ((show EN →L[ℝ] EN from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) ψ.symm w.2.2) dv)) := by
      intro dv
      have h₁ := (mdifferentiableAt_chart_symm_of_mem (E := EN) (x := y₀) hw.2.1).hasMFDerivAt
      have h₂ := (hj.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt
      have h₄ := hχd.hasMFDerivAt.comp w.2.2 (h₂.comp w.2.2 h₁)
      exact DFunLike.congr_fun (mfderiv_eq_fderiv.symm.trans h₄.mfderiv) dv
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = (v.1, 0) + (0, v.2) := by simp
    conv_lhs => rw [hv, map_add, hDl w hw, hDr w hw, hl, hr]
    exact (map_add C _ _).symm
  set w₀ : ℝ × EM × EN := (0, φ x₀, ψ y₀) with hw₀
  have hx₀ : φ.symm (φ x₀) = x₀ := φ.left_inv (mem_chart_source _ _)
  have hy₀ : ψ.symm (ψ y₀) = y₀ := ψ.left_inv (mem_chart_source _ _)
  have hw₀O : w₀ ∈ O := by
    refine ⟨φ.map_source (mem_chart_source _ _), ψ.map_source (mem_chart_source _ _), ?_, ?_⟩
    · change G 0 (φ.symm (φ x₀)) ∈ χ.source
      rw [hx₀, h₀]
      exact mem_chart_source _ _
    · change j (ψ.symm (ψ y₀)) ∈ χ.source
      rw [hy₀]
      exact mem_chart_source _ _
  have hdim : finrank ℝ (EM × EN) = finrank ℝ EV := e.toLinearEquiv.finrank_eq
  have hsurj₀ : Surjective (D w₀) := by
    have h := hkey w₀ hw₀O (by
      change G 0 (φ.symm (φ x₀)) = j (ψ.symm (ψ y₀))
      rw [hx₀, hy₀, h₀])
    have ha : Surjective (show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) φ.symm w₀.2.1) :=
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, EM))
        (chart_mem_atlas EM x₀ : φ ∈ atlas EM M)).symm.mfderiv_surjective hw₀O.1
    have hb : Surjective (show EN →L[ℝ] EN from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) ψ.symm w₀.2.2) :=
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, EN))
        (chart_mem_atlas EN y₀ : ψ ∈ atlas EN N)).symm.mfderiv_surjective hw₀O.2.1
    have hC : Surjective (show EV →L[ℝ] EV from
        mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j (ψ.symm w₀.2.2))) :=
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, EV))
        (chart_mem_atlas EV (j y₀) : χ ∈ atlas EV V)).mfderiv_surjective hw₀O.2.2.2
    have hA : Surjective (crossingDerivative EM EN 𝓘(ℝ, EV) (G w₀.1) j (φ.symm w₀.2.1)
        (ψ.symm w₀.2.2)) := by
      change Surjective (crossingDerivative EM EN 𝓘(ℝ, EV) (G 0) j (φ.symm (φ x₀))
        (ψ.symm (ψ y₀)))
      rw [hx₀, hy₀]
      exact htr x₀ y₀ h₀
    rw [h]
    exact hC.comp (hA.comp (Prod.map_surjective.mpr ⟨ha, hb⟩))
  have hinj₀ : Injective (D w₀) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D w₀ : EM × EN →ₗ[ℝ] EV)) hdim).mpr hsurj₀
  have hfd₀ := ((hΦs.contDiffAt (hOo.mem_nhds hw₀O)).differentiableAt (by simp)).hasFDerivAt
  have hfst : ∀ z : ℝ × EM × EN, (fderiv ℝ Φ w₀ z).1 = z.1 := by
    intro z
    have h₁ := (ContinuousLinearMap.fst ℝ ℝ EV).hasFDerivAt.comp w₀ hfd₀
    have h₂ : HasFDerivAt (fun w : ℝ × EM × EN => w.1) (ContinuousLinearMap.fst ℝ ℝ (EM × EN))
        w₀ := hasFDerivAt_fst
    exact DFunLike.congr_fun (h₁.unique h₂) z
  have hfinj : Injective (fderiv ℝ Φ w₀ : ℝ × EM × EN →ₗ[ℝ] ℝ × EV) := by
    refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
    have h₁ : z.1 = 0 := by
      rw [← hfst z]
      exact congrArg Prod.fst hz
    have h₂ : D w₀ (z.2.1, -z.2.2) = 0 := by
      have h₃ : z = (0, z.2.1, 0) + (0, 0, z.2.2) := by
        refine Prod.ext ?_ ?_
        · simp [h₁]
        · simp
      have h₄ : D w₀ (z.2.1, -z.2.2) = (fderiv ℝ Φ w₀ (0, z.2.1, 0)).2 +
          (fderiv ℝ Φ w₀ (0, 0, z.2.2)).2 := by
        change (fderiv ℝ Φ w₀ (0, z.2.1, 0)).2 + -(fderiv ℝ Φ w₀ (0, 0, -z.2.2)).2 = _
        have h₅ : ((0, 0, -z.2.2) : ℝ × EM × EN) = -(0, 0, z.2.2) := by simp
        rw [h₅, map_neg, Prod.snd_neg, neg_neg]
      rw [h₄, ← Prod.snd_add, ← map_add, ← h₃]
      exact congrArg Prod.snd hz
    have h₃ : (z.2.1, -z.2.2) = (0 : EM × EN) := hinj₀ (h₂.trans (map_zero _).symm)
    exact Prod.ext h₁ (Prod.ext (Prod.ext_iff.mp h₃).1 (neg_eq_zero.mp (Prod.ext_iff.mp h₃).2))
  have hfdim : finrank ℝ (ℝ × EM × EN) = finrank ℝ (ℝ × EV) := by
    rw [finrank_prod, finrank_prod (R := ℝ) (M := ℝ) (M' := EV), hdim]
  set f' : (ℝ × EM × EN) ≃L[ℝ] ℝ × EV :=
    (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ Φ w₀ : ℝ × EM × EN →ₗ[ℝ] ℝ × EV) hfinj
      hfdim).toContinuousLinearEquiv with hf'
  have hf'd : HasFDerivAt Φ (f' : ℝ × EM × EN →L[ℝ] ℝ × EV) w₀ := by
    refine hfd₀.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    rfl
  have hΦa : ContDiffAt ℝ ∞ Φ w₀ := hΦs.contDiffAt (hOo.mem_nhds hw₀O)
  set Θ := (hΦa.toOpenPartialHomeomorph Φ hf'd (by simp)).restrOpen O hOo with hΘ
  have hΘc : (Θ : ℝ × EM × EN → ℝ × EV) = Φ := hΦa.toOpenPartialHomeomorph_coe hf'd (by simp)
  have hw₀Θ : w₀ ∈ Θ.source :=
    ⟨hΦa.mem_toOpenPartialHomeomorph_source hf'd (by simp), hw₀O⟩
  have hΘO : Θ.source ⊆ O := fun w hw => hw.2
  have hΦ₀ : Φ w₀ = (0, 0) := by
    refine Prod.ext rfl ?_
    change χ (G 0 (φ.symm (φ x₀))) - χ (j (ψ.symm (ψ y₀))) = 0
    rw [hx₀, hy₀, h₀, sub_self]
  have h0t : ((0, 0) : ℝ × EV) ∈ Θ.target := by
    rw [← hΦ₀, ← hΘc]
    exact Θ.map_source hw₀Θ
  have h0s : Θ.symm (0, 0) = w₀ := by
    rw [← hΦ₀, ← hΘc]
    exact Θ.left_inv hw₀Θ
  set w : ℝ → ℝ × EM × EN := fun μ => Θ.symm (μ, 0) with hw
  have hw0 : w 0 = w₀ := h0s
  have hpair : Continuous fun μ : ℝ => ((μ, 0) : ℝ × EV) :=
    continuous_id.prodMk continuous_const
  have htar : ∀ᶠ μ in 𝓝 (0 : ℝ), ((μ, 0) : ℝ × EV) ∈ Θ.target :=
    hpair.continuousAt.preimage_mem_nhds (Θ.open_target.mem_nhds h0t)
  have hwc : ∀ μ, ((μ, 0) : ℝ × EV) ∈ Θ.target → ContinuousAt w μ := fun μ hμ =>
    ContinuousAt.comp (x := μ) (f := fun μ : ℝ => ((μ, 0) : ℝ × EV))
      (Θ.continuousAt_symm hμ) hpair.continuousAt
  have hwc₀ : ContinuousAt w 0 := hwc 0 h0t
  have hwsrc : ∀ μ, ((μ, 0) : ℝ × EV) ∈ Θ.target → w μ ∈ Θ.source := fun μ hμ =>
    Θ.map_target hμ
  have hwΦ : ∀ μ, ((μ, 0) : ℝ × EV) ∈ Θ.target → Φ (w μ) = (μ, 0) := fun μ hμ => by
    rw [← hΘc]
    exact Θ.right_inv hμ
  set κ : ℝ → M × N := fun μ => (φ.symm (w μ).2.1, ψ.symm (w μ).2.2) with hκ
  have hκ₀ : κ 0 = (x₀, y₀) := by
    change (φ.symm (w 0).2.1, ψ.symm (w 0).2.2) = _
    rw [hw0]
    exact Prod.ext hx₀ hy₀
  have hmeet : ∀ μ, ((μ, 0) : ℝ × EV) ∈ Θ.target → (w μ).1 = μ ∧
      G μ (κ μ).1 = j (κ μ).2 := by
    intro μ hμ
    have h₁ := hwΦ μ hμ
    have h₂ : (w μ).1 = μ := congrArg Prod.fst h₁
    have hO' := hΘO (hwsrc μ hμ)
    refine ⟨h₂, χ.injOn ?_ hO'.2.2.2 ?_⟩
    · have := hO'.2.2.1
      rwa [h₂] at this
    · have h₃ : χ (G (w μ).1 (φ.symm (w μ).2.1)) - χ (j (ψ.symm (w μ).2.2)) = 0 :=
        congrArg Prod.snd h₁
      rw [h₂] at h₃
      exact sub_eq_zero.mp h₃
  set δ : ℝ × EM × EN → ℝ := fun z =>
    LinearMap.det ((D z : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) with hδ
  have hDc : ContinuousOn D O := by
    have h₁ : ContinuousOn (fderiv ℝ Φ) O := hΦs.continuousOn_fderiv_of_isOpen hOo (by simp)
    have h₂ : Continuous fun T : ℝ × EM × EN →L[ℝ] ℝ × EV =>
        (((ContinuousLinearMap.snd ℝ ℝ EV).comp T).comp
          ((ContinuousLinearMap.inr ℝ ℝ (EM × EN)).comp
            (ContinuousLinearMap.inl ℝ EM EN))).coprod
        (-(((ContinuousLinearMap.snd ℝ ℝ EV).comp T).comp
          ((ContinuousLinearMap.inr ℝ ℝ (EM × EN)).comp (ContinuousLinearMap.inr ℝ EM EN)))) := by
      change Continuous fun T : ℝ × EM × EN →L[ℝ] ℝ × EV =>
        ((((ContinuousLinearMap.snd ℝ ℝ EV).comp T).comp
          ((ContinuousLinearMap.inr ℝ ℝ (EM × EN)).comp
            (ContinuousLinearMap.inl ℝ EM EN))).comp (ContinuousLinearMap.fst ℝ EM EN) +
        (-(((ContinuousLinearMap.snd ℝ ℝ EV).comp T).comp
          ((ContinuousLinearMap.inr ℝ ℝ (EM × EN)).comp
            (ContinuousLinearMap.inr ℝ EM EN)))).comp (ContinuousLinearMap.snd ℝ EM EN))
      exact (((continuous_const.clm_comp continuous_id).clm_comp continuous_const).clm_comp
        continuous_const).add (((continuous_const.clm_comp continuous_id).clm_comp
        continuous_const).neg.clm_comp continuous_const)
    exact h₂.comp_continuousOn h₁
  have hδc : ContinuousAt δ w₀ := by
    have h₁ : ContinuousAt D w₀ := hDc.continuousAt (hOo.mem_nhds hw₀O)
    have h₂ : ContinuousAt (fun z => (D z).comp (e.symm : EV →L[ℝ] EM × EN)) w₀ :=
      h₁.clm_comp continuousAt_const
    exact ContinuousAt.comp (x := w₀) (f := fun z => (D z).comp (e.symm : EV →L[ℝ] EM × EN))
      ContinuousLinearMap.continuous_det.continuousAt h₂
  have hδ₀ : δ w₀ ≠ 0 := by
    have h₁ : Injective (((D w₀ : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN))) :=
      hinj₀.comp e.symm.injective
    have h₂ := (LinearEquiv.ofInjectiveEndo _ h₁).isUnit_det'
    exact h₂.ne_zero
  have hsignδ : ∀ᶠ μ in 𝓝 (0 : ℝ), SignType.sign (δ (w μ)) = SignType.sign (δ w₀) := by
    have h₁ : ContinuousAt (δ ∘ w) 0 := by
      refine ContinuousAt.comp ?_ hwc₀
      rw [hw0]
      exact hδc
    have h₂ : δ (w 0) = δ w₀ := by rw [hw0]
    rcases lt_or_gt_of_ne hδ₀ with h | h
    · filter_upwards [h₁.eventually (gt_mem_nhds (h₂ ▸ h))] with μ hμ
      rw [sign_neg (show δ (w μ) < 0 from hμ), sign_neg h]
    · filter_upwards [h₁.eventually (lt_mem_nhds (h₂ ▸ h))] with μ hμ
      rw [sign_pos (show 0 < δ (w μ) from hμ), sign_pos h]
  have hκc : ∀ μ, ((μ, 0) : ℝ × EV) ∈ Θ.target → ContinuousAt κ μ := by
    intro μ hμ
    have hO' := hΘO (hwsrc μ hμ)
    refine ContinuousAt.prodMk ?_ ?_
    · exact ContinuousAt.comp (x := μ) (f := fun μ => (w μ).2.1) (φ.continuousAt_symm hO'.1)
        (continuousAt_fst.comp (continuousAt_snd.comp (hwc μ hμ)))
    · exact ContinuousAt.comp (x := μ) (f := fun μ => (w μ).2.2) (ψ.continuousAt_symm hO'.2.1)
        (continuousAt_snd.comp (continuousAt_snd.comp (hwc μ hμ)))
  have hκc₀ : ContinuousAt κ 0 := hκc 0 h0t
  have hx₁ : ∀ᶠ μ in 𝓝 (0 : ℝ), (oM.sign (κ μ).1 : ℤ) = oM.sign x₀ *
      (SignType.sign (show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) φ (κ μ).1).det : ℤ) := by
    have h₁ : Tendsto (fun μ => (κ μ).1) (𝓝 0) (𝓝 x₀) := by
      have := (continuousAt_fst.comp hκc₀).tendsto
      rwa [comp_apply, hκ₀] at this
    exact h₁.eventually (oM.compatible x₀)
  have hy₁ : ∀ᶠ μ in 𝓝 (0 : ℝ), (oN.sign (κ μ).2 : ℤ) = oN.sign y₀ *
      (SignType.sign (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j (κ μ).2)).det : ℤ) *
      (SignType.sign (show EN →L[ℝ] EN from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) ψ (κ μ).2).det : ℤ) := by
    have h₁ : Tendsto (fun μ => (κ μ).2) (𝓝 0) (𝓝 y₀) := by
      have := (continuousAt_snd.comp hκc₀).tendsto
      rwa [comp_apply, hκ₀] at this
    exact h₁.eventually (oN.compatible y₀)
  have hsign : ∀ μ, ((μ, 0) : ℝ × EV) ∈ Θ.target →
      (oM.sign (κ μ).1 : ℤ) = oM.sign x₀ *
        (SignType.sign (show EM →L[ℝ] EM from
          mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) φ (κ μ).1).det : ℤ) →
      (oN.sign (κ μ).2 : ℤ) = oN.sign y₀ *
        (SignType.sign (show EV →L[ℝ] EV from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j (κ μ).2)).det : ℤ) *
        (SignType.sign (show EN →L[ℝ] EN from
          mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) ψ (κ μ).2).det : ℤ) →
      intersectionSign e oM oN (G μ) (κ μ).1 (κ μ).2 =
        oM.sign x₀ * oN.sign y₀ * (SignType.sign (δ (w μ)) : ℤ) := by
    intro μ hμ h₁ h₂
    have hO' := hΘO (hwsrc μ hμ)
    obtain ⟨hμ1, hm⟩ := hmeet μ hμ
    have hm' : G (w μ).1 (φ.symm (w μ).2.1) = j (ψ.symm (w μ).2.2) := by
      rw [hμ1]
      exact hm
    have hxs : (κ μ).1 ∈ φ.source := φ.map_target hO'.1
    have hys : (κ μ).2 ∈ ψ.source := ψ.map_target hO'.2.1
    have ha := sign_det_chart_symm (E := EM) (x := x₀) (y := (κ μ).1) hxs
    have hb := sign_det_chart_symm (E := EN) (x := y₀) (y := (κ μ).2) hys
    rw [← hφ, show φ (κ μ).1 = (w μ).2.1 from φ.right_inv hO'.1] at ha
    rw [← hψ, show ψ (κ μ).2 = (w μ).2.2 from ψ.right_inv hO'.2.1] at hb
    have hδv : δ (w μ) = (show EV →L[ℝ] EV from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j (κ μ).2)).det *
        LinearMap.det ((crossingDerivative EM EN 𝓘(ℝ, EV) (G μ) j (κ μ).1 (κ μ).2 :
          EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) *
        ((show EM →L[ℝ] EM from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) φ.symm (w μ).2.1).det *
          (show EN →L[ℝ] EN from mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) ψ.symm (w μ).2.2).det) := by
      change LinearMap.det ((D (w μ) : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) = _
      rw [hkey (w μ) hO' hm', hμ1]
      exact det_crossing_change e _ _ _ _
    unfold intersectionSign
    rw [h₁, h₂, hδv, sign_mul, sign_mul, sign_mul, ha, hb]
    push_cast
    ring
  refine ⟨{z | z.2.1 ∈ φ.source ∧ z.2.2 ∈ ψ.source ∧ (z.1, φ z.2.1, ψ z.2.2) ∈ Θ.source},
    ?_, ?_, κ, hκ₀, ?_, ?_⟩
  · have h₁ : IsOpen {z : ℝ × M × N | z.2.1 ∈ φ.source ∧ z.2.2 ∈ ψ.source} :=
      (φ.open_source.preimage (continuous_fst.comp continuous_snd)).inter
        (ψ.open_source.preimage (continuous_snd.comp continuous_snd))
    have h₂ : ContinuousOn (fun z : ℝ × M × N => (z.1, φ z.2.1, ψ z.2.2))
        {z | z.2.1 ∈ φ.source ∧ z.2.2 ∈ ψ.source} :=
      continuousOn_fst.prodMk ((φ.continuousOn.comp
        (continuous_fst.comp continuous_snd).continuousOn fun _ h => h.1).prodMk
        (ψ.continuousOn.comp (continuous_snd.comp continuous_snd).continuousOn fun _ h => h.2))
    have h₃ := h₂.isOpen_inter_preimage h₁ Θ.open_source
    have e₁ : {z : ℝ × M × N | z.2.1 ∈ φ.source ∧ z.2.2 ∈ ψ.source ∧
          (z.1, φ z.2.1, ψ z.2.2) ∈ Θ.source} =
        {z | z.2.1 ∈ φ.source ∧ z.2.2 ∈ ψ.source} ∩
          (fun z : ℝ × M × N => (z.1, φ z.2.1, ψ z.2.2)) ⁻¹' Θ.source := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [e₁]
    exact h₃
  · exact ⟨mem_chart_source _ _, mem_chart_source _ _, hw₀Θ⟩
  · have hz : intersectionSign e oM oN (G 0) x₀ y₀ =
        oM.sign x₀ * oN.sign y₀ * (SignType.sign (δ w₀) : ℤ) := by
      have h := hsign 0 h0t hx₁.self_of_nhds hy₁.self_of_nhds
      rwa [hκ₀, hw0] at h
    filter_upwards [htar, hx₁, hy₁, hsignδ] with μ hμ h₁ h₂ h₃
    refine ⟨hκc μ hμ, (hmeet μ hμ).2, ?_, ?_⟩
    · rw [hsign μ hμ h₁ h₂, hz, h₃]
    · have hO' := hΘO (hwsrc μ hμ)
      obtain ⟨hμ1, hm⟩ := hmeet μ hμ
      have hm' : G (w μ).1 (φ.symm (w μ).2.1) = j (ψ.symm (w μ).2.2) := by
        rw [hμ1]
        exact hm
      have hne : δ (w μ) ≠ 0 := by
        intro h0
        rw [h0, sign_zero] at h₃
        exact hδ₀ (sign_eq_zero_iff.mp h₃.symm)
      have hs : Surjective (D (w μ)) := by
        have h₄ := LinearMap.equivOfDetNeZero
          ((D (w μ) : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) hne
        intro v
        obtain ⟨u, hu⟩ := (LinearMap.equivOfDetNeZero
          ((D (w μ) : EM × EN →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] EM × EN)) hne).surjective v
        exact ⟨e.symm u, hu⟩
      intro v
      obtain ⟨u, hu⟩ := hs ((show EV →L[ℝ] EV from
        mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j (κ μ).2)) v)
      rw [hkey (w μ) hO' hm', hμ1] at hu
      have hinjχ : Injective (show EV →L[ℝ] EV from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) χ (j (κ μ).2)) := by
        have hbij := (mdifferentiable_of_mem_atlas
          (chart_mem_atlas EV (j y₀) : χ ∈ atlas EV V) (I := 𝓘(ℝ, EV))).mfderiv_injective
          (x := j (κ μ).2) (by
            have := hO'.2.2.2
            exact this)
        exact hbij
      exact ⟨_, hinjχ hu⟩
  · intro μ x y hz hxy
    obtain ⟨hxs, hys, hs⟩ := hz
    have h₁ : Φ (μ, φ x, ψ y) = (μ, 0) := by
      refine Prod.ext rfl ?_
      change χ (G μ (φ.symm (φ x))) - χ (j (ψ.symm (ψ y))) = 0
      rw [φ.left_inv hxs, ψ.left_inv hys, hxy, sub_self]
    have h₂ : w μ = (μ, φ x, ψ y) := by
      change Θ.symm (μ, 0) = _
      rw [← h₁, ← hΘc]
      exact Θ.left_inv hs
    change (x, y) = (φ.symm (w μ).2.1, ψ.symm (w μ).2.2)
    rw [h₂]
    exact Prod.ext (φ.left_inv hxs).symm (ψ.left_inv hys).symm

theorem exists_transverse_persistence [CompactSpace M] [CompactSpace N] [T2Space M] [T2Space N]
    [T2Space V] (e : (EM × EN) ≃L[ℝ] EV) (oM : ManifoldOrientation EM M) {j : N → V}
    (oN : NormalOrientation EN 𝓘(ℝ, EV) j) {G : ℝ → M → V}
    (hG : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, EM)) 𝓘(ℝ, EV) ∞ (uncurry G))
    (hj : ContMDiff 𝓘(ℝ, EN) 𝓘(ℝ, EV) ∞ j) (htr : IsTransverse EM EN 𝓘(ℝ, EV) (G 0) j) :
    ∃ P : M × N → ℝ → M × N, ∃ ε : ℝ, 0 < ε ∧
      (∀ p, G 0 p.1 = j p.2 → P p 0 = p ∧ ContinuousOn (P p) (Ioo (-ε) ε)) ∧
      ∀ μ ∈ Ioo (-ε) ε,
        BijOn (fun p => P p μ) {p | G 0 p.1 = j p.2} {p | G μ p.1 = j p.2} ∧
        (∀ p, G 0 p.1 = j p.2 → intersectionSign e oM oN (G μ) (P p μ).1 (P p μ).2 =
          intersectionSign e oM oN (G 0) p.1 p.2) ∧
        IsTransverse EM EN 𝓘(ℝ, EV) (G μ) j := by
  classical
  set Z : Set (M × N) := {p | G 0 p.1 = j p.2} with hZ
  have key := fun p : Z => exists_local_persistence e oM oN hG hj htr p.2
  choose U hUo hUm κ hκ₀ hκ huniq using key
  have hZc : IsCompact Z :=
    (isClosed_eq ((hG.continuous.comp (continuous_const.prodMk continuous_fst)))
      (hj.continuous.comp continuous_snd)).isCompact
  have hZf : Z.Finite := by
    have hslice : ∀ p : Z, IsOpen ((fun z : M × N => ((0 : ℝ), z)) ⁻¹' U p) := fun p =>
      (hUo p).preimage (continuous_const.prodMk continuous_id)
    obtain ⟨t, ht⟩ := hZc.elim_finite_subcover _ hslice
      fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hUm ⟨z, hz⟩⟩
    refine (t.finite_toSet.image Subtype.val).subset fun z hz => ?_
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (ht hz)
    refine ⟨p, hp, ?_⟩
    have h := huniq p 0 z.1 z.2 hzp hz
    rw [hκ₀] at h
    exact h.symm
  have : Finite Z := hZf.to_subtype
  obtain ⟨W, hW, hWd⟩ := hZf.t2_separation
  have hW' : ∀ p : Z, ∀ᶠ μ in 𝓝 (0 : ℝ), κ p μ ∈ W p.1 := by
    intro p
    have h₀ : ContinuousAt (κ p) 0 := (hκ p).self_of_nhds.1
    refine h₀.preimage_mem_nhds ((hW p.1).2.mem_nhds ?_)
    rw [hκ₀]
    exact (hW p.1).1
  have hcompl : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ x y, G μ x = j y → ∃ p : Z, (μ, x, y) ∈ U p := by
    set K : Set (ℝ × M × N) :=
      {z | z.1 ∈ Icc (-1 : ℝ) 1 ∧ G z.1 z.2.1 = j z.2.2} \ ⋃ p : Z, U p with hK
    have hKc : IsCompact K := by
      have h₁ : IsCompact {z : ℝ × M × N | z.1 ∈ Icc (-1 : ℝ) 1 ∧ G z.1 z.2.1 = j z.2.2} := by
        refine (isCompact_Icc.prod isCompact_univ :
          IsCompact (Icc (-1 : ℝ) 1 ×ˢ (univ : Set (M × N)))).of_isClosed_subset ?_
          fun z hz => ⟨hz.1, mem_univ _⟩
        exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_eq
          (hG.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
          (hj.continuous.comp (continuous_snd.comp continuous_snd)))
      exact h₁.diff (isOpen_iUnion hUo)
    have h0 : (0 : ℝ) ∉ Prod.fst '' K := by
      rintro ⟨⟨μ, x, y⟩, ⟨⟨-, hxy⟩, hn⟩, rfl⟩
      exact hn (mem_iUnion.mpr ⟨⟨(x, y), hxy⟩, hUm _⟩)
    have h₁ := (hKc.image continuous_fst).isClosed.isOpen_compl.mem_nhds h0
    filter_upwards [h₁, Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with μ h h' x y hxy
    by_contra hc
    refine h ⟨(μ, x, y), ⟨⟨h', hxy⟩, fun hm => hc (mem_iUnion.mp hm)⟩, rfl⟩
  have htrans : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ p : Z, ContinuousAt (κ p) μ ∧
      G μ (κ p μ).1 = j (κ p μ).2 ∧
      intersectionSign e oM oN (G μ) (κ p μ).1 (κ p μ).2 =
        intersectionSign e oM oN (G 0) p.1.1 p.1.2 ∧
      Surjective (crossingDerivative EM EN 𝓘(ℝ, EV) (G μ) j (κ p μ).1 (κ p μ).2) :=
    eventually_all.mpr hκ
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.mp
    (htrans.and ((eventually_all.mpr hW').and hcompl))
  have hmem : ∀ μ ∈ Ioo (-ε) ε, dist μ 0 < ε := fun μ hμ => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact hμ
  refine ⟨fun p μ => if h : p ∈ Z then κ ⟨p, h⟩ μ else p, ε, hε, fun p hp => ?_,
    fun μ hμ => ?_⟩
  · have hpZ : p ∈ Z := hp
    constructor
    · change (if h : p ∈ Z then κ ⟨p, h⟩ 0 else p) = p
      rw [dite_eq_left hpZ, hκ₀]
    · have e₁ : (fun μ => if h : p ∈ Z then κ ⟨p, h⟩ μ else p) = κ ⟨p, hpZ⟩ :=
        funext fun μ => dite_eq_left hpZ
      change ContinuousOn (fun μ => if h : p ∈ Z then κ ⟨p, h⟩ μ else p) _
      rw [e₁]
      exact fun μ hμ => ((hall (hmem μ hμ)).1 ⟨p, hpZ⟩).1.continuousWithinAt
  obtain ⟨h₁, h₂, h₃⟩ := hall (hmem μ hμ)
  have hP : ∀ p (hp : p ∈ Z), (if h : p ∈ Z then κ ⟨p, h⟩ μ else p) = κ ⟨p, hp⟩ μ :=
    fun p hp => dite_eq_left hp
  have hsurj : ∀ x y, G μ x = j y → ∃ p : Z, (x, y) = κ p μ := fun x y hxy => by
    obtain ⟨p, hp⟩ := h₃ x y hxy
    exact ⟨p, huniq p μ x y hp hxy⟩
  refine ⟨⟨fun p hp => ?_, fun p hp p' hp' h => ?_, fun z hz => ?_⟩, fun p hp => ?_,
    fun x y hxy => ?_⟩
  · change G μ _ = j _
    beta_reduce
    rw [hP p hp]
    exact (h₁ ⟨p, hp⟩).2.1
  · beta_reduce at h
    rw [hP p hp, hP p' hp'] at h
    by_contra hne
    exact Set.disjoint_left.mp (hWd hp hp' hne) (h₂ ⟨p, hp⟩) (h ▸ h₂ ⟨p', hp'⟩)
  · obtain ⟨p, hp⟩ := hsurj z.1 z.2 hz
    exact ⟨p.1, p.2, (hP p.1 p.2).trans hp.symm⟩
  · change intersectionSign e oM oN (G μ) (if h : p ∈ Z then κ ⟨p, h⟩ μ else p).1
      (if h : p ∈ Z then κ ⟨p, h⟩ μ else p).2 = _
    rw [hP p hp]
    exact (h₁ ⟨p, hp⟩).2.2.1
  · obtain ⟨p, hp⟩ := hsurj x y hxy
    have h := (h₁ p).2.2.2
    rw [← hp] at h
    exact h

end Novikov.SmoothCobordism.HandleSlide
