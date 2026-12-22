module

public import Novikov.SmoothCobordism.Slide.NormalOrientation
public import Novikov.SmoothCobordism.Whitney.Defs
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open Whitney Slide

def openPartialHomeomorph {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    (τ : PartialDiffeomorph I J M M' ∞) : OpenPartialHomeomorph M M' where
  toPartialEquiv := τ.toPartialEquiv
  open_source := τ.open_source
  open_target := τ.open_target
  continuousOn_toFun := τ.contMDiffOn_toFun.continuousOn
  continuousOn_invFun := τ.contMDiffOn_invFun.continuousOn

theorem isSmoothEmbedding_comp_partialDiffeomorph {E E' H H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N M M' : Type*} [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace M]
    [ChartedSpace H' M] [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I ∞ N]
    [IsManifold J ∞ M] [IsManifold J ∞ M'] {j : N → M} (τ : PartialDiffeomorph J J M M' ∞)
    (hj : Manifold.IsSmoothEmbedding I J ∞ j) (hr : ∀ x, j x ∈ τ.source) :
    Manifold.IsSmoothEmbedding I J ∞ (τ ∘ j) := by
  set e := openPartialHomeomorph τ with he
  have hemb : IsEmbedding (τ ∘ j) := by
    have h₁ : IsEmbedding (codRestrict j τ.source hr) := hj.isEmbedding.codRestrict _ _
    have h₂ : IsOpenEmbedding (τ.source.domRestrict τ) := e.isOpenEmbedding_restrict
    exact h₂.isEmbedding.comp h₁
  refine ⟨?_, hemb⟩
  have himm : ∀ x, Manifold.IsImmersionAtOfComplement hj.isImmersion.complement I J ∞
      (τ ∘ j) x := by
    intro x
    have hF := hj.isImmersion.isImmersionOfComplement_complement x
    have hc : ContinuousAt (τ ∘ j) x := hemb.continuous.continuousAt
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hc hF.equiv hF.domChart
      (e.symm ≫ₕ hF.codChart) hF.mem_domChart_source ?_ hF.domChart_mem_maximalAtlas ?_ ?_
    · refine ⟨e.map_source (hr x), ?_⟩
      change e.symm (e (j x)) ∈ hF.codChart.source
      rw [e.left_inv (hr x)]
      exact hF.mem_codChart_source
    · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      · exact (contMDiffOn_of_mem_maximalAtlas hF.codChart_mem_maximalAtlas).comp
          (τ.contMDiffOn_invFun.mono fun y hy => hy.1) fun y hy => hy.2
      · exact τ.contMDiffOn_toFun.comp
          ((contMDiffOn_symm_of_mem_maximalAtlas hF.codChart_mem_maximalAtlas).mono
            fun y hy => hy.1) fun y hy => hy.2
    · intro y hy
      have h := hF.writtenInCharts hy
      have hl : τ.invFun (τ (j ((hF.domChart.extend I).symm y))) =
          j ((hF.domChart.extend I).symm y) := τ.left_inv' (hr _)
      change J (hF.codChart (τ.invFun (τ (j ((hF.domChart.extend I).symm y))))) = _
      rw [hl]
      exact h
  exact Manifold.IsImmersionOfComplement.isImmersion (F := hj.isImmersion.complement) himm

variable {d : ℕ} {M M' : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace d) M]
  [IsManifold (manifoldModel d) ∞ M] [TopologicalSpace M']
  [ChartedSpace (ManifoldHalfSpace d) M'] [IsManifold (manifoldModel d) ∞ M']

def jacobian (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) (x : M) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  mfderiv (manifoldModel d) (manifoldModel d) τ x

omit [IsManifold (manifoldModel d) ∞ M] [IsManifold (manifoldModel d) ∞ M'] in
theorem isLocalDiffeomorphAt_of_mem
    (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) {x : M}
    (hx : x ∈ τ.source) : IsLocalDiffeomorphAt (manifoldModel d) (manifoldModel d) ∞ τ x :=
  τ.isLocalDiffeomorphAt _ _ _ hx

omit [IsManifold (manifoldModel d) ∞ M] [IsManifold (manifoldModel d) ∞ M'] in
theorem bijective_jacobian (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞)
    {x : M} (hx : x ∈ τ.source) : Bijective (jacobian τ x) :=
  ((isLocalDiffeomorphAt_of_mem τ hx).mfderivToContinuousLinearEquiv (by simp)).bijective

omit [IsManifold (manifoldModel d) ∞ M] [IsManifold (manifoldModel d) ∞ M'] in
theorem det_jacobian_ne_zero
    (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) {x : M}
    (hx : x ∈ τ.source) :
    LinearMap.det (jacobian τ x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 := by
  have h := LinearEquiv.isUnit_det'
    (LinearEquiv.ofBijective (jacobian τ x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (bijective_jacobian τ hx))
  exact h.ne_zero

def detSign (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) (x : M) : ℤˣ :=
  unitSign (LinearMap.det (jacobian τ x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))

theorem mfderiv_extChartAt_eq (x y : M) (hy : y ∈ (chartAt (ManifoldHalfSpace d) x).source) :
    (show (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) from
      mfderiv (manifoldModel d) 𝓘(ℝ, Fin d → ℝ) (extChartAt (manifoldModel d) x) y) =
    mfderiv (manifoldModel d) (manifoldModel d) (chartAt (ManifoldHalfSpace d) x) y := by
  have h₁ : MDifferentiableAt (manifoldModel d) (manifoldModel d)
      (chartAt (ManifoldHalfSpace d) x) y := mdifferentiableAt_chartAt_of_mem _ hy
  have h₂ := ((manifoldModel d).hasMFDerivAt
    (x := chartAt (ManifoldHalfSpace d) x y)).comp y h₁.hasMFDerivAt
  exact h₂.mfderiv.trans (ContinuousLinearMap.ext fun _ => rfl)

theorem eventually_sign_chartDet
    (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) {x₀ : M}
    (hx₀ : x₀ ∈ τ.source) (hint : (manifoldModel d).IsInteriorPoint x₀) :
    ∀ᶠ x in 𝓝 x₀, unitSign (chartDet (manifoldModel d) (τ x₀) (τ x)) =
      detSign τ x₀ * unitSign (chartDet (manifoldModel d) x₀ x) * detSign τ x := by
  have hint' : (manifoldModel d).IsInteriorPoint (τ x₀) :=
    ((isLocalDiffeomorphAt_of_mem τ hx₀).isInteriorPoint_iff (by simp)).mp hint
  set G : (Fin d → ℝ) → (Fin d → ℝ) :=
    extChartAt (manifoldModel d) (τ x₀) ∘ τ ∘ (extChartAt (manifoldModel d) x₀).symm with hG
  set z₀ := extChartAt (manifoldModel d) x₀ x₀ with hz₀
  have hxs : x₀ ∈ (chartAt (ManifoldHalfSpace d) x₀).source := mem_chart_source _ _
  have hz₀i : z₀ ∈ interior (extChartAt (manifoldModel d) x₀).target := by
    have h := eventually_mem_interior_target (manifoldModel d) hxs hint
    exact mem_interior_iff_mem_nhds.2 h
  have hz₀x : (extChartAt (manifoldModel d) x₀).symm z₀ = x₀ := extChartAt_to_inv x₀
  set O : Set M := τ.source ∩ τ ⁻¹' (chartAt (ManifoldHalfSpace d) (τ x₀)).source with hO
  have hOo : IsOpen O :=
    τ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage τ.open_source
      (chartAt (ManifoldHalfSpace d) (τ x₀)).open_source
  have hx₀O : x₀ ∈ O := ⟨hx₀, mem_chart_source _ _⟩
  set W : Set (Fin d → ℝ) :=
    interior (extChartAt (manifoldModel d) x₀).target ∩ (extChartAt (manifoldModel d) x₀).symm ⁻¹' O with hW
  have hWo : IsOpen W :=
    ((continuousOn_extChartAt_symm x₀).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hOo
  have hz₀W : z₀ ∈ W := ⟨hz₀i, by rw [mem_preimage, hz₀x]; exact hx₀O⟩
  have hGs : ContDiffOn ℝ ∞ G W := by
    have h₁ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) (manifoldModel d) ∞ (extChartAt (manifoldModel d) x₀).symm W :=
      (contMDiffOn_extChartAt_symm x₀).mono fun z hz => interior_subset hz.1
    have h₂ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) (manifoldModel d) ∞ (τ ∘ (extChartAt (manifoldModel d) x₀).symm) W :=
      τ.contMDiffOn_toFun.comp h₁ fun z hz => hz.2.1
    have h₃ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ G W :=
      (contMDiffOn_extChartAt (x := τ x₀)).comp h₂ fun z hz => hz.2.2
    exact contMDiffOn_iff_contDiffOn.1 h₃
  set D : (Fin d → ℝ) → ℝ := fun z => (fderiv ℝ G z).det with hD
  have hDc : ContinuousAt D z₀ :=
    ContinuousAt.comp (g := fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => L.det)
      (f := fun z => fderiv ℝ G z)
      ContinuousLinearMap.continuous_det.continuousAt
      ((hGs.continuousOn_fderiv_of_isOpen hWo (by simp)).continuousAt (hWo.mem_nhds hz₀W))
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ O ∧ x ∈ (chartAt (ManifoldHalfSpace d) x₀).source ∧
      extChartAt (manifoldModel d) x₀ x ∈ W ∧ (manifoldModel d).IsInteriorPoint x := by
    have h₁ : ∀ᶠ x in 𝓝 x₀, extChartAt (manifoldModel d) x₀ x ∈ W :=
      (continuousAt_extChartAt x₀).eventually (hWo.mem_nhds hz₀W)
    have h₂ : ∀ᶠ x in 𝓝 x₀, (manifoldModel d).IsInteriorPoint x :=
      ((manifoldModel d).isOpen_interior (n := ∞) (M := M) (by simp)).mem_nhds hint
    filter_upwards [hOo.mem_nhds hx₀O, (chartAt (ManifoldHalfSpace d) x₀).open_source.mem_nhds
      hxs, h₁, h₂] with x a b c e using ⟨a, b, c, e⟩
  have key : ∀ x, x ∈ O → x ∈ (chartAt (ManifoldHalfSpace d) x₀).source →
      extChartAt (manifoldModel d) x₀ x ∈ W →
      chartDet (manifoldModel d) (τ x₀) (τ x) * LinearMap.det (jacobian τ x : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
        D (extChartAt (manifoldModel d) x₀ x) * chartDet (manifoldModel d) x₀ x := by
    intro x hxO hxc hxW
    have hτd : MDifferentiableAt (manifoldModel d) (manifoldModel d) τ x :=
      (isLocalDiffeomorphAt_of_mem τ hxO.1).contMDiffAt.mdifferentiableAt (by simp)
    have hc' : MDifferentiableAt (manifoldModel d) (manifoldModel d) (chartAt (ManifoldHalfSpace d) (τ x₀)) (τ x) :=
      mdifferentiableAt_chartAt_of_mem _ hxO.2
    have hcomp : MDifferentiableAt (manifoldModel d) (manifoldModel d) (chartAt (ManifoldHalfSpace d) x₀) x :=
      mdifferentiableAt_chartAt_of_mem _ hxc
    have he' : MDifferentiableAt (manifoldModel d) 𝓘(ℝ, Fin d → ℝ) (extChartAt (manifoldModel d) (τ x₀)) (τ x) :=
      mdifferentiableAt_extChartAt hxO.2
    have he : MDifferentiableAt (manifoldModel d) 𝓘(ℝ, Fin d → ℝ) (extChartAt (manifoldModel d) x₀) x :=
      mdifferentiableAt_extChartAt hxc
    have hGd : DifferentiableAt ℝ G (extChartAt (manifoldModel d) x₀ x) :=
      (hGs.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hxW)
    have heq : (extChartAt (manifoldModel d) (τ x₀) ∘ τ) =ᶠ[𝓝 x] (G ∘ extChartAt (manifoldModel d) x₀) := by
      have hs : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt (manifoldModel d) x₀).source := by
        refine (isOpen_extChartAt_source x₀).mem_nhds ?_
        rwa [extChartAt_source]
      filter_upwards [hs] with y hy
      change _ = extChartAt (manifoldModel d) (τ x₀) (τ ((extChartAt (manifoldModel d) x₀).symm (extChartAt (manifoldModel d) x₀ y)))
      rw [(extChartAt (manifoldModel d) x₀).left_inv hy]
      rfl
    have h₁ := mfderiv_comp x he' hτd
    have h₂ := mfderiv_comp x hGd.mdifferentiableAt he
    rw [heq.mfderiv_eq] at h₁
    have h₃ := h₂.symm.trans h₁
    rw [mfderiv_eq_fderiv] at h₃
    have h₄ : (fderiv ℝ G (extChartAt (manifoldModel d) x₀ x)).comp
          (show (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) from
            mfderiv (manifoldModel d) (manifoldModel d) (chartAt (ManifoldHalfSpace d) x₀) x) =
        (show (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) from
          mfderiv (manifoldModel d) (manifoldModel d) (chartAt (ManifoldHalfSpace d) (τ x₀)) (τ x)).comp (jacobian τ x) := by
      rw [← mfderiv_extChartAt_eq x₀ x hxc, ← mfderiv_extChartAt_eq (τ x₀) (τ x) hxO.2]
      exact h₃
    have h₅ := congrArg (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) =>
      LinearMap.det (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) h₄
    exact (LinearMap.det_comp _ _).symm.trans (h₅.symm.trans (LinearMap.det_comp _ _))
  have hD0 : D z₀ = LinearMap.det (jacobian τ x₀ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) := by
    have h := key x₀ hx₀O hxs hz₀W
    rw [chartDet_self (manifoldModel d) x₀ hint, chartDet_self (manifoldModel d) (τ x₀) hint', one_mul, mul_one] at h
    exact h.symm
  have hD0ne : D z₀ ≠ 0 := hD0 ▸ det_jacobian_ne_zero τ hx₀
  have hDs : ∀ᶠ x in 𝓝 x₀, unitSign (D (extChartAt (manifoldModel d) x₀ x)) = unitSign (D z₀) := by
    refine unitSign_eventually_eq ?_ hD0ne
    exact ContinuousAt.comp (g := D) (f := extChartAt (manifoldModel d) x₀) hDc
      (continuousAt_extChartAt x₀)
  filter_upwards [hev, hDs] with x ⟨hxO, hxc, hxW, hxi⟩ hsx
  have h := congrArg unitSign (key x hxO hxc hxW)
  have hDx : D (extChartAt (manifoldModel d) x₀ x) ≠ 0 := by
    intro h0
    have h₁ := key x hxO hxc hxW
    rw [h0, zero_mul] at h₁
    rcases mul_eq_zero.1 h₁ with h₂ | h₂
    · exact chartDet_ne_zero (manifoldModel d) hxO.2
        (((isLocalDiffeomorphAt_of_mem τ hxO.1).isInteriorPoint_iff (by simp)).mp hxi) h₂
    · exact det_jacobian_ne_zero τ hxO.1 h₂
  rw [unitSign_mul (chartDet_ne_zero (manifoldModel d) hxO.2
      (((isLocalDiffeomorphAt_of_mem τ hxO.1).isInteriorPoint_iff (by simp)).mp hxi))
      (det_jacobian_ne_zero τ hxO.1),
    unitSign_mul hDx (chartDet_ne_zero (manifoldModel d) hxc hxi), hsx, hD0] at h
  change unitSign (chartDet (manifoldModel d) (τ x₀) (τ x)) * detSign τ x =
    detSign τ x₀ * unitSign (chartDet (manifoldModel d) x₀ x) at h
  rw [← h, mul_assoc, Int.units_mul_self, mul_one]

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {N : Type*} [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]

def pushNormal (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) {j : N → M}
    (hj : Continuous j) (hr : ∀ y, j y ∈ τ.source)
    (hint : ∀ y, (manifoldModel d).IsInteriorPoint (j y))
    (o : NormalOrientation EN (manifoldModel d) j) :
    NormalOrientation EN (manifoldModel d) (τ ∘ j) where
  sign y := o.sign y * detSign τ (j y)
  compatible y₀ := by
    have hint' : ∀ y, (manifoldModel d).IsInteriorPoint (τ (j y)) := fun y =>
      ((isLocalDiffeomorphAt_of_mem τ (hr y)).isInteriorPoint_iff (by simp)).mp (hint y)
    have h₁ := hj.continuousAt.eventually (eventually_sign_chartDet τ (hr y₀) (hint y₀))
    have h₂ : ∀ᶠ y in 𝓝 y₀, j y ∈ (chartAt (ManifoldHalfSpace d) (j y₀)).source :=
      hj.continuousAt.preimage_mem_nhds
        ((chartAt (ManifoldHalfSpace d) (j y₀)).open_source.mem_nhds (mem_chart_source _ _))
    have h₃ : ∀ᶠ y in 𝓝 y₀, τ (j y) ∈ (chartAt (ManifoldHalfSpace d) (τ (j y₀))).source := by
      have hc : ContinuousAt (fun y => τ (j y)) y₀ :=
        ContinuousAt.comp (g := τ)
          (isLocalDiffeomorphAt_of_mem τ (hr y₀)).contMDiffAt.continuousAt hj.continuousAt
      exact hc.preimage_mem_nhds
        ((chartAt (ManifoldHalfSpace d) (τ (j y₀))).open_source.mem_nhds (mem_chart_source _ _))
    have h₄ : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt EN y₀).source :=
      (chartAt EN y₀).open_source.mem_nhds (mem_chart_source _ _)
    filter_upwards [o.compatible y₀, h₁, h₂, h₃, h₄] with y hy hs hc hc' hn
    have hcd : chartDet (manifoldModel d) (j y₀) (j y) ≠ 0 := chartDet_ne_zero (manifoldModel d) hc (hint y)
    have hcd' : chartDet (manifoldModel d) (τ (j y₀)) (τ (j y)) ≠ 0 := chartDet_ne_zero (manifoldModel d) hc' (hint' y)
    have hnd : chartDet 𝓘(ℝ, EN) y₀ y ≠ 0 :=
      chartDet_ne_zero 𝓘(ℝ, EN) hn BoundarylessManifold.isInteriorPoint
    have hy' : o.sign y = o.sign y₀ * unitSign (chartDet (manifoldModel d) (j y₀) (j y)) *
        unitSign (chartDet 𝓘(ℝ, EN) y₀ y) := by
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, coe_unitSign hcd, coe_unitSign hnd]
      exact hy
    change ((o.sign y * detSign τ (j y) : ℤˣ) : ℤ) = ((o.sign y₀ * detSign τ (j y₀) : ℤˣ) : ℤ) *
      (SignType.sign (chartDet (manifoldModel d) (τ (j y₀)) (τ (j y))) : ℤ) *
      (SignType.sign (chartDet 𝓘(ℝ, EN) y₀ y) : ℤ)
    rw [← coe_unitSign hcd', ← coe_unitSign hnd, ← Units.val_mul, ← Units.val_mul, hy', hs]
    have key : ∀ p q r s t : ℤˣ, p * q * r * s = p * t * (t * q * s) * r := by
      intro p q r s t
      rcases Int.units_eq_one_or t with rfl | rfl <;>
        simp only [mul_one, one_mul, mul_neg, neg_mul, neg_neg] <;> ac_rfl
    exact congrArg Units.val (key _ _ _ _ _)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {S : Type*} [TopologicalSpace S] [ChartedSpace EM S] [IsManifold 𝓘(ℝ, EM) ∞ S]

omit [IsManifold (manifoldModel d) ∞ M] [IsManifold (manifoldModel d) ∞ M']
  [FiniteDimensional ℝ EN] [IsManifold 𝓘(ℝ, EN) ∞ N] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ S] in
theorem crossingDerivative_comp
    (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) {i : S → M}
    {j : N → M} {x : S} {y : N} (h : i x = j y) (hx : i x ∈ τ.source)
    (hi : MDifferentiableAt 𝓘(ℝ, EM) (manifoldModel d) i x)
    (hj : MDifferentiableAt 𝓘(ℝ, EN) (manifoldModel d) j y) :
    crossingDerivative EM EN (manifoldModel d) (τ ∘ i) (τ ∘ j) x y =
      (jacobian τ (i x)).comp (crossingDerivative EM EN (manifoldModel d) i j x y) := by
  have hτ : ∀ z, z = i x → MDifferentiableAt (manifoldModel d) (manifoldModel d) τ z :=
    fun z hz => hz ▸ (isLocalDiffeomorphAt_of_mem τ hx).contMDiffAt.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp x (hτ _ rfl) hi
  have h₂ := mfderiv_comp y (hτ _ h.symm) hj
  refine ContinuousLinearMap.ext fun v => ?_
  have e₁ := DFunLike.congr_fun h₁ v.1
  have e₂ := DFunLike.congr_fun h₂ v.2
  have e₃ : ∀ w : Fin d → ℝ, (show Fin d → ℝ from
      mfderiv (manifoldModel d) (manifoldModel d) τ (j y) w) = jacobian τ (i x) w := by
    intro w
    rw [jacobian, h]
    rfl
  change (show Fin d → ℝ from mfderiv 𝓘(ℝ, EM) (manifoldModel d) (τ ∘ i) x v.1) +
      (show Fin d → ℝ from mfderiv 𝓘(ℝ, EN) (manifoldModel d) (τ ∘ j) y v.2) =
    jacobian τ (i x) ((show Fin d → ℝ from mfderiv 𝓘(ℝ, EM) (manifoldModel d) i x v.1) +
      (show Fin d → ℝ from mfderiv 𝓘(ℝ, EN) (manifoldModel d) j y v.2))
  rw [map_add]
  exact congrArg₂ (· + ·) e₁ (e₂.trans (e₃ _))

omit [IsManifold (manifoldModel d) ∞ M] [IsManifold (manifoldModel d) ∞ M']
  [FiniteDimensional ℝ EN] [IsManifold 𝓘(ℝ, EN) ∞ N] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ S] in
theorem isTransverse_comp
    (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) {i : S → M}
    {j : N → M} (hi : ∀ x, i x ∈ τ.source) (hj : ∀ y, j y ∈ τ.source)
    (hid : ∀ x, MDifferentiableAt 𝓘(ℝ, EM) (manifoldModel d) i x)
    (hjd : ∀ y, MDifferentiableAt 𝓘(ℝ, EN) (manifoldModel d) j y)
    (h : IsTransverse EM EN (manifoldModel d) i j) :
    IsTransverse EM EN (manifoldModel d) (τ ∘ i) (τ ∘ j) := by
  intro x y hxy
  have h' : i x = j y :=
    (openPartialHomeomorph τ).injOn (hi x) (hj y) hxy
  rw [crossingDerivative_comp τ h' (hi x) (hid x) (hjd y)]
  exact (bijective_jacobian τ (hi x)).surjective.comp (h x y h')

omit [FiniteDimensional ℝ EN] [FiniteDimensional ℝ EM] [IsManifold 𝓘(ℝ, EM) ∞ S] in
theorem intersectionSign_comp
    (τ : PartialDiffeomorph (manifoldModel d) (manifoldModel d) M M' ∞) {i : S → M}
    {j : N → M} {x : S} {y : N} (h : i x = j y) (hx : i x ∈ τ.source)
    (hi : MDifferentiableAt 𝓘(ℝ, EM) (manifoldModel d) i x)
    (hj : MDifferentiableAt 𝓘(ℝ, EN) (manifoldModel d) j y)
    (hjc : Continuous j) (hr : ∀ y, j y ∈ τ.source)
    (hint : ∀ y, (manifoldModel d).IsInteriorPoint (j y))
    (e : (EM × EN) ≃L[ℝ] (Fin d → ℝ)) (oM : ManifoldOrientation EM S)
    (oN : NormalOrientation EN (manifoldModel d) j) :
    intersectionSign e oM (pushNormal τ hjc hr hint oN) (τ ∘ i) x y =
      intersectionSign e oM oN i x y := by
  set A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    (crossingDerivative EM EN (manifoldModel d) i j x y : EM × EN →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ
      (e.symm : (Fin d → ℝ) →ₗ[ℝ] EM × EN) with hA
  set T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := (jacobian τ (i x) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    with hT
  have hcomp : (crossingDerivative EM EN (manifoldModel d) (τ ∘ i) (τ ∘ j) x y :
      EM × EN →ₗ[ℝ] (Fin d → ℝ)) ∘ₗ (e.symm : (Fin d → ℝ) →ₗ[ℝ] EM × EN) = T ∘ₗ A := by
    rw [crossingDerivative_comp τ h hx hi hj]
    rfl
  have hTd : LinearMap.det T ≠ 0 := det_jacobian_ne_zero τ hx
  have hsign : (detSign τ (j y) : ℤ) = (SignType.sign (LinearMap.det T) : ℤ) := by
    rw [← h]
    exact coe_unitSign hTd
  have hsq : (SignType.sign (LinearMap.det T) : ℤ) * (SignType.sign (LinearMap.det T) : ℤ) =
      1 := by
    rw [← coe_unitSign hTd, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  unfold intersectionSign
  rw [hcomp, ← hA, LinearMap.det_comp, sign_mul, SignType.coe_mul]
  change (oM.sign x : ℤ) * ((oN.sign y * detSign τ (j y) : ℤˣ) : ℤ) *
    ((SignType.sign (LinearMap.det T) : ℤ) * (SignType.sign (LinearMap.det A) : ℤ)) = _
  rw [Units.val_mul, hsign]
  have key : ∀ p q r t : ℤ, t * t = 1 → p * (q * t) * (t * r) = p * q * r := by
    intro p q r t ht
    calc p * (q * t) * (t * r) = p * q * r * (t * t) := by ring
      _ = p * q * r := by rw [ht, mul_one]
  exact key _ _ _ _ hsq

end Novikov.SmoothCobordism.HandleSlide
