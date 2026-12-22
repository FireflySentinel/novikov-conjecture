module

public import Novikov.SmoothCobordism.Whitney.ExpMap
public import Novikov.SmoothCobordism.Whitney.LocalEmbedding
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {EV V F : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]

structure IsInnerForm (β : F →L[ℝ] F →L[ℝ] ℝ) : Prop where
  symm : ∀ a b, β a b = β b a
  pos : ∀ a, a ≠ 0 → 0 < β a a

namespace Ambient

variable (A : Ambient EV V)

local notation "RN" => EuclideanSpace ℝ (Fin A.N)

structure IsForm (B : V → RN →L[ℝ] RN →L[ℝ] ℝ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, RN →L[ℝ] RN →L[ℝ] ℝ) ∞ B
  symm : ∀ x, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x, B x a b = B x b a
  pos : ∀ x, ∀ a ∈ A.tangent x, a ≠ 0 → 0 < B x a a

def formMetric {B : V → RN →L[ℝ] RN →L[ℝ] ℝ} (hB : A.IsForm B) : ChartMetric EV V :=
  A.metric B hB.contMDiff hB.symm hB.pos

def innerForm : RN →L[ℝ] RN →L[ℝ] ℝ :=
  (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := RN)).toContinuousLinearMap

def pullDeriv (k : V → F) (x : V) : RN →L[ℝ] F := fderiv ℝ (k ∘ A.retract) (A.e x)

def pullForm (β : F →L[ℝ] F →L[ℝ] ℝ) (k : V → F) (x : V) : RN →L[ℝ] RN →L[ℝ] ℝ :=
  β.bilinearComp (A.pullDeriv k x) (A.pullDeriv k x)

omit [FiniteDimensional ℝ EV] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem contDiffAt_comp_retract {k : V → F} {U : Set V} (hU : IsOpen U)
    (hk : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, F) ∞ k U) {x : V} (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (k ∘ A.retract) (A.e x) := by
  have hr : ContMDiffAt 𝓘(ℝ, RN) 𝓘(ℝ, EV) ∞ A.retract (A.e x) :=
    (A.contMDiffAt_retract x).self_of_nhds
  have hkx : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, F) ∞ k (A.retract (A.e x)) := by
    rw [A.retract_e]
    exact hk.contMDiffAt (hU.mem_nhds hx)
  exact (hkx.comp (A.e x) hr).contDiffAt

omit [FiniteDimensional ℝ EV] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem contMDiffAt_pullForm (β : F →L[ℝ] F →L[ℝ] ℝ) {k : V → F} {U : Set V} (hU : IsOpen U)
    (hk : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, F) ∞ k U) {x : V} (hx : x ∈ U) :
    ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, RN →L[ℝ] RN →L[ℝ] ℝ) ∞ (A.pullForm β k) x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (k ∘ A.retract)) (A.e x) :=
    (A.contDiffAt_comp_retract hU hk hx).fderiv_right (m := ∞) (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun w : RN =>
      β.bilinearComp (fderiv ℝ (k ∘ A.retract) w) (fderiv ℝ (k ∘ A.retract) w)) (A.e x) := by
    have h3 : ContDiffAt ℝ ∞ (fun w : RN => β.comp (fderiv ℝ (k ∘ A.retract) w)) (A.e x) :=
      contDiffAt_const.clm_comp h1
    have h4 : ContDiffAt ℝ ∞ (fun w : RN => (β.comp (fderiv ℝ (k ∘ A.retract) w)).flip) (A.e x) :=
      (ContinuousLinearMap.flipₗᵢ ℝ RN F ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.comp _ h3
    exact (ContinuousLinearMap.flipₗᵢ ℝ RN RN ℝ).toContinuousLinearEquiv.contDiff.contDiffAt.comp _
      (h4.clm_comp h1)
  exact h2.contMDiffAt.comp x A.contMDiff.contMDiffAt

omit [FiniteDimensional ℝ EV] [FiniteDimensional ℝ F] in
theorem pullDeriv_diff {k : V → F} {U : Set V} (hU : IsOpen U)
    (hk : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, F) ∞ k U) {c : V} {y : EV} (hy : y ∈ (chartAt EV c).target)
    (hyU : (chartAt EV c).symm y ∈ U) (w : EV) :
    A.pullDeriv k ((chartAt EV c).symm y) (A.diff c y w) =
      fderiv ℝ (k ∘ (chartAt EV c).symm) y w := by
  have h1 := (A.contDiffAt_comp_retract hU hk hyU).differentiableAt (by simp)
  have h2 := A.hasFDerivAt_comp_symm (c := c) hy
  have h3 : HasFDerivAt (k ∘ (chartAt EV c).symm)
      ((fderiv ℝ (k ∘ A.retract) (A.e ((chartAt EV c).symm y))).comp (A.diff c y)) y := by
    have h4 : HasFDerivAt (k ∘ A.retract) (fderiv ℝ (k ∘ A.retract) (A.e ((chartAt EV c).symm y)))
        ((A.e ∘ (chartAt EV c).symm) y) := h1.hasFDerivAt
    refine (h4.comp y h2).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change k ((chartAt EV c).symm z) = k (A.retract (A.e ((chartAt EV c).symm z)))
    rw [A.retract_e]
  rw [h3.fderiv]
  rfl

omit [FiniteDimensional ℝ F] in
theorem pullDeriv_ne_zero {h : F → V} {k : V → F} {W : Set F}
    (hhk : IsChartEmbedding (EV := EV) h k W) {x : V} (hx : x ∈ h '' W) {a : RN}
    (ha : a ∈ A.tangent x) (ha0 : a ≠ 0) : A.pullDeriv k x a ≠ 0 := by
  intro h0
  apply ha0
  set y := chartAt EV x x with hy
  have hyt : y ∈ (chartAt EV x).target := mem_chart_target EV x
  have hyx : (chartAt EV x).symm y = x := (chartAt EV x).left_inv (mem_chart_source EV x)
  rw [← hyx, ← A.range_diff hyt] at ha
  obtain ⟨w, rfl⟩ := ha
  have h1 := A.pullDeriv_diff hhk.isOpen_image hhk.contMDiffOn_inv hyt (hyx.symm ▸ hx) w
  rw [hyx] at h1
  have h2 : fderiv ℝ (k ∘ (chartAt EV x).symm) y w = 0 := h1.symm.trans h0
  have hkd : DifferentiableAt ℝ (k ∘ (chartAt EV x).symm) y := by
    have h3 : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, F) ∞ (k ∘ (chartAt EV x).symm) y := by
      refine ContMDiffAt.comp y (hhk.contMDiffOn_inv.contMDiffAt ?_)
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (x := x)).contMDiffAt
          ((chartAt EV x).open_target.mem_nhds hyt))
      exact hhk.isOpen_image.mem_nhds (hyx.symm ▸ hx)
    exact h3.contDiffAt.differentiableAt (by simp)
  have hhd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, EV) h (k x) :=
    (hhk.contMDiffOn.contMDiffAt
      (hhk.isOpen.mem_nhds (hhk.right_inv hx).2)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV x) x :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := x)).contMDiffAt
      ((chartAt EV x).open_source.mem_nhds (mem_chart_source EV x))).mdifferentiableAt (by simp)
  have hback : HasFDerivAt (chartAt EV x ∘ h) (fderiv ℝ (chartAt EV x ∘ h) (k x)) (k x) := by
    have h3 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, EV) (chartAt EV x ∘ h) (k x) :=
      MDifferentiableAt.comp (k x) ((hhk.right_inv hx).1.symm ▸ hcd) hhd
    exact h3.differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt ((chartAt EV x ∘ h) ∘ (k ∘ (chartAt EV x).symm))
      ((fderiv ℝ (chartAt EV x ∘ h) (k x)).comp (fderiv ℝ (k ∘ (chartAt EV x).symm) y)) y := by
    refine HasFDerivAt.comp y ?_ hkd.hasFDerivAt
    change HasFDerivAt _ _ (k ((chartAt EV x).symm y))
    rw [hyx]
    exact hback
  have hid : (chartAt EV x ∘ h) ∘ (k ∘ (chartAt EV x).symm) =ᶠ[𝓝 y] _root_.id := by
    have h3 : ∀ᶠ z in 𝓝 y, z ∈ (chartAt EV x).target ∧ (chartAt EV x).symm z ∈ h '' W := by
      refine Filter.inter_mem ((chartAt EV x).open_target.mem_nhds hyt) ?_
      exact ((chartAt EV x).continuousAt_symm hyt).preimage_mem_nhds
        (hhk.isOpen_image.mem_nhds (hyx.symm ▸ hx))
    filter_upwards [h3] with z hz
    change chartAt EV x (h (k ((chartAt EV x).symm z))) = z
    rw [(hhk.right_inv hz.2).1, (chartAt EV x).right_inv hz.1]
  have h4 := hcomp.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hid)
  have h5 := DFunLike.congr_fun h4 w
  rw [ContinuousLinearMap.comp_apply, h2, map_zero, ContinuousLinearMap.id_apply] at h5
  rw [← h5, map_zero]

omit [FiniteDimensional ℝ EV] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem exists_chartCutoff [T2Space V] {h : F → V} {k : V → F} {W : Set F}
    (hhk : IsChartEmbedding (EV := EV) h k W) {a : F} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsub : closedBall a R ⊆ W) [HasContDiffBump F] [FiniteDimensional ℝ F] :
    ∃ ρ : V → ℝ, ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc (0 : ℝ) 1) ∧
      tsupport ρ ⊆ h '' closedBall a R ∧ ∀ z ∈ closedBall a r, ρ (h z) = 1 := by
  classical
  let β : ContDiffBump a := ⟨r, R, hr, hrR⟩
  set ρ : V → ℝ := fun x => if x ∈ h '' W then β (k x) else 0 with hρ
  have hcomp : IsCompact (h '' closedBall a R) :=
    (isCompact_closedBall a R).image_of_continuousOn (hhk.contMDiffOn.continuousOn.mono hsub)
  have hsupp : support ρ ⊆ h '' closedBall a R := by
    intro x hx
    rw [mem_support] at hx
    simp only [hρ] at hx
    split_ifs at hx with hxW
    · have hm : k x ∈ support β := hx
      rw [β.support_eq] at hm
      exact ⟨k x, ball_subset_closedBall hm, (hhk.right_inv hxW).1⟩
    · exact absurd rfl hx
  have ht : tsupport ρ ⊆ h '' closedBall a R := closure_minimal hsupp hcomp.isClosed
  refine ⟨ρ, fun x => ?_, fun x => ?_, ht, fun z hz => ?_⟩
  · by_cases hx : x ∈ h '' W
    · have h1 : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ) ∞ (β ∘ k) x :=
        (β.contDiff (n := ⊤)).contMDiff.contMDiffAt.comp x
          (hhk.contMDiffOn_inv.contMDiffAt (hhk.isOpen_image.mem_nhds hx))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hhk.isOpen_image.mem_nhds hx] with y hy
      simp only [hρ, ite_eq_left hy, comp_apply]
    · have hx' : x ∉ tsupport ρ := fun h' => hx (image_mono hsub (ht h'))
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx'] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  · simp only [hρ]
    split_ifs
    · exact ⟨β.nonneg, β.le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have hzW : z ∈ W := hsub (closedBall_subset_closedBall hrR.le hz)
    simp only [hρ, ite_eq_left (mem_image_of_mem h hzW), hhk.left_inv z hzW]
    exact β.one_of_mem_closedBall hz

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem contMDiff_smul_of_tsupport {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ρ : V → ℝ} {f : V → G} {U : Set V} (hρ : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ) ∞ ρ)
    (hsub : tsupport ρ ⊆ U) (hf : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, G) ∞ f x) :
    ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, G) ∞ fun x => ρ x • f x := by
  intro x
  by_cases hx : x ∈ tsupport ρ
  · exact hρ.contMDiffAt.smul (hf x (hsub hx))
  · refine (contMDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

theorem exists_form_of_charts [T2Space V] {β : F →L[ℝ] F →L[ℝ] ℝ} (hβ : IsInnerForm β)
    {h₁ h₂ : F → V} {k₁ k₂ : V → F} {W₁ W₂ : Set F}
    (hc₁ : IsChartEmbedding (EV := EV) h₁ k₁ W₁) (hc₂ : IsChartEmbedding (EV := EV) h₂ k₂ W₂)
    (h01 : (0 : F) ∈ W₁) (h02 : (0 : F) ∈ W₂) (hne : h₁ 0 ≠ h₂ 0) :
    ∃ (B : V → RN →L[ℝ] RN →L[ℝ] ℝ) (δ : ℝ), A.IsForm B ∧ 0 < δ ∧ ball (0 : F) δ ⊆ W₁ ∧
      ball (0 : F) δ ⊆ W₂ ∧ Disjoint (h₁ '' ball 0 δ) (h₂ '' ball 0 δ) ∧
      (∀ x ∈ h₁ '' ball 0 δ, B x = A.pullForm β k₁ x) ∧
      ∀ x ∈ h₂ '' ball 0 δ, B x = A.pullForm β k₂ x := by
  have : HasContDiffBump F := inferInstance
  obtain ⟨O₁, O₂, hO₁, hO₂, h1O, h2O, hdis⟩ := t2_separation hne
  have hev : ∀ (h : F → V) (k : V → F) (W : Set F), IsChartEmbedding (EV := EV) h k W →
      (0 : F) ∈ W → ∀ O : Set V, IsOpen O → h 0 ∈ O → ∀ᶠ z in 𝓝 (0 : F), z ∈ W ∧ h z ∈ O := by
    intro h k W hc h0 O hO h0O
    refine Filter.inter_mem (hc.isOpen.mem_nhds h0) ?_
    exact (hc.contMDiffOn.continuousOn.continuousAt (hc.isOpen.mem_nhds h0)).preimage_mem_nhds
      (hO.mem_nhds h0O)
  obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hev h₁ k₁ W₁ hc₁ h01 O₁ hO₁ h1O).and (hev h₂ k₂ W₂ hc₂ h02 O₂ hO₂ h2O))
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hR : closedBall (0 : F) (2 * δ) ⊆ ball 0 ε := closedBall_subset_ball (by linarith)
  have hR1 : closedBall (0 : F) (2 * δ) ⊆ W₁ := fun z hz => (hsub z (hR hz)).1.1
  have hR2 : closedBall (0 : F) (2 * δ) ⊆ W₂ := fun z hz => (hsub z (hR hz)).2.1
  obtain ⟨ρ₁, hρ₁, hρ₁01, hρ₁s, hρ₁1⟩ := exists_chartCutoff hc₁ hδ0
    (show δ < 2 * δ by linarith) hR1
  obtain ⟨ρ₂, hρ₂, hρ₂01, hρ₂s, hρ₂1⟩ := exists_chartCutoff hc₂ hδ0
    (show δ < 2 * δ by linarith) hR2
  have hs1 : tsupport ρ₁ ⊆ h₁ '' W₁ := hρ₁s.trans (image_mono hR1)
  have hs2 : tsupport ρ₂ ⊆ h₂ '' W₂ := hρ₂s.trans (image_mono hR2)
  have hρ₁O : ∀ x, ρ₁ x ≠ 0 → x ∈ O₁ := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hρ₁s (subset_tsupport _ hx)
    exact (hsub z (hR hz)).1.2
  have hρ₂O : ∀ x, ρ₂ x ≠ 0 → x ∈ O₂ := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hρ₂s (subset_tsupport _ hx)
    exact (hsub z (hR hz)).2.2
  have hone : ∀ x, ρ₁ x = 0 ∨ ρ₂ x = 0 := by
    intro x
    by_contra h
    rw [not_or] at h
    exact disjoint_left.mp hdis (hρ₁O x h.1) (hρ₂O x h.2)
  set ρ₀ : V → ℝ := fun x => 1 - ρ₁ x - ρ₂ x with hρ₀
  have hρ₀0 : ∀ x, 0 ≤ ρ₀ x := by
    intro x
    simp only [hρ₀]
    rcases hone x with h | h
    · linarith [(hρ₂01 x).2]
    · linarith [(hρ₁01 x).2]
  set B : V → RN →L[ℝ] RN →L[ℝ] ℝ :=
    fun x => ρ₁ x • A.pullForm β k₁ x + ρ₂ x • A.pullForm β k₂ x + ρ₀ x • A.innerForm with hB
  have hBc : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, RN →L[ℝ] RN →L[ℝ] ℝ) ∞ B := by
    have e1 := contMDiff_smul_of_tsupport (EV := EV) (f := A.pullForm β k₁) hρ₁ hs1
      fun x hx => A.contMDiffAt_pullForm β hc₁.isOpen_image hc₁.contMDiffOn_inv hx
    have e2 := contMDiff_smul_of_tsupport (EV := EV) (f := A.pullForm β k₂) hρ₂ hs2
      fun x hx => A.contMDiffAt_pullForm β hc₂.isOpen_image hc₂.contMDiffOn_inv hx
    have hρ₀c : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ) ∞ ρ₀ := (contMDiff_const.sub hρ₁).sub hρ₂
    have e3 : ContMDiff 𝓘(ℝ, EV) 𝓘(ℝ, RN →L[ℝ] RN →L[ℝ] ℝ) ∞
        fun x => ρ₀ x • A.innerForm :=
      hρ₀c.smul contMDiff_const
    exact (e1.add e2).add e3
  have happ : ∀ x a b, B x a b = ρ₁ x * A.pullForm β k₁ x a b + ρ₂ x * A.pullForm β k₂ x a b +
      ρ₀ x * ⟪a, b⟫ := fun x a b => rfl
  have hform : A.IsForm B := by
    refine ⟨hBc, fun x a _ b _ => ?_, fun x a ha ha0 => ?_⟩
    · rw [happ, happ, real_inner_comm a b]
      have e₁ : A.pullForm β k₁ x a b = A.pullForm β k₁ x b a := hβ.symm _ _
      have e₂ : A.pullForm β k₂ x a b = A.pullForm β k₂ x b a := hβ.symm _ _
      rw [e₁, e₂]
    · rw [happ]
      have hpos : ∀ (h : F → V) (k : V → F) (W : Set F), IsChartEmbedding (EV := EV) h k W →
          x ∈ h '' W → 0 < A.pullForm β k x a a := fun h k W hc hx =>
        hβ.pos _ (A.pullDeriv_ne_zero hc hx ha ha0)
      have hterm : ∀ (ρ : V → ℝ) (h : F → V) (k : V → F) (W : Set F),
          IsChartEmbedding (EV := EV) h k W → tsupport ρ ⊆ h '' W → (∀ x, ρ x ∈ Icc (0 : ℝ) 1) →
          0 ≤ ρ x * A.pullForm β k x a a ∧ (ρ x ≠ 0 → 0 < ρ x * A.pullForm β k x a a) := by
        intro ρ h k W hc hs h01
        by_cases hρ : ρ x = 0
        · rw [hρ, zero_mul]
          exact ⟨le_rfl, fun h => absurd rfl h⟩
        · have h1 := hpos h k W hc (hs (subset_tsupport _ hρ))
          have h2 : 0 < ρ x := lt_of_le_of_ne (h01 x).1 (Ne.symm hρ)
          exact ⟨(mul_pos h2 h1).le, fun _ => mul_pos h2 h1⟩
      have t1 := hterm ρ₁ h₁ k₁ W₁ hc₁ hs1 hρ₁01
      have t2 := hterm ρ₂ h₂ k₂ W₂ hc₂ hs2 hρ₂01
      have hin : 0 < ⟪a, a⟫ := real_inner_self_pos.mpr ha0
      have t3 : 0 ≤ ρ₀ x * ⟪a, a⟫ := mul_nonneg (hρ₀0 x) hin.le
      by_cases h1 : ρ₁ x = 0
      · by_cases h2 : ρ₂ x = 0
        · have : ρ₀ x = 1 := by simp only [hρ₀, h1, h2, sub_zero]
          rw [this, one_mul]
          linarith [t1.1, t2.1]
        · linarith [t1.1, t2.2 h2]
      · linarith [t1.2 h1, t2.1]
  have hball : ball (0 : F) δ ⊆ ball 0 ε := ball_subset_ball (by linarith)
  refine ⟨B, δ, hform, hδ0, fun z hz => (hsub z (hball hz)).1.1,
    fun z hz => (hsub z (hball hz)).2.1, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact disjoint_left.mp hdis (hsub z (hball hz)).1.2 (hwz ▸ (hsub w (hball hw)).2.2)
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : ρ₁ (h₁ z) = 1 := hρ₁1 z (ball_subset_closedBall hz)
    have h2 : ρ₂ (h₁ z) = 0 := (hone _).resolve_left (by rw [h1]; exact one_ne_zero)
    simp only [hB, hρ₀, h1, h2, one_smul, zero_smul, add_zero, sub_self]
  · rintro _ ⟨z, hz, rfl⟩
    have h2 : ρ₂ (h₂ z) = 1 := hρ₂1 z (ball_subset_closedBall hz)
    have h1 : ρ₁ (h₂ z) = 0 := (hone _).resolve_right (by rw [h2]; exact one_ne_zero)
    simp only [hB, hρ₀, h1, h2, one_smul, zero_smul, zero_add, sub_self, sub_zero, add_zero]

theorem isGeodesicAt_flat {β : F →L[ℝ] F →L[ℝ] ℝ} (hβ : IsInnerForm β) {h : F → V} {k : V → F}
    {W : Set F} (hhk : IsChartEmbedding (EV := EV) h k W) {B : V → RN →L[ℝ] RN →L[ℝ] ℝ}
    (hB : A.IsForm B) {U : Set V} (hU : IsOpen U) (hUW : U ⊆ h '' W)
    (hflat : ∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x, B x a b = A.pullForm β k x a b)
    (hdim : finrank ℝ EV = finrank ℝ F) {a v : F}
    {t : ℝ} (ht : a + t • v ∈ W)
    (htU : h (a + t • v) ∈ U) :
    IsGeodesicAt (A.formMetric hB) (fun s => h (a + s • v)) t := by
  set γ : ℝ → V := fun s => h (a + s • v) with hγ
  have hline : Continuous fun s : ℝ => a + s • v := by fun_prop
  have hγc : ContinuousAt γ t :=
    ContinuousAt.comp (x := t) (f := fun s : ℝ => a + s • v)
      (hhk.contMDiffOn.continuousOn.continuousAt (hhk.isOpen.mem_nhds ht)) hline.continuousAt
  set c := γ t with hc
  set e := chartAt EV c with he
  set L : EV ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq hdim with hL
  set τ : EV → EV := L.symm ∘ k ∘ e.symm with hτ
  set Ω : Set EV := e.target ∩ e.symm ⁻¹' U with hΩ
  have hΩo : IsOpen Ω := e.isOpen_inter_preimage_symm hU
  have hkc : ContDiffOn ℝ ∞ (k ∘ e.symm) Ω := by
    have h1 : ContMDiffOn 𝓘(ℝ, EV) 𝓘(ℝ, F) ∞ (k ∘ e.symm) Ω :=
      (hhk.contMDiffOn_inv.mono hUW).comp
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EV)) (x := c)).mono inter_subset_left) fun y hy => hy.2
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hτc : ContDiffOn ℝ ∞ τ Ω := L.symm.contDiff.comp_contDiffOn hkc
  have hmem : ∀ᶠ s in 𝓝 t, a + s • v ∈ W ∧ γ s ∈ U ∧ γ s ∈ e.source := by
    have h1 := hline.continuousAt.preimage_mem_nhds (x := t) (hhk.isOpen.mem_nhds ht)
    have h2 := hγc.preimage_mem_nhds (hU.mem_nhds htU)
    have h3 := hγc.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source EV c))
    filter_upwards [h1, h2, h3] with s x y z
    exact ⟨x, y, z⟩
  set u : ℝ → EV := e ∘ γ with hu
  have huΩ : ∀ s, γ s ∈ U → γ s ∈ e.source → u s ∈ Ω := by
    intro s x y
    refine ⟨e.map_source y, ?_⟩
    change e.symm (e (γ s)) ∈ U
    rw [e.left_inv y]
    exact x
  have hτu : ∀ s, a + s • v ∈ W → γ s ∈ e.source → τ (u s) = L.symm (a + s • v) := by
    intro s x y
    change L.symm (k (e.symm (e (γ s)))) = _
    rw [e.left_inv y]
    exact congrArg L.symm (hhk.left_inv _ x)
  have hud : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u s := by
    filter_upwards [hmem.eventually_nhds] with s hs
    obtain ⟨x, y, z⟩ := hs.self_of_nhds
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ u s := by
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun s : ℝ => a + s • v) s :=
        (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
      have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ γ s :=
        ContMDiffAt.comp (x := s) (f := fun s : ℝ => a + s • v)
          (hhk.contMDiffOn.contMDiffAt (hhk.isOpen.mem_nhds x)) h2
      exact ((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := c)).contMDiffAt
        (e.open_source.mem_nhds z)).comp s h3
    exact h1.contDiffAt.differentiableAt (by simp)
  have huc : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ ∞ u s := by
    filter_upwards [hmem.eventually_nhds] with s hs
    obtain ⟨x, y, z⟩ := hs.self_of_nhds
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun s : ℝ => a + s • v) s :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffAt
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EV) ∞ γ s :=
      ContMDiffAt.comp (x := s) (f := fun s : ℝ => a + s • v)
        (hhk.contMDiffOn.contMDiffAt (hhk.isOpen.mem_nhds x)) h2
    exact (((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (x := c)).contMDiffAt
      (e.open_source.mem_nhds z)).comp s h3).contDiffAt
  refine ⟨hγc, c, mem_chart_source EV c, deriv u, ?_⟩
  filter_upwards [hmem.eventually_nhds, huc.eventually_nhds] with s hs hcs'
  have hcs := hcs'.self_of_nhds
  obtain ⟨x, y, z⟩ := hs.self_of_nhds
  have hsΩ : u s ∈ Ω := huΩ s y z
  have hu1 : HasDerivAt u (deriv u s) s := (hcs.differentiableAt (by simp)).hasDerivAt
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) s) s := by
    have h1 : ContDiffAt ℝ 1 (deriv u) s :=
      ((hcs.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
          (Eventually.of_forall fun r => (fderiv_apply_one_eq_deriv).symm)
    exact (h1.differentiableAt (by simp)).hasDerivAt
  refine ⟨hu1, hu2.congr_deriv ?_⟩
  have hG : IsMetricOn ((A.formMetric hB).form c) Ω :=
    ⟨((A.formMetric hB).isMetricOn c).contDiffOn.mono inter_subset_left,
      fun w hw => ((A.formMetric hB).isMetricOn c).symm w hw.1,
      fun w hw => ((A.formMetric hB).isMetricOn c).pos w hw.1⟩
  set H : EV → EV →L[ℝ] EV →L[ℝ] ℝ := fun _ => β.bilinearComp (L : EV →L[ℝ] F) (L : EV →L[ℝ] F)
    with hHdef
  have hH : IsMetricOn H univ :=
    ⟨contDiffOn_const, fun _ _ p q => hβ.symm _ _, fun _ _ p hp =>
      hβ.pos _ fun h => hp (L.injective (h.trans (map_zero L).symm))⟩
  have hHz : ∀ (w p q : EV), christoffel H w p q = 0 := by
    intro w p q
    have h0 : koszul H w p q = 0 := by
      refine ContinuousLinearMap.ext fun d => ?_
      rw [koszul_apply]
      simp [hHdef]
    rw [christoffel, h0, map_zero]
  have hpull : ∀ w ∈ Ω, ∀ p q, (A.formMetric hB).form c w p q =
      H (τ w) (fderiv ℝ τ w p) (fderiv ℝ τ w q) := by
    intro w hw p q
    have hfd : ∀ r, L (fderiv ℝ τ w r) = fderiv ℝ (k ∘ e.symm) w r := by
      intro r
      have h1 : HasFDerivAt τ ((L.symm : F →L[ℝ] EV).comp (fderiv ℝ (k ∘ e.symm) w)) w :=
        (L.symm : F →L[ℝ] EV).hasFDerivAt.comp w
          ((hkc.contDiffAt (hΩo.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
      rw [h1.fderiv]
      exact L.apply_symm_apply _
    change _ = β (L (fderiv ℝ τ w p)) (L (fderiv ℝ τ w q))
    rw [hfd, hfd]
    have hmem : ∀ r, A.diff c w r ∈ A.tangent (e.symm w) := fun r => by
      rw [← A.range_diff hw.1]
      exact ⟨r, rfl⟩
    change B (e.symm w) (A.diff c w p) (A.diff c w q) = _
    rw [hflat _ hw.2 _ (hmem p) _ (hmem q)]
    change β (A.pullDeriv k (e.symm w) (A.diff c w p)) (A.pullDeriv k (e.symm w) (A.diff c w q)) = _
    rw [A.pullDeriv_diff hhk.isOpen_image hhk.contMDiffOn_inv hw.1 (hUW hw.2),
      A.pullDeriv_diff hhk.isOpen_image hhk.contMDiffOn_inv hw.1 (hUW hw.2)]
  have key := hG.christoffel_transform hH hΩo isOpen_univ hτc (mapsTo_univ _ _) hpull hsΩ
    (deriv u s) (deriv u s)
  rw [hHz, zero_add] at key
  have hτs : ContDiffAt ℝ ∞ τ (u s) := hτc.contDiffAt (hΩo.mem_nhds hsΩ)
  have h1 : (fun r => fderiv ℝ τ (u r) (deriv u r)) =ᶠ[𝓝 s] fun _ => L.symm v := by
    filter_upwards [hs.eventually_nhds, hcs'] with r hr hcr
    obtain ⟨x', y', z'⟩ := hr.self_of_nhds
    have h2 : HasDerivAt (τ ∘ u) (fderiv ℝ τ (u r) (deriv u r)) r :=
      ((hτc.contDiffAt (hΩo.mem_nhds (huΩ r y' z'))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt r (hcr.differentiableAt (by simp)).hasDerivAt
    have h3 : HasDerivAt (τ ∘ u) (L.symm v) r := by
      have h4 : HasDerivAt (fun q : ℝ => L.symm (a + q • v)) (L.symm v) r := by
        have h5 : HasDerivAt (fun q : ℝ => a + q • v) v r := by
          simpa using ((hasDerivAt_id r).smul_const v).const_add a
        exact (L.symm : F →L[ℝ] EV).hasFDerivAt.comp_hasDerivAt r h5
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [hr] with q hq
      exact hτu q hq.1 hq.2.2
    exact h2.unique h3
  have h2 : HasDerivAt (fun r => fderiv ℝ τ (u r) (deriv u r))
      (fderiv ℝ τ (u s) (deriv (deriv u) s) +
        fderiv ℝ (fderiv ℝ τ) (u s) (deriv u s) (deriv u s)) s := by
    have h3 := ((hτs.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s hu1
    have h4 := h3.clm_apply hu2
    rwa [add_comm] at h4
  have h3 := h2.unique ((hasDerivAt_const s (L.symm v)).congr_of_eventuallyEq h1)
  have hinj : Injective (fderiv ℝ τ (u s)) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    by_contra h0
    have := hG.pos (u s) hsΩ p h0
    rw [hpull _ hsΩ, hp] at this
    simp at this
  refine hinj ?_
  change fderiv ℝ τ (u s) (deriv (deriv u) s) =
    fderiv ℝ τ (u s) (-christoffel ((A.formMetric hB).form c) (e (γ s)) (deriv u s) (deriv u s))
  rw [show e (γ s) = u s from rfl, map_neg, key]
  exact eq_neg_of_add_eq_zero_left h3

theorem expA_flat [T2Space V] {β : F →L[ℝ] F →L[ℝ] ℝ} (hβ : IsInnerForm β) {h : F → V}
    {k : V → F} {W : Set F} (hhk : IsChartEmbedding (EV := EV) h k W)
    {B : V → RN →L[ℝ] RN →L[ℝ] ℝ} (hB : A.IsForm B) {U : Set V} (hU : IsOpen U)
    (hUW : U ⊆ h '' W)
    (hflat : ∀ x ∈ U, ∀ a ∈ A.tangent x, ∀ b ∈ A.tangent x, B x a b = A.pullForm β k x a b)
    (hdim : finrank ℝ EV = finrank ℝ F) {a v : F}
    (hseg : ∀ t ∈ Ioo (-2 : ℝ) 2, a + t • v ∈ W ∧ h (a + t • v) ∈ U) :
    A.expA (A.formMetric hB) (h a) (fderiv ℝ (A.e ∘ h) a v) = h (a + v) := by
  have h00 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have haW : a ∈ W := by
    have := (hseg 0 h00).1
    rwa [zero_smul, add_zero] at this
  set γ : ℝ → V := fun s => h (a + s • v) with hγ
  have hγ0 : γ 0 = h a := by simp only [hγ, zero_smul, add_zero]
  set c := h a with hc
  set e := chartAt EV c with he
  have hgeo : IsGeodesicSegment (A.formMetric hB) c
      (A.lift c (fderiv ℝ (A.e ∘ h) a v)) γ := by
    refine ⟨hγ0, ?_, fun t ht => A.isGeodesicAt_flat hβ hhk hB hU hUW hflat hdim (hseg t ht).1
      (hseg t ht).2⟩
    have hh : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, EV) h a :=
      (hhk.contMDiffOn.contMDiffAt (hhk.isOpen.mem_nhds haW)).mdifferentiableAt (by simp)
    have hec : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) e (h a) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, EV)) (n := ∞) (x := c)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source EV c))).mdifferentiableAt (by simp)
    have heh : DifferentiableAt ℝ (e ∘ h) a := (MDifferentiableAt.comp a hec hh).differentiableAt
    have hl : HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    have h1 : HasDerivAt (e ∘ γ) (fderiv ℝ (e ∘ h) a v) 0 := by
      have h2 : HasFDerivAt (e ∘ h) (fderiv ℝ (e ∘ h) a) (a + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact heh.hasFDerivAt
      exact h2.comp_hasDerivAt 0 hl
    rw [h1.deriv]
    have hy : e c ∈ e.target := mem_chart_target EV c
    have hcc : e.symm (e c) = c := e.left_inv (mem_chart_source EV c)
    have h3 : HasFDerivAt (A.e ∘ h) ((A.diff c (e c)).comp (fderiv ℝ (e ∘ h) a)) a := by
      have h4 : HasFDerivAt (A.e ∘ e.symm) (A.diff c (e c)) ((e ∘ h) a) :=
        A.hasFDerivAt_comp_symm hy
      refine (h4.comp a heh.hasFDerivAt).congr_of_eventuallyEq ?_
      have h5 : ∀ᶠ z in 𝓝 a, h z ∈ e.source :=
        (hhk.contMDiffOn.continuousOn.continuousAt
          (hhk.isOpen.mem_nhds haW)).preimage_mem_nhds
          (e.open_source.mem_nhds (mem_chart_source EV c))
      filter_upwards [h5] with z hz
      change A.e (h z) = A.e (e.symm (e (h z)))
      rw [e.left_inv hz]
    change _ = A.coleft c (e c) (fderiv ℝ (A.e ∘ h) a v)
    rw [h3.fderiv, ContinuousLinearMap.comp_apply, A.coleft_diff hy]
  have h1 := hgeo.expMap_eq
  change expMap (A.formMetric hB) c (A.lift c (fderiv ℝ (A.e ∘ h) a v)) = _
  rw [h1]
  simp only [hγ, one_smul]

end Ambient

end Novikov.SmoothCobordism.Whitney
