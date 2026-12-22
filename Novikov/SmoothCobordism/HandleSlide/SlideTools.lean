module

public import Novikov.SmoothCobordism.HandleSlide.Disk
public import Novikov.SmoothCobordism.Rearrange.Orbits
public import Novikov.SmoothCobordism.SphereSum.Model
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.Remove
public import Novikov.SmoothCobordism.Whitney.Statements
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Whitney SphereSum

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

section Partial

variable {E₁ H₁ E₂ H₂ E₃ H₃ M₁ M₂ M₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃] [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [TopologicalSpace M₃]
  [ChartedSpace H₃ M₃] {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
  {I₃ : ModelWithCorners ℝ E₃ H₃}

def ofDiffeo (D : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞ where
  toFun := D
  invFun := D.symm
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' x _ := D.symm_apply_apply x
  right_inv' y _ := D.apply_symm_apply y
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := D.contMDiff.contMDiffOn
  contMDiffOn_invFun := D.symm.contMDiff.contMDiffOn

def symmPD (Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) : PartialDiffeomorph I₂ I₁ M₂ M₁ ∞ where
  toFun := Φ.invFun
  invFun := Φ.toFun
  source := Φ.target
  target := Φ.source
  map_source' _ h := Φ.map_target' h
  map_target' _ h := Φ.map_source' h
  left_inv' _ h := Φ.right_inv' h
  right_inv' _ h := Φ.left_inv' h
  open_source := Φ.open_target
  open_target := Φ.open_source
  contMDiffOn_toFun := Φ.contMDiffOn_invFun
  contMDiffOn_invFun := Φ.contMDiffOn_toFun

def compPD (Φ : PartialDiffeomorph I₁ I₂ M₁ M₂ ∞) (Ψ : PartialDiffeomorph I₂ I₃ M₂ M₃ ∞) :
    PartialDiffeomorph I₁ I₃ M₁ M₃ ∞ where
  toFun x := Ψ.toFun (Φ.toFun x)
  invFun y := Φ.invFun (Ψ.invFun y)
  source := Φ.source ∩ Φ.toFun ⁻¹' Ψ.source
  target := Ψ.target ∩ Ψ.invFun ⁻¹' Φ.target
  map_source' x h := ⟨Ψ.map_source' h.2, by
    change Ψ.invFun (Ψ.toFun (Φ.toFun x)) ∈ Φ.target
    rw [Ψ.left_inv' h.2]
    exact Φ.map_source' h.1⟩
  map_target' y h := ⟨Φ.map_target' h.2, by
    change Φ.toFun (Φ.invFun (Ψ.invFun y)) ∈ Ψ.source
    rw [Φ.right_inv' h.2]
    exact Ψ.map_target' h.1⟩
  left_inv' x h := by
    rw [Ψ.left_inv' h.2, Φ.left_inv' h.1]
  right_inv' y h := by
    rw [Φ.right_inv' h.2, Ψ.right_inv' h.1]
  open_source := Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source Ψ.open_source
  open_target := Ψ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Ψ.open_target Φ.open_target
  contMDiffOn_toFun := Ψ.contMDiffOn_toFun.comp
    (Φ.contMDiffOn_toFun.mono inter_subset_left) fun _ h => h.2
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.comp
    (Ψ.contMDiffOn_invFun.mono inter_subset_left) fun _ h => h.2

end Partial

theorem flow_congr (ξ η : f.GradientLikeField) {y : c.total} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ s ∈ Icc 0 a, ξ.toFun (flow η s y) = η.toFun (flow η s y)) :
    flow η a y = flow ξ a y := by
  have key := flow_eq_of_isMIntegralCurveOn_smul ξ (α := fun t => flow η t y)
    (h := fun _ => 1) continuous_const ha (fun t ht => by
      have h₁ := (isMIntegralCurve_flow η y t).hasMFDerivWithinAt (s := Icc 0 a)
      have e : Rearrange.field η (flow η t y) = (1 : ℝ) • Rearrange.field ξ (flow η t y) := by
        rw [one_smul]
        change Rearrange.speed (f (flow η t y)) • η.toFun (flow η t y) =
          Rearrange.speed (f (flow η t y)) • ξ.toFun (flow η t y)
        rw [h t ht]
      rw [e] at h₁
      exact h₁)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, flow_zero] using key

theorem leftHandSet_eq_of_eqOn (ξ η : f.GradientLikeField) {w : ℝ}
    (h : ∀ x, f x ≤ w → ξ.toFun x = η.toFun x) {p : c.total} (hp : f p ≤ w) :
    ξ.leftHandSet p = η.leftHandSet p := by
  have key : ∀ (ξ η : f.GradientLikeField), (∀ x, f x ≤ w → ξ.toFun x = η.toFun x) →
      ξ.leftHandSet p ⊆ η.leftHandSet p := by
    rintro ξ η h x ⟨γ, h0, hγ, ht⟩
    refine ⟨γ, h0, fun t ht' => ?_, ht⟩
    have e : ξ.toFun (γ t) = η.toFun (γ t) :=
      h _ ((ξ.apply_le_of_mem_leftHandSet hγ ht ht').trans hp)
    rw [← e]
    exact hγ t ht'
  exact Subset.antisymm (key ξ η h) (key η ξ fun x hx => (h x hx).symm)

theorem mem_rightHandSet_iff_of_eqOn (ξ η : f.GradientLikeField) {w : ℝ}
    (h : ∀ x, f x ≤ w → ξ.toFun x = η.toFun x) {p x : c.total} (hx : f x ≤ w) :
    x ∈ ξ.rightHandSet p ↔ x ∈ η.rightHandSet p := by
  have key : ∀ (ξ η : f.GradientLikeField), (∀ x, f x ≤ w → ξ.toFun x = η.toFun x) →
      x ∈ ξ.rightHandSet p → x ∈ η.rightHandSet p := by
    rintro ξ η h ⟨γ, h0, hγ, ht⟩
    refine ⟨γ, h0, fun t ht' => ?_, ht⟩
    have hmono := ξ.monotoneOn_comp_integralCurve (convex_Iic 0) hγ
    have h₁ : f (γ t) ≤ f (γ 0) := hmono ht' self_mem_Iic ht'
    rw [h0] at h₁
    have e : ξ.toFun (γ t) = η.toFun (γ t) := h _ (h₁.trans hx)
    rw [← e]
    exact hγ t ht'
  exact ⟨key ξ η h, key η ξ fun x hx => (h x hx).symm⟩

theorem rightHandSet_of_eqOn_above (ξ η : f.GradientLikeField) {w : ℝ}
    (h : ∀ x, w ≤ f x → ξ.toFun x = η.toFun x) {p x : c.total} (hp : w ≤ f p)
    (hx : x ∈ ξ.rightHandSet p) : x ∈ η.rightHandSet p := by
  obtain ⟨γ, h0, hγ, ht⟩ := hx
  refine ⟨γ, h0, fun t ht' => ?_, ht⟩
  have e : ξ.toFun (γ t) = η.toFun (γ t) :=
    h _ (hp.trans (ξ.le_apply_of_mem_rightHandSet hγ ht ht'))
  rw [← e]
  exact hγ t ht'

theorem leftHandSet_of_eqOn_above (ξ η : f.GradientLikeField) {w : ℝ}
    (h : ∀ x, w ≤ f x → ξ.toFun x = η.toFun x) {p x : c.total} (hxw : w ≤ f x)
    (hx : x ∈ ξ.leftHandSet p) : x ∈ η.leftHandSet p := by
  obtain ⟨γ, h0, hγ, ht⟩ := hx
  refine ⟨γ, h0, fun t ht' => ?_, ht⟩
  have hmono := ξ.monotoneOn_comp_integralCurve (convex_Ici 0) hγ
  have h₁ : f (γ 0) ≤ f (γ t) := hmono self_mem_Ici ht' ht'
  rw [h0] at h₁
  have e : ξ.toFun (γ t) = η.toFun (γ t) := h _ (hxw.trans h₁)
  rw [← e]
  exact hγ t ht'

theorem path_trans_congr {X : Type*} [TopologicalSpace X] {x a₁ a₂ b₁ b₂ : X} (δ₁ : Path x a₁)
    (δ₂ : Path x a₂) (γ₁ : Path a₁ b₁) (γ₂ : Path a₂ b₂) (h : b₁ = b₂) (hδ : ∀ t, δ₁ t = δ₂ t)
    (ha : a₂ = a₁)
    (hγ : Path.Homotopic.Quotient.mk (γ₁.cast ha h.symm) = Path.Homotopic.Quotient.mk γ₂) :
    Path.Homotopic.Quotient.mk (δ₁.trans γ₁) =
      Path.Homotopic.Quotient.mk ((δ₂.trans γ₂).cast rfl h) := by
  subst ha
  subst h
  have e : δ₁ = δ₂ := Path.ext (funext hδ)
  subst e
  change Path.Homotopic.Quotient.mk (δ₁.trans γ₁) = Path.Homotopic.Quotient.mk (δ₁.trans γ₂)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, ← hγ]
  rfl

theorem quotient_symm_trans_rev {X : Type*} [TopologicalSpace X] {a b z : X}
    (p : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b z) :
    (p.trans r).symm = r.symm.trans p.symm := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_symm]

theorem quotient_symm_symm {X : Type*} [TopologicalSpace X] {a b : X}
    (p : Path.Homotopic.Quotient a b) : p.symm.symm = p := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

theorem quotient_cancel_right {X : Type*} [TopologicalSpace X] {a b z : X}
    (p : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b z) :
    p.symm.trans (p.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem quotient_cancel_left {X : Type*} [TopologicalSpace X] {a b z : X}
    (p : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient a z) :
    p.trans (p.symm.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem fingerLoop_algebra {X : Type*} [TopologicalSpace X]
    {x a b c' d e g z0 z1 w1 nn gq v4 vv : X}
    (arci : Path.Homotopic.Quotient x a) (lam : Path.Homotopic.Quotient a b)
    (A : Path.Homotopic.Quotient b c') (B : Path.Homotopic.Quotient c' d)
    (arcj : Path.Homotopic.Quotient x e) (Hp : Path.Homotopic.Quotient e g)
    (G : Path.Homotopic.Quotient g d) (k0 : Path.Homotopic.Quotient z1 b)
    (k1 : Path.Homotopic.Quotient w1 c') (k2 : Path.Homotopic.Quotient vv d)
    (ia : Path.Homotopic.Quotient z1 w1) (iv' : Path.Homotopic.Quotient w1 vv)
    (i1 : Path.Homotopic.Quotient z1 nn) (i2 : Path.Homotopic.Quotient nn v4)
    (iv : Path.Homotopic.Quotient v4 w1) (i0 : Path.Homotopic.Quotient v4 vv)
    (seg : Path.Homotopic.Quotient z0 nn) (δ : Path.Homotopic.Quotient nn gq)
    (ksp : Path.Homotopic.Quotient g gq) (βq : Path.Homotopic.Quotient gq vv)
    (P : Path.Homotopic.Quotient z0 z1)
    (hA : A = k0.symm.trans (ia.trans k1)) (hB : B = k1.symm.trans (iv'.trans k2))
    (ha : ia = i1.trans (i2.trans iv)) (hv : iv.trans iv' = i0)
    (h1 : i1 = P.symm.trans seg)
    (hP : P = seg.trans (δ.trans (ksp.symm.trans (Hp.symm.trans (arcj.symm.trans
      (arci.trans (lam.trans k0.symm)))))))
    (hdisc : δ.symm.trans (i2.trans i0) = βq) (hG : G = ksp.trans (βq.trans k2)) :
    arci.trans (lam.trans (A.trans B)) = (arcj.trans Hp).trans G := by
  subst hA hB ha h1 hP hG hv hdisc
  simp only [quotient_symm_trans_rev, quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc,
    quotient_cancel_left, quotient_cancel_right]

theorem orientationSign_eventually {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (o o' : ManifoldOrientation (EuclideanSpace ℝ (Fin d)) M) {H : M → M} {x₁ : M}
    (hH : ∀ᶠ x in 𝓝 x₁, ContMDiffAt (𝓡 d) (𝓡 d) ∞ H x)
    (hdet : (show EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) from
      mfderiv (𝓡 d) (𝓡 d) H x₁).det ≠ 0) :
    ∀ᶠ x in 𝓝 x₁,
      (o.sign x : ℤ) * (SignType.sign (show EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) from mfderiv (𝓡 d) (𝓡 d) H x).det : ℤ) * (o'.sign (H x) : ℤ) =
      (o.sign x₁ : ℤ) * (SignType.sign (show EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d) from mfderiv (𝓡 d) (𝓡 d) H x₁).det : ℤ) *
        (o'.sign (H x₁) : ℤ) := by
  set E := EuclideanSpace ℝ (Fin d) with hE
  set φ := chartAt E x₁ with hφ
  set ψ := chartAt E (H x₁) with hψ
  set G : E → E := ψ ∘ H ∘ φ.symm with hG
  have hH1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ H x₁ := hH.self_of_nhds
  have hHc : ContinuousAt H x₁ := hH1.continuousAt
  have hsrc : ∀ᶠ x in 𝓝 x₁, x ∈ φ.source ∧ H x ∈ ψ.source ∧
      ContMDiffAt (𝓡 d) (𝓡 d) ∞ H x := by
    have h₁ : ∀ᶠ x in 𝓝 x₁, x ∈ φ.source :=
      φ.open_source.mem_nhds (mem_chart_source E x₁)
    have h₂ : ∀ᶠ x in 𝓝 x₁, H x ∈ ψ.source :=
      hHc.eventually (ψ.open_source.mem_nhds (mem_chart_source E (H x₁)))
    exact h₁.and (h₂.and hH)
  have hφd : ∀ x ∈ φ.source, MDifferentiableAt (𝓡 d) (𝓡 d) φ x := fun x hx =>
    mdifferentiableAt_atlas (chart_mem_atlas E x₁) hx
  have hψd : ∀ x ∈ ψ.source, MDifferentiableAt (𝓡 d) (𝓡 d) ψ x := fun x hx =>
    mdifferentiableAt_atlas (chart_mem_atlas E (H x₁)) hx
  have hGs : ∀ x, x ∈ φ.source → H x ∈ ψ.source → ContMDiffAt (𝓡 d) (𝓡 d) ∞ H x →
      ContDiffAt ℝ ∞ G (φ x) := by
    intro x hx hHx hs
    have h₁ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ φ.symm (φ x) :=
      (contMDiffOn_chart_symm (I := 𝓡 d) (x := x₁)).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source hx))
    have h₂ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ ψ (H x) :=
      (contMDiffOn_chart (I := 𝓡 d) (x := H x₁)).contMDiffAt (ψ.open_source.mem_nhds hHx)
    have h₃ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ (H ∘ φ.symm) (φ x) := by
      have hs' : ContMDiffAt (𝓡 d) (𝓡 d) ∞ H (φ.symm (φ x)) := by rwa [φ.left_inv hx]
      exact hs'.comp _ h₁
    have h₄ : ContMDiffAt (𝓡 d) (𝓡 d) ∞ ψ ((H ∘ φ.symm) (φ x)) := by
      change ContMDiffAt (𝓡 d) (𝓡 d) ∞ ψ (H (φ.symm (φ x)))
      rwa [φ.left_inv hx]
    exact (h₄.comp _ h₃).contDiffAt
  have hchain : ∀ x, x ∈ φ.source → H x ∈ ψ.source → ContMDiffAt (𝓡 d) (𝓡 d) ∞ H x →
      ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) ψ (H x)).det) *
        ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) H x).det) =
      (fderiv ℝ G (φ x)).det *
        ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) φ x).det) := by
    intro x hx hHx hs
    have hHd : MDifferentiableAt (𝓡 d) (𝓡 d) H x := hs.mdifferentiableAt (by simp)
    have h₁ := mfderiv_comp x (hψd _ hHx) hHd
    have hGd : DifferentiableAt ℝ G (φ x) := (hGs x hx hHx hs).differentiableAt (by simp)
    have h₂ := mfderiv_comp x hGd.mdifferentiableAt (hφd x hx)
    have e : (ψ ∘ H) =ᶠ[𝓝 x] (G ∘ φ) := by
      filter_upwards [φ.open_source.mem_nhds hx] with z hz
      change ψ (H z) = ψ (H (φ.symm (φ z)))
      rw [φ.left_inv hz]
    rw [e.mfderiv_eq] at h₁
    have h₃ := h₁.symm.trans h₂
    rw [mfderiv_eq_fderiv] at h₃
    have h₄ : (show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) ψ (H x)).comp
          (show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) H x) =
        (fderiv ℝ G (φ x)).comp (show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) φ x) := h₃
    have h₅ := congrArg ContinuousLinearMap.det h₄
    unfold ContinuousLinearMap.det at h₅ ⊢
    exact (LinearMap.det_comp _ _).symm.trans (h₅.trans (LinearMap.det_comp _ _))
  have hx₁ : x₁ ∈ φ.source := mem_chart_source E x₁
  have hHx₁ : H x₁ ∈ ψ.source := mem_chart_source E (H x₁)
  have hsign : ∀ x, x ∈ φ.source → H x ∈ ψ.source → ContMDiffAt (𝓡 d) (𝓡 d) ∞ H x →
      (o.sign x : ℤ) = o.sign x₁ * SignType.sign
        ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) φ x).det) →
      (o'.sign (H x) : ℤ) = o'.sign (H x₁) * SignType.sign
        ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) ψ (H x)).det) →
      (o.sign x : ℤ) * (SignType.sign ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) H x).det) : ℤ) *
        (o'.sign (H x) : ℤ) =
      (o.sign x₁ : ℤ) * (SignType.sign (fderiv ℝ G (φ x)).det : ℤ) * (o'.sign (H x₁) : ℤ) := by
    intro x hx hHx hs e₁ e₂
    have h := congrArg (fun r : ℝ => (SignType.sign r : ℤ)) (hchain x hx hHx hs)
    simp only [sign_mul, SignType.coe_mul] at h
    have hu : (o.sign x : ℤ) * o.sign x = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hu₁ : (o.sign x₁ : ℤ) * o.sign x₁ = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    set s := (SignType.sign ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) φ x).det) : ℤ) with hs'
    have hss : s * s = 1 := by
      have h' : s = o.sign x₁ * o.sign x := by
        rw [e₁, ← mul_assoc, hu₁, one_mul]
      rw [h', mul_mul_mul_comm, hu₁, hu, one_mul]
    rw [e₁, e₂]
    linear_combination ((o.sign x₁ : ℤ) * s * o'.sign (H x₁)) * h +
      ((o.sign x₁ : ℤ) * (SignType.sign (fderiv ℝ G (φ x)).det : ℤ) * o'.sign (H x₁)) * hss
  have hcomp₁ : ∀ᶠ x in 𝓝 x₁, (o.sign x : ℤ) = o.sign x₁ * SignType.sign
      ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) φ x).det) := o.compatible x₁
  have hcomp₂ : ∀ᶠ x in 𝓝 x₁, (o'.sign (H x) : ℤ) = o'.sign (H x₁) * SignType.sign
      ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) ψ (H x)).det) :=
    hHc.eventually (o'.compatible (H x₁))
  have hdetG : (fderiv ℝ G (φ x₁)).det ≠ 0 := by
    intro h0
    have h := hchain x₁ hx₁ hHx₁ hH1
    rw [h0, zero_mul] at h
    rcases mul_eq_zero.1 h with h' | h'
    · have h₂ := o'.compatible (H x₁)
      have h₃ := h₂.self_of_nhds
      change (o'.sign (H x₁) : ℤ) = o'.sign (H x₁) * SignType.sign
        ((show E →L[ℝ] E from mfderiv (𝓡 d) (𝓡 d) ψ (H x₁)).det) at h₃
      rw [h', sign_zero, SignType.coe_zero, mul_zero] at h₃
      exact (o'.sign (H x₁)).ne_zero h₃
    · exact hdet h'
  have hconst : ∀ᶠ x in 𝓝 x₁,
      SignType.sign (fderiv ℝ G (φ x)).det = SignType.sign (fderiv ℝ G (φ x₁)).det := by
    have h₁ : ContinuousAt (fun z => (fderiv ℝ G z).det) (φ x₁) :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hGs x₁ hx₁ hHx₁ hH1).continuousAt_fderiv (by simp))
    have h₂ : ContinuousAt (fun x => (fderiv ℝ G (φ x)).det) x₁ :=
      h₁.comp (f := φ) (φ.continuousAt hx₁)
    rcases lt_or_gt_of_ne hdetG with h | h
    · filter_upwards [h₂.eventually (gt_mem_nhds h)] with x hx
      rw [sign_neg hx, sign_neg h]
    · filter_upwards [h₂.eventually (lt_mem_nhds h)] with x hx
      rw [sign_pos hx, sign_pos h]
  have h₁ := hsign x₁ hx₁ hHx₁ hH1 hcomp₁.self_of_nhds hcomp₂.self_of_nhds
  filter_upwards [hsrc, hcomp₁, hcomp₂, hconst] with x hx e₁ e₂ e₃
  rw [hsign x hx.1 hx.2.1 hx.2.2 e₁ e₂, h₁, e₃]

theorem convex_disc (p n : ℕ) : Convex ℝ (disc p n) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · change a • x.2.2 + b • y.2.2 = 0
    rw [hx.1, hy.1, smul_zero, smul_zero, add_zero]
  · change ‖a • x.1 + b • y.1‖ ^ 2 + (a • x.2.1 + b • y.2.1 - 3) ^ 2 ≤ 1
    have e : a • x.2.1 + b • y.2.1 - 3 = a * (x.2.1 - 3) + b * (y.2.1 - 3) := by
      rw [smul_eq_mul, smul_eq_mul]
      linear_combination (3 : ℝ) * hab
    have h₁ : ‖a • x.1 + b • y.1‖ ≤ a * ‖x.1‖ + b * ‖y.1‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h₂ : ‖a • x.1 + b • y.1‖ ^ 2 ≤ (a * ‖x.1‖ + b * ‖y.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    rw [e]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [hx.2, hy.2, mul_nonneg ha hb, sq_nonneg (‖x.1‖ - ‖y.1‖),
      sq_nonneg (x.2.1 - y.2.1), mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x.1‖ - ‖y.1‖)),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2.1 - y.2.1))]

theorem isCompact_disc (p n : ℕ) : IsCompact (disc p n) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h₁ : Continuous fun q : SphereSum.Model p n => q.2.2 := by fun_prop
    have h₂ : Continuous fun q : SphereSum.Model p n => ‖q.1‖ ^ 2 + (q.2.1 - 3) ^ 2 := by
      fun_prop
    exact (isClosed_eq h₁ continuous_const).inter (isClosed_le h₂ continuous_const)
  · refine (isBounded_closedBall (x := (0 : SphereSum.Model p n)) (r := 4)).subset fun q hq => ?_
    have h₁ : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [hq.2, sq_nonneg (q.2.1 - 3)]
    have h₂ : (q.2.1 - 3) ^ 2 ≤ 1 := by nlinarith [hq.2, sq_nonneg ‖q.1‖]
    have h₃ := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rwa [sq] at h₂))
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · nlinarith [norm_nonneg q.1]
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h₃.1, h₃.2]
    · rw [hq.1, norm_zero]
      norm_num

theorem isPathConnected_compl_ball {d : ℕ} (hd : 2 ≤ d) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) : IsPathConnected {w : EuclideanSpace ℝ (Fin d) | r ≤ ‖w - a‖} := by
  have hs : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isPathConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hd) 0 zero_le_one
  have hI : IsPathConnected (Ici r) := (convex_Ici r).isPathConnected nonempty_Ici
  have e : {w : EuclideanSpace ℝ (Fin d) | r ≤ ‖w - a‖} =
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) => a + q.1 • q.2) '' (Ici r ×ˢ sphere 0 1) := by
    ext w
    constructor
    · intro hw
      have h0 : 0 < ‖w - a‖ := hr.trans_le hw
      refine ⟨(‖w - a‖, ‖w - a‖⁻¹ • (w - a)), ⟨hw, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · change a + ‖w - a‖ • (‖w - a‖⁻¹ • (w - a)) = w
        rw [smul_inv_smul₀ h0.ne', add_sub_cancel]
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      change r ≤ ‖a + t • v - a‖
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr.le.trans ht),
        mem_sphere_zero_iff_norm.1 hv, mul_one]
      exact ht
  rw [e]
  exact (hI.prod hs).image (by fun_prop)

theorem isPathConnected_ball_diff {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    IsPathConnected (ball (0 : EuclideanSpace ℝ (Fin d)) δ \ {0}) := by
  have hs : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isPathConnected_sphere (by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hd) 0 zero_le_one
  have hI : IsPathConnected (Ioo 0 δ) := (convex_Ioo 0 δ).isPathConnected (nonempty_Ioo.2 hδ)
  have e : ball (0 : EuclideanSpace ℝ (Fin d)) δ \ {0} =
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) => q.1 • q.2) '' (Ioo 0 δ ×ˢ sphere 0 1) := by
    ext w
    constructor
    · rintro ⟨hw, hw0⟩
      have h0 : 0 < ‖w‖ := norm_pos_iff.2 hw0
      refine ⟨(‖w‖, ‖w‖⁻¹ • w), ⟨⟨h0, mem_ball_zero_iff.1 hw⟩, ?_⟩, smul_inv_smul₀ h0.ne' w⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      have hn : ‖t • v‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le, mem_sphere_zero_iff_norm.1 hv, mul_one]
      refine ⟨mem_ball_zero_iff.2 (hn.trans_lt ht.2), fun h => ?_⟩
      rw [mem_singleton_iff, ← norm_eq_zero, hn] at h
      exact ht.1.ne' h
  rw [e]
  exact (hI.prod hs).image (by fun_prop)

theorem isPathConnected_ball_diff_disc {p n : ℕ} (hn : 2 ≤ n) {q₀ : SphereSum.Model p n}
    (h0 : q₀.2.2 = 0) {δ : ℝ} (hδ : 0 < δ) {D : Set (SphereSum.Model p n)}
    (hD : ∀ q ∈ D, q.2.2 = 0) : IsPathConnected (ball q₀ δ \ D) := by
  set A : Set (SphereSum.Model p n) := ball q₀.1 δ ×ˢ (ball q₀.2.1 δ ×ˢ (ball 0 δ \ {0})) with hA
  have hball : ball q₀ δ = ball q₀.1 δ ×ˢ (ball q₀.2.1 δ ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) δ) := by
    rw [← h0, ball_prod_same, ball_prod_same]
  have hAc : IsPathConnected A :=
    ((convex_ball _ _).isPathConnected (nonempty_ball.2 hδ)).prod
      (((convex_ball _ _).isPathConnected (nonempty_ball.2 hδ)).prod
        (isPathConnected_ball_diff hn hδ))
  have hAsub : A ⊆ ball q₀ δ \ D := by
    rintro q ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨?_, fun h => h₄ (hD q h)⟩
    rw [hball]
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨a, ha⟩ := hAc.nonempty
  refine ⟨a, hAsub ha, fun {y} hy => ?_⟩
  have key : ∃ z ∈ A, JoinedIn (ball q₀ δ \ D) z y := by
    by_cases h : y.2.2 = 0
    swap
    · have hyA : y ∈ A := by
        have h₁ := hy.1
        rw [hball] at h₁
        exact ⟨h₁.1, h₁.2.1, h₁.2.2, h⟩
      exact ⟨y, hyA, JoinedIn.refl hy⟩
    · have h₁ := hy.1
      rw [hball] at h₁
      obtain ⟨v, hv, hv0⟩ := (isPathConnected_ball_diff (d := n) hn hδ).nonempty
      set z : SphereSum.Model p n := (y.1, y.2.1, v) with hz
      have hzA : z ∈ A := ⟨h₁.1, h₁.2.1, hv, hv0⟩
      refine ⟨z, hzA, ?_⟩
      have hseg : ∀ t : unitInterval, ((y.1, y.2.1, (1 - (t : ℝ)) • v) : SphereSum.Model p n) ∈ ball q₀ δ \ D := by
        intro t
        have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
        have ht1 : 1 - (t : ℝ) ≤ 1 := sub_le_self _ t.2.1
        have hm : (1 - (t : ℝ)) • v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans_lt (mem_ball_zero_iff.1 hv)
        refine ⟨by rw [hball]; exact ⟨h₁.1, h₁.2.1, hm⟩, fun hmem => ?_⟩
        rcases smul_eq_zero.1 (hD _ hmem) with h₂ | h₂
        · have e : ((y.1, y.2.1, (1 - (t : ℝ)) • v) : SphereSum.Model p n) = y := by
            rw [h₂, zero_smul, ← h]
          rw [e] at hmem
          exact hy.2 hmem
        · exact hv0 h₂
      refine ⟨⟨⟨fun t => (y.1, y.2.1, (1 - (t : ℝ)) • v), by fun_prop⟩, ?_, ?_⟩, hseg⟩
      · change (y.1, y.2.1, (1 - ((0 : unitInterval) : ℝ)) • v) = z
        rw [Set.Icc.coe_zero, sub_zero, one_smul]
      · change (y.1, y.2.1, (1 - ((1 : unitInterval) : ℝ)) • v) = y
        rw [Set.Icc.coe_one, sub_self, zero_smul, ← h]
  obtain ⟨z, hz, hzy⟩ := key
  exact ((hAc.joinedIn a ha z hz).mono hAsub).trans hzy

end Novikov.SmoothCobordism.HandleSlide
