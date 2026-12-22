module

public import Novikov.SmoothCobordism.Slide.NormalOrientation
public import Novikov.SmoothCobordism.Slide.InverseBasic

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Novikov.Fibering
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

universe u

section Cover

variable {E H : Type*} {T : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace T] [ChartedSpace H T]
  [IsManifold I ∞ T]

def coordDet (x y z : T) : ℝ :=
  LinearMap.det (tangentCoordChange I x y z : E →ₗ[ℝ] E)

omit [FiniteDimensional ℝ E] in
theorem coordDet_self {x z : T} (hz : z ∈ (extChartAt I x).source) : coordDet I x x z = 1 := by
  have h : tangentCoordChange I x x z = ContinuousLinearMap.id ℝ E :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_self hz
  rw [coordDet, h]
  exact LinearMap.det_id

omit [FiniteDimensional ℝ E] in
theorem coordDet_comp {w x y z : T}
    (hz : z ∈ (extChartAt I w).source ∩ (extChartAt I x).source ∩ (extChartAt I y).source) :
    coordDet I x y z * coordDet I w x z = coordDet I w y z := by
  have h : (tangentCoordChange I x y z).comp (tangentCoordChange I w x z) =
      tangentCoordChange I w y z :=
    ContinuousLinearMap.ext fun v => tangentCoordChange_comp hz
  rw [coordDet, coordDet, coordDet, ← LinearMap.det_comp, ← h]
  rfl

omit [FiniteDimensional ℝ E] in
theorem coordDet_ne_zero {x y z : T}
    (hz : z ∈ (extChartAt I x).source ∩ (extChartAt I y).source) : coordDet I x y z ≠ 0 := by
  intro h
  have h₁ := coordDet_comp I (w := x) (x := y) (y := x) (z := z) ⟨hz, hz.1⟩
  rw [coordDet_self I hz.1, coordDet, coordDet, ← coordDet, ← coordDet, h, mul_zero] at h₁
  exact zero_ne_one h₁

omit [FiniteDimensional ℝ E] in
theorem continuousOn_coordDet (x y : T) :
    ContinuousOn (coordDet I x y) ((extChartAt I x).source ∩ (extChartAt I y).source) :=
  ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_tangentCoordChange x y)

omit [FiniteDimensional ℝ E] in
theorem exists_sign_pathCover [PathConnectedSpace T] [StronglyLocallyContractibleSpace T] (x : T) :
    ∃ (o : PathCover x → ℤˣ) (w : FundamentalGroup T x →* ℤˣ),
      (∀ a : PathCover x, ∀ᶠ b in 𝓝 a, o b = o a * unitSign (coordDet I b.1 a.1 b.1)) ∧
        ∀ (g : FundamentalGroup T x) (a : PathCover x), o (g • a) = w g * o a := by
  have hcov : IsCoveringMap fun a : PathCover x => a.1 :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  have : SimplyConnectedSpace (PathCover x) := simplyConnectedSpace_pathCover
  have : LocallyPathConnectedSpace T :=
    inferInstance
  have : LocallyPathConnectedSpace (PathCover x) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hcov.isLocalHomeomorph
  have hsrc : ∀ y : T, y ∈ (extChartAt I y).source := fun y => mem_extChartAt_source y
  let U : PathCover x → Set (PathCover x) := fun a => (fun b => b.1) ⁻¹' (extChartAt I a.1).source
  have hU : ∀ a, IsOpen (U a) := fun a =>
    (isOpen_extChartAt_source a.1).preimage continuous_fst_pathCover
  let g : PathCover x → PathCover x → ℤˣ := fun a b => unitSign (coordDet I b.1 a.1 b.1)
  have hsq : ∀ a : ℤˣ, a * a = 1 := Int.units_mul_self
  have hratio : ∀ a a' b : PathCover x, b ∈ U a → b ∈ U a' →
      g a b * g a' b = unitSign (coordDet I a'.1 a.1 b.1) := by
    intro a a' b ha ha'
    have h := coordDet_comp I (w := b.1) (x := a'.1) (y := a.1) (z := b.1)
      ⟨⟨hsrc b.1, ha'⟩, ha⟩
    change unitSign (coordDet I b.1 a.1 b.1) * unitSign (coordDet I b.1 a'.1 b.1) = _
    rw [← h, unitSign_mul (coordDet_ne_zero I ⟨ha', ha⟩) (coordDet_ne_zero I ⟨hsrc b.1, ha'⟩),
      mul_assoc, hsq, mul_one]
  have hg : ∀ a a', ∀ b ∈ U a ∩ U a', ∀ᶠ d in 𝓝 b, g a d * g a' d = g a b * g a' b := by
    intro a a' b hb
    have h₁ : ContinuousAt (fun d : PathCover x => coordDet I a'.1 a.1 d.1) b :=
      ((continuousOn_coordDet I a'.1 a.1).continuousAt
        (((isOpen_extChartAt_source a'.1).inter (isOpen_extChartAt_source a.1)).mem_nhds
          ⟨hb.2, hb.1⟩)).comp continuous_fst_pathCover.continuousAt
    filter_upwards [unitSign_eventually_eq h₁ (coordDet_ne_zero I ⟨hb.2, hb.1⟩),
      ((hU a).inter (hU a')).mem_nhds hb] with d hd hd'
    rw [hratio a a' d hd'.1 hd'.2, hratio a a' b hb.1 hb.2, hd]
  have h1 : unitSign 1 = 1 := by simp [unitSign]
  have hself : ∀ a, g a a = 1 := fun a => by
    change unitSign (coordDet I a.1 a.1 a.1) = 1
    rw [coordDet_self I (hsrc a.1), h1]
  obtain ⟨o, ho⟩ := exists_sign_of_cocycle U hU (fun a => hsrc a.1) g hg hself
  have key : ∀ (γ : FundamentalGroup T x) (a : PathCover x),
      o (γ • a) * o a = o (γ • (⟨x, .refl x⟩ : PathCover x)) * o ⟨x, .refl x⟩ := by
    intro γ a
    have hloc : IsLocallyConstant fun a : PathCover x => o (γ • a) * o a := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
      filter_upwards [ho a, (continuous_const_smul γ).continuousAt.eventually (ho (γ • a))]
        with b hb hb'
      have hg' : g (γ • a) (γ • b) = g a b := rfl
      rw [hb, hb', hg']
      have key : ∀ p q r : ℤˣ, p * r * (q * r) = p * q := by decide
      exact key _ _ _
    exact hloc.apply_eq_of_preconnectedSpace _ _
  let w : FundamentalGroup T x → ℤˣ := fun γ =>
    o (γ • (⟨x, .refl x⟩ : PathCover x)) * o ⟨x, .refl x⟩
  have hw : ∀ γ a, o (γ • a) = w γ * o a := by
    intro γ a
    change _ = _ * _ * o a
    rw [← key γ a, mul_assoc, hsq, mul_one]
  refine ⟨o, MonoidHom.mk' w fun γ γ' => ?_, ho, hw⟩
  have h := hw (γ * γ') ⟨x, .refl x⟩
  rw [mul_smul, hw, hw, ← mul_assoc] at h
  exact (mul_right_cancel h).symm

end Cover

section Level

variable {E H E' H' T M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace T] [ChartedSpace H T]
  [IsManifold I ∞ T] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M]

def levelFrame (i : M → T) (X : Π z : T, TangentSpace I z) (y : M) : E' × ℝ →L[ℝ] E :=
  ContinuousLinearMap.coprod (show E' →L[ℝ] E from mfderiv J I i y)
    (ContinuousLinearMap.toSpanSingleton ℝ (show E from X (i y)))

def levelSign (e : E ≃L[ℝ] E' × ℝ) (i : M → T) (X : Π z : T, TangentSpace I z) (y : M) : ℤˣ :=
  unitSign (LinearMap.det
    ((levelFrame I J i X y).comp (e : E →L[ℝ] E' × ℝ) : E →ₗ[ℝ] E))

omit [FiniteDimensional ℝ E'] in
theorem chartDet_eq_coordDet {x y : M} (hx : y ∈ (chartAt H' x).source)
    (hint : J.IsInteriorPoint y) : chartDet J x y = coordDet J y x y := by
  have hy := mem_chart_source H' y
  rw [chartDet_eq J hx hy hint, chartDet_self J y hint, mul_one]
  have h : range J ∈ 𝓝 (extChartAt J y y) :=
    mem_of_superset (eventually_mem_interior_target J hy hint) (extChartAt_target_subset_range y)
  change _ = LinearMap.det ((fderivWithin ℝ (extChartAt J x ∘ (extChartAt J y).symm) (range J)
    (extChartAt J y y)) : E' →ₗ[ℝ] E')
  rw [fderivWithin_of_mem_nhds h]
  rfl

theorem eventually_levelSign {i : M → T} (hi : ContMDiff J I ∞ i) {X : Π z : T, TangentSpace I z}
    (hX : Continuous fun z => (⟨z, X z⟩ : TangentBundle I T)) (e : E ≃L[ℝ] E' × ℝ) {y₀ : M}
    (hint : ∀ᶠ y in 𝓝 y₀, J.IsInteriorPoint y)
    (hinj : ∀ᶠ y in 𝓝 y₀, Injective (levelFrame I J i X y)) :
    ∀ᶠ y in 𝓝 y₀, unitSign (coordDet I (i y) (i y₀) (i y)) * levelSign I J e i X y =
      levelSign I J e i X y₀ * unitSign (chartDet J y₀ y) := by
  have hsq : ∀ a : ℤˣ, a * a = 1 := Int.units_mul_self
  let D : M → E' →L[ℝ] E := inTangentCoordinates J I id i (mfderiv J I i) y₀
  let Z : M → E := fun y =>
    (trivializationAt E (TangentSpace I) (i y₀) (⟨i y, X (i y)⟩ : TangentBundle I T)).2
  let A : M → E' × ℝ →L[ℝ] E := fun y =>
    (D y).comp (ContinuousLinearMap.fst ℝ E' ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ (Z y)).comp (ContinuousLinearMap.snd ℝ E' ℝ)
  let d : M → ℝ := fun y =>
    LinearMap.det ((A y).comp (e : E →L[ℝ] E' × ℝ) : E →ₗ[ℝ] E)
  have hD : ContinuousAt D y₀ :=
    (hi.contMDiffAt.mfderiv_const (m := 0) (by exact_mod_cast le_top)).continuousAt
  have hZ : ContinuousAt Z y₀ := by
    have h₁ : ContinuousAt (fun y => (⟨i y, X (i y)⟩ : TangentBundle I T)) y₀ :=
      (hX.comp hi.continuous).continuousAt
    have h₂ : (⟨i y₀, X (i y₀)⟩ : TangentBundle I T) ∈
        (trivializationAt E (TangentSpace I) (i y₀)).source := by
      rw [Bundle.Trivialization.mem_source]
      exact mem_chart_source H (i y₀)
    exact ((((trivializationAt E (TangentSpace I) (i y₀)).continuousOn.continuousAt
      ((trivializationAt E (TangentSpace I) (i y₀)).open_source.mem_nhds h₂)).comp
      (f := fun y => (⟨i y, X (i y)⟩ : TangentBundle I T)) h₁)).snd
  have hd : ContinuousAt d y₀ := by
    have hZ' : ContinuousAt (fun y => ContinuousLinearMap.toSpanSingleton ℝ (Z y)) y₀ :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.continuousAt.comp hZ
    have hA : ContinuousAt A y₀ :=
      (hD.clm_comp continuousAt_const).add (hZ'.clm_comp continuousAt_const)
    exact ContinuousLinearMap.continuous_det.continuousAt.comp (hA.clm_comp continuousAt_const)
  have hsrc : ∀ᶠ y in 𝓝 y₀, y ∈ (chartAt H' y₀).source ∧ i y ∈ (chartAt H (i y₀)).source :=
    Filter.Eventually.and ((chartAt H' y₀).open_source.mem_nhds (mem_chart_source H' y₀))
      (hi.continuous.continuousAt.preimage_mem_nhds
        ((chartAt H (i y₀)).open_source.mem_nhds (mem_chart_source H (i y₀))))
  have hdet : ∀ᶠ y in 𝓝 y₀, d y ≠ 0 ∧ unitSign (d y) =
      unitSign (coordDet I (i y) (i y₀) (i y)) * levelSign I J e i X y *
        unitSign (chartDet J y₀ y) := by
    filter_upwards [hsrc, hint, hinj] with y hy hyi hyinj
    have hy₁ : y ∈ (extChartAt J y₀).source := by rw [extChartAt_source]; exact hy.1
    have hy₂ : i y ∈ (extChartAt I (i y₀)).source := by rw [extChartAt_source]; exact hy.2
    have hyy : y ∈ (extChartAt J y).source := mem_extChartAt_source y
    have hiy : i y ∈ (extChartAt I (i y)).source := mem_extChartAt_source (i y)
    set Tc : E →L[ℝ] E := tangentCoordChange I (i y) (i y₀) (i y) with hTc
    set C : E' →L[ℝ] E' := tangentCoordChange J y₀ y y with hC
    have hDy : D y = Tc.comp ((show E' →L[ℝ] E from mfderiv J I i y).comp C) :=
      inTangentCoordinates_eq (I := J) (I' := I) id i (mfderiv J I i) hy.1 hy.2
    have hZy : Z y = Tc (show E from X (i y)) := rfl
    have hA : (A y).comp (e : E →L[ℝ] E' × ℝ) =
        Tc.comp (((levelFrame I J i X y).comp (e : E →L[ℝ] E' × ℝ)).comp
          ((e.symm : E' × ℝ →L[ℝ] E).comp
            ((C.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp (e : E →L[ℝ] E' × ℝ)))) := by
      refine ContinuousLinearMap.ext fun v => ?_
      change D y (e v).1 + (e v).2 • Z y =
        Tc (levelFrame I J i X y (e (e.symm (C (e v).1, (e v).2))))
      rw [e.apply_symm_apply, hDy, hZy]
      change Tc ((show E' →L[ℝ] E from mfderiv J I i y) (C (e v).1)) +
          (e v).2 • Tc (show E from X (i y)) =
        Tc ((show E' →L[ℝ] E from mfderiv J I i y) (C (e v).1) + (e v).2 • (show E from X (i y)))
      rw [map_add, map_smul]
    have hdy : d y = coordDet I (i y) (i y₀) (i y) *
        (LinearMap.det ((levelFrame I J i X y).comp (e : E →L[ℝ] E' × ℝ) : E →ₗ[ℝ] E) *
          coordDet J y₀ y y) := by
      have h₁ : LinearMap.det ((e.symm : E' × ℝ →L[ℝ] E).comp
            ((C.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp (e : E →L[ℝ] E' × ℝ)) : E →ₗ[ℝ] E) =
          coordDet J y₀ y y := by
        have h₂ := LinearMap.det_conj ((C : E' →ₗ[ℝ] E').prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
          e.symm.toLinearEquiv
        rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h₂
        exact h₂
      change LinearMap.det ((A y).comp (e : E →L[ℝ] E' × ℝ) : E →ₗ[ℝ] E) = _
      rw [hA]
      refine (LinearMap.det_comp _ _).trans (congrArg _ ((LinearMap.det_comp _ _).trans ?_))
      rw [h₁]
    have hT0 : coordDet I (i y) (i y₀) (i y) ≠ 0 := coordDet_ne_zero I ⟨hiy, hy₂⟩
    have hC0 : coordDet J y₀ y y ≠ 0 := coordDet_ne_zero J ⟨hy₁, hyy⟩
    have hF0 : LinearMap.det ((levelFrame I J i X y).comp (e : E →L[ℝ] E' × ℝ) : E →ₗ[ℝ] E) ≠ 0 :=
      (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2
        (LinearMap.ker_eq_bot.2 (hyinj.comp e.injective)))).ne_zero
    have hsign : unitSign (coordDet J y₀ y y) = unitSign (chartDet J y₀ y) := by
      rw [chartDet_eq_coordDet J hy.1 hyi]
      have h := coordDet_comp J (w := y) (x := y₀) (y := y) (z := y) ⟨⟨hyy, hy₁⟩, hyy⟩
      rw [coordDet_self J hyy] at h
      have h' := congrArg unitSign h
      have h1 : unitSign 1 = 1 := by simp [unitSign]
      rw [unitSign_mul hC0 (coordDet_ne_zero J ⟨hyy, hy₁⟩), h1] at h'
      rw [← mul_one (unitSign (coordDet J y₀ y y)),
        ← hsq (unitSign (coordDet J y y₀ y)), ← mul_assoc, h', one_mul]
    refine ⟨hdy ▸ mul_ne_zero hT0 (mul_ne_zero hF0 hC0), ?_⟩
    rw [hdy, unitSign_mul hT0 (mul_ne_zero hF0 hC0), unitSign_mul hF0 hC0, hsign, ← mul_assoc]
    rfl
  have h₀ := hdet.self_of_nhds
  have hint₀ := hint.self_of_nhds
  have h1 : unitSign 1 = 1 := by simp [unitSign]
  have hd₀ : unitSign (d y₀) = levelSign I J e i X y₀ := by
    rw [h₀.2, coordDet_self I (mem_extChartAt_source (i y₀)), chartDet_self J y₀ hint₀, h1, one_mul,
      mul_one]
  filter_upwards [hdet, unitSign_eventually_eq hd h₀.1] with y hy hy'
  rw [← hd₀, ← hy', hy.2, mul_assoc, hsq, mul_one]

end Level

end Novikov.SmoothCobordism.Slide
