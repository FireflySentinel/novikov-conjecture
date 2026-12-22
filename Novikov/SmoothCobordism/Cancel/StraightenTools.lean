module

public import Novikov.SmoothCobordism.Cancel.Ends
public import Novikov.SmoothCobordism.Cancel.Isotopy
public import Novikov.SmoothCobordism.Level.Sphere
import Novikov.SmoothCobordism.Cancel.Glue
import Novikov.SmoothCobordism.Slide.Critical
import Novikov.SmoothCobordism.Uniqueness
import Novikov.SmoothCobordism.Whitney.GlobalFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.SeparatedMap


@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

section Manifold

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem hasDerivWithinAt_value (ζ : f.GradientLikeField) {γ : ℝ → c.total} {s : Set ℝ}
    (h : IsMIntegralCurveOn γ ζ.toFun s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun t => f (γ t)) (Rearrange.rate ζ (γ t)) s t := by
  have hf : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) f (γ t) :=
    (f.contMDiff _).mdifferentiableAt (by simp)
  have hc := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t (h t ht)
  have h' : HasFDerivWithinAt (𝕜 := ℝ) (fun t : ℝ => (show ℝ from f (γ t)))
      (show ℝ →L[ℝ] ℝ from (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ζ.toFun (γ t)))) s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
  refine h'.hasDerivWithinAt.congr_deriv ?_
  change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (γ t)
    ((1 : ℝ) • ζ.toFun (γ t))) = _
  rw [one_smul]
  rfl

theorem monotoneOn_value_curve (ζ : f.GradientLikeField) {γ : ℝ → c.total} {s : Set ℝ}
    (hs : Convex ℝ s) (h : IsMIntegralCurveOn γ ζ.toFun s) :
    MonotoneOn (fun t => f (γ t)) s :=
  monotoneOn_of_hasDerivWithinAt_nonneg hs
    (fun _ ht => (hasDerivWithinAt_value ζ h ht).continuousWithinAt)
    (fun _ ht => (hasDerivWithinAt_value ζ h (interior_subset ht)).mono interior_subset)
    fun _ _ => Rearrange.rate_nonneg ζ _

theorem value_le_of_mem_leftHandSet (ζ : f.GradientLikeField) {y r : c.total}
    (h : y ∈ ζ.leftHandSet r) : f y ≤ f r := by
  obtain ⟨γ, h0, hγ, ht⟩ := h
  refine ge_of_tendsto (((f.contMDiff.continuous).tendsto r).comp ht) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have := monotoneOn_value_curve ζ (convex_Ici 0) hγ self_mem_Ici ht ht
  simp only [h0] at this
  exact this

theorem le_value_of_mem_rightHandSet (ζ : f.GradientLikeField) {y r : c.total}
    (h : y ∈ ζ.rightHandSet r) : f r ≤ f y := by
  obtain ⟨γ, h0, hγ, ht⟩ := h
  refine le_of_tendsto (((f.contMDiff.continuous).tendsto r).comp ht) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have := monotoneOn_value_curve ζ (convex_Iic 0) hγ ht self_mem_Iic ht
  simp only [h0] at this
  exact this

theorem mem_rightHandSet_of_eq {ζ ζ' : f.GradientLikeField} {y r : c.total}
    (h : y ∈ ζ.rightHandSet r) (he : ∀ x, f x ≤ f y → ζ'.toFun x = ζ.toFun x) :
    y ∈ ζ'.rightHandSet r := by
  obtain ⟨γ, h0, hγ, ht⟩ := h
  refine ⟨γ, h0, fun t (htm : t ≤ 0) => ?_, ht⟩
  have hle : f (γ t) ≤ f y := by
    have := monotoneOn_value_curve ζ (convex_Iic 0) hγ htm self_mem_Iic htm
    simp only [h0] at this
    exact this
  rw [he _ hle]
  exact hγ t htm

theorem mem_leftHandSet_of_eq {ζ ζ' : f.GradientLikeField} {y r : c.total}
    (h : y ∈ ζ.leftHandSet r) (he : ∀ x, f y ≤ f x → ζ'.toFun x = ζ.toFun x) :
    y ∈ ζ'.leftHandSet r := by
  obtain ⟨γ, h0, hγ, ht⟩ := h
  refine ⟨γ, h0, fun t (htm : 0 ≤ t) => ?_, ht⟩
  have hle : f y ≤ f (γ t) := by
    have := monotoneOn_value_curve ζ (convex_Ici 0) hγ self_mem_Ici htm htm
    simp only [h0] at this
    exact this
  rw [he _ hle]
  exact hγ t htm

theorem curve_eqOn_symm
    {X : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    (hX : Rearrange.IsSmoothField X) {γ δ : ℝ → c.total} {e : ℝ}
    (hγ : IsMIntegralCurveOn γ X (Icc (-e) e)) (hδ : IsMIntegralCurveOn δ X (Icc (-e) e))
    (h0 : γ 0 = δ 0) : EqOn γ δ (Icc (-e) e) := by
  intro t ht
  have he : 0 ≤ e := by linarith [ht.1, ht.2]
  rcases le_total 0 t with h | h
  · have sub : Icc 0 e ⊆ Icc (-e) e := Icc_subset_Icc_left (neg_nonpos.mpr he)
    exact eqOn_Icc_of_isMIntegralCurveOn hX (hγ.mono sub) (hδ.mono sub) h0 ⟨h, ht.2⟩
  · have flip : ∀ α : ℝ → c.total, IsMIntegralCurveOn α X (Icc (-e) e) →
        IsMIntegralCurveOn (α ∘ (· * (-1 : ℝ))) ((-1 : ℝ) • X) (Icc 0 e) := by
      intro α hα
      refine (hα.comp_mul (-1)).mono fun s hs => ?_
      change s * (-1) ∈ Icc (-e) e
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hs : Rearrange.IsSmoothField ((-1 : ℝ) • X) :=
      ContMDiff.const_smul_section (a := (-1 : ℝ)) hX
    have := eqOn_Icc_of_isMIntegralCurveOn hs (flip γ hγ) (flip δ hδ)
      (by simpa using h0) (show -t ∈ Icc 0 e from ⟨neg_nonneg.mpr h, by linarith [ht.1]⟩)
    simpa using this

theorem exists_flow_eq_of_curve (ζ : f.GradientLikeField) {α : ℝ → c.total} {g : c.total → ℝ}
    (hg : Continuous g) {t : ℝ}
    (hα : IsMIntegralCurveOn α (fun z => g z • ζ.toFun z) (uIcc 0 t))
    (hpos : ∀ s ∈ uIcc 0 t, 0 < g (α s) ∧ f (α s) ∈ Ioo (0 : ℝ) 1) :
    ∃ σ, α t = Rearrange.flow ζ σ (α 0) := by
  have hfc : Continuous f := f.contMDiff.continuous
  have spc : Continuous fun y => Rearrange.speed (f y) :=
    Rearrange.contDiff_speed.continuous.comp hfc
  have hαc : ContinuousOn α (uIcc 0 t) := fun s hs => (hα s hs).1
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_uIcc.exists_isMinOn (nonempty_uIcc (a := 0) (b := t))
    (spc.comp_continuousOn hαc)
  set μ := Rearrange.speed (f (α s₀)) with hμ
  have hμ0 : 0 < μ := Rearrange.speed_pos (hpos s₀ hs₀).2
  set h : c.total → ℝ := fun z => g z / max (Rearrange.speed (f z)) μ with hh
  have hhc : Continuous h := hg.div (spc.max continuous_const) fun z =>
    (lt_of_lt_of_le hμ0 (le_max_right _ _)).ne'
  have hv : ∀ s ∈ uIcc 0 t, h (α s) = g (α s) / Rearrange.speed (f (α s)) := fun s hs => by
    change g _ / max _ μ = _
    rw [max_eq_left (show μ ≤ Rearrange.speed (f (α s)) from hmin hs)]
  have hsp : ∀ s ∈ uIcc 0 t, 0 < Rearrange.speed (f (α s)) := fun s hs =>
    Rearrange.speed_pos (hpos s hs).2
  have hp : ∀ s ∈ uIcc 0 t, 0 < h (α s) := fun s hs => by
    rw [hv s hs]
    exact div_pos (hpos s hs).1 (hsp s hs)
  have eq : ∀ s ∈ uIcc 0 t, h (α s) • Rearrange.field ζ (α s) = g (α s) • ζ.toFun (α s) := by
    intro s hs
    change h (α s) • (Rearrange.speed (f (α s)) • ζ.toFun (α s)) = _
    rw [hv s hs, smul_smul, div_mul_cancel₀ _ (hsp s hs).ne']
  rcases le_total 0 t with h0 | h0
  · rw [uIcc_of_le h0] at hα hp eq
    obtain ⟨σ, -, h'⟩ := exists_flow_reparametrize (Rearrange.isSmoothField_field ζ)
      (Rearrange.isBoundaryTangent_field ζ) (Rearrange.flow_zero ζ)
      (Rearrange.isMIntegralCurve_flow ζ) hα hhc h0 hp eq
    exact ⟨σ, h'.symm⟩
  · rw [uIcc_of_ge h0] at hα hp eq
    have hmem : ∀ s ∈ Icc 0 (-t), -s ∈ Icc t 0 := fun s hs =>
      ⟨by linarith [hs.2], neg_nonpos.mpr hs.1⟩
    have hrev : IsMIntegralCurveOn (fun s => α (-s)) (fun z => -(g z • ζ.toFun z))
        (Icc 0 (-t)) := by
      have h1 := hα.comp_mul (-1)
      have e1 : (α ∘ fun s => s * -1) = fun s => α (-s) := by
        funext s
        simp
      have e2 : ((-1 : ℝ) • fun z => g z • ζ.toFun z) = fun z => -(g z • ζ.toFun z) :=
        funext fun z => neg_one_smul ℝ (g z • ζ.toFun z)
      rw [e1, e2] at h1
      refine h1.mono fun s hs => ?_
      change s * -1 ∈ Icc t 0
      rw [mul_neg_one]
      exact hmem s hs
    obtain ⟨σ, -, h'⟩ := exists_flow_reparametrize (Φ := fun s => Rearrange.flow ζ (-s))
      (X := fun z => -Rearrange.field ζ z)
      (Rearrange.isSmoothField_neg (Rearrange.isSmoothField_field ζ))
      (Rearrange.isBoundaryTangent_neg (Rearrange.isBoundaryTangent_field ζ))
      (fun z => by
        rw [neg_zero, Rearrange.flow_zero])
      (fun z => by
        have h1 := (Rearrange.isMIntegralCurve_flow ζ z).comp_mul (-1)
        have e1 : ((fun t => Rearrange.flow ζ t z) ∘ fun s => s * -1) =
            fun s => Rearrange.flow ζ (-s) z := by
          funext s
          simp
        have e2 : ((-1 : ℝ) • Rearrange.field ζ) = fun x => -Rearrange.field ζ x :=
          funext fun x => neg_one_smul ℝ (Rearrange.field ζ x)
        rwa [e1, e2] at h1)
      hrev hhc (neg_nonneg.mpr h0) (fun s hs => hp _ (hmem s hs))
      (fun s hs => by rw [smul_neg, eq _ (hmem s hs)])
    refine ⟨-σ, ?_⟩
    simp only [neg_zero, neg_neg] at h'
    exact h'.symm

theorem mem_rightHandSet_flow (ζ : f.GradientLikeField) {y r : c.total}
    (hr : r ∈ f.criticalPoints) (hy : f y ∈ Ioo (0 : ℝ) 1) (h : y ∈ ζ.rightHandSet r) (t : ℝ) :
    Rearrange.flow ζ t y ∈ ζ.rightHandSet r := by
  have ht := Rearrange.value_flow_mem_Ioo ζ hy t
  have h' := (Rearrange.mem_rightHandSet_iff ζ hy hr).mp h
  refine (Rearrange.mem_rightHandSet_iff ζ ht hr).mpr ?_
  exact (h'.comp (tendsto_atBot_add_const_right atBot t tendsto_id)).congr fun s =>
    (Rearrange.flow_flow ζ s t y).symm

theorem mem_leftHandSet_flow (ζ : f.GradientLikeField) {y r : c.total}
    (hr : r ∈ f.criticalPoints) (hy : f y ∈ Ioo (0 : ℝ) 1) (h : y ∈ ζ.leftHandSet r) (t : ℝ) :
    Rearrange.flow ζ t y ∈ ζ.leftHandSet r := by
  have ht := Rearrange.value_flow_mem_Ioo ζ hy t
  have h' := (Rearrange.mem_leftHandSet_iff ζ hy hr).mp h
  refine (Rearrange.mem_leftHandSet_iff ζ ht hr).mpr ?_
  exact (h'.comp (tendsto_atTop_add_const_right atTop t tendsto_id)).congr fun s =>
    (Rearrange.flow_flow ζ s t y).symm

theorem exists_pushforward {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {g : F → c.total} {O : Set F} (hO : IsOpen O) (hinj : InjOn g O)
    (hg : ContMDiffOn 𝓘(ℝ, F) (cobordismModel (k + 1)) ∞ g O)
    (hinv : ∀ u ∈ O, (show F →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, F) (cobordismModel (k + 1)) g u).IsInvertible)
    {W : F → F} (hW : ContDiff ℝ ∞ W) {K : Set F} (hK : IsCompact K) (hKO : K ⊆ O)
    (hWK : ∀ u ∉ K, W u = 0) :
    ∃ Z : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x,
      Rearrange.IsSmoothField Z ∧ (∀ x ∉ g '' K, Z x = 0) ∧
      ∀ u ∈ O, Z (g u) = mfderiv 𝓘(ℝ, F) (cobordismModel (k + 1)) g u (W u) := by
  set I := cobordismModel (k + 1) with hI
  set E := cobordismSpace (k + 1)
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  classical
  set D : F → E := fun u => mfderiv 𝓘(ℝ, F) I g u (W u) with hD
  set ginv := invFunOn g O with hginv
  set Z : Π x : c.total, TangentSpace I x := fun x =>
    if x ∈ g '' O then (show TangentSpace I x from D (ginv x)) else 0 with hZ
  have hsm : ∀ u ∈ O, ContMDiffAt 𝓘(ℝ, F) I ∞ g u := fun u hu => hg.contMDiffAt (hO.mem_nhds hu)
  have hleft : ∀ u ∈ O, ginv (g u) = u := fun u hu => hinj.leftInvOn_invFunOn hu
  have hΩo : IsOpen (g '' O) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact image_mem_nhds_of_isInvertible hO hu (hsm u hu) (hinv u hu) (hO.mem_nhds hu)
  have hZg : ∀ u ∈ O, Z (g u) = mfderiv 𝓘(ℝ, F) I g u (W u) := by
    intro u hu
    refine (ite_eq_left (mem_image_of_mem _ hu)).trans ?_
    change D (ginv (g u)) = _
    rw [hleft u hu]
  have hZ0 : ∀ x ∉ g '' K, Z x = 0 := by
    intro x hx
    by_cases h : x ∈ g '' O
    swap
    · exact ite_eq_right h
    obtain ⟨u, hu, rfl⟩ := h
    refine (hZg u hu).trans ?_
    rw [hWK u fun h => hx (mem_image_of_mem _ h)]
    exact map_zero _
  refine ⟨Z, fun x => ?_, hZ0, hZg⟩
  have hKc : IsCompact (g '' K) := hK.image_of_continuousOn (hg.continuousOn.mono hKO)
  by_cases hx : x ∈ g '' O
  swap
  · have hxK : x ∉ g '' K := fun h => hx (image_mono hKO h)
    refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : c.total → Type _)) x
      ).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact congrArg (Bundle.TotalSpace.mk' E y) (hZ0 y hy)
  have hinvs : ContMDiffOn I 𝓘(ℝ, F) ∞ ginv (g '' O) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (contMDiffAt_invFunOn_of_isInvertible hO hinj hu (hsm u hu) (hinv u hu)
      ).contMDiffWithinAt
  have htan := hg.contMDiffOn_tangentMapWithin (m := ∞) (by exact_mod_cast le_rfl)
    hO.uniqueMDiffOn
  have hsec : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F)).tangent ∞
      (fun u : F => (⟨u, W u⟩ : TangentBundle 𝓘(ℝ, F) F)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hW
  have hpair : ContMDiffOn I (𝓘(ℝ, F)).tangent ∞
      (fun y => (⟨ginv y, W (ginv y)⟩ : TangentBundle 𝓘(ℝ, F) F)) (g '' O) :=
    hsec.comp_contMDiffOn hinvs
  have hmem : ∀ y ∈ g '' O, ginv y ∈ O ∧ g (ginv y) = y := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hleft u hu]
    exact ⟨hu, rfl⟩
  have hDs : ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, show TangentSpace I y from D (ginv y)⟩ : TangentBundle I c.total))
      (g '' O) := by
    refine (htan.comp hpair fun y hy => ?_).congr fun y hy => ?_
    · exact (hmem y hy).1
    have h := hmem y hy
    change _ = tangentMapWithin 𝓘(ℝ, F) I g O ⟨ginv y, W (ginv y)⟩
    unfold tangentMapWithin
    rw [mfderivWithin_of_isOpen hO h.1]
    change (⟨y, _⟩ : TangentBundle I c.total) = ⟨g (ginv y), _⟩
    refine Bundle.TotalSpace.ext h.2.symm ?_
    exact heq_of_eq rfl
  refine (hDs.contMDiffAt (hΩo.mem_nhds hx)).congr_of_eventuallyEq ?_
  filter_upwards [hΩo.mem_nhds hx] with y hy
  exact congrArg (Bundle.TotalSpace.mk' E y) (ite_eq_left hy)

theorem ballIsotopy_flow_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : ℝ}
    (I : BallIsotopy E ρ) {w : E} (hw : ‖w‖ ≤ ρ) (t : ℝ) : ‖I.flow (t, w)‖ ≤ ρ := by
  by_contra h
  have hz : ∀ s, ρ < ‖I.flow (s, w)‖ → I.field (s, I.flow (s, w)) = 0 := fun s hs => by
    by_contra h'
    exact absurd (I.field_supp _ _ h').2 (not_le.mpr hs)
  have h0 := eq_of_field_zero_outside (I.hasDerivAt_flow w) hz (not_le.mp h) 0
  rw [I.flow_zero] at h0
  exact h (h0 ▸ hw)

end Manifold

end Novikov.SmoothCobordism.Cancel
