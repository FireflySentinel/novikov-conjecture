module

public import Novikov.SmoothCobordism.Cancel.StraightenData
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

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem flowChart_of_normalChart (ξ : f.GradientLikeField) {l m : ℕ} {F : Model l m → ℝ}
    {v : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {ψ : E → c.total}
    (hD : IsOpen D) (hψ : ContMDiffOn 𝓘(ℝ, E) (cobordismModel (k + 1)) ∞ ψ D) (hinj : InjOn ψ D)
    (hinv : ∀ z ∈ D, (show E →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, E) (cobordismModel (k + 1)) ψ z).IsInvertible)
    (A : Model l m ≃L[ℝ] E) (z0 : E) {O : Set (Model l m)} (hO : IsOpen O)
    (hOD : ∀ u ∈ O, A u + z0 ∈ D) (hval : ∀ u ∈ O, f (ψ (A u + z0)) = F u)
    (hfield : ∀ u ∈ O, mfderiv 𝓘(ℝ, E) (cobordismModel (k + 1)) ψ (A u + z0) (A (modelField v u)) =
      ξ.toFun (ψ (A u + z0))) :
    FlowChart ξ F v (fun u => ψ (A u + z0)) O := by
  have hd : ∀ u ∈ O, HasMFDerivAt 𝓘(ℝ, Model l m) (cobordismModel (k + 1))
      (fun u => ψ (A u + z0)) u ((mfderiv 𝓘(ℝ, E) (cobordismModel (k + 1)) ψ (A u + z0)).comp
        (A : Model l m →L[ℝ] E)) := by
    intro u hu
    have h1 : HasMFDerivAt 𝓘(ℝ, Model l m) 𝓘(ℝ, E) (fun u => A u + z0) u
        (A : Model l m →L[ℝ] E) := (A.hasFDerivAt.add_const z0).hasMFDerivAt
    have h2 := ((hψ.contMDiffAt (hD.mem_nhds (hOD u hu))).mdifferentiableAt (by simp)).hasMFDerivAt
    exact h2.comp u h1
  refine
    { isOpen := hO
      smooth := hψ.comp (s := O) (A.contDiff.add contDiff_const).contMDiff.contMDiffOn hOD
      injOn := fun u hu u' hu' h => A.injective (add_right_cancel (hinj (hOD u hu) (hOD u' hu') h))
      invertible := fun u hu => ?_
      value := hval
      field := fun u hu => ?_ }
  · rw [(hd u hu).mfderiv]
    exact (hinv _ (hOD u hu)).comp (show (A : _ →L[ℝ] _).IsInvertible from ⟨A, rfl⟩)
  · rw [(hd u hu).mfderiv]
    exact hfield u hu

theorem exists_ends (ξ : f.GradientLikeField) {p q : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hq : q ∈ ξ.criticalOfIndex (l + 1)) {a b₀ b₁ : ℝ}
    (L : f.Level a) (hb₀ : 0 < b₀) (hpa : b₀ < f p ∧ f p < a) (hqa : a < f q ∧ f q < b₁)
    (hb₁ : b₁ < 1) (honly : ∀ r ∈ f.criticalPoints, f r ∈ Icc b₀ b₁ → r = p ∨ r = q)
    (hone : ∃ x, L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q = {x})
    (htransverse : ∀ x, L.incl x ∈ ξ.rightHandSet p → L.incl x ∈ ξ.leftHandSet q →
      ∀ (i : HandleSphere (k + 2 - l) → L.manifold) (j : HandleSphere (l + 1) → L.manifold),
        Manifold.IsSmoothEmbedding (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) ∞ i →
        Manifold.IsSmoothEmbedding (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) ∞ j →
        range i = L.incl ⁻¹' ξ.rightHandSet p → range j = L.incl ⁻¹' ξ.leftHandSet q →
        ∀ y z, i y = x → j z = x →
          LinearMap.range (show EuclideanSpace ℝ (Fin (k + 2 - l - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
              from mfderiv (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) i y).toLinearMap ⊔
            LinearMap.range (show EuclideanSpace ℝ (Fin (l + 1 - 1)) →L[ℝ] (Fin (k + 1) → ℝ)
              from mfderiv (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) j z).toLinearMap = ⊤) :
    ∃ m : ℕ, Nonempty (Ends ξ p q l m L) := by
  set I := cobordismModel (k + 1) with hIdef
  have hpc := hp.1
  have hqc := hq.1
  have hip := hp.2
  have hiq := hq.2
  have hfc : Continuous f := f.contMDiff.continuous
  have hpq : f p < f q := hpa.2.trans hqa.1
  have hfp0 : 0 < f p := hb₀.trans hpa.1
  have hfq1 : f q < 1 := hqa.2.trans hb₁
  have nocrit : ∀ x, f p < f x → f x < f q → x ∉ f.criticalPoints := by
    intro x h1 h2 hx
    rcases honly x hx ⟨(hpa.1.trans h1).le, (h2.trans hqa.2).le⟩ with rfl | rfl
    · exact lt_irrefl _ h1
    · exact lt_irrefl _ h2
  have hlk : l ≤ k + 1 := by
    obtain ⟨C⟩ := ξ.criticalChart q hqc
    have h1 := C.index_le
    rw [← index_eq_of_chart ξ C hqc, hiq] at h1
    omega
  obtain ⟨m, hm⟩ : ∃ m, l + m = k + 1 := ⟨k + 1 - l, by omega⟩
  obtain ⟨Dp, ψp, hDp, h0p, hψp, hinjp, hinvp, hψp0, hfψp, hXp⟩ :=
    exists_normal_chart ξ hpc (i := l) (j := m + 1) hip (by omega)
  obtain ⟨Dq, ψq, hDq, h0q, hψq, hinjq, hinvq, hψq0, hfψq, hXq⟩ :=
    exists_normal_chart ξ hqc (i := l + 1) (j := m) hiq (by omega)
  obtain ⟨x, hx⟩ := hone
  set x0 := L.incl x with hx0def
  have hxS : x ∈ L.incl ⁻¹' ξ.rightHandSet p ∩ L.incl ⁻¹' ξ.leftHandSet q := by
    rw [hx]
    rfl
  have hx0R : x0 ∈ ξ.rightHandSet p := hxS.1
  have hx0L : x0 ∈ ξ.leftHandSet q := hxS.2
  have hfx0 : f x0 = a := by
    have : x0 ∈ range L.incl := mem_range_self x
    rwa [L.range_eq] at this
  have hx0c : x0 ∉ f.criticalPoints :=
    nocrit x0 (hfx0 ▸ hpa.2) (hfx0 ▸ hqa.1)
  obtain ⟨γp, γp0, γpc, γpl⟩ := id hx0R
  obtain ⟨γq, γq0, γqc, γql⟩ := id hx0L
  set γq' : ℝ → c.total := fun t => γq (-t) with hγq'
  have hnX : Rearrange.IsSmoothField fun y => -ξ.toFun y :=
    Rearrange.isSmoothField_neg ξ.contMDiff
  have γq'c : IsMIntegralCurveOn γq' (fun y => -ξ.toFun y) (Iic 0) := by
    have h := γqc.comp_mul (-1)
    have e1 : (γq ∘ fun t => t * -1) = γq' := by
      funext t
      simp [γq']
    have e2 : ((-1 : ℝ) • ξ.toFun) = fun y => -ξ.toFun y :=
      funext fun y => neg_one_smul ℝ (ξ.toFun y)
    rw [e1, e2] at h
    refine h.mono fun t (ht : t ≤ 0) => ?_
    change 0 ≤ t * -1
    linarith
  have γq'l : Tendsto γq' atBot (𝓝 q) := γql.comp tendsto_neg_atBot_atTop
  have γq'0 : γq' 0 = x0 := by
    change γq (-0) = x0
    rw [neg_zero, γq0]
  set sw : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1)) →
      EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m) := Prod.swap with hsw
  set eswap := ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin (l + 1)))
  set Dq' := sw ⁻¹' Dq with hDq'def
  set ψq' := ψq ∘ sw with hψq'def
  have hDq' : IsOpen Dq' := hDq.preimage continuous_swap
  have hψq' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1))) I ∞
      ψq' Dq' :=
    hψq.comp (s := Dq') eswap.contDiff.contMDiff.contMDiffOn fun z hz => hz
  have hinjq' : InjOn ψq' Dq' := fun z hz z' hz' h =>
    Prod.swap_injective (hinjq hz hz' h)
  have dψq' : ∀ z ∈ Dq', mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1)))
      I ψq' z = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) I ψq
        (sw z)).comp (show (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1))) →L[ℝ]
          (EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) from eswap) := by
    intro z hz
    have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) sw z
        (show (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1))) →L[ℝ]
          (EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) from eswap) :=
      (show HasFDerivAt sw (eswap : _ →L[ℝ] _) z from eswap.hasFDerivAt).hasMFDerivAt
    have h2 := ((hψq.contMDiffAt (hDq.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (h2.comp z h1).mfderiv
  have hinvq' : ∀ z ∈ Dq', (show EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1))) I ψq' z
      ).IsInvertible := by
    intro z hz
    rw [dψq' z hz]
    exact (hinvq _ hz).comp
      (show (eswap : _ →L[ℝ] _).IsInvertible from ⟨eswap, rfl⟩)
  have hXq' : ∀ z ∈ Dq', mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1)))
      I ψq' z ((-z.1, z.2) : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1))) =
      -ξ.toFun (ψq' z) := by
    intro z hz
    rw [dψq' z hz]
    have h := hXq (sw z) hz
    have e : ((z.2, -z.1) : EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) =
        -((-(sw z).1, (sw z).2)) := by
      refine Prod.ext ?_ rfl
      change z.2 = - -z.2
      rw [neg_neg]
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) I ψq (sw z)
      ((z.2, -z.1) : EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) =
      -ξ.toFun (ψq (sw z))
    rw [e, ← h]
    exact map_neg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) I ψq
      (sw z)) _
  have h0q' : (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1))) ∈ Dq' := h0q
  have hψq'0 : ψq' 0 = q := hψq0
  have ball_in : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (D : Set G), IsOpen D →
      (0 : G) ∈ D → ∃ r > 0, closedBall (0 : G) r ⊆ D := fun D hD h0 =>
    Metric.nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds h0)
  obtain ⟨rp, hrp, hrpD⟩ := ball_in Dp hDp h0p
  obtain ⟨rq, hrq, hrqD⟩ := ball_in Dq hDq h0q
  have hrqD' : closedBall (0 : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (l + 1))) rq ⊆
      Dq' := by
    intro z hz
    refine hrqD (mem_closedBall_zero_iff.mpr ?_)
    rw [Prod.norm_def]
    have := mem_closedBall_zero_iff.mp hz
    rw [Prod.norm_def, max_comm] at this
    exact this
  have nonzero : ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (γ : ℝ → c.total) (ζ : G)
      (β : G → c.total) (r : c.total) (X : Π y : c.total, TangentSpace I y),
      Rearrange.IsSmoothField X → X r = 0 → β 0 = r → γ 0 = x0 → x0 ≠ r →
      IsMIntegralCurveOn γ X (Iic 0) → ∀ t₀ < (0 : ℝ), (∀ t ≤ t₀, γ t = β (Real.exp (t - t₀) • ζ)) →
      ζ ≠ 0 := by
    intro G _ _ γ ζ β r X hXs hXr hβ0 hγ0 hxr hγ t₀ ht₀ htail hz
    have h1 : γ t₀ = r := by rw [htail t₀ le_rfl, hz, smul_zero, hβ0]
    have h₁ : IsMIntegralCurveOn (fun s => γ (s + t₀)) X (Icc 0 (-t₀)) := by
      refine (hγ.comp_add t₀).mono fun s hs => ?_
      change s + t₀ ≤ 0
      linarith [hs.2]
    have h₂ : IsMIntegralCurveOn (fun _ => r) X (Icc 0 (-t₀)) :=
      (isMIntegralCurve_const hXr).isMIntegralCurveOn _
    have := eqOn_Icc_of_isMIntegralCurveOn hXs h₁ h₂ (by
      change γ (0 + t₀) = r
      rw [zero_add, h1]) (right_mem_Icc.mpr (neg_nonneg.mpr ht₀.le))
    change γ (-t₀ + t₀) = r at this
    rw [neg_add_cancel, hγ0] at this
    exact hxr this
  obtain ⟨tp, htp, ζp, -, htailp⟩ := exists_chart_tail hDp h0p hψp hinjp hinvp hXp γpc
    (hψp0.symm ▸ γpl) hrp hrpD
  obtain ⟨tq, htq, ζq, -, htailq⟩ := exists_chart_tail hDq' h0q' hψq' hinjq' hinvq' hXq' γq'c
    (hψq'0.symm ▸ γq'l) hrq hrqD'
  have hζp : ζp ≠ 0 := nonzero γp ζp (fun z => ψp (0, z)) p ξ.toFun ξ.contMDiff
    (ξ.field_eq_zero_of_mem_criticalPoints hpc) hψp0 γp0
    (fun h => hx0c (h ▸ hpc)) γpc tp htp htailp
  have hζq : ζq ≠ 0 := nonzero γq' ζq (fun z => ψq' (0, z)) q _ hnX
    (by rw [ξ.field_eq_zero_of_mem_criticalPoints hqc, neg_zero]) hψq'0 γq'0
    (fun h => hx0c (h ▸ hqc)) γq'c tq htq htailq
  have hnp : 0 < ‖ζp‖ := norm_pos_iff.mpr hζp
  have hnq : 0 < ‖ζq‖ := norm_pos_iff.mpr hζq
  set up := ‖ζp‖⁻¹ • ζp with hup
  set uq := ‖ζq‖⁻¹ • ζq with huq
  have hupn : ‖up‖ = 1 := by
    rw [hup, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnp.ne']
  have huqn : ‖-uq‖ = 1 := by
    rw [norm_neg, huq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnq.ne']
  have axis_p : ∀ s, 0 < s → s ≤ ‖ζp‖ → ∃ t ≤ tp, γp t = ψp (0, s • up) := by
    intro s hs hsn
    refine ⟨tp + Real.log (s / ‖ζp‖), ?_, ?_⟩
    · have : Real.log (s / ‖ζp‖) ≤ 0 :=
        Real.log_nonpos (div_nonneg hs.le hnp.le) ((div_le_one hnp).mpr hsn)
      linarith
    have : Real.log (s / ‖ζp‖) ≤ 0 :=
      Real.log_nonpos (div_nonneg hs.le hnp.le) ((div_le_one hnp).mpr hsn)
    rw [htailp _ (by linarith), add_sub_cancel_left, Real.exp_log (div_pos hs hnp), hup,
      smul_smul, div_eq_mul_inv]
  have axis_q : ∀ s, 0 < s → s ≤ ‖ζq‖ → ∃ t ≤ tq, γq' t = ψq (s • uq, 0) := by
    intro s hs hsn
    have : Real.log (s / ‖ζq‖) ≤ 0 :=
      Real.log_nonpos (div_nonneg hs.le hnq.le) ((div_le_one hnq).mpr hsn)
    refine ⟨tq + Real.log (s / ‖ζq‖), by linarith, ?_⟩
    rw [htailq _ (by linarith), add_sub_cancel_left, Real.exp_log (div_pos hs hnq), huq,
      smul_smul, div_eq_mul_inv]
    rfl
  obtain ⟨Rp, hRpn, hRp⟩ := exists_split up hupn
  obtain ⟨Rq, hRqn, hRq⟩ := exists_split (-uq) huqn
  set A := (f q - f p) / 2 with hA
  have hA0 : 0 < A := by
    rw [hA]
    linarith
  obtain ⟨d, hd0, hd4, hdp, hdq, hdζp, hdζq, hda, hdb, hdA⟩ : ∃ d > (0 : ℝ), d < 1 / 4 ∧
      d ≤ rp / 4 ∧ d ≤ rq / 4 ∧ d ≤ ‖ζp‖ ∧ d ≤ ‖ζq‖ ∧ d ^ 2 < a - f p ∧ d ^ 2 < f q - a ∧
      4 * d ^ 2 < A := by
    have hsq : ∀ (C e : ℝ), 0 < e → ∀ᶠ d in 𝓝 (0 : ℝ), C * d ^ 2 < e := by
      intro C e he
      have : Tendsto (fun d : ℝ => C * d ^ 2) (𝓝 0) (𝓝 (C * 0 ^ 2)) :=
        (tendsto_id.pow 2).const_mul C
      rw [zero_pow two_ne_zero, mul_zero] at this
      exact this.eventually (Iio_mem_nhds he)
    have h : ∀ᶠ d in 𝓝 (0 : ℝ), d < 1 / 4 ∧ d < rp / 4 ∧ d < rq / 4 ∧ d < ‖ζp‖ ∧ d < ‖ζq‖ ∧
        1 * d ^ 2 < a - f p ∧ 1 * d ^ 2 < f q - a ∧ 4 * d ^ 2 < A := by
      filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num),
        eventually_lt_nhds (show (0 : ℝ) < rp / 4 by positivity),
        eventually_lt_nhds (show (0 : ℝ) < rq / 4 by positivity), eventually_lt_nhds hnp,
        eventually_lt_nhds hnq, hsq 1 _ (sub_pos.mpr hpa.2), hsq 1 _ (sub_pos.mpr hqa.1),
        hsq 4 _ hA0] with d h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.mp h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hb (show dist (e / 2) 0 < e by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos he)]
      exact half_lt_self he)
    rw [one_mul] at h6 h7
    exact ⟨e / 2, half_pos he, h1, h2.le, h3.le, h4.le, h5.le, h6, h7, h8⟩
  obtain ⟨v, hvs, hv0, hv1, hvpos, hvint⟩ := exists_speed hd0 hd4 hdA
  set ρ := d / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hd0
  have hρd : ρ < d := half_lt_self hd0
  set Ap : Model l m ≃L[ℝ] EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (m + 1)) :=
    (LinearEquiv.ofLinearMap
      (((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ ℝ _)).prod
        (Rp.toLinearEquiv.toLinearMap.comp ((LinearMap.fst ℝ ℝ _).prod
          ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ ℝ _)))))
      (((LinearMap.fst ℝ ℝ _).comp (Rp.symm.toLinearEquiv.toLinearMap.comp
          (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin l)) _))).prod
        ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin l)) _).prod
          ((LinearMap.snd ℝ ℝ _).comp (Rp.symm.toLinearEquiv.toLinearMap.comp
            (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin l)) _)))))
      (by
        refine LinearMap.ext fun w => Prod.ext rfl ?_
        change Rp (Rp.symm w.2) = w.2
        exact Rp.apply_symm_apply _)
      (by
        refine LinearMap.ext fun u => ?_
        change ((Rp.symm (Rp (u.1, u.2.2))).1, u.2.1, (Rp.symm (Rp (u.1, u.2.2))).2) = u
        rw [Rp.symm_apply_apply])).toContinuousLinearEquiv with hAp
  have hApv : ∀ u : Model l m, Ap u = (u.2.1, Rp (u.1, u.2.2)) := fun _ => rfl
  set Aq : Model l m ≃L[ℝ] EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m) :=
    (LinearEquiv.ofLinearMap
      ((Rq.toLinearEquiv.toLinearMap.comp ((LinearMap.fst ℝ ℝ _).prod
          ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ ℝ _)))).prod
        ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ ℝ _)))
      (((LinearMap.fst ℝ ℝ _).comp (Rq.symm.toLinearEquiv.toLinearMap.comp
          (LinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin m))))).prod
        (((LinearMap.snd ℝ ℝ _).comp (Rq.symm.toLinearEquiv.toLinearMap.comp
            (LinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin m))))).prod
          (LinearMap.snd ℝ _ (EuclideanSpace ℝ (Fin m)))))
      (by
        refine LinearMap.ext fun w => Prod.ext ?_ rfl
        change Rq (Rq.symm w.1) = w.1
        exact Rq.apply_symm_apply _)
      (by
        refine LinearMap.ext fun u => ?_
        change ((Rq.symm (Rq (u.1, u.2.1))).1, (Rq.symm (Rq (u.1, u.2.1))).2, u.2.2) = u
        rw [Rq.symm_apply_apply])).toContinuousLinearEquiv with hAq
  have hAqv : ∀ u : Model l m, Aq u = (Rq (u.1, u.2.1), u.2.2) := fun _ => rfl
  set cp : Model l m → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (m + 1)) := fun u =>
    Ap u with hcp
  set cq : Model l m → EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m) := fun u =>
    Aq u + (uq, 0) with hcq
  have hcqv : ∀ u : Model l m, cq u = (Rq (u.1 - 1, u.2.1), u.2.2) := by
    intro u
    refine Prod.ext ?_ (add_zero _)
    change Rq (u.1, u.2.1) + uq = Rq (u.1 - 1, u.2.1)
    have e : ((u.1 - 1, u.2.1) : ℝ × EuclideanSpace ℝ (Fin l)) = (u.1, u.2.1) - (1, 0) := by
      refine Prod.ext rfl ?_
      change u.2.1 = u.2.1 - 0
      rw [sub_zero]
    rw [e, map_sub, hRq, one_smul, sub_neg_eq_add]
  set gp : Model l m → c.total := ψp ∘ cp with hgp
  set gq : Model l m → c.total := ψq ∘ cq with hgq
  set Op : Set (Model l m) := cp ⁻¹' Dp ∩ {u | u.1 < d} with hOp
  set Oq : Set (Model l m) := cq ⁻¹' Dq ∩ {u | 1 - d < u.1} with hOq
  have cpc : Continuous cp := Ap.continuous
  have cqc : Continuous cq := Aq.continuous.add continuous_const
  have hOpo : IsOpen Op := (hDp.preimage cpc).inter (isOpen_lt continuous_fst continuous_const)
  have hOqo : IsOpen Oq := (hDq.preimage cqc).inter (isOpen_lt continuous_const continuous_fst)
  set F : Model l m → ℝ := modelValue (f p) v with hF
  have vc : Continuous v := hvs.continuous
  have int0 : ∀ s, s ≤ d → ∫ t in (0 : ℝ)..s, v t = s ^ 2 / 2 := by
    intro s hs
    have e : ∫ t in (0 : ℝ)..s, v t = ∫ t in (0 : ℝ)..s, t :=
      intervalIntegral.integral_congr fun t ht => by
        refine hv0 t ?_
        rcases le_total 0 s with h | h
        · rw [uIcc_of_le h] at ht
          exact ht.2.trans hs
        · rw [uIcc_of_ge h] at ht
          exact ht.2.trans hd0.le
    rw [e]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (f := fun t => t ^ 2 / 2) (f' := fun t => t) (fun t _ => by
        exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num))
      (continuous_id.intervalIntegrable _ _)
    rw [h]
    ring
  have int1 : ∀ s, 1 - d ≤ s → ∫ t in (0 : ℝ)..s, v t = A - (1 - s) ^ 2 / 2 := by
    intro s hs
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (vc.intervalIntegrable _ _)
      (vc.intervalIntegrable _ _), hvint]
    have e : ∫ t in (1 : ℝ)..s, v t = ∫ t in (1 : ℝ)..s, (1 - t) :=
      intervalIntegral.integral_congr fun t ht => by
        refine hv1 t ?_
        rcases le_total 1 s with h | h
        · rw [uIcc_of_le h] at ht
          linarith [ht.1]
        · rw [uIcc_of_ge h] at ht
          exact hs.trans ht.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := s)
      (f := fun t => -((1 - t) ^ 2 / 2)) (f' := fun t => 1 - t) (fun t _ => by
        have := ((((hasDerivAt_id t).const_sub 1).pow 2).div_const 2).neg
        exact this.congr_deriv (by
          simp only [id_eq]
          ring))
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
    rw [e, h]
    ring
  have hfgp : ∀ u ∈ Op, f (gp u) = F u := by
    intro u hu
    change f (ψp (cp u)) = f p + 2 * (∫ s in (0 : ℝ)..u.1, v s) - ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2
    rw [hfψp _ hu.1, int0 _ hu.2.le, show (cp u).1 = u.2.1 from rfl,
      show (cp u).2 = Rp (u.1, u.2.2) from rfl, hRpn]
    ring
  have hfgq : ∀ u ∈ Oq, f (gq u) = F u := by
    intro u hu
    change f (ψq (cq u)) = f p + 2 * (∫ s in (0 : ℝ)..u.1, v s) - ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2
    rw [hfψq _ hu.1, int1 _ hu.2.le, hcqv, hRqn]
    change f q - ((u.1 - 1) ^ 2 + ‖u.2.1‖ ^ 2) + ‖u.2.2‖ ^ 2 = _
    rw [hA]
    ring
  have hPchart : FlowChart ξ F v gp Op := by
    have h := flowChart_of_normalChart ξ (F := F) (v := v) hDp hψp hinjp hinvp Ap 0 (O := Op) hOpo
      (fun u hu => by rw [add_zero]; exact hu.1) (fun u hu => by rw [add_zero]; exact hfgp u hu)
      (fun u hu => by
        rw [add_zero]
        have e : Ap (modelField v u) = ((-(cp u).1, (cp u).2) :
            EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (m + 1))) := by
          refine Prod.ext rfl ?_
          change Rp (v u.1, u.2.2) = Rp (u.1, u.2.2)
          rw [hv0 _ hu.2.le]
        rw [e]
        exact hXp _ hu.1)
    have e : (fun u => ψp (Ap u + 0)) = gp := funext fun u => by
      rw [add_zero]
      rfl
    rwa [e] at h
  have hQchart : FlowChart ξ F v gq Oq := by
    refine flowChart_of_normalChart ξ (F := F) (v := v) hDq hψq hinjq hinvq Aq (uq, 0) (O := Oq)
      hOqo (fun u hu => hu.1) hfgq fun u hu => ?_
    have e : Aq (modelField v u) = ((-(cq u).1, (cq u).2) :
        EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) := by
      refine Prod.ext ?_ (by rw [hcqv]; rfl)
      change Rq (v u.1, -u.2.1) = -(cq u).1
      rw [hcqv, hv1 _ hu.2.le, ← map_neg]
      change Rq (1 - u.1, -u.2.1) = Rq (-(u.1 - 1), -u.2.1)
      rw [neg_sub]
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (l + 1)) × EuclideanSpace ℝ (Fin m)) I ψq (cq u)
      (Aq (modelField v u)) = ξ.toFun (ψq (cq u))
    rw [e]
    exact hXq _ hu.1
  have hmemp : ∀ u : Model l m, u.1 < d → ‖u.2.1‖ ≤ d → u.1 ^ 2 + ‖u.2.2‖ ^ 2 ≤ d ^ 2 →
      u ∈ Op := by
    intro u h1 h2 h3
    refine ⟨hrpD (mem_closedBall_zero_iff.mpr ?_), h1⟩
    change max ‖u.2.1‖ ‖Rp (u.1, u.2.2)‖ ≤ rp
    refine (max_le h2 ((sq_le_sq₀ (norm_nonneg _) hd0.le).mp ?_)).trans (by linarith)
    rw [hRpn]
    exact h3
  have hmemq : ∀ u : Model l m, 1 - d < u.1 → (u.1 - 1) ^ 2 + ‖u.2.1‖ ^ 2 ≤ d ^ 2 →
      ‖u.2.2‖ ≤ d → u ∈ Oq := by
    intro u h1 h2 h3
    refine ⟨hrqD (mem_closedBall_zero_iff.mpr ?_), h1⟩
    rw [hcqv]
    change max ‖Rq (u.1 - 1, u.2.1)‖ ‖u.2.2‖ ≤ rq
    refine (max_le ((sq_le_sq₀ (norm_nonneg _) hd0.le).mp ?_) h3).trans (by linarith)
    rw [hRqn]
    exact h2
  have gp0 : gp 0 = p := by
    change ψp (Ap 0) = p
    rw [map_zero, hψp0]
  have gq1 : gq (1, 0) = q := by
    change ψq (cq (1, 0)) = q
    have e : cq ((1, 0) : Model l m) = 0 := by
      rw [hcqv]
      refine Prod.ext ?_ rfl
      change Rq (1 - 1, 0) = 0
      rw [sub_self]
      exact map_zero Rq
    rw [e, hψq0]
  have reachp : ∃ γ : ℝ → c.total, γ 0 = x0 ∧ IsMIntegralCurveOn γ ξ.toFun (Iic 0) ∧
      ∃ t ≤ (0 : ℝ), γ t = gp (ρ, 0) := by
    obtain ⟨t, ht, h⟩ := axis_p ρ hρ0 (hρd.le.trans hdζp)
    refine ⟨γp, γp0, γpc, t, ht.trans htp.le, ?_⟩
    rw [h]
    change _ = ψp (0, Rp (ρ, 0))
    rw [hRp]
  have reachq : ∃ γ : ℝ → c.total, γ 0 = x0 ∧ IsMIntegralCurveOn γ ξ.toFun (Ici 0) ∧
      ∃ t, (0 : ℝ) ≤ t ∧ γ t = gq (1 - ρ, 0) := by
    obtain ⟨t, ht, h⟩ := axis_q ρ hρ0 (hρd.le.trans hdζq)
    refine ⟨γq, γq0, γqc, -t, neg_nonneg.mpr (ht.trans htq.le), ?_⟩
    change γq' t = _
    rw [h]
    change _ = ψq (cq (1 - ρ, 0))
    rw [hcqv]
    have e : Rq (1 - ρ - 1, (0 : EuclideanSpace ℝ (Fin l))) = ρ • uq := by
      rw [show 1 - ρ - 1 = -ρ by ring, hRq, smul_neg, neg_smul, neg_neg]
    exact (congrArg (fun z => ψq (z, 0)) e).symm
  refine ⟨m, ⟨?_⟩⟩
  exact
    { hp := hp
      hq := hq
      dim := hm
      b₀ := b₀
      b₁ := b₁
      hb₀ := hb₀
      hpa := hpa
      hqa := hqa
      hb₁ := hb₁
      honly := honly
      x := x
      hx := hx
      htransverse := htransverse x
      d := d
      v := v
      d_pos := hd0
      d_lt := hd4
      four_d_sq := hdA
      d_sq_lt_p := hda
      d_sq_lt_q := hdb
      v_smooth := hvs
      v_low := hv0
      v_high := hv1
      v_pos := hvpos
      v_integral := hvint
      gp := gp
      gq := gq
      Op := Op
      Oq := Oq
      chart_p := hPchart
      chart_q := hQchart
      lt_of_mem_Op := fun u hu => hu.2
      lt_of_mem_Oq := fun u hu => hu.2
      mem_Op := hmemp
      mem_Oq := hmemq
      gp_zero := gp0
      gq_one := gq1
      reach_p := reachp
      reach_q := reachq }

end Novikov.SmoothCobordism.Cancel
