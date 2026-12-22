module

public import Novikov.SmoothCobordism.Morse
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

theorem eqOn_Icc_of_isMIntegralCurveOn {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {v : Π x : M, TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I M))
    {γ₁ γ₂ : ℝ → M} {T : ℝ} (h₁ : IsMIntegralCurveOn γ₁ v (Icc 0 T))
    (h₂ : IsMIntegralCurveOn γ₂ v (Icc 0 T)) (h₀ : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Icc 0 T) := by
  intro S hS
  have c₁ : ContinuousOn γ₁ (Icc 0 T) := fun t ht => (h₁ t ht).1
  have c₂ : ContinuousOn γ₂ (Icc 0 T) := fun t ht => (h₂ t ht).1
  have hcl : IsClosed ({t | γ₁ t = γ₂ t} ∩ Icc 0 T) := by
    have := (c₁.prodMk c₂).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
    rwa [inter_comm] at this
  refine hcl.Icc_subset_of_forall_mem_nhdsWithin h₀ (fun t ht => ?_) hS
  obtain ⟨heq, ht0, htT⟩ := ht
  change γ₁ t = γ₂ t at heq
  set y := γ₁ t
  set φ := extChartAt I y
  set w : E → E := fun z =>
    show E from mfderiv I 𝓘(ℝ, E) φ (φ.symm z) (v (φ.symm z))
  have hw : ContDiffOn ℝ ∞ w φ.target := by
    set e := trivializationAt E (TangentSpace I : M → Type _) y
    have hbase : e.baseSet = (chartAt H y).source := rfl
    have s₁ : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun x => (e ⟨x, v x⟩).2) e.baseSet :=
      e.contMDiffOn_section_baseSet_iff.mp hv.contMDiffOn
    have s₂ := s₁.comp (contMDiffOn_extChartAt_symm (I := I) (n := ∞) y) (fun z hz => by
      rw [mem_preimage, hbase, ← extChartAt_source I]
      exact φ.map_target hz)
    refine (contMDiffOn_iff_contDiffOn.mp s₂).congr fun z hz => ?_
    have hx : φ.symm z ∈ e.baseSet := by
      rw [hbase, ← extChartAt_source I]
      exact φ.map_target hz
    have h := TangentBundle.continuousLinearMapAt_trivializationAt (𝕜 := ℝ) (I := I)
      (x₀ := y) (x := φ.symm z) (hbase ▸ hx)
    change (show E from mfderiv I 𝓘(ℝ, E) φ (φ.symm z) (v _)) = (e ⟨_, v _⟩).2
    refine (DFunLike.congr_fun h (v _)).symm.trans ?_
    change e.linearMapAt ℝ (φ.symm z) (v _) = _
    rw [e.coe_linearMapAt_of_mem hx]
  have hy : φ y ∈ φ.target := mem_extChartAt_target y
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (extChartAt_target_mem_nhdsWithin (I := I) y)
  set s : Set E := Metric.closedBall (φ y) (r / 2) ∩ range I
  have hs : s ⊆ φ.target := fun z hz =>
    hball ⟨Metric.closedBall_subset_ball (by linarith) hz.1, hz.2⟩
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K w s :=
    ((hw.mono hs).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith one_ne_zero
      ((convex_closedBall _ _).inter I.convex_range)
      ((isCompact_closedBall _ _).inter_right I.isClosed_range)
  have hmem : Icc 0 T ∈ 𝓝[Ici t] t :=
    mem_of_superset (Icc_mem_nhdsGE htT) (Icc_subset_Icc_left ht0)
  have near : ∀ γ : ℝ → M, IsMIntegralCurveOn γ v (Icc 0 T) → γ t = y →
      ∀ᶠ u in 𝓝[Ici t] t, γ u ∈ φ.source ∧ φ (γ u) ∈ s := by
    intro γ hγ hγt
    have hc : ContinuousWithinAt γ (Ici t) t :=
      (hγ t ⟨ht0, htT.le⟩).1.mono_of_mem_nhdsWithin hmem
    have hsrc : φ.source ∈ 𝓝 (γ t) := hγt ▸ extChartAt_source_mem_nhds y
    have hcφ : ContinuousWithinAt (φ ∘ γ) (Ici t) t :=
      (hγt ▸ continuousAt_extChartAt (I := I) y : ContinuousAt φ (γ t)).comp_continuousWithinAt hc
    have hb : Metric.closedBall (φ y) (r / 2) ∈ 𝓝 ((φ ∘ γ) t) := by
      rw [comp_apply, hγt]
      exact Metric.closedBall_mem_nhds _ (by linarith)
    filter_upwards [hc hsrc, hcφ hb] with u hu hu'
    refine ⟨hu, hu', ?_⟩
    exact extChartAt_target_subset_range y (φ.map_source hu)
  have der : ∀ γ : ℝ → M, IsMIntegralCurveOn γ v (Icc 0 T) → ∀ u ∈ Ico 0 T, γ u ∈ φ.source →
      HasDerivWithinAt (φ ∘ γ) (w (φ (γ u))) (Ici u) u := by
    intro γ hγ u hu hsrc
    have hmu : Icc 0 T ∈ 𝓝[Ici u] u :=
      mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left hu.1)
    have hφ : HasMFDerivAt I 𝓘(ℝ, E) φ (γ u) (mfderiv I 𝓘(ℝ, E) φ (γ u)) :=
      (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hsrc)).hasMFDerivAt
    have hcomp := hφ.comp_hasMFDerivWithinAt u
      ((hγ u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin hmu)
    have h' : HasFDerivWithinAt (φ ∘ γ) (ContinuousLinearMap.toSpanSingleton ℝ
        (show E from mfderiv I 𝓘(ℝ, E) φ (γ u) (v (γ u)))) (Ici u) u := by
      refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hcomp).congr_fderiv ?_
      refine ContinuousLinearMap.ext_ring ?_
      change mfderiv I 𝓘(ℝ, E) φ (γ u) ((1 : ℝ) • v (γ u)) =
        (1 : ℝ) • (show E from mfderiv I 𝓘(ℝ, E) φ (γ u) (v (γ u)))
      rw [one_smul, one_smul]
    refine h'.hasDerivWithinAt.congr_deriv ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply_one]
    change _ = (show E from mfderiv I 𝓘(ℝ, E) φ (φ.symm (φ (γ u))) (v (φ.symm (φ (γ u)))))
    rw [φ.left_inv hsrc]
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (((near γ₁ h₁ rfl).and (near γ₂ h₂ heq.symm)).and (Icc_mem_nhdsGE htT))
  have hIcc : Icc t b ⊆ Icc 0 T := fun u hu => ⟨ht0.trans hu.1, (hsub hu).2.2⟩
  have hIco : ∀ u ∈ Ico t b, u ∈ Ico 0 T := fun u hu =>
    ⟨ht0.trans hu.1, hu.2.trans_le (hIcc (right_mem_Icc.mpr (le_of_lt hb))).2⟩
  have hc : ∀ γ : ℝ → M, IsMIntegralCurveOn γ v (Icc 0 T) →
      (∀ u ∈ Icc t b, γ u ∈ φ.source) → ContinuousOn (φ ∘ γ) (Icc t b) := fun γ hγ hm =>
    (continuousOn_extChartAt y).comp (fun u hu => (hγ u (hIcc hu)).1.mono hIcc) hm
  have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => w) (s := fun _ => s)
    (K := K) (f := φ ∘ γ₁) (g := φ ∘ γ₂) (a := t) (b := b) (fun _ _ => hK)
    (hc γ₁ h₁ fun u hu => (hsub hu).1.1.1)
    (fun u hu => der γ₁ h₁ u (hIco u hu) (hsub (Ico_subset_Icc_self hu)).1.1.1)
    (fun u hu => (hsub (Ico_subset_Icc_self hu)).1.1.2)
    (hc γ₂ h₂ fun u hu => (hsub hu).1.2.1)
    (fun u hu => der γ₂ h₂ u (hIco u hu) (hsub (Ico_subset_Icc_self hu)).1.2.1)
    (fun u hu => (hsub (Ico_subset_Icc_self hu)).1.2.2)
    (congrArg φ heq)
  refine mem_of_superset (Ioc_mem_nhdsGT hb) fun u hu => ?_
  have hu' : u ∈ Icc t b := Ioc_subset_Icc_self hu
  exact φ.injOn (hsub hu').1.1.1 (hsub hu').1.2.1 (huniq hu')

theorem eqOn_Ici_of_isMIntegralCurveOn {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {v : Π x : M, TangentSpace I x}
    (hv : ContMDiff I I.tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle I M))
    {γ₁ γ₂ : ℝ → M} (h₁ : IsMIntegralCurveOn γ₁ v (Ici 0))
    (h₂ : IsMIntegralCurveOn γ₂ v (Ici 0)) (h₀ : γ₁ 0 = γ₂ 0) : EqOn γ₁ γ₂ (Ici 0) := by
  exact fun T hT => eqOn_Icc_of_isMIntegralCurveOn hv (h₁.mono Icc_subset_Ici_self)
    (h₂.mono Icc_subset_Ici_self) h₀ (right_mem_Icc.mpr hT)

namespace RelativeCobordism.MorseFunction.GradientLikeField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem disjoint_leftHandSet (ξ : f.GradientLikeField) {p q : c.total} (hpq : p ≠ q) :
    Disjoint (ξ.leftHandSet p) (ξ.leftHandSet q) := by
  refine disjoint_left.mpr ?_
  rintro x ⟨γ₁, h₁0, h₁, t₁⟩ ⟨γ₂, h₂0, h₂, t₂⟩
  have h := eqOn_Ici_of_isMIntegralCurveOn ξ.contMDiff h₁ h₂ (h₁0.trans h₂0.symm)
  refine hpq (tendsto_nhds_unique t₁ (t₂.congr' ?_))
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  exact (h ht).symm

theorem disjoint_rightHandSet (ξ : f.GradientLikeField) {p q : c.total} (hpq : p ≠ q) :
    Disjoint (ξ.rightHandSet p) (ξ.rightHandSet q) := by
  refine disjoint_left.mpr ?_
  rintro x ⟨γ₁, h₁0, h₁, t₁⟩ ⟨γ₂, h₂0, h₂, t₂⟩
  have flip : ∀ γ : ℝ → c.total, IsMIntegralCurveOn γ ξ.toFun (Iic 0) →
      IsMIntegralCurveOn (γ ∘ (· * (-1 : ℝ))) ((-1 : ℝ) • ξ.toFun) (Ici 0) := by
    intro γ hγ
    refine (hγ.comp_mul (-1)).mono fun t (ht : 0 ≤ t) => ?_
    change t * (-1) ≤ 0
    linarith
  have h := eqOn_Ici_of_isMIntegralCurveOn (ξ.contMDiff.const_smul_section (a := (-1 : ℝ)))
    (flip γ₁ h₁) (flip γ₂ h₂) (by simp [h₁0, h₂0])
  refine hpq (tendsto_nhds_unique t₁ (t₂.congr' ?_))
  filter_upwards [Iic_mem_atBot (0 : ℝ)] with t (ht : t ≤ 0)
  have e := h (show 0 ≤ -t by linarith)
  simp only [comp_apply, mul_neg, mul_one, neg_neg] at e
  exact e.symm

end RelativeCobordism.MorseFunction.GradientLikeField

end Novikov.SmoothCobordism
