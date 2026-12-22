module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Novikov.SmoothCobordism.Whitney

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure IsMetricOn (G : E → E →L[ℝ] E →L[ℝ] ℝ) (Ω : Set E) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G Ω
  symm : ∀ y ∈ Ω, ∀ a b, G y a b = G y b a
  pos : ∀ y ∈ Ω, ∀ a, a ≠ 0 → 0 < G y a a

def koszul (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y a b : E) : E →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (fderiv ℝ G y a b + fderiv ℝ G y b a -
    (ContinuousLinearMap.apply ℝ ℝ b).comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a).comp (fderiv ℝ G y)))

omit [FiniteDimensional ℝ E] in
theorem koszul_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y a b c : E) :
    koszul G y a b c =
      2⁻¹ * (fderiv ℝ G y a b c + fderiv ℝ G y b a c - fderiv ℝ G y c a b) :=
  rfl

def christoffel (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y a b : E) : E :=
  (G y).inverse (koszul G y a b)

namespace IsMetricOn

variable {G : E → E →L[ℝ] E →L[ℝ] ℝ} {Ω : Set E} (hG : IsMetricOn G Ω)
include hG

omit [FiniteDimensional ℝ E] in
theorem injective_apply {y : E} (hy : y ∈ Ω) : Injective (G y) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  by_contra h
  have := hG.pos y hy a h
  rw [ha] at this
  exact lt_irrefl _ this

theorem isInvertible {y : E} (hy : y ∈ Ω) : (G y).IsInvertible := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq).symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (G y : E →ₗ[ℝ] E →L[ℝ] ℝ) (hG.injective_apply hy)
    hdim).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩

theorem apply_christoffel {y : E} (hy : y ∈ Ω) (a b : E) :
    G y (christoffel G y a b) = koszul G y a b :=
  (hG.isInvertible hy).self_apply_inverse _

theorem contDiffOn_christoffel (hΩ : IsOpen Ω) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f a b : X → E} {S : Set X} (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S)
    (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S) (hfS : MapsTo f S Ω) :
    ContDiffOn ℝ ∞ (fun x => christoffel G (f x) (a x) (b x)) S := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hS.mem_nhds hx)
  have hax : ContDiffAt ℝ ∞ a x := ha.contDiffAt (hS.mem_nhds hx)
  have hbx : ContDiffAt ℝ ∞ b x := hb.contDiffAt (hS.mem_nhds hx)
  have hGx : ContDiffAt ℝ ∞ G (f x) := hG.contDiffOn.contDiffAt (hΩ.mem_nhds (hfS hx))
  have hD : ContDiffAt ℝ ∞ (fun x => fderiv ℝ G (f x)) x :=
    (hGx.fderiv_right (m := ∞) (by simp)).comp x hfx
  have hinv : ContDiffAt ℝ ∞ (fun x => (G (f x)).inverse) x := by
    obtain ⟨e, he⟩ := hG.isInvertible (hfS hx)
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E →L[ℝ] ℝ) → _) (G (f x)) :=
      he ▸ contDiffAt_map_inverse e
    exact h1.comp x (hGx.comp x hfx)
  have hk : ContDiffAt ℝ ∞ (fun x => koszul G (f x) (a x) (b x)) x := by
    have h1 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ G (f x) (a x) (b x)) x :=
      (hD.clm_apply hax).clm_apply hbx
    have h2 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ G (f x) (b x) (a x)) x :=
      (hD.clm_apply hbx).clm_apply hax
    have h3 : ContDiffAt ℝ ∞ (fun x => (ContinuousLinearMap.apply ℝ ℝ (b x)).comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (a x)).comp (fderiv ℝ G (f x)))) x :=
      ((ContinuousLinearMap.apply ℝ ℝ).contDiff.contDiffAt.comp x hbx).clm_comp
        (((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ)).contDiff.contDiffAt.comp x hax).clm_comp hD)
    exact ((h1.add h2).sub h3).const_smul _
  exact hinv.clm_apply hk

theorem christoffel_transform {H : E → E →L[ℝ] E →L[ℝ] ℝ} {Ω' : Set E} (hH : IsMetricOn H Ω')
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') {τ : E → E} (hτ : ContDiffOn ℝ ∞ τ Ω) (hmaps : MapsTo τ Ω Ω')
    (hpull : ∀ y ∈ Ω, ∀ a b, G y a b = H (τ y) (fderiv ℝ τ y a) (fderiv ℝ τ y b))
    {y : E} (hy : y ∈ Ω) (a b : E) :
    fderiv ℝ τ y (christoffel G y a b) =
      christoffel H (τ y) (fderiv ℝ τ y a) (fderiv ℝ τ y b) +
        fderiv ℝ (fderiv ℝ τ) y a b := by
  set L := fderiv ℝ τ y with hL
  set Q := fderiv ℝ (fderiv ℝ τ) y with hQ
  have hτy : ContDiffAt ℝ ∞ τ y := hτ.contDiffAt (hΩ.mem_nhds hy)
  have hτd : HasFDerivAt τ L y := (hτy.differentiableAt (by simp)).hasFDerivAt
  have hDτ : HasFDerivAt (fderiv ℝ τ) Q y :=
    ((hτy.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hQs : ∀ u v, Q u v = Q v u := fun u v =>
    (hτy.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq u v
  have hHd : HasFDerivAt H (fderiv ℝ H (τ y)) (τ y) :=
    ((hH.contDiffOn.contDiffAt (hΩ'.mem_nhds (hmaps hy))).differentiableAt (by simp)).hasFDerivAt
  have hGd : HasFDerivAt G (fderiv ℝ G y) y :=
    ((hG.contDiffOn.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hDG : ∀ c u v, fderiv ℝ G y c u v =
      fderiv ℝ H (τ y) (L c) (L u) (L v) + H (τ y) (Q c u) (L v) + H (τ y) (L u) (Q c v) := by
    intro c u v
    have h1 : HasFDerivAt (fun z => G z u v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u).comp (fderiv ℝ G y))) y := by
      have e1 := hGd.clm_apply (hasFDerivAt_const u y)
      have e2 := e1.clm_apply (hasFDerivAt_const v y)
      convert e2 using 1
      refine ContinuousLinearMap.ext fun w => ?_
      simp
    have h2 : HasFDerivAt (fun z => H (τ z) (fderiv ℝ τ z u) (fderiv ℝ τ z v))
        ((H (τ y) (L u)).comp (Q.flip v) +
          ((H (τ y)).comp (Q.flip u) + ((fderiv ℝ H (τ y)).comp L).flip (L u)).flip (L v)) y := by
      have e1 : HasFDerivAt (fun z => H (τ z)) ((fderiv ℝ H (τ y)).comp L) y := hHd.comp y hτd
      have eu : HasFDerivAt (fun z => fderiv ℝ τ z u) (Q.flip u) y := by
        have := hDτ.clm_apply (hasFDerivAt_const u y)
        convert this using 1
        refine ContinuousLinearMap.ext fun w => ?_
        simp
      have ev : HasFDerivAt (fun z => fderiv ℝ τ z v) (Q.flip v) y := by
        have := hDτ.clm_apply (hasFDerivAt_const v y)
        convert this using 1
        refine ContinuousLinearMap.ext fun w => ?_
        simp
      exact (e1.clm_apply eu).clm_apply ev
    have heq : (fun z => G z u v) =ᶠ[𝓝 y] fun z => H (τ z) (fderiv ℝ τ z u) (fderiv ℝ τ z v) := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      exact hpull z hz u v
    have := congrArg (fun T : E →L[ℝ] ℝ => T c) (h1.unique (h2.congr_of_eventuallyEq heq))
    simp only [ContinuousLinearMap.flip_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply] at this
    rw [this]
    ring
  have hkey : ∀ c, H (τ y) (L (christoffel G y a b)) (L c) =
      H (τ y) (christoffel H (τ y) (L a) (L b) + Q a b) (L c) := by
    intro c
    have h1 : H (τ y) (L (christoffel G y a b)) (L c) = koszul G y a b c := by
      rw [← hpull y hy, hG.apply_christoffel hy]
    have h2 : H (τ y) (christoffel H (τ y) (L a) (L b)) = koszul H (τ y) (L a) (L b) :=
      hH.apply_christoffel (hmaps hy) _ _
    rw [h1, map_add, add_apply, h2, koszul_apply, koszul_apply, hDG, hDG, hDG,
      hQs b a, hQs c a, hQs c b, hH.symm (τ y) (hmaps hy) (L b) (Q a c),
      hH.symm (τ y) (hmaps hy) (L a) (Q b c)]
    ring
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hLsurj : Surjective L := by
    have hinj : Injective L := by
      refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
      by_contra h
      have := hG.pos y hy u h
      rw [hpull y hy u u, ← hL, hu] at this
      simp at this
    exact LinearMap.surjective_of_injective (f := (L : E →ₗ[ℝ] E)) hinj
  refine hH.injective_apply (hmaps hy) (ContinuousLinearMap.ext fun d => ?_)
  obtain ⟨c, rfl⟩ := hLsurj d
  exact hkey c

end IsMetricOn

end Novikov.SmoothCobordism.Whitney
