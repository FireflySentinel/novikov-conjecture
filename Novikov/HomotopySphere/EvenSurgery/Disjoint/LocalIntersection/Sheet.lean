module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection.DiscClass

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

section Local

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

local notation "ℙ" => Fin (q + 2) → ℝ

local notation "𝒮" => HandleSphere (q + 3)

def sphereParam (y : 𝒮) : C(𝔼, 𝒮) :=
  (sphereChart q y).comp ⟨chartEquiv q, (chartEquiv q).continuous⟩

theorem sphereParam_apply (y : 𝒮) (u : 𝔼) : sphereParam q y u = (chartAt 𝔼 y).symm u := by
  change (chartAt 𝔼 y).symm ((chartEquiv q).symm (chartEquiv q u)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem sphereParam_zero (y : 𝒮) : sphereParam q y 0 = y := by
  change sphereChart q y (chartEquiv q 0) = y
  rw [map_zero, sphereChart_zero]

theorem isOpenEmbedding_sphereParam (y : 𝒮) : IsOpenEmbedding (sphereParam q y) :=
  (isOpenEmbedding_sphereChart q y).comp (chartEquiv q).toHomeomorph.isOpenEmbedding

theorem contMDiff_sphereParam (y : 𝒮) : ContMDiff 𝓘(ℝ, 𝔼) (𝓡 (q + 2)) ∞ (sphereParam q y) := by
  have h : ContMDiffOn 𝓘(ℝ, 𝔼) (𝓡 (q + 2)) ∞ (chartAt 𝔼 y).symm (chartAt 𝔼 y).target :=
    contMDiffOn_chart_symm
  rw [chartAt_target_sphere] at h
  exact (contMDiffOn_univ.1 h).congr (sphereParam_apply q y)

def shrink (ε : ℝ) : C(ℙ, 𝔼) :=
  (⟨(chartEquiv q).symm, (chartEquiv q).symm.continuous⟩ : C(ℙ, 𝔼)).comp (shrinkPi q ε)

theorem shrink_ne_zero {ε : ℝ} (hε : 0 < ε) {v : ℙ} (hv : v ≠ 0) : shrink q ε v ≠ 0 :=
  fun h => shrinkPi_ne_zero q hε hv
    ((chartEquiv q).symm.injective (h.trans (map_zero (chartEquiv q).symm).symm))

theorem norm_shrink_le {ε : ℝ} (hε : 0 ≤ ε) (v : ℙ) :
    ‖shrink q ε v‖ ≤ ‖((chartEquiv q).symm : ℙ →L[ℝ] 𝔼)‖ * ε :=
  (((chartEquiv q).symm : ℙ →L[ℝ] 𝔼).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_shrinkPi_le q hε v) (norm_nonneg _))

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  {Y : Type u} [TopologicalSpace Y] (ι : C(V, Y)) (f : HandleSphere (q + 3) → V)

def chartSheet (y : 𝒮) (u : 𝔼) : EV := chartAt EV (f y) (f (sphereParam q y u))

def sheetDerivative (y : 𝒮) : 𝔼 →L[ℝ] EV := fderiv ℝ (chartSheet q (EV := EV) f y) 0

def modelDisc (y : 𝒮) (ε : ℝ) (g : 𝔼 → EV) (u : 𝔼) (v : ℙ) : Y :=
  ι ((chartAt EV (f y)).symm (chartSheet q (EV := EV) f y u + g (shrink q ε v)))

def IsDiscClass (y : 𝒮) (A : 𝔼 →L[ℝ] EV)
    (a : Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2)) : Prop :=
  ∃ δ > (0 : ℝ), ∀ ε ∈ Ioc 0 δ,
    Continuous (modelDisc q ι f y ε A 0) ∧
      MapsTo (modelDisc q ι f y ε A 0) ({0}ᶜ : Set ℙ) (range (ι ∘ f))ᶜ ∧
      discClass q (range (ι ∘ f))ᶜ (modelDisc q ι f y ε A 0) = a

variable {f} (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f)

include hf

omit [FiniteDimensional ℝ EV] in
theorem eventually_contDiffAt_chartSheet (y : 𝒮) :
    ∀ᶠ u in 𝓝 (0 : 𝔼), f (sphereParam q y u) ∈ (chartAt EV (f y)).source ∧
      ContDiffAt ℝ ∞ (chartSheet q (EV := EV) f y) u := by
  have h : ∀ᶠ u in 𝓝 (0 : 𝔼), f (sphereParam q y u) ∈ (chartAt EV (f y)).source := by
    refine (hf.contMDiff.continuous.comp (sphereParam q y).continuous).continuousAt.preimage_mem_nhds
      ((chartAt EV (f y)).open_source.mem_nhds ?_)
    change f (sphereParam q y 0) ∈ _
    rw [sphereParam_zero]
    exact mem_chart_source _ _
  filter_upwards [h] with u hu
  refine ⟨hu, contMDiffAt_iff_contDiffAt.1 ?_⟩
  have hc : ContMDiffAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) ∞ (chartAt EV (f y)) (f (sphereParam q y u)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt EV (f y)).open_source.mem_nhds hu)
  exact hc.comp u (hf.contMDiff.contMDiffAt.comp u (contMDiff_sphereParam q y).contMDiffAt)

omit [FiniteDimensional ℝ EV] in
theorem hasStrictFDerivAt_chartSheet (y : 𝒮) :
    HasStrictFDerivAt (chartSheet q (EV := EV) f y) (sheetDerivative q (EV := EV) f y) 0 :=
  (eventually_contDiffAt_chartSheet q hf y).self_of_nhds.2.hasStrictFDerivAt (by simp)

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem sheetDerivative_eq_mfderiv (y : 𝒮) :
    sheetDerivative q (EV := EV) f y =
      (show 𝔼 →L[ℝ] EV from mfderiv (𝓡 (q + 2)) 𝓘(ℝ, EV) f y) := by
  have h : MDifferentiableAt (𝓡 (q + 2)) 𝓘(ℝ, EV) f y :=
    hf.contMDiff.mdifferentiableAt (by simp)
  have e : chartSheet q (EV := EV) f y = writtenInExtChartAt (𝓡 (q + 2)) 𝓘(ℝ, EV) y f :=
    funext fun u => by
      change chartAt EV (f y) (f (sphereParam q y u)) = chartAt EV (f y) (f ((chartAt 𝔼 y).symm u))
      rw [sphereParam_apply]
  have h0 : extChartAt (𝓡 (q + 2)) y y = 0 := chartAt_self_sphere q y
  change fderiv ℝ (chartSheet q (EV := EV) f y) 0 = _
  rw [h.mfderiv, h0, e, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl


end Local

end Novikov.HomotopySphere.EvenSurgery
