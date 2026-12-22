module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.LocalIntersection

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

theorem exists_sphere_transition (y : HandleSphere (q + 3)) (u₁ : 𝔼) :
    ∃ τ' : 𝔼 →L[ℝ] 𝔼,
      HasFDerivAt (fun u => chartAt 𝔼 y (sphereParam q (sphereParam q y u₁) u)) τ' 0 ∧
      chartAt 𝔼 y (sphereParam q (sphereParam q y u₁) 0) = u₁ ∧
      (∀ᶠ u in 𝓝 0, sphereParam q y (chartAt 𝔼 y (sphereParam q (sphereParam q y u₁) u)) =
        sphereParam q (sphereParam q y u₁) u) ∧
      (show 𝔼 →L[ℝ] 𝔼 from mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (chartAt 𝔼 y) (sphereParam q y u₁)) =
        τ' := by
  set y' := sphereParam q y u₁ with hy'
  set φ' := sphereParam q y' with hφ'
  set τ : 𝔼 → 𝔼 := fun u => chartAt 𝔼 y (φ' u) with hτ
  have hy'src : y' ∈ (chartAt 𝔼 y).source := by
    rw [hy', sphereParam_apply]
    exact (chartAt 𝔼 y).map_target (by
      rw [chartAt_target_sphere]
      exact mem_univ _)
  have hφ'0 : φ' 0 = y' := sphereParam_zero q y'
  have hτ0 : τ 0 = u₁ := by
    change chartAt 𝔼 y (φ' 0) = u₁
    rw [hφ'0, hy', sphereParam_apply]
    exact (chartAt 𝔼 y).right_inv (by
      rw [chartAt_target_sphere]
      exact mem_univ _)
  have hτs : ContDiffAt ℝ ∞ τ 0 := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓡 (q + 2))
      (g := chartAt 𝔼 y) (f := φ') 0 ?_ (contMDiff_sphereParam q y').contMDiffAt)
    rw [hφ'0]
    exact contMDiffOn_chart.contMDiffAt ((chartAt 𝔼 y).open_source.mem_nhds hy'src)
  refine ⟨fderiv ℝ τ 0, (hτs.differentiableAt (by simp)).hasFDerivAt, hτ0, ?_, ?_⟩
  · have h5 : ∀ᶠ u in 𝓝 (0 : 𝔼), φ' u ∈ (chartAt 𝔼 y).source :=
      φ'.continuous.continuousAt.preimage_mem_nhds
        ((chartAt 𝔼 y).open_source.mem_nhds (by rwa [hφ'0]))
    filter_upwards [h5] with u h7
    rw [sphereParam_apply]
    exact (chartAt 𝔼 y).left_inv h7
  · have h : MDifferentiableAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) (chartAt 𝔼 y) y' :=
      (contMDiffOn_chart.contMDiffAt (n := ∞)
        ((chartAt 𝔼 y).open_source.mem_nhds hy'src)).mdifferentiableAt (by simp)
    have h0 : extChartAt 𝓘(ℝ, 𝔼) y' y' = 0 := chartAt_self_sphere q y'
    have h1 : writtenInExtChartAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼) y' (chartAt 𝔼 y) = τ := funext fun u => by
      change chartAt 𝔼 y ((chartAt 𝔼 y').symm u) = chartAt 𝔼 y (φ' u)
      rw [hφ', sphereParam_apply]
    rw [h.mfderiv, h0, h1, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl

theorem smul_eq_smul_of_sign {H : Type*} [AddCommGroup H] (a b : H) (s₀ sT sτ u u' : ℤ)
    (h6 : s₀ • a = (sT * (s₀ * sτ)) • b) (h0 : s₀ * s₀ = 1) (hu : u' = u * sT * sτ) :
    u' • b = u • a := by
  have h1 : a = (sT * sτ) • b := by
    have h2 := congrArg (fun x => s₀ • x) h6
    change s₀ • s₀ • a = s₀ • (sT * (s₀ * sτ)) • b at h2
    rw [smul_smul, smul_smul, h0, one_smul] at h2
    rw [h2]
    congr 1
    linear_combination sT * sτ * h0
  rw [h1, smul_smul, hu, mul_assoc]

end Novikov.HomotopySphere.EvenSurgery
