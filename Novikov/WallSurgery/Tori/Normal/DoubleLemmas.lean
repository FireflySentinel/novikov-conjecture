module

public import Novikov.WallSurgery.Tori.Normal.DoubleSmooth

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix Novikov.PontryaginDef
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal (Glued glueInl glueInr glueInl_eq_glueInr
  glueInl_injective glueInr_injective isOpenEmbedding_glueInl isOpenEmbedding_glueInr
  exists_isManifold_glued range_glueInl_union_range_glueInr liftTo contMDiffAt_liftTo
  eventually_liftTo)

variable {k n r m K : ℕ} {y : StructureRep k n}

theorem continuous_twistLinear {Z : Type*} [TopologicalSpace Z] (hr : 0 < r)
    {p u : Z → EuclideanSpace ℝ (Fin (k+1))} {t : Z → Fin n → ℝ} {w : Z → Fin r → ℝ}
    {s : Set Z} (hp : ContinuousOn p s) (hu : ContinuousOn u s) (ht : ContinuousOn t s)
    (hw : ContinuousOn w s) :
    ContinuousOn (fun z => twistLinear hr (p z) ((u z, t z), w z)) s := by
  have v : ContinuousOn (fun z => u z + w z ⟨0, hr⟩ • p z) s :=
    hu.add (((continuous_apply _).comp_continuousOn hw).smul hp)
  refine ((continuousOn_pi.2 fun i : Fin k =>
    (PiLp.continuous_apply 2 _ i.castSucc).comp_continuousOn v).prodMk ht).prodMk ?_
  refine continuousOn_pi.2 fun j => ?_
  by_cases h : j = ⟨0, hr⟩
  · subst h
    refine ((PiLp.continuous_apply 2 _ (Fin.last k)).comp_continuousOn v).congr fun z _ => ?_
    exact update_self _ _ _
  · refine ((continuous_apply j).comp_continuousOn hw).congr fun z _ => ?_
    exact update_of_ne h _ _

theorem inner_sphereAmbient_sphereDeriv (z : SphereProduct k n) (v : Fin (k + n) → ℝ) :
    inner ℝ (sphereAmbient z) (sphereDeriv z v) = (0 : ℝ) := by
  have d := ((contMDiff_sphereAmbient (k := k) (n := n) z).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have c : (fun z' : SphereProduct k n => ‖sphereAmbient z'‖ ^ 2) = fun _ => (1 : ℝ) :=
    funext fun z' => by
      rw [show ‖sphereAmbient z'‖ = 1 from mem_sphere_zero_iff_norm.1 z'.2.2, one_pow]
  have t : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (k+1)) => ‖u‖ ^ 2)
      (2 • (innerSL ℝ (sphereAmbient z))) (sphereAmbient z) :=
    (hasStrictFDerivAt_norm_sq (sphereAmbient z)).hasFDerivAt
  have h := t.hasMFDerivAt.comp z d
  have e : HasMFDerivAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ)
      ((fun u : EuclideanSpace ℝ (Fin (k+1)) => ‖u‖ ^ 2) ∘ sphereAmbient) z
      (0 : (Fin (k + n) → ℝ) →L[ℝ] ℝ) := by
    change HasMFDerivAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ)
      (fun z' : SphereProduct k n => ‖sphereAmbient z'‖ ^ 2) z _
    rw [c]
    exact hasMFDerivAt_const (1 : ℝ) z
  have q := DFunLike.congr_fun (hasMFDerivAt_unique h e) v
  change (2 : ℕ) • inner ℝ (sphereAmbient z) (sphereDeriv z v) = (0 : ℝ) at q
  rw [nsmul_eq_mul] at q
  exact (mul_eq_zero.mp q).resolve_left (by norm_num)

end Novikov.WallSurgery.Tori
