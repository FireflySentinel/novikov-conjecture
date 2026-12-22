module

public import Novikov.WallSurgery.Tori.Signature.Marking
public import NovikovDefinitions.SmoothHirzebruchClass
public import Novikov.CollaredBoundaryClass

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ} {y y' : StructureRep k n}

attribute [local instance] ClosedOrientedManifold.charts

def cornerPoint (v : HandleSphere k) (α : ℝ) : HandleSphere (k + 1) :=
  ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => Real.cos α * (v : EuclideanSpace ℝ (Fin k)) i) (Real.sin α)), by
    have hv : ∑ i, (v : EuclideanSpace ℝ (Fin k)) i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, mem_sphere_zero_iff_norm.1 v.2, one_pow]
    rw [mem_sphere_zero_iff_norm]
    refine (sq_eq_one_iff.1 ?_).resolve_right fun h => ?_
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_pow]
      rw [← Finset.mul_sum, hv, mul_one, Real.cos_sq_add_sin_sq]
    · exact absurd (h ▸ norm_nonneg _) (by norm_num)⟩

def Cobordism.FoldRel {c : Cobordism y y} (m : c.Marking) (p p' : c.data.2.manifold) : Prop :=
  p = p' ∨ ∃ q, p = m.lower q ∧ p' = m.upper q ∨ p = m.upper q ∧ p' = m.lower q

structure Cobordism.Closure {c : Cobordism y y} (m : c.Marking) where
  manifold : ClosedOrientedManifold.{0} (k + n + 1)
  smooth : PontryaginDef.IsSmoothAtlas manifold
  glue : C(c.data.2.manifold, manifold.space)
  surjective : Surjective glue
  glue_eq_iff : ∀ p p', glue p = glue p' ↔ Cobordism.FoldRel m p p'
  glue_smooth : ContMDiff (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ glue
  glue_immersion : ∀ p, (¬ ∃ q, m.lower q = p ∧ m.upper q = p) →
    Injective (mfderiv (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) glue p)
  corner : ∃ (Φ : HandleSphere k × (Fin n → ℝ) × ℂ → manifold.space) (δ : ℝ), 0 < δ ∧
    (∀ z : HandleSphere k × (Fin n → ℝ) × ℂ, ‖z.2.2‖ < δ ^ 2 →
      IsLocalDiffeomorphAt ((𝓡 (k - 1)).prod ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, ℂ)))
        𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Φ z) ∧
    ∀ (v : HandleSphere k) (t : Fin n → ℝ) (α : ℝ) (a : collarDomain (k + 1) n (equatorBand k)),
      a.1.1 = cornerPoint v α → a.1.2.1 = t → α ^ 2 + (a.1.2.2 : ℝ) ^ 2 < δ ^ 2 →
        Φ (v, t, ((α : ℂ) + (a.1.2.2 : ℝ) * Complex.I) ^ 2) = glue (c.data.2.collar.toFun a)
  torus : C(manifold.space, Torus n)
  torus_glue : ∀ p, torus (glue p) = (c.data.2.map p).2
  fundamental : ∃ (z : Chains ℤ c.data.2.manifold (k + n + 1))
    (w : Chains ℤ manifold.space (k + n + 1))
    (hw : w ∈ (singularComplex ℤ manifold.space).cycles (k + n + 1)),
    c.IsFundamentalChain z ∧
    integralAbsoluteHomologyEquiv manifold.space (k + n + 1) manifold.fundamentalClass =
      (singularComplex ℤ manifold.space).cycleClass w hw ∧
    w - push ℤ glue (k + n + 1) z ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
      supportedIn ℤ (glue '' c.boundarySet) (k + n + 1)

end Novikov.WallSurgery.Tori
