module

public import Novikov.IntersectionWitt
public import Novikov.NullBordism
public import Novikov.WallSurgery.Tori.Signature.SurgeryData

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold closedModel)

attribute [local instance] ClosedOrientedManifold.charts

theorem ordinarySignature_setCharts {k : ℕ} (N : ClosedOrientedManifold.{0} (4 * k))
    (c : ChartedSpace (Fin (4 * k) → ℝ) N.space) :
    ordinarySignature { N with charts := c } = ordinarySignature N := by
  have h : OrientationPreserving N { N with charts := c }
      (ContinuousMap.HomotopyEquiv.refl N.space) := by
    change integralHomologyMap (CategoryTheory.CategoryStruct.id N.space) (4 * k)
      N.fundamentalClass = N.fundamentalClass
    simp only [integralHomologyMap, CategoryTheory.Functor.map_id, ModuleCat.id_apply]
  exact congrArg (fun w => complexWittSignature (Witt.map rationalComplexStarHom w))
    (intersectionWittClass_homotopyEquiv N { N with charts := c } _ h).symm

theorem exists_smoothModel {d k : ℕ} (h : d = 4 * k) (M : CompactManifold.{0} (closedModel d))
    [ConnectedSpace M.carrier] (N : ClosedOrientedManifold.{0} (4 * k))
    (e : M.carrier ≃ₜ N.space) (hsig : ordinarySignature N ≠ 0) :
    ∃ (N' : ClosedOrientedManifold.{0} (4 * k))
      (_ : M.carrier ≃ₘ⟮closedModel d, 𝓘(ℝ, Fin (4 * k) → ℝ)⟯ N'.space),
      PontryaginDef.IsSmoothAtlas N' ∧ ConnectedSpace N'.space ∧ ordinarySignature N' ≠ 0 := by
  subst h
  let cN := chartedSpaceOfHomeomorph (H := Fin (4 * k) → ℝ) e.symm
  let N' : ClosedOrientedManifold.{0} (4 * k) := { N with charts := cN }
  have sN : IsManifold 𝓘(ℝ, Fin (4 * k) → ℝ) ∞ N.space :=
    isManifold_chartedSpaceOfHomeomorph (W := M.carrier) 𝓘(ℝ, Fin (4 * k) → ℝ) e.symm
  have h₁ : ContMDiff 𝓘(ℝ, Fin (4 * k) → ℝ) 𝓘(ℝ, Fin (4 * k) → ℝ) ∞ e :=
    contMDiff_chartedSpaceOfHomeomorph_symm (H := Fin (4 * k) → ℝ) 𝓘(ℝ, Fin (4 * k) → ℝ)
      e.symm
  have h₂ : ContMDiff 𝓘(ℝ, Fin (4 * k) → ℝ) 𝓘(ℝ, Fin (4 * k) → ℝ) ∞ e.symm :=
    contMDiff_chartedSpaceOfHomeomorph (H := Fin (4 * k) → ℝ) 𝓘(ℝ, Fin (4 * k) → ℝ) e.symm
  have : ConnectedSpace N.space := e.surjective.connectedSpace e.continuous
  have hsig' : ordinarySignature N' ≠ 0 := by
    rw [ordinarySignature_setCharts]
    exact hsig
  exact ⟨N', ⟨e.toEquiv, h₁, h₂⟩, sN, this, hsig'⟩

end Novikov.WallSurgery.Tori
