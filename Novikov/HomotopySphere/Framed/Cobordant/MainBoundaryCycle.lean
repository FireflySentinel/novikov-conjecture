module

public import Novikov.HomotopySphere.Framed.Cobordant.MainBase

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u


open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

namespace CobordantStep

theorem hz11 {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (e₁ : M₁.space ≃ₜ Y)
    (η : c.total ≃ₜ Y') (ι₁ : C(Y, Y'))
    (hfc₁ : ∀ a : integralHomology M₁.space n,
      integralHomologyCongr (X := c.total.carrier |> TopCat.of) (Y := TopCat.of Y') η n
          (integralHomologyMap (TopCat.ofHom c.inr.toFun) n a) =
        integralHomologyMap (TopCat.ofHom ι₁) n
          (integralHomologyCongr (X := M₁.space) (Y := TopCat.of Y) e₁ n a))
    {z z' : Chains ℤ Y n} (hz : z ∈ (singularComplex ℤ Y).cycles n)
    (hz' : z' ∈ (singularComplex ℤ Y).cycles n)
    (h : (inducedMap ℤ ι₁).homologyMap n ((singularComplex ℤ Y).cycleClass z hz) =
      (inducedMap ℤ ι₁).homologyMap n ((singularComplex ℤ Y).cycleClass z' hz')) :
    (singularComplex ℤ Y).cycleClass z hz = (singularComplex ℤ Y).cycleClass z' hz' := by
  have hinj : Function.Injective ((inducedMap ℤ ι₁).homologyMap n) := by
    have key : ∀ a : integralHomology (TopCat.of Y) n,
        integralHomologyMap (TopCat.ofHom ι₁) n a = 0 → a = 0 := by
      intro a ha
      obtain ⟨au, rfl⟩ := (integralHomologyCongr (X := M₁.space) (Y := TopCat.of Y)
        e₁ n).surjective a
      rw [← hfc₁] at ha
      have h1 : integralHomologyMap (TopCat.ofHom c.inr.toFun) n au = 0 :=
        (integralHomologyCongr (X := TopCat.of c.total.carrier) (Y := TopCat.of Y')
          η n).injective (ha.trans (map_zero _).symm)
      have h2 : au = 0 := integralHomologyMap_injective_of_leftInverse (X := M₁.space)
        (Y := TopCat.of c.total.carrier) (TopCat.ofHom c.inr.toFun)
        (TopCat.ofHom c.inr.invFun) c.inr.left_inv n (h1.trans (map_zero _).symm)
      rw [h2, map_zero]
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    obtain ⟨a, rfl⟩ := (integralAbsoluteHomologyEquiv (TopCat.of Y) n).surjective b
    have h1 := integralAbsoluteHomologyEquiv_natural (X := TopCat.of Y)
      (Y := TopCat.of Y') (TopCat.ofHom ι₁) n a
    have h2 : integralHomologyMap (TopCat.ofHom ι₁) n a = 0 :=
      (integralAbsoluteHomologyEquiv (TopCat.of Y') n).injective
        ((h1.trans hb).trans (map_zero _).symm)
    rw [key a h2, map_zero]
  exact hinj h

end CobordantStep

end Novikov.HomotopySphere
