module

public import Novikov.HigherSignature
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity MonoidalCategory
open scoped Simplicial

namespace Novikov

universe u

variable {X Y : TopCat.{u}} {f g : X ⟶ Y}

def singularTopologicalHomotopy (H : ContinuousMap.Homotopy f.hom g.hom) :
    SSet.Homotopy (TopCat.toSSet.map f) (TopCat.toSSet.map g) :=
  TopCat.Homotopy.toSSet H

theorem rationalHomologyMap_homotopy (H : ContinuousMap.Homotopy f.hom g.hom) (n : ℕ) :
    rationalHomologyMap f n = rationalHomologyMap g n := by
  have h := (singularTopologicalHomotopy H).congr_homologyMap rationalCoefficient.{u} n
  exact congrArg ModuleCat.Hom.hom h

@[simp] theorem rationalHomologyMap_id (X : TopCat.{u}) (n : ℕ) :
    rationalHomologyMap (𝟙 X) n = LinearMap.id := by
  unfold rationalHomologyMap
  exact congrArg ModuleCat.Hom.hom (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).map_id X)

def rationalHomologyEquivOfHomotopy (ψ : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    rationalHomology X n ≃ₗ[ℚ] rationalHomology Y n :=
  LinearEquiv.ofLinearMap (rationalHomologyMap (TopCat.ofHom ψ.toFun) n)
    (rationalHomologyMap (TopCat.ofHom ψ.invFun) n)
    (by
      obtain ⟨H⟩ := ψ.right_inv
      have h : rationalHomologyMap (TopCat.ofHom ψ.invFun ≫ TopCat.ofHom ψ.toFun) n =
        rationalHomologyMap (𝟙 Y) n := rationalHomologyMap_homotopy H n
      rw [rationalHomologyMap_comp,rationalHomologyMap_id] at h
      exact h)
    (by
      obtain ⟨H⟩ := ψ.left_inv
      have h : rationalHomologyMap (TopCat.ofHom ψ.toFun ≫ TopCat.ofHom ψ.invFun) n =
        rationalHomologyMap (𝟙 X) n := rationalHomologyMap_homotopy H n
      rw [rationalHomologyMap_comp,rationalHomologyMap_id] at h
      exact h)

def rationalCohomologyEquivOfHomotopy (ψ : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    rationalCohomology Y n ≃ₗ[ℚ] rationalCohomology X n :=
  (rationalHomologyEquivOfHomotopy ψ n).dualMap

@[simp] lemma rationalCohomologyEquivOfHomotopy_apply (ψ : ContinuousMap.HomotopyEquiv X Y) (n : ℕ)
    (a : rationalCohomology Y n) : rationalCohomologyEquivOfHomotopy ψ n a =
      rationalCohomologyMap (TopCat.ofHom ψ.toFun) n a := rfl

end Novikov
