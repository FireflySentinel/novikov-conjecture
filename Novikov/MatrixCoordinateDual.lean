module

public import Novikov.MatrixModuleComparison
public import Mathlib.Algebra.Star.BigOperators

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Classical Matrix BigOperators

namespace Novikov

variable {R : Type} [Ring R] [StarRing R]
variable {I : Type} [Fintype I]

def matrixCoordinateFunctional (x : I → R) : (I → R) →ₗ[R] R where
  toFun y := ∑ i, y i * star (x i)
  map_add' a b := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' r y := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

theorem matrixCoordinateFunctional_single (x : I → R) (i : I) :
    matrixCoordinateFunctional x (Pi.single i 1)=star (x i) := by
  unfold matrixCoordinateFunctional
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

def matrixCoordinateDualVector (φ : (I → R) →ₗ[R] R) : I → R :=
  fun i=>star (φ (Pi.single i 1))

theorem matrixCoordinateFunctional_dualVector (φ : (I → R) →ₗ[R] R) :
    matrixCoordinateFunctional (matrixCoordinateDualVector φ)=φ := by
  apply (Pi.basisFun R I).ext
  intro i
  rw [Pi.basisFun_apply,matrixCoordinateFunctional_single]
  exact star_star _

theorem matrixCoordinateDualVector_functional (x : I → R) :
    matrixCoordinateDualVector (matrixCoordinateFunctional x)=x := by
  funext i
  simp [matrixCoordinateDualVector,matrixCoordinateFunctional_single]

theorem matrixCoordinateFunctional_injective :
    Function.Injective (matrixCoordinateFunctional (I:=I) (R:=R)) := by
  intro x y h
  rw [← matrixCoordinateDualVector_functional x,←matrixCoordinateDualVector_functional y,h]

def matrixConjugateTranspose {X Y : Mat_ (SingleObj R)} (f : X ⟶ Y) : Y ⟶ X :=
  fun j i=>star (f i j)

theorem matrixLeftModuleFunctor_apply {X Y : Mat_ (SingleObj R)} (f : X ⟶ Y)
    (x : X.ι → R) (j : Y.ι) :
    (matrixLeftModuleFunctor R).map f x j=∑ i, x i * star (f i j) := rfl

theorem matrixCoordinateFunctional_adjoint {X Y : Mat_ (SingleObj R)} (f : X ⟶ Y)
    (x : Y.ι → R) (y : X.ι → R) :
    matrixCoordinateFunctional ((matrixLeftModuleFunctor R).map (matrixConjugateTranspose f) x) y =
      matrixCoordinateFunctional x ((matrixLeftModuleFunctor R).map f y) := by
  change (∑ i : X.ι, y i * star (∑ j : Y.ι, x j * star (star (f i j)))) =
    ∑ j : Y.ι, (∑ i : X.ι, y i * star (f i j)) * star (x j)
  simp only [star_star,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem matrixCoordinateFunctional_add (x y : I → R) :
    matrixCoordinateFunctional (x+y)=matrixCoordinateFunctional x+matrixCoordinateFunctional y := by
  apply LinearMap.ext
  intro z
  change (∑ i, z i * star (x i+y i)) = (∑ i, z i*star (x i))+(∑ i, z i*star (y i))
  simp only [star_add,mul_add,Finset.sum_add_distrib]

theorem matrixCoordinateFunctional_star_smul (r : R) (x y : I → R) :
    matrixCoordinateFunctional (r • x) y=matrixCoordinateFunctional x y * star r := by
  change (∑ i, y i * star (r*x i)) = (∑ i, y i*star (x i))*star r
  simp only [star_mul,Finset.sum_mul,mul_assoc]

end Novikov
