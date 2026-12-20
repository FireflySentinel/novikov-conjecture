module

public import Novikov.CupGradedCommutative
public import Novikov.CoefficientSignature
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical Matrix

namespace Novikov

universe u v w

variable {V W : Type u} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
variable {ι : Type v} {κ : Type w} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open LinearMap

def hermitianDataOfBilinForm (B : LinearMap.BilinForm ℚ V) (b : Module.Basis ι ℚ V) (hB : B.Nondegenerate) (hS : B.IsSymm) : HermitianFormData ℚ ι where
  projection := 1
  gram := LinearMap.BilinForm.toMatrix b B
  inverse := (LinearMap.BilinForm.toMatrix b B)⁻¹
  projection_sq := by simp
  gram_corner := by simp
  gram_selfAdjoint := by
    ext i j
    rw [Matrix.conjTranspose_apply,star_trivial,LinearMap.BilinForm.toMatrix_apply,LinearMap.BilinForm.toMatrix_apply,hS.eq]
  inverse_corner := by simp
  inverse_gram := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hB.toMatrix b).det_ne_zero)
  gram_inverse := by rw [Matrix.conjTranspose_one]; exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hB.toMatrix b).det_ne_zero)

set_option backward.isDefEq.respectTransparency false in
def hermitianDataOfBilinForm_isometry (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W) (b : Module.Basis ι ℚ V) (c : Module.Basis κ ℚ W)
    (hB : B.Nondegenerate) (hC : C.Nondegenerate) (hBS : B.IsSymm) (hCS : C.IsSymm)
    (e : V ≃ₗ[ℚ] W) (he : ∀ x y, C (e x) (e y) = B x y) :
    HermitianFormData.Isometry (hermitianDataOfBilinForm B b hB hBS) (hermitianDataOfBilinForm C c hC hCS) where
  forward := LinearMap.toMatrix b c e.toLinearMap
  backward := LinearMap.toMatrix c b e.symm.toLinearMap
  forward_corner := by change (1 : Matrix κ κ ℚ) * _ * (1 : Matrix ι ι ℚ) = _; rw [Matrix.one_mul,Matrix.mul_one]
  backward_corner := by change (1 : Matrix ι ι ℚ) * _ * (1 : Matrix κ κ ℚ) = _; rw [Matrix.one_mul,Matrix.mul_one]
  backward_forward := by
    change LinearMap.toMatrix c b e.symm.toLinearMap * LinearMap.toMatrix b c e.toLinearMap = 1
    rw [←LinearMap.toMatrix_comp b c b,LinearEquiv.symm_comp,LinearMap.toMatrix_id]
  forward_backward := by
    change LinearMap.toMatrix b c e.toLinearMap * LinearMap.toMatrix c b e.symm.toLinearMap = 1
    rw [←LinearMap.toMatrix_comp c b c,LinearEquiv.comp_symm,LinearMap.toMatrix_id]
  preserves_gram := by
    change (LinearMap.toMatrix b c e.toLinearMap)ᴴ * LinearMap.BilinForm.toMatrix c C * LinearMap.toMatrix b c e.toLinearMap = LinearMap.BilinForm.toMatrix b B
    have hstar : (LinearMap.toMatrix b c e.toLinearMap)ᴴ = (LinearMap.toMatrix b c e.toLinearMap)ᵀ := by ext i j; simp [Matrix.conjTranspose_apply,Matrix.transpose_apply,star_trivial]
    rw [hstar,←LinearMap.BilinForm.toMatrix_comp]
    congr 1
    ext x y
    exact he x y

set_option backward.isDefEq.respectTransparency false in
def intersectionHermitianData {k : ℕ} (M : ClosedOrientedManifold.{0} (4*k)) :
    HermitianFormData ℚ (Fin (Module.finrank ℚ (rationalCohomology M.space (2*k)))) := by
  let := M.rationalCohomology_finiteDimensional (2*k)
  exact hermitianDataOfBilinForm (rationalIntersectionForm M (2*k) (by omega)) (Module.finBasis ℚ _) (rationalIntersectionForm_nondegenerate M (2*k) (by omega)) (rationalIntersectionForm_symmetric M)

def intersectionWittClass {k : ℕ} (M : ClosedOrientedManifold.{0} (4*k)) : Witt ℚ := Witt.ofData (intersectionHermitianData M)

def ordinarySignature {k : ℕ} (M : ClosedOrientedManifold.{0} (4*k)) : ℤ :=
  complexWittSignature (Witt.map rationalComplexStarHom (intersectionWittClass M))

set_option backward.isDefEq.respectTransparency false in
theorem intersectionWittClass_homotopyEquiv {k : ℕ} (M M' : ClosedOrientedManifold.{0} (4*k))
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space) (hψ : OrientationPreserving M M' ψ) :
    intersectionWittClass M = intersectionWittClass M' := by
  let := M.rationalCohomology_finiteDimensional (2*k)
  let := M'.rationalCohomology_finiteDimensional (2*k)
  let e := rationalCohomologyEquivOfHomotopy ψ (2*k)
  apply Witt.ofData_isometry
  exact hermitianDataOfBilinForm_isometry (rationalIntersectionForm M (2*k) (by omega)) (rationalIntersectionForm M' (2*k) (by omega))
    (Module.finBasis ℚ _) (Module.finBasis ℚ _) (rationalIntersectionForm_nondegenerate M (2*k) (by omega)) (rationalIntersectionForm_nondegenerate M' (2*k) (by omega))
    (rationalIntersectionForm_symmetric M) (rationalIntersectionForm_symmetric M') e (rationalIntersectionForm_homotopyEquiv M M' (by omega) ψ hψ)

theorem ordinarySignature_homotopyEquiv {k : ℕ} (M M' : ClosedOrientedManifold.{0} (4*k))
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space) (hψ : OrientationPreserving M M' ψ) : ordinarySignature M = ordinarySignature M' :=
  congrArg (fun z => complexWittSignature (Witt.map rationalComplexStarHom z)) (intersectionWittClass_homotopyEquiv M M' ψ hψ)

end Novikov
