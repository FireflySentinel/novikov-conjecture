module

public import Novikov.RepModuleFunctional
public import Novikov.MatrixProjectiveDual

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Representation
open scoped Classical

namespace Novikov

variable {G : Type} [Group G]

def matrixRepDualFunctional (P : Karoubi (CoverMatrixCategory G))
    (x : (matrixCoverRepFunctor (G:=G)).obj (matrixDualProjective (coverGroupRing G) P)) :
    (matrixCoverRepFunctor (G:=G)).obj P ⟶ Rep.leftRegular ℚ G :=
  moduleFunctionalToRep _ (matrixProjectiveFunctional (coverGroupRing G) P x)

@[simp] theorem matrixRepDualFunctional_apply (P : Karoubi (CoverMatrixCategory G))
    (x : (matrixCoverRepFunctor (G:=G)).obj (matrixDualProjective (coverGroupRing G) P))
    (y : (matrixCoverRepFunctor (G:=G)).obj P) :
    (matrixRepDualFunctional P x).hom y=matrixProjectiveFunctional (coverGroupRing G) P x y := rfl

theorem matrixRepDualFunctional_rat_smul (P : Karoubi (CoverMatrixCategory G)) (r : ℚ)
    (x : (matrixCoverRepFunctor (G:=G)).obj (matrixDualProjective (coverGroupRing G) P)) :
    matrixRepDualFunctional P (r • x)=r • matrixRepDualFunctional P x := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  let x' : matrixProjectiveModule (coverGroupRing G) (matrixDualProjective (coverGroupRing G) P) := x
  let y' : matrixProjectiveModule (coverGroupRing G) P := y
  change matrixProjectiveFunctional (coverGroupRing G) P ((algebraMap ℚ (coverGroupRing G) r) • x') y' =
    r • matrixProjectiveFunctional (coverGroupRing G) P x' y'
  rw [matrixProjectiveFunctional_smul]
  have h : star (algebraMap ℚ (coverGroupRing G) r)=algebraMap ℚ (coverGroupRing G) r := by
    rw [Algebra.algebraMap_eq_smul_one,rationalGroupRing_star_smul,star_one]
  rw [h]
  exact ((Algebra.commutes r _).symm).trans (Algebra.smul_def r _).symm

theorem matrixRepDualFunctional_add (P : Karoubi (CoverMatrixCategory G))
    (x y : (matrixCoverRepFunctor (G:=G)).obj (matrixDualProjective (coverGroupRing G) P)) :
    matrixRepDualFunctional P (x+y)=matrixRepDualFunctional P x+matrixRepDualFunctional P y := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  change matrixProjectiveFunctional (coverGroupRing G) P (x+y) z =
    matrixProjectiveFunctional (coverGroupRing G) P x z + matrixProjectiveFunctional (coverGroupRing G) P y z
  exact LinearMap.congr_fun (matrixProjectiveFunctional_add (coverGroupRing G) P x y) z

def matrixRepDualLinearEquiv (P : Karoubi (CoverMatrixCategory G)) :
    ((matrixCoverRepFunctor (G:=G)).obj (matrixDualProjective (coverGroupRing G) P)) ≃ₗ[ℚ]
      ((matrixCoverRepFunctor (G:=G)).obj P ⟶ Rep.leftRegular ℚ G) :=
  LinearEquiv.ofBijective
    { toFun := matrixRepDualFunctional P
      map_add' := matrixRepDualFunctional_add P
      map_smul' := matrixRepDualFunctional_rat_smul P } (by
        constructor
        · intro x y h
          exact matrixProjectiveFunctional_injective (coverGroupRing G) P
            (moduleFunctionalToRep_injective _ h)
        · intro φ
          obtain ⟨ψ,rfl⟩ := moduleFunctionalToRep_surjective _ φ
          obtain ⟨x,hx⟩ := matrixProjectiveFunctional_surjective (coverGroupRing G) P ψ
          exact ⟨x,congrArg (moduleFunctionalToRep _) hx⟩)

def matrixRepDualIso (P : Karoubi (CoverMatrixCategory G)) :
    (matrixCoverRepFunctor (G:=G)).obj (matrixDualProjective (coverGroupRing G) P) ≅
      repGroupDual ((matrixCoverRepFunctor (G:=G)).obj P) := by
  let U := (matrixCoverRepFunctor (G:=G)).obj (matrixDualProjective (coverGroupRing G) P)
  let V := repGroupDual ((matrixCoverRepFunctor (G:=G)).obj P)
  let e : Representation.Equiv U.ρ V.ρ :=
    { __ := matrixRepDualLinearEquiv P
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        apply Rep.hom_ext
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro y
        change matrixProjectiveFunctional (coverGroupRing G) P (U.ρ g x) y =
          matrixProjectiveFunctional (coverGroupRing G) P x y * MonoidAlgebra.single g⁻¹ 1
        dsimp only [U,matrixCoverRepFunctor,CategoryTheory.Functor.comp_obj]
        rw [coverModuleInverse_action]
        let x' : matrixProjectiveModule (coverGroupRing G) (matrixDualProjective (coverGroupRing G) P) := x
        let y' : matrixProjectiveModule (coverGroupRing G) P := y
        change matrixProjectiveFunctional (coverGroupRing G) P
          ((MonoidAlgebra.single g (1:ℚ) : coverGroupRing G) • x') y' =
          matrixProjectiveFunctional (coverGroupRing G) P x' y' * MonoidAlgebra.single g⁻¹ 1
        rw [matrixProjectiveFunctional_smul,realCoefficientGroupStar_single] }
  refine ⟨ConcreteCategory.ofHom (C:=Rep ℚ G) (X:=U) (Y:=V) e.toIntertwiningMap,
    ConcreteCategory.ofHom (C:=Rep ℚ G) (X:=V) (Y:=U) e.symm.toIntertwiningMap,?_,?_⟩
  · apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  · apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x

@[simp] theorem matrixRepDualIso_apply (P : Karoubi (CoverMatrixCategory G))
    (x : (matrixCoverRepFunctor (G:=G)).obj (matrixDualProjective (coverGroupRing G) P))
    (y : (matrixCoverRepFunctor (G:=G)).obj P) :
    ((matrixRepDualIso P).hom.hom x).hom y=matrixProjectiveFunctional (coverGroupRing G) P x y := rfl

theorem matrixRepDualIso_natural {P Q : Karoubi (CoverMatrixCategory G)} (f : P ⟶ Q) :
    (matrixCoverRepFunctor (G:=G)).map (matrixDualMorphism (coverGroupRing G) f) ≫ (matrixRepDualIso P).hom =
      (matrixRepDualIso Q).hom ≫ repGroupDualMap ((matrixCoverRepFunctor (G:=G)).map f) := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  change matrixProjectiveFunctional (coverGroupRing G) P
      ((matrixProjectiveModuleFunctor (coverGroupRing G)).map (matrixDualMorphism (coverGroupRing G) f) x) y =
    matrixProjectiveFunctional (coverGroupRing G) Q x ((matrixProjectiveModuleFunctor (coverGroupRing G)).map f y)
  exact matrixProjectiveFunctional_adjoint (coverGroupRing G) f x y

end Novikov
