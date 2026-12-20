module

public import Novikov.MatrixCoordinateDual
public import Novikov.MatrixProjectiveRealization

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open scoped Classical Matrix

namespace Novikov

variable (R : Type) [Ring R] [StarRing R]

theorem matrixConjugateTranspose_comp {X Y Z : Mat_ (SingleObj R)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    matrixConjugateTranspose (f ≫ g)=matrixConjugateTranspose g ≫ matrixConjugateTranspose f := by
  apply Mat_.hom_ext
  intro k i
  change star (∑ j : Y.ι, g j k * f i j)=∑ j : Y.ι, star (f i j)*star (g j k)
  simp only [star_sum,star_mul]

def matrixDualProjective (P : Karoubi (Mat_ (SingleObj R))) : Karoubi (Mat_ (SingleObj R)) where
  X := P.X
  p := matrixConjugateTranspose P.p
  idem := by rw [←matrixConjugateTranspose_comp,P.idem]

def matrixDualMorphism {P Q : Karoubi (Mat_ (SingleObj R))} (f : P ⟶ Q) :
    matrixDualProjective R Q ⟶ matrixDualProjective R P where
  f := matrixConjugateTranspose f.f
  comm := by
    change matrixConjugateTranspose Q.p ≫ matrixConjugateTranspose f.f ≫ matrixConjugateTranspose P.p =
      matrixConjugateTranspose f.f
    rw [←matrixConjugateTranspose_comp,←matrixConjugateTranspose_comp,Category.assoc,f.comm]

theorem matrixProjectiveVector_fixed (P : Karoubi (Mat_ (SingleObj R))) (x : matrixProjectiveModule R P) :
    (matrixLeftModuleFunctor R).map P.p x.val=x.val := by
  have hh := ConcreteCategory.congr_hom (moduleKaroubiInclusion_projection (matrixLeftModuleFunctor R) P) x
  exact congrArg Subtype.val hh

theorem matrixProjectiveMap_val {P Q : Karoubi (Mat_ (SingleObj R))} (f : P ⟶ Q)
    (x : matrixProjectiveModule R P) :
    ((matrixProjectiveModuleFunctor R).map f x).val=(matrixLeftModuleFunctor R).map f.f x.val := by
  have h : (matrixLeftModuleFunctor R).map f.f ≫ (matrixLeftModuleFunctor R).map Q.p =
      (matrixLeftModuleFunctor R).map f.f := by
    rw [← (matrixLeftModuleFunctor R).map_comp,Karoubi.comp_p]
  exact ConcreteCategory.congr_hom h x.val

def matrixProjectiveFunctional (P : Karoubi (Mat_ (SingleObj R)))
    (x : matrixProjectiveModule R (matrixDualProjective R P)) :
    matrixProjectiveModule R P →ₗ[R] R :=
  (matrixCoordinateFunctional (I:=P.X.ι) x.val).comp (matrixProjectiveInclusion R P).hom

set_option backward.isDefEq.respectTransparency false in
theorem matrixProjectiveFunctional_extension (P : Karoubi (Mat_ (SingleObj R)))
    (x : matrixProjectiveModule R (matrixDualProjective R P)) :
    (matrixProjectiveFunctional R P x).comp (matrixProjectiveProjection R P).hom =
      matrixCoordinateFunctional (I:=P.X.ι) x.val := by
  apply LinearMap.ext
  intro y
  change matrixCoordinateFunctional x.val ((matrixLeftModuleFunctor R).map P.p y) =
    matrixCoordinateFunctional x.val y
  have h := matrixProjectiveVector_fixed R (matrixDualProjective R P) x
  change (matrixLeftModuleFunctor R).map (matrixConjugateTranspose P.p) x.val=x.val at h
  calc
    _ = matrixCoordinateFunctional ((matrixLeftModuleFunctor R).map (matrixConjugateTranspose P.p) x.val) y :=
      (matrixCoordinateFunctional_adjoint P.p x.val y).symm
    _ = _ := congrArg (fun z : P.X.ι → R=>matrixCoordinateFunctional z y) h

set_option backward.isDefEq.respectTransparency false in
theorem matrixProjectiveFunctional_injective (P : Karoubi (Mat_ (SingleObj R))) :
    Function.Injective (matrixProjectiveFunctional R P) := by
  intro x y h
  apply Subtype.ext
  apply matrixCoordinateFunctional_injective
  rw [←matrixProjectiveFunctional_extension R P x,←matrixProjectiveFunctional_extension R P y,h]

theorem matrixProjectiveFunctional_surjective (P : Karoubi (Mat_ (SingleObj R))) :
    Function.Surjective (matrixProjectiveFunctional R P) := by
  intro φ
  let ψ := φ.comp (matrixProjectiveProjection R P).hom
  let x := matrixCoordinateDualVector ψ
  have hx : matrixCoordinateFunctional x=ψ := matrixCoordinateFunctional_dualVector ψ
  have hfix : (matrixLeftModuleFunctor R).map (matrixConjugateTranspose P.p) x=x := by
    apply matrixCoordinateFunctional_injective
    apply LinearMap.ext
    intro y
    rw [matrixCoordinateFunctional_adjoint,hx]
    change φ ((matrixProjectiveProjection R P) ((matrixLeftModuleFunctor R).map P.p y)) =
      φ ((matrixProjectiveProjection R P) y)
    congr 1
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (moduleKaroubiIdempotent_sq (matrixLeftModuleFunctor R) P) y
  let x' : matrixProjectiveModule R (matrixDualProjective R P) := ⟨x,⟨x,hfix⟩⟩
  refine ⟨x',?_⟩
  apply LinearMap.ext
  intro y
  change matrixCoordinateFunctional x y.val=φ y
  rw [hx]
  change φ (matrixProjectiveProjection R P (matrixProjectiveInclusion R P y))=φ y
  exact congrArg φ (ConcreteCategory.congr_hom (moduleKaroubiInclusion_projection (matrixLeftModuleFunctor R) P) y)

theorem matrixProjectiveFunctional_adjoint {P Q : Karoubi (Mat_ (SingleObj R))}
    (f : P ⟶ Q) (x : matrixProjectiveModule R (matrixDualProjective R Q))
    (y : matrixProjectiveModule R P) :
    matrixProjectiveFunctional R P ((matrixProjectiveModuleFunctor R).map (matrixDualMorphism R f) x) y =
      matrixProjectiveFunctional R Q x ((matrixProjectiveModuleFunctor R).map f y) := by
  change matrixCoordinateFunctional ((matrixProjectiveModuleFunctor R).map (matrixDualMorphism R f) x).val y.val =
    matrixCoordinateFunctional x.val ((matrixProjectiveModuleFunctor R).map f y).val
  rw [matrixProjectiveMap_val,matrixProjectiveMap_val]
  exact matrixCoordinateFunctional_adjoint f.f x.val y.val

theorem matrixProjectiveFunctional_add (P : Karoubi (Mat_ (SingleObj R)))
    (x y : matrixProjectiveModule R (matrixDualProjective R P)) :
    matrixProjectiveFunctional R P (x+y)=matrixProjectiveFunctional R P x+matrixProjectiveFunctional R P y := by
  apply LinearMap.ext
  intro z
  change matrixCoordinateFunctional (x.val+y.val) z.val =
    matrixCoordinateFunctional x.val z.val+matrixCoordinateFunctional y.val z.val
  rw [matrixCoordinateFunctional_add]
  rfl

theorem matrixProjectiveFunctional_smul (P : Karoubi (Mat_ (SingleObj R)))
    (r : R) (x : matrixProjectiveModule R (matrixDualProjective R P))
    (y : matrixProjectiveModule R P) :
    matrixProjectiveFunctional R P (r • x) y=matrixProjectiveFunctional R P x y*star r :=
  matrixCoordinateFunctional_star_smul r x.val y.val

end Novikov
