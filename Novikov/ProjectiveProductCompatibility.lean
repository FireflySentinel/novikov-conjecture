module

public import Novikov.ProjectiveProduct
public import Novikov.Assembly

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped TensorProduct

namespace Novikov.ProjectiveLFunctor

universe u

variable {R S : Type u} [Ring R] [StarRing R] [Ring S] [StarRing S]
    (f : R →+* S) (h : ∀ r : R, f (star r)=star (f r))

include h in
private theorem ringFunctor_adjoint_compatible {X Y : SingleObj R} (g : X ⟶ Y) :
    (ringFunctor f).map ((singleObjAdjointData R).adj _ _ g) =
      (singleObjAdjointData S).adj _ _ ((ringFunctor f).map g) := h g

private theorem entrywise_pairing {P Q : Karoubi (RingFree R)}
    (b : (ringAdjoint R).projectiveDualObj P ⟶ Q) :
    mapProjectivePairing (entrywiseAdjointMap (ringHomAsStar f h)).duality b =
      Novikov.mapProjectivePairing (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringFunctor_adjoint_compatible f h) b := by
  apply Karoubi.hom_ext
  rw [Novikov.mapProjectivePairing_f]
  change (((entrywiseAdjointMap (ringHomAsStar f h)).projectiveDualIso _).inv ≫
    (entrywiseAdjointMap (ringHomAsStar f h)).projectiveFunctor.map b).f=_
  rw [AdjointMap.projectiveDualIso_pairing_f]
  rfl

theorem ringLMap_of_unital (n : ℤ) : ringLMap (ringHomAsStar f h) n=projectiveRingLMap f h n := by
  apply (ringAdjoint R).symmetricLClass_hom_ext
  intro p
  change projectiveSymmetricLMap (entrywiseAdjointMap (ringHomAsStar f h)).duality n
    ((ringAdjoint R).symmetricLClass p)=
      Novikov.projectiveSymmetricLMap (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringFunctor_adjoint_compatible f h) n ((ringAdjoint R).symmetricLClass p)
  rw [projectiveSymmetricLMap_class, Novikov.projectiveSymmetricLMap_class]
  apply (ringAdjoint S).symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.refl _,?_⟩
  change (ringAdjoint S).structureHomotopic
    ((ringAdjoint S).pushSymmetricStructure (𝟙 _) (mapSymmetricStructure
      (entrywiseAdjointMap (ringHomAsStar f h)).duality p.structureData))
    (Novikov.mapSymmetricStructure (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
      (ringFunctor_adjoint_compatible f h) p.structureData)
  rw [pushSymmetricStructure_id]
  have he : mapSymmetricStructure (entrywiseAdjointMap (ringHomAsStar f h)).duality p.structureData =
      Novikov.mapSymmetricStructure (ringFunctor f) (singleObjAdjointData R) (singleObjAdjointData S)
        (ringFunctor_adjoint_compatible f h) p.structureData := by
    apply symmetricStructure_eq
    · funext t
      exact entrywise_pairing f h (p.structureData.leading t)
    · funext k t
      exact entrywise_pairing f h (p.structureData.higher k t)
  rw [he]
  exact (ringAdjoint S).structureHomotopic_refl _

theorem rationalRingLMap_of_unital (n : ℤ) :
    rationalRingLMap (ringHomAsStar f h) n=rationalProjectiveRingLMap f h n := by
  apply TensorProduct.ext'
  intro a x
  change a ⊗ₜ[ℤ] ringLMap (ringHomAsStar f h) n x=a ⊗ₜ[ℤ] projectiveRingLMap f h n x
  rw [ringLMap_of_unital]

variable (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

theorem rationalRingLMap_augmentation (n : ℤ) :
    rationalRingLMap (augmentation A) n=projectiveAugmentationMap A n := by
  exact rationalRingLMap_of_unital (Unitization.fstHom ℂ A).toRingHom Unitization.fst_star n

def reducedProjectiveRationalUnitalEquiv (n : ℤ) :
    ReducedProjectiveRationalL A n ≃ₗ[ℤ] rationalProjectiveRingL A n :=
  (LinearEquiv.ofEq (ReducedProjectiveRationalL A n) (LinearMap.ker (rationalRingLMap (augmentation A) n))
    (congrArg LinearMap.ker (rationalRingLMap_augmentation A n).symm)).trans (rationalProjectiveUnitizationEquiv n)

theorem reducedProjectiveRationalUnitalEquiv_symm_val (n : ℤ) (x : rationalProjectiveRingL A n) :
    ((reducedProjectiveRationalUnitalEquiv A n).symm x).val = rationalRingLMap unitizationInclusion n x :=
  rationalProjectiveUnitizationEquiv_symm_val n x

set_option backward.isDefEq.respectTransparency false in
theorem reducedProjectiveRationalUnitalEquiv_symm_natural {B : Type}
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (g : A →⋆ₙₐ[ℂ] B)
    (n : ℤ) (x : rationalProjectiveRingL A n) :
    reducedProjectiveRationalLMap g n ((reducedProjectiveRationalUnitalEquiv A n).symm x) =
      (reducedProjectiveRationalUnitalEquiv B n).symm (rationalRingLMap (NonUnitalStarRingHom.ofClass g) n x) := by
  let g' : A →⋆ₙ+* B := NonUnitalStarRingHom.ofClass g
  let unitized := (Unitization.starMap g).toRingHom
  let unitizedStar : ∀ r, unitized (star r)=star (unitized r) := map_star (Unitization.starMap g)
  let G := ringHomAsStar unitized unitizedStar
  let iA := unitizationInclusion (A:=A)
  let iB := unitizationInclusion (A:=B)
  let y : rationalProjectiveRingL B n := rationalRingLMap g' n x
  have hcomp : G.comp iA=iB.comp g' := by
    apply NonUnitalStarRingHom.ext
    intro a
    exact Unitization.starMap_inr g a
  have hmap : (rationalRingLMap G n).comp (rationalRingLMap iA n)=
      (rationalRingLMap iB n).comp (rationalRingLMap g' n) := by
    rw [← rationalRingLMap_comp, ← rationalRingLMap_comp, hcomp]
  apply Subtype.ext
  change rationalProjectiveRingLMap unitized unitizedStar n
    ((reducedProjectiveRationalUnitalEquiv A n).symm x).val=
      ((reducedProjectiveRationalUnitalEquiv B n).symm y).val
  calc
    _ = rationalProjectiveRingLMap unitized unitizedStar n (rationalRingLMap iA n x) :=
      congrArg (rationalProjectiveRingLMap unitized unitizedStar n) (reducedProjectiveRationalUnitalEquiv_symm_val A n x)
    _ = (rationalRingLMap G n (rationalRingLMap iA n x) : rationalProjectiveRingL (Unitization ℂ B) n) :=
      (DFunLike.congr_fun (rationalRingLMap_of_unital unitized unitizedStar n) _).symm
    _ = (rationalRingLMap iB n y : rationalProjectiveRingL (Unitization ℂ B) n) := DFunLike.congr_fun hmap x
    _ = _ := (reducedProjectiveRationalUnitalEquiv_symm_val B n y).symm

end Novikov.ProjectiveLFunctor
