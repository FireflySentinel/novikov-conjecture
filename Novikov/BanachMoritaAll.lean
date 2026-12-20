module

public import Novikov.BanachAllHomotopy
public import Novikov.ProjectiveMatrixMorita
public import Novikov.ProjectiveProductCompatibility
public import Novikov.ReducedMoritaAlgebra

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix TensorProduct

namespace Novikov.Banach

open ProjectiveLFunctor ProjectiveMatrixMorita

section Unital

variable {R S : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]

theorem rationalRingLMap_product_split (n : ℤ) (x : rationalProjectiveRingL (R×S) n) :
    rationalRingLMap (LTheory.intoFirstStar R S) n (rationalRingLMap (LTheory.firstStar R S) n x)+
      rationalRingLMap (LTheory.intoSecondStar R S) n (rationalRingLMap (LTheory.secondStar R S) n x)=x := by
  have h : (rationalRingLMap (LTheory.intoFirstStar R S) n).comp (rationalRingLMap (LTheory.firstStar R S) n)+
      (rationalRingLMap (LTheory.intoSecondStar R S) n).comp (rationalRingLMap (LTheory.secondStar R S) n)=LinearMap.id := by
    apply TensorProduct.ext'
    intro q y
    change q ⊗ₜ[ℤ] (ringLMap (LTheory.intoFirstStar R S) n (ringLMap (LTheory.firstStar R S) n y))+
      q ⊗ₜ[ℤ] (ringLMap (LTheory.intoSecondStar R S) n (ringLMap (LTheory.secondStar R S) n y))=q ⊗ₜ[ℤ] y
    rw [← TensorProduct.tmul_add]
    exact congrArg (fun z => q ⊗ₜ[ℤ] z) (DFunLike.congr_fun (ProjectiveLFunctor.ringLMap_product_split (R:=R) (S:=S) n) y)
  exact DFunLike.congr_fun h x

variable {d : Type} [Fintype d] [DecidableEq d]

theorem rationalProjectiveMatrixCornerEquiv_map (k : d) (n : ℤ) :
    (rationalProjectiveMatrixCornerEquiv (R:=R) k n).toLinearMap=rationalRingLMap (cornerHom (R:=R) k) n := rfl

end Unital

variable {A : Type} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  {d : Type} [Fintype d] [DecidableEq d]

theorem reducedProjectiveRationalL_augmentation (n : ℤ) (x : ReducedProjectiveRationalL A n) :
    rationalRingLMap (augmentation A) n x.val=0 := by
  exact (DFunLike.congr_fun (rationalRingLMap_of_unital (Unitization.fstHom ℂ A).toRingHom (fun z => Unitization.fst_star z) n) x.val).trans x.property

theorem reducedProjectiveRationalLMap_val {B : Type} [NonUnitalRing B] [StarRing B] [Module ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    (f : A →⋆ₙₐ[ℂ] B) (n : ℤ) (x : ReducedProjectiveRationalL A n) :
    (reducedProjectiveRationalLMap f n x).val=rationalRingLMap (unitizationStarMap f) n x.val := by
  change rationalProjectiveRingLMap (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f)) n x.val=_
  exact (DFunLike.congr_fun (rationalRingLMap_of_unital (Unitization.starMap f).toRingHom (map_star (Unitization.starMap f)) n) x.val).symm

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectiveCornerScalarMap_reduced (k : d) (n : ℤ) (x : ReducedProjectiveRationalL A n) :
    rationalRingLMap (cornerScalarMap k) n x.val=rationalRingLMap (cornerHom (R:=Unitization ℂ A) k) n x.val := by
  rw [cornerScalarMap_factor,rationalRingLMap_comp,LinearMap.comp_apply]
  let z := rationalRingLMap (scalarPairStar (A:=A)) n x.val
  have hf : rationalRingLMap (LTheory.firstStar (Unitization ℂ A) ℂ) n z=x.val := by
    dsimp only [z]
    rw [← LinearMap.comp_apply,← rationalRingLMap_comp,scalarPair_first,rationalRingLMap_id,LinearMap.id_apply]
  have hs : rationalRingLMap (LTheory.secondStar (Unitization ℂ A) ℂ) n z=0 := by
    dsimp only [z]
    rw [← LinearMap.comp_apply,← rationalRingLMap_comp,scalarPair_second]
    exact reducedProjectiveRationalL_augmentation n x
  have h := rationalRingLMap_product_split (R:=Unitization ℂ A) (S:=ℂ) n z
  rw [hf,hs,map_zero,add_zero] at h
  change rationalRingLMap (blockScalarStar k) n z=_
  rw [← h,← LinearMap.comp_apply,← rationalRingLMap_comp,blockScalar_first]

set_option backward.isDefEq.respectTransparency false in
theorem rationalProjectiveMatrixUnitizationLift_reduced (n : ℤ) (x : ReducedProjectiveRationalL (Matrix d d A) n) :
    rationalRingLMap (augmentationMatrix (A:=A) (d:=d)) n
      (rationalRingLMap (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A:=A))) n x.val)=0 := by
  rw [← LinearMap.comp_apply,← rationalRingLMap_comp,augmentationMatrix_lift,rationalRingLMap_comp,LinearMap.comp_apply,
    reducedProjectiveRationalL_augmentation,map_zero]

set_option backward.isDefEq.respectTransparency false in
def reducedProjectiveMoritaInverse (k : d) (n : ℤ) : ReducedProjectiveRationalL (Matrix d d A) n →ₗ[ℤ] ReducedProjectiveRationalL A n where
  toFun x := ⟨(rationalProjectiveMatrixCornerEquiv (R:=Unitization ℂ A) k n).symm
    (rationalRingLMap (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A:=A))) n x.val),by
      let e := rationalProjectiveMatrixCornerEquiv (R:=Unitization ℂ A) k n
      let e' := rationalProjectiveMatrixCornerEquiv (R:=ℂ) k n
      let t := rationalRingLMap (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A:=A))) n x.val
      change rationalProjectiveRingLMap (Unitization.fstHom ℂ A).toRingHom Unitization.fst_star n (e.symm t)=0
      rw [← rationalRingLMap_of_unital (Unitization.fstHom ℂ A).toRingHom Unitization.fst_star n]
      apply e'.injective
      rw [map_zero]
      change rationalRingLMap (cornerHom (R:=ℂ) k) n (rationalRingLMap (augmentation A) n (e.symm t))=0
      rw [← LinearMap.comp_apply,← rationalRingLMap_comp,← augmentationMatrix_corner,rationalRingLMap_comp,LinearMap.comp_apply]
      change rationalRingLMap (augmentationMatrix (A:=A)) n (e (e.symm t))=0
      rw [e.apply_symm_apply]
      exact rationalProjectiveMatrixUnitizationLift_reduced n x⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' r x := Subtype.ext (by
    let e := rationalProjectiveMatrixCornerEquiv (R:=Unitization ℂ A) k n
    let j := rationalRingLMap (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A:=A) (d:=d))) n
    change e.symm (j (r • x.val))=r • e.symm (j x.val)
    rw [map_smul,map_smul])

set_option backward.isDefEq.respectTransparency false in
theorem reducedProjectiveMoritaInverse_left (k : d) (n : ℤ) (x : ReducedProjectiveRationalL A n) :
    reducedProjectiveMoritaInverse k n (reducedProjectiveRationalLMap (nonUnitalCorner k) n x)=x := by
  apply Subtype.ext
  change (rationalProjectiveMatrixCornerEquiv (R:=Unitization ℂ A) k n).symm
    (rationalRingLMap (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A:=A))) n
      ((reducedProjectiveRationalLMap (nonUnitalCorner k) n x).val))=x.val
  rw [reducedProjectiveRationalLMap_val,← LinearMap.comp_apply,← rationalRingLMap_comp]
  change (rationalProjectiveMatrixCornerEquiv (R:=Unitization ℂ A) k n).symm (rationalRingLMap (cornerScalarMap k) n x.val)=x.val
  rw [rationalProjectiveCornerScalarMap_reduced]
  exact (rationalProjectiveMatrixCornerEquiv (R:=Unitization ℂ A) k n).symm_apply_apply x.val

set_option backward.isDefEq.respectTransparency false in
theorem reducedProjectiveMoritaInverse_right_of_corner_eq (k : d) (n : ℤ)
    (hc : reducedProjectiveRationalLMap (nonUnitalCorner (A:=Matrix d d A) k) n=
      reducedProjectiveRationalLMap (matrixStarAlgMap (d:=d) (nonUnitalCorner (A:=A) k)) n)
    (x : ReducedProjectiveRationalL (Matrix d d A) n) :
    reducedProjectiveRationalLMap (nonUnitalCorner (A:=A) k) n (reducedProjectiveMoritaInverse k n x)=x := by
  let e := rationalProjectiveMatrixCornerEquiv (R:=Unitization ℂ A) k n
  let e' := rationalProjectiveMatrixCornerEquiv (R:=Unitization ℂ (Matrix d d A)) k n
  let F := rationalRingLMap (unitizationStarMap (nonUnitalCorner (A:=A) k)) n
  let J := rationalRingLMap (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A:=A) (d:=d))) n
  let U := rationalRingLMap (matrixUnitizedCorner (A:=A) k) n
  let V := rationalRingLMap (outerCornerScalarMap (A:=A) k) n
  have h₁ : e'.toLinearMap.comp F=U.comp e.toLinearMap := by
    simp only [e,e',rationalProjectiveMatrixCornerEquiv_map,F,U]
    rw [← rationalRingLMap_comp,← rationalRingLMap_comp,matrixUnitizedCorner_corner]
  have hC := congrArg Subtype.val (DFunLike.congr_fun hc x)
  rw [reducedProjectiveRationalLMap_val,reducedProjectiveRationalLMap_val] at hC
  have h₂ : U (J x.val)=V x.val := by
    dsimp only [U,J,V]
    rw [← LinearMap.comp_apply,← rationalRingLMap_comp,innerCornerScalarMap_factor,rationalRingLMap_comp,LinearMap.comp_apply,← hC,
      ← LinearMap.comp_apply,← rationalRingLMap_comp]
    rfl
  have hx : V x.val=e' x.val := rationalProjectiveCornerScalarMap_reduced k n x
  apply Subtype.ext
  rw [reducedProjectiveRationalLMap_val]
  change F (e.symm (J x.val))=x.val
  apply e'.injective
  calc
    _ = (e'.toLinearMap.comp F) (e.symm (J x.val)) := rfl
    _ = U (e (e.symm (J x.val))) := by rw [h₁,LinearMap.comp_apply,LinearEquiv.coe_coe]
    _ = U (J x.val) := by rw [e.apply_symm_apply]
    _ = V x.val := h₂
    _ = _ := hx

section Normed

variable {D : Type} [NonUnitalNormedRing D] [NormedSpace ℂ D] [CompleteSpace D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

set_option backward.isDefEq.respectTransparency false in
theorem reducedProjectiveCornerMaps_eq (k : d) (n : ℤ) :
    reducedProjectiveRationalLMap (nonUnitalCorner (A:=Matrix d d D) k) n=
      reducedProjectiveRationalLMap (matrixStarAlgMap (d:=d) (nonUnitalCorner (A:=D) k)) n := by
  let : NonUnitalNormedRing (Matrix d d D) := Matrix.linftyOpNonUnitalNormedRing
  let : NormedSpace ℂ (Matrix d d D) := Matrix.linftyOpNormedSpace
  let : CompleteSpace (Matrix d d D) := Matrix.instCompleteSpace _ _ _
  let : ContinuousStar (Matrix d d D) := ⟨continuous_id.matrix_conjTranspose⟩
  let : NonUnitalNormedRing (Matrix d d (Matrix d d D)) := Matrix.linftyOpNonUnitalNormedRing
  let : NormedSpace ℂ (Matrix d d (Matrix d d D)) := Matrix.linftyOpNormedSpace
  let : CompleteSpace (Matrix d d (Matrix d d D)) := Matrix.instCompleteSpace _ _ _
  let : ContinuousStar (Matrix d d (Matrix d d D)) := ⟨continuous_id.matrix_conjTranspose⟩
  have h := reducedProjectiveRationalLMap_homotopy (A:=Matrix d d D)
    (B:=Matrix d d (Matrix d d D)) (X:=ℝ) (rotatingCorner (D:=D) k)
    (continuous_rotatingCorner k) 0 (Real.pi/2) n
  rw [rotatingCorner_zero,rotatingCorner_half_pi] at h
  exact h

def reducedProjectiveRationalMatrixCornerEquiv (k : d) (n : ℤ) : ReducedProjectiveRationalL D n ≃ₗ[ℤ] ReducedProjectiveRationalL (Matrix d d D) n where
  toFun := reducedProjectiveRationalLMap (nonUnitalCorner (A:=D) k) n
  invFun := reducedProjectiveMoritaInverse (A:=D) k n
  left_inv := reducedProjectiveMoritaInverse_left k n
  right_inv := reducedProjectiveMoritaInverse_right_of_corner_eq k n (reducedProjectiveCornerMaps_eq (D:=D) k n)
  map_add' := map_add (reducedProjectiveRationalLMap (nonUnitalCorner (A:=D) k) n)
  map_smul' := map_smul (reducedProjectiveRationalLMap (nonUnitalCorner (A:=D) k) n)

theorem reducedProjectiveRationalMatrixCornerEquiv_apply (k : d) (n : ℤ) (x : ReducedProjectiveRationalL D n) :
    reducedProjectiveRationalMatrixCornerEquiv k n x=reducedProjectiveRationalLMap (nonUnitalCorner (A:=D) k) n x := rfl

end Normed

end Novikov.Banach
