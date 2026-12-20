module

public import Novikov.ReducedMorita
public import Novikov.LTheoryAlgebra

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix TensorProduct

namespace Novikov

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  {d : Type*} [Fintype d] [DecidableEq d]

def scalarPairStar : Unitization ℂ A →⋆ₙ+* Unitization ℂ A × ℂ where
  toFun x := (x,augmentation A x)
  map_zero' := by simp
  map_add' _ _ := by simp
  map_mul' _ _ := by simp
  map_star' x := Prod.ext rfl (map_star (augmentation A) x)

def blockScalarStar (k : d) : Unitization ℂ A × ℂ →⋆ₙ+* Matrix d d (Unitization ℂ A) where
  toFun x := diagonal fun i => if i=k then x.1 else scalarSection A x.2
  map_zero' := by
    apply Matrix.ext
    intro i j
    by_cases h : i=j <;> by_cases hi : i=k <;> simp [diagonal_apply,h,hi]
  map_add' x y := by
    apply Matrix.ext
    intro i j
    rcases eq_or_ne i j with rfl|h
    · by_cases hi : i=k <;> simp [hi]
    · simp [h]
  map_mul' x y := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : i=k <;> simp [h]
  map_star' x := by
    change diagonal (fun i => if i=k then star x.1 else scalarSection A (star x.2)) =
      (diagonal (fun i => if i=k then x.1 else scalarSection A x.2))ᴴ
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : i=k
    · simp [h]
    · simp only [ite_eq_right h]
      change scalarSection A (star x.2)=star (if i=k then x.1 else scalarSection A x.2)
      rw [ite_eq_right h]
      exact map_star (scalarSection A) x.2

theorem scalarPair_first :
    (LTheory.firstStar (Unitization ℂ A) ℂ).comp (scalarPairStar (A := A))=
    NonUnitalStarRingHom.id _ := by apply NonUnitalStarRingHom.ext; intro x; rfl

theorem scalarPair_second :
    (LTheory.secondStar (Unitization ℂ A) ℂ).comp (scalarPairStar (A := A))=
    augmentation A := by apply NonUnitalStarRingHom.ext; intro x; rfl

theorem blockScalar_first (k : d) :
    (blockScalarStar (A := A) k).comp (LTheory.intoFirstStar (Unitization ℂ A) ℂ)=
      cornerHom (R := Unitization ℂ A) k := by
  apply NonUnitalStarRingHom.ext
  intro x
  ext i j : 1
  change (diagonal (fun i => if i=k then x else scalarSection A 0)) i j=single k k x i j
  rcases eq_or_ne i j with rfl|hij
  · by_cases h : k=i
    · subst i; simp [Matrix.single]
    · simp [Matrix.single,h,Ne.symm h]
  · have h : ¬(k=i ∧ k=j) := fun hi => hij (hi.1.symm.trans hi.2)
    simp [Matrix.single,hij,h]

def cornerScalarMap (k : d) : Unitization ℂ A →⋆ₙ+* Matrix d d (Unitization ℂ A) :=
  (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := A))).comp
    (unitizationStarMap (nonUnitalCorner (A := A) k))

theorem unitizationCorner_apply (k : d) (x : Unitization ℂ A) :
    Unitization.starMap (nonUnitalCorner k) x=⟨x.fst,single k k x.snd⟩ := by
  apply Unitization.ext <;> simp [Unitization.starMap_apply,Unitization.algebraMap_eq_inl,nonUnitalCorner]

theorem cornerScalarMap_factor (k : d) :
    cornerScalarMap (A := A) k=(blockScalarStar k).comp scalarPairStar := by
  apply NonUnitalStarRingHom.ext
  intro x
  ext i j : 1
  change matrixUnitizationLift (Unitization.starMap (nonUnitalCorner k) x) i j =
    diagonal (fun i => if i=k then x else scalarSection A (augmentation A x)) i j
  rw [matrixUnitizationLift_apply,unitizationCorner_apply]
  rcases eq_or_ne i j with rfl|hij
  · by_cases hi : k=i
    · subst i
      simp [Matrix.single]
    · have hi' : i≠k := Ne.symm hi
      simp [Matrix.single,hi,hi']
      rfl
  · have h : ¬(k=i ∧ k=j) := fun hi => hij (hi.1.symm.trans hi.2)
    simp [Matrix.single,hij,h]
    rfl

theorem cornerScalarMap_reduced (k : d) (x : ReducedRationalWitt A) :
    RationalWitt.map (cornerScalarMap k) x.val=
      RationalWitt.map (cornerHom (R := Unitization ℂ A) k) x.val := by
  rw [cornerScalarMap_factor,RationalWitt.map_comp,LinearMap.comp_apply]
  have h := LTheory.rational_witt_map_first_add_second
    (RationalWitt.map (scalarPairStar (A := A)) x.val)
  have hf : RationalWitt.map (LTheory.firstStar (Unitization ℂ A) ℂ)
      (RationalWitt.map (scalarPairStar (A := A)) x.val)=x.val := by
    rw [← LinearMap.comp_apply,← RationalWitt.map_comp,scalarPair_first,RationalWitt.map_id,LinearMap.id_apply]
  have hs : RationalWitt.map (LTheory.secondStar (Unitization ℂ A) ℂ)
      (RationalWitt.map (scalarPairStar (A := A)) x.val)=0 := by
    rw [← LinearMap.comp_apply,← RationalWitt.map_comp,scalarPair_second]
    exact x.property
  rw [hf,hs,map_zero,add_zero] at h
  rw [← h,← LinearMap.comp_apply,← RationalWitt.map_comp,blockScalar_first]

theorem outerCornerScalarMap_reduced (k : d) (x : ReducedRationalWitt (Matrix d d A)) :
    RationalWitt.map (outerCornerScalarMap k) x.val=
      RationalWitt.map (cornerHom (R := Unitization ℂ (Matrix d d A)) k) x.val :=
  cornerScalarMap_reduced k x

def augmentationMatrix : Matrix d d (Unitization ℂ A) →⋆ₙ+* Matrix d d ℂ where
  toFun x := x.map (augmentation A)
  map_zero' := Matrix.map_zero _ (map_zero _)
  map_add' x y := by ext i j; exact map_add (augmentation A) _ _
  map_mul' _ _ := Matrix.map_mul (f := augmentation A)
  map_star' x := by ext i j; exact map_star (augmentation A) _

theorem augmentationMatrix_corner (k : d) :
    (augmentationMatrix (A := A)).comp (cornerHom (R := Unitization ℂ A) k)=
      (cornerHom (R := ℂ) k).comp (augmentation A) := by
  apply NonUnitalStarRingHom.ext
  intro x
  ext i j : 1
  change augmentation A (single k k x i j)=single k k (augmentation A x) i j
  change augmentation A (if k=i ∧ k=j then x else 0)=if k=i ∧ k=j then augmentation A x else 0
  split <;> simp

def scalarDiagonalStar : ℂ →⋆ₙ+* Matrix d d ℂ :=
  NonUnitalStarRingHom.ofClass (StarAlgHom.ofId ℂ (Matrix d d ℂ))

theorem augmentationMatrix_lift :
    (augmentationMatrix (A := A) (d := d)).comp (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := A))) =
      (scalarDiagonalStar (d := d)).comp (augmentation (Matrix d d A)) := by
  apply NonUnitalStarRingHom.ext
  intro x
  ext i j : 1
  change augmentation A (matrixUnitizationLift x i j)=algebraMap ℂ (Matrix d d ℂ) x.fst i j
  rw [matrixUnitizationLift_apply,Matrix.algebraMap_matrix_apply]
  by_cases h : i=j <;> simp [h] <;> rfl

theorem matrixUnitizationLift_reduced (x : ReducedRationalWitt (Matrix d d A)) :
    RationalWitt.map (augmentationMatrix (A := A) (d := d))
      (RationalWitt.map (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := A))) x.val)=0 := by
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,augmentationMatrix_lift,RationalWitt.map_comp,
    LinearMap.comp_apply,show RationalWitt.map (augmentation (Matrix d d A)) x.val=0 from x.property,map_zero]

def reducedMoritaInverse (k : d) : ReducedRationalWitt (Matrix d d A) →+ ReducedRationalWitt A where
  toFun x := ⟨(RationalWitt.matrixCornerEquiv k).symm (RationalWitt.map
    (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := A))) x.val),by
      let e := RationalWitt.matrixCornerEquiv (R := Unitization ℂ A) k
      let e' := RationalWitt.matrixCornerEquiv (R := ℂ) k
      let t := RationalWitt.map (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := A))) x.val
      change RationalWitt.map (augmentation A) (e.symm t)=0
      apply e'.injective
      rw [map_zero]
      change RationalWitt.map (cornerHom (R := ℂ) k)
        (RationalWitt.map (augmentation A) (e.symm t))=0
      rw [← LinearMap.comp_apply,← RationalWitt.map_comp,← augmentationMatrix_corner,
        RationalWitt.map_comp,LinearMap.comp_apply]
      change RationalWitt.map (augmentationMatrix (A := A)) (e (e.symm t))=0
      rw [e.apply_symm_apply]
      exact matrixUnitizationLift_reduced x⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp

theorem reducedMoritaInverse_left (k : d) (x : ReducedRationalWitt A) :
    reducedMoritaInverse k (reducedRationalWittMap (nonUnitalCorner k) x)=x := by
  apply Subtype.ext
  change (RationalWitt.matrixCornerEquiv k).symm
    (RationalWitt.map (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := A)))
      (RationalWitt.map (unitizationStarMap (nonUnitalCorner k)) x.val))=x.val
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp]
  change (RationalWitt.matrixCornerEquiv k).symm (RationalWitt.map (cornerScalarMap k) x.val)=x.val
  rw [cornerScalarMap_reduced]
  exact (RationalWitt.matrixCornerEquiv k).symm_apply_apply x.val

theorem matrixUnitizedCorner_corner (k : d) :
    (matrixUnitizedCorner (A := A) k).comp (cornerHom (R := Unitization ℂ A) k)=
      (cornerHom (R := Unitization ℂ (Matrix d d A)) k).comp
        (unitizationStarMap (nonUnitalCorner (A := A) k)) := by
  apply NonUnitalStarRingHom.ext
  intro x
  ext i j : 1
  change matrixUnitizedCorner k (single k k x) i j=
    single k k (unitizationStarMap (nonUnitalCorner k) x) i j
  rw [matrixUnitizedCorner_apply]
  change Unitization.mk ((if k=i ∧ k=j then x else 0).fst,
    single k k (if k=i ∧ k=j then x else 0).snd)=
    if k=i ∧ k=j then Unitization.starMap (nonUnitalCorner k) x else 0
  split
  · exact (unitizationCorner_apply k x).symm
  · apply Unitization.ext <;> simp

theorem corner_linear_right {V W X Y : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup X] [AddCommGroup Y]
    (e : V ≃ₗ[ℤ] W) (e' : X ≃ₗ[ℤ] Y)
    (f : V →ₗ[ℤ] X) (j : X →ₗ[ℤ] W) (u : W →ₗ[ℤ] Y) (v : X →ₗ[ℤ] Y)
    (h₁ : e'.toLinearMap.comp f=u.comp e.toLinearMap) (h₂ : u.comp j=v)
    (x : X) (hx : v x=e' x) :
    f (e.symm (j x))=x := by
  apply e'.injective
  calc
    _ = (e'.toLinearMap.comp f) (e.symm (j x)) := rfl
    _ = u (e (e.symm (j x))) := by rw [h₁,LinearMap.comp_apply,LinearEquiv.coe_coe]
    _ = u (j x) := by rw [e.apply_symm_apply]
    _ = v x := DFunLike.congr_fun h₂ x
    _ = _ := hx

theorem reducedMoritaInverse_right_of_corner_eq (k : d)
    (hc : RationalWitt.map (unitizationStarMap (nonUnitalCorner (A := Matrix d d A) k))=
      RationalWitt.map (unitizationStarMap (matrixStarAlgMap (d := d) (nonUnitalCorner (A := A) k))))
    (x : ReducedRationalWitt (Matrix d d A)) :
    reducedRationalWittMap (nonUnitalCorner (A := A) k) (reducedMoritaInverse k x)=x := by
  let e := RationalWitt.matrixCornerEquiv (R := Unitization ℂ A) k
  let e' := RationalWitt.matrixCornerEquiv (R := Unitization ℂ (Matrix d d A)) k
  let f := RationalWitt.map (unitizationStarMap (nonUnitalCorner (A := A) k))
  let j := RationalWitt.map (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := A) (d := d)))
  let u := RationalWitt.map (matrixUnitizedCorner (A := A) k)
  let v := RationalWitt.map (outerCornerScalarMap (A := A) k)
  have h₁ : e'.toLinearMap.comp f=u.comp e.toLinearMap := by
    simp only [e,e',RationalWitt.matrixCornerEquiv_toLinearMap,f,u]
    rw [← RationalWitt.map_comp,← RationalWitt.map_comp,matrixUnitizedCorner_corner]
  have h₂ : u.comp j=v := by
    dsimp only [u,j,v]
    rw [← RationalWitt.map_comp,innerCornerScalarMap_factor,RationalWitt.map_comp,← hc,
      ← RationalWitt.map_comp]
    rfl
  have hx : v x.val=e' x.val := outerCornerScalarMap_reduced k x
  have hr := corner_linear_right e e' f j u v h₁ h₂ x.val hx
  apply Subtype.ext
  exact hr

section Normed

variable {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] [CompleteSpace D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

theorem reducedMoritaInverse_right (k : d) (x : ReducedRationalWitt (Matrix d d D)) :
    reducedRationalWittMap (nonUnitalCorner (A := D) k) (reducedMoritaInverse k x)=x :=
  reducedMoritaInverse_right_of_corner_eq (A := D) (d := d) k (rationalUnitizationCornerMaps_eq (D := D) (d := d) k) x

def reducedMatrixCornerEquiv (k : d) : ReducedRationalWitt D ≃+ ReducedRationalWitt (Matrix d d D) where
  toFun := reducedRationalWittMap (nonUnitalCorner (A := D) (d := d) k)
  invFun := reducedMoritaInverse (A := D) (d := d) k
  left_inv x := reducedMoritaInverse_left (A := D) (d := d) k x
  right_inv x := reducedMoritaInverse_right (D := D) (d := d) k x
  map_add' x y := map_add (reducedRationalWittMap (nonUnitalCorner (A := D) (d := d) k)) x y

end Normed

end Novikov
