module

public import NovikovDefinitions.Banach

public import Novikov.WittMorita
public import Novikov.ReducedWittHomotopy
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator TensorProduct

namespace Novikov

variable {A B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
  {d : Type*} [Fintype d] [DecidableEq d]

def matrixStarAlgMap (f : A →⋆ₙₐ[ℂ] B) : Matrix d d A →⋆ₙₐ[ℂ] Matrix d d B where
  toFun x := x.map f
  map_zero' := Matrix.map_zero f (map_zero f)
  map_add' x y := by ext; simp
  map_mul' x y := Matrix.map_mul (f := f)
  map_star' x := by ext; exact map_star f _
  map_smul' c x := by ext; simp

def matrixUnitizationLift : Unitization ℂ (Matrix d d A) →⋆ₐ[ℂ] Matrix d d (Unitization ℂ A) :=
  Unitization.starLift (matrixStarAlgMap (Unitization.inrNonUnitalStarAlgHom ℂ A))

theorem matrixUnitizationLift_apply (x : Unitization ℂ (Matrix d d A)) (i j : d) :
    matrixUnitizationLift x i j = ⟨if i=j then x.fst else 0,x.snd i j⟩ := by
  simp only [matrixUnitizationLift,Unitization.starLift_apply]
  change (algebraMap ℂ (Matrix d d (Unitization ℂ A)) x.fst +
    x.snd.map (Unitization.inrNonUnitalStarAlgHom ℂ A)) i j = _
  apply Unitization.ext
  · by_cases h : i=j <;> simp [Matrix.algebraMap_matrix_apply,h,Unitization.algebraMap_eq_inl]
  · by_cases h : i=j <;> simp [Matrix.algebraMap_matrix_apply,h,Unitization.algebraMap_eq_inl]

def matrixUnitizedCorner (k : d) :
    Matrix d d (Unitization ℂ A) →⋆ₙ+* Matrix d d (Unitization ℂ (Matrix d d A)) :=
  NonUnitalStarRingHom.ofClass (matrixStarAlgMap (Unitization.starMap (nonUnitalCorner (A := A) k)).toNonUnitalStarAlgHom)

theorem matrixUnitizedCorner_apply (k : d) (x : Matrix d d (Unitization ℂ A)) (i j : d) :
    matrixUnitizedCorner k x i j = ⟨(x i j).fst,single k k (x i j).snd⟩ := by
  change Unitization.starMap (nonUnitalCorner k) (x i j) = _
  apply Unitization.ext <;> simp [Unitization.starMap_apply,Unitization.algebraMap_eq_inl,nonUnitalCorner]

def outerCornerScalarMap (k : d) : Unitization ℂ (Matrix d d A) →⋆ₙ+* Matrix d d (Unitization ℂ (Matrix d d A)) :=
  (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := Matrix d d A))).comp
    (unitizationStarMap (nonUnitalCorner (A := Matrix d d A) k))

theorem outerCornerScalarMap_apply (k : d) (x : Unitization ℂ (Matrix d d A)) (i j : d) :
    outerCornerScalarMap k x i j = ⟨if i=j then x.fst else 0, (single k k x.snd) i j⟩ := by
  change matrixUnitizationLift (Unitization.starMap (nonUnitalCorner k) x) i j = _
  rw [matrixUnitizationLift_apply]
  apply Unitization.ext <;> simp [Unitization.starMap_apply,Unitization.algebraMap_eq_inl,nonUnitalCorner]

section Swap

variable {n : Type*} [Fintype n] [DecidableEq n]

def matrixInr : Matrix n n A →⋆ₙₐ[ℂ] Matrix n n (Unitization ℂ A) :=
  matrixStarAlgMap (Unitization.inrNonUnitalStarAlgHom ℂ A)

omit [DecidableEq n] in
theorem matrixInr_injective : Function.Injective (matrixInr (A := A) (n := n)) :=
  Matrix.map_injective Unitization.inr_injective

def scalarMatrix (U : Matrix n n ℂ) : Matrix n n (Unitization ℂ A) := U.map (algebraMap ℂ (Unitization ℂ A))

omit [Fintype n] [DecidableEq n] in
theorem scalarMatrix_star (U : Matrix n n ℂ) :
    (scalarMatrix (A := A) U)ᴴ = scalarMatrix Uᴴ := by
  apply Matrix.ext
  intro i j
  change star (algebraMap ℂ (Unitization ℂ A) (U j i)) = algebraMap ℂ (Unitization ℂ A) (star (U j i))
  exact (algebraMap_star_comm (A := Unitization ℂ A) (U j i)).symm

theorem scalarMatrix_unitary {U : Matrix n n ℂ} (h : Uᴴ*U=1) :
    (scalarMatrix (A := A) U)ᴴ*scalarMatrix U=1 := by
  rw [scalarMatrix_star]
  unfold scalarMatrix
  rw [← Matrix.map_mul (f := algebraMap ℂ (Unitization ℂ A)),h,Matrix.map_one _ (map_zero _) (map_one _)]

theorem scalarMatrix_unitary' {U : Matrix n n ℂ} (h : U*Uᴴ=1) :
    scalarMatrix (A := A) U * (scalarMatrix U)ᴴ=1 := by
  rw [scalarMatrix_star]
  unfold scalarMatrix
  rw [← Matrix.map_mul (f := algebraMap ℂ (Unitization ℂ A)),h,Matrix.map_one _ (map_zero _) (map_one _)]

def scalarConjugate (U : Matrix n n ℂ) (a : Matrix n n A) : Matrix n n A :=
  fun i j => ((scalarMatrix (A := A) U * matrixInr a * (scalarMatrix U)ᴴ : Matrix n n (Unitization ℂ A)) i j).snd

omit [DecidableEq n] in
theorem scalarConjugate_spec (U : Matrix n n ℂ) (a : Matrix n n A) :
    matrixInr (scalarConjugate U a) = scalarMatrix U * matrixInr a * (scalarMatrix U)ᴴ := by
  ext i j : 1
  apply Unitization.ext
  · change 0 = ((scalarMatrix (A := A) U * matrixInr a * (scalarMatrix U)ᴴ : Matrix n n (Unitization ℂ A)) i j).fst
    let f : Unitization ℂ A →+* ℂ := Unitization.fstHom ℂ A
    have h : (matrixInr a).map f=0 := by ext i j; rfl
    have hh : (scalarMatrix U * matrixInr a * (scalarMatrix U)ᴴ).map f=0 := by rw [Matrix.map_mul,Matrix.map_mul,h,Matrix.mul_zero,Matrix.zero_mul]
    exact (congrArg (fun M : Matrix n n ℂ => M i j) hh).symm
  · rfl

omit [DecidableEq n] in
theorem scalarConjugate_apply (U : Matrix n n ℂ) (M : Matrix n n A) (i j : n) :
    scalarConjugate U M i j = ∑ k, star (U j k) • (∑ l, U i l • M l k) := by
  let f : Unitization ℂ A →ₗ[ℂ] A := Unitization.sndHom ℂ ℂ A
  change f ((scalarMatrix (A := A) U * matrixInr M * (scalarMatrix U)ᴴ : Matrix n n (Unitization ℂ A)) i j) = _
  rw [Matrix.mul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hf : f ((scalarMatrix (A := A) U * matrixInr M : Matrix n n (Unitization ℂ A)) i k) = ∑ l, U i l • M l k := by
    rw [Matrix.mul_apply,map_sum]
    apply Finset.sum_congr rfl
    intro l _
    change (algebraMap ℂ (Unitization ℂ A) (U i l) * Unitization.inr (M l k)).snd = _
    simp [Unitization.algebraMap_eq_inl]
  rw [show (scalarMatrix (A := A) U)ᴴ k j = Unitization.inl (star (U j k)) by
    change star (algebraMap ℂ (Unitization ℂ A) (U j k))=_
    rw [← algebraMap_star_comm,Unitization.algebraMap_eq_inl]]
  change (((scalarMatrix (A := A) U * matrixInr M : Matrix n n (Unitization ℂ A)) i k)*Unitization.inl (star (U j k))).snd = _
  simp only [Unitization.snd_mul,Unitization.fst_inl,Unitization.snd_inl,smul_zero,mul_zero,zero_add,add_zero]
  exact congrArg (fun a : A => star (U j k) • a) hf

def scalarConjugateHom (U : Matrix n n ℂ) (h : Uᴴ*U=1) (_h' : U*Uᴴ=1) :
    Matrix n n A →⋆ₙₐ[ℂ] Matrix n n A where
  toFun := scalarConjugate U
  map_zero' := by apply matrixInr_injective; rw [scalarConjugate_spec,map_zero,Matrix.mul_zero,zero_mul]
  map_add' a b := by
    apply matrixInr_injective
    simp only [scalarConjugate_spec,map_add,Matrix.mul_add,Matrix.add_mul]
  map_mul' a b := by
    apply matrixInr_injective
    simp only [scalarConjugate_spec,map_mul]
    calc
      scalarMatrix U*(matrixInr a*matrixInr b)*(scalarMatrix U)ᴴ =
        scalarMatrix U*matrixInr a*((scalarMatrix U)ᴴ*scalarMatrix U)*matrixInr b*(scalarMatrix U)ᴴ := by
          rw [scalarMatrix_unitary h,Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  map_star' a := by
    apply matrixInr_injective
    rw [map_star,scalarConjugate_spec,scalarConjugate_spec,map_star]
    simp [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  map_smul' c a := by
    apply matrixInr_injective
    simp [scalarConjugate_spec,map_smul,Matrix.mul_assoc]

def flattenMatrixStarEquiv : Matrix d d (Matrix d d A) ≃⋆ₐ[ℂ] Matrix (d×d) (d×d) A where
  __ := Matrix.compRingEquiv d d A
  map_star' _ := rfl
  map_smul' _ _ := rfl

def swapMatrix : Matrix (d×d) (d×d) ℂ := Equiv.Perm.permMatrix ℂ (Equiv.prodComm d d)

omit [Fintype d] in
theorem swapMatrix_star : (swapMatrix (d := d))ᴴ=swapMatrix := by
  rw [swapMatrix,Matrix.conjTranspose_permMatrix]
  rfl

theorem swapMatrix_sq : swapMatrix (d := d)*swapMatrix=1 := by
  rw [swapMatrix,← Matrix.permMatrix_mul]
  have h : (Equiv.prodComm d d : Equiv.Perm (d×d))*(Equiv.prodComm d d)=1 := by apply Equiv.ext; intro i; rfl
  rw [h,Matrix.permMatrix_one]

def rotationMatrix (t : ℝ) : Matrix (d×d) (d×d) ℂ :=
  (Real.cos t : ℂ) • 1 + (Complex.I * Real.sin t) • swapMatrix

theorem rotationMatrix_unitary (t : ℝ) : (rotationMatrix (d := d) t)ᴴ*rotationMatrix t=1 := by
  unfold rotationMatrix
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.conj_ofReal,star_mul,
    Complex.star_def,Complex.conj_I,Matrix.conjTranspose_one,swapMatrix_star,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,swapMatrix_sq]
  simp only [smul_add,smul_smul]
  have h₁ : (Real.cos t : ℂ)*(Real.sin t * -Complex.I) + (Complex.I*Real.sin t)*(Real.cos t)=0 := by ring
  have h₂ : (Real.cos t : ℂ)*(Real.cos t) + (Complex.I*Real.sin t)*(Real.sin t * -Complex.I)=1 := by
    rw [show (Complex.I*Real.sin t)*(Real.sin t * -Complex.I)= (Real.sin t : ℂ)^2 by
      calc
        _= -(Complex.I^2)*(Real.sin t : ℂ)^2 := by ring
        _=_ := by rw [Complex.I_sq]; ring]
    norm_cast
    nlinarith [Real.sin_sq_add_cos_sq t]
  calc
    _ = ((Real.cos t : ℂ)*(Real.cos t) + (Complex.I*Real.sin t)*(Real.sin t * -Complex.I)) • (1 : Matrix (d×d) (d×d) ℂ) +
      ((Real.cos t : ℂ)*(Real.sin t * -Complex.I) + (Complex.I*Real.sin t)*(Real.cos t)) • swapMatrix := by
        rw [add_smul,add_smul]; abel
    _ = 1 := by rw [h₁,h₂,one_smul,zero_smul,add_zero]

theorem rotationMatrix_unitary' (t : ℝ) : rotationMatrix (d := d) t*(rotationMatrix t)ᴴ=1 :=
  mul_eq_one_comm.mp (rotationMatrix_unitary t)

omit [Fintype d] in
theorem swapMatrix_apply (i j : d×d) :
    swapMatrix i j = if i.swap=j then 1 else 0 := by
  simp [swapMatrix,eq_comm]

omit [Fintype d] in
theorem rotationMatrix_zero : rotationMatrix (d := d) 0=1 := by simp [rotationMatrix]

omit [Fintype d] in
theorem rotationMatrix_half_pi : rotationMatrix (d := d) (Real.pi/2)=Complex.I • swapMatrix := by
  simp [rotationMatrix]

theorem scalarConjugate_one (M : Matrix n n A) : scalarConjugate 1 M=M := by
  apply matrixInr_injective
  rw [scalarConjugate_spec]
  simp [scalarMatrix,Matrix.map_one]

theorem scalarConjugate_half_pi (M : Matrix (d×d) (d×d) A) (i j : d×d) :
    scalarConjugate (rotationMatrix (Real.pi/2)) M i j=M i.swap j.swap := by
  rw [rotationMatrix_half_pi,scalarConjugate_apply]
  rw [Finset.sum_eq_single j.swap]
  · rw [Finset.sum_eq_single i.swap]
    · simp [Matrix.smul_apply,swapMatrix_apply,smul_smul]
    · intro l _ hl
      have h : i.swap ≠ l := Ne.symm hl
      simp [Matrix.smul_apply,swapMatrix_apply,h]
    · simp
  · intro k _ hk
    have h : j.swap ≠ k := Ne.symm hk
    simp [Matrix.smul_apply,swapMatrix_apply,h]
  · simp

def outerCornerInFlat (k : d) : Matrix d d A →⋆ₙₐ[ℂ] Matrix (d×d) (d×d) A :=
  (NonUnitalStarAlgHom.ofClass (flattenMatrixStarEquiv (A := A))).comp
    (nonUnitalCorner (A := Matrix d d A) k)

def innerCornerInFlat (k : d) : Matrix d d A →⋆ₙₐ[ℂ] Matrix (d×d) (d×d) A :=
  (NonUnitalStarAlgHom.ofClass (flattenMatrixStarEquiv (A := A))).comp
    (matrixStarAlgMap (nonUnitalCorner (A := A) k))

def rotatingCornerInFlat (k : d) (t : ℝ) : Matrix d d A →⋆ₙₐ[ℂ] Matrix (d×d) (d×d) A :=
  (scalarConjugateHom (rotationMatrix t) (rotationMatrix_unitary t)
    (rotationMatrix_unitary' t)).comp (outerCornerInFlat k)

theorem rotatingCornerInFlat_zero (k : d) : rotatingCornerInFlat (A := A) k 0=outerCornerInFlat k := by
  apply NonUnitalStarAlgHom.ext
  intro M
  change scalarConjugate (rotationMatrix 0) (outerCornerInFlat k M)=_
  rw [rotationMatrix_zero,scalarConjugate_one]

theorem rotatingCornerInFlat_half_pi (k : d) :
    rotatingCornerInFlat (A := A) k (Real.pi/2)=innerCornerInFlat k := by
  apply NonUnitalStarAlgHom.ext
  intro M
  ext ⟨i,i'⟩ ⟨j,j'⟩ : 1
  change scalarConjugate (rotationMatrix _) (outerCornerInFlat k M) _ _ = _
  rw [scalarConjugate_half_pi]
  change (single k k M) i' j' i j = (single k k (M i j)) i' j'
  by_cases hi : i'=k <;> by_cases hj : j'=k <;> simp [Matrix.single,hi,hj,eq_comm] <;> split_ifs <;> rfl

end Swap

section Normed

variable {D : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D] [CompleteSpace D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

omit [CompleteSpace D] [ContinuousStar D] in
theorem continuous_rotatingCornerInFlat (k : d) (M : Matrix d d D) :
    Continuous (fun t : ℝ => rotatingCornerInFlat k t M) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun t : ℝ => scalarConjugate (rotationMatrix t) (outerCornerInFlat k M) i j)
  simp only [scalarConjugate_apply]
  have h (i j : d×d) : Continuous (fun t : ℝ => rotationMatrix t i j) := by
    unfold rotationMatrix
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  apply continuous_finsetSum
  intro l _
  exact ((h j l).star).smul (continuous_finsetSum _ fun r _ => (h i r).smul continuous_const)

def rotatingCorner (k : d) (t : ℝ) : Matrix d d D →⋆ₙₐ[ℂ] Matrix d d (Matrix d d D) :=
  (NonUnitalStarAlgHom.ofClass (flattenMatrixStarEquiv (A := D)).symm).comp (rotatingCornerInFlat k t)

omit [CompleteSpace D] [ContinuousStar D] in
theorem rotatingCorner_zero (k : d) : rotatingCorner (D := D) k 0=nonUnitalCorner k := by
  unfold rotatingCorner
  rw [rotatingCornerInFlat_zero]
  apply NonUnitalStarAlgHom.ext
  intro M
  exact (flattenMatrixStarEquiv (A := D)).symm_apply_apply _

omit [CompleteSpace D] [ContinuousStar D] in
theorem rotatingCorner_half_pi (k : d) :
    rotatingCorner (D := D) k (Real.pi/2)=matrixStarAlgMap (nonUnitalCorner k) := by
  unfold rotatingCorner
  rw [rotatingCornerInFlat_half_pi]
  apply NonUnitalStarAlgHom.ext
  intro M
  exact (flattenMatrixStarEquiv (A := D)).symm_apply_apply _

omit [CompleteSpace D] [ContinuousStar D] in
theorem continuous_rotatingCorner (k : d) (M : Matrix d d D) :
    Continuous (fun t : ℝ => rotatingCorner k t M) := by
  apply continuous_matrix
  intro i j
  apply continuous_matrix
  intro u v
  change Continuous (fun t : ℝ => rotatingCornerInFlat k t M (i,u) (j,v))
  exact (continuous_rotatingCornerInFlat k M).matrix_elem _ _

set_option backward.isDefEq.respectTransparency false in
theorem rationalUnitizationCornerMaps_eq (k : d) :
    RationalWitt.map (unitizationStarMap (nonUnitalCorner (A := Matrix d d D) k)) =
      RationalWitt.map (unitizationStarMap (matrixStarAlgMap (d := d) (nonUnitalCorner (A := D) k))) := by
  let : NonUnitalNormedRing (Matrix d d D) := Matrix.linftyOpNonUnitalNormedRing
  let : NormedSpace ℂ (Matrix d d D) := Matrix.linftyOpNormedSpace
  let : CompleteSpace (Matrix d d D) := Matrix.instCompleteSpace _ _ _
  let : ContinuousStar (Matrix d d D) := ⟨continuous_id.matrix_conjTranspose⟩
  let : NonUnitalNormedRing (Matrix d d (Matrix d d D)) := Matrix.linftyOpNonUnitalNormedRing
  let : NormedSpace ℂ (Matrix d d (Matrix d d D)) := Matrix.linftyOpNormedSpace
  let : CompleteSpace (Matrix d d (Matrix d d D)) := Matrix.instCompleteSpace _ _ _
  let : ContinuousStar (Matrix d d (Matrix d d D)) := ⟨continuous_id.matrix_conjTranspose⟩
  have h := rationalUnitizationWittMap_eq_of_homotopy (A := Matrix d d D)
    (B := Matrix d d (Matrix d d D)) (X := ℝ) (rotatingCorner (D := D) k)
    (continuous_rotatingCorner k) 0 (Real.pi/2)
  rw [rotatingCorner_zero,rotatingCorner_half_pi] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem reducedCornerMaps_eq (k : d) :
    reducedRationalWittMap (nonUnitalCorner (A := Matrix d d D) k) =
      reducedRationalWittMap (matrixStarAlgMap (d := d) (nonUnitalCorner (A := D) k)) :=
  reducedWittMap_eq_of_unitization_map_eq (rationalUnitizationCornerMaps_eq (D := D) k)

end Normed

theorem innerCornerScalarMap_factor (k : d) :
    (matrixUnitizedCorner (A := A) k).comp (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := A))) =
      (NonUnitalStarRingHom.ofClass (matrixUnitizationLift (A := Matrix d d A))).comp
        (unitizationStarMap (matrixStarAlgMap (d := d) (nonUnitalCorner (A := A) k))) := by
  apply NonUnitalStarRingHom.ext
  intro x
  ext i j : 1
  change matrixUnitizedCorner k (matrixUnitizationLift x) i j =
    matrixUnitizationLift (Unitization.starMap (matrixStarAlgMap (nonUnitalCorner k)) x) i j
  rw [matrixUnitizedCorner_apply,matrixUnitizationLift_apply,matrixUnitizationLift_apply]
  apply Unitization.ext <;> simp [Unitization.starMap_apply,Unitization.algebraMap_eq_inl,matrixStarAlgMap,nonUnitalCorner]

end Novikov
