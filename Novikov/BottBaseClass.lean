module

public import Novikov.BottLineLift
public import Novikov.BottReduction
public import Novikov.WittSplitExact

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct
open Matrix

namespace Novikov.BottIndex

section ScalarBase

def scalarUnitForm : HermitianFormData ℂ (Fin 1) :=
  HermitianFormData.projectionForm 1 1 (by simp) (by simp) (by simp) (by simp)

def scalarBaseForm : HermitianFormData ℂ ScalarIndex :=
  HermitianFormData.projectionForm lineBaseProjection linePairing lineBaseProjection_idem
    linePairing_star linePairing_sq lineBaseProjection_orthogonal

def scalarBaseForm_isometry : scalarUnitForm.Isometry scalarBaseForm := by
  let U : Matrix ScalarIndex (Fin 1) ℂ := Matrix.single (Sum.inl (2:Fin 3)) 0 1
  have hUstar : Uᴴ=Matrix.single (0:Fin 1) (Sum.inl (2:Fin 3)) 1 := by
    simp [U,Matrix.conjTranspose_single]
  have hU : Uᴴ*U=1 := by
    rw [hUstar]
    change Matrix.single (0:Fin 1) (Sum.inl (2:Fin 3)) (1:ℂ)*Matrix.single (Sum.inl (2:Fin 3)) 0 1=1
    rw [Matrix.single_mul_single_same,mul_one]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.single]
  have hP : lineBaseProjection=Matrix.single (Sum.inl (2:Fin 3)) (Sum.inl (2:Fin 3)) 1 := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [lineBaseProjection,leftBlock,Column.third,Matrix.single]
    · simp [lineBaseProjection,leftBlock,Matrix.single]
    · simp [lineBaseProjection,leftBlock,Matrix.single]
    · simp [lineBaseProjection,leftBlock,Matrix.single]
  have hgram : linePairing*lineBaseProjection=lineBaseProjection := by
    simp [linePairing,lineBaseProjection,blockPair,leftBlock,fromBlocks_multiply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Cut.signedPairing,Column.third,Matrix.single,Matrix.mul_apply]
  apply HermitianFormData.isometryOfPartialEmbedding scalarUnitForm scalarBaseForm U hU
  · change lineBaseProjection=U*(1:Matrix (Fin 1) (Fin 1) ℂ)*Uᴴ
    rw [hP,Matrix.mul_one,hUstar]
    unfold U
    rw [Matrix.single_mul_single_same,mul_one]
  · change linePairing*lineBaseProjection=U*((1:Matrix (Fin 1) (Fin 1) ℂ)*1)*Uᴴ
    rw [hgram,hP,Matrix.mul_one,Matrix.mul_one,hUstar]
    unfold U
    rw [Matrix.single_mul_single_same,mul_one]

end ScalarBase

section FlatClass

variable {R ι : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
    [ContinuousStar R] [Fintype ι] [DecidableEq ι]

def flatLineBaseProj (p : Matrix ι ι R) : Matrix (ScalarIndex × ι) (ScalarIndex × ι) R :=
  Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftBase p)

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineBase_eq_tensor (p : Matrix ι ι R) :
    flatLineBaseProj p=scalarTensor lineBaseProjection p := rfl

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineLiftPairing_eq_tensor (J : Matrix ι ι R) :
    flatLineLiftPairing J=scalarTensor linePairing J := rfl

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineBase_sq (p : Matrix ι ι R) (hp : p*p=p) : flatLineBaseProj p*flatLineBaseProj p=flatLineBaseProj p := by
  rw [flatLineBase_eq_tensor,← scalarTensor_mul,lineBaseProjection_idem,hp]

omit [ContinuousStar R] in
theorem flatLineBase_orthogonal (p J : Matrix ι ι R) (hpJ : pᴴ*J=J*p) :
    (flatLineBaseProj p)ᴴ*flatLineLiftPairing J=flatLineLiftPairing J*flatLineBaseProj p := by
  have he : lineBaseProjectionᴴ*linePairing=linePairing*lineBaseProjection := lineBaseProjection_orthogonal
  rw [flatLineBase_eq_tensor,flatLineLiftPairing_eq_tensor,scalarTensor_star,
    ← scalarTensor_mul,← scalarTensor_mul,he,hpJ]

omit [ContinuousStar R] [DecidableEq ι] in
theorem scalarUnit_exterior_class (a : HermitianFormData R ι) :
    Witt.ofData (scalarUnitForm.exteriorProduct a)=Witt.ofData a := by
  have he : (scalarUnitForm.exteriorProduct a).reindex (oneProdEquiv ι)=a := by
    apply HermitianFormData.ext'
    · ext i j
      change (1:ℂ) • a.projection i j=a.projection i j
      simp
    · ext i j
      change scalarUnitForm.gram 0 0 • a.gram i j=a.gram i j
      simp [scalarUnitForm,HermitianFormData.projectionForm]
    · ext i j
      change scalarUnitForm.inverse 0 0 • a.inverse i j=a.inverse i j
      simp [scalarUnitForm,HermitianFormData.projectionForm]
  have h := Witt.ofData_isometry _ _ ((scalarUnitForm.exteriorProduct a).reindexIsometry (oneProdEquiv ι))
  rwa [he] at h

omit [ContinuousStar R] in
theorem flatLineBase_class (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) :
    Witt.ofData (HermitianFormData.projectionForm (flatLineBaseProj p) (flatLineLiftPairing J)
      (flatLineBase_sq p hp) (flatLineLiftPairing_star J hJ) (flatLineLiftPairing_sq J hJJ)
      (flatLineBase_orthogonal p J hpJ))=
      Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) := by
  let a := HermitianFormData.projectionForm p J hp hJ hJJ hpJ
  have he : HermitianFormData.projectionForm (flatLineBaseProj p) (flatLineLiftPairing J)
      (flatLineBase_sq p hp) (flatLineLiftPairing_star J hJ) (flatLineLiftPairing_sq J hJJ)
      (flatLineBase_orthogonal p J hpJ)=scalarBaseForm.exteriorProduct a := by
    apply HermitianFormData.ext'
    · exact flatLineBase_eq_tensor p
    · change flatLineLiftPairing J*flatLineBaseProj p=scalarTensor (linePairing*lineBaseProjection) (J*p)
      rw [flatLineLiftPairing_eq_tensor,flatLineBase_eq_tensor,scalarTensor_mul]
    · change flatLineBaseProj p*flatLineLiftPairing J=scalarTensor (lineBaseProjection*linePairing) (p*J)
      rw [flatLineLiftPairing_eq_tensor,flatLineBase_eq_tensor,scalarTensor_mul]
  rw [he,← Witt.ofData_isometry _ _ (scalarBaseForm_isometry.exteriorProduct (HermitianFormData.Isometry.refl a))]
  exact scalarUnit_exterior_class a

end FlatClass

section Padding

variable {R ι κ : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem leftBlock_class (p J : Matrix ι ι R) (K : Matrix κ κ R)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (hP : leftBlock (κ:=κ) p*leftBlock (κ:=κ) p=leftBlock (κ:=κ) p)
    (hB : (blockPair J K)ᴴ=blockPair J K) (hBB : blockPair J K*blockPair J K=1)
    (hPB : (leftBlock p)ᴴ*blockPair J K=blockPair J K*leftBlock p) :
    Witt.ofData (HermitianFormData.projectionForm (leftBlock p) (blockPair J K) hP hB hBB hPB)=
      Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) := by
  have he : HermitianFormData.projectionForm (leftBlock p) (blockPair J K) hP hB hBB hPB=
      (HermitianFormData.projectionForm p J hp hJ hJJ hpJ).orthogonalSum (HermitianFormData.zeroForm κ) := by
    apply HermitianFormData.ext' <;>
      simp [HermitianFormData.projectionForm,HermitianFormData.orthogonalSum,HermitianFormData.zeroForm,
        leftBlock,blockPair,fromBlocks_multiply]
  rw [he,Witt.ofData_sum,Witt.ofData_zeroForm,add_zero]

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem conjugateProjection_class (p J S : Matrix ι ι R)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (hS : S*S=1) (hSJ : Sᴴ*J=J*S)
    (hQ : (S*p*S)*(S*p*S)=S*p*S)
    (hQJ : (S*p*S)ᴴ*J=J*(S*p*S)) :
    Witt.ofData (HermitianFormData.projectionForm (S*p*S) J hQ hJ hJJ hQJ)=
      Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) := by
  have h : S*p=(S*p*S)*S := by rw [Matrix.mul_assoc (S*p),hS,Matrix.mul_one]
  exact (Witt.ofData_isometry _ _ (HermitianFormData.projectionConjugateIsometry p (S*p*S) J S S
    hp hQ hJ hJJ hpJ hQJ hS hS h hSJ)).symm

end Padding

section PaddedLine

variable {R ι κ μ : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

abbrev PaddedLineIndex (ι κ μ : Type*) := ((ScalarIndex × ι) ⊕ κ) ⊕ μ

def paddedLinePairing (J : Matrix ι ι R) (K : Matrix κ κ R) (L : Matrix μ μ R) :
    Matrix (PaddedLineIndex ι κ μ) (PaddedLineIndex ι κ μ) R :=
  blockPair (blockPair (flatLineLiftPairing J) K) L

def paddedLineBase (p : Matrix ι ι R)
    (S : Matrix (PaddedLineIndex ι κ μ) (PaddedLineIndex ι κ μ) R) :
    Matrix (PaddedLineIndex ι κ μ) (PaddedLineIndex ι κ μ) R :=
  S*leftBlock (κ:=μ) (leftBlock (κ:=κ) (flatLineBaseProj p))*S

omit [NormedAlgebra ℝ R] [StarModule ℝ R] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] in
omit [ContinuousStar R] in
theorem paddedLinePairing_star (J : Matrix ι ι R) (K : Matrix κ κ R) (L : Matrix μ μ R)
    (hJ : Jᴴ=J) (hK : Kᴴ=K) (hL : Lᴴ=L) :
    (paddedLinePairing J K L)ᴴ=paddedLinePairing J K L := by
  simp [paddedLinePairing,blockPair,Matrix.fromBlocks_conjTranspose,flatLineLiftPairing_star J hJ,hK,hL]

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem paddedLinePairing_sq (J : Matrix ι ι R) (K : Matrix κ κ R) (L : Matrix μ μ R)
    (hJJ : J*J=1) (hKK : K*K=1) (hLL : L*L=1) :
    paddedLinePairing J K L*paddedLinePairing J K L=1 := by
  simp [paddedLinePairing,blockPair,fromBlocks_multiply,flatLineLiftPairing_sq J hJJ,hKK,hLL]

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
omit [ContinuousStar R] in
theorem paddedLineBase_class (p J : Matrix ι ι R) (K : Matrix κ κ R) (L : Matrix μ μ R)
    (S : Matrix (PaddedLineIndex ι κ μ) (PaddedLineIndex ι κ μ) R)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (hK : Kᴴ=K) (hKK : K*K=1) (hL : Lᴴ=L) (hLL : L*L=1)
    (hS : S*S=1) (hSJ : Sᴴ*paddedLinePairing J K L=paddedLinePairing J K L*S)
    (hP : paddedLineBase p S*paddedLineBase p S=paddedLineBase p S)
    (hPJ : (paddedLineBase p S)ᴴ*paddedLinePairing J K L=paddedLinePairing J K L*paddedLineBase p S) :
    Witt.ofData (HermitianFormData.projectionForm (paddedLineBase p S) (paddedLinePairing J K L)
      hP (paddedLinePairing_star J K L hJ hK hL) (paddedLinePairing_sq J K L hJJ hKK hLL) hPJ)=
      Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) := by
  let P₀ := flatLineBaseProj p
  let J₀ := flatLineLiftPairing J
  let P₁ := leftBlock (κ:=κ) P₀
  let J₁ := blockPair J₀ K
  let P₂ := leftBlock (κ:=μ) P₁
  let J₂ := blockPair J₁ L
  have hp₀ : P₀*P₀=P₀ := flatLineBase_sq p hp
  have hj₀ : J₀ᴴ=J₀ := flatLineLiftPairing_star J hJ
  have hjj₀ : J₀*J₀=1 := flatLineLiftPairing_sq J hJJ
  have hpj₀ : P₀ᴴ*J₀=J₀*P₀ := flatLineBase_orthogonal p J hpJ
  have hp₁ : P₁*P₁=P₁ := by simp [P₁,leftBlock,fromBlocks_multiply,hp₀]
  have hj₁ : J₁ᴴ=J₁ := by simp [J₁,blockPair,Matrix.fromBlocks_conjTranspose,hj₀,hK]
  have hjj₁ : J₁*J₁=1 := by simp [J₁,blockPair,fromBlocks_multiply,hjj₀,hKK]
  have hpj₁ : P₁ᴴ*J₁=J₁*P₁ := by simp [P₁,J₁,leftBlock,blockPair,Matrix.fromBlocks_conjTranspose,fromBlocks_multiply,hpj₀]
  have hp₂ : P₂*P₂=P₂ := by simp [P₂,leftBlock,fromBlocks_multiply,hp₁]
  have hj₂ : J₂ᴴ=J₂ := paddedLinePairing_star J K L hJ hK hL
  have hjj₂ : J₂*J₂=1 := paddedLinePairing_sq J K L hJJ hKK hLL
  have hpj₂ : P₂ᴴ*J₂=J₂*P₂ := by simp [P₂,J₂,leftBlock,blockPair,Matrix.fromBlocks_conjTranspose,fromBlocks_multiply,hpj₁]
  have hc₂ := conjugateProjection_class P₂ J₂ S hp₂ hj₂ hjj₂ hpj₂ hS hSJ hP hPJ
  have hc₁ := leftBlock_class P₁ J₁ L hp₁ hj₁ hjj₁ hpj₁ hp₂ hj₂ hjj₂ hpj₂
  have hc₀ := leftBlock_class P₀ J₀ K hp₀ hj₀ hjj₀ hpj₀ hp₁ hj₁ hjj₁ hpj₁
  exact hc₂.trans (hc₁.trans (hc₀.trans (flatLineBase_class p J hp hJ hJJ hpJ)))

omit [NormedAlgebra ℝ R] [StarModule ℝ R] in
omit [ContinuousStar R] in
theorem rational_paddedLineBase_zero (p J : Matrix ι ι R) (K : Matrix κ κ R) (L : Matrix μ μ R)
    (S : Matrix (PaddedLineIndex ι κ μ) (PaddedLineIndex ι κ μ) R)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (hK : Kᴴ=K) (hKK : K*K=1) (hL : Lᴴ=L) (hLL : L*L=1)
    (hS : S*S=1) (hSJ : Sᴴ*paddedLinePairing J K L=paddedLinePairing J K L*S)
    (hP : paddedLineBase p S*paddedLineBase p S=paddedLineBase p S)
    (hPJ : (paddedLineBase p S)ᴴ*paddedLinePairing J K L=paddedLinePairing J K L*paddedLineBase p S)
    (hzero : (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (oneDimForm (paddedLineBase p S) (paddedLinePairing J K L)
      hP (paddedLinePairing_star J K L hJ hK hL) (paddedLinePairing_sq J K L hJJ hKK hLL) hPJ)=0) :
    (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ)=0 := by
  have hh := congrArg (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
    (Witt.flatten R (PaddedLineIndex ι κ μ)).toIntLinearMap) hzero
  rw [TensorProduct.map_tmul,LinearMap.id_apply,map_zero] at hh
  change (1:ℚ) ⊗ₜ[ℤ] Witt.flatten R (PaddedLineIndex ι κ μ)
      (Witt.ofData (oneDimForm (paddedLineBase p S) (paddedLinePairing J K L)
        hP (paddedLinePairing_star J K L hJ hK hL) (paddedLinePairing_sq J K L hJJ hKK hLL) hPJ))=0 at hh
  rw [oneDim_flatten_class,paddedLineBase_class p J K L S hp hJ hJJ hpJ hK hKK hL hLL hS hSJ hP hPJ] at hh
  exact hh

end PaddedLine

end Novikov.BottIndex
