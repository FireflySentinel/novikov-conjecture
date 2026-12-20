module

public import Novikov.BottSupportedLaurent

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct
open Matrix Bost

namespace Novikov.BottIndex
open HermitianFormData

set_option backward.isDefEq.respectTransparency false

section Algebra

variable {K A d e : Type*} [CommRing K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
    [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

omit [StarRing K] [StarRing A] [StarModule K A] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] in
theorem scalarTensor_zero_left (p : Matrix e e A) : scalarTensor (0:Matrix d d K) p=0 := by ext i j; simp

omit [StarRing K] [StarRing A] [StarModule K A] [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] in
theorem scalarTensor_add_left (p q : Matrix d d K) (P : Matrix e e A) :
    scalarTensor (p+q) P=scalarTensor p P+scalarTensor q P := by ext i j; simp [add_smul]

theorem supportProjection_sum_class (p L : Matrix d d K) (P Q J : Matrix e e A)
    (hp : p*p=p) (hL : Lᴴ=L) (hLL : L*L=1) (hpL : pᴴ*L=L*p)
    (hP : P*P=P) (hQ : Q*Q=Q) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hPJ : Pᴴ*J=J*P) (hQJ : Qᴴ*J=J*Q)
    (T : Matrix (d×e) (d×e) A) (hT : T=scalarTensor p P+scalarTensor (1-p) Q)
    (hTT : T*T=T) (hTJ : Tᴴ*scalarTensor L J=scalarTensor L J*T) :
    Witt.ofData (projectionForm T (scalarTensor L J) hTT (by rw [scalarTensor_star,hL,hJ])
      (by rw [← scalarTensor_mul,hLL,hJJ,scalarTensor_one]) hTJ)=
      Witt.ofData ((projectionForm p L hp hL hLL hpL).exteriorProduct (projectionForm P J hP hJ hJJ hPJ))+
      Witt.ofData ((projectionForm (1-p) L (by simp [mul_sub,sub_mul,hp]) hL hLL
        (by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,Matrix.one_mul,hpL,mul_sub,Matrix.mul_one])).exteriorProduct
          (projectionForm Q J hQ hJ hJJ hQJ)) := by
  subst T
  have hpq : p*(1-p)=0 := by rw [mul_sub,Matrix.mul_one,hp,sub_self]
  have hqp : (1-p)*p=0 := by rw [sub_mul,Matrix.one_mul,hp,sub_self]
  have hq : (1-p)*(1-p)=1-p := by simp [mul_sub,sub_mul,hp]
  have hqL : (1-p)ᴴ*L=L*(1-p) := by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,Matrix.one_mul,hpL,mul_sub,Matrix.mul_one]
  rw [HermitianFormData.exteriorProduct_orthogonalProjection hp hL hLL hpL hP hJ hJJ hPJ,
    HermitianFormData.exteriorProduct_orthogonalProjection hq hL hLL hqL hQ hJ hJJ hQJ]
  exact Cut.orthogonalProjectionSum_class _ _ _
    (by rw [← scalarTensor_mul,hp,hP]) (by rw [← scalarTensor_mul,hq,hQ])
    (by rw [← scalarTensor_mul,hpq,scalarTensor_zero_left])
    (by rw [← scalarTensor_mul,hqp,scalarTensor_zero_left])
    (by rw [scalarTensor_star,hL,hJ]) (by rw [← scalarTensor_mul,hLL,hJJ,scalarTensor_one])
    (by rw [scalarTensor_star,← scalarTensor_mul,← scalarTensor_mul,hpL,hPJ])
    (by rw [scalarTensor_star,← scalarTensor_mul,← scalarTensor_mul,hqL,hQJ])

end Algebra

section Reorder

variable {A d : Type*} [Ring A] [Fintype d] [DecidableEq d]

def reorderIndexMatrix (m : ℕ) (X : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) (Matrix d d A))) :
    Matrix (d×(Fin 3×Fin m)) (d×(Fin 3×Fin m)) A :=
  Matrix.reindexRingEquiv A (Equiv.prodComm (Fin 3×Fin m) d)
    (Matrix.comp (Fin 3×Fin m) (Fin 3×Fin m) d d A
      (Matrix.comp (Fin 3) (Fin 3) (Fin m) (Fin m) (Matrix d d A) X))

theorem reorderIndexMatrix_mul (m : ℕ) (X Y : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) (Matrix d d A))) :
    reorderIndexMatrix m (X*Y)=reorderIndexMatrix m X*reorderIndexMatrix m Y := by
  unfold reorderIndexMatrix
  rw [comp_mul_rect,comp_mul_rect,map_mul]

omit [DecidableEq d] in
theorem reorderIndexMatrix_apply (m : ℕ) (X : Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) (Matrix d d A)))
    (i j : d×(Fin 3×Fin m)) : reorderIndexMatrix m X i j=X i.2.1 j.2.1 i.2.2 j.2.2 i.1 j.1 := rfl

end Reorder



section ContinuousIndex

variable {Y R d : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [SMulCommClass ℝ ℂ R] [Fintype d] [DecidableEq d]

local notation "CA" => C(Y,R)
local notation "CK" => C(Y,ℂ)
local notation "D" => Matrix d d CA

local instance : ContinuousStar CA := ⟨by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_star.comp continuous_eval⟩

local instance supportedMatrixTopology : TopologicalSpace D :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing D)))))

local instance : ContinuousStar D := inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)

omit [NormedAlgebra ℝ R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem pairLaurent_sharp_same (J : CA) (a b : Laurent CA) :
    sharpLaurent (J,J) (pairLaurent a b)=pairLaurent (sharpLaurent J a) (sharpLaurent J b) := by
  apply Ell1.ext
  intro g
  apply Prod.ext <;> rfl

omit [StarModule ℝ R] in
theorem reorder_supportedColumn (m : ℕ) (p L : Matrix d d CK) (hp : p*p=p) (hLL : L*L=1) (hpL : pᴴ*L=L*p)
    (J : CA) (a b : Laurent CA) (h : indexAdmissible m (J,J) (pairLaurent a b)) :
    reorderIndexMatrix m (correctedColumn m (scalarSupportLaurent p hp a b)
      (sharpLaurent (scalarCoefficient L J) (scalarSupportLaurent p hp a b)))=
      scalarTensor p (Matrix.comp _ _ _ _ CA (correctedColumn m a (sharpLaurent J a)))+
      scalarTensor (1-p) (Matrix.comp _ _ _ _ CA (correctedColumn m b (sharpLaurent J b))) := by
  let f := scalarSupportHom (A:=CA) p hp
  let P := correctedColumn m (pairLaurent a b) (sharpLaurent (J,J) (pairLaurent a b))
  have hmap := correctedColumn_map f (scalarSupportHom_smul_real p hp) (scalarSupportHom_bound p hp)
    (scalarSupportHom_continuous p hp) m (pairLaurent a b) (sharpLaurent (J,J) (pairLaurent a b)) h
  change f.mapMatrix.mapMatrix P=correctedColumn m (scalarSupportLaurent p hp a b)
    (ringLaurentMap f (scalarSupportHom_bound p hp) (sharpLaurent (J,J) (pairLaurent a b))) at hmap
  rw [pairLaurent_sharp_same] at hmap
  change f.mapMatrix.mapMatrix P=correctedColumn m (scalarSupportLaurent p hp a b)
    (scalarSupportLaurent p hp (sharpLaurent J a) (sharpLaurent J b)) at hmap
  rw [scalarSupportLaurent_sharp p L hp hLL hpL J a b] at hmap
  have h₁ := correctedColumn_map (RingHom.fst CA CA) (fun _ _ => rfl) fstBound
    (Ell1.continuous_of_bounded (RingHom.fst CA CA).toAddMonoidHom fstBound) m
    (pairLaurent a b) (sharpLaurent (J,J) (pairLaurent a b)) h
  change (RingHom.fst CA CA).mapMatrix.mapMatrix P=correctedColumn m
      (ringLaurentMap (RingHom.fst CA CA) fstBound (pairLaurent a b))
      (ringLaurentMap (RingHom.fst CA CA) fstBound (sharpLaurent (J,J) (pairLaurent a b))) at h₁
  rw [pairLaurent_sharp_same,pairLaurent_fst,pairLaurent_fst] at h₁
  have h₂ := correctedColumn_map (RingHom.snd CA CA) (fun _ _ => rfl) sndBound
    (Ell1.continuous_of_bounded (RingHom.snd CA CA).toAddMonoidHom sndBound) m
    (pairLaurent a b) (sharpLaurent (J,J) (pairLaurent a b)) h
  change (RingHom.snd CA CA).mapMatrix.mapMatrix P=correctedColumn m
      (ringLaurentMap (RingHom.snd CA CA) sndBound (pairLaurent a b))
      (ringLaurentMap (RingHom.snd CA CA) sndBound (sharpLaurent (J,J) (pairLaurent a b))) at h₂
  rw [pairLaurent_sharp_same,pairLaurent_snd,pairLaurent_snd] at h₂
  rw [← hmap,← h₁,← h₂]
  ext i j : 1
  change (p i.1 j.1 • (P i.2.1 j.2.1 i.2.2 j.2.2).1+(1-p) i.1 j.1 • (P i.2.1 j.2.1 i.2.2 j.2.2).2)=_
  rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R] in
theorem reorder_supportedPairing (m : ℕ) (L : Matrix d d CK) (J : CA) :
    reorderIndexMatrix m (Cut.signedPairing (diag m (scalarCoefficient L J)))=
      scalarTensor L (Matrix.comp _ _ _ _ CA (Cut.signedPairing (diag m J))) := by
  ext ⟨i,s,k⟩ ⟨j,t,l⟩
  by_cases hst : s=t
  · subst t
    by_cases hkl : k=l
    · subst l
      fin_cases s <;> simp [reorderIndexMatrix_apply,Cut.signedPairing,diag,Matrix.comp_apply,scalarCoefficient,smul_neg]
    · fin_cases s <;> simp [reorderIndexMatrix_apply,Cut.signedPairing,diag,Matrix.comp_apply,hkl]
  · simp [reorderIndexMatrix_apply,Cut.signedPairing,diag,Matrix.comp_apply,hst]



def flatIndexPairing (m : ℕ) (J : CA) : Matrix (Fin 3×Fin m) (Fin 3×Fin m) CA :=
  Matrix.comp _ _ _ _ CA (Cut.signedPairing (diag m J))

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem flatIndexPairing_star (m : ℕ) (J : CA) (hJ : star J=J) :
    (flatIndexPairing m J)ᴴ=flatIndexPairing m J :=
  congrArg (Matrix.comp (Fin 3) (Fin 3) (Fin m) (Fin m) CA) (Cut.signedPairing_star _ (diag_star m J hJ))

omit [CompactSpace Y] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R] in
theorem flatIndexPairing_sq (m : ℕ) (J : CA) (hJJ : J*J=1) :
    flatIndexPairing m J*flatIndexPairing m J=1 := by
  unfold flatIndexPairing
  rw [← comp_mul_rect,Cut.signedPairing_sq _ (diag_sq m J hJJ),Matrix.comp_one]

omit [SMulCommClass ℝ ℂ R] in
theorem flattenIndexForm_pairing (m : ℕ) (J : CA) (hJ : star J=J) (hJJ : J*J=1) (a : Laurent CA)
    (ha : indexAdmissible m J a) :
    let P := (finiteIndexForm m J hJ hJJ a ha).flatten
    P.gram=flatIndexPairing m J*P.projection ∧ P.inverse=P.projection*flatIndexPairing m J := by
  dsimp only
  constructor
  · change Matrix.comp _ _ _ _ CA (Cut.signedPairing (diag m J)*_)=_
    rw [comp_mul_rect]; rfl
  · change Matrix.comp _ _ _ _ CA (_*Cut.signedPairing (diag m J))=_
    rw [comp_mul_rect]; rfl

theorem supportedIndexForm_class (m : ℕ) (p L : Matrix d d CK) (hp : p*p=p) (hL : Lᴴ=L) (hLL : L*L=1) (hpL : pᴴ*L=L*p)
    (J : CA) (hJ : star J=J) (hJJ : J*J=1)
    (a b : Laurent CA) (ha : indexAdmissible m J a) (hb : indexAdmissible m J b)
    (h : indexAdmissible m (J,J) (pairLaurent a b))
    (hc : indexAdmissible m (scalarCoefficient L J) (scalarSupportLaurent p hp a b)) :
    Witt.flatten CA d (Witt.flatten D (Fin m) (Witt.ofData (finiteIndexForm m (scalarCoefficient L J)
      (by change (scalarCoefficient L J)ᴴ=_; rw [scalarCoefficient_star,hL,hJ])
      (by rw [← scalarCoefficient_mul,hLL,hJJ,scalarCoefficient_one]) (scalarSupportLaurent p hp a b) hc)))=
    Witt.ofData ((projectionForm p L hp hL hLL hpL).exteriorProduct (finiteIndexForm m J hJ hJJ a ha).flatten)+
      Witt.ofData ((projectionForm (1-p) L (by simp [mul_sub,sub_mul,hp]) hL hLL
        (by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,Matrix.one_mul,hpL,mul_sub,Matrix.mul_one])).exteriorProduct
          (finiteIndexForm m J hJ hJJ b hb).flatten) := by
  let J₀ := flatIndexPairing m J
  let J₁ := scalarTensor L J₀
  have hJ₀ : J₀ᴴ=J₀ := flatIndexPairing_star m J hJ
  have hJJ₀ : J₀*J₀=1 := flatIndexPairing_sq m J hJJ
  have hJ₁ : J₁ᴴ=J₁ := by rw [scalarTensor_star,hL,hJ₀]
  have hJJ₁ : J₁*J₁=1 := by rw [← scalarTensor_mul,hLL,hJJ₀,scalarTensor_one]
  let P := (finiteIndexForm m J hJ hJJ a ha).flatten
  let Q := (finiteIndexForm m J hJ hJJ b hb).flatten
  let F := finiteIndexForm m (scalarCoefficient L J)
      (show (scalarCoefficient L J)ᴴ=scalarCoefficient L J by rw [scalarCoefficient_star,hL,hJ])
      (show scalarCoefficient L J*scalarCoefficient L J=1 by rw [← scalarCoefficient_mul,hLL,hJJ,scalarCoefficient_one])
      (scalarSupportLaurent p hp a b) hc
  let T := (F.flatten.flatten).reindex (Equiv.prodComm (Fin 3×Fin m) d)
  obtain ⟨hPg,hPi⟩ := flattenIndexForm_pairing m J hJ hJJ a ha
  obtain ⟨hQg,hQi⟩ := flattenIndexForm_pairing m J hJ hJJ b hb
  have hPj : P.projectionᴴ*J₀=J₀*P.projection := by
    have h := P.gram_selfAdjoint
    change P.gram=J₀*P.projection at hPg
    rwa [hPg,Matrix.conjTranspose_mul,hJ₀] at h
  have hQj : Q.projectionᴴ*J₀=J₀*Q.projection := by
    have h := Q.gram_selfAdjoint
    change Q.gram=J₀*Q.projection at hQg
    rwa [hQg,Matrix.conjTranspose_mul,hJ₀] at h
  have hTp : T.projection=scalarTensor p P.projection+scalarTensor (1-p) Q.projection :=
    reorder_supportedColumn m p L hp hLL hpL J a b h
  have hTg : T.gram=J₁*T.projection := by
    change reorderIndexMatrix m (Cut.signedPairing (diag m (scalarCoefficient L J))*F.projection)=_
    rw [reorderIndexMatrix_mul,reorder_supportedPairing]
    rfl
  have hTi : T.inverse=T.projection*J₁ := by
    change reorderIndexMatrix m (F.projection*Cut.signedPairing (diag m (scalarCoefficient L J)))=_
    rw [reorderIndexMatrix_mul,reorder_supportedPairing]
    rfl
  have hTj : T.projectionᴴ*J₁=J₁*T.projection := by
    have h := T.gram_selfAdjoint
    rwa [hTg,Matrix.conjTranspose_mul,hJ₁] at h
  have heP : projectionForm P.projection J₀ P.projection_sq hJ₀ hJJ₀ hPj=P :=
    HermitianFormData.ext' rfl hPg.symm hPi.symm
  have heQ : projectionForm Q.projection J₀ Q.projection_sq hJ₀ hJJ₀ hQj=Q :=
    HermitianFormData.ext' rfl hQg.symm hQi.symm
  have heT : projectionForm T.projection J₁ T.projection_sq hJ₁ hJJ₁ hTj=T :=
    HermitianFormData.ext' rfl hTg.symm hTi.symm
  have hc := supportProjection_sum_class p L P.projection Q.projection J₀ hp hL hLL hpL
    P.projection_sq Q.projection_sq hJ₀ hJJ₀ hPj hQj T.projection hTp T.projection_sq hTj
  rw [heP,heQ,heT] at hc
  change Witt.flatten CA d (Witt.flatten D (Fin m) (Witt.ofData F))=_
  rw [Witt.flatten_ofData,Witt.flatten_ofData,← Witt.ofData_reindex _ (Equiv.prodComm (Fin 3×Fin m) d)]
  exact hc



section One

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]

omit [StarModule ℝ A] in
theorem indexAdmissible_one (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1) :
    indexAdmissible m J 1 := by
  unfold indexAdmissible
  rw [sharpLaurent_one J hJJ,compressedColumn_one]
  change 4*‖(endpointReference m J hJ hJJ).projection-
    (endpointReference m J hJ hJJ).projection*(endpointReference m J hJ hJJ).projection‖<1
  rw [(endpointReference m J hJ hJJ).projection_sq,sub_self,norm_zero,mul_zero]
  norm_num

theorem finiteIndexForm_one (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (ha : indexAdmissible m J 1) : finiteIndexForm m J hJ hJJ 1 ha=endpointReference m J hJ hJJ := by
  apply HermitianFormData.ext'
  · change correctedColumn m 1 (sharpLaurent J 1)=_
    rw [sharpLaurent_one J hJJ,correctedColumn_one m J hJ hJJ]
  · change Cut.signedPairing (diag m J)*correctedColumn m 1 (sharpLaurent J 1)=_
    rw [sharpLaurent_one J hJJ,correctedColumn_one m J hJ hJJ]
    rfl
  · change correctedColumn m 1 (sharpLaurent J 1)*Cut.signedPairing (diag m J)=_
    rw [sharpLaurent_one J hJJ,correctedColumn_one m J hJ hJJ]
    rfl

end One

omit [NormedAlgebra ℝ R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R] in
theorem scalarSupportLaurent_one (p : Matrix d d CK) (hp : p*p=p) : scalarSupportLaurent p hp (1:Laurent CA) 1=1 := by
  have h : pairLaurent (1:Laurent CA) (1:Laurent CA)=1 := by
    apply Ell1.ext
    intro g
    simp only [pairLaurent_apply,Ell1.one_apply]
    split_ifs <;> rfl
  rw [scalarSupportLaurent,h,map_one]

theorem supportedIndexClass (m : ℕ) (p L : Matrix d d CK) (hp : p*p=p) (hL : Lᴴ=L) (hLL : L*L=1) (hpL : pᴴ*L=L*p)
    (J : CA) (hJ : star J=J) (hJJ : J*J=1)
    (a b : Laurent CA) (ha : indexAdmissible m J a) (hb : indexAdmissible m J b)
    (h : indexAdmissible m (J,J) (pairLaurent a b))
    (hc : indexAdmissible m (scalarCoefficient L J) (scalarSupportLaurent p hp a b)) :
    Witt.flatten CA d (finiteIndexClass m (scalarCoefficient L J)
      (by change (scalarCoefficient L J)ᴴ=_; rw [scalarCoefficient_star,hL,hJ])
      (by rw [← scalarCoefficient_mul,hLL,hJJ,scalarCoefficient_one]) (scalarSupportLaurent p hp a b) hc)=
      Witt.exterior (projectionForm p L hp hL hLL hpL) (finiteIndexClass m J hJ hJJ a ha)+
      Witt.exterior (projectionForm (1-p) L (by simp [mul_sub,sub_mul,hp]) hL hLL
        (by rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,sub_mul,Matrix.one_mul,hpL,mul_sub,Matrix.mul_one]))
        (finiteIndexClass m J hJ hJJ b hb) := by
  let L₀ := scalarCoefficient L J
  have hL₀ : L₀ᴴ=L₀ := by rw [scalarCoefficient_star,hL,hJ]
  have hLL₀ : L₀*L₀=1 := by rw [← scalarCoefficient_mul,hLL,hJJ,scalarCoefficient_one]
  have h₀ := indexAdmissible_one m J hJ hJJ
  have hpair : pairLaurent (1:Laurent CA) (1:Laurent CA)=1 := by
    apply Ell1.ext
    intro g
    simp only [pairLaurent_apply,Ell1.one_apply]
    split_ifs <;> rfl
  have h₁ : indexAdmissible m (J,J) (pairLaurent 1 1) := by
    rw [hpair]
    exact indexAdmissible_one m (J,J) (Prod.ext hJ hJ) (Prod.ext hJJ hJJ)
  have h₂ : indexAdmissible m L₀ (scalarSupportLaurent p hp (1:Laurent CA) 1) := by
    rw [scalarSupportLaurent_one]
    exact indexAdmissible_one m L₀ hL₀ hLL₀
  have he := supportedIndexForm_class m p L hp hL hLL hpL J hJ hJJ a b ha hb h hc
  have he₀ := supportedIndexForm_class m p L hp hL hLL hpL J hJ hJJ 1 1 h₀ h₀ h₁ h₂
  have hEq₀ : finiteIndexForm m L₀ hL₀ hLL₀ (scalarSupportLaurent p hp (1:Laurent CA) 1) h₂=
      endpointReference m L₀ hL₀ hLL₀ := by
    have hz := indexAdmissible_one m L₀ hL₀ hLL₀
    calc
      _ = finiteIndexForm m L₀ hL₀ hLL₀ 1 hz := by
        apply HermitianFormData.ext' <;>
          simp only [finiteIndexForm,HermitianFormData.projectionForm,scalarSupportLaurent_one]
      _ = _ := finiteIndexForm_one m L₀ hL₀ hLL₀ hz
  change Witt.flatten CA d (Witt.flatten D (Fin m)
    (Witt.ofData (finiteIndexForm m L₀ hL₀ hLL₀ (scalarSupportLaurent p hp (1:Laurent CA) 1) h₂)))=_ at he₀
  rw [hEq₀,finiteIndexForm_one m J hJ hJJ h₀] at he₀
  unfold finiteIndexClass
  simp only [map_sub,Witt.flatten_ofData,Witt.exterior_ofData] at he he₀ ⊢
  rw [he,he₀]
  abel

end ContinuousIndex

end Novikov.BottIndex
