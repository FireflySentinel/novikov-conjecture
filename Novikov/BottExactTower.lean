module

public import Novikov.BottCoordinateReduction

@[expose] public section

noncomputable section

open scoped Classical Matrix unitInterval Matrix.Norms.Operator
open Matrix

namespace Novikov.Cut

open BottPeriodicity HermitianFormData

variable {R ι G : Type*} [Group G] [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
  [StarModule ℂ R] [ContinuousStar R] [NormedStarGroup R] [Fintype ι] [DecidableEq ι]

omit [NormedStarGroup R] in
omit [Group G] [ContinuousStar R] in
theorem sphereTower_exact_idem (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) :
    ∀ n (x : Sigma n), sphereTower J p z m 0 n x * sphereTower J p z m 0 n x =
      sphereTower J p z m 0 n x := by
  intro n
  induction n with
  | zero => intro x; exact hp
  | succ n ih =>
    intro x
    let P := sphereTower J p z m 0 n (fun k=>x k.castSucc)
    let L := blockPairing J n
    let f := Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) R
    let F := sphereCutStage L P (fun i=>z (original n i)) (n+1) m 0 (x (Fin.last n))
    have hF : F*F=F := by
      unfold F
      cases x (Fin.last n) using OnePoint.rec with
      | infty => exact scalarThird_idem
      | coe a =>
        have hδ : 0 < delta m := by unfold delta; positivity
        have hp' : P*P=P := ih _
        have hpJ' : Pᴴ*L=L*P := sphereTower_orthogonal hJ hJJ hpJ z hJpos m 0 n _
        let f := cutStage L P
          (fun i=>chi (delta m) (a.2-(0:I).val*gap (z (original n i)) (n+1)))
          (fun i=>eta (delta m) (a.2-(0:I).val*gap (z (original n i)) (n+1))) a.1
        change f*f=f
        unfold f
        rw [show (0:I).val = 0 from rfl]
        simp only [zero_mul,sub_zero]
        rw [cutStage_constant_exact P L hp' (blockPairing_sq hJJ n) hpJ' hδ]
        unfold cutProjection
        apply Column.proj_mul_self
    change f F * f F = f F
    rw [← map_mul,hF]

def exactTowerProjection (p J : Matrix ι ι R) (hJJ : J*J=1) (z : ι→EFin G)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Matrix (IndexCopies ι n) (IndexCopies ι n) C(Sigma n,R) :=
  fun i k => ⟨fun x=>sphereTower J p z m 0 n x i k,
    ((continuous_sphereTower J p hJJ z hm n).comp (continuous_const.prodMk continuous_id)).matrix_elem i k⟩

omit [NormedStarGroup R] in
omit [Group G] in
theorem exactTowerProjection_idem (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    exactTowerProjection p J hJJ z hm n * exactTowerProjection p J hJJ z hm n =
      exactTowerProjection p J hJJ z hm n := by
  ext i k x
  simpa [exactTowerProjection,Matrix.mul_apply] using congrArg
    (fun M : Matrix (IndexCopies ι n) (IndexCopies ι n) R=>M i k)
    (sphereTower_exact_idem p J hp hJ hJJ hpJ z hJpos hm n x)

def towerConstantMatrix {n : ℕ} (a : Matrix (IndexCopies ι n) (IndexCopies ι n) R) :
    Matrix (IndexCopies ι n) (IndexCopies ι n) C(Sigma n,R) :=
  a.map (constantStar (Sigma n) R)

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [NormedStarGroup R] [Fintype ι] [DecidableEq ι] in
theorem towerConstantMatrix_star {n : ℕ} {a : Matrix (IndexCopies ι n) (IndexCopies ι n) R}
    (ha : aᴴ=a) : (towerConstantMatrix a)ᴴ=towerConstantMatrix a := by
  unfold towerConstantMatrix
  rw [← HermitianFormData.map_conjTranspose,ha]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [NormedStarGroup R] in
theorem towerConstantMatrix_sq {n : ℕ} {a : Matrix (IndexCopies ι n) (IndexCopies ι n) R}
    (ha : a*a=1) : towerConstantMatrix a*towerConstantMatrix a=1 := by
  unfold towerConstantMatrix
  rw [← Matrix.map_mul,ha]
  ext i j x
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

omit [NormedStarGroup R] in
omit [Group G] in
theorem exactTowerProjection_orthogonal (p J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (exactTowerProjection p J hJJ z hm n)ᴴ * towerConstantMatrix (blockPairing J n) =
      towerConstantMatrix (blockPairing J n)*exactTowerProjection p J hJJ z hm n := by
  ext i k x
  simpa [exactTowerProjection,towerConstantMatrix,Matrix.conjTranspose_apply,ContinuousMap.star_apply,Matrix.mul_apply] using
    congrArg (fun M : Matrix (IndexCopies ι n) (IndexCopies ι n) R=>M i k)
      (sphereTower_orthogonal hJ hJJ hpJ z hJpos m 0 n x)

def exactTowerForm (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    HermitianFormData C(Sigma n,R) (IndexCopies ι n) :=
  projectionForm (exactTowerProjection p J hJJ z hm n) (towerConstantMatrix (blockPairing J n))
    (exactTowerProjection_idem p J hp hJ hJJ hpJ z hJpos hm n)
    (towerConstantMatrix_star (blockPairing_star hJ n)) (towerConstantMatrix_sq (blockPairing_sq hJJ n))
    (exactTowerProjection_orthogonal p J hJ hJJ hpJ z hJpos hm n)

omit [NormedStarGroup R] [Group G] in
theorem exactTowerForm_base (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) :
    exactTowerForm p J hp hJ hJJ hpJ z hJpos hm 0 =
      (projectionForm p J hp hJ hJJ hpJ).map (constantStar (Sigma 0) R) := by
  apply HermitianFormData.ext'
  · rfl
  · change towerConstantMatrix (n:=0) J * towerConstantMatrix (n:=0) p = _
    unfold towerConstantMatrix
    exact Matrix.map_mul.symm
  · change towerConstantMatrix (n:=0) p * towerConstantMatrix (n:=0) J = _
    unfold towerConstantMatrix
    exact Matrix.map_mul.symm

theorem exactStageForm_join_projection (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    let P := exactTowerProjection p J hJJ z hm n
    let L := towerConstantMatrix (blockPairing J n)
    let hp' := exactTowerProjection_idem p J hp hJ hJJ hpJ z hJpos hm n
    let hL := towerConstantMatrix_star (blockPairing_star hJ n)
    let hLL := towerConstantMatrix_sq (blockPairing_sq hJJ n)
    let hpL := exactTowerProjection_orthogonal p J hJ hJJ hpJ z hJpos hm n
    (exactStageForm P L hp' hL hLL hpL (by unfold delta; positivity : 0 < delta m)).projection.map (joinStar n) =
      exactTowerProjection p J hJJ z hm (n+1) := by
  dsimp only
  ext ⟨s,i⟩ ⟨q,k⟩ x
  let xn : Sigma n := fun j=>x j.castSucc
  let P := sphereTower J p z m 0 n xn
  let L := blockPairing J n
  let y := x (Fin.last n)
  have hp' : P*P=P := sphereTower_exact_idem p J hp hJ hJJ hpJ z hJpos hm n xn
  have hpL' : Pᴴ*L=L*P := sphereTower_orthogonal hJ hJJ hpJ z hJpos m 0 n xn
  have he := exactStage_projection_eval (fun i=>z (original n i)) P L hp'
    (blockPairing_star hJ n) (blockPairing_sq hJJ n) hpL' (n+1) hm y
  have hEntry := congrArg (fun M : Matrix (Fin 3×IndexCopies ι n) (Fin 3×IndexCopies ι n) R =>
      M (s,i) (q,k)) he
  simp only [exactStageForm,splitProjectionForm,projectionForm,Matrix.map_apply,joinStar_apply,
    Matrix.add_apply,scalarTensor_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply',
    scalarLineFamily,liftedMatrix_apply,Matrix.sub_apply,ContinuousMap.sub_apply,
    exactTowerProjection,ContinuousMap.coe_mk,sphereTower,Matrix.comp_apply]
  simp only [exactStageForm,splitProjectionForm,projectionForm,Matrix.map_apply,evaluationStar_apply,
    Matrix.add_apply,scalarTensor_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply',
    scalarLineFamily,liftedMatrix_apply,Matrix.sub_apply,ContinuousMap.sub_apply,Matrix.comp_apply] at hEntry
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk]
  have hOne : (((1 : Matrix (IndexCopies ι n) (IndexCopies ι n) C(Sphere,C(Sigma n,R))) i k) y) xn =
      (1 : Matrix (IndexCopies ι n) (IndexCopies ι n) R) i k := by
    by_cases hik : i=k <;> simp [Matrix.one_apply,hik]
  change _ + _ • ((((1 : Matrix (IndexCopies ι n) (IndexCopies ι n) C(Sphere,C(Sigma n,R))) i k) y) xn - _) = _
  rw [hOne]
  have hOne' : ((1 : Matrix (IndexCopies ι n) (IndexCopies ι n) C(Sphere,R)) i k) y =
      (1 : Matrix (IndexCopies ι n) (IndexCopies ι n) R) i k := by
    by_cases hik : i=k <;> simp [Matrix.one_apply,hik]
  rw [hOne'] at hEntry
  exact hEntry

omit [StarModule ℂ R] [Fintype ι] [DecidableEq ι] in
theorem joined_exactStagePairing (J : Matrix ι ι R) (n : ℕ) :
    (scalarTensor scalarPairingFamily (liftedMatrix (towerConstantMatrix (blockPairing J n)))).map
      (joinStar (R:=R) n) = towerConstantMatrix (blockPairing J (n+1)) := by
  ext ⟨s,i⟩ ⟨q,k⟩ x
  simp only [Matrix.map_apply,joinStar_apply,scalarTensor_apply,ContinuousMap.smul_apply',
    liftedMatrix_apply,towerConstantMatrix,constantStar_apply,scalarPairingFamily,signedPairing,
    blockPairing,Matrix.comp_apply]
  fin_cases s <;> fin_cases q <;> simp

def towerReferenceProjection (n : ℕ) : Matrix (IndexCopies ι (n+1)) (IndexCopies ι (n+1)) R :=
  Matrix.comp _ _ _ _ _ (Column.third (Matrix (IndexCopies ι n) (IndexCopies ι n) R))

omit [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R] [NormedStarGroup R] in
theorem towerReferenceProjection_idem (n : ℕ) :
    towerReferenceProjection (ι:=ι) (R:=R) n*towerReferenceProjection n=towerReferenceProjection n := by
  change (Matrix.compRingEquiv _ _ _) _ * (Matrix.compRingEquiv _ _ _) _ = (Matrix.compRingEquiv _ _ _) _
  rw [← map_mul, scalarThird_idem]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [ContinuousStar R] [NormedStarGroup R] in
theorem towerReferenceProjection_orthogonal (J : Matrix ι ι R) (n : ℕ) :
    (towerReferenceProjection (ι:=ι) (R:=R) n)ᴴ * blockPairing J (n+1) =
      blockPairing J (n+1) * towerReferenceProjection n := by
  let f := Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) R
  change (f _)ᴴ * f _ = f _ * f _
  change f (star (Column.third (Matrix (IndexCopies ι n) (IndexCopies ι n) R))) * f _ = f _ * f _
  rw [← map_mul,← map_mul]
  exact congrArg f (third_orthogonal (blockPairing J n))

def towerReferenceForm (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1) (n : ℕ) :
    HermitianFormData R (IndexCopies ι (n+1)) :=
  projectionForm (towerReferenceProjection n) (blockPairing J (n+1))
    (towerReferenceProjection_idem n) (blockPairing_star hJ (n+1))
    (blockPairing_sq hJJ (n+1)) (towerReferenceProjection_orthogonal J n)

theorem joined_exactStageReference (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1) (n : ℕ) :
    (exactStageReference (towerConstantMatrix (blockPairing J n))
      (towerConstantMatrix_star (blockPairing_star hJ n))
      (towerConstantMatrix_sq (blockPairing_sq hJJ n))).map (joinStar n) =
    (towerReferenceForm J hJ hJJ n).map (constantStar (Sigma (n+1)) R) := by
  have hP : (scalarTensor (Column.third C(Sphere,ℂ))
      (1 : Matrix (IndexCopies ι n) (IndexCopies ι n) C(Sphere,C(Sigma n,R)))).map
        (joinStar n) = towerConstantMatrix (towerReferenceProjection (ι:=ι) (R:=R) n) := by
    ext ⟨s,i⟩ ⟨q,k⟩ x
    simp only [Matrix.map_apply,joinStar_apply,scalarTensor_apply,ContinuousMap.smul_apply',
      towerConstantMatrix,constantStar_apply,towerReferenceProjection,Matrix.comp_apply]
    fin_cases s <;> fin_cases q <;> by_cases h : i=k <;> simp [Column.third,Matrix.single,Matrix.one_apply,h]
  have hL := joined_exactStagePairing J n
  apply HermitianFormData.ext'
  · exact hP
  · change Matrix.map (_ * _) (joinStar (R:=R) n) = Matrix.map (_ * _) (constantStar (Sigma (n+1)) R)
    rw [Matrix.map_mul,Matrix.map_mul,hP,hL]
    rfl
  · change Matrix.map (_ * _) (joinStar (R:=R) n) = Matrix.map (_ * _) (constantStar (Sigma (n+1)) R)
    rw [Matrix.map_mul,Matrix.map_mul,hP,hL]
    rfl

theorem joined_exactStageForm (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) (n : ℕ) :
    let P := exactTowerProjection p J hJJ z hm n
    let L := towerConstantMatrix (blockPairing J n)
    let hp' := exactTowerProjection_idem p J hp hJ hJJ hpJ z hJpos hm n
    let hL := towerConstantMatrix_star (blockPairing_star hJ n)
    let hLL := towerConstantMatrix_sq (blockPairing_sq hJJ n)
    let hpL := exactTowerProjection_orthogonal p J hJ hJJ hpJ z hJpos hm n
    (exactStageForm P L hp' hL hLL hpL (by unfold delta; positivity : 0 < delta m)).map (joinStar n) =
      exactTowerForm p J hp hJ hJJ hpJ z hJpos hm (n+1) := by
  dsimp only
  have hP := exactStageForm_join_projection p J hp hJ hJJ hpJ z hJpos hm n
  dsimp only at hP
  have hL := joined_exactStagePairing J n
  apply HermitianFormData.ext'
  · exact hP
  · change Matrix.map (_ * _) (joinStar (R:=R) n) = _ * _
    rw [Matrix.map_mul,hL]
    exact congrArg (fun c=>towerConstantMatrix (blockPairing J (n+1))*c) hP
  · change Matrix.map (_ * _) (joinStar (R:=R) n) = _ * _
    rw [Matrix.map_mul,hL]
    exact congrArg (fun c=>c*towerConstantMatrix (blockPairing J (n+1))) hP

theorem exactTowerClass_step (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) (n : ℕ) (hδ : 0 < delta m) :
    Witt.ofData (exactTowerForm p J hp hJ hJJ hpJ z hJpos hm (n+1)) -
      Witt.map (constantStar (Sigma (n+1)) R) (Witt.ofData (towerReferenceForm J hJ hJJ n)) =
      betaStep n hδ (Witt.ofData (exactTowerForm p J hp hJ hJJ hpJ z hJpos hm n)) := by
  have h := exactStageClass (exactTowerProjection p J hJJ z hm n) (towerConstantMatrix (blockPairing J n))
    (exactTowerProjection_idem p J hp hJ hJJ hpJ z hJpos hm n)
    (towerConstantMatrix_star (blockPairing_star hJ n)) (towerConstantMatrix_sq (blockPairing_sq hJJ n))
    (exactTowerProjection_orthogonal p J hJ hJJ hpJ z hJpos hm n) hδ
  have he := congrArg (Witt.map (joinStar n)) h
  rw [map_sub,Witt.map_ofData,Witt.map_ofData,joined_exactStageForm p J hp hJ hJJ hpJ z hJpos hm n,
    joined_exactStageReference J hJ hJJ n,← Witt.map_ofData] at he
  exact he

theorem exactTowerClass (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m) (hδ : 0 < delta m) (n : ℕ) :
    fullyReduced n (Witt.ofData (exactTowerForm p J hp hJ hJJ hpJ z hJpos hm n)) =
      betaIteration hδ n (Witt.ofData (projectionForm p J hp hJ hJJ hpJ)) := by
  induction n with
  | zero =>
    rw [exactTowerForm_base,← Witt.map_ofData]
    rfl
  | succ n ih =>
    have h := congrArg (fullyReduced (R:=R) (n+1)) (exactTowerClass_step p J hp hJ hJJ hpJ z hJpos hm n hδ)
    rw [map_sub,fullyReduced_constant (Nat.succ_pos _),sub_zero,fullyReduced_beta,ih] at h
    exact h

end Novikov.Cut
