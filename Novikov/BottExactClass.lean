module

public import Novikov.BottSplit
public import Novikov.BottPeriodicity
public import Novikov.BottContinuity

@[expose] public section

noncomputable section

open scoped Classical Matrix unitInterval
open Matrix

namespace Novikov.Cut

open BottPeriodicity HermitianFormData

variable {R ι : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
  [ContinuousStar R] [Fintype ι] [DecidableEq ι]

def liftedMatrix (p : Matrix ι ι R) : Matrix ι ι C(Sphere,R) :=
  p.map (constantStar Sphere R)

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [Fintype ι] [DecidableEq ι] in
@[simp] theorem liftedMatrix_apply (p : Matrix ι ι R) (i k : ι) (x : Sphere) :
    liftedMatrix p i k x = p i k := rfl

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [DecidableEq ι] in
theorem liftedMatrix_mul (p q : Matrix ι ι R) :
    liftedMatrix (p*q) = liftedMatrix p * liftedMatrix q := by unfold liftedMatrix; rw [Matrix.map_mul]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [Fintype ι] in
theorem liftedMatrix_one : liftedMatrix (1 : Matrix ι ι R) = 1 := by ext i j x; by_cases h : i=j <;> simp [liftedMatrix,Matrix.one_apply,h]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [Fintype ι] [DecidableEq ι] in
theorem liftedMatrix_star (p : Matrix ι ι R) :
    liftedMatrix pᴴ = (liftedMatrix p)ᴴ := HermitianFormData.map_conjTranspose _ _

def exactStageForm (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) {δ : ℝ} (hδ : 0 < δ) :
    HermitianFormData C(Sphere,R) (Fin 3×ι) :=
  splitProjectionForm (scalarLineFamily hδ) (Column.third C(Sphere,ℂ)) scalarPairingFamily
    (liftedMatrix p) (liftedMatrix J) (scalarLineFamily_idem hδ) scalarThird_idem
    scalarPairingFamily_star scalarPairingFamily_sq (scalarLineFamily_orthogonal hδ) (third_orthogonal 1)
    (by rw [← liftedMatrix_mul,hp])
    (by rw [← liftedMatrix_star,hJ])
    (by rw [← liftedMatrix_mul,hJJ,liftedMatrix_one])
    (by rw [← liftedMatrix_star,← liftedMatrix_mul,← liftedMatrix_mul,hpJ])

def exactStageReference (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1) :
    HermitianFormData C(Sphere,R) (Fin 3×ι) :=
  projectionForm (scalarTensor (Column.third C(Sphere,ℂ)) (1 : Matrix ι ι C(Sphere,R)))
    (scalarTensor scalarPairingFamily (liftedMatrix J))
    (by rw [← scalarTensor_mul,scalarThird_idem,mul_one])
    (by rw [scalarTensor_star,scalarPairingFamily_star,← liftedMatrix_star,hJ])
    (by rw [← scalarTensor_mul,scalarPairingFamily_sq,← liftedMatrix_mul,hJJ,liftedMatrix_one,scalarTensor_one])
    (tensor_orthogonal (third_orthogonal 1) (by simp))

theorem exactStageClass (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) {δ : ℝ} (hδ : 0 < δ) :
    Witt.ofData (exactStageForm p J hp hJ hJJ hpJ hδ) - Witt.ofData (exactStageReference J hJ hJJ) =
      betaExterior R hδ (Witt.ofData (projectionForm p J hp hJ hJJ hpJ)) := by
  have hlp : liftedMatrix p * liftedMatrix p = liftedMatrix p := by rw [← liftedMatrix_mul,hp]
  have hlJ : (liftedMatrix J)ᴴ = liftedMatrix J := by rw [← liftedMatrix_star,hJ]
  have hlJJ : liftedMatrix J * liftedMatrix J = 1 := by rw [← liftedMatrix_mul,hJJ,liftedMatrix_one]
  have hlpJ : (liftedMatrix p)ᴴ * liftedMatrix J = liftedMatrix J * liftedMatrix p := by
    rw [← liftedMatrix_star,← liftedMatrix_mul,← liftedMatrix_mul,hpJ]
  have href : exactStageReference J hJ hJJ =
      splitProjectionForm (Column.third C(Sphere,ℂ)) (Column.third C(Sphere,ℂ)) scalarPairingFamily
        (liftedMatrix p) (liftedMatrix J) scalarThird_idem scalarThird_idem scalarPairingFamily_star
        scalarPairingFamily_sq (third_orthogonal 1) (third_orthogonal 1) hlp hlJ hlJJ hlpJ :=
    (splitProjectionForm_reference _ _ _ _ _ _ _ _ hlp hlJ hlJJ hlpJ).symm
  rw [href,exactStageForm]
  rw [splitProjectionForm_class (scalarLineFamily hδ) (Column.third C(Sphere,ℂ))
    scalarPairingFamily (liftedMatrix p) (liftedMatrix J) (scalarLineFamily_idem hδ)
    scalarThird_idem scalarPairingFamily_star scalarPairingFamily_sq
    (scalarLineFamily_orthogonal hδ) (third_orthogonal 1) hlp hlJ hlJJ hlpJ]
  change Witt.ofData ((lineForm hδ).exteriorProduct (projectionForm (liftedMatrix p) (liftedMatrix J) hlp hlJ hlJJ hlpJ)) -
    Witt.ofData (scalarReferenceForm.exteriorProduct (projectionForm (liftedMatrix p) (liftedMatrix J) hlp hlJ hlJJ hlpJ)) = _
  have hmap : (projectionForm p J hp hJ hJJ hpJ).map (constantStar Sphere R) =
      projectionForm (liftedMatrix p) (liftedMatrix J) hlp hlJ hlJJ hlpJ := by
    apply HermitianFormData.ext'
    · rfl
    · exact (liftedMatrix_mul J p)
    · exact (liftedMatrix_mul p J)
  rw [← hmap,betaExterior]
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,Witt.map_ofData,Witt.exterior_ofData]

theorem exactStage_projection_eval {G : Type*} [Group G] (z : ι → EFin G)
    (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (j : ℕ) {m : ℕ} (hm : 0 < m) (x : Sphere) :
    (exactStageForm p J hp hJ hJJ hpJ (by unfold delta; positivity : 0 < delta m)).projection.map
      (evaluationStar Sphere R x) =
      Matrix.comp _ _ _ _ _ (sphereCutStage J p z j m 0 x) := by
  ext ⟨s,i⟩ ⟨q,k⟩
  simp only [exactStageForm,splitProjectionForm,HermitianFormData.projectionForm,
    Matrix.map_apply,evaluationStar_apply,Matrix.add_apply,scalarTensor_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply',scalarLineFamily,liftedMatrix_apply,Matrix.sub_apply,
    ContinuousMap.sub_apply,Matrix.comp_apply]
  have h1 : ((1 : Matrix ι ι C(Sphere,R)) i k) x = (1 : Matrix ι ι R) i k := by
    by_cases h : i=k <;> simp [Matrix.one_apply,h]
  rw [h1,← Matrix.sub_apply]
  change (scalarLineAt (delta m) x s q) • p i k +
      ((Column.third C(Sphere,ℂ) s q) x) • (1-p) i k =
    sphereCutStage J p z j m 0 x s q i k
  have href : (Column.third C(Sphere,ℂ) s q) x = Column.third ℂ s q := by
    fin_cases s <;> fin_cases q <;> rfl
  rw [href]
  cases x using OnePoint.rec with
  | infty =>
    change (Column.third ℂ s q) • p i k + Column.third ℂ s q • (1-p) i k = _
    rw [← smul_add,← Matrix.add_apply,add_sub_cancel]
    fin_cases s <;> fin_cases q <;> simp [sphereCutStage,Column.third,Matrix.single]
  | coe x =>
    change scalarLine (delta m) x.1 x.2 s q • p i k +
      Column.third ℂ s q • (1-p) i k =
      cutStage J p (fun i => chi (delta m) (x.2-(0:I).val*gap (z i) j))
        (fun i => eta (delta m) (x.2-(0:I).val*gap (z i) j)) x.1 s q i k
    rw [show (0:I).val=0 from rfl]
    simp only [zero_mul,sub_zero]
    rw [cutStage_constant_exact p J hp hJJ hpJ (by unfold delta; positivity)]
    rw [scalarLine_split p J hp hJJ hpJ]
    rfl

end Novikov.Cut
