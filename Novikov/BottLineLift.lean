module

public import Novikov.BottScalarLift
public import Novikov.BottLineTransport
public import Novikov.BottPeriodicity
public import Novikov.WittStableContinuity
public import Novikov.WittMorita
public import Novikov.LTheory

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

open Cut (Sphere)

section Lift

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [StarRing D] [StarModule ℂ D]
  [ContinuousStar D]

abbrev ScalarIndex := Fin 3 ⊕ Fin 1

def sphereLineProj {δ : ℝ} (hδ : 0<δ) : C(Sphere,ScalarAmbient) :=
  ⟨fun x => leftBlock (Cut.scalarLineAt δ x),by
    apply continuous_matrix
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · exact (Cut.scalarLineAt_continuous hδ).matrix_elem i j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const⟩

theorem sphereLineProj_idem {δ : ℝ} (hδ : 0<δ) (x : Sphere) :
    sphereLineProj hδ x*sphereLineProj hδ x=sphereLineProj hδ x := by
  have h := congrArg (fun a => a.map (BottPeriodicity.evaluationStar Sphere ℂ x)) (Cut.scalarLineFamily_idem hδ)
  rw [Matrix.map_mul] at h
  have h' : Cut.scalarLineAt δ x*Cut.scalarLineAt δ x=Cut.scalarLineAt δ x := h
  simp [sphereLineProj,leftBlock,fromBlocks_multiply,h']

theorem sphereLineProj_orthogonal {δ : ℝ} (hδ : 0<δ) (x : Sphere) :
    (sphereLineProj hδ x)ᴴ*linePairing=linePairing*sphereLineProj hδ x := by
  change (leftBlock (κ:=Fin 1) (Cut.scalarLineAt δ x))ᴴ*linePairing=
    linePairing*leftBlock (κ:=Fin 1) (Cut.scalarLineAt δ x)
  simp [leftBlock,linePairing,blockPair,fromBlocks_conjTranspose,fromBlocks_multiply,Cut.scalarLineAt_orthogonal]

@[simp] theorem sphereLineProj_infty {δ : ℝ} (hδ : 0<δ) :
    sphereLineProj hδ OnePoint.infty=lineBaseProjection := rfl

def sphereLineLift (p : D) {δ : ℝ} (hδ : 0<δ) : C(Sphere, Matrix ScalarIndex ScalarIndex D) :=
  ⟨fun x => coefficientMatrix (sphereLineProj hδ x) p,coefficientMatrix_continuous p (sphereLineProj hδ).continuous⟩

def lineLiftPairing (J : D) : Matrix ScalarIndex ScalarIndex D := coefficientMatrix linePairing J

def lineLiftBase (p : D) : Matrix ScalarIndex ScalarIndex D := coefficientMatrix lineBaseProjection p

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem sphereLineLift_idem (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (x : Sphere) :
    sphereLineLift p hδ x*sphereLineLift p hδ x=sphereLineLift p hδ x :=
  coefficientMatrix_projection _ (sphereLineProj_idem hδ x) p hp

omit [ContinuousStar D] in
theorem lineLiftPairing_star (J : D) (hJ : star J=J) : star (lineLiftPairing J)=lineLiftPairing J := by
  change (coefficientMatrix linePairing J)ᴴ=coefficientMatrix linePairing J
  rw [coefficientMatrix_star,← Matrix.star_eq_conjTranspose,linePairing_star,hJ]

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem lineLiftPairing_sq (J : D) (hJJ : J*J=1) : lineLiftPairing J*lineLiftPairing J=1 := by
  rw [lineLiftPairing,← coefficientMatrix_mul,linePairing_sq,hJJ,coefficientMatrix_one]

omit [ContinuousStar D] in
theorem sphereLineLift_orthogonal (p J : D) (hpJ : star p*J=J*p) {δ : ℝ} (hδ : 0<δ) (x : Sphere) :
    star (sphereLineLift p hδ x)*lineLiftPairing J=lineLiftPairing J*sphereLineLift p hδ x :=
  coefficientMatrix_orthogonal _ _ (sphereLineProj_orthogonal hδ x) p J hpJ

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem sphereLineLift_infty (p : D) {δ : ℝ} (hδ : 0<δ) :
    sphereLineLift p hδ OnePoint.infty=lineLiftBase p := rfl

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem lineLiftBase_idem (p : D) (hp : p*p=p) : lineLiftBase p*lineLiftBase p=lineLiftBase p :=
  coefficientMatrix_projection _ lineBaseProjection_idem p hp

omit [ContinuousStar D] in
theorem lineLiftBase_orthogonal (p J : D) (hpJ : star p*J=J*p) :
    star (lineLiftBase p)*lineLiftPairing J=lineLiftPairing J*lineLiftBase p :=
  coefficientMatrix_orthogonal _ _ lineBaseProjection_orthogonal p J hpJ

def squareLineLiftTransport (p : D) {δ : ℝ} (hδ : 0<δ) : C(I × I,Matrix ScalarIndex ScalarIndex D) :=
  ⟨fun w => supportedMatrix (squareLineTransport hδ w) p,supportedMatrix_continuous p (squareLineTransport hδ).continuous⟩

def squareLineLiftTransportInv (p : D) {δ : ℝ} (hδ : 0<δ) : C(I × I,Matrix ScalarIndex ScalarIndex D) :=
  ⟨fun w => supportedMatrix (squareLineTransportInv hδ w) p,supportedMatrix_continuous p (squareLineTransportInv hδ).continuous⟩

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem squareLineLiftTransport_inverse (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (w : I × I) :
    squareLineLiftTransport p hδ w*squareLineLiftTransportInv p hδ w=1 ∧
      squareLineLiftTransportInv p hδ w*squareLineLiftTransport p hδ w=1 := by
  constructor
  · change supportedMatrix (squareLineTransport hδ w) p*supportedMatrix (squareLineTransportInv hδ w) p=1
    rw [← supportedMatrix_mul _ _ _ hp,(squareLineTransport_inverse hδ w).1,supportedMatrix_one]
  · change supportedMatrix (squareLineTransportInv hδ w) p*supportedMatrix (squareLineTransport hδ w) p=1
    rw [← supportedMatrix_mul _ _ _ hp,(squareLineTransport_inverse hδ w).2,supportedMatrix_one]

omit [ContinuousStar D] in
theorem squareLineLiftTransport_unitary (p J : D) (hp : p*p=p) (hpJ : star p*J=J*p)
    {δ : ℝ} (hδ : 0<δ) (w : I × I) :
    star (squareLineLiftTransport p hδ w)*lineLiftPairing J*squareLineLiftTransport p hδ w=lineLiftPairing J :=
  supportedMatrix_unitary _ _ p J hp hpJ (squareLineTransport_unitary hδ w)

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem squareLineLiftTransport_transports (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (w : I × I) :
    squareLineLiftTransport p hδ w*lineLiftBase p=
      sphereLineLift p hδ (squareToSphere (w.2,w.1))*squareLineLiftTransport p hδ w := by
  have ht := supportedMatrix_idempotent_transport (squareLineTransport hδ w) lineBaseProjection
    (squareLineProj hδ w) p hp (squareLineTransport_transports hδ w)
  rw [show squareLineProj hδ w=sphereLineProj hδ (squareToSphere (w.2,w.1)) from squareLineProj_pullback hδ w.2 w.1] at ht
  exact ht

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem squareLineLiftTransport_bottom (p : D) {δ : ℝ} (hδ : 0<δ) (s : I) : squareLineLiftTransport p hδ (0,s)=1 := by
  change supportedMatrix (squareLineTransport hδ (0,s)) p=1
  rw [squareLineTransport_bottom,supportedMatrix_one]

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem coefficientMatrix_sub_left {ι κ : Type*} (a b : Matrix ι κ ℂ) (p : D) :
    coefficientMatrix (a-b) p=coefficientMatrix a p-coefficientMatrix b p := by
  ext i j
  simp [coefficientMatrix,sub_smul]

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem coefficientMatrix_supported_one {ι : Type*} [DecidableEq ι] (p : D) :
    coefficientMatrix (1 : Matrix ι ι ℂ) p+coefficientMatrix (1 : Matrix ι ι ℂ) (1-p)=1 := by
  rw [← coefficientMatrix_add,add_comm p,sub_add_cancel,coefficientMatrix_one]

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem projectedUnitary_supportedMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u P : Matrix ι ι ℂ) (p : D) (hp : p*p=p) :
    projectedUnitary (supportedMatrix u p) (coefficientMatrix P p)=
      supportedMatrix (projectedUnitary u P) p := by
  have hpq : (1-p)*p=0 := by rw [sub_mul,one_mul,hp,sub_self]
  have ht : supportedMatrix u p*coefficientMatrix P p=coefficientMatrix (u*P) p := by
    simp [supportedMatrix,add_mul,← coefficientMatrix_mul,hp,hpq]
  rw [projectedUnitary,ht]
  unfold supportedMatrix projectedUnitary
  rw [coefficientMatrix_sub_left,coefficientMatrix_add_left]
  have hh := coefficientMatrix_supported_one (D:=D) (ι:=ι) p
  rw [← hh]
  abel

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem supportedMatrix_one_add_smul {ι : Type*} [DecidableEq ι] (c : ℂ) (P : Matrix ι ι ℂ) (p : D) :
    supportedMatrix (1+c • P) p=1+c • coefficientMatrix P p := by
  unfold supportedMatrix
  rw [coefficientMatrix_add_left,coefficientMatrix_smul]
  have hh := coefficientMatrix_supported_one (D:=D) (ι:=ι) p
  rw [← hh]
  abel

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem squareLineLiftTransport_clutch (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (s : I) :
    projectedUnitary (squareLineLiftTransport p hδ (1,s)) (lineLiftBase p) =
      1+(star (Cut.loop (squareX s))-1) • lineLiftBase p := by
  change projectedUnitary (supportedMatrix (squareLineTransport hδ (1,s)) p)
      (coefficientMatrix lineBaseProjection p)=1+(star (Cut.loop (squareX s))-1) • coefficientMatrix lineBaseProjection p
  rw [projectedUnitary_supportedMatrix _ _ _ hp,squareLineTransport_clutch,supportedMatrix_one_add_smul]

end Lift

section Class

open Cut BottPeriodicity HermitianFormData

variable {R ι : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
  [StarModule ℂ R] [ContinuousStar R] [Fintype ι] [DecidableEq ι]

def extendedLineForm {δ : ℝ} (hδ : 0<δ) : HermitianFormData C(Sphere,ℂ) ScalarIndex :=
  (lineForm hδ).orthogonalSum (zeroForm (Fin 1))

def extendedReferenceForm : HermitianFormData C(Sphere,ℂ) ScalarIndex :=
  scalarReferenceForm.orthogonalSum (zeroForm (Fin 1))

omit [DecidableEq ι] in
theorem exteriorProduct_extended_class (a : HermitianFormData C(Sphere,ℂ) (Fin 3))
    (b : HermitianFormData C(Sphere,R) ι) :
    Witt.ofData ((a.orthogonalSum (zeroForm (Fin 1))).exteriorProduct b)=Witt.ofData (a.exteriorProduct b) := by
  have he : (((a.orthogonalSum (zeroForm (Fin 1))).exteriorProduct b).reindex
      (Equiv.sumProdDistrib (Fin 3) (Fin 1) ι)) =
      (a.exteriorProduct b).orthogonalSum (zeroForm (Fin 1×ι)) := by
    apply HermitianFormData.ext' <;> ext (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) <;>
      simp [HermitianFormData.reindex,orthogonalSum,exteriorProduct,zeroForm,scalarTensor_apply]
  rw [← Witt.ofData_reindex _ (Equiv.sumProdDistrib (Fin 3) (Fin 1) ι),he,Witt.ofData_sum,Witt.ofData_zeroForm,add_zero]

variable (p J : Matrix ι ι R) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)

def sphereLineLiftData {δ : ℝ} (hδ : 0<δ) : HermitianFormData C(Sphere,R) (ScalarIndex×ι) :=
  (extendedLineForm hδ).exteriorProduct ((projectionForm p J hp hJ hJJ hpJ).map (constantStar Sphere R))

def lineLiftReferenceData : HermitianFormData C(Sphere,R) (ScalarIndex×ι) :=
  extendedReferenceForm.exteriorProduct ((projectionForm p J hp hJ hJJ hpJ).map (constantStar Sphere R))

theorem betaExterior_lifted_class {δ : ℝ} (hδ : 0<δ) :
    betaExterior R hδ (Witt.ofData (projectionForm p J hp hJ hJJ hpJ))=
      Witt.ofData (sphereLineLiftData p J hp hJ hJJ hpJ hδ)-Witt.ofData (lineLiftReferenceData p J hp hJ hJJ hpJ) := by
  unfold betaExterior sphereLineLiftData lineLiftReferenceData extendedLineForm extendedReferenceForm
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,Witt.map_ofData,Witt.exterior_ofData,exteriorProduct_extended_class]

theorem sphereLineLiftData_eval {δ : ℝ} (hδ : 0<δ) (x : Sphere) :
    (sphereLineLiftData p J hp hJ hJJ hpJ hδ).projection.map (evaluationStar Sphere R x)=
      Matrix.comp ScalarIndex ScalarIndex ι ι R (sphereLineLift p hδ x) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rcases i with i|i <;> rcases k with k|k <;> rfl

theorem lineLiftReferenceData_eval (x : Sphere) :
    (lineLiftReferenceData p J hp hJ hJJ hpJ).projection.map (evaluationStar Sphere R x)=
      Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftBase p) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  rcases i with i|i <;> rcases k with k|k
  · fin_cases i <;> fin_cases k <;> rfl
  · rfl
  · rfl
  · rfl

def flatLineLiftPairing (J : Matrix ι ι R) : Matrix (ScalarIndex × ι) (ScalarIndex × ι) R :=
  Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftPairing J)

include hJ in
omit [ContinuousStar R] in
omit [ContinuousStar R] in
theorem flatLineLiftPairing_star : (flatLineLiftPairing J)ᴴ=flatLineLiftPairing J := by
  have he : (lineLiftPairing J)ᴴ=lineLiftPairing J := lineLiftPairing_star J hJ
  simpa only [flatLineLiftPairing,← comp_conjTranspose_rect] using
    congrArg (Matrix.comp ScalarIndex ScalarIndex ι ι R) he

include hJJ in
omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineLiftPairing_sq : flatLineLiftPairing J*flatLineLiftPairing J=1 := by
  change (Matrix.compRingEquiv ScalarIndex ι R (lineLiftPairing J))*
    (Matrix.compRingEquiv ScalarIndex ι R (lineLiftPairing J))=1
  rw [← map_mul,lineLiftPairing_sq J hJJ,map_one]

def extendedScalarPairingFamily : Matrix ScalarIndex ScalarIndex C(Sphere,ℂ) :=
  blockPair scalarPairingFamily 1

omit [StarModule ℂ R] in
theorem flatLineLiftPairing_family (J : Matrix ι ι R) :
    (flatLineLiftPairing J).map (constantStar Sphere R)=
      scalarTensor extendedScalarPairingFamily (J.map (constantStar Sphere R)) := by
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨k,l⟩
  apply ContinuousMap.ext
  intro x
  rcases i with i|i <;> rcases k with k|k
  · fin_cases i <;> fin_cases k <;> rfl
  · simp [flatLineLiftPairing,lineLiftPairing,coefficientMatrix,linePairing,blockPair,extendedScalarPairingFamily]
  · simp [flatLineLiftPairing,lineLiftPairing,coefficientMatrix,linePairing,blockPair,extendedScalarPairingFamily]
  · fin_cases i; fin_cases k; rfl

theorem extendedLineForm_gram {δ : ℝ} (hδ : 0<δ) :
    (extendedLineForm hδ).gram=extendedScalarPairingFamily*(extendedLineForm hδ).projection := by
  simp [extendedLineForm,extendedScalarPairingFamily,blockPair,lineForm,projectionForm,orthogonalSum,zeroForm,
    fromBlocks_multiply]

theorem extendedReferenceForm_gram :
    extendedReferenceForm.gram=extendedScalarPairingFamily*extendedReferenceForm.projection := by
  simp [extendedReferenceForm,extendedScalarPairingFamily,blockPair,scalarReferenceForm,projectionForm,orthogonalSum,
    zeroForm,fromBlocks_multiply]

theorem sphereLineLiftData_gram {δ : ℝ} (hδ : 0<δ) :
    (sphereLineLiftData p J hp hJ hJJ hpJ hδ).gram =
      (flatLineLiftPairing J).map (constantStar Sphere R)*(sphereLineLiftData p J hp hJ hJJ hpJ hδ).projection := by
  rw [flatLineLiftPairing_family]
  change scalarTensor (extendedLineForm hδ).gram ((J*p).map (constantStar Sphere R)) =
    scalarTensor extendedScalarPairingFamily (J.map (constantStar Sphere R))*
      scalarTensor (extendedLineForm hδ).projection (p.map (constantStar Sphere R))
  rw [← scalarTensor_mul,← Matrix.map_mul,extendedLineForm_gram]

theorem lineLiftReferenceData_gram :
    (lineLiftReferenceData p J hp hJ hJJ hpJ).gram =
      (flatLineLiftPairing J).map (constantStar Sphere R)*(lineLiftReferenceData p J hp hJ hJJ hpJ).projection := by
  rw [flatLineLiftPairing_family]
  change scalarTensor extendedReferenceForm.gram ((J*p).map (constantStar Sphere R)) =
    scalarTensor extendedScalarPairingFamily (J.map (constantStar Sphere R))*
      scalarTensor extendedReferenceForm.projection (p.map (constantStar Sphere R))
  rw [← scalarTensor_mul,← Matrix.map_mul,extendedReferenceForm_gram]

private theorem data_eq_projectionForm_of_gram {S d : Type*} [Ring S] [StarRing S]
    [Fintype d] [DecidableEq d] (a : HermitianFormData S d) (L : Matrix d d S)
    (hL : Lᴴ=L) (hLL : L*L=1) (hg : a.gram=L*a.projection) :
    ∃ horth : a.projectionᴴ*L=L*a.projection,
      a=projectionForm a.projection L a.projection_sq hL hLL horth := by
  have horth : a.projectionᴴ*L=L*a.projection := by
    calc
      _ = (L*a.projection)ᴴ := by rw [Matrix.conjTranspose_mul,hL]
      _ = a.gram := by rw [← hg,a.gram_selfAdjoint]
      _ = _ := hg
  exact ⟨horth,LTheory.data_eq_of_proj_gram rfl hg⟩

theorem sphereLineLiftData_is_projectionForm {δ : ℝ} (hδ : 0<δ) :
    ∃ (hL : ((flatLineLiftPairing J).map (constantStar Sphere R))ᴴ=(flatLineLiftPairing J).map (constantStar Sphere R))
      (hLL : (flatLineLiftPairing J).map (constantStar Sphere R)*(flatLineLiftPairing J).map (constantStar Sphere R)=1)
      (horth : (sphereLineLiftData p J hp hJ hJJ hpJ hδ).projectionᴴ*(flatLineLiftPairing J).map (constantStar Sphere R)=
        (flatLineLiftPairing J).map (constantStar Sphere R)*(sphereLineLiftData p J hp hJ hJJ hpJ hδ).projection),
      sphereLineLiftData p J hp hJ hJJ hpJ hδ = projectionForm
        (sphereLineLiftData p J hp hJ hJJ hpJ hδ).projection ((flatLineLiftPairing J).map (constantStar Sphere R))
        (sphereLineLiftData p J hp hJ hJJ hpJ hδ).projection_sq hL hLL horth := by
  let a := sphereLineLiftData p J hp hJ hJJ hpJ hδ
  let L := (flatLineLiftPairing J).map (constantStar Sphere R)
  have hL : Lᴴ=L := by
    change ((flatLineLiftPairing J).map (constantStar Sphere R))ᴴ=_
    rw [← map_conjTranspose,flatLineLiftPairing_star J hJ]
  have hLL : L*L=1 := by
    change (flatLineLiftPairing J).map (constantStar Sphere R)*(flatLineLiftPairing J).map (constantStar Sphere R)=1
    rw [← Matrix.map_mul,flatLineLiftPairing_sq J hJJ,Matrix.map_one _ (map_zero _) (by rfl)]
  obtain ⟨horth,he⟩ := data_eq_projectionForm_of_gram a L hL hLL (sphereLineLiftData_gram p J hp hJ hJJ hpJ hδ)
  exact ⟨hL,hLL,horth,he⟩

theorem lineLiftReferenceData_is_projectionForm :
    ∃ (hL : ((flatLineLiftPairing J).map (constantStar Sphere R))ᴴ=(flatLineLiftPairing J).map (constantStar Sphere R))
      (hLL : (flatLineLiftPairing J).map (constantStar Sphere R)*(flatLineLiftPairing J).map (constantStar Sphere R)=1)
      (horth : (lineLiftReferenceData p J hp hJ hJJ hpJ).projectionᴴ*(flatLineLiftPairing J).map (constantStar Sphere R)=
        (flatLineLiftPairing J).map (constantStar Sphere R)*(lineLiftReferenceData p J hp hJ hJJ hpJ).projection),
      lineLiftReferenceData p J hp hJ hJJ hpJ = projectionForm
        (lineLiftReferenceData p J hp hJ hJJ hpJ).projection ((flatLineLiftPairing J).map (constantStar Sphere R))
        (lineLiftReferenceData p J hp hJ hJJ hpJ).projection_sq hL hLL horth := by
  let a := lineLiftReferenceData p J hp hJ hJJ hpJ
  let L := (flatLineLiftPairing J).map (constantStar Sphere R)
  have hL : Lᴴ=L := by
    change ((flatLineLiftPairing J).map (constantStar Sphere R))ᴴ=_
    rw [← map_conjTranspose,flatLineLiftPairing_star J hJ]
  have hLL : L*L=1 := by
    change (flatLineLiftPairing J).map (constantStar Sphere R)*(flatLineLiftPairing J).map (constantStar Sphere R)=1
    rw [← Matrix.map_mul,flatLineLiftPairing_sq J hJJ,Matrix.map_one _ (map_zero _) (by rfl)]
  obtain ⟨horth,he⟩ := data_eq_projectionForm_of_gram a L hL hLL (lineLiftReferenceData_gram p J hp hJ hJJ hpJ)
  exact ⟨hL,hLL,horth,he⟩

end Class

end Novikov.BottIndex
