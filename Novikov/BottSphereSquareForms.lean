module

public import Novikov.BottSphericalForm
public import Novikov.BottCoefficientForm

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

open BottPeriodicity HermitianFormData

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] [SMulCommClass ℝ ℂ R]

local notation "A" => C(Sphere,R)
local notation "B" => C(Sphere,A)
local instance sphereSquareStar : ContinuousStar A :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

local instance sphereSquareDoubleStar : ContinuousStar B :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

local instance sphereSquareMatrixTopology (k : Type*) [Fintype k] [DecidableEq k] :
    TopologicalSpace (Matrix k k A) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix k k A))))))

local instance sphereSquareMatrixStar (k : Type*) [Fintype k] [DecidableEq k] :
    ContinuousStar (Matrix k k A) :=
  inferInstanceAs (@ContinuousStar (Matrix k k A) instTopologicalSpaceMatrix inferInstance)

section Outer

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem constant_idem (p₀ : A) (hp₀ : p₀*p₀=p₀) :
    constantStar Sphere A p₀*constantStar Sphere A p₀=constantStar Sphere A p₀ :=
  (map_mul (constantStar Sphere A) p₀ p₀).symm.trans (congrArg (constantStar Sphere A) hp₀)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem constant_selfAdjoint (J₀ : A) (h : star J₀=J₀) :
    star (constantStar Sphere A J₀)=constantStar Sphere A J₀ :=
  (map_star (constantStar Sphere A) J₀).symm.trans (congrArg (constantStar Sphere A) h)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem constant_involution (J₀ : A) (h : J₀*J₀=1) :
    constantStar Sphere A J₀*constantStar Sphere A J₀=1 :=
  (map_mul (constantStar Sphere A) J₀ J₀).symm.trans (congrArg (constantStar Sphere A) h)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem constant_orthogonal (p₀ J₀ : A) (h : star p₀*J₀=J₀*p₀) :
    star (constantStar Sphere A p₀)*constantStar Sphere A J₀=
      constantStar Sphere A J₀*constantStar Sphere A p₀ := by
  rw [← map_star,← map_mul,← map_mul,h]

def outerCoefficientForm (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (e : HermitianFormData C(Sphere,ℂ) ScalarIndex) : HermitianFormData B ScalarIndex :=
  let b : HermitianFormData A (Fin 1) := oneDimForm p J hp hJ hJJ hpJ
  let b' : HermitianFormData B (Fin 1) := b.map (constantStar Sphere A)
  coefficientForm e b'

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem outerCoefficientForm_gram (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (e : HermitianFormData C(Sphere,ℂ) ScalarIndex)
    (he : e.gram=extendedScalarPairingFamily*e.projection) :
    (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ e).gram=
      (lineLiftPairing (D:=A) J).map (constantStar Sphere A)*(outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ e).projection := by
  have hpair : (lineLiftPairing (D:=A) J).map (constantStar Sphere A)=
      scalarCoefficient («A»:=B) extendedScalarPairingFamily (constantStar Sphere A J) := by
    apply Matrix.ext
    intro i j
    apply ContinuousMap.ext
    intro z
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;> rfl
    · rfl
    · rfl
    · fin_cases i; fin_cases j; rfl
  simp only [outerCoefficientForm]
  rw [oneDim_map _ p J hp hJ hJJ hpJ (constant_idem p hp) (constant_selfAdjoint J hJ)
      (constant_involution J hJJ) (constant_orthogonal p J hpJ)]
  rw [coefficientForm_gram,coefficientForm_projection,hpair,← scalarCoefficient_mul,he]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem outerLine_eval (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    {δ : ℝ} (hδ : 0<δ) (x : Sphere) :
    evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ (extendedLineForm hδ)).projection x=
      sphereLineLift (D:=A) p hδ x := by
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j <;> rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem outerReference_eval (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (x : Sphere) :
    evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ extendedReferenceForm).projection x=
      lineLiftBase (D:=A) p := by
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · fin_cases i <;> fin_cases j <;> rfl
  · rfl
  · rfl
  · rfl

def outerLineTransport (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    {δ : ℝ} (hδ : 0<δ) :
    CylinderTransport ((outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ (extendedLineForm hδ)).projection.map
      (evaluationStar Sphere A OnePoint.infty)) (lineLiftPairing (D:=A) J)
      (sphereCylinder (evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ (extendedLineForm hδ)).projection)) where
  U := lineLiftCylinderTransport p hδ
  V := lineLiftCylinderTransportInv p hp hδ
  inverse := lineLiftCylinderTransport_inverse p hp hδ
  transports w := by
    have h : evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ (extendedLineForm hδ)).projection=
        sphereLineLift (D:=A) p hδ := ContinuousMap.ext (outerLine_eval p J hp hJ hJJ hpJ hδ)
    change lineLiftCylinderTransport p hδ w*
      evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ (extendedLineForm hδ)).projection OnePoint.infty=
      sphereCylinder (evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ (extendedLineForm hδ)).projection) w*
        lineLiftCylinderTransport p hδ w
    rw [h,sphereLineLift_infty]
    exact lineLiftCylinderTransport_transports p hp hδ w
  unitary := lineLiftCylinderTransport_unitary p J hp hpJ hδ
  bottom := lineLiftCylinderTransport_bottom p hδ

def outerLine (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    {δ : ℝ} (hδ : 0<δ) : SphericalForm A ScalarIndex :=
  SphericalForm.ofData (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ (extendedLineForm hδ))
    (lineLiftPairing (D:=A) J) (lineLiftPairing_star J hJ) (lineLiftPairing_sq J hJJ)
    (outerCoefficientForm_gram p J hp hJ hJJ hpJ _ (extendedLineForm_gram hδ))
    (outerLineTransport p J hp hJ hJJ hpJ hδ)

def outerRefTransport (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    :
    CylinderTransport ((outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ extendedReferenceForm).projection.map
      (evaluationStar Sphere A OnePoint.infty)) (lineLiftPairing (D:=A) J)
      (sphereCylinder (evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ extendedReferenceForm).projection)) where
  U := ContinuousMap.const _ 1
  V := ContinuousMap.const _ 1
  inverse := by intro w; simp
  transports := by
    rintro ⟨s,z⟩
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    change 1*evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ extendedReferenceForm).projection OnePoint.infty=_
    rw [sphereCylinder_apply,outerReference_eval p J hp hJ hJJ hpJ,outerReference_eval p J hp hJ hJJ hpJ]
    simp
  unitary := by intro w; simp
  bottom := by intro z; rfl

def outerRef (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) : SphericalForm A ScalarIndex :=
  SphericalForm.ofData (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ extendedReferenceForm)
    (lineLiftPairing (D:=A) J) (lineLiftPairing_star J hJ) (lineLiftPairing_sq J hJJ)
    (outerCoefficientForm_gram p J hp hJ hJJ hpJ _ extendedReferenceForm_gram)
    (outerRefTransport p J hp hJ hJJ hpJ)

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem outerLine_clutch_u (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    {δ : ℝ} (hδ : 0<δ) (t : I) :
    (outerLine p J hp hJ hJJ hpJ hδ).clutch.u ((t:ℝ):LoopCircle)=
      1+(star (Cut.loop (squareX t))-1) • lineLiftBase (D:=A) p := by
  rw [SphericalForm.clutch_u]
  change projectedUnitary (lineLiftCylinderTransport p hδ (1,(t:ℝ)))
    (evaluateMatrixFamily (X:=Sphere) (R:=A) (outerCoefficientForm (R:=R) p J hp hJ hJJ hpJ (extendedLineForm hδ)).projection OnePoint.infty)=_
  rw [outerLine_eval p J hp hJ hJJ hpJ hδ,sphereLineLift_infty]
  exact lineLiftCylinderTransport_clutch p hp hδ t

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem outerRef_clutch_u (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    : (outerRef p J hp hJ hJJ hpJ).clutch.u=1 := by
  apply ContinuousMap.ext
  intro t
  rw [SphericalForm.clutch_u]
  change projectedUnitary 1 (outerRef p J hp hJ hJJ hpJ).base=1
  simp [projectedUnitary]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem betaExterior_oneDim_class (p J : C(Sphere,R)) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    {δ : ℝ} (hδ : 0<δ) :
    betaExterior A hδ (Witt.ofData (oneDimForm p J hp hJ hJJ hpJ))=
      Witt.ofData (outerLine p J hp hJ hJJ hpJ hδ).data-Witt.ofData (outerRef p J hp hJ hJJ hpJ).data := by
  unfold betaExterior outerLine outerRef
  rw [SphericalForm.ofData_data,SphericalForm.ofData_data]
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,Witt.map_ofData,Witt.exterior_ofData,outerCoefficientForm,
    coefficientForm_class,extendedLineForm,extendedReferenceForm,exteriorProduct_extended_class]

end Outer

section Inner

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [SMulCommClass ℝ ℂ R] in
theorem exists_coefficientTransport (J : R) (p : A) (hp : p*p=p)
    (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p) :
    Nonempty (CylinderTransport (p OnePoint.infty) J (sphereCylinder p)) := by
  have hP (x : Sphere) : p x*p x=p x := congrArg (fun f : A=>f x) hp
  have hPJ (x : Sphere) : star (p x)*J=J*p x := congrArg (fun f : A=>f x) hpJ
  have hf (w : I×LoopCircle) : sphereCylinder p w*sphereCylinder p w=sphereCylinder p w := by
    obtain ⟨s,z⟩ := w
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    rw [sphereCylinder_apply]
    exact hP _
  have hfJ (w : I×LoopCircle) : star (sphereCylinder p w)*J=J*sphereCylinder p w := by
    obtain ⟨s,z⟩ := w
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    rw [sphereCylinder_apply]
    exact hPJ _
  obtain ⟨U,V,hUV,hU,hUJ,hU0,_⟩ := exists_hermitian_projection_transport (sphereCylinder p) hf J hfJ
  exact ⟨⟨U,V,hUV,fun w => by rw [← sphereCylinder_bottom p w.2]; exact hU w,hUJ,hU0⟩⟩

def innerSupported (J : R) (hJ : star J=J) (hJJ : J*J=1)
    (p : C(Sphere,R)) (hp : p*p=p) (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p)
    {d : Type} [Fintype d] [DecidableEq d]
    (e L : Matrix d d C(Sphere,ℂ)) (he : e*e=e) (hL : Lᴴ=L) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (a : CylinderTransport (p OnePoint.infty) J (sphereCylinder p))
     : SphericalForm A d where
  projection := supportedSphereProjectionMatrix e he p
  pairing := scalarCoefficient L (sphereConstantRing (Y:=Sphere) J)
  idem := by
    have h (x : Sphere) : p x*p x=p x := congrArg (fun f : A => f x) hp
    exact supportedSphereProjectionMatrix_sq (Y:=Sphere) («A»:=R) e he p h
  selfAdjoint := supportedPairing_star L hL J hJ
  involution := supportedPairing_sq L hLL J hJJ
  orthogonal := by
    have h (x : Sphere) : star (p x)*J=J*p x := congrArg (fun f : A => f x) hpJ
    exact supportedSphereProjectionMatrix_orthogonal (Y:=Sphere) («A»:=R) e L he heL p J h
  transport :=
    { U := (supportedSphereTransport e L he hLL heL p hJJ a).U
      V := (supportedSphereTransport e L he hLL heL p hJJ a).V
      inverse := (supportedSphereTransport e L he hLL heL p hJJ a).inverse
      transports := by
        intro w
        rw [supportedSphereProjectionMatrix_eval,evaluateMatrixFamily_supported]
        exact (supportedSphereTransport e L he hLL heL p hJJ a).transports w
      unitary := (supportedSphereTransport e L he hLL heL p hJJ a).unitary
      bottom := (supportedSphereTransport e L he hLL heL p hJJ a).bottom }

def innerSourcePair (J : R) (hJ : star J=J) (hJJ : J*J=1)
    (p : C(Sphere,R)) (hp : p*p=p) (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p)
    (a : CylinderTransport (p OnePoint.infty) J (sphereCylinder p))
     : RelativePair (ContinuousMap.const LoopCircle J) :=
  a.clutch (congrArg (fun f : A=>f OnePoint.infty) hp)
    (congrArg (fun f : A=>f OnePoint.infty) hpJ) hJ hJJ (sphereCylinder_top p)

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem innerSupported_clutch (J : R) (hJ : star J=J) (hJJ : J*J=1)
    (p : C(Sphere,R)) (hp : p*p=p) (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p)
    {d : Type} [Fintype d] [DecidableEq d]
    (e L : Matrix d d C(Sphere,ℂ)) (he : e*e=e) (hL : Lᴴ=L) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (a : CylinderTransport (p OnePoint.infty) J (sphereCylinder p))
     (y : LoopCircle) :
    (innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a).clutch.u y=
      supportedConstantRing («A»:=R) e he ((innerSourcePair J hJ hJJ p hp hpJ a).u y,1) := by
  rw [SphericalForm.clutch_u]
  change projectedUnitary (supportedConstantRing e he (a.U (1,y),1)) (supportedSphereFamily e he p OnePoint.infty)=_
  rw [supportedSphereFamily_apply]
  exact supportedConstantRing_projected e he _ _

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [SMulCommClass ℝ ℂ R] in
theorem innerSupported_data (J : R) (hJ : star J=J) (hJJ : J*J=1)
    (p : C(Sphere,R)) (hp : p*p=p) (hpJ : star p*constantStar Sphere R J=constantStar Sphere R J*p)
    {d : Type} [Fintype d] [DecidableEq d]
    (e L : Matrix d d C(Sphere,ℂ)) (he : e*e=e) (hL : Lᴴ=L) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    (a : CylinderTransport (p OnePoint.infty) J (sphereCylinder p))
     :
    (innerSupported J hJ hJJ p hp hpJ e L he hL hLL heL a).data=
      (coefficientForm (projectionForm e L he hL hLL heL)
        (oneDimForm (constantStar Sphere A p) (constantStar Sphere A (constantStar Sphere R J))
          (constant_idem p hp)
          (constant_selfAdjoint _ ((map_star (constantStar Sphere R) J).symm.trans (congrArg (constantStar Sphere R) hJ)))
          (constant_involution _ ((map_mul (constantStar Sphere R) J J).symm.trans (congrArg (constantStar Sphere R) hJJ)))
          (constant_orthogonal p _ hpJ))).map
          (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom := by
  have hsc (M : Matrix d d C(Sphere,ℂ)) (q : A) (i j : d) (x y : Sphere) :
      sphereSwapEquiv (R:=R) (scalarCoefficient M (constantStar Sphere A q) i j) x y=M i j y • q x := rfl
  let K : Matrix d d A := scalarCoefficient L (sphereConstantRing (Y:=Sphere) J)
  let f := (sphereSwapEquiv (R:=R)).toNonUnitalStarRingHom
  let P := supportedSphereProjectionMatrix e he p
  let Q := scalarCoefficient e (constantStar Sphere A p)
  let V := scalarCoefficient L (constantStar Sphere A (constantStar Sphere R J))
  have hP : Q.map f=P := by
    apply Matrix.ext
    intro i j
    apply ContinuousMap.ext
    intro x
    apply ContinuousMap.ext
    intro y
    have heval : evaluateMatrixFamily P x=supportedSphereFamily e he p x :=
      congrArg (fun h : C(Sphere,Matrix d d A)=>h x) (evaluateMatrixFamily_supported e he p)
    rw [supportedSphereFamily_apply] at heval
    have hxy := congrArg (fun M : Matrix d d A=> M i j y) heval
    change (P i j) x y=e i j y • p x at hxy
    exact (hsc e p i j x y).trans hxy.symm
  have hK : V.map f=K.map (constantStar Sphere A) := by
    apply Matrix.ext
    intro i j
    apply ContinuousMap.ext
    intro x
    apply ContinuousMap.ext
    intro y
    exact hsc L (constantStar Sphere R J) i j x y
  rw [coefficientForm_projectionForm]
  apply HermitianFormData.ext'
  · exact hP.symm
  · change K.map (constantStar Sphere A)*P=(V*Q).map f
    rw [Matrix.map_mul,hK,hP]
  · change P*K.map (constantStar Sphere A)=(Q*V).map f
    rw [Matrix.map_mul,hK,hP]

end Inner

end Novikov.BottIndex
