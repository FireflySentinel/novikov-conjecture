module

public import Novikov.BottSupportedIndex
public import Novikov.BottStableClutch

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

variable {Y A d : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedRing A] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]
    [SMulCommClass ℝ ℂ A] [Fintype d] [DecidableEq d]

local notation "CA" => C(Y,A)
local notation "CK" => C(Y,ℂ)
local notation "D" => Matrix d d CA

local instance exteriorContinuousStarCA : ContinuousStar CA := ⟨by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_star.comp continuous_eval⟩

local instance exteriorMatrixNormTopology : TopologicalSpace D :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing D)))))

local instance exteriorContinuousStarD : ContinuousStar D :=
  inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)

def sphereConstantRing : A →+* CA where
  toFun := ContinuousMap.const Y
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [CompactSpace Y] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
@[simp] theorem sphereConstantRing_apply (a : A) (y : Y) : sphereConstantRing a y=a := rfl

omit [CompactSpace Y] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem sphereConstantRing_continuous : Continuous (sphereConstantRing (Y:=Y) (A:=A)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_fst

omit [CompactSpace Y] [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
@[simp] theorem sphereConstantRing_star (a : A) : sphereConstantRing (Y:=Y) (star a)=star (sphereConstantRing (Y:=Y) a) := rfl

def supportedConstantRing (e : Matrix d d CK) (he : e*e=e) : A×A →+* D :=
  (scalarSupportHom (A:=CA) e he).comp (RingHom.prodMap sphereConstantRing sphereConstantRing)

omit [CompactSpace Y] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
@[simp] theorem supportedConstantRing_apply (e : Matrix d d CK) (he : e*e=e) (a b : A) :
    supportedConstantRing e he (a,b)=scalarSupportHom e he (sphereConstantRing (Y:=Y) a,sphereConstantRing b) := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedConstantRing_continuous (e : Matrix d d CK) (he : e*e=e) :
    Continuous (supportedConstantRing (A:=A) e he) := by
  apply (scalarSupportHom_continuous (R:=A) e he).comp
  exact (sphereConstantRing_continuous.comp continuous_fst).prodMk (sphereConstantRing_continuous.comp continuous_snd)

omit [CompactSpace Y] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedConstantRing_zeroRight (e : Matrix d d CK) (he : e*e=e) (a : A) :
    supportedConstantRing e he (a,0)=scalarCoefficient e (sphereConstantRing (Y:=Y) a) := by
  change scalarCoefficient e (sphereConstantRing (Y:=Y) a)+scalarCoefficient (1-e) (sphereConstantRing (Y:=Y) (0:A))=_
  simp

def supportedCylinderFamily (e : Matrix d d CK) (he : e*e=e) (F : C(I×LoopCircle,A)) :
    C(I×LoopCircle,D) :=
  ⟨fun w=>supportedConstantRing e he (F w,0),
    (supportedConstantRing_continuous e he).comp (F.continuous.prodMk continuous_const)⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedCylinderFamily_apply (e : Matrix d d CK) (he : e*e=e) (F : C(I×LoopCircle,A)) (w : I×LoopCircle) :
    supportedCylinderFamily e he F w=scalarCoefficient e (sphereConstantRing (Y:=Y) (F w)) :=
  supportedConstantRing_zeroRight e he _

def supportedCylinderTransport (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    {P J : A} {F : C(I×LoopCircle,A)} (hJJ : J*J=1) (a : CylinderTransport P J F) :
    CylinderTransport (scalarCoefficient e (sphereConstantRing (Y:=Y) P)) (scalarCoefficient L (sphereConstantRing (Y:=Y) J))
      (supportedCylinderFamily e he F) where
  U := ⟨fun w=>supportedConstantRing e he (a.U w,1),
    (supportedConstantRing_continuous e he).comp (a.U.continuous.prodMk continuous_const)⟩
  V := ⟨fun w=>supportedConstantRing e he (a.V w,1),
    (supportedConstantRing_continuous e he).comp (a.V.continuous.prodMk continuous_const)⟩
  inverse w := by
    let H : A×A →+* D := supportedConstantRing (A:=A) e he
    change H (a.U w,1)*H (a.V w,1)=1 ∧ H (a.V w,1)*H (a.U w,1)=1
    constructor
    · rw [← map_mul]
      have h : (a.U w,(1:A))*(a.V w,1)=1 := Prod.ext (a.inverse w).1 (one_mul _)
      rw [h,map_one]
    · rw [← map_mul]
      have h : (a.V w,(1:A))*(a.U w,1)=1 := Prod.ext (a.inverse w).2 (one_mul _)
      rw [h,map_one]
  transports w := by
    let H : A×A →+* D := supportedConstantRing (A:=A) e he
    change H (a.U w,1)*scalarCoefficient e (sphereConstantRing (Y:=Y) P)=
      H (F w,0)*H (a.U w,1)
    rw [← supportedConstantRing_zeroRight e he P]
    change H (a.U w,1)*H (P,0)=H (F w,0)*H (a.U w,1)
    rw [← map_mul,← map_mul]
    congr 1
    exact Prod.ext (a.transports w) (by simp)
  unitary w := by
    let H : A×A →+* D := supportedConstantRing (A:=A) e he
    let M : D := scalarCoefficient L (sphereConstantRing (Y:=Y) J)
    let X : D := H (a.U w,1)
    change star X*M*X=M
    have hM : M*M=1 := by
      unfold M
      rw [← scalarCoefficient_mul,hLL,← map_mul,hJJ,map_one,scalarCoefficient_one]
    have hS : H (J*star (a.U w)*J,1)=M*star X*M := by
      dsimp only [H,M,X]
      simp only [supportedConstantRing_apply,map_mul,sphereConstantRing_star,map_one]
      have hJ' : sphereConstantRing (Y:=Y) J*sphereConstantRing J=1 := by rw [← map_mul,hJJ,map_one]
      have h := scalarSupportHom_sharp e L he hLL heL (sphereConstantRing (Y:=Y) J)
        (sphereConstantRing (Y:=Y) (a.U w),1)
      simpa only [Prod.fst,Prod.snd,star_one,mul_one,hJ',Matrix.star_eq_conjTranspose] using h
    have hI : (M*star X*M)*X=1 := by
      rw [← hS,show X=H (a.U w,1) from rfl,← map_mul]
      have hu : (J*star (a.U w)*J)*(a.U w)=1 := by
        calc _ = J*(star (a.U w)*J*a.U w) := by noncomm_ring
             _ = 1 := by rw [a.unitary w,hJJ]
      have hp : (J*star (a.U w)*J,(1:A))*(a.U w,1)=1 := Prod.ext hu (one_mul _)
      rw [hp,map_one]
    have heq : M*(M*star X*M*X)=M := by rw [hI,mul_one]
    calc star X*M*X = M*(M*star X*M*X) := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,hM,Matrix.one_mul]
         _ = M := heq
  bottom z := by
    change supportedConstantRing e he (a.U (0,z),1)=1
    rw [a.bottom,show ((1:A),1)=(1:A×A) from rfl,map_one]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedCylinderTransport_top (e : Matrix d d CK) (he : e*e=e)
    {P : A} {F : C(I×LoopCircle,A)} (ht : ∀ z,F (1,z)=P) (z : LoopCircle) :
    supportedCylinderFamily e he F (1,z)=scalarCoefficient e (sphereConstantRing (Y:=Y) P) := by
  rw [supportedCylinderFamily_apply,ht]

omit [CompactSpace Y] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] [DecidableEq d] in
theorem supportedProjection_sq (e : Matrix d d CK) (he : e*e=e) (P : A) (hP : P*P=P) :
    scalarCoefficient e (sphereConstantRing (Y:=Y) P)*scalarCoefficient e (sphereConstantRing (Y:=Y) P)=scalarCoefficient e (sphereConstantRing (Y:=Y) P) := by
  rw [← scalarCoefficient_mul,he,← map_mul,hP]

omit [CompactSpace Y] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] [Fintype d] [DecidableEq d] in
theorem supportedPairing_star (L : Matrix d d CK) (hL : Lᴴ=L) (J : A) (hJ : star J=J) :
    star (scalarCoefficient L (sphereConstantRing (Y:=Y) J))=scalarCoefficient L (sphereConstantRing (Y:=Y) J) := by
  change (scalarCoefficient L (sphereConstantRing (Y:=Y) J))ᴴ=_
  rw [scalarCoefficient_star,hL,← sphereConstantRing_star,hJ]

omit [CompactSpace Y] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedPairing_sq (L : Matrix d d CK) (hLL : L*L=1) (J : A) (hJJ : J*J=1) :
    scalarCoefficient L (sphereConstantRing (Y:=Y) J)*scalarCoefficient L (sphereConstantRing (Y:=Y) J)=1 := by
  rw [← scalarCoefficient_mul,hLL,← map_mul,hJJ,map_one,scalarCoefficient_one]

omit [CompactSpace Y] [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] [DecidableEq d] in
theorem supportedProjection_orthogonal (e L : Matrix d d CK) (heL : eᴴ*L=L*e) (P J : A)
    (hPJ : star P*J=J*P) :
    star (scalarCoefficient e (sphereConstantRing (Y:=Y) P))*scalarCoefficient L (sphereConstantRing (Y:=Y) J)=
      scalarCoefficient L (sphereConstantRing (Y:=Y) J)*scalarCoefficient e (sphereConstantRing (Y:=Y) P) := by
  change (scalarCoefficient e (sphereConstantRing (Y:=Y) P))ᴴ*_=_
  rw [scalarCoefficient_star,← sphereConstantRing_star,← scalarCoefficient_mul,← scalarCoefficient_mul,heL,← map_mul,← map_mul,hPJ]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedConstantRing_projected (e : Matrix d d CK) (he : e*e=e) (u P : A) :
    projectedUnitary (supportedConstantRing e he (u,1)) (scalarCoefficient e (sphereConstantRing (Y:=Y) P)) =
      supportedConstantRing e he (projectedUnitary u P,1) := by
  rw [← supportedConstantRing_zeroRight e he P]
  unfold projectedUnitary
  rw [← map_mul,← map_one (supportedConstantRing e he),← map_add,← map_sub]
  congr 1
  exact Prod.ext rfl (by simp)

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedCylinderTransport_clutch_u (e L : Matrix d d CK) (he : e*e=e) (hL : Lᴴ=L)
    (hLL : L*L=1) (heL : eᴴ*L=L*e) {P J : A} {F : C(I×LoopCircle,A)}
    (hP : P*P=P) (hPJ : star P*J=J*P) (hJ : star J=J) (hJJ : J*J=1)
    (a : CylinderTransport P J F) (ht : ∀ z,F (1,z)=P) (z : LoopCircle) :
    ((supportedCylinderTransport e L he hLL heL hJJ a).clutch
      (supportedProjection_sq e he P hP) (supportedProjection_orthogonal e L heL P J hPJ)
      (supportedPairing_star L hL J hJ) (supportedPairing_sq L hLL J hJJ)
      (supportedCylinderTransport_top e he ht)).u z =
    supportedConstantRing e he ((a.clutch hP hPJ hJ hJJ ht).u z,1) := by
  rw [CylinderTransport.clutch_u,CylinderTransport.clutch_u]
  exact supportedConstantRing_projected e he _ _

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedCylinderTransport_clutch_v (e L : Matrix d d CK) (he : e*e=e) (hL : Lᴴ=L)
    (hLL : L*L=1) (heL : eᴴ*L=L*e) {P J : A} {F : C(I×LoopCircle,A)}
    (hP : P*P=P) (hPJ : star P*J=J*P) (hJ : star J=J) (hJJ : J*J=1)
    (a : CylinderTransport P J F) (ht : ∀ z,F (1,z)=P) (z : LoopCircle) :
    ((supportedCylinderTransport e L he hLL heL hJJ a).clutch
      (supportedProjection_sq e he P hP) (supportedProjection_orthogonal e L heL P J hPJ)
      (supportedPairing_star L hL J hJ) (supportedPairing_sq L hLL J hJJ)
      (supportedCylinderTransport_top e he ht)).v z =
    supportedConstantRing e he ((a.clutch hP hPJ hJ hJJ ht).v z,1) := by
  change projectedUnitary (supportedConstantRing e he (a.V (1,z),1)) (scalarCoefficient e (sphereConstantRing (Y:=Y) P)) =
    supportedConstantRing e he (projectedUnitary (a.V (1,z)) P,1)
  exact supportedConstantRing_projected e he _ _

def supportedSphereFamily (e : Matrix d d CK) (he : e*e=e) (f : C(Cut.Sphere,A)) : C(Cut.Sphere,D) :=
  ⟨fun x=>supportedConstantRing e he (f x,0),
    (supportedConstantRing_continuous e he).comp (f.continuous.prodMk continuous_const)⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereFamily_apply (e : Matrix d d CK) (he : e*e=e) (f : C(Cut.Sphere,A)) (x : Cut.Sphere) :
    supportedSphereFamily e he f x=scalarCoefficient e (sphereConstantRing (Y:=Y) (f x)) :=
  supportedConstantRing_zeroRight e he _

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereFamily_idem (e : Matrix d d CK) (he : e*e=e) (f : C(Cut.Sphere,A))
    (hf : ∀ x,f x*f x=f x) (x : Cut.Sphere) :
    supportedSphereFamily e he f x*supportedSphereFamily e he f x=supportedSphereFamily e he f x := by
  rw [supportedSphereFamily_apply]
  exact supportedProjection_sq e he _ (hf x)

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereFamily_orthogonal (e L : Matrix d d CK) (he : e*e=e) (heL : eᴴ*L=L*e)
    (f : C(Cut.Sphere,A)) (J : A) (hJ : ∀ x,star (f x)*J=J*f x) (x : Cut.Sphere) :
    star (supportedSphereFamily e he f x)*scalarCoefficient L (sphereConstantRing (Y:=Y) J)=
      scalarCoefficient L (sphereConstantRing (Y:=Y) J)*supportedSphereFamily e he f x := by
  rw [supportedSphereFamily_apply]
  exact supportedProjection_orthogonal e L heL _ _ (hJ x)

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereFamily_cylinder (e : Matrix d d CK) (he : e*e=e) (f : C(Cut.Sphere,A)) :
    sphereCylinder (supportedSphereFamily e he f)=supportedCylinderFamily e he (sphereCylinder f) := by
  ext w
  obtain ⟨s,z⟩ := w
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [sphereCylinder_apply,supportedSphereFamily_apply,supportedCylinderFamily_apply,sphereCylinder_apply]

def supportedSphereTransport (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    {J : A} (f : C(Cut.Sphere,A)) (hJJ : J*J=1)
    (a : CylinderTransport (f OnePoint.infty) J (sphereCylinder f)) :
    CylinderTransport (supportedSphereFamily e he f OnePoint.infty) (scalarCoefficient L (sphereConstantRing (Y:=Y) J))
      (sphereCylinder (supportedSphereFamily e he f)) where
  U := (supportedCylinderTransport e L he hLL heL hJJ a).U
  V := (supportedCylinderTransport e L he hLL heL hJJ a).V
  inverse := (supportedCylinderTransport e L he hLL heL hJJ a).inverse
  transports w := by
    rw [supportedSphereFamily_apply,supportedSphereFamily_cylinder]
    exact (supportedCylinderTransport e L he hLL heL hJJ a).transports w
  unitary := (supportedCylinderTransport e L he hLL heL hJJ a).unitary
  bottom := (supportedCylinderTransport e L he hLL heL hJJ a).bottom

def supportedSphereProjectionMatrix (e : Matrix d d CK) (he : e*e=e) (f : C(Cut.Sphere,A)) :
    Matrix d d C(Cut.Sphere,CA) :=
  fun i j=>⟨fun x=>supportedSphereFamily e he f x i j,
    (supportedSphereFamily e he f).continuous.matrix_elem i j⟩

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem evaluateMatrixFamily_supported (e : Matrix d d CK) (he : e*e=e) (f : C(Cut.Sphere,A)) :
    evaluateMatrixFamily (supportedSphereProjectionMatrix e he f)=supportedSphereFamily e he f := by
  ext x i j
  rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereProjectionMatrix_eval (e : Matrix d d CK) (he : e*e=e) (f : C(Cut.Sphere,A)) (x : Cut.Sphere) :
    (supportedSphereProjectionMatrix e he f).map (BottPeriodicity.evaluationStar Cut.Sphere CA x)=
      supportedSphereFamily e he f x := by rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℂ A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereProjectionMatrix_sq (e : Matrix d d CK) (he : e*e=e) (f : C(Cut.Sphere,A))
    (hf : ∀ x,f x*f x=f x) :
    supportedSphereProjectionMatrix e he f*supportedSphereProjectionMatrix e he f=supportedSphereProjectionMatrix e he f := by
  let P := supportedSphereProjectionMatrix e he f
  have h (x : Cut.Sphere) : (P*P).map (BottPeriodicity.evaluationStar Cut.Sphere CA x)=P.map (BottPeriodicity.evaluationStar Cut.Sphere CA x) := by
    rw [Matrix.map_mul]
    change supportedSphereFamily e he f x*supportedSphereFamily e he f x=supportedSphereFamily e he f x
    exact supportedSphereFamily_idem e he f hf x
  apply Matrix.ext
  intro i j
  apply ContinuousMap.ext
  intro x
  exact congrArg (fun M : Matrix d d CA=>M i j) (h x)

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereProjectionMatrix_orthogonal (e L : Matrix d d CK) (he : e*e=e) (heL : eᴴ*L=L*e)
    (f : C(Cut.Sphere,A)) (J : A) (hJ : ∀ x,star (f x)*J=J*f x) :
    (supportedSphereProjectionMatrix e he f)ᴴ*(scalarCoefficient L (sphereConstantRing (Y:=Y) J)).map (BottPeriodicity.constantStar Cut.Sphere CA)=
      (scalarCoefficient L (sphereConstantRing (Y:=Y) J)).map (BottPeriodicity.constantStar Cut.Sphere CA)*supportedSphereProjectionMatrix e he f := by
  let P := supportedSphereProjectionMatrix e he f
  let K := (scalarCoefficient L (sphereConstantRing (Y:=Y) J)).map (BottPeriodicity.constantStar Cut.Sphere CA)
  have h (x : Cut.Sphere) : (Pᴴ*K).map (BottPeriodicity.evaluationStar Cut.Sphere CA x)=
      (K*P).map (BottPeriodicity.evaluationStar Cut.Sphere CA x) := by
    rw [Matrix.map_mul,Matrix.map_mul]
    change star (supportedSphereFamily e he f x)*scalarCoefficient L (sphereConstantRing (Y:=Y) J)=
      scalarCoefficient L (sphereConstantRing (Y:=Y) J)*supportedSphereFamily e he f x
    exact supportedSphereFamily_orthogonal e L he heL f J hJ x
  apply Matrix.ext
  intro i j
  apply ContinuousMap.ext
  intro x
  exact congrArg (fun M : Matrix d d CA=>M i j) (h x)

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereTransport_U (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    {J : A} (f : C(Cut.Sphere,A)) (hJJ : J*J=1)
    (a : CylinderTransport (f OnePoint.infty) J (sphereCylinder f)) (w : I×LoopCircle) :
    (supportedSphereTransport e L he hLL heL f hJJ a).U w=supportedConstantRing e he (a.U w,1) := rfl

omit [NormedAlgebra ℝ A] [CompleteSpace A] [StarModule ℝ A] [SMulCommClass ℝ ℂ A] in
theorem supportedSphereTransport_V (e L : Matrix d d CK) (he : e*e=e) (hLL : L*L=1) (heL : eᴴ*L=L*e)
    {J : A} (f : C(Cut.Sphere,A)) (hJJ : J*J=1)
    (a : CylinderTransport (f OnePoint.infty) J (sphereCylinder f)) (w : I×LoopCircle) :
    (supportedSphereTransport e L he hLL heL f hJJ a).V w=supportedConstantRing e he (a.V w,1) := rfl

end Novikov.BottIndex
