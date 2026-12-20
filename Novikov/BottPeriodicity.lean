module

public import NovikovDefinitions.BottCoordinate
public import Novikov.BottProduct
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

noncomputable section

open scoped TensorProduct Matrix Classical unitInterval
open Matrix Novikov.Cut

namespace Novikov.BottPeriodicity

@[simp] theorem evaluation_constant (Y R : Type*) [TopologicalSpace Y] [NormedRing R] [StarRing R] [ContinuousStar R]
    (x : Y) : (evaluationStar Y R x).comp (constantStar Y R)=NonUnitalStarRingHom.id R := by
  ext a
  rfl

@[simp] theorem evaluationStar_apply {Y R : Type*} [TopologicalSpace Y] [NormedRing R] [StarRing R] [ContinuousStar R]
    (x : Y) (f : C(Y,R)) : evaluationStar Y R x f=f x := rfl

@[simp] theorem constantStar_apply {Y R : Type*} [TopologicalSpace Y] [NormedRing R] [StarRing R] [ContinuousStar R]
    (a : R) (x : Y) : constantStar Y R a x=a := rfl

theorem witt_map_ofData {R S ι : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]
    [Fintype ι] (f : R →⋆ₙ+* S) (a : HermitianFormData R ι) :
    Witt.map f (Witt.ofData a)=Witt.ofData (a.map f) := by
  rw [Witt.ofData,Witt.map_of,Witt.ofData]
  congr 1

section Exterior

variable {Y R : Type*} [TopologicalSpace Y] [NormedRing R] [NormedAlgebra ℂ R]
  [StarRing R] [StarModule ℂ R] [ContinuousStar R]

theorem exterior_evaluation {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : HermitianFormData C(Y,ℂ) ι) (b : HermitianFormData C(Y,R) κ) (x : Y) :
    (HermitianFormData.exteriorProduct a b).map (evaluationStar Y R x) =
      (a.map (evaluationStar Y ℂ x)).exteriorProduct (b.map (evaluationStar Y R x)) := by
  apply HermitianFormData.ext' <;> ext i j <;>
    rfl

theorem exterior_evaluation_witt {ι : Type*} [Fintype ι]
    (a : HermitianFormData C(Y,ℂ) ι) (x : Y) :
    (Witt.map (evaluationStar Y R x)).comp (Witt.exterior (S := C(Y,R)) a) =
      (Witt.exterior (S := R) (a.map (evaluationStar Y ℂ x))).comp (Witt.map (evaluationStar Y R x)) := by
  apply Witt.hom_ext
  intro b
  simp only [AddMonoidHom.comp_apply,Witt.exterior_of,Witt.map_of,witt_map_ofData,exterior_evaluation]
  rfl

end Exterior

theorem line_reference_at_infinity {δ : ℝ} (hδ : 0 < δ) :
    (lineForm hδ).map (evaluationStar Sphere ℂ (OnePoint.infty : Sphere)) =
      scalarReferenceForm.map (evaluationStar Sphere ℂ (OnePoint.infty : Sphere)) := by
  have hp : (scalarLineFamily hδ).map (evaluationStar Sphere ℂ (OnePoint.infty : Sphere)) =
      (Column.third C(Sphere,ℂ)).map (evaluationStar Sphere ℂ (OnePoint.infty : Sphere)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  apply HermitianFormData.ext'
  · exact hp
  · change (scalarPairingFamily * scalarLineFamily hδ).map _ =
      (scalarPairingFamily * Column.third _).map _
    rw [Matrix.map_mul,Matrix.map_mul,hp]
  · change (scalarLineFamily hδ * scalarPairingFamily).map _ =
      (Column.third _ * scalarPairingFamily).map _
    rw [Matrix.map_mul,Matrix.map_mul,hp]

section Beta

variable (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
  [StarModule ℂ R] [ContinuousStar R]

theorem betaExterior_at_infinity {δ : ℝ} (hδ : 0 < δ) :
    (Witt.map (evaluationStar Sphere R (OnePoint.infty : Sphere))).comp (betaExterior R hδ)=0 := by
  apply Witt.hom_ext
  intro b
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,betaExterior,Witt.map_of,Witt.exterior_of,
    map_sub,witt_map_ofData,exterior_evaluation,line_reference_at_infinity,sub_self,
    AddMonoidHom.zero_apply]

@[simp] theorem betaRational_tmul {δ : ℝ} (hδ : 0 < δ) (r : ℚ) (b : Witt R) :
    betaRational R hδ (r ⊗ₜ[ℤ] b)=r ⊗ₜ[ℤ] betaExterior R hδ b :=
  TensorProduct.map_tmul _ _ _ _

theorem betaRational_at_infinity {δ : ℝ} (hδ : 0 < δ) :
    (RationalWitt.map (evaluationStar Sphere R (OnePoint.infty : Sphere))).comp (betaRational R hδ)=0 := by
  apply TensorProduct.ext'
  intro q b
  change RationalWitt.map (evaluationStar Sphere R (OnePoint.infty : Sphere))
    (betaRational R hδ (q ⊗ₜ[ℤ] b))=0
  rw [betaRational_tmul,RationalWitt.map_tmul]
  have h := DFunLike.congr_fun (betaExterior_at_infinity R hδ) b
  change Witt.map (evaluationStar Sphere R (OnePoint.infty : Sphere)) (betaExterior R hδ b)=0 at h
  rw [h,TensorProduct.tmul_zero]

def ReducedSphereWitt := (RationalWitt.map (evaluationStar Sphere R (OnePoint.infty : Sphere))).ker

def bottMap {δ : ℝ} (hδ : 0 < δ) : RationalWitt R →ₗ[ℤ] ReducedSphereWitt R :=
  (betaRational R hδ).codRestrict _ (fun b => by
    change RationalWitt.map (evaluationStar Sphere R (OnePoint.infty : Sphere)) (betaRational R hδ b)=0
    exact DFunLike.congr_fun (betaRational_at_infinity R hδ) b)

def sphereEvaluation : RationalWitt C(Sphere,R) →ₗ[ℤ] RationalWitt R :=
  RationalWitt.map (evaluationStar Sphere R (OnePoint.infty : Sphere))

def sphereSection : RationalWitt R →ₗ[ℤ] RationalWitt C(Sphere,R) :=
  RationalWitt.map (constantStar Sphere R)

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem sphereEvaluation_section : (sphereEvaluation R).comp (sphereSection R)=LinearMap.id := by
  unfold sphereEvaluation sphereSection
  rw [← RationalWitt.map_comp,evaluation_constant,RationalWitt.map_id]

def sphereSplit : RationalWitt C(Sphere,R) ≃ₗ[ℤ]
    (RationalWitt R × ReducedSphereWitt R) where
  toFun b := ⟨sphereEvaluation R b, ⟨b-sphereSection R (sphereEvaluation R b),by
    change sphereEvaluation R (b-sphereSection R (sphereEvaluation R b))=0
    rw [map_sub]
    have h := DFunLike.congr_fun (sphereEvaluation_section R) (sphereEvaluation R b)
    change sphereEvaluation R (sphereSection R (sphereEvaluation R b))=sphereEvaluation R b at h
    rw [h,sub_self]⟩⟩
  invFun b := sphereSection R b.1+b.2.val
  left_inv b := by dsimp; abel
  right_inv b := by
    have hb : sphereEvaluation R b.2.val=0 := b.2.property
    have h := DFunLike.congr_fun (sphereEvaluation_section R) b.1
    change sphereEvaluation R (sphereSection R b.1)=b.1 at h
    ext
    · change sphereEvaluation R (sphereSection R b.1+b.2.val)=b.1
      rw [map_add,h,hb,add_zero]
    · change sphereSection R b.1+b.2.val - sphereSection R
          (sphereEvaluation R (sphereSection R b.1+b.2.val))=b.2.val
      rw [map_add,h,hb,add_zero]
      abel
  map_add' a b := by
    ext <;> simp only [map_add,Prod.fst_add,Prod.snd_add,Submodule.coe_add]
    abel
  map_smul' r a := by
    ext <;> simp only [map_smul,Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_sub,RingHom.id_apply]

theorem betaExterior_on_form {δ : ℝ} (hδ : 0 < δ) (b : HermitianForm R) :
    betaExterior R hδ (Witt.of b) =
      Witt.ofData ((lineForm hδ).exteriorProduct (b.map (constantStar Sphere R)).data) -
      Witt.ofData (scalarReferenceForm.exteriorProduct (b.map (constantStar Sphere R)).data) := by
  simp only [betaExterior,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,Witt.map_of,Witt.exterior_of]

theorem betaRational_on_form {δ : ℝ} (hδ : 0 < δ) (b : HermitianForm R) :
    betaRational R hδ (RationalWitt.of b) =
      (1:ℚ) ⊗ₜ[ℤ] (Witt.ofData ((lineForm hδ).exteriorProduct
          (b.map (constantStar Sphere R)).data) -
        Witt.ofData (scalarReferenceForm.exteriorProduct (b.map (constantStar Sphere R)).data)) := by
  rw [RationalWitt.of,betaRational_tmul,betaExterior_on_form]

end Beta

section Natural

variable {R D : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
  [StarModule ℂ R] [ContinuousStar R]
  [NormedRing D] [NormedAlgebra ℂ D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

def functionStarMap (Y : Type*) [TopologicalSpace Y] (f : R →⋆ₙ+* D)
    (hf : Continuous f) : C(Y,R) →⋆ₙ+* C(Y,D) where
  toFun a := ⟨fun y => f (a y),hf.comp a.continuous⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp
  map_star' _ := by ext; exact map_star f _

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [NormedAlgebra ℂ D] [StarModule ℂ D] in
@[simp] theorem functionStarMap_constant (Y : Type*) [TopologicalSpace Y]
    (f : R →⋆ₙ+* D) (hf : Continuous f) :
    (functionStarMap Y f hf).comp (constantStar Y R) =
      (constantStar Y D).comp f := by ext a y; rfl

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [NormedAlgebra ℂ D] [StarModule ℂ D] in
theorem functionStarMap_evaluation (Y : Type*) [TopologicalSpace Y]
    (f : R →⋆ₙ+* D) (hf : Continuous f) (y : Y) :
    (evaluationStar Y D y).comp (functionStarMap Y f hf) =
      f.comp (evaluationStar Y R y) := by ext a; rfl

theorem map_exterior_function (Y : Type*) [TopologicalSpace Y]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : R →⋆ₙ+* D) (hf : Continuous f) (hlin : ∀ (c : ℂ) (x : R), f (c • x)=c • f x)
    (a : HermitianFormData C(Y,ℂ) ι) (b : HermitianFormData C(Y,R) κ) :
    (a.exteriorProduct b).map (functionStarMap Y f hf)=
      a.exteriorProduct (b.map (functionStarMap Y f hf)) := by
  apply HermitianFormData.ext' <;> ext i j y <;> exact hlin _ _

theorem witt_exterior_function (Y : Type*) [TopologicalSpace Y]
    {ι : Type*} [Fintype ι]
    (f : R →⋆ₙ+* D) (hf : Continuous f) (hlin : ∀ (c : ℂ) (x : R), f (c • x)=c • f x)
    (a : HermitianFormData C(Y,ℂ) ι) :
    (Witt.map (functionStarMap Y f hf)).comp (Witt.exterior (S := C(Y,R)) a) =
      (Witt.exterior (S := C(Y,D)) a).comp (Witt.map (functionStarMap Y f hf)) := by
  apply Witt.hom_ext
  intro b
  simp only [AddMonoidHom.comp_apply,Witt.map_of,Witt.exterior_of,witt_map_ofData,
    map_exterior_function Y f hf hlin]
  rfl

theorem betaExterior_natural (f : R →⋆ₙ+* D) (hf : Continuous f)
    (hlin : ∀ (c : ℂ) (x : R), f (c • x)=c • f x)
    {δ : ℝ} (hδ : 0 < δ) :
    (Witt.map (functionStarMap Sphere f hf)).comp (betaExterior R hδ)=
      (betaExterior D hδ).comp (Witt.map f) := by
  apply Witt.hom_ext
  intro b
  simp only [AddMonoidHom.comp_apply,Witt.map_of,betaExterior,AddMonoidHom.sub_apply,map_sub,
    Witt.exterior_of,witt_map_ofData,map_exterior_function Sphere f hf hlin,
    HermitianForm.map]
  congr 2

theorem betaRational_natural (f : R →⋆ₙ+* D) (hf : Continuous f)
    (hlin : ∀ (c : ℂ) (x : R), f (c • x)=c • f x)
    {δ : ℝ} (hδ : 0 < δ) :
    (RationalWitt.map (functionStarMap Sphere f hf)).comp (betaRational R hδ)=
      (betaRational D hδ).comp (RationalWitt.map f) := by
  apply TensorProduct.ext'
  intro q b
  change RationalWitt.map (functionStarMap Sphere f hf) (betaRational R hδ (q ⊗ₜ[ℤ] b)) =
    betaRational D hδ (RationalWitt.map f (q ⊗ₜ[ℤ] b))
  rw [betaRational_tmul,RationalWitt.map_tmul,RationalWitt.map_tmul,betaRational_tmul]
  exact congrArg (fun a => q ⊗ₜ[ℤ] a) (DFunLike.congr_fun (betaExterior_natural f hf hlin hδ) b)

end Natural

def betaClass {δ : ℝ} (hδ : 0 < δ) : ReducedSphereWitt ℂ :=
  ⟨(1:ℚ) ⊗ₜ[ℤ] (Witt.ofData (lineForm hδ)-Witt.ofData scalarReferenceForm),by
    change RationalWitt.map (evaluationStar Sphere ℂ (OnePoint.infty : Sphere))
      ((1:ℚ) ⊗ₜ[ℤ] (Witt.ofData (lineForm hδ)-Witt.ofData scalarReferenceForm))=0
    simp only [RationalWitt.map_tmul,map_sub,witt_map_ofData,line_reference_at_infinity,sub_self,TensorProduct.tmul_zero]⟩

def scalarFrame (δ ξ t : ℝ) : Fin 3 → ℂ :=
  let a := (1:ℂ)+(chi δ t:ℂ)*(loop ξ-1)
  Column.col a (star a)

def scalarFrameDual (δ ξ t : ℝ) : Fin 3 → ℂ :=
  let a := (1:ℂ)+(chi δ t:ℂ)*(loop ξ-1)
  Column.row a (star a)

theorem scalarFrame_projection (δ ξ t : ℝ) :
    Matrix.vecMulVec (scalarFrame δ ξ t) (scalarFrameDual δ ξ t)=scalarLine δ ξ t :=
  rfl

theorem scalarFrame_isometry (δ ξ t : ℝ) : scalarFrameDual δ ξ t ⬝ᵥ scalarFrame δ ξ t=1 :=
  Column.inner _ _

theorem scalarFrame_upper {δ ξ t : ℝ} (hδ : 0 < δ) (ht : δ≤t) :
    scalarFrame δ ξ t=![0,0,1] := by
  unfold scalarFrame
  rw [chi_of_ge hδ ht]
  simp [Column.col]

theorem scalarFrame_lower {δ ξ t : ℝ} (hδ : 0 < δ) (ht : t≤ -δ) :
    scalarFrame δ ξ t=![0,0,loop ξ] := by
  have ha : (1:ℂ)+(chi δ t:ℂ)*(loop ξ-1)=loop ξ := by
    rw [chi_of_le hδ ht]; simp
  unfold scalarFrame
  rw [ha]
  dsimp only [Column.col]
  rw [(loop_unitary ξ).2]
  simp

def scalarLowerFrame (δ ξ t : ℝ) : Fin 3 → ℂ := fun i => scalarFrame δ ξ t i*star (loop ξ)

theorem scalarLowerFrame_transition (δ ξ t : ℝ) :
    ∀ i, scalarLowerFrame δ ξ t i*loop ξ=scalarFrame δ ξ t i := by
  intro i
  rw [scalarLowerFrame,mul_assoc,(loop_unitary ξ).2,mul_one]

theorem scalarLowerFrame_constant {δ ξ t : ℝ} (hδ : 0 < δ) (ht : t≤ -δ) :
    scalarLowerFrame δ ξ t=![0,0,1] := by
  funext i
  rw [scalarLowerFrame,scalarFrame_lower hδ ht]
  fin_cases i
  · simp
  · simp
  · exact (loop_unitary ξ).1

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def scalarClutchLoop : Path (↑(0:ℝ) : AddCircle (1:ℝ)) (↑(0:ℝ)) := AddCircle.zsmulLoop 1 0 1

theorem scalarClutchLoop_winding :
    AddCircle.windingNumber (p := 1) (.of (.mk scalarClutchLoop))=1 := by
  exact AddCircle.windingNumber_zsmulLoop (p := 1) 0 1

theorem scalarClutchLoop_formula (t : I) :
    (AddCircle.toCircle (scalarClutchLoop t) : ℂ)=loop (2*(t:ℝ)-1) := by
  have ht : ramp ((2*(t:ℝ)-1+1)/2)=(t:ℝ) := by
    have he : (2*(t:ℝ)-1+1)/2=(t:ℝ) := by ring
    rw [he]
    unfold ramp
    rw [min_eq_right t.property.2,max_eq_right t.property.1]
  have hcl : scalarClutchLoop t=(↑(t:ℝ) : AddCircle (1:ℝ)) := by
    change (↑((1:ℤ) • ((t:ℝ)*1)+(0:ℝ)) : AddCircle (1:ℝ))=↑(t:ℝ)
    simp
  rw [hcl,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  unfold loop
  rw [ht]
  congr 1
  push_cast
  ring

end Novikov.BottPeriodicity
