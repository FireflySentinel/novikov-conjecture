module

public import Novikov.BottReduction
public import Novikov.MatrixSections
public import Novikov.WittMorita
public import Novikov.WittEquiv

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator TensorProduct nonZeroDivisors

namespace Novikov.BottIndex

open BottPeriodicity HermitianFormData

set_option backward.isDefEq.respectTransparency false

abbrev BottSphere := Cut.Sphere

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]

local instance surjectivityContinuousStar (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] : ContinuousStar C(Y,R) :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

section Matrix

variable {d : Type} [Fintype d] [DecidableEq d]

local notation "D" => Matrix d d R
local notation "S" => BottSphere
local notation "CA" => C(S,R)

local instance surjectivityMatrixTopology : TopologicalSpace D :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing D)))))

local instance surjectivityMatrixContinuousStar : ContinuousStar D :=
  inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
theorem continuous_cornerHom (k : d) : Continuous (cornerHom (R:=R) k) := by
  apply continuous_matrix
  intro i j
  by_cases h : i=k ∧ j=k
  · rcases h with ⟨hi,hj⟩
    subst i j
    change Continuous fun a : R => Matrix.single k k a k k
    have he : (fun a : R => Matrix.single k k a k k)=id := by
      funext a
      exact Matrix.single_apply_same k k a
    rw [he]
    exact continuous_id
  · change Continuous fun a : R => Matrix.single k k a i j
    simpa only [Matrix.single_apply,Ne.symm,show ¬(k=i ∧ k=j) from (fun h' => h ⟨h'.1.symm,h'.2.symm⟩),ite_false] using
      (continuous_const : Continuous (fun _ : R => (0:R)))

omit [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] in
theorem cornerHom_smul_complex (k : d) (c : ℂ) (a : R) : cornerHom k (c•a)=c•cornerHom k a := by
  ext i j
  change Matrix.single k k (c•a) i j=(c•Matrix.single k k a) i j
  simp only [Matrix.single_apply,Matrix.smul_apply]
  split_ifs <;> simp

def sphereCornerStar (k : d) : CA →⋆ₙ+* C(S,D) :=
  functionStarMap S (cornerHom k) (continuous_cornerHom k)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereCornerStar_eq (k : d) :
    sphereCornerStar (R:=R) k =
      (Cut.sectionMatrixEquiv (Y:=S) (R:=R) (d:=d)).toNonUnitalStarRingHom.comp (cornerHom k) := by
  ext a x i j
  change Matrix.single k k (a x) i j=Matrix.single k k a i j x
  simp only [Matrix.single_apply]
  split_ifs <;> rfl

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereCornerStar_injective (k : d) :
    Function.Injective (RationalWitt.map (sphereCornerStar (R:=R) k)) := by
  rw [sphereCornerStar_eq,RationalWitt.map_comp]
  let e := rationalWittEquiv (Cut.sectionMatrixEquiv (Y:=S) (R:=R) (d:=d))
  let f := RationalWitt.matrixCornerEquiv (R:=CA) k
  have hf : Function.Injective (RationalWitt.map (cornerHom (R:=CA) k)) := by
    have h := f.injective
    change Function.Injective ⇑f.toLinearMap at h
    rw [RationalWitt.matrixCornerEquiv_toLinearMap] at h
    exact h
  exact e.injective.comp hf

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereSectionMatrix_constant (J : D) :
    Cut.sectionMatrixEquiv (J.map (constantStar S R))=constantStar S D J := by
  ext x i j
  rfl

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem map_oneDim_sphereSection (p J : Matrix d d CA) (hp : p*p=p)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p) :
    let f := Cut.sectionMatrixEquiv (Y:=S) (R:=R) (d:=d)
    let P := f p
    let L := f J
    (oneDimForm p J hp hJ hJJ hpJ).map f.toNonUnitalStarRingHom =
      oneDimForm P L (by rw [← map_mul,hp]) (by rw [← map_star,Matrix.star_eq_conjTranspose,hJ])
        (by rw [← map_mul,hJJ,map_one]) (by rw [← map_star,Matrix.star_eq_conjTranspose,← map_mul,← map_mul,hpJ]) := by
  dsimp only
  let f := (Cut.sectionMatrixEquiv (Y:=S) (R:=R) (d:=d)).toNonUnitalStarRingHom
  apply HermitianFormData.ext'
  · apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    rfl
  · apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    change f ((diagonal (fun _ : Fin 1=>J)*diagonal (fun _ : Fin 1=>p)) 0 0)=
      (diagonal (fun _ : Fin 1=>f J)*diagonal (fun _ : Fin 1=>f p)) 0 0
    simp only [Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,map_mul]
  · apply Matrix.ext
    intro i j
    fin_cases i
    fin_cases j
    change f ((diagonal (fun _ : Fin 1=>p)*diagonal (fun _ : Fin 1=>J)) 0 0)=
      (diagonal (fun _ : Fin 1=>f p)*diagonal (fun _ : Fin 1=>f J)) 0 0
    simp only [Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_eq,map_mul]

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereProjectionCorner_class (k : d) (p : Matrix d d CA) (J : D)
    (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hJstar : (J.map (constantStar S R))ᴴ=J.map (constantStar S R))
    (hJsq : J.map (constantStar S R)*J.map (constantStar S R)=1)
    (hpJ : pᴴ*J.map (constantStar S R)=J.map (constantStar S R)*p) :
    let P := Cut.sectionMatrixEquiv p
    let L := constantStar S D J
    let e := (Cut.sectionMatrixEquiv (Y:=S) (R:=R) (d:=d)).toNonUnitalStarRingHom
    Witt.map (sphereCornerStar (R:=R) k) (Witt.ofData (projectionForm p (J.map (constantStar S R)) hp hJstar hJsq hpJ)) =
      Witt.ofData (oneDimForm P L
        (by change e p*e p=e p; rw [← map_mul,hp])
        (by rw [← map_star]; exact congrArg (constantStar S D) hJ)
        (by rw [← map_mul,hJJ]; rfl)
        (by change star (e p)*constantStar S D J=constantStar S D J*e p
            rw [← sphereSectionMatrix_constant J]
            change star (e p)*e (J.map (constantStar S R)) = e (J.map (constantStar S R))*e p
            rw [← map_star,Matrix.star_eq_conjTranspose,← map_mul,← map_mul,hpJ])) := by
  dsimp only
  rw [sphereCornerStar_eq,Witt.map_comp,AddMonoidHom.comp_apply,← oneDim_corner_class k p _ hp hJstar hJsq hpJ,
    Witt.map_ofData]
  have he := map_oneDim_sphereSection p (J.map (constantStar S R)) hp hJstar hJsq hpJ
  dsimp only at he
  rw [he]
  congr 1

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereCorner_eval (k : d) (x : RationalWitt CA) :
    sphereEvaluation D (RationalWitt.map (sphereCornerStar (R:=R) k) x)=
      RationalWitt.map (cornerHom k) (sphereEvaluation R x) := by
  let f : R →⋆ₙ+* D := cornerHom k
  let g : CA →⋆ₙ+* C(S,D) := sphereCornerStar k
  let eA := evaluationStar S R OnePoint.infty
  let eD := evaluationStar S D OnePoint.infty
  have h : eD.comp g=f.comp eA := functionStarMap_evaluation S f (continuous_cornerHom k) _
  have hm : RationalWitt.map (eD.comp g) x=RationalWitt.map (f.comp eA) x :=
    congrArg (fun m : CA →⋆ₙ+* D=>RationalWitt.map m x) h
  rw [RationalWitt.map_comp g eD,RationalWitt.map_comp eA f,LinearMap.comp_apply,LinearMap.comp_apply] at hm
  exact hm

end Matrix

section Reduction

attribute [local instance] surjectivityMatrixTopology surjectivityMatrixContinuousStar

local notation "S" => BottSphere

def OneDimSphereBottCover (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R] {δ : ℝ} (hδ : 0<δ) : Prop :=
  ∀ (P : C(S,R)) (J : R) (hP : P*P=P) (hJ : star J=J) (hJJ : J*J=1)
    (hPJ : star P*constantStar S R J=constantStar S R J*P),
  let L := constantStar S R J
  let x : RationalWitt C(S,R) := (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (oneDimForm P L hP
    (by unfold L; rw [← map_star,hJ])
    (by unfold L; rw [← map_mul,hJJ]; rfl) hPJ)
  sphereEvaluation R x=0 → ∃ b : RationalWitt R, betaRational R hδ b=x

theorem oneDimSphereBottCover_subsingleton [Subsingleton R] {δ : ℝ} (hδ : 0<δ) :
    OneDimSphereBottCover R hδ := by
  intro P J hP hJ hJJ hPJ
  dsimp only
  intro _
  refine ⟨0,?_⟩
  rw [map_zero]
  have he : ∀ a : HermitianFormData C(S,R) (Fin 1), a=zeroForm (Fin 1) :=
    fun _=>HermitianFormData.ext' (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  let L := constantStar S R J
  have hL : star L=L := by unfold L; rw [← map_star,hJ]
  have hLL : L*L=1 := by unfold L; rw [← map_mul,hJJ]; rfl
  rw [he (oneDimForm P L hP hL hLL hPJ),Witt.ofData_zeroForm,TensorProduct.tmul_zero]

theorem betaSpan_of_oneDim {δ : ℝ} (hδ : 0<δ)
    (H : ∀ (d : Type) [Fintype d] [DecidableEq d], OneDimSphereBottCover (Matrix d d R) hδ)
    (b : HermitianForm C(S,R)) (hb : sphereEvaluation R (RationalWitt.of b)=0) :
    ∃ a : RationalWitt R, betaRational R hδ a=RationalWitt.of b := by
  let X := Fin b.size⊕Fin 1
  let d := X⊕X
  let k : d := .inl (.inr 0)
  let D := Matrix d d R
  let b' : HermitianFormData C(S,R) X := b.data.orthogonalSum (zeroForm (Fin 1))
  have hB : Witt.ofData b'=Witt.of b := by
    change Witt.ofData (b.data.orthogonalSum (zeroForm (Fin 1)))=_
    rw [Witt.ofData_sum,Witt.ofData_zeroForm,add_zero,Witt.ofData_fin]
  obtain ⟨p,hp,hpJ,⟨e⟩⟩ := exists_freeProjection b'
  let J : D := freeHyperbolicPairing
  let Jc := J.map (constantStar S R)
  have hJ : Jᴴ=J := freeHyperbolicPairing_star
  have hJJ : J*J=1 := freeHyperbolicPairing_sq
  have heJ : Jc=(freeHyperbolicPairing : Matrix d d C(S,R)) :=
    map_freeHyperbolicPairing (constantStar S R) rfl
  have hcJ : Jcᴴ=Jc := by rw [heJ]; exact freeHyperbolicPairing_star
  have hcJJ : Jc*Jc=1 := by rw [heJ]; exact freeHyperbolicPairing_sq
  have hcPJ : pᴴ*Jc=Jc*p := by rwa [heJ]
  have hwt : Witt.ofData (projectionForm p Jc hp hcJ hcJJ hcPJ)=Witt.of b := by
    have he : projectionForm p Jc hp hcJ hcJJ hcPJ=
        projectionForm p freeHyperbolicPairing hp freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ := by
      apply HermitianFormData.ext'
      · rfl
      · change Jc*p=_
        rw [heJ]; rfl
      · change p*Jc=_
        rw [heJ]; rfl
    rw [he]
    exact (Witt.ofData_isometry _ _ e).symm.trans hB
  let f : Matrix d d C(S,R) ≃⋆+* C(S,D) := Cut.sectionMatrixEquiv
  let P := f p
  let L := constantStar S D J
  have hP : P*P=P := by unfold P; rw [← map_mul,hp]
  have hL : star L=L := by unfold L; rw [← map_star]; exact congrArg (constantStar S D) hJ
  have hLL : L*L=1 := by unfold L; rw [← map_mul,hJJ]; rfl
  have hFL : f Jc=L := sphereSectionMatrix_constant J
  have hPL : star P*L=L*P := by
    change star (f p)*L=L*f p
    rw [← hFL,← map_star,← map_mul,← map_mul]
    exact congrArg f hcPJ
  let x : RationalWitt C(S,D) := (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (oneDimForm P L hP hL hLL hPL)
  have hx : RationalWitt.map (sphereCornerStar (R:=R) k) (RationalWitt.of b)=x := by
    have hw := sphereProjectionCorner_class k p J hp hJ hJJ hcJ hcJJ hcPJ
    dsimp only at hw
    rw [hwt] at hw
    rw [RationalWitt.of,RationalWitt.map_tmul,hw]
  have hxe : sphereEvaluation D x=0 := by
    rw [← hx]
    have hm := sphereCorner_eval (R:=R) k (RationalWitt.of b)
    rw [hb,map_zero] at hm
    exact hm
  obtain ⟨a,ha⟩ := H d P J hP hJ hJJ hPL hxe
  let E := RationalWitt.matrixCornerEquiv (R:=R) k
  obtain ⟨c,hc⟩ := E.surjective a
  have hc' : RationalWitt.map (cornerHom k) c=a := by
    rw [← RationalWitt.matrixCornerEquiv_toLinearMap]
    exact hc
  refine ⟨c,sphereCornerStar_injective k ?_⟩
  have hn := DFunLike.congr_fun (betaRational_natural (cornerHom k) (continuous_cornerHom k)
    (cornerHom_smul_complex k) hδ) c
  change RationalWitt.map (sphereCornerStar (R:=R) k) (betaRational R hδ c)=
    betaRational D hδ (RationalWitt.map (cornerHom k) c) at hn
  rw [hn,hc',ha,hx]

theorem bottMap_surjective_of_oneDim {δ : ℝ} (hδ : 0<δ)
    (H : ∀ (d : Type) [Fintype d] [DecidableEq d], OneDimSphereBottCover (Matrix d d R) hδ) :
    Function.Surjective (bottMap R hδ) := by
  intro x
  let : IsLocalization ℤ⁰ ℚ := Rat.isFractionRing
  let mR := TensorProduct.mk ℤ ℚ (Witt R) 1
  let mS := TensorProduct.mk ℤ ℚ (Witt C(S,R)) 1
  have : IsLocalizedModule ℤ⁰ mR := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  have : IsLocalizedModule ℤ⁰ mS := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalizedModule.surj ℤ⁰ mS x.val
  obtain ⟨b,hb⟩ := Witt.exists_form a
  have he : (s : ℤ) • x.val=RationalWitt.of b := by
    rw [RationalWitt.of,hb]
    exact hs
  have heval : sphereEvaluation R (RationalWitt.of b)=0 := by
    rw [← he,map_smul,show sphereEvaluation R x.val=0 from x.property,smul_zero]
  obtain ⟨c,hc⟩ := betaSpan_of_oneDim hδ H b heval
  have hu : IsUnit (algebraMap ℤ (Module.End ℤ (RationalWitt R)) (s:ℤ)) := IsLocalizedModule.map_units mR s
  have hbij := (Module.End.isUnit_iff _).mp hu
  obtain ⟨y,hy⟩ := hbij.surjective c
  refine ⟨y,Subtype.ext (IsLocalizedModule.smul_injective mS s ?_)⟩
  change (s : ℤ) • betaRational R hδ y=(s : ℤ) • x.val
  rw [← map_smul,show (s : ℤ) • y=c from hy,hc,he]

end Reduction

end Novikov.BottIndex
