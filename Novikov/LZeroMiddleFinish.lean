module

public import Novikov.LZeroMiddleComponents
public import Novikov.LZeroMiddleMatrix

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped Matrix

namespace Novikov

variable {R : Type*} [Ring R] [StarRing R]

def karoubiMorphismMatrix {P Q : Karoubi (Mat_ (SingleObj R))} (f : P ⟶ Q) :
    Matrix Q.X.ι P.X.ι R :=
  matrixOfMorphism (Equiv.refl _) (Equiv.refl _) f.f

omit [StarRing R] in
theorem karoubiMorphismMatrix_comp {P Q S : Karoubi (Mat_ (SingleObj R))}
    (f : P ⟶ Q) (g : Q ⟶ S) :
    karoubiMorphismMatrix (f≫g)=karoubiMorphismMatrix g*karoubiMorphismMatrix f :=
  matrixOfMorphism_comp (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) f.f g.f

omit [StarRing R] in
theorem karoubiMorphismMatrix_zero (P Q : Karoubi (Mat_ (SingleObj R))) :
    karoubiMorphismMatrix (0 : P ⟶ Q)=0 := rfl

omit [StarRing R] in
theorem karoubiMorphismMatrix_add {P Q : Karoubi (Mat_ (SingleObj R))} (f g : P ⟶ Q) :
    karoubiMorphismMatrix (f+g)=karoubiMorphismMatrix f+karoubiMorphismMatrix g := rfl

omit [StarRing R] in
theorem karoubiMorphismMatrix_neg {P Q : Karoubi (Mat_ (SingleObj R))} (f : P ⟶ Q) :
    karoubiMorphismMatrix (-f)=-(karoubiMorphismMatrix f) := rfl

omit [StarRing R] in
theorem karoubiMorphismMatrix_sub {P Q : Karoubi (Mat_ (SingleObj R))} (f g : P ⟶ Q) :
    karoubiMorphismMatrix (f-g)=karoubiMorphismMatrix f-karoubiMorphismMatrix g := by
  rw [sub_eq_add_neg,karoubiMorphismMatrix_add,karoubiMorphismMatrix_neg,sub_eq_add_neg]

theorem karoubiMorphismMatrix_adjoint {P Q : Karoubi (Mat_ (SingleObj R))} (f : P ⟶ Q) :
    karoubiMorphismMatrix ((singleObjAdjointData R).matrixAdjointData.projectiveAdjoint f)=
      (karoubiMorphismMatrix f)ᴴ := rfl

theorem karoubiMorphismMatrix_transpose {P Q : Karoubi (Mat_ (SingleObj R))}
    (f : (singleObjAdjointData R).matrixAdjointData.projectiveDualObj P ⟶ Q) :
    karoubiMorphismMatrix ((singleObjAdjointData R).matrixAdjointData.pairingTranspose f)=
      (karoubiMorphismMatrix f)ᴴ := rfl

omit [StarRing R] in
theorem karoubiMorphismMatrix_left {P Q : Karoubi (Mat_ (SingleObj R))} (f : P ⟶ Q) :
    karoubiMorphismMatrix (𝟙 Q)*karoubiMorphismMatrix f=karoubiMorphismMatrix f := by
  rw [← karoubiMorphismMatrix_comp,Category.comp_id]

omit [StarRing R] in
theorem karoubiMorphismMatrix_right {P Q : Karoubi (Mat_ (SingleObj R))} (f : P ⟶ Q) :
    karoubiMorphismMatrix f*karoubiMorphismMatrix (𝟙 P)=karoubiMorphismMatrix f := by
  rw [← karoubiMorphismMatrix_comp,Category.id_comp]

omit [StarRing R] in
theorem karoubiMorphismMatrix_corner {P Q : Karoubi (Mat_ (SingleObj R))} (f : P ⟶ Q) :
    karoubiMorphismMatrix (𝟙 Q)*karoubiMorphismMatrix f*karoubiMorphismMatrix (𝟙 P)=
      karoubiMorphismMatrix f := by
  rw [karoubiMorphismMatrix_left,karoubiMorphismMatrix_right]

theorem karoubiMorphismMatrix_dual_id (P : Karoubi (Mat_ (SingleObj R))) :
    karoubiMorphismMatrix (𝟙 ((singleObjAdjointData R).matrixAdjointData.projectiveDualObj P)) =
      (karoubiMorphismMatrix (𝟙 P))ᴴ := rfl

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace AdditiveAdjoint

variable [Algebra ℝ R] [StarModule ℝ R]

local notation "adj" => singleObjAdjointData
local notation "mat" => karoubiMorphismMatrix

set_option backward.isDefEq.respectTransparency false in
theorem witt_zero_of_middleCone_split {ι : Type} [Fintype ι] (a : HermitianFormData R ι)
    (half : ProjectiveHomUniqueHalf (C:=Mat_ (SingleObj R)))
    {Y : ProjectiveChain (C:=Mat_ (SingleObj R))}
    (f : zeroDegreeChain (hermitianProjective a) ⟶ Y)
    (B : RelativeSymmetricStructure (adj R).matrixAdjointData f 1)
    (hB : B.boundaryStructure.leading ⟨(0,0),rfl⟩=(hermitianDegreeZeroIso a).hom)
    (U : (adj R).matrixAdjointData.projectiveDualChain 1 Y ⟶ homotopyCofiber f)
    (hU : ∀ i, U.f i=B.relativeComponent (adj R).matrixAdjointData i)
    (hY₂ : IsZero (Y.X 2))
    (h : let d := (adj R).matrixAdjointData
         let W := (middleCone d f U).X 1
         ∃ (s : Y.X 0 ⟶ W) (k : W ⟶ d.projectiveDualObj (Y.X 0)),
           s≫middleConeOut d f U=𝟙 _ ∧ middleConeIn d f U≫middleConeOut d f U=0 ∧
           middleConeOut d f U≫s+k≫middleConeIn d f U=𝟙 W) : Witt.ofData a=0 := by
  let d := (adj R).matrixAdjointData
  let W := (middleCone d f U).X 1
  let p := mat (𝟙 W)
  let q := mat (𝟙 (Y.X 1))
  let r := mat (𝟙 (Y.X 0))
  let c₀ : hermitianProjective a ⟶ Y.X 0 := f.f 0
  let η₀ : d.projectiveDualObj (Y.X 1) ⟶ Y.X 0 := B.leading ⟨(1,0),rfl⟩
  let θ₀ : d.projectiveDualObj (Y.X 0) ⟶ Y.X 1 := B.leading ⟨(0,1),rfl⟩
  let T₀ : d.projectiveDualObj (Y.X 1) ⟶ Y.X 1 :=
    halfAddEquiv (half _ _) (B.higher 0 ⟨(1,1),rfl⟩)
  let c : Matrix (Y.X 0).X.ι ι R := mat c₀
  let dy := mat (Y.d 1 0)
  let η : Matrix (Y.X 0).X.ι (Y.X 1).X.ι R := @karoubiMorphismMatrix R _ (d.projectiveDualObj (Y.X 1)) (Y.X 0) η₀
  let θ : Matrix (Y.X 1).X.ι (Y.X 0).X.ι R := @karoubiMorphismMatrix R _ (d.projectiveDualObj (Y.X 0)) (Y.X 1) θ₀
  let T : Matrix (Y.X 1).X.ι (Y.X 1).X.ι R := @karoubiMorphismMatrix R _ (d.projectiveDualObj (Y.X 1)) (Y.X 1) T₀
  let ei : Matrix W.X.ι ι R := mat (middleConeInBoundary d f U)
  let ej : Matrix W.X.ι (Y.X 1).X.ι R := mat (middleConeInInterior d f U)
  let ek : Matrix W.X.ι (Y.X 1).X.ι R := @karoubiMorphismMatrix R _ (d.projectiveDualObj (Y.X 1)) W (middleConeInDual d f U)
  let pi : Matrix ι W.X.ι R := mat (middleConeProjBoundary d f U)
  let pj : Matrix (Y.X 1).X.ι W.X.ι R := mat (middleConeProjInterior d f U)
  let pk : Matrix (Y.X 1).X.ι W.X.ι R := @karoubiMorphismMatrix R _ W (d.projectiveDualObj (Y.X 1)) (middleConeProjDual d f U)
  let M := fromCols ei (fromCols ej ek)
  let N := fromRows pi (fromRows pj pk)
  have hq : q*q=q := karoubiMorphismMatrix_left _
  let a' := a.negative.orthogonalSum (HermitianFormData.hyperbolic q hq)
  have hr : r*r=r := karoubiMorphismMatrix_left _
  have hpa : mat (𝟙 (hermitianProjective a))=a.projection := rfl
  have hqa : mat (𝟙 (d.projectiveDualObj (Y.X 1)))=qᴴ := karoubiMorphismMatrix_dual_id _
  have hπ := d.middleConeProjections_identities f U
  obtain ⟨hii,hji,hki,hij,hjj,hkj,hik,hjk,hkk⟩ := hπ
  have hii' : pi*ei=a.projection := by
    rw [← hpa,← karoubiMorphismMatrix_comp,hii]
  have hji' : pj*ei=0 := by rw [← karoubiMorphismMatrix_comp,hji,karoubiMorphismMatrix_zero]
  have hki' : pk*ei=0 := by rw [← karoubiMorphismMatrix_comp,hki,karoubiMorphismMatrix_zero]
  have hij' : pi*ej=0 := by rw [← karoubiMorphismMatrix_comp,hij,karoubiMorphismMatrix_zero]
  have hjj' : pj*ej=q := by rw [← karoubiMorphismMatrix_comp,hjj]
  have hkj' : pk*ej=0 := by rw [← karoubiMorphismMatrix_comp,hkj,karoubiMorphismMatrix_zero]
  have hik' : pi*ek=0 := by rw [← karoubiMorphismMatrix_comp,hik,karoubiMorphismMatrix_zero]
  have hjk' : pj*ek=0 := by rw [← karoubiMorphismMatrix_comp,hjk,karoubiMorphismMatrix_zero]
  have hkk' : pk*ek=qᴴ := by rw [← karoubiMorphismMatrix_comp,hkk,hqa]
  have hMN : M*N=p := by
    have hh := congrArg (fun z : W ⟶ W => mat z) (d.middleConeIn_projections f U)
    simp only [karoubiMorphismMatrix_add,karoubiMorphismMatrix_comp] at hh
    change ei*pi+ej*pj+ek*pk=p at hh
    simpa only [M,N,fromCols_mul_fromRows,add_assoc] using hh
  have hNM : N*M=a'.projection := by
    change _ = fromBlocks a.projection 0 0 (fromBlocks q 0 0 qᴴ)
    simp only [N,M,mul_fromCols,fromRows_mul,hii',hji',hki',hij',hjj',hkj',hik',hjk',hkk',fromRows_zero]
    apply Matrix.ext
    rintro (i | (i | i)) (j | (j | j)) <;> rfl
  have hpM : p*M=M := by
    have h₁ : p*ei=ei := karoubiMorphismMatrix_left (middleConeInBoundary d f U)
    have h₂ : p*ej=ej := karoubiMorphismMatrix_left (middleConeInInterior d f U)
    have h₃ : p*ek=ek := karoubiMorphismMatrix_left (middleConeInDual d f U)
    simp only [M,mul_fromCols,h₁,h₂,h₃]
  have hNp : N*p=N := by
    have h₁ : pi*p=pi := karoubiMorphismMatrix_right (middleConeProjBoundary d f U)
    have h₂ : pj*p=pj := karoubiMorphismMatrix_right (middleConeProjInterior d f U)
    have h₃ : pk*p=pk := karoubiMorphismMatrix_right (middleConeProjDual d f U)
    simp only [N,fromRows_mul,h₁,h₂,h₃]
  have hMp : M*a'.projection=M := by rw [← hNM,← Matrix.mul_assoc,hMN,hpM]
  obtain ⟨s,k,hs,hi,hsk⟩ := h
  let F : Matrix (Y.X 0).X.ι W.X.ι R := mat (middleConeOut d f U)
  let I : Matrix W.X.ι (Y.X 0).X.ι R := @karoubiMorphismMatrix R _ (d.projectiveDualObj (Y.X 0)) W (middleConeIn d f U)
  let S : Matrix W.X.ι (Y.X 0).X.ι R := mat s
  let K : Matrix (Y.X 0).X.ι W.X.ι R := @karoubiMorphismMatrix R _ W (d.projectiveDualObj (Y.X 0)) k
  have hFp : F*p=F := karoubiMorphismMatrix_right _
  have hPSr : p*S*r=S := karoubiMorphismMatrix_corner s
  have hFS : F*S=r := by rw [← karoubiMorphismMatrix_comp,hs]
  have hFI : F*I=0 := by rw [← karoubiMorphismMatrix_comp,hi,karoubiMorphismMatrix_zero]
  have hIK : I*K+S*F=p := by
    rw [← karoubiMorphismMatrix_comp,← karoubiMorphismMatrix_comp,← karoubiMorphismMatrix_add]
    exact congrArg mat (by rw [add_comm]; exact hsk)
  obtain ⟨hS,hfs,hfi,hspan⟩ := HermitianFormData.transport_middle_splitting p a'.projection r
    M N hMN hNM hMp hNp F I S K hFp hPSr hFS hFI hIK
  have hFM : F*M=fromCols c (fromCols dy η) := by
    have h₁ : F*ei=c := by rw [← karoubiMorphismMatrix_comp,middleConeInBoundary_out]
    have h₂ : F*ej=dy := by rw [← karoubiMorphismMatrix_comp,middleConeInInterior_out]
    have h₃ : F*ek=η := by
      rw [← karoubiMorphismMatrix_comp,middleConeInDual_out d f U B (hU 0)]
    simp only [M,mul_fromCols,h₁,h₂,h₃]
  have hin := d.middleConeIn_components f U B (hU 1) _ hB
  have hI : I=ei*(-(a.inverse*cᴴ))+ej*θ+ek*dyᴴ := by
    have hh := congrArg (fun z : d.projectiveDualObj (Y.X 0) ⟶ W => mat z) hin
    dsimp only [d] at hh
    simp only [karoubiMorphismMatrix_add,karoubiMorphismMatrix_comp,karoubiMorphismMatrix_neg,
      karoubiMorphismMatrix_adjoint] at hh
    change I=ek*dyᴴ+ei*(-(a.inverse*cᴴ))+ej*θ at hh
    rw [hh]
    abel
  have hNI : N*I=fromRows (-(a.inverse*cᴴ)) (fromRows θ dyᴴ) := by
    rw [hI]
    simp only [N,fromRows_mul,Matrix.mul_add,← Matrix.mul_assoc,
      hii',hji',hki',hij',hjj',hkj',hik',hjk',hkk',Matrix.zero_mul]
    have hc : a.projection*(a.inverse*cᴴ) = a.inverse*cᴴ := by
      rw [← Matrix.mul_assoc,a.projection_inverse]
    simp only [Matrix.mul_neg,hc]
    have ht : q*θ=θ := karoubiMorphismMatrix_left θ₀
    have hd' : qᴴ*dyᴴ=dyᴴ := by
      simpa only [conjTranspose_mul] using congrArg conjTranspose
        (karoubiMorphismMatrix_right (Y.d 1 0))
    rw [ht,hd']
    apply Matrix.ext
    rintro (i | (i | i)) j
    · change (-(a.inverse*cᴴ)) i j+0+0=(-(a.inverse*cᴴ)) i j; simp only [add_zero]
    · change 0+θ i j+0=θ i j; simp only [zero_add,add_zero]
    · change 0+0+dyᴴ i j=dyᴴ i j; simp only [zero_add]
  rw [hFM] at hfs hfi hspan
  rw [hNI] at hfi hspan
  have hc : r*c*a.projection=c := by
    rw [← hpa]
    exact karoubiMorphismMatrix_corner c₀
  have hdy : r*dy*q=dy := karoubiMorphismMatrix_corner _
  have hη : r*η*qᴴ=η := by rw [← hqa]; exact karoubiMorphismMatrix_corner η₀
  have hθ : q*θ=θ := karoubiMorphismMatrix_left θ₀
  have hT : q*T*qᴴ=T := by rw [← hqa]; exact karoubiMorphismMatrix_corner T₀
  have hc' : θ+T*dyᴴ=(η-dy*T)ᴴ := by
    have hh := congrArg (fun z : d.projectiveDualObj (Y.X 0) ⟶ Y.X 1 => mat z)
      (d.relativeMiddleLeading_corrected f B hY₂ half)
    dsimp only [d] at hh
    simpa only [karoubiMorphismMatrix_add,karoubiMorphismMatrix_comp,
      karoubiMorphismMatrix_adjoint,karoubiMorphismMatrix_transpose,karoubiMorphismMatrix_sub] using hh
  exact a.witt_zero_of_middle_blocks q hq r hr c dy η θ T hc hdy hη hθ hT hc' (N*S) (K*M)
    hS hfs hfi hspan

local instance middleRealLinear : CategoryTheory.Linear ℝ (Mat_ (SingleObj R)) where
  homModule X Y := inferInstanceAs (Module ℝ (∀ _ : X.ι, ∀ _ : Y.ι, R))
  smul_comp X Y Z c f g := by
    apply Mat_.hom_ext
    intro i j
    change (∑ k : Y.ι, g k j*(c • f i k))=c • ∑ k : Y.ι, g k j*f i k
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    exact fun k _ => mul_smul_comm c (g k j : R) (f i k : R)
  comp_smul X Y Z f c g := by
    apply Mat_.hom_ext
    intro i j
    change (∑ k : Y.ι, (c • g k j)*f i k)=c • ∑ k : Y.ι, g k j*f i k
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    exact fun k _ => smul_mul_assoc c (g k j) (f i k)

omit [StarRing R] [StarModule ℝ R] in
theorem middleRealUniqueHalf : ProjectiveHomUniqueHalf (C:=Mat_ (SingleObj R)) := by
  intro P Q
  constructor
  · intro f g he
    have hh : f.f+f.f=g.f+g.f := congrArg Karoubi.Hom.f he
    have h₁ (a : P.X ⟶ Q.X) : (1/2 : ℝ) • (a+a)=a := by
      rw [← two_smul ℝ,smul_smul]
      norm_num
    apply Karoubi.hom_ext
    exact (h₁ f.f).symm.trans ((congrArg (fun a => (1/2 : ℝ) • a) hh).trans (h₁ g.f))
  · intro f
    let h : P.X ⟶ Q.X := (1/2 : ℝ) • f.f
    have hh : P.p≫h≫Q.p=h := by
      change P.p≫((1/2 : ℝ) • f.f)≫Q.p=(1/2 : ℝ) • f.f
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,f.comm]
    refine ⟨⟨h,hh⟩,?_⟩
    apply Karoubi.hom_ext
    change (1/2 : ℝ) • f.f+(1/2 : ℝ) • f.f=f.f
    rw [← add_smul]
    norm_num

set_option backward.isDefEq.respectTransparency false in
theorem witt_zero_of_twoTerm_pair {ι : Type} [Fintype ι] (a : HermitianFormData R ι)
    (p : (adj R).matrixAdjointData.SymmetricPoincarePair 1)
    (hp : p.boundary (adj R).matrixAdjointData=hermitianPoincareComplex a)
    (hY : ∀ j : ℤ, j≠0 → j≠1 → IsZero (p.chain.X j)) : Witt.ofData a=0 := by
  let d := (adj R).matrixAdjointData
  let P := hermitianProjective a
  let b := hermitianDegreeZeroIso a
  have hX : p.boundaryChain=zeroDegreeChain P :=
    congrArg (fun b : d.SymmetricPoincareComplex 0 => b.chain) hp
  have hz (i : ℤ) (hi : i≠0) : IsZero (p.boundaryChain.X i) := by
    rw [hX]
    exact zeroDegreeChain_isZero P hi
  have hs := middleRelativeCone_split_differentials d p hz hY
  obtain ⟨X,Y,hXBound,hYBound,f,B,u,hBu,huB,U,hU,V,hUV,hVU⟩ := p
  change X=zeroDegreeChain P at hX
  subst X
  have hB : B.boundaryStructure.leading ⟨(0,0),rfl⟩ = b.hom := by
    let x : d.SymmetricPoincareComplex 0 :=
      { chain := zeroDegreeChain P
        bounded := hXBound
        structureData := B.boundaryStructure
        homotopyInverse := u
        formInv := hBu
        invForm := huB }
    have hp' : x=hermitianPoincareComplex a := hp
    injection hp' with _hp he
    have H : B.boundaryStructure=(hermitianPoincareComplex a).structureData := he
    rw [H]
    change 𝟙 _≫b.hom≫𝟙 _=b.hom
    rw [Category.id_comp,Category.comp_id]
  have hY₂ : IsZero (Y.X 2) := hY 2 (by decide) (by decide)
  apply witt_zero_of_middleCone_split a (middleRealUniqueHalf (R:=R)) f B hB U hU hY₂
  obtain ⟨S,J,hS,_,hI,hSJ⟩ := hs
  exact ⟨S,J,hS,hI,hSJ⟩

end AdditiveAdjoint

end Novikov
