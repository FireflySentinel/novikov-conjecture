module

public import Novikov.LFormationTorusSplit
public import Novikov.LFormationMorphisms
public import Novikov.WittLComparison
public import Novikov.AssemblyConeTriangle
public import Novikov.AssemblyConeLoop
import all Novikov.ProjectiveEdgeFromPair

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Opposite HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped Classical Simplicial ZeroObject

namespace Novikov.ConeLag

open AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasZeroObject (Karoubi C)] (e : AdditiveAdjoint C)

section Algebra

variable (H : ProjectiveHomUniqueHalf (C:=C))

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem transpose_zero (P Q : Karoubi C) :
    pairingTranspose e (0 : projectiveDualObj e P ⟶ Q)=0 := by
  apply Karoubi.hom_ext
  exact map_zero _

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem transpose_neg {P Q : Karoubi C} (f : projectiveDualObj e P ⟶ Q) :
    pairingTranspose e (-f)= -pairingTranspose e f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← pairingTranspose_add,neg_add_cancel,transpose_zero]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem adjoint_sub {P Q : Karoubi C} (f g : P ⟶ Q) :
    projectiveAdjoint e (f-g)=projectiveAdjoint e f-projectiveAdjoint e g :=
  map_sub (projectiveAdjointHom e P Q) f g

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem double_half {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f+f) ≫ formationHalf H g=f ≫ g := by
  rw [add_comp,comp_formationHalf,formationHalf_add,formationHalf_double]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem half_double {P Q R : Karoubi C} (f : P ⟶ Q) (g : Q ⟶ R) :
    formationHalf H f ≫ (g+g)=f ≫ g := by
  rw [comp_add,formationHalf_comp,formationHalf_add,formationHalf_double]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem half_eq {P Q : Karoubi C} (f g : P ⟶ Q) (h : f=g+g) : formationHalf H f=g := by
  rw [h,formationHalf_double]

variable {P Q : Karoubi C} (B : BinaryBicone P Q) (hB : B.fst ≫ B.inl+B.snd ≫ B.inr=𝟙 B.pt)
  (J : projectiveDualObj e P ≅ P) (J' : projectiveDualObj e Q ≅ Q) (U : P ≅ Q)
  (hJ : pairingTranspose e J.hom=J.hom) (hJ' : pairingTranspose e J'.hom=J'.hom)
  (hU : projectiveAdjoint e U.hom ≫ J.hom ≫ U.hom=J'.hom)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem adjoint_inl_fst :
    projectiveAdjoint e B.fst ≫ projectiveAdjoint e B.inl=𝟙 _ := by
  rw [← projectiveAdjoint_comp,B.inl_fst,projectiveAdjoint_id]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem adjoint_inr_snd :
    projectiveAdjoint e B.snd ≫ projectiveAdjoint e B.inr=𝟙 _ := by
  rw [← projectiveAdjoint_comp,B.inr_snd,projectiveAdjoint_id]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem adjoint_inr_fst : projectiveAdjoint e B.fst ≫ projectiveAdjoint e B.inr=0 := by
  rw [← projectiveAdjoint_comp,B.inr_fst,projectiveAdjoint_zero]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem adjoint_inl_snd : projectiveAdjoint e B.snd ≫ projectiveAdjoint e B.inl=0 := by
  rw [← projectiveAdjoint_comp,B.inl_snd,projectiveAdjoint_zero]

include hB in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem adjoint_total :
    projectiveAdjoint e B.inl ≫ projectiveAdjoint e B.fst+
      projectiveAdjoint e B.inr ≫ projectiveAdjoint e B.snd=𝟙 _ := by
  rw [← projectiveAdjoint_comp,← projectiveAdjoint_comp,← projectiveAdjoint_add,hB,projectiveAdjoint_id]

def formHom : projectiveDualObj e B.pt ⟶ B.pt :=
  projectiveAdjoint e B.inl ≫ (-(J.hom+J.hom)) ≫ B.inl+
    projectiveAdjoint e B.inr ≫ (J'.hom+J'.hom) ≫ B.inr

def formInv : B.pt ⟶ projectiveDualObj e B.pt :=
  B.fst ≫ (-formationHalf H J.inv) ≫ projectiveAdjoint e B.fst+
    B.snd ≫ formationHalf H J'.inv ≫ projectiveAdjoint e B.snd

include hB in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem formHom_inv : formHom e B J J' ≫ formInv e H B J J'=𝟙 _ := by
  have a : (-(J.hom+J.hom)) ≫ (-formationHalf H J.inv)=𝟙 _ := by
    rw [neg_comp,comp_neg,neg_neg,double_half,J.hom_inv_id]
  have b : (J'.hom+J'.hom) ≫ formationHalf H J'.inv=𝟙 _ := by rw [double_half,J'.hom_inv_id]
  have l : (projectiveAdjoint e B.inl ≫ (-(J.hom+J.hom)) ≫ B.inl) ≫ formInv e H B J J'=
      projectiveAdjoint e B.inl ≫ projectiveAdjoint e B.fst := by
    simp only [formInv,comp_add,Category.assoc,B.inl_fst_assoc,B.inl_snd_assoc,zero_comp,comp_zero,add_zero]
    rw [← Category.assoc (-(J.hom+J.hom)),a,Category.id_comp]
  have r : (projectiveAdjoint e B.inr ≫ (J'.hom+J'.hom) ≫ B.inr) ≫ formInv e H B J J'=
      projectiveAdjoint e B.inr ≫ projectiveAdjoint e B.snd := by
    simp only [formInv,comp_add,Category.assoc,B.inr_fst_assoc,B.inr_snd_assoc,zero_comp,comp_zero,zero_add]
    rw [← Category.assoc (J'.hom+J'.hom),b,Category.id_comp]
  rw [formHom,add_comp,l,r,adjoint_total e B hB]

include hB in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem formInv_hom : formInv e H B J J' ≫ formHom e B J J'=𝟙 _ := by
  have a : (-formationHalf H J.inv) ≫ (-(J.hom+J.hom))=𝟙 _ := by
    rw [neg_comp,comp_neg,neg_neg,half_double,J.inv_hom_id]
  have b : formationHalf H J'.inv ≫ (J'.hom+J'.hom)=𝟙 _ := by rw [half_double,J'.inv_hom_id]
  have l : (B.fst ≫ (-formationHalf H J.inv) ≫ projectiveAdjoint e B.fst) ≫ formHom e B J J'=
      B.fst ≫ B.inl := by
    simp only [formHom,comp_add,Category.assoc]
    rw [reassoc_of% (adjoint_inl_fst e B),reassoc_of% (adjoint_inr_fst e B)]
    simp only [zero_comp,comp_zero,add_zero]
    rw [← Category.assoc (-formationHalf H J.inv),a,Category.id_comp]
  have r : (B.snd ≫ formationHalf H J'.inv ≫ projectiveAdjoint e B.snd) ≫ formHom e B J J'=
      B.snd ≫ B.inr := by
    simp only [formHom,comp_add,Category.assoc]
    rw [reassoc_of% (adjoint_inl_snd e B),reassoc_of% (adjoint_inr_snd e B)]
    simp only [zero_comp,comp_zero,zero_add]
    rw [← Category.assoc (formationHalf H J'.inv),b,Category.id_comp]
  rw [formInv,add_comp,l,r,hB]

def form : projectiveDualObj e B.pt ≅ B.pt where
  hom := formHom e B J J'
  inv := formInv e H B J J'
  hom_inv_id := formHom_inv e H B hB J J'
  inv_hom_id := formInv_hom e H B hB J J'

include hJ hJ' in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem formHom_symmetric : pairingTranspose e (formHom e B J J')=formHom e B J J' := by
  rw [formHom,pairingTranspose_add,pairingTranspose_adjoint_comp,pairingTranspose_adjoint_comp,
    pairingTranspose_comp,pairingTranspose_comp,transpose_neg,pairingTranspose_add,pairingTranspose_add,
    hJ,hJ',Category.assoc,Category.assoc]

def lagI : P ⟶ B.pt := B.inl+U.hom ≫ B.inr

def lagI' : P ⟶ B.pt := B.inl-U.hom ≫ B.inr

def lagR : B.pt ⟶ P := formationHalf H (B.fst+B.snd ≫ U.inv)

def lagR' : B.pt ⟶ P := formationHalf H (B.fst-B.snd ≫ U.inv)

def lagTop : projectiveDualObj e B.pt ⟶ P :=
  -(projectiveAdjoint e B.inl ≫ J.hom)+
    projectiveAdjoint e B.inr ≫ projectiveAdjoint e U.hom ≫ J.hom

def lagBottom : projectiveDualObj e P ⟶ B.pt := -(J.hom ≫ lagI' B U)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem lagI_lagR : lagI B U ≫ lagR H B U=𝟙 P := by
  rw [lagR,comp_formationHalf]
  apply half_eq
  simp only [lagI,add_comp,comp_add,Category.assoc,B.inl_fst,B.inl_snd_assoc,B.inr_fst,
    B.inr_snd_assoc,zero_comp,comp_zero,add_zero,zero_add,U.hom_inv_id]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem lagI'_lagR' : lagI' B U ≫ lagR' H B U=𝟙 P := by
  rw [lagR',comp_formationHalf]
  apply half_eq
  simp only [lagI',sub_comp,comp_sub,Category.assoc,B.inl_fst,B.inl_snd_assoc,B.inr_fst,
    B.inr_snd_assoc,zero_comp,comp_zero,sub_zero,zero_sub,U.hom_inv_id,sub_neg_eq_add]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem lagI_lagR' : lagI B U ≫ lagR' H B U=0 := by
  rw [lagR',comp_formationHalf]
  apply half_eq
  simp only [lagI,add_comp,comp_sub,Category.assoc,B.inl_fst,B.inl_snd_assoc,B.inr_fst,
    B.inr_snd_assoc,zero_comp,comp_zero,add_zero,zero_add,U.hom_inv_id,sub_self]

include hB in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem lag_split : lagR H B U ≫ lagI B U+lagR' H B U ≫ lagI' B U=𝟙 B.pt := by
  rw [lagR,lagR',formationHalf_comp,formationHalf_comp,formationHalf_add]
  apply half_eq
  have h : (B.fst+B.snd ≫ U.inv) ≫ lagI B U+(B.fst-B.snd ≫ U.inv) ≫ lagI' B U=
      (B.fst ≫ B.inl+B.snd ≫ B.inr)+(B.fst ≫ B.inl+B.snd ≫ B.inr) := by
    simp only [lagI,lagI',add_comp,sub_comp,comp_add,comp_sub,Category.assoc,U.inv_hom_id_assoc]
    abel
  rw [h,hB]

include hU in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem lag_boundary :
    lagTop e B J U ≫ lagI B U+projectiveAdjoint e (lagI B U) ≫ lagBottom e B J U=formHom e B J J' := by
  unfold lagTop lagBottom lagI lagI' formHom
  rw [← hU]
  simp only [projectiveAdjoint_add,projectiveAdjoint_comp,add_comp,comp_add,comp_sub,neg_comp,
    comp_neg,Category.assoc]
  abel

include hJ in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem lagBottom_transpose : pairingTranspose e (lagBottom e B J U)=lagTop e B J U := by
  unfold lagBottom lagTop lagI'
  rw [transpose_neg,pairingTranspose_comp,hJ,adjoint_sub,projectiveAdjoint_comp,sub_comp,neg_sub,
    Category.assoc,sub_eq_neg_add]

include hU in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem formHom_lagR : formHom e B J J' ≫ lagR H B U=lagTop e B J U := by
  rw [lagR,comp_formationHalf]
  apply half_eq
  unfold formHom lagTop
  rw [← hU]
  simp only [add_comp,comp_add,neg_comp,comp_neg,Category.assoc,B.inl_fst,B.inl_snd_assoc,
    B.inr_fst,B.inr_snd_assoc,zero_comp,comp_zero,add_zero,zero_add,Category.comp_id,
    U.hom_inv_id,neg_zero]
  abel

include hB hU in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem formInv_lagTop : formInv e H B J J' ≫ lagTop e B J U=lagR H B U := by
  rw [← formHom_lagR e H B J J' U hU]
  exact (form e H B hB J J').inv_hom_id_assoc _

include hB hU in
omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem formInv_adjoint :
    formInv e H B J J' ≫ projectiveAdjoint e (lagI B U)= -(lagR' H B U ≫ J.inv) := by
  have h : formHom e B J J' ≫ lagR' H B U=
      -(projectiveAdjoint e B.inl ≫ J.hom)-
        projectiveAdjoint e B.inr ≫ projectiveAdjoint e U.hom ≫ J.hom := by
    rw [lagR',comp_formationHalf]
    apply half_eq
    unfold formHom
    rw [← hU]
    simp only [add_comp,comp_add,comp_sub,neg_comp,comp_neg,Category.assoc,B.inl_fst,B.inl_snd_assoc,
      B.inr_fst,B.inr_snd_assoc,zero_comp,comp_zero,add_zero,Category.comp_id,
      U.hom_inv_id]
    abel
  apply (cancel_epi (form e H B hB J J').hom).mp
  change formHom e B J J' ≫ formInv e H B J J' ≫ projectiveAdjoint e (lagI B U)=
    formHom e B J J' ≫ (-(lagR' H B U ≫ J.inv))
  rw [← Category.assoc,formHom_inv e H B hB J J',Category.id_comp,comp_neg,
    ← Category.assoc (formHom e B J J'),h]
  simp only [lagI,projectiveAdjoint_add,projectiveAdjoint_comp,sub_comp,neg_comp,Category.assoc,
    J.hom_inv_id,Category.comp_id]
  abel

end Algebra

section TwoTerm

variable {X : ProjectiveChain (C:=C)}

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
def twoTermHomotopy (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) (f g : X ⟶ X) (h : X.X 0 ⟶ X.X 1)
    (h₀ : f.f 0=h ≫ X.d 1 0+g.f 0) (h₁ : f.f 1=X.d 1 0 ≫ h+g.f 1) : Homotopy f g where
  hom i j := if t : i=0 ∧ j=1 then
    eqToHom (congrArg X.X t.1) ≫ h ≫ eqToHom (congrArg X.X t.2.symm) else 0
  zero i j hij := by
    apply dite_eq_right
    rintro ⟨rfl,rfl⟩
    exact hij (show (0:ℤ)+1=1 from rfl)
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
      prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i from rfl)]
    by_cases hi₀ : i=0
    · subst i
      rw [dite_eq_right (show ¬ ((0:ℤ)-1=0 ∧ (0:ℤ)=1) by omega),
        dite_eq_left (show (0:ℤ)=0 ∧ (0:ℤ)+1=1 from ⟨rfl,rfl⟩),comp_zero,zero_add]
      change f.f 0=(𝟙 _ ≫ h ≫ 𝟙 _) ≫ X.d 1 0+g.f 0
      rw [Category.id_comp,Category.comp_id,h₀]
    by_cases hi₁ : i=1
    · subst i
      rw [dite_eq_left (show (1:ℤ)-1=0 ∧ (1:ℤ)=1 from ⟨rfl,rfl⟩),
        dite_eq_right (show ¬ ((1:ℤ)=0 ∧ (1:ℤ)+1=1) by omega),zero_comp,add_zero]
      change f.f 1=X.d 1 0 ≫ (𝟙 _ ≫ h ≫ 𝟙 _)+g.f 1
      rw [Category.id_comp,Category.comp_id,h₁]
    exact (hX i hi₀ hi₁).eq_of_src _ _

end TwoTerm

theorem rel10 : (ComplexShape.down ℤ).Rel 1 0 := by
  change (0:ℤ)+1=1
  rfl

theorem rel0m : (ComplexShape.down ℤ).Rel 0 (-1) := by
  change (-1:ℤ)+1=0
  rfl

section Pair

variable (H : ProjectiveHomUniqueHalf (C:=C)) {P Q : Karoubi C} (B : BinaryBicone P Q)
  (hB : B.fst ≫ B.inl+B.snd ≫ B.inr=𝟙 B.pt)
  (J : projectiveDualObj e P ≅ P) (J' : projectiveDualObj e Q ≅ Q) (U : P ≅ Q)
  (hJ : pairingTranspose e J.hom=J.hom) (hJ' : pairingTranspose e J'.hom=J'.hom)
  (hU : projectiveAdjoint e U.hom ≫ J.hom ≫ U.hom=J'.hom)

def lagVertex : SymmetricPoincareComplex e 0 :=
  degreeZeroPoincareComplex e B.pt (form e H B hB J J') (formHom_symmetric e B J J' hJ hJ')

def lagInclusion : zeroDegreeChain B.pt ⟶ formationChain (lagI B U) :=
  twoTermChainMap (X:=zeroDegreeChain B.pt) (Y:=formationChain (lagI B U))
    (fun _ h _ => zeroDegreeChain_isZero _ h) (fun _ h₀ h₁ => formationChain_isZero _ h₀ h₁)
    (𝟙 B.pt) 0 (zero_comp.trans zero_comp.symm)

theorem lagInclusion_zero : (lagInclusion B U).f 0=𝟙 B.pt :=
  twoTermComponentMap_zero (X:=zeroDegreeChain B.pt) (Y:=formationChain (lagI B U)) (𝟙 B.pt) 0

theorem lagInclusion_ne (i : ℤ) (hi : i≠0) : (lagInclusion B U).f i=0 :=
  (zeroDegreeChain_isZero _ hi).eq_of_src _ _

theorem lagInclusion_split (i : ℤ) : IsSplitMono ((lagInclusion B U).f i) := by
  by_cases hi : i=0
  · subst i
    refine IsSplitMono.mk' ⟨(𝟙 B.pt : (formationChain (lagI B U)).X 0 ⟶ (zeroDegreeChain B.pt).X 0),?_⟩
    rw [lagInclusion_zero]
    exact Category.id_comp _
  exact IsSplitMono.mk' ⟨0,(zeroDegreeChain_isZero _ hi).eq_of_src _ _⟩

omit [HasFiniteBiproducts C] in
theorem degreeZeroPairing_self (b : projectiveDualObj e B.pt ⟶ B.pt) :
    degreeZeroPairing e B.pt b ⟨(0,0),rfl⟩=b := by
  change 𝟙 (projectiveDualObj e B.pt) ≫ b ≫ 𝟙 B.pt=b
  rw [Category.id_comp,Category.comp_id]

def lagStructure : RelativeSymmetricStructure e (lagInclusion B U) 1 where
  boundaryStructure := (lagVertex e H B hB J J' hJ hJ').structureData
  leading := formationPairing e (lagI B U) (lagBottom e B J U)
  higher _ := 0
  leadingBoundary := by
    funext q
    obtain ⟨⟨i,j⟩,h⟩ := q
    change i+j=0 at h
    by_cases hi : i=0
    · subst i
      have hj : j=0 := by omega
      subst j
      change projectiveAdjoint e ((formationChain (lagI B U)).d 1 0) ≫
          formationPairing e (lagI B U) (lagBottom e B J U) ⟨(1,0),rfl⟩+
          orientationSign 0 • (formationPairing e (lagI B U) (lagBottom e B J U) ⟨(0,1),rfl⟩ ≫
            (formationChain (lagI B U)).d 1 0)=
        projectiveAdjoint e ((lagInclusion B U).f 0) ≫
          degreeZeroPairing e B.pt (formHom e B J J') ⟨(0,0),rfl⟩ ≫ (lagInclusion B U).f 0
      have hz : orientationSign 0=1 := by norm_num [orientationSign]
      rw [formationChain_d,formationPairing_one_zero,formationPairing_zero_one,
        lagBottom_transpose e B J U hJ,hz,one_zsmul,lagInclusion_zero]
      change projectiveAdjoint e (lagI B U) ≫ lagBottom e B J U+lagTop e B J U ≫ lagI B U=
        projectiveAdjoint e (𝟙 B.pt) ≫ degreeZeroPairing e B.pt (formHom e B J J') ⟨(0,0),rfl⟩ ≫ 𝟙 B.pt
      rw [degreeZeroPairing_self,projectiveAdjoint_id,Category.id_comp,add_comm]
      exact (lag_boundary e B J J' U hU).trans (Category.comp_id _).symm
    by_cases hn : i<0
    · exact (projectiveDualObj_isZero e (formationChain_isZero (lagI B U) (i:=i) (by omega) (by omega))).eq_of_src _ _
    exact (formationChain_isZero (lagI B U) (i:=j) (by omega) (by omega)).eq_of_tgt _ _
  firstBoundary q := by
    have z : formationPairing e (lagI B U) (lagBottom e B J U) q-
        formationPairing e (lagI B U) (lagBottom e B J U) q=0 := sub_self _
    rw [formationPairing_symmetric,z,neg_zero,add_zero,map_zero]
    exact (congrFun (map_zero (pushPairing e (lagInclusion B U) ((1-1)+1)))
      ⟨q.val,by have := q.property; omega⟩).symm
  higherBoundary s q := by
    simp only [map_zero,Pi.zero_apply,smul_zero,add_zero,neg_zero]
    exact (congrFun (map_zero (pushPairing e (lagInclusion B U) ((1-1)+(s+2 : ℕ))))
      ⟨q.val,by have := q.property; omega⟩).symm

def coneInl : B.pt ⟶ (homotopyCofiber (lagInclusion B U)).X 1 := inlX (lagInclusion B U) 0 1 rel10

def coneInr : P ⟶ (homotopyCofiber (lagInclusion B U)).X 1 := inrX (lagInclusion B U) 1

def coneBase : B.pt ⟶ (homotopyCofiber (lagInclusion B U)).X 0 := inrX (lagInclusion B U) 0

def coneFst : (homotopyCofiber (lagInclusion B U)).X 1 ⟶ B.pt := fstX (lagInclusion B U) 1 0 rel10

def coneSnd : (homotopyCofiber (lagInclusion B U)).X 0 ⟶ B.pt := sndX (lagInclusion B U) 0

theorem coneInl_fst : coneInl B U ≫ coneFst B U=𝟙 B.pt := inlX_fstX _ _ _ _

theorem coneInr_fst : coneInr B U ≫ coneFst B U=0 := inrX_fstX _ _ _ _

theorem coneBase_snd : coneBase B U ≫ coneSnd B U=𝟙 B.pt := inrX_sndX _ _

theorem lagComponent_zero :
    (lagStructure e H B hB J J' U hJ hJ' hU).relativeComponent e 0=
      lagBottom e B J U ≫ coneBase B U := by
  change (orientationSign (1-0+1) • (projectiveAdjoint e ((lagInclusion B U).f 1) ≫
      degreeZeroPairing e B.pt (formHom e B J J') ⟨(1,0-1),rfl⟩)) ≫
        inlX (lagInclusion B U) (0-1) 0 (show (0:ℤ)-1+1=0 from rfl)+
      formationPairing e (lagI B U) (lagBottom e B J U) ⟨(1,0),rfl⟩ ≫ inrX (lagInclusion B U) 0=_
  rw [lagInclusion_ne B U 1 one_ne_zero,projectiveAdjoint_zero,zero_comp,smul_zero,zero_comp,zero_add,
    formationPairing_one_zero]
  rfl

theorem lagComponent_one :
    (lagStructure e H B hB J J' U hJ hJ' hU).relativeComponent e 1=
      (-formHom e B J J') ≫ coneInl B U+lagTop e B J U ≫ coneInr B U := by
  change (orientationSign (1-1+1) • (projectiveAdjoint e ((lagInclusion B U).f 0) ≫
      degreeZeroPairing e B.pt (formHom e B J J') ⟨(0,0),rfl⟩)) ≫
        inlX (lagInclusion B U) 0 1 rel10+
      formationPairing e (lagI B U) (lagBottom e B J U) ⟨(0,1),rfl⟩ ≫ inrX (lagInclusion B U) 1=_
  have hs : orientationSign (1-1+1)= -1 := by norm_num [orientationSign]
  rw [hs,neg_one_zsmul,lagInclusion_zero,formationPairing_zero_one,lagBottom_transpose e B J U hJ,
    degreeZeroPairing_self]
  change (-(projectiveAdjoint e (𝟙 B.pt) ≫ formHom e B J J')) ≫
    inlX (lagInclusion B U) 0 1 rel10+_=_
  rw [projectiveAdjoint_id,Category.id_comp]
  rfl

theorem coneInl_d : coneInl B U ≫ (homotopyCofiber (lagInclusion B U)).d 1 0=coneBase B U := by
  have h := inlX_d (lagInclusion B U) 1 0 (-1) rel10 rel0m
  rw [show (zeroDegreeChain B.pt).d 0 (-1)=0 from rfl,lagInclusion_zero] at h
  simp only [neg_zero,zero_comp,zero_add] at h
  exact h.trans (Category.id_comp _)

theorem coneInr_d :
    coneInr B U ≫ (homotopyCofiber (lagInclusion B U)).d 1 0=lagI B U ≫ coneBase B U := by
  have h := inrX_d (lagInclusion B U) 1 0
  rw [formationChain_d] at h
  exact h

theorem coneExt_one {W : Karoubi C} (f g : (homotopyCofiber (lagInclusion B U)).X 1 ⟶ W)
    (h₀ : coneInl B U ≫ f=coneInl B U ≫ g) (h₁ : coneInr B U ≫ f=coneInr B U ≫ g) : f=g :=
  ext_from_X (lagInclusion B U) 0 1 rel10 h₀ h₁

theorem coneExt_zero {W : Karoubi C} (f g : (homotopyCofiber (lagInclusion B U)).X 0 ⟶ W)
    (h : coneBase B U ≫ f=coneBase B U ≫ g) : f=g :=
  ext_from_X (lagInclusion B U) (-1) 0 rel0m
    ((zeroDegreeChain_isZero B.pt (show (-1:ℤ)≠0 by omega)).eq_of_src _ _) h

theorem lagCone_isZero (i : ℤ) (h₀ : i≠0) (h₁ : i≠1) :
    IsZero ((homotopyCofiber (lagInclusion B U)).X i) := by
  apply isZero_X (lagInclusion B U) i (formationChain_isZero _ h₀ h₁)
  intro j hij
  have hij' : j+1=i := hij
  exact zeroDegreeChain_isZero _ (by omega)

omit [HasZeroObject (Karoubi C)] in
theorem lagDual_isZero (i : ℤ) (h₀ : i≠0) (h₁ : i≠1) :
    IsZero ((projectiveDualChain e 1 (formationChain (lagI B U))).X i) :=
  projectiveDualObj_isZero e (formationChain_isZero _ (by omega) (by omega))

omit [HasZeroObject (Karoubi C)] in
theorem lagDual_d :
    (projectiveDualChain e 1 (formationChain (lagI B U))).d 1 0= -projectiveAdjoint e (lagI B U) := by
  change orientationSign (1-1+1) • projectiveAdjoint e ((formationChain (lagI B U)).d 1 0)=_
  have hs : orientationSign (1-1+1)= -1 := by norm_num [orientationSign]
  rw [hs,neg_one_zsmul,formationChain_d]
  rfl

def lagInverseZero : (homotopyCofiber (lagInclusion B U)).X 0 ⟶ projectiveDualObj e P :=
  coneSnd B U ≫ (-(lagR' H B U ≫ J.inv))

def lagInverseOne : (homotopyCofiber (lagInclusion B U)).X 1 ⟶ projectiveDualObj e B.pt :=
  coneFst B U ≫ (-formInv e H B J J')

theorem coneInl_inverseOne : coneInl B U ≫ lagInverseOne e H B J J' U= -formInv e H B J J' := by
  unfold lagInverseOne
  rw [← Category.assoc,coneInl_fst,Category.id_comp]

theorem coneInr_inverseOne : coneInr B U ≫ lagInverseOne e H B J J' U=0 := by
  unfold lagInverseOne
  rw [← Category.assoc,coneInr_fst,zero_comp]

theorem coneBase_inverseZero : coneBase B U ≫ lagInverseZero e H B J U= -(lagR' H B U ≫ J.inv) := by
  unfold lagInverseZero
  rw [← Category.assoc,coneBase_snd,Category.id_comp]

include hB hU in
theorem lagInverse_comm :
    lagInverseOne e H B J J' U ≫ (projectiveDualChain e 1 (formationChain (lagI B U))).d 1 0=
      (homotopyCofiber (lagInclusion B U)).d 1 0 ≫ lagInverseZero e H B J U := by
  rw [lagDual_d]
  change lagInverseOne e H B J J' U ≫ (-projectiveAdjoint e (lagI B U))=
    (homotopyCofiber (lagInclusion B U)).d 1 0 ≫ lagInverseZero e H B J U
  apply coneExt_one B U
  · have h₁ : coneInl B U ≫ lagInverseOne e H B J J' U ≫ (-projectiveAdjoint e (lagI B U))=
        -(lagR' H B U ≫ J.inv) := by
      rw [← Category.assoc,coneInl_inverseOne,neg_comp,comp_neg,neg_neg]
      exact formInv_adjoint e H B hB J J' U hU
    have h₂ : coneInl B U ≫ (homotopyCofiber (lagInclusion B U)).d 1 0 ≫ lagInverseZero e H B J U=
        -(lagR' H B U ≫ J.inv) := by
      rw [← Category.assoc,coneInl_d,coneBase_inverseZero]
    exact h₁.trans h₂.symm
  · have h₁ : coneInr B U ≫ lagInverseOne e H B J J' U ≫ (-projectiveAdjoint e (lagI B U))=0 := by
      rw [← Category.assoc,coneInr_inverseOne,zero_comp]
    have h₂ : coneInr B U ≫ (homotopyCofiber (lagInclusion B U)).d 1 0 ≫ lagInverseZero e H B J U=0 := by
      rw [← Category.assoc,coneInr_d,Category.assoc,coneBase_inverseZero,comp_neg,← Category.assoc,
        lagI_lagR',zero_comp,neg_zero]
    exact h₁.trans h₂.symm

def lagInverse : homotopyCofiber (lagInclusion B U) ⟶
    projectiveDualChain e 1 (formationChain (lagI B U)) :=
  twoTermChainMap (lagCone_isZero B U) (lagDual_isZero e B U)
    (lagInverseZero e H B J U) (lagInverseOne e H B J J' U) (lagInverse_comm e H B hB J J' U hU)

theorem lagInverse_f0 : (lagInverse e H B hB J J' U hU).f 0=lagInverseZero e H B J U :=
  twoTermComponentMap_zero (X:=homotopyCofiber (lagInclusion B U))
    (Y:=projectiveDualChain e 1 (formationChain (lagI B U))) (lagInverseZero e H B J U)
    (lagInverseOne e H B J J' U)

theorem lagInverse_f1 : (lagInverse e H B hB J J' U hU).f 1=lagInverseOne e H B J J' U :=
  twoTermComponentMap_one (X:=homotopyCofiber (lagInclusion B U))
    (Y:=projectiveDualChain e 1 (formationChain (lagI B U))) (lagInverseZero e H B J U)
    (lagInverseOne e H B J J' U)

theorem lagHom_inverse :
    relativeStructureChainMap e (lagStructure e H B hB J J' U hJ hJ' hU) ≫
      lagInverse e H B hB J J' U hU=𝟙 _ := by
  apply twoTermChainMap_ext (lagDual_isZero e B U)
  · have h := lagInverse_f0 e H B hB J J' U hU
    have k : (lagBottom e B J U ≫ coneBase B U) ≫ lagInverseZero e H B J U=
        𝟙 (projectiveDualObj e P) := by
      rw [Category.assoc,coneBase_inverseZero]
      unfold lagBottom
      rw [neg_comp,comp_neg,neg_neg,Category.assoc,reassoc_of% (lagI'_lagR' H B U),J.hom_inv_id]
    exact (congrArg₂ (· ≫ ·) (lagComponent_zero e H B hB J J' U hJ hJ' hU) h).trans k
  · have h := lagInverse_f1 e H B hB J J' U hU
    have k : ((-formHom e B J J') ≫ coneInl B U+lagTop e B J U ≫ coneInr B U) ≫
        lagInverseOne e H B J J' U=𝟙 (projectiveDualObj e B.pt) := by
      rw [add_comp,Category.assoc,Category.assoc,coneInl_inverseOne,coneInr_inverseOne,comp_zero,
        add_zero,neg_comp,comp_neg,neg_neg]
      exact formHom_inv e H B hB J J'
    exact (congrArg₂ (· ≫ ·) (lagComponent_one e H B hB J J' U hJ hJ' hU) h).trans k

def lagHomotopy : (homotopyCofiber (lagInclusion B U)).X 0 ⟶ (homotopyCofiber (lagInclusion B U)).X 1 :=
  -(coneSnd B U ≫ lagR H B U ≫ coneInr B U)

theorem coneBase_homotopy : coneBase B U ≫ lagHomotopy H B U= -(lagR H B U ≫ coneInr B U) := by
  unfold lagHomotopy
  rw [comp_neg,← Category.assoc,coneBase_snd,Category.id_comp]

include hB in
theorem lagInverse_hom_zero :
    lagInverseZero e H B J U ≫ (lagBottom e B J U ≫ coneBase B U)=
      lagHomotopy H B U ≫ (homotopyCofiber (lagInclusion B U)).d 1 0+𝟙 _ := by
  apply coneExt_zero B U
  rw [← Category.assoc (coneBase B U) (lagInverseZero e H B J U),coneBase_inverseZero,comp_add,
    ← Category.assoc (coneBase B U) (lagHomotopy H B U),coneBase_homotopy,
    neg_comp (lagR H B U ≫ coneInr B U),Category.assoc (lagR H B U),coneInr_d,Category.comp_id]
  unfold lagBottom
  have s := congrArg (fun t => t ≫ coneBase B U) (lag_split H B hB U)
  simp only [add_comp,Category.assoc,Category.id_comp] at s
  simp only [neg_comp,comp_neg,neg_neg,Category.assoc,J.inv_hom_id_assoc]
  exact eq_neg_add_of_add_eq s

include hB hU in
theorem lagInverse_hom_one :
    lagInverseOne e H B J J' U ≫ ((-formHom e B J J') ≫ coneInl B U+lagTop e B J U ≫ coneInr B U)=
      (homotopyCofiber (lagInclusion B U)).d 1 0 ≫ lagHomotopy H B U+𝟙 _ := by
  apply coneExt_one B U
  · have a : (-formInv e H B J J') ≫ (-formHom e B J J')=𝟙 B.pt := by
      rw [neg_comp,comp_neg,neg_neg,formInv_hom e H B hB J J']
    have b : (-formInv e H B J J') ≫ lagTop e B J U= -lagR H B U := by
      rw [neg_comp,formInv_lagTop e H B hB J J' U hU]
    rw [← Category.assoc (coneInl B U) (lagInverseOne e H B J J' U),coneInl_inverseOne,comp_add,
      ← Category.assoc (-formInv e H B J J') (-formHom e B J J'),
      ← Category.assoc (-formInv e H B J J') (lagTop e B J U),a,b,Category.id_comp,neg_comp,comp_add,
      ← Category.assoc (coneInl B U) ((homotopyCofiber (lagInclusion B U)).d 1 0),coneInl_d,
      coneBase_homotopy,Category.comp_id,add_comm]
  · rw [← Category.assoc (coneInr B U) (lagInverseOne e H B J J' U),coneInr_inverseOne,zero_comp,
      comp_add,← Category.assoc (coneInr B U) ((homotopyCofiber (lagInclusion B U)).d 1 0),coneInr_d,
      Category.assoc (lagI B U),coneBase_homotopy,comp_neg,← Category.assoc (lagI B U),lagI_lagR,
      Category.id_comp,Category.comp_id,neg_add_cancel]

def lagEquivalence : HomotopyEquiv (projectiveDualChain e 1 (formationChain (lagI B U)))
    (homotopyCofiber (lagInclusion B U)) where
  hom := relativeStructureChainMap e (lagStructure e H B hB J J' U hJ hJ' hU)
  inv := lagInverse e H B hB J J' U hU
  homotopyHomInvId := Homotopy.ofEq (lagHom_inverse e H B hB J J' U hJ hJ' hU)
  homotopyInvHomId := by
    refine twoTermHomotopy (lagCone_isZero B U) _ _ (lagHomotopy H B U) ?_ ?_
    · have h := lagInverse_f0 e H B hB J J' U hU
      exact (congrArg₂ (· ≫ ·) h (lagComponent_zero e H B hB J J' U hJ hJ' hU)).trans
        (lagInverse_hom_zero e H B hB J U)
    · have h := lagInverse_f1 e H B hB J J' U hU
      exact (congrArg₂ (· ≫ ·) h (lagComponent_one e H B hB J J' U hJ hJ' hU)).trans
        (lagInverse_hom_one e H B hB J J' U hU)

end Pair

end Novikov.ConeLag
