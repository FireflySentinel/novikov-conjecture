module

public import Novikov.LFormationSwapRelative

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def formationSwapKernel {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    zeroDegreeChain Q ⟶ formationSwapBoundary d f b :=
  twoTermChainMap
    (fun i h₀ _ => zeroDegreeChain_isZero Q h₀) (formationSwapBoundary_support d f b)
    (biprod.inl-biprod.inr) 0 (by
      change (0 : _ ⟶ _)≫_=(0 : _ ⟶ _)≫_
      rw [zero_comp,zero_comp])

set_option backward.isDefEq.respectTransparency false in
def formationSwapDegreewiseSplit {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    DegreewiseSplit (formationSwapKernel d f b) (formationSwapBoundaryMap d f b) where
  retract := twoTermComponentMap
    (X := formationSwapBoundary d f b) (Y := zeroDegreeChain Q) biprod.fst 0
  sectionHom := twoTermComponentMap
    (X := formationSwapMiddle d f b) (Y := formationSwapBoundary d f b) biprod.inr (𝟙 _)
  inclusion_retract i := by
    by_cases h : i=0
    · subst i
      dsimp only [formationSwapKernel,twoTermChainMap]
      rw [twoTermComponentMap_zero,twoTermComponentMap_zero]
      change (biprod.inl-biprod.inr)≫biprod.fst=𝟙 Q
      rw [sub_comp,biprod.inl_fst]
      change (𝟙 Q)-((biprod.inr : Q⟶Q⊞Q)≫(biprod.fst : Q⊞Q⟶Q))=𝟙 Q
      rw [biprod.inr_fst,sub_zero]
    exact (zeroDegreeChain_isZero Q h).eq_of_src _ _
  section_projection i := by
    by_cases h₀ : i=0
    · subst i
      rw [twoTermComponentMap_zero,formationSwapBoundaryMap_zero]
      change biprod.inr≫biprod.desc (𝟙 Q) (𝟙 Q)=𝟙 Q
      rw [biprod.inr_desc]
    by_cases h₁ : i=1
    · subst i
      rw [twoTermComponentMap_one,formationSwapBoundaryMap_one]
      change 𝟙 (P⊞projectiveDualObj d P)≫𝟙 _=𝟙 _
      rw [Category.id_comp]
    exact (formationSwapMiddle_support d f b i h₀ h₁).eq_of_src _ _
  inclusion_projection i := by
    by_cases h₀ : i=0
    · subst i
      dsimp only [formationSwapKernel,twoTermChainMap]
      rw [twoTermComponentMap_zero,formationSwapBoundaryMap_zero]
      change (biprod.inl-biprod.inr)≫biprod.desc (𝟙 Q) (𝟙 Q)=0
      rw [sub_comp,biprod.inl_desc,biprod.inr_desc,sub_self]
    exact (zeroDegreeChain_isZero Q h₀).eq_of_src _ _
  section_retract i := by
    by_cases h₀ : i=0
    · subst i
      rw [twoTermComponentMap_zero,twoTermComponentMap_zero]
      change (biprod.inr : Q⟶Q⊞Q)≫biprod.fst=0
      rw [biprod.inr_fst]
    exact (zeroDegreeChain_isZero Q h₀).eq_of_tgt _ _
  split_identity i := by
    by_cases h₀ : i=0
    · subst i
      dsimp only [formationSwapKernel,twoTermChainMap]
      rw [twoTermComponentMap_zero,twoTermComponentMap_zero,twoTermComponentMap_zero,formationSwapBoundaryMap_zero]
      change (biprod.fst : Q⊞Q⟶Q)≫((biprod.inl : Q⟶Q⊞Q)-(biprod.inr : Q⟶Q⊞Q)) +
        (biprod.desc (𝟙 Q) (𝟙 Q) : Q⊞Q⟶Q)≫(biprod.inr : Q⟶Q⊞Q)=𝟙 (Q⊞Q)
      rw [biprod.desc_eq,comp_sub,add_comp,Category.comp_id,Category.comp_id]
      have h : (biprod.fst : Q⊞Q⟶Q)≫biprod.inl+biprod.snd≫biprod.inr=𝟙 _ := biprod.total
      rw [← h]
      abel
    by_cases h₁ : i=1
    · subst i
      dsimp only [formationSwapKernel,twoTermChainMap]
      rw [twoTermComponentMap_one,twoTermComponentMap_one,twoTermComponentMap_one,formationSwapBoundaryMap_one]
      change (0 : (P⊞projectiveDualObj d P)⟶(zeroDegreeChain Q).X 1)≫
        (0 : (zeroDegreeChain Q).X 1 ⟶ (P⊞projectiveDualObj d P))+
        𝟙 (P⊞projectiveDualObj d P)≫𝟙 _=𝟙 _
      rw [zero_comp,zero_add,Category.id_comp]
    exact (formationSwapBoundary_support d f b i h₀ h₁).eq_of_src _ _

end Novikov.AdditiveAdjoint

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def formationSwapConeProjectionOne {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (homotopyCofiber (formationSwapBoundaryMap d f b)).X 1 ⟶ Q :=
  let g := formationSwapBoundaryMap d f b
  fstX g 1 0 (by decide)≫(biprod.fst : Q⊞Q ⟶ Q) +
    sndX g 1≫(biprod.fst : P⊞projectiveDualObj d P ⟶ P)≫f

set_option backward.isDefEq.respectTransparency false in
theorem formationSwapConeProjectionOne_d {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (homotopyCofiber (formationSwapBoundaryMap d f b)).d 2 1 ≫ formationSwapConeProjectionOne d f b=0 := by
  let g := formationSwapBoundaryMap d f b
  let X := formationChain f
  let Y := formationChain b
  let K := homotopyCofiber g
  change homotopyCofiber.d g 2 1 ≫ (fstX g 1 0 (by decide)≫(biprod.fst : Q⊞Q⟶Q) +
    sndX g 1≫(biprod.fst : P⊞projectiveDualObj d P ⟶ P)≫f)=0
  apply ext_from_X g 1 2 (by decide)
  · rw [← Category.assoc, inlX_d g 2 1 0 (by decide) (by decide), add_comp,neg_comp,
      comp_add,comp_add]
    simp only [Category.assoc,inlX_fstX_assoc,inlX_sndX_assoc,inrX_fstX_assoc,inrX_sndX_assoc,
      zero_comp,comp_zero,add_zero,zero_add]
    have h := (binaryChainFst X Y).comm' 1 0 (by decide)
    change biprod.fst≫X.d 1 0=(binaryChain X Y).d 1 0≫biprod.fst at h
    let π : Q⊞Q ⟶ Q := biprod.fst
    let r : (binaryChain X Y).X 1 ⟶ P := biprod.fst
    have hg : g.f 1=𝟙 (P⊞projectiveDualObj d P) := formationSwapBoundaryMap_one d f b
    rw [hg]
    have hh : (binaryChain X Y).d 1 0≫π = r≫f := h.symm.trans (by rw [formationChain_d])
    have ht : -((binaryChain X Y).d 1 0≫π)+((𝟙 ((binaryChain X Y).X 1))≫r≫f)=0 := by
      rw [hh,Category.id_comp,neg_add_cancel]
    exact ht
  · exact (formationSwapMiddle_support d f b 2 (by decide) (by decide)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
def formationSwapConeProjection {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    homotopyCofiber (formationSwapBoundaryMap d f b) ⟶ degreeShiftUp (zeroDegreeChain Q) where
  f i := if h : i=1 then
    eqToHom (by rw [h])≫formationSwapConeProjectionOne d f b≫eqToHom (by rw [h]; rfl)
    else 0
  comm' i j hij := by
    have h : j+1=i := hij
    by_cases hj : j=1
    · subst j
      have hi : i=2 := by omega
      subst i
      rw [dite_eq_left (show (1 : ℤ)=1 from rfl)]
      change (0 : _ ⟶ _)≫_ = _≫(𝟙 _≫formationSwapConeProjectionOne d f b≫𝟙 _)
      rw [Category.id_comp,Category.comp_id,zero_comp]
      exact (formationSwapConeProjectionOne_d d f b).symm
    have hz : IsZero ((degreeShiftUp (zeroDegreeChain Q)).X j) :=
      zeroDegreeChain_isZero Q (show j-1≠0 by omega)
    exact hz.eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
theorem formationSwapConeProjection_inverse {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (coneSplitEpiKernelEquiv (formationSwapDegreewiseSplit d f b)).hom≫formationSwapConeProjection d f b =
      𝟙 (degreeShiftUp (zeroDegreeChain Q)) := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i=1
  · subst i
    rw [show ((coneSplitEpiKernelEquiv (formationSwapDegreewiseSplit d f b)).hom≫
        formationSwapConeProjection d f b).f 1 =
        (coneSplitEpiKernelEquiv (formationSwapDegreewiseSplit d f b)).hom.f 1≫
         (formationSwapConeProjection d f b).f 1 from rfl,coneSplitEpiKernelEquiv_component _ 1 0 (by decide)]
    have h : (formationSwapKernel d f b).f 0=biprod.inl-biprod.inr :=
      twoTermComponentMap_zero (X := zeroDegreeChain Q) (Y := formationSwapBoundary d f b) (biprod.inl-biprod.inr) 0
    have hp : (formationSwapConeProjection d f b).f 1=formationSwapConeProjectionOne d f b := by
      dsimp only [formationSwapConeProjection]
      rw [dite_eq_left (show (1 : ℤ)=1 from rfl)]
      change 𝟙 _≫formationSwapConeProjectionOne d f b≫𝟙 Q=_
      rw [Category.id_comp,Category.comp_id]
    rw [h,hp]
    let g := formationSwapBoundaryMap d f b
    change (𝟙 Q≫(biprod.inl-biprod.inr)≫inlX g 0 1 (by decide))≫
      (fstX g 1 0 (by decide)≫(biprod.fst : Q⊞Q⟶Q) + sndX g 1≫(biprod.fst : P⊞projectiveDualObj d P⟶P)≫f)=𝟙 Q
    simp only [Category.assoc,Category.id_comp,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,sub_comp,biprod.inr_fst,
      sub_zero,zero_comp,comp_zero,add_zero]
    exact biprod.inl_fst
  · exact (zeroDegreeChain_isZero Q (show i-1≠0 by omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
theorem formationSwapRelativeProjection_component {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hi' : formationInclusion d b (formationSwappedPairing d f)≫
      formationProjection d b (formationSwappedPairing d f)=0) :
    (relativeStructureChainMap d (formationSwapRelativeStructure d f b hi hi')).f 1≫
       formationSwapConeProjectionOne d f b =
      projectiveAdjoint d (formationSwapColumn d f b)≫eqToHom (projectiveDualObj_dual d Q) := by
  let g := formationSwapBoundaryMap d f b
  let s := formationSwapRelativeStructure d f b hi hi'
  let φ := formationSwapBoundaryPairing d f b
  let E := P⊞projectiveDualObj d P
  let a : P ⟶ E := biprod.inl
  let a' : projectiveDualObj d P ⟶ E := biprod.inr
  let π : Q⊞Q ⟶ Q := biprod.fst
  let r : E ⟶ P := biprod.fst
  let J := formationDualSwapPairing d P
  change s.relativeComponent d 1≫(fstX g 1 0 (by decide)≫π + sndX g 1≫r≫f) = _
  rw [comp_add,← Category.assoc,relativeComponent_fst_rel d s 1 0 (by decide),← Category.assoc,
    relativeComponent_snd d s 1]
  change (orientationSign 2 •
      (projectiveAdjoint d (g.f 1)≫φ ⟨(1,0),rfl⟩))≫π +
      formationSwapRelativePairing d f b ⟨(1,1),rfl⟩≫r≫f = _
  have hsign : orientationSign 2=1 := by norm_num [orientationSign]
  rw [hsign,one_zsmul,formationSwapRelativePairing_one]
  have hg : g.f 1=𝟙 E := formationSwapBoundaryMap_one d f b
  rw [hg]
  change (projectiveAdjoint d (𝟙 E)≫φ ⟨(1,0),rfl⟩)≫π+J≫r≫f=_
  rw [projectiveAdjoint_id]
  change (𝟙 (projectiveDualObj d E)≫
      (projectiveAdjoint d a≫formationPairing d f b ⟨(1,0),rfl⟩≫(biprod.inl : Q⟶Q⊞Q) -
        projectiveAdjoint d a'≫formationPairing d b (formationSwappedPairing d f) ⟨(1,0),rfl⟩≫biprod.inr))≫π +
      J≫r≫f=_
  rw [Category.id_comp,formationPairing_one_zero,formationPairing_one_zero,sub_comp]
  have hleft : (projectiveAdjoint d a≫b≫(biprod.inl : Q⟶Q⊞Q))≫π=projectiveAdjoint d a≫b := by
    rw [Category.assoc,Category.assoc,biprod.inl_fst,Category.comp_id]
  have hright : (projectiveAdjoint d a'≫formationSwappedPairing d f≫(biprod.inr : Q⟶Q⊞Q))≫π=0 := by
    rw [Category.assoc,Category.assoc,biprod.inr_fst,comp_zero,comp_zero]
  rw [hleft]
  change projectiveAdjoint d a≫b -
    (projectiveAdjoint d a'≫formationSwappedPairing d f≫(biprod.inr : Q⟶Q⊞Q))≫π +
    J≫r≫f=_
  rw [hright,sub_zero]
  have hJ : J≫r=projectiveAdjoint d a'≫eqToHom (projectiveDualObj_dual d P) := by
    unfold J formationDualSwapPairing
    rw [sub_comp]
    change (projectiveAdjoint d a'≫eqToHom (projectiveDualObj_dual d P)≫a)≫r -
      (projectiveAdjoint d a≫a')≫r=_
    rw [Category.assoc,Category.assoc,Category.assoc]
    have h₁ : a≫r=𝟙 P := biprod.inl_fst
    have h₂ : a'≫r=0 := biprod.inr_fst
    rw [h₁,h₂,Category.comp_id,comp_zero,sub_zero]
  rw [← Category.assoc J r f,hJ]
  have hI : formationSwapColumn d f b = pairingTranspose d b≫a+projectiveAdjoint d f≫a' :=
    biprod.lift_eq
  rw [hI,projectiveAdjoint_add,add_comp,projectiveAdjoint_comp,projectiveAdjoint_comp]
  have h₁ : projectiveAdjoint d (pairingTranspose d b)≫eqToHom (projectiveDualObj_dual d Q)=b := by
    rw [projectiveAdjoint_doubleDual_eq_transpose,pairingTranspose_transpose]
  have h₂ : projectiveAdjoint d (projectiveAdjoint d f)≫eqToHom (projectiveDualObj_dual d Q)=
      eqToHom (projectiveDualObj_dual d P)≫f := projectiveAdjoint_involutive_transport d f
  refine congrArg₂ (·+·) ?_ ?_
  · exact ((Category.assoc (projectiveAdjoint d a) _ _).trans
      (congrArg (fun x => projectiveAdjoint d a≫x) h₁)).symm
  · exact (Category.assoc (projectiveAdjoint d a') _ _).trans
      (((Category.assoc (projectiveAdjoint d a') _ _).trans
        (congrArg (fun x => projectiveAdjoint d a'≫x) h₂)).symm)

end Novikov.AdditiveAdjoint
