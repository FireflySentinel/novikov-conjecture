module

public import Novikov.LFormationHyperbolic
public import Novikov.TwoTermSplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem binaryTwoTermSupport {X Y : ProjectiveChain (C := C)}
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i))
    (hY : ∀ i, i≠0 → i≠1 → IsZero (Y.X i)) (i : ℤ) (h₀ : i≠0) (h₁ : i≠1) :
    IsZero ((binaryChain X Y).X i) :=
  (biprod_isZero_iff _ _).mpr ⟨hX i h₀ h₁,hY i h₀ h₁⟩

abbrev formationSwapBoundary {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :=
  binaryChain (formationChain f) (formationChain b)

abbrev formationSwapMiddle {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :=
  formationChain (formationSwapRow d f b)

theorem formationSwapBoundary_support {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (i : ℤ) (h₀ : i≠0) (h₁ : i≠1) : IsZero ((formationSwapBoundary d f b).X i) :=
  binaryTwoTermSupport (fun _ => formationChain_isZero f) (fun _ => formationChain_isZero b) i h₀ h₁

theorem formationSwapMiddle_support {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (i : ℤ) (h₀ : i≠0) (h₁ : i≠1) : IsZero ((formationSwapMiddle d f b).X i) :=
  formationChain_isZero (formationSwapRow d f b) h₀ h₁

set_option backward.isDefEq.respectTransparency false in
def formationSwapBoundaryMap {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    formationSwapBoundary d f b ⟶ formationSwapMiddle d f b := by
  let X := formationChain f
  let Y := formationChain b
  refine twoTermChainMap (formationSwapBoundary_support d f b) (formationSwapMiddle_support d f b)
    (biprod.desc (𝟙 Q) (𝟙 Q)) (𝟙 (P ⊞ projectiveDualObj d P)) ?_
  change 𝟙 (P ⊞ projectiveDualObj d P)≫(formationChain (formationSwapRow d f b)).d 1 0 =
    (binaryChain X Y).d 1 0≫biprod.desc (𝟙 Q) (𝟙 Q)
  rw [formationChain_d]
  have h₁ := (binaryChainInl X Y).comm' 1 0 (by decide)
  have h₂ := (binaryChainInr X Y).comm' 1 0 (by decide)
  change biprod.inl≫(binaryChain X Y).d 1 0=X.d 1 0≫biprod.inl at h₁
  change biprod.inr≫(binaryChain X Y).d 1 0=Y.d 1 0≫biprod.inr at h₂
  change 𝟙 _≫formationSwapRow d f b = _
  rw [Category.id_comp]
  apply biprod.hom_ext'
  · have h := congrArg (fun g : X.X 1 ⟶ (binaryChain X Y).X 0 => g≫
        (biprod.desc (𝟙 Q) (𝟙 Q) : (binaryChain X Y).X 0 ⟶ Q)) h₁
    rw [← Category.assoc]
    change biprod.inl≫biprod.desc f b = (biprod.inl≫(binaryChain X Y).d 1 0)≫biprod.desc (𝟙 Q) (𝟙 Q)
    rw [biprod.inl_desc]
    refine ((formationChain_d f).symm.trans ?_).trans h.symm
    change X.d 1 0 = (X.d 1 0≫(biprod.inl : Q ⟶ Q⊞Q))≫biprod.desc (𝟙 Q) (𝟙 Q)
    rw [Category.assoc,biprod.inl_desc]
    exact (formationChain_d f).trans ((Category.comp_id f).symm.trans
      (congrArg (fun u => u≫𝟙 Q) (formationChain_d f).symm))
  · have h := congrArg (fun g : Y.X 1 ⟶ (binaryChain X Y).X 0 => g≫
        (biprod.desc (𝟙 Q) (𝟙 Q) : (binaryChain X Y).X 0 ⟶ Q)) h₂
    rw [← Category.assoc]
    change biprod.inr≫biprod.desc f b = (biprod.inr≫(binaryChain X Y).d 1 0)≫biprod.desc (𝟙 Q) (𝟙 Q)
    rw [biprod.inr_desc]
    refine ((formationChain_d b).symm.trans ?_).trans h.symm
    change Y.d 1 0 = (Y.d 1 0≫(biprod.inr : Q ⟶ Q⊞Q))≫biprod.desc (𝟙 Q) (𝟙 Q)
    rw [Category.assoc,biprod.inr_desc]
    exact (formationChain_d b).trans ((Category.comp_id b).symm.trans
      (congrArg (fun u => u≫𝟙 Q) (formationChain_d b).symm))

theorem formationSwapBoundaryMap_zero {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (formationSwapBoundaryMap d f b).f 0=biprod.desc (𝟙 Q) (𝟙 Q) :=
  twoTermComponentMap_zero (X := formationSwapBoundary d f b) (Y := formationSwapMiddle d f b)
    (biprod.desc (𝟙 Q) (𝟙 Q)) (𝟙 (P⊞projectiveDualObj d P))

theorem formationSwapBoundaryMap_one {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    (formationSwapBoundaryMap d f b).f 1=𝟙 (P ⊞ projectiveDualObj d P) :=
  twoTermComponentMap_one (X := formationSwapBoundary d f b) (Y := formationSwapMiddle d f b)
    (biprod.desc (𝟙 Q) (𝟙 Q)) (𝟙 (P⊞projectiveDualObj d P))

def formationSwapBoundaryPairing {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    GradedPairing d (formationSwapBoundary d f b) 1 :=
  pushPairing d (binaryChainInl _ _) 1 (formationPairing d f b) -
    pushPairing d (binaryChainInr _ _) 1 (formationPairing d b (formationSwappedPairing d f))

def formationSwapRelativePairing {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    GradedPairing d (formationSwapMiddle d f b) 2 :=
  sparsePairing d _ (a := 1) (b := 1) rfl (formationDualSwapPairing d P)

theorem formationSwapRelativePairing_one {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    formationSwapRelativePairing d f b ⟨(1,1),rfl⟩ = formationDualSwapPairing d P :=
  sparsePairing_entry d _ rfl _

theorem formationSwapRelativePairing_symm {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    gradedTranspose d (formationSwapMiddle d f b) 2 (formationSwapRelativePairing d f b) =
      formationSwapRelativePairing d f b := by
  apply twoTermPairing_two_ext d (formationSwapMiddle_support d f b)
  change orientationSign (1*1) • pairingTranspose d (formationSwapRelativePairing d f b ⟨(1,1),rfl⟩)=_
  rw [formationSwapRelativePairing_one]
  change orientationSign (1*1) • pairingTranspose d (formationDualSwapPairing d P) = formationDualSwapPairing d P
  rw [show orientationSign (1*1) = -1 by norm_num [orientationSign],neg_one_zsmul,
      formationDualSwapPairing_transpose,neg_neg]

theorem formationSwapBoundaryPairing_symm {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    gradedTranspose d (formationSwapBoundary d f b) 1 (formationSwapBoundaryPairing d f b) =
      formationSwapBoundaryPairing d f b := by
  unfold formationSwapBoundaryPairing
  rw [map_sub,pushPairing_transpose,pushPairing_transpose,formationPairing_symmetric,formationPairing_symmetric]

set_option backward.isDefEq.respectTransparency false in
theorem formationSwapRelativePairing_boundary {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q) :
    ∀ t : GradingIndex 1,
      pairingBoundary d (formationSwapMiddle d f b) 2 (formationSwapRelativePairing d f b) ⟨t.val,by omega⟩ =
      pushPairing d (formationSwapBoundaryMap d f b) 1 (formationSwapBoundaryPairing d f b) t := by
  let X := formationSwapMiddle d f b
  let A := formationSwapRelativePairing d f b
  let B := pushPairing d (formationSwapBoundaryMap d f b) 1 (formationSwapBoundaryPairing d f b)
  have hA : gradedTranspose d X 2 A=A := formationSwapRelativePairing_symm d f b
  have hB : gradedTranspose d X 1 B=B := by
    exact (pushPairing_transpose d _ _ _).trans
      (congrArg (pushPairing d (formationSwapBoundaryMap d f b) 1) (formationSwapBoundaryPairing_symm d f b))
  let D : GradedPairing d X 1 := pairingBoundary d X 2 A
  have hD : gradedTranspose d X 1 D=D := by
    change gradedTranspose d X (2-1) (pairingBoundary d X 2 A)=_
    rw [← pairingBoundary_transpose,hA]
  have H : D ⟨(1,0),rfl⟩=B ⟨(1,0),rfl⟩ := by
    have h0 : A ⟨(2,0),rfl⟩=0 :=
      (projectiveDualObj_isZero d (formationSwapMiddle_support d f b 2 (by decide) (by decide))).eq_of_src _ _
    have h1 : A ⟨(1,1),rfl⟩=formationDualSwapPairing d P := formationSwapRelativePairing_one d f b
    change projectiveAdjoint d (X.d 2 1)≫A ⟨(2,0),rfl⟩ + orientationSign 1 •
      (A ⟨(1,1),rfl⟩≫X.d 1 0) = _
    rw [h0,comp_zero,zero_add,h1,show orientationSign 1 = -1 by norm_num [orientationSign],neg_one_zsmul]
    have h : X.d 1 0=formationSwapRow d f b := formationChain_d _
    rw [h,formationDualSwapPairing_row,neg_sub]
    change _ = projectiveAdjoint d ((formationSwapBoundaryMap d f b).f 1)≫
      (formationSwapBoundaryPairing d f b ⟨(1,0),rfl⟩)≫(formationSwapBoundaryMap d f b).f 0
    rw [formationSwapBoundaryMap_one,formationSwapBoundaryMap_zero]
    change _ = projectiveAdjoint d (𝟙 (P ⊞ projectiveDualObj d P))≫
      (projectiveAdjoint d (biprod.inl : P ⟶ _)≫formationPairing d f b ⟨(1,0),rfl⟩≫
        (biprod.inl : Q ⟶ Q⊞Q) -
       projectiveAdjoint d (biprod.inr : projectiveDualObj d P ⟶ _)≫formationPairing d b (formationSwappedPairing d f) ⟨(1,0),rfl⟩≫
        (biprod.inr : Q ⟶ Q⊞Q))≫biprod.desc (𝟙 Q) (𝟙 Q)
    rw [projectiveAdjoint_id, Category.id_comp,formationPairing_one_zero,formationPairing_one_zero,sub_comp]
    simp only [Category.assoc,biprod.inl_desc,biprod.inr_desc]
    change _ = (projectiveAdjoint d (biprod.inl : P ⟶ P⊞projectiveDualObj d P)≫b≫𝟙 Q) -
      (projectiveAdjoint d (biprod.inr : projectiveDualObj d P ⟶ P⊞projectiveDualObj d P)≫formationSwappedPairing d f≫𝟙 Q)
    rw [Category.comp_id,Category.comp_id]
  have H' : D ⟨(0,1),rfl⟩=B ⟨(0,1),rfl⟩ :=
    (strictDegreeOne_pairingTranspose_at d D hD 0 1 rfl).symm.trans
      ((congrArg (pairingTranspose d) H).trans (strictDegreeOne_pairingTranspose_at d B hB 0 1 rfl))
  exact fun t => congrFun (twoTermPairing_ext d (formationSwapMiddle_support d f b) D B H' H) t

theorem formationSwapBoundaryPairing_cycle {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hi' : formationInclusion d b (formationSwappedPairing d f)≫
      formationProjection d b (formationSwappedPairing d f)=0) :
    pairingBoundary d (formationSwapBoundary d f b) 1 (formationSwapBoundaryPairing d f b)=0 := by
  unfold formationSwapBoundaryPairing
  rw [map_sub,pushPairing_boundary,pushPairing_boundary,
    formationPairing_cycle d f b hi,formationPairing_cycle d b (formationSwappedPairing d f) hi',
    map_zero,map_zero,sub_zero]

def formationSwapRelativeStructure {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hi' : formationInclusion d b (formationSwappedPairing d f)≫
      formationProjection d b (formationSwappedPairing d f)=0) :
    RelativeSymmetricStructure d (formationSwapBoundaryMap d f b) 2 :=
  relativeSymmetricPairingStructure d (formationSwapBoundaryPairing d f b)
    (formationSwapBoundaryPairing_cycle d f b hi hi')
    (formationSwapBoundaryPairing_symm d f b)
    (formationSwapRelativePairing d f b)
    (funext (formationSwapRelativePairing_boundary d f b))
    (formationSwapRelativePairing_symm d f b)

end Novikov.AdditiveAdjoint
