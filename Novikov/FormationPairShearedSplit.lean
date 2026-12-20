module

public import Novikov.FormationPairAdded

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 2)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "P" => p.boundaryChain.X 1
local notation "Q" => p.boundaryChain.X 0
local notation "D₁" => p.chain.X 1
local notation "D₂" => p.chain.X 2
local notation "E" => projectiveDualObj d D₁⊞D₂
local notation "F" => projectiveDualObj d D₂⊞D₁
local notation "A" => P⊞E
local notation "B" => Q⊞F
local notation "a₀" => formationPairProjectionP d p
local notation "a₁" => formationPairProjectionU d p
local notation "a₂" => formationPairProjectionV d p

set_option backward.isDefEq.respectTransparency false in
theorem formationPairLowerShear_apply : formationPairLowerShear d p≫formationPairAddedPairing d p=
    a₀≫p.inclusion.f 1≫biprod.inr≫biprod.inr-
    a₁≫projectiveAdjoint d (p.inclusion.f 1)≫formationPairBoundaryRow d p≫biprod.inl+
    (a₂≫p.chain.d 2 1≫biprod.inr≫biprod.inr-
      a₁≫projectiveAdjoint d (p.chain.d 2 1)≫biprod.inl≫biprod.inr)+
    a₁≫formationPairMiddle d p≫biprod.inr≫biprod.inr := by
  unfold formationPairLowerShear
  rw [formationPairCross_transpose,formationPairInterior_transpose]
  simp only [formationPairCross,formationPairInterior,formationPairDiagonal,sub_comp,add_comp,Category.assoc,
    formationPairAddedPairing_U,formationPairAddedPairing_P,formationPairAddedPairing_V]

def formationNegFirstIso (U T : Karoubi C) : U⊞T≅U⊞T :=
  biprod.mapIso ⟨-𝟙 U,-𝟙 U,by simp,by simp⟩ (Iso.refl T)


set_option backward.isDefEq.respectTransparency false in
theorem formationNegFirstIso_left (U T : Karoubi C) :
    (biprod.inl : U⟶U⊞T)≫(formationNegFirstIso U T).hom=-biprod.inl := by
  change biprod.inl≫biprod.map (-𝟙 U) (𝟙 T)=-biprod.inl
  rw [biprod.inl_map,neg_comp,Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
theorem formationNegFirstIso_right (U T : Karoubi C) :
    (biprod.inr : T⟶U⊞T)≫(formationNegFirstIso U T).hom=biprod.inr := by
  change biprod.inr≫biprod.map (-𝟙 U) (𝟙 T)=biprod.inr
  rw [biprod.inr_map,Category.id_comp]

def formationPairShearedDifferential : A⟶B :=
  formationPairAddedDifferential d p+formationPairLowerShear d p≫formationPairAddedPairing d p

set_option backward.isDefEq.respectTransparency false in
theorem formationPairAddedDifferential_apply :
    formationPairAddedDifferential d p=a₀≫p.boundaryChain.d 1 0≫biprod.inl := by
  apply biprod.hom_ext'
  · change biprod.inl≫biprod.map (p.boundaryChain.d 1 0) (0 : E⟶F)=
      biprod.inl≫biprod.fst≫p.boundaryChain.d 1 0≫biprod.inl
    rw [biprod.inl_map,biprod.inl_fst_assoc]
  · change biprod.inr≫biprod.map (p.boundaryChain.d 1 0) (0 : E⟶F)=
      biprod.inr≫biprod.fst≫p.boundaryChain.d 1 0≫biprod.inl
    rw [biprod.inr_map,zero_comp,biprod.inr_fst_assoc,zero_comp]

set_option backward.isDefEq.respectTransparency false in
theorem formationPairShearedDifferential_transport :
    formationPairShearedDifferential d p≫(formationNegFirstIso Q F).hom=
      formationPairBlockDifferential d p := by
  rw [formationPairShearedDifferential,formationPairAddedDifferential_apply,formationPairLowerShear_apply]
  simp only [add_comp,sub_comp,Category.assoc,formationNegFirstIso_left,formationNegFirstIso_right,
    comp_neg,sub_neg_eq_add]
  unfold formationPairBlockDifferential
  simp only [formationPairProjectionP,biprod.desc_eq,
    biprod.lift_eq,Category.assoc,comp_add,add_comp,zero_comp,zero_add,neg_comp,comp_neg]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem formationPairShearedDifferential_regular :
    ∃ r : B⟶A, formationPairShearedDifferential d p≫r≫formationPairShearedDifferential d p=
      formationPairShearedDifferential d p := by
  obtain ⟨r,hr⟩ := formationPairBlock_split d p
  let e := formationNegFirstIso Q F
  let D := formationPairShearedDifferential d p
  have he : D≫e.hom=formationPairBlockDifferential d p := formationPairShearedDifferential_transport d p
  refine ⟨e.hom≫r,(cancel_mono e.hom).mp ?_⟩
  calc
    (D≫(e.hom≫r)≫D)≫e.hom = (D≫e.hom)≫r≫(D≫e.hom) := by
      simp only [Category.assoc]
    _ = formationPairBlockDifferential d p := by rw [he,hr]
    _ = D≫e.hom := he.symm

theorem formationPairMiddle_skew
    (hs : gradedTranspose d p.chain 2 p.relativeStructure.leading=p.relativeStructure.leading) :
    pairingTranspose d (formationPairMiddle d p)=-formationPairMiddle d p := by
  have h := congrFun hs (⟨(1,1),rfl⟩ : GradingIndex 2)
  change (orientationSign (1*1)) • pairingTranspose d (formationPairMiddle d p)=
    formationPairMiddle d p at h
  rw [show orientationSign (1*1) = -1 by norm_num [orientationSign],neg_one_zsmul] at h
  exact (neg_eq_iff_eq_neg.mp h)

def formationPairStabilized (a : SplitFormation d P Q) : SplitFormation d A B :=
  (SplitFormation.exists_sum_rows a (formationPairZero d p)).choose

def formationPairSheared (a : SplitFormation d P Q) (hJ : pairingTranspose d (formationPairMiddle d p)=-formationPairMiddle d p) :
    SplitFormation d A B :=
  (formationPairStabilized d p a).changeAmbient (formationLowerIso d (formationPairLowerShear d p))
    (formationLowerIso_isometry d (formationPairLowerShear d p) (formationPairLowerShear_skew d p hJ))

theorem formationPairStabilized_differential (a : SplitFormation d P Q) (hf : a.differential=p.boundaryChain.d 1 0) :
    (formationPairStabilized d p a).differential=formationPairAddedDifferential d p := by
  have h := (SplitFormation.exists_sum_rows a (formationPairZero d p)).choose_spec.1
  change (formationPairStabilized d p a).differential=biprod.map a.differential (formationPairZero d p).differential at h
  rw [hf,formationPairZero_f] at h
  exact h

theorem formationPairStabilized_pairing (a : SplitFormation d P Q) (hb : a.pairing=formationPairBoundaryRow d p) :
    (formationPairStabilized d p a).pairing=formationPairAddedPairing d p := by
  calc
    _ = (formationDualBiprodIso d P E).hom≫biprod.map a.pairing (formationPairZero d p).pairing :=
      (SplitFormation.exists_sum_rows a (formationPairZero d p)).choose_spec.2.1
    _ = _ := by rw [hb,formationPairZero_b,formationPairAddedPairing]

set_option backward.isDefEq.respectTransparency false in
theorem formationPairSheared_differential (a : SplitFormation d P Q) (hf : a.differential=p.boundaryChain.d 1 0)
    (hb : a.pairing=formationPairBoundaryRow d p)
    (hJ : pairingTranspose d (formationPairMiddle d p)=-formationPairMiddle d p) :
    (formationPairSheared d p a hJ).differential=formationPairShearedDifferential d p := by
  unfold formationPairSheared
  rw [SplitFormation.changeAmbient_f,← Category.assoc,formationLowerIso_right,add_comp,Category.assoc]
  change biprod.inr≫formationProjection d _ _+formationPairLowerShear d p≫biprod.inl≫formationProjection d _ _=_
  unfold formationProjection
  rw [biprod.inr_desc,biprod.inl_desc,formationPairStabilized_differential d p a hf,
    formationPairStabilized_pairing d p a hb]
  all_goals rfl

theorem formationPairSheared_regular (a : SplitFormation d P Q) (hf : a.differential=p.boundaryChain.d 1 0)
    (hb : a.pairing=formationPairBoundaryRow d p)
    (hJ : pairingTranspose d (formationPairMiddle d p)=-formationPairMiddle d p) :
    ∃ r : B⟶A, (formationPairSheared d p a hJ).differential≫r≫(formationPairSheared d p a hJ).differential=
      (formationPairSheared d p a hJ).differential := by
  rw [formationPairSheared_differential d p a hf hb hJ]
  exact formationPairShearedDifferential_regular d p

end Novikov.AdditiveAdjoint
