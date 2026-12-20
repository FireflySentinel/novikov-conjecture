module

public import Novikov.FormationNestedCone
public import Novikov.SurgeryOddLefschetz

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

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

abbrev formationPairBoundaryRow : projectiveDualObj d P⟶Q :=
  p.relativeStructure.boundaryStructure.leading ⟨(1,0),rfl⟩

abbrev formationPairMiddle : projectiveDualObj d D₁⟶D₁ := p.relativeStructure.leading ⟨(1,1),rfl⟩

set_option backward.isDefEq.respectTransparency false in
def formationPairBlockDifferential : P⊞E⟶Q⊞F :=
  biprod.desc
    (biprod.lift (-p.boundaryChain.d 1 0) (biprod.lift 0 (p.inclusion.f 1)))
    (biprod.desc
      (biprod.lift (projectiveAdjoint d (p.inclusion.f 1)≫formationPairBoundaryRow d p)
        (biprod.lift (-projectiveAdjoint d (p.chain.d 2 1)) (formationPairMiddle d p)))
      (biprod.lift 0 (biprod.lift 0 (p.chain.d 2 1))))

set_option backward.isDefEq.respectTransparency false in
theorem formationPairRelative_one : p.relativeForm.f 1=
    projectiveAdjoint d (p.inclusion.f 1)≫formationPairBoundaryRow d p≫inlX p.inclusion 0 1 (by decide)+
      formationPairMiddle d p≫inrX p.inclusion 1 := by
  rw [p.relativeFormula]
  unfold RelativeSymmetricStructure.relativeComponent
  change (orientationSign 2 • (projectiveAdjoint d (p.inclusion.f 1)≫formationPairBoundaryRow d p))≫
    inlX p.inclusion 0 1 (by decide)+formationPairMiddle d p≫inrX p.inclusion 1 = _
  rw [show orientationSign 2=1 from ite_eq_left ⟨1,by decide⟩,one_smul,Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem formationPairDual_d_one : (projectiveDualChain d 2 p.chain).d 1 0=projectiveAdjoint d (p.chain.d 2 1) := by
  change orientationSign 2 • projectiveAdjoint d (p.chain.d 2 1)=_
  rw [show orientationSign 2=1 from ite_eq_left ⟨1,by decide⟩,one_smul]

set_option backward.isDefEq.respectTransparency false in
theorem formationPairBlock_transport :
    formationPairBlockDifferential d p≫(nestedConeIso p.inclusion p.relativeForm (i:=1) (j:=0) (by decide)).hom=
      (nestedConeIso p.inclusion p.relativeForm (i:=2) (j:=1) (by decide)).hom≫(homotopyCofiber p.relativeForm).d 2 1 := by
  let h₁ : (ComplexShape.down ℤ).Rel 1 0 := by decide
  let h₂ : (ComplexShape.down ℤ).Rel 2 1 := by decide
  let f := p.inclusion
  let g := p.relativeForm
  let e₀ := nestedConeIso f g h₁
  let e₁ := nestedConeIso f g h₂
  change formationPairBlockDifferential d p≫e₀.hom=e₁.hom≫homotopyCofiber.d g 2 1
  have hP : (biprod.inl : P⟶P⊞E)≫e₁.hom=inlX f 1 2 h₂≫inrX g 2 :=
    nestedConeIso_left f g h₂
  have hU : (biprod.inl : projectiveDualObj d D₁⟶E)≫biprod.inr≫e₁.hom=inlX g 1 2 h₂ :=
    nestedConeIso_middle f g h₂
  have hV : (biprod.inr : D₂⟶E)≫biprod.inr≫e₁.hom=inrX f 2≫inrX g 2 :=
    nestedConeIso_right f g h₂
  have hQ : (biprod.inl : Q⟶Q⊞F)≫e₀.hom=inlX f 0 1 h₁≫inrX g 1 :=
    nestedConeIso_left f g h₁
  have hR : (biprod.inl : projectiveDualObj d D₂⟶F)≫biprod.inr≫e₀.hom=inlX g 0 1 h₁ :=
    nestedConeIso_middle f g h₁
  have hS : (biprod.inr : D₁⟶F)≫biprod.inr≫e₀.hom=inrX f 1≫inrX g 1 :=
    nestedConeIso_right f g h₁
  apply biprod.hom_ext'
  · have h := congrArg (·≫homotopyCofiber.d g 2 1) hP
    simp only [Category.assoc] at h
    rw [h,inrX_d]
    change biprod.inl≫formationPairBlockDifferential d p≫e₀.hom =
      inlX f 1 2 h₂≫homotopyCofiber.d f 2 1≫inrX g 1
    rw [inlX_d_assoc f 2 1 0 h₂ h₁]
    unfold formationPairBlockDifferential
    simp only [biprod.inl_desc_assoc,biprod.lift_eq,add_comp,Category.assoc,zero_comp,zero_add,hQ,hS,neg_comp]
    rfl
  · apply biprod.hom_ext'
    · have h := congrArg (·≫homotopyCofiber.d g 2 1) hU
      simp only [Category.assoc] at h
      rw [h,inlX_d g 2 1 0 h₂ h₁]
      change biprod.inl≫biprod.inr≫formationPairBlockDifferential d p≫e₀.hom =
        -(projectiveDualChain d 2 p.chain).d 1 0≫inlX g 0 1 h₁+g.f 1≫inrX g 1
      rw [formationPairDual_d_one d p,show g.f 1=_ from formationPairRelative_one d p]
      unfold formationPairBlockDifferential
      simp only [biprod.inr_desc_assoc,biprod.inl_desc_assoc,biprod.lift_eq,add_comp,
        Category.assoc,neg_comp,hQ,hR,hS]
      dsimp only [f]
      abel
    · have h := congrArg (·≫homotopyCofiber.d g 2 1) hV
      simp only [Category.assoc] at h
      rw [h,inrX_d]
      change biprod.inr≫biprod.inr≫formationPairBlockDifferential d p≫e₀.hom =
        inrX f 2≫homotopyCofiber.d f 2 1≫inrX g 1
      rw [inrX_d_assoc]
      unfold formationPairBlockDifferential
      simp only [biprod.inr_desc_assoc,biprod.lift_eq,add_comp,Category.assoc,zero_comp,zero_add,hS]

set_option backward.isDefEq.respectTransparency false in
theorem formationPairBlock_split :
    ∃ r : Q⊞F⟶P⊞E,
      formationPairBlockDifferential d p≫r≫formationPairBlockDifferential d p=formationPairBlockDifferential d p := by
  let K := homotopyCofiber p.relativeForm
  let e := nestedConeIso p.inclusion p.relativeForm (i:=2) (j:=1) (by decide)
  let t := nestedConeIso p.inclusion p.relativeForm (i:=1) (j:=0) (by decide)
  let D := formationPairBlockDifferential d p
  have h : D=e.hom≫K.d 2 1≫t.inv := by
    apply (cancel_mono t.hom).mp
    change formationPairBlockDifferential d p≫t.hom=(e.hom≫K.d 2 1≫t.inv)≫t.hom
    rw [show formationPairBlockDifferential d p≫t.hom=e.hom≫K.d 2 1 from
      formationPairBlock_transport d p]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  let L : HomotopyEquiv (projectiveDualChain d 2 p.chain) (homotopyCofiber p.inclusion) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  obtain ⟨H⟩ := (chainCone_contractible_iff L.hom).mpr L.homotopyEquivalences_hom
  let r := t.hom≫H.hom 1 2≫e.inv
  refine ⟨r,?_⟩
  change D≫r≫D=D
  rw [h]
  change (e.hom≫K.d 2 1≫t.inv)≫(t.hom≫H.hom 1 2≫e.inv)≫(e.hom≫K.d 2 1≫t.inv)=_
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  have hreg : K.d 2 1≫H.hom 1 2≫K.d 2 1=K.d 2 1 :=
    differential_homotopy_differential K H 2 1
  simpa only [Category.assoc] using congrArg (fun z => e.hom≫z≫t.inv) hreg

end Novikov.AdditiveAdjoint
