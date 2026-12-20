module

public import Novikov.SurgeryExtension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex.homotopyCofiber

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasFiniteBiproducts V]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def extensionConeQuotient {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) :
    HomologicalComplex.homotopyCofiber (extensionInclusion t) ⟶ Y :=
  desc (extensionInclusion t) (extensionProjection t) (Homotopy.ofEq (extension_inclusion_projection t))

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem extensionConeQuotient_inl {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX (extensionInclusion t) j i hij ≫ (extensionConeQuotient t).f i = 0 :=
  inlX_desc_f _ _ _ _ _ hij

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem extensionConeQuotient_inr {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i : ℤ) :
    inrX (extensionInclusion t) i ≫ (extensionConeQuotient t).f i = biprod.snd :=
  inrX_desc_f _ _ _ _

set_option backward.isDefEq.respectTransparency false in
def extensionConeSectionComponent {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel i j) :
    Y.X i ⟶ (HomologicalComplex.homotopyCofiber (extensionInclusion t)).X i :=
  (-t.off i j) ≫ inlX (extensionInclusion t) j i hij + biprod.inr ≫ inrX (extensionInclusion t) i

theorem extensionConeSectionComponent_independent {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y)
    (i j k : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) (hik : (ComplexShape.down ℤ).Rel i k) :
    extensionConeSectionComponent t i j hij = extensionConeSectionComponent t i k hik := by
  have hh := (ComplexShape.down ℤ).next_eq hij hik
  subst k
  rfl

set_option backward.isDefEq.respectTransparency false in
def extensionConeSection {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) :
    Y ⟶ HomologicalComplex.homotopyCofiber (extensionInclusion t) where
  f i := extensionConeSectionComponent t i (i-1) (by change i-1+1=i; omega)
  comm' i j hij := by
    let k := j-1
    have hjk : (ComplexShape.down ℤ).Rel j k := by change j-1+1=j; omega
    change extensionConeSectionComponent t i (i-1) _ ≫
      HomologicalComplex.homotopyCofiber.d (extensionInclusion t) i j =
        Y.d i j ≫ extensionConeSectionComponent t j k hjk
    rw [extensionConeSectionComponent_independent t i (i-1) j _ hij]
    unfold extensionConeSectionComponent
    rw [add_comp,Category.assoc,inlX_d (extensionInclusion t) i j k hij hjk,comp_add,
      Category.assoc,inrX_d]
    change (-t.off i j) ≫ (-(X.d j k ≫ inlX (extensionInclusion t) k j hjk)) +
      (-t.off i j) ≫ biprod.inl ≫ inrX (extensionInclusion t) j +
      biprod.inr ≫ extensionDifferential t i j ≫ inrX (extensionInclusion t) j =
      Y.d i j ≫ ((-t.off j k) ≫ inlX (extensionInclusion t) k j hjk + biprod.inr ≫ inrX (extensionInclusion t) j)
    have hc : t.off i j ≫ X.d j k = -(Y.d i j ≫ t.off j k) :=
      eq_neg_of_add_eq_zero_left (t.cycle i j k)
    rw [← Category.assoc (biprod.inr),extensionInr_d,add_comp,
      ← neg_comp,← Category.assoc (-t.off i j),CategoryTheory.Preadditive.neg_comp_neg,
      hc,comp_add,← Category.assoc (Y.d i j) (-t.off j k),comp_neg]
    simp only [Category.assoc,neg_comp]
    abel

set_option backward.isDefEq.respectTransparency false in
theorem extensionConeSection_quotient {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) :
    extensionConeSection t ≫ extensionConeQuotient t = 𝟙 Y := by
  apply HomologicalComplex.Hom.ext
  funext i
  change extensionConeSectionComponent t i (i-1) _ ≫ (extensionConeQuotient t).f i = 𝟙 _
  unfold extensionConeSectionComponent
  simp only [add_comp,Category.assoc,extensionConeQuotient_inl,extensionConeQuotient_inr,
    comp_zero,zero_add,biprod.inr_snd]

def extensionConeContractionComponent {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y)
    (i j : ℤ) : (HomologicalComplex.homotopyCofiber (extensionInclusion t)).X i ⟶
      (HomologicalComplex.homotopyCofiber (extensionInclusion t)).X j :=
  if h : (ComplexShape.down ℤ).Rel j i then
    sndX (extensionInclusion t) i ≫ biprod.fst ≫ inlX (extensionInclusion t) i j h
  else 0

set_option backward.isDefEq.respectTransparency false in
theorem extensionConeContractionComponent_rel {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y)
    (i j : ℤ) (h : (ComplexShape.down ℤ).Rel j i) :
    extensionConeContractionComponent t i j =
      sndX (extensionInclusion t) i ≫ biprod.fst ≫ inlX (extensionInclusion t) i j h :=
  dite_eq_left h

set_option backward.isDefEq.respectTransparency false in
def extensionConeContraction {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) :
    Homotopy (𝟙 (HomologicalComplex.homotopyCofiber (extensionInclusion t)))
      (extensionConeQuotient t ≫ extensionConeSection t) where
  hom := extensionConeContractionComponent t
  zero i j h := dite_eq_right h
  comm i := by
    let j := i-1
    let k := i+1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    have hki : (ComplexShape.down ℤ).Rel k i := rfl
    rw [dNext_eq _ hij,prevD_eq _ hki,extensionConeContractionComponent_rel _ _ _ hij,
      extensionConeContractionComponent_rel _ _ _ hki]
    change 𝟙 _ = HomologicalComplex.homotopyCofiber.d (extensionInclusion t) i j ≫
      (sndX (extensionInclusion t) j ≫ biprod.fst ≫ inlX (extensionInclusion t) j i hij) +
      (sndX (extensionInclusion t) i ≫ biprod.fst ≫ inlX (extensionInclusion t) i k hki) ≫
        HomologicalComplex.homotopyCofiber.d (extensionInclusion t) k i +
      (show HomologicalComplex.homotopyCofiber.X (extensionInclusion t) i ⟶
        HomologicalComplex.homotopyCofiber.X (extensionInclusion t) i from
        (extensionConeQuotient t).f i ≫ extensionConeSectionComponent t i j hij)
    apply ext_from_X (extensionInclusion t) j i hij
    · simp only [comp_add,Category.assoc,inlX_d_assoc _ _ _ _ hij
          (show (ComplexShape.down ℤ).Rel j (j-1) by change j-1+1=j; omega),
        add_comp,inlX_sndX_assoc,inrX_sndX_assoc,zero_comp,add_zero,
        extensionConeQuotient_inl_assoc,Category.comp_id]
      have hh : ((-X.d j (j-1) ≫ inlX (extensionInclusion t) (j-1) j
          (by change j-1+1=j; omega)) ≫ sndX (extensionInclusion t) j ≫ biprod.fst ≫
          inlX (extensionInclusion t) j i hij) = 0 := by
        rw [neg_comp,Category.assoc,inlX_sndX_assoc,zero_comp,comp_zero,neg_zero]
      rw [hh,zero_add]
      change _ = (biprod.inl : X.X j ⟶ _) ≫ biprod.fst ≫ inlX (extensionInclusion t) j i hij
      rw [biprod.inl_fst_assoc]
    · simp only [comp_add,Category.assoc,inrX_d_assoc,inrX_sndX_assoc,
        inlX_d _ _ _ _ hki hij, extensionConeQuotient_inr_assoc,Category.comp_id]
      change inrX (extensionInclusion t) i =
        extensionDifferential t i j ≫ biprod.fst ≫ inlX (extensionInclusion t) j i hij +
        (biprod.fst ≫ (-X.d i j ≫ inlX (extensionInclusion t) j i hij) +
          biprod.fst ≫ biprod.inl ≫ inrX (extensionInclusion t) i) +
        biprod.snd ≫ ((-t.off i j) ≫ inlX (extensionInclusion t) j i hij +
          biprod.inr ≫ inrX (extensionInclusion t) i)
      rw [extensionDifferential_fst_assoc]
      simp only [comp_add,add_comp,Category.assoc,comp_neg,neg_comp]
      have hh : (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :
          (X.X i ⊞ Y.X i) ⟶ _) = 𝟙 _ := by
        apply biprod.hom_ext <;> simp
      have hh' := congrArg (fun m => m ≫ inrX (extensionInclusion t) i) hh
      simp only [add_comp,Category.assoc,Category.id_comp] at hh'
      refine hh'.symm.trans ?_
      abel

def extensionConeQuotientHomotopyEquiv {X Y : ChainComplex V ℤ} (t : ExtensionDatum X Y) :
    HomotopyEquiv (HomologicalComplex.homotopyCofiber (extensionInclusion t)) Y where
  hom := extensionConeQuotient t
  inv := extensionConeSection t
  homotopyHomInvId := (extensionConeContraction t).symm
  homotopyInvHomId := Homotopy.ofEq (extensionConeSection_quotient t)

end Novikov
