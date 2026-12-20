module

public import Novikov.SurgeryGluingChains
public import Novikov.SurgeryOrthogonal

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov

open AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev gluingExternalRetract (W Y : ProjectiveChain (C:=C)) := binaryChainFst W (binaryChain Y Y)

def gluingSharedRetract (W Y : ProjectiveChain (C:=C)) : gluingBoundary W Y ⟶ Y :=
  binaryChainSnd W (binaryChain Y Y)≫binaryChainFst Y Y

def gluingBoundarySection (W Y : ProjectiveChain (C:=C)) : Y ⟶ gluingBoundary W Y :=
  binaryChainInr Y Y≫binaryChainInr W (binaryChain Y Y)

@[reassoc]
theorem gluingExternal_retract (W Y : ProjectiveChain (C:=C)) :
    gluingBoundaryExternal W Y≫gluingExternalRetract W Y=𝟙 _ := binaryChainInl_fst _ _

@[reassoc]
theorem gluingExternal_sharedRetract (W Y : ProjectiveChain (C:=C)) :
    gluingBoundaryExternal W Y≫gluingSharedRetract W Y=0 := by
  unfold gluingBoundaryExternal gluingSharedRetract
  rw [binaryChainInl_snd_assoc,zero_comp]

@[reassoc]
theorem gluingShared_externalRetract (W Y : ProjectiveChain (C:=C)) :
    gluingBoundaryShared W Y≫gluingExternalRetract W Y=0 := by
  unfold gluingBoundaryShared gluingExternalRetract
  rw [Category.assoc,binaryChainInr_fst,comp_zero]

@[reassoc]
theorem gluingShared_retract (W Y : ProjectiveChain (C:=C)) :
    gluingBoundaryShared W Y≫gluingSharedRetract W Y=𝟙 _ := by
  unfold gluingBoundaryShared gluingSharedRetract
  rw [Category.assoc,binaryChainInr_snd_assoc,cylinderAntiDiagonal,sub_comp,
    binaryChainInl_fst,binaryChainInr_fst,sub_zero]

@[reassoc]
theorem gluingSection_externalRetract (W Y : ProjectiveChain (C:=C)) :
    gluingBoundarySection W Y≫gluingExternalRetract W Y=0 := by
  unfold gluingBoundarySection gluingExternalRetract
  rw [Category.assoc,binaryChainInr_fst,comp_zero]

@[reassoc]
theorem gluingSection_sharedRetract (W Y : ProjectiveChain (C:=C)) :
    gluingBoundarySection W Y≫gluingSharedRetract W Y=0 := by
  unfold gluingBoundarySection gluingSharedRetract
  rw [Category.assoc,binaryChainInr_snd_assoc,binaryChainInr_fst]

@[reassoc]
theorem gluingSection_projection (W Y : ProjectiveChain (C:=C)) :
    gluingBoundarySection W Y≫gluingBoundaryProjection W Y=𝟙 _ := by
  unfold gluingBoundarySection gluingBoundaryProjection cylinderBoundaryInclusion
  rw [Category.assoc,binaryChainInr_snd_assoc,binaryChainInr_desc]

theorem gluingBoundary_sum (W Y : ProjectiveChain (C:=C)) :
    gluingExternalRetract W Y≫gluingBoundaryExternal W Y+
      gluingSharedRetract W Y≫gluingBoundaryShared W Y+
      gluingBoundaryProjection W Y≫gluingBoundarySection W Y=𝟙 _ := by
  have h : binaryChainFst Y Y≫cylinderAntiDiagonal Y+
      cylinderBoundaryInclusion Y≫binaryChainInr Y Y=𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (cylinderSplit Y).split_identity i
  have h₁ : gluingSharedRetract W Y≫gluingBoundaryShared W Y+
      gluingBoundaryProjection W Y≫gluingBoundarySection W Y =
      binaryChainSnd W (binaryChain Y Y)≫binaryChainInr W (binaryChain Y Y) := by
    unfold gluingSharedRetract gluingBoundaryShared gluingBoundaryProjection gluingBoundarySection
    simp only [Category.assoc]
    rw [← comp_add,← Category.assoc (cylinderBoundaryInclusion Y),← Category.assoc (binaryChainFst Y Y),
      ← add_comp,h,Category.id_comp]
  rw [add_assoc,h₁]
  exact binaryChain_total W (binaryChain Y Y)

variable {W Y A : ProjectiveChain (C:=C)} (f : gluingBoundary W Y ⟶ A)

def gluedCofiberRetract (i : ℤ) :
    (homotopyCofiber f).X i ⟶ (homotopyCofiber (gluedBoundaryInclusion f)).X i :=
  let j := i-1
  let hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  fstX f i j hij≫((gluingExternalRetract W Y).f j≫inlX (gluedBoundaryInclusion f) j i hij+
    (gluingSharedRetract W Y).f j≫inlX (gluingArrow f) j i hij≫inrX (gluedBoundaryInclusion f) i)+
    sndX f i≫inrX (gluingArrow f) i≫inrX (gluedBoundaryInclusion f) i

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem gluedCofiberRetract_inl (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    inlX f j i hij≫gluedCofiberRetract f i =
      (gluingExternalRetract W Y).f j≫inlX (gluedBoundaryInclusion f) j i hij+
      (gluingSharedRetract W Y).f j≫inlX (gluingArrow f) j i hij≫inrX (gluedBoundaryInclusion f) i := by
  have hj : j=i-1 := by have h : j+1=i := hij; omega
  subst j
  simp only [gluedCofiberRetract,comp_add,inlX_fstX_assoc,inlX_sndX_assoc,zero_comp,add_zero]

@[reassoc]
theorem gluedCofiberRetract_inr (i : ℤ) :
    inrX f i≫gluedCofiberRetract f i =
      inrX (gluingArrow f) i≫inrX (gluedBoundaryInclusion f) i := by
  simp only [gluedCofiberRetract,comp_add,inrX_fstX_assoc,inrX_sndX_assoc,zero_comp,zero_add]

set_option backward.isDefEq.respectTransparency false in
def gluedCofiberSplitting : DegreewiseSplit (gluedToOldCofiber f) (gluedCofiberProjection f) := by
  let W₀ := gluingBoundaryExternal W Y
  let Y₀ := gluingBoundaryShared W Y
  let rW := gluingExternalRetract W Y
  let rY := gluingSharedRetract W Y
  let q := gluingBoundaryProjection W Y
  let s := gluingBoundarySection W Y
  let r := gluedCofiberRetract f
  let Q := gluedCofiberProjection f
  let u := gluedToOldCofiber f
  let a := gluingArrow f
  let b := gluedBoundaryInclusion f
  have hW₁ (j : ℤ) : W₀.f j≫rW.f j=𝟙 _ := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingExternal_retract W Y)
  have hW₂ (j : ℤ) : W₀.f j≫rY.f j=0 := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingExternal_sharedRetract W Y)
  have hY₁ (j : ℤ) : Y₀.f j≫rW.f j=0 := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingShared_externalRetract W Y)
  have hY₂ (j : ℤ) : Y₀.f j≫rY.f j=𝟙 _ := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingShared_retract W Y)
  have hs₁ (j : ℤ) : s.f j≫rW.f j=0 := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingSection_externalRetract W Y)
  have hs₂ (j : ℤ) : s.f j≫rY.f j=0 := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingSection_sharedRetract W Y)
  have hq₁ (j : ℤ) : W₀.f j≫q.f j=0 := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingBoundaryExternal_projection W Y)
  have hq₂ (j : ℤ) : Y₀.f j≫q.f j=0 := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingBoundaryShared_projection W Y)
  have hq₃ (j : ℤ) : s.f j≫q.f j=𝟙 _ := congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingSection_projection W Y)
  have hsum (j : ℤ) : rW.f j≫W₀.f j+rY.f j≫Y₀.f j+q.f j≫s.f j=𝟙 _ :=
    congrArg (fun m => HomologicalComplex.Hom.f m j) (gluingBoundary_sum W Y)
  have hp (i : ℤ) (hij : (ComplexShape.down ℤ).Rel i (i-1)) :
      inlX f (i-1) i hij≫Q.f i=q.f (i-1) := by
    exact (gluedCofiberProjection_inl f hij).trans (Category.comp_id _)
  refine
    { retract := r
      sectionHom := fun i => s.f (i-1)≫inlX f (i-1) i (by change i-1+1=i; omega)
      inclusion_retract := ?_
      section_projection := ?_
      inclusion_projection := ?_
      section_retract := ?_
      split_identity := ?_ }
  · intro i
    let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X b (i-1) i hij
    · change _≫(u.f i≫r i)=_≫𝟙 _
      rw [gluedToOldCofiber_outerInl_assoc,gluedCofiberRetract_inl,comp_add,
        ← Category.assoc (W₀.f (i-1)),hW₁,Category.id_comp,
        ← Category.assoc (W₀.f (i-1)),hW₂,zero_comp,add_zero]
      exact (Category.comp_id _).symm
    · apply ext_from_X a (i-1) i hij
      · change _≫inrX b i≫u.f i≫r i = _≫inrX b i≫𝟙 _
        rw [gluedToOldCofiber_innerInl_assoc,gluedCofiberRetract_inl,comp_add,
          ← Category.assoc (Y₀.f (i-1)),hY₁,zero_comp,zero_add,
          ← Category.assoc (Y₀.f (i-1)),hY₂,Category.id_comp,Category.comp_id]
      · change _≫inrX b i≫u.f i≫r i = _≫inrX b i≫𝟙 _
        rw [gluedToOldCofiber_innerInr_assoc,gluedCofiberRetract_inr,Category.comp_id]
  · intro i
    rw [Category.assoc,hp,hq₃]
  · intro i
    let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X b (i-1) i hij
    · change _≫(u.f i≫Q.f i)=_≫(0 : _⟶_)
      rw [gluedToOldCofiber_outerInl_assoc,hp,hq₁,comp_zero]
    · apply ext_from_X a (i-1) i hij
      · change _≫inrX b i≫u.f i≫Q.f i = _≫inrX b i≫(0 : _⟶_)
        rw [gluedToOldCofiber_innerInl_assoc,hp,hq₂,comp_zero,comp_zero]
      · change _≫inrX b i≫u.f i≫Q.f i = _≫inrX b i≫(0 : _⟶_)
        rw [gluedToOldCofiber_innerInr_assoc,gluedCofiberProjection_inr,comp_zero,comp_zero]
  · intro i
    rw [Category.assoc,gluedCofiberRetract_inl,comp_add,← Category.assoc (s.f (i-1)),hs₁,zero_comp,zero_add,
      ← Category.assoc (s.f (i-1)),hs₂,zero_comp]
  · intro i
    let hij : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    apply ext_from_X f (i-1) i hij
    · rw [comp_add,gluedCofiberRetract_inl_assoc,add_comp]
      simp only [Category.assoc,gluedToOldCofiber_outerInl,gluedToOldCofiber_innerInl]
      rw [← Category.assoc (inlX f (i-1) i hij) (Q.f i),hp,
        ← Category.assoc (rW.f (i-1)),← Category.assoc (rY.f (i-1)),
        ← Category.assoc (q.f (i-1)),← add_comp,← add_comp,hsum,Category.id_comp]
      exact (Category.comp_id _).symm
    · rw [comp_add,gluedCofiberRetract_inr_assoc,gluedToOldCofiber_innerInr,
        gluedCofiberProjection_inr_assoc,zero_comp,add_zero]
      exact (Category.comp_id _).symm

end Novikov
