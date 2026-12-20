module

public import NovikovDefinitions.SymmetricExtension

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

universe u v w

section AdditiveFunctor

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

variable (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
  (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))

def mapRelativeSymmetricStructure {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
    {f : X ⟶ Y} {n : ℤ} (p : d.matrixAdjointData.RelativeSymmetricStructure f n) :
    d'.matrixAdjointData.RelativeSymmetricStructure ((projectiveChainMapFunctor F).map f) n := by
  have matrixAdjoint_map {X Y : Mat_ C} (f : X ⟶ Y) :
      F.mapMat_.map (d.matrixAdjoint f) = d'.matrixAdjoint (F.mapMat_.map f) := by
    apply Mat_.hom_ext
    intro i j
    exact h (f j i)

  have projectiveDualObj_map (P : Karoubi (Mat_ C)) :
      ((functorExtension₂ _ _).obj F.mapMat_).obj (d.matrixAdjointData.projectiveDualObj P) =
        d'.matrixAdjointData.projectiveDualObj (((functorExtension₂ _ _).obj F.mapMat_).obj P) := by
    refine Karoubi.ext (P := _) (Q := _) rfl ?_
    change F.mapMat_.map (d.matrixAdjoint P.p) ≫ 𝟙 _ = 𝟙 _ ≫ d'.matrixAdjoint (F.mapMat_.map P.p)
    rw [Category.comp_id, Category.id_comp, matrixAdjoint_map]

  have projectiveDualMapIso_hom_f (X : Karoubi (Mat_ C)) :
      (projectiveDualMapIso F d d' h X).hom.f = ((completedProjectiveFunctor F).obj ((d.matrixAdjointData).projectiveDualObj X)).p := by
    change (eqToHom (projectiveDualObj_map X)).f = _
    rw [Karoubi.eqToHom_f]
    change F.mapMat_.map (d.matrixAdjoint X.p) ≫
      eqToHom (rfl : F.mapMat_.obj X.X = F.mapMat_.obj X.X) = F.mapMat_.map (d.matrixAdjoint X.p)
    rw [eqToHom_refl, Category.comp_id]

  have projectiveDualMapIso_inv_f (X : Karoubi (Mat_ C)) :
      (projectiveDualMapIso F d d' h X).inv.f = ((completedProjectiveFunctor F).obj ((d.matrixAdjointData).projectiveDualObj X)).p := by
    change (eqToHom (projectiveDualObj_map X).symm).f = _
    rw [Karoubi.eqToHom_f]
    change d'.matrixAdjoint (F.mapMat_.map X.p) ≫
      eqToHom (rfl : F.mapMat_.obj X.X = F.mapMat_.obj X.X) = F.mapMat_.map (d.matrixAdjoint X.p)
    rw [eqToHom_refl, Category.comp_id]
    exact (matrixAdjoint_map X.p).symm

  have projectiveDualMapIso_natural {X Y : Karoubi (Mat_ C)} (f : X ⟶ Y) :
      (completedProjectiveFunctor F).map ((d.matrixAdjointData).projectiveAdjoint f) ≫ (projectiveDualMapIso F d d' h X).hom =
        (projectiveDualMapIso F d d' h Y).hom ≫ (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f) := by
    apply Karoubi.hom_ext
    rw [Karoubi.comp_f, Karoubi.comp_f, projectiveDualMapIso_hom_f, projectiveDualMapIso_hom_f]
    change F.mapMat_.map (d.matrixAdjoint f.f) ≫ F.mapMat_.map (d.matrixAdjoint X.p) =
      F.mapMat_.map (d.matrixAdjoint Y.p) ≫ d'.matrixAdjoint (F.mapMat_.map f.f)
    rw [matrixAdjoint_map f.f, matrixAdjoint_map X.p, matrixAdjoint_map Y.p]
    let g := (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f)
    exact (Karoubi.comp_p g).trans (Karoubi.p_comp g).symm

  have mapProjectivePairing_f {X Y : Karoubi (Mat_ C)} (f : (d.matrixAdjointData).projectiveDualObj X ⟶ Y) :
      (mapProjectivePairing F d d' h f).f = F.mapMat_.map f.f := by
    change ((projectiveDualMapIso F d d' h X).inv ≫ (completedProjectiveFunctor F).map f).f = _
    rw [Karoubi.comp_f, projectiveDualMapIso_inv_f]
    exact Karoubi.p_comp ((completedProjectiveFunctor F).map f)

  have mapProjectivePairing_transpose {X Y : Karoubi (Mat_ C)}
      (f : (d.matrixAdjointData).projectiveDualObj X ⟶ Y) :
      mapProjectivePairing F d d' h ((d.matrixAdjointData).pairingTranspose f) =
        (d'.matrixAdjointData).pairingTranspose (mapProjectivePairing F d d' h f) := by
    apply Karoubi.hom_ext
    rw [mapProjectivePairing_f]
    change F.mapMat_.map (d.matrixAdjoint f.f) =
      d'.matrixAdjoint (mapProjectivePairing F d d' h f).f
    rw [mapProjectivePairing_f]
    exact matrixAdjoint_map f.f

  have mapGradedPairing_transpose (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C))
      (r : ℤ) (p : (d.matrixAdjointData).GradedPairing X r) :
      mapGradedPairing F d d' h X r ((d.matrixAdjointData).gradedTranspose X r p) =
        (d'.matrixAdjointData).gradedTranspose ((projectiveChainMapFunctor F).obj X) r (mapGradedPairing F d d' h X r p) := by
    funext q
    let t : AdditiveAdjoint.GradingIndex r := ⟨(q.val.2,q.val.1), by have he := q.property; dsimp at he ⊢; omega⟩
    change mapProjectivePairing F d d' h
      (AdditiveAdjoint.orientationSign (q.val.1*q.val.2) • (d.matrixAdjointData).pairingTranspose (p t)) =
        AdditiveAdjoint.orientationSign (q.val.1*q.val.2) •
          (d'.matrixAdjointData).pairingTranspose (mapProjectivePairing F d d' h (p t))
    rw [← mapProjectivePairing_transpose]
    change (projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫
      (completedProjectiveFunctor F).map (_ • (d.matrixAdjointData).pairingTranspose (p t)) =
        _ • ((projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map ((d.matrixAdjointData).pairingTranspose (p t)))
    rw [(completedProjectiveFunctor F).map_zsmul, comp_zsmul]

  have projectiveDualMapIso_natural_inv {X Y : Karoubi (Mat_ C)} (f : X ⟶ Y) :
      (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f) ≫ (projectiveDualMapIso F d d' h X).inv =
        (projectiveDualMapIso F d d' h Y).inv ≫ (completedProjectiveFunctor F).map ((d.matrixAdjointData).projectiveAdjoint f) := by
    rw [← cancel_mono (projectiveDualMapIso F d d' h X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [projectiveDualMapIso_natural]
    simp only [Iso.inv_hom_id_assoc]

  have mapGradedPairing_boundary (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C))
      (r : ℤ) (p : (d.matrixAdjointData).GradedPairing X r) :
      mapGradedPairing F d d' h X (r-1) ((d.matrixAdjointData).pairingBoundary X r p) =
        (d'.matrixAdjointData).pairingBoundary ((projectiveChainMapFunctor F).obj X) r (mapGradedPairing F d d' h X r p) := by
    funext q
    obtain ⟨⟨i,j⟩,hij⟩ := q
    dsimp at hij
    let a : AdditiveAdjoint.GradingIndex r := ⟨(i+1,j), by dsimp; omega⟩
    let b : AdditiveAdjoint.GradingIndex r := ⟨(i,j+1), by dsimp; omega⟩
    change (projectiveDualMapIso F d d' h (X.X i)).inv ≫ (completedProjectiveFunctor F).map
      ((d.matrixAdjointData).projectiveAdjoint (X.d (i+1) i) ≫ p a +
        AdditiveAdjoint.orientationSign i • (p b ≫ X.d (j+1) j)) =
      (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map (X.d (i+1) i)) ≫
        ((projectiveDualMapIso F d d' h (X.X (i+1))).inv ≫ (completedProjectiveFunctor F).map (p a)) +
        AdditiveAdjoint.orientationSign i •
          (((projectiveDualMapIso F d d' h (X.X i)).inv ≫ (completedProjectiveFunctor F).map (p b)) ≫ (completedProjectiveFunctor F).map (X.d (j+1) j))
    rw [(completedProjectiveFunctor F).map_add, (completedProjectiveFunctor F).map_comp, (completedProjectiveFunctor F).map_zsmul, (completedProjectiveFunctor F).map_comp, comp_add, comp_zsmul]
    rw [← Category.assoc ((d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map (X.d (i+1) i))),
      projectiveDualMapIso_natural_inv]
    simp only [Category.assoc]

  have mapGradedPairing_push {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
      (f : X ⟶ Y) (r : ℤ) (p : d.matrixAdjointData.GradedPairing X r) :
      mapGradedPairing F d d' h Y r (d.matrixAdjointData.pushPairing f r p) =
        d'.matrixAdjointData.pushPairing ((projectiveChainMapFunctor F).map f) r
          (mapGradedPairing F d d' h X r p) := by
    funext q
    change (projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫
      (completedProjectiveFunctor F).map (d.matrixAdjointData.projectiveAdjoint (f.f q.val.1) ≫
        p q ≫ f.f q.val.2) =
      d'.matrixAdjointData.projectiveAdjoint ((completedProjectiveFunctor F).map (f.f q.val.1)) ≫
        ((projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map (p q)) ≫
          (completedProjectiveFunctor F).map (f.f q.val.2)
    rw [(completedProjectiveFunctor F).map_comp, (completedProjectiveFunctor F).map_comp]
    rw [← Category.assoc, ← projectiveDualMapIso_natural_inv]
    simp only [Category.assoc]
  exact {
    boundaryStructure := mapSymmetricStructure F d d' h p.boundaryStructure
    leading := mapGradedPairing F d d' h Y n p.leading
    higher s := mapGradedPairing F d d' h Y (n+(s+1 : ℕ)) (p.higher s)
    leadingBoundary := by
      rw [← mapGradedPairing_boundary, p.leadingBoundary, mapGradedPairing_push]
      rfl
    firstBoundary q := by
      change d'.matrixAdjointData.pairingBoundary ((projectiveChainMapFunctor F).obj Y) (n+1)
        (mapGradedPairing F d d' h Y (n+1) (p.higher 0)) ⟨q.val, by have _h:=q.property; omega⟩ =
        d'.matrixAdjointData.pushPairing ((projectiveChainMapFunctor F).map f) ((n-1)+1)
          (mapGradedPairing F d d' h X ((n-1)+1) (p.boundaryStructure.higher 0))
            ⟨q.val,by have _h:=q.property; omega⟩ +
        -(mapGradedPairing F d d' h Y n p.leading q -
          d'.matrixAdjointData.gradedTranspose ((projectiveChainMapFunctor F).obj Y) n
            (mapGradedPairing F d d' h Y n p.leading) q)
      rw [← mapGradedPairing_boundary, ← mapGradedPairing_push, ← mapGradedPairing_transpose]
      change (projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
        (d.matrixAdjointData.pairingBoundary Y (n+1) (p.higher 0) ⟨q.val, by have _h:=q.property; omega⟩) =
        ((projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
          (d.matrixAdjointData.pushPairing f ((n-1)+1) (p.boundaryStructure.higher 0)
            ⟨q.val,by have _h:=q.property; omega⟩)) +
        -(((projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map (p.leading q)) -
          ((projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
            (d.matrixAdjointData.gradedTranspose Y n p.leading q)))
      rw [p.firstBoundary, (completedProjectiveFunctor F).map_add, (completedProjectiveFunctor F).map_neg,
        (completedProjectiveFunctor F).map_sub, comp_add, comp_neg, comp_sub]
    higherBoundary s q := by
      change d'.matrixAdjointData.pairingBoundary ((projectiveChainMapFunctor F).obj Y) (n+(s+2 : ℕ))
        (mapGradedPairing F d d' h Y (n+(s+2 : ℕ)) (p.higher (s+1))) ⟨q.val,by have _h:=q.property; omega⟩ =
        d'.matrixAdjointData.pushPairing ((projectiveChainMapFunctor F).map f) ((n-1)+(s+2 : ℕ))
          (mapGradedPairing F d d' h X ((n-1)+(s+2 : ℕ)) (p.boundaryStructure.higher (s+1)))
            ⟨q.val,by have _h:=q.property; omega⟩ +
        -(mapGradedPairing F d d' h Y (n+(s+1 : ℕ)) (p.higher s) q +
          AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
            d'.matrixAdjointData.gradedTranspose ((projectiveChainMapFunctor F).obj Y) (n+(s+1 : ℕ))
              (mapGradedPairing F d d' h Y (n+(s+1 : ℕ)) (p.higher s)) q)
      rw [← mapGradedPairing_boundary, ← mapGradedPairing_push, ← mapGradedPairing_transpose]
      change (projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
        (d.matrixAdjointData.pairingBoundary Y (n+(s+2 : ℕ)) (p.higher (s+1)) ⟨q.val,by have _h:=q.property; omega⟩) =
        ((projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
          (d.matrixAdjointData.pushPairing f ((n-1)+(s+2 : ℕ)) (p.boundaryStructure.higher (s+1))
            ⟨q.val,by have _h:=q.property; omega⟩)) +
        -(((projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map (p.higher s q)) +
          AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
            ((projectiveDualMapIso F d d' h (Y.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
              (d.matrixAdjointData.gradedTranspose Y (n+(s+1 : ℕ)) (p.higher s) q)))
      rw [p.higherBoundary, (completedProjectiveFunctor F).map_add, (completedProjectiveFunctor F).map_neg,
        (completedProjectiveFunctor F).map_add, (completedProjectiveFunctor F).map_zsmul, comp_add, comp_neg,
        comp_add, comp_zsmul] }

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def projectiveConeMapIso {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
    (f : X ⟶ Y) :
    (projectiveChainMapFunctor F).obj (HomologicalComplex.homotopyCofiber f) ≅
      HomologicalComplex.homotopyCofiber ((projectiveChainMapFunctor F).map f) :=
  HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso f (completedProjectiveFunctor F)

def mapSymmetricPoincarePair {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincarePair n) :
    d'.matrixAdjointData.SymmetricPoincarePair n := by
  have matrixAdjoint_map {X Y : Mat_ C} (f : X ⟶ Y) :
      F.mapMat_.map (d.matrixAdjoint f) = d'.matrixAdjoint (F.mapMat_.map f) := by
    apply Mat_.hom_ext
    intro i j
    exact h (f j i)

  have projectiveDualObj_map (P : Karoubi (Mat_ C)) :
      ((functorExtension₂ _ _).obj F.mapMat_).obj (d.matrixAdjointData.projectiveDualObj P) =
        d'.matrixAdjointData.projectiveDualObj (((functorExtension₂ _ _).obj F.mapMat_).obj P) := by
    refine Karoubi.ext (P := _) (Q := _) rfl ?_
    change F.mapMat_.map (d.matrixAdjoint P.p) ≫ 𝟙 _ = 𝟙 _ ≫ d'.matrixAdjoint (F.mapMat_.map P.p)
    rw [Category.comp_id, Category.id_comp, matrixAdjoint_map]

  have projectiveDualMapIso_hom_f (X : Karoubi (Mat_ C)) :
      (projectiveDualMapIso F d d' h X).hom.f = ((completedProjectiveFunctor F).obj ((d.matrixAdjointData).projectiveDualObj X)).p := by
    change (eqToHom (projectiveDualObj_map X)).f = _
    rw [Karoubi.eqToHom_f]
    change F.mapMat_.map (d.matrixAdjoint X.p) ≫
      eqToHom (rfl : F.mapMat_.obj X.X = F.mapMat_.obj X.X) = F.mapMat_.map (d.matrixAdjoint X.p)
    rw [eqToHom_refl, Category.comp_id]

  have projectiveDualMapIso_natural {X Y : Karoubi (Mat_ C)} (f : X ⟶ Y) :
      (completedProjectiveFunctor F).map ((d.matrixAdjointData).projectiveAdjoint f) ≫ (projectiveDualMapIso F d d' h X).hom =
        (projectiveDualMapIso F d d' h Y).hom ≫ (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f) := by
    apply Karoubi.hom_ext
    rw [Karoubi.comp_f, Karoubi.comp_f, projectiveDualMapIso_hom_f, projectiveDualMapIso_hom_f]
    change F.mapMat_.map (d.matrixAdjoint f.f) ≫ F.mapMat_.map (d.matrixAdjoint X.p) =
      F.mapMat_.map (d.matrixAdjoint Y.p) ≫ d'.matrixAdjoint (F.mapMat_.map f.f)
    rw [matrixAdjoint_map f.f, matrixAdjoint_map X.p, matrixAdjoint_map Y.p]
    let g := (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f)
    exact (Karoubi.comp_p g).trans (Karoubi.p_comp g).symm

  have mapBoundedProjectiveChain {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
      (hX : AdditiveAdjoint.boundedProjectiveChain X) :
      AdditiveAdjoint.boundedProjectiveChain ((projectiveChainMapFunctor F).obj X) := by
    obtain ⟨a,b,hX⟩ := hX
    refine ⟨a,b,fun i hi => ?_⟩
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 ((completedProjectiveFunctor F).obj (X.X i)) = 0
    rw [← (completedProjectiveFunctor F).map_id, (IsZero.iff_id_eq_zero _).mp (hX i hi), (completedProjectiveFunctor F).map_zero]

  have projectiveDualMapIso_natural_inv {X Y : Karoubi (Mat_ C)} (f : X ⟶ Y) :
      (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f) ≫ (projectiveDualMapIso F d d' h X).inv =
        (projectiveDualMapIso F d d' h Y).inv ≫ (completedProjectiveFunctor F).map ((d.matrixAdjointData).projectiveAdjoint f) := by
    rw [← cancel_mono (projectiveDualMapIso F d d' h X).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [projectiveDualMapIso_natural]
    simp only [Iso.inv_hom_id_assoc]

  have projectiveConeMapIso_inl {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
      (f : X ⟶ Y) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
      (completedProjectiveFunctor F).map (HomologicalComplex.homotopyCofiber.inlX f i j hij) ≫
        (projectiveConeMapIso F f).hom.f j =
        HomologicalComplex.homotopyCofiber.inlX ((projectiveChainMapFunctor F).map f) i j hij := by
    change (completedProjectiveFunctor F).map (HomologicalComplex.homotopyCofiber.inlX f i j hij) ≫
      (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso f (completedProjectiveFunctor F) j).hom = _
    rw [← HomologicalComplex.homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv_assoc,
      Iso.inv_hom_id, Category.comp_id]
    rfl

  have projectiveConeMapIso_inr {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
      (f : X ⟶ Y) (i : ℤ) :
      (completedProjectiveFunctor F).map (HomologicalComplex.homotopyCofiber.inrX f i) ≫
        (projectiveConeMapIso F f).hom.f i =
        HomologicalComplex.homotopyCofiber.inrX ((projectiveChainMapFunctor F).map f) i :=
    HomologicalComplex.homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom f (completedProjectiveFunctor F) i

  have mapRelativeComponent {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
      {f : X ⟶ Y} {n : ℤ} (p : d.matrixAdjointData.RelativeSymmetricStructure f n) (i : ℤ) :
      (projectiveDualMapIso F d d' h (Y.X (n-i))).inv ≫
        (completedProjectiveFunctor F).map (p.relativeComponent (d.matrixAdjointData) i) ≫
          (projectiveConeMapIso F f).hom.f i =
        (mapRelativeSymmetricStructure F d d' h p).relativeComponent (d'.matrixAdjointData) i := by
    let a : AdditiveAdjoint.GradingIndex (n-1) := ⟨(n-i,i-1),by dsimp; omega⟩
    let b : AdditiveAdjoint.GradingIndex n := ⟨(n-i,i),by dsimp; omega⟩
    have hi : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
    change (projectiveDualMapIso F d d' h (Y.X (n-i))).inv ≫ (completedProjectiveFunctor F).map
      ((AdditiveAdjoint.orientationSign (n-i+1) • (d.matrixAdjointData.projectiveAdjoint (f.f (n-i)) ≫
        p.boundaryStructure.leading a)) ≫ HomologicalComplex.homotopyCofiber.inlX f (i-1) i hi +
        p.leading b ≫ HomologicalComplex.homotopyCofiber.inrX f i) ≫ (projectiveConeMapIso F f).hom.f i =
      (AdditiveAdjoint.orientationSign (n-i+1) •
        (d'.matrixAdjointData.projectiveAdjoint ((completedProjectiveFunctor F).map (f.f (n-i))) ≫
          ((projectiveDualMapIso F d d' h (X.X (n-i))).inv ≫
            (completedProjectiveFunctor F).map (p.boundaryStructure.leading a)))) ≫
          HomologicalComplex.homotopyCofiber.inlX ((projectiveChainMapFunctor F).map f) (i-1) i hi +
      ((projectiveDualMapIso F d d' h (Y.X (n-i))).inv ≫ (completedProjectiveFunctor F).map (p.leading b)) ≫
        HomologicalComplex.homotopyCofiber.inrX ((projectiveChainMapFunctor F).map f) i
    rw [(completedProjectiveFunctor F).map_add, (completedProjectiveFunctor F).map_comp,
      (completedProjectiveFunctor F).map_comp, (completedProjectiveFunctor F).map_zsmul,
      (completedProjectiveFunctor F).map_comp]
    erw [add_comp, comp_add, zsmul_comp, zsmul_comp, comp_zsmul]
    repeat erw [Category.assoc]
    erw [projectiveConeMapIso_inl, projectiveConeMapIso_inr]
    erw [zsmul_comp]
    rw [← Category.assoc (projectiveDualMapIso F d d' h (Y.X (n-i))).inv,
      ← projectiveDualMapIso_natural_inv]
    repeat erw [Category.assoc]
  let b := mapSymmetricPoincareComplex F d d' h (p.boundary (d.matrixAdjointData))
  let e₀ : HomotopyEquiv (d.matrixAdjointData.projectiveDualChain n p.chain)
      (HomologicalComplex.homotopyCofiber p.inclusion) :=
    { hom := p.relativeForm
      inv := p.relativeInverse
      homotopyHomInvId := p.relativeFormInv
      homotopyInvHomId := p.relativeInvForm }
  let e₁ := (HomotopyEquiv.ofIso (projectiveDualChainIso F d d' h n p.chain).symm).trans
    ((completedProjectiveFunctor F).mapHomotopyEquiv e₀)
  let e := e₁.trans (HomotopyEquiv.ofIso (projectiveConeMapIso F p.inclusion))
  let s := mapRelativeSymmetricStructure F d d' h p.relativeStructure
  exact {
    boundaryChain := b.chain
    chain := (projectiveChainMapFunctor F).obj p.chain
    boundaryBounded := b.bounded
    bounded := mapBoundedProjectiveChain p.bounded
    inclusion := (projectiveChainMapFunctor F).map p.inclusion
    relativeStructure := s
    boundaryInverse := b.homotopyInverse
    boundaryFormInv := b.formInv
    boundaryInvForm := b.invForm
    relativeForm := e.hom
    relativeFormula := by
      intro i
      change ((projectiveDualMapIso F d d' h (p.chain.X (n-i))).inv ≫
        (completedProjectiveFunctor F).map (p.relativeForm.f i)) ≫ (projectiveConeMapIso F p.inclusion).hom.f i =
          s.relativeComponent (d'.matrixAdjointData) i
      erw [Category.assoc, p.relativeFormula]
      exact mapRelativeComponent p.relativeStructure i
    relativeInverse := e.inv
    relativeFormInv := e.homotopyHomInvId
    relativeInvForm := e.homotopyInvHomId }

def mapProjectivePairingHom (X Y : Karoubi (Mat_ C)) :
    (d.matrixAdjointData.projectiveDualObj X ⟶ Y) →+
      (d'.matrixAdjointData.projectiveDualObj ((completedProjectiveFunctor F).obj X) ⟶
        (completedProjectiveFunctor F).obj Y) where
  toFun := mapProjectivePairing F d d' h
  map_zero' := by unfold mapProjectivePairing; rw [(completedProjectiveFunctor F).map_zero, comp_zero]
  map_add' p q := by unfold mapProjectivePairing; rw [(completedProjectiveFunctor F).map_add, comp_add]

end AdditiveFunctor

end Novikov
