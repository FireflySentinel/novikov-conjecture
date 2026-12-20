module

public import NovikovDefinitions.ProjectiveSymmetricL

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov

universe u v w

section AdditiveFunctor

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

instance mapMatAdditive : F.mapMat_.Additive where
  map_add {X Y} f g := by
    apply Mat_.hom_ext
    intro i j
    exact F.map_add

def completedProjectiveFunctor : Karoubi (Mat_ C) ⥤ Karoubi (Mat_ D) :=
  ((functorExtension₂ _ _).obj F.mapMat_)

instance completedProjectiveFunctor_additive : (completedProjectiveFunctor F).Additive where
  map_add {P Q} f g := by
    apply Karoubi.hom_ext
    exact F.mapMat_.map_add

variable (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
  (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))

def projectiveDualMapIso (X : Karoubi (Mat_ C)) :
    (completedProjectiveFunctor F).obj ((d.matrixAdjointData).projectiveDualObj X) ≅ (d'.matrixAdjointData).projectiveDualObj ((completedProjectiveFunctor F).obj X) := by
  apply eqToIso
  refine Karoubi.ext (P := _) (Q := _) rfl ?_
  change F.mapMat_.map (d.matrixAdjoint X.p) ≫ 𝟙 _ = 𝟙 _ ≫ d'.matrixAdjoint (F.mapMat_.map X.p)
  rw [Category.comp_id, Category.id_comp]
  apply Mat_.hom_ext
  intro i j
  exact h (X.p j i)

def mapProjectivePairing {X Y : Karoubi (Mat_ C)} (f : (d.matrixAdjointData).projectiveDualObj X ⟶ Y) :
    (d'.matrixAdjointData).projectiveDualObj ((completedProjectiveFunctor F).obj X) ⟶ (completedProjectiveFunctor F).obj Y :=
  (projectiveDualMapIso F d d' h X).inv ≫ (completedProjectiveFunctor F).map f

def projectiveChainMapFunctor :
    AdditiveAdjoint.ProjectiveChain (C := Mat_ C) ⥤ AdditiveAdjoint.ProjectiveChain (C := Mat_ D) :=
  (completedProjectiveFunctor F).mapHomologicalComplex (ComplexShape.down ℤ)

def projectiveDualChainIso (n : ℤ) (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)) :
    (projectiveChainMapFunctor F).obj ((d.matrixAdjointData).projectiveDualChain n X) ≅
      (d'.matrixAdjointData).projectiveDualChain n ((projectiveChainMapFunctor F).obj X) := by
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
  refine HomologicalComplex.Hom.isoOfComponents (fun i => projectiveDualMapIso F d d' h (X.X (n-i))) ?_
  intro i j _hrel
  symm
  change (completedProjectiveFunctor F).map (AdditiveAdjoint.orientationSign (n-i+1) • (d.matrixAdjointData).projectiveAdjoint (X.d (n-j) (n-i))) ≫
    (projectiveDualMapIso F d d' h (X.X (n-j))).hom =
    (projectiveDualMapIso F d d' h (X.X (n-i))).hom ≫
      (AdditiveAdjoint.orientationSign (n-i+1) • (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map (X.d (n-j) (n-i))))
  rw [(completedProjectiveFunctor F).map_zsmul, zsmul_comp, comp_zsmul, projectiveDualMapIso_natural]

def mapGradedPairing (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)) (r : ℤ) :
    (d.matrixAdjointData).GradedPairing X r →+ (d'.matrixAdjointData).GradedPairing ((projectiveChainMapFunctor F).obj X) r where
  toFun p q := mapProjectivePairing F d d' h (p q)
  map_zero' := by
    funext q
    change (projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map (0 : _ ⟶ X.X q.val.2) = 0
    rw [(completedProjectiveFunctor F).map_zero, comp_zero]
  map_add' p q := by
    funext t
    change (projectiveDualMapIso F d d' h (X.X t.val.1)).inv ≫ (completedProjectiveFunctor F).map (p t + q t) = _ 
    rw [(completedProjectiveFunctor F).map_add, comp_add]
    rfl

def mapSymmetricStructure {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)} {n : ℤ}
    (p : (d.matrixAdjointData).SymmetricStructure X n) :
    (d'.matrixAdjointData).SymmetricStructure ((projectiveChainMapFunctor F).obj X) n := by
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
  exact {
    leading := mapGradedPairing F d d' h X n p.leading
    higher s := mapGradedPairing F d d' h X (n+(s+1 : ℕ)) (p.higher s)
    leadingCycle := by rw [← mapGradedPairing_boundary, p.leadingCycle, map_zero]
    firstBoundary q := by
      change (d'.matrixAdjointData).pairingBoundary ((projectiveChainMapFunctor F).obj X) (n+1)
        (mapGradedPairing F d d' h X (n+1) (p.higher 0)) ⟨q.val, by have _h:=q.property; omega⟩ = _
      rw [← mapGradedPairing_boundary, ← mapGradedPairing_transpose]
      change (projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
        ((d.matrixAdjointData).pairingBoundary X (n+1) (p.higher 0) ⟨q.val, by have _h := q.property; omega⟩) =
        ((projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map (p.leading q)) -
        ((projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map ((d.matrixAdjointData).gradedTranspose X n p.leading q))
      rw [p.firstBoundary, (completedProjectiveFunctor F).map_sub, comp_sub]
    higherBoundary s q := by
      rw [← mapGradedPairing_boundary, ← mapGradedPairing_transpose]
      change (projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
        ((d.matrixAdjointData).pairingBoundary X (n+(s+2 : ℕ)) (p.higher (s+1)) ⟨q.val, by have _h := q.property; omega⟩) =
        ((projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map (p.higher s q)) +
        AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
          ((projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map
            ((d.matrixAdjointData).gradedTranspose X (n+(s+1 : ℕ)) (p.higher s) q))
      rw [p.higherBoundary, (completedProjectiveFunctor F).map_add, (completedProjectiveFunctor F).map_zsmul, comp_add, comp_zsmul] }

def mapSymmetricPoincareComplex {n : ℤ} (p : (d.matrixAdjointData).SymmetricPoincareComplex n) :
    (d'.matrixAdjointData).SymmetricPoincareComplex n := by
  have mapBoundedProjectiveChain {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
      (hX : AdditiveAdjoint.boundedProjectiveChain X) :
      AdditiveAdjoint.boundedProjectiveChain ((projectiveChainMapFunctor F).obj X) := by
    obtain ⟨a,b,hX⟩ := hX
    refine ⟨a,b,fun i hi => ?_⟩
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 ((completedProjectiveFunctor F).obj (X.X i)) = 0
    rw [← (completedProjectiveFunctor F).map_id, (IsZero.iff_id_eq_zero _).mp (hX i hi), (completedProjectiveFunctor F).map_zero]
  let e₀ : HomotopyEquiv ((d.matrixAdjointData).projectiveDualChain n p.chain) p.chain :=
    { hom := p.structureData.chainMap (d.matrixAdjointData)
      inv := p.homotopyInverse
      homotopyHomInvId := p.formInv
      homotopyInvHomId := p.invForm }
  let e := (HomotopyEquiv.ofIso (projectiveDualChainIso F d d' h n p.chain).symm).trans
    ((completedProjectiveFunctor F).mapHomotopyEquiv e₀)
  let s := mapSymmetricStructure F d d' h p.structureData
  have he : e.hom = s.chainMap (d'.matrixAdjointData) := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  exact {
    chain := (projectiveChainMapFunctor F).obj p.chain
    bounded := mapBoundedProjectiveChain p.bounded
    structureData := s
    homotopyInverse := e.inv
    formInv := by rw [← he]; exact e.homotopyHomInvId
    invForm := by rw [← he]; exact e.homotopyInvHomId }

end AdditiveFunctor

end Novikov
