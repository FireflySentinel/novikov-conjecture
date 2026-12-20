module

public import Novikov.InducedSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov.ProjectiveLFunctor

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]

structure DualityCompatibility (F : Karoubi C ⥤ Karoubi D)
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D) where
  dualIso (X : Karoubi C) : F.obj (d.projectiveDualObj X) ≅ d'.projectiveDualObj (F.obj X)
  dual_natural {X Y : Karoubi C} (f : X ⟶ Y) :
    F.map (d.projectiveAdjoint f) ≫ (dualIso X).hom =
      (dualIso Y).hom ≫ d'.projectiveAdjoint (F.map f)
  pairing_transpose {X Y : Karoubi C} (f : d.projectiveDualObj X ⟶ Y) :
    (dualIso Y).inv ≫ F.map (d.pairingTranspose f) =
      d'.pairingTranspose ((dualIso X).inv ≫ F.map f)

variable {F : Karoubi C ⥤ Karoubi D} [F.Additive] {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D}
    (H : DualityCompatibility F d d')

def mapProjectivePairing {X Y : Karoubi C} (f : d.projectiveDualObj X ⟶ Y) :
    d'.projectiveDualObj (F.obj X) ⟶ F.obj Y := (H.dualIso X).inv ≫ F.map f

omit [F.Additive] in
theorem mapProjectivePairing_transpose {X Y : Karoubi C} (f : d.projectiveDualObj X ⟶ Y) :
    mapProjectivePairing H (d.pairingTranspose f) = d'.pairingTranspose (mapProjectivePairing H f) :=
  H.pairing_transpose f

variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]

def projectiveChainMapFunctor (F : Karoubi C ⥤ Karoubi D) [F.Additive] :
    AdditiveAdjoint.ProjectiveChain (C := C) ⥤ AdditiveAdjoint.ProjectiveChain (C := D) :=
  F.mapHomologicalComplex (ComplexShape.down ℤ)

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapBoundedProjectiveChain (F : Karoubi C ⥤ Karoubi D) [F.Additive] {X : AdditiveAdjoint.ProjectiveChain (C := C)}
    (hX : AdditiveAdjoint.boundedProjectiveChain X) :
    AdditiveAdjoint.boundedProjectiveChain ((projectiveChainMapFunctor F).obj X) := by
  obtain ⟨a,b,hX⟩ := hX
  refine ⟨a,b,fun i hi => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (F.obj (X.X i)) = 0
  rw [← F.map_id, (IsZero.iff_id_eq_zero _).mp (hX i hi), F.map_zero]

def projectiveDualChainIso (n : ℤ) (X : AdditiveAdjoint.ProjectiveChain (C := C)) :
    (projectiveChainMapFunctor F).obj (d.projectiveDualChain n X) ≅
      d'.projectiveDualChain n ((projectiveChainMapFunctor F).obj X) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun i => H.dualIso (X.X (n-i))) ?_
  intro i j _hrel
  symm
  change F.map (AdditiveAdjoint.orientationSign (n-i+1) • d.projectiveAdjoint (X.d (n-j) (n-i))) ≫
    (H.dualIso (X.X (n-j))).hom =
    (H.dualIso (X.X (n-i))).hom ≫
      (AdditiveAdjoint.orientationSign (n-i+1) • d'.projectiveAdjoint (F.map (X.d (n-j) (n-i))))
  rw [F.map_zsmul, zsmul_comp, comp_zsmul, H.dual_natural]

def mapGradedPairing (X : AdditiveAdjoint.ProjectiveChain (C := C)) (r : ℤ) :
    d.GradedPairing X r →+ d'.GradedPairing ((projectiveChainMapFunctor F).obj X) r where
  toFun p q := mapProjectivePairing H (p q)
  map_zero' := by
    funext q
    change (H.dualIso (X.X q.val.1)).inv ≫ F.map (0 : _ ⟶ X.X q.val.2) = 0
    rw [F.map_zero, comp_zero]
  map_add' p q := by
    funext t
    change (H.dualIso (X.X t.val.1)).inv ≫ F.map (p t + q t) = _ 
    rw [F.map_add, comp_add]
    rfl

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapGradedPairing_transpose (X : AdditiveAdjoint.ProjectiveChain (C := C))
    (r : ℤ) (p : d.GradedPairing X r) :
    mapGradedPairing H X r (d.gradedTranspose X r p) =
      d'.gradedTranspose ((projectiveChainMapFunctor F).obj X) r (mapGradedPairing H X r p) := by
  funext q
  let t : AdditiveAdjoint.GradingIndex r := ⟨(q.val.2,q.val.1), by have he := q.property; dsimp at he ⊢; omega⟩
  change mapProjectivePairing H
    (AdditiveAdjoint.orientationSign (q.val.1*q.val.2) • d.pairingTranspose (p t)) =
      AdditiveAdjoint.orientationSign (q.val.1*q.val.2) •
        d'.pairingTranspose (mapProjectivePairing H (p t))
  rw [← mapProjectivePairing_transpose H]
  change (H.dualIso (X.X q.val.1)).inv ≫
    F.map (_ • d.pairingTranspose (p t)) =
      _ • ((H.dualIso (X.X q.val.1)).inv ≫ F.map (d.pairingTranspose (p t)))
  rw [F.map_zsmul, comp_zsmul]

omit [F.Additive] [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem projectiveDualMapIso_natural_inv {X Y : Karoubi C} (f : X ⟶ Y) :
    d'.projectiveAdjoint (F.map f) ≫ (H.dualIso X).inv =
      (H.dualIso Y).inv ≫ F.map (d.projectiveAdjoint f) := by
  rw [← cancel_mono (H.dualIso X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [H.dual_natural]
  simp only [Iso.inv_hom_id_assoc]

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapGradedPairing_boundary (X : AdditiveAdjoint.ProjectiveChain (C := C))
    (r : ℤ) (p : d.GradedPairing X r) :
    mapGradedPairing H X (r-1) (d.pairingBoundary X r p) =
      d'.pairingBoundary ((projectiveChainMapFunctor F).obj X) r (mapGradedPairing H X r p) := by
  funext q
  obtain ⟨⟨i,j⟩,hij⟩ := q
  dsimp at hij
  let a : AdditiveAdjoint.GradingIndex r := ⟨(i+1,j), by dsimp; omega⟩
  let b : AdditiveAdjoint.GradingIndex r := ⟨(i,j+1), by dsimp; omega⟩
  change (H.dualIso (X.X i)).inv ≫ F.map
    (d.projectiveAdjoint (X.d (i+1) i) ≫ p a +
      AdditiveAdjoint.orientationSign i • (p b ≫ X.d (j+1) j)) =
    d'.projectiveAdjoint (F.map (X.d (i+1) i)) ≫
      ((H.dualIso (X.X (i+1))).inv ≫ F.map (p a)) +
      AdditiveAdjoint.orientationSign i •
        (((H.dualIso (X.X i)).inv ≫ F.map (p b)) ≫ F.map (X.d (j+1) j))
  rw [F.map_add, F.map_comp, F.map_zsmul, F.map_comp, comp_add, comp_zsmul]
  rw [← Category.assoc (d'.projectiveAdjoint (F.map (X.d (i+1) i))),
    projectiveDualMapIso_natural_inv H]
  simp only [Category.assoc]

def mapSymmetricStructure {X : AdditiveAdjoint.ProjectiveChain (C := C)} {n : ℤ}
    (p : d.SymmetricStructure X n) :
    d'.SymmetricStructure ((projectiveChainMapFunctor F).obj X) n where
  leading := mapGradedPairing H X n p.leading
  higher s := mapGradedPairing H X (n+(s+1 : ℕ)) (p.higher s)
  leadingCycle := by rw [← mapGradedPairing_boundary, p.leadingCycle, map_zero]
  firstBoundary q := by
    change d'.pairingBoundary ((projectiveChainMapFunctor F).obj X) (n+1)
      (mapGradedPairing H X (n+1) (p.higher 0)) ⟨q.val, by have _h:=q.property; omega⟩ = _
    rw [← mapGradedPairing_boundary, ← mapGradedPairing_transpose]
    change (H.dualIso (X.X q.val.1)).inv ≫ F.map
      (d.pairingBoundary X (n+1) (p.higher 0) ⟨q.val, by have _h := q.property; omega⟩) =
      ((H.dualIso (X.X q.val.1)).inv ≫ F.map (p.leading q)) -
      ((H.dualIso (X.X q.val.1)).inv ≫ F.map (d.gradedTranspose X n p.leading q))
    rw [p.firstBoundary, F.map_sub, comp_sub]
  higherBoundary s q := by
    rw [← mapGradedPairing_boundary, ← mapGradedPairing_transpose]
    change (H.dualIso (X.X q.val.1)).inv ≫ F.map
      (d.pairingBoundary X (n+(s+2 : ℕ)) (p.higher (s+1)) ⟨q.val, by have _h := q.property; omega⟩) =
      ((H.dualIso (X.X q.val.1)).inv ≫ F.map (p.higher s q)) +
      AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
        ((H.dualIso (X.X q.val.1)).inv ≫ F.map
          (d.gradedTranspose X (n+(s+1 : ℕ)) (p.higher s) q))
    rw [p.higherBoundary, F.map_add, F.map_zsmul, comp_add, comp_zsmul]

def mapSymmetricPoincareComplex {n : ℤ} (p : d.SymmetricPoincareComplex n) :
    d'.SymmetricPoincareComplex n := by
  let e₀ : HomotopyEquiv (d.projectiveDualChain n p.chain) p.chain :=
    { hom := p.structureData.chainMap d
      inv := p.homotopyInverse
      homotopyHomInvId := p.formInv
      homotopyInvHomId := p.invForm }
  let e := (HomotopyEquiv.ofIso (projectiveDualChainIso H n p.chain).symm).trans
    (F.mapHomotopyEquiv e₀)
  let s := mapSymmetricStructure H p.structureData
  have he : e.hom = s.chainMap d' := by
    apply HomologicalComplex.Hom.ext
    funext i
    rfl
  exact {
    chain := (projectiveChainMapFunctor F).obj p.chain
    bounded := mapBoundedProjectiveChain F p.bounded
    structureData := s
    homotopyInverse := e.inv
    formInv := by rw [← he]; exact e.homotopyHomInvId
    invForm := by rw [← he]; exact e.homotopyInvHomId }

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapGradedPairing_push {X Y : AdditiveAdjoint.ProjectiveChain (C := C)}
    (f : X ⟶ Y) (r : ℤ) (p : d.GradedPairing X r) :
    mapGradedPairing H Y r (d.pushPairing f r p) =
      d'.pushPairing ((projectiveChainMapFunctor F).map f) r
        (mapGradedPairing H X r p) := by
  funext q
  change (H.dualIso (Y.X q.val.1)).inv ≫
    F.map (d.projectiveAdjoint (f.f q.val.1) ≫
      p q ≫ f.f q.val.2) =
    d'.projectiveAdjoint (F.map (f.f q.val.1)) ≫
      ((H.dualIso (X.X q.val.1)).inv ≫ F.map (p q)) ≫
        F.map (f.f q.val.2)
  rw [F.map_comp, F.map_comp]
  rw [← Category.assoc, ← projectiveDualMapIso_natural_inv H]
  simp only [Category.assoc]

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapSymmetricStructure_push {X Y : AdditiveAdjoint.ProjectiveChain (C := C)}
    (f : X ⟶ Y) {n : ℤ} (p : d.SymmetricStructure X n) :
    mapSymmetricStructure H (d.pushSymmetricStructure f p) =
      d'.pushSymmetricStructure ((projectiveChainMapFunctor F).map f)
        (mapSymmetricStructure H p) := by
  apply symmetricStructure_eq
  · exact mapGradedPairing_push H f n p.leading
  · funext s
    exact mapGradedPairing_push H f _ (p.higher s)

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapSymmetricStructure_add {X : AdditiveAdjoint.ProjectiveChain (C := C)}
    {n : ℤ} (p q : d.SymmetricStructure X n) :
    mapSymmetricStructure H (d.addSymmetricStructures p q) =
      d'.addSymmetricStructures (mapSymmetricStructure H p)
        (mapSymmetricStructure H q) := by
  apply symmetricStructure_eq
  · exact map_add (mapGradedPairing H X n) p.leading q.leading
  · funext s
    exact map_add (mapGradedPairing H X _) (p.higher s) (q.higher s)

def mapRelativeSymmetricStructure {X Y : AdditiveAdjoint.ProjectiveChain (C := C)}
    {f : X ⟶ Y} {n : ℤ} (p : d.RelativeSymmetricStructure f n) :
    d'.RelativeSymmetricStructure ((projectiveChainMapFunctor F).map f) n where
  boundaryStructure := mapSymmetricStructure H p.boundaryStructure
  leading := mapGradedPairing H Y n p.leading
  higher s := mapGradedPairing H Y (n+(s+1 : ℕ)) (p.higher s)
  leadingBoundary := by
    rw [← mapGradedPairing_boundary, p.leadingBoundary, mapGradedPairing_push]
    rfl
  firstBoundary q := by
    change d'.pairingBoundary ((projectiveChainMapFunctor F).obj Y) (n+1)
      (mapGradedPairing H Y (n+1) (p.higher 0)) ⟨q.val, by have _h:=q.property; omega⟩ =
      d'.pushPairing ((projectiveChainMapFunctor F).map f) ((n-1)+1)
        (mapGradedPairing H X ((n-1)+1) (p.boundaryStructure.higher 0))
          ⟨q.val,by have _h:=q.property; omega⟩ +
      -(mapGradedPairing H Y n p.leading q -
        d'.gradedTranspose ((projectiveChainMapFunctor F).obj Y) n
          (mapGradedPairing H Y n p.leading) q)
    rw [← mapGradedPairing_boundary, ← mapGradedPairing_push, ← mapGradedPairing_transpose]
    change (H.dualIso (Y.X q.val.1)).inv ≫ F.map
      (d.pairingBoundary Y (n+1) (p.higher 0) ⟨q.val, by have _h:=q.property; omega⟩) =
      ((H.dualIso (Y.X q.val.1)).inv ≫ F.map
        (d.pushPairing f ((n-1)+1) (p.boundaryStructure.higher 0)
          ⟨q.val,by have _h:=q.property; omega⟩)) +
      -(((H.dualIso (Y.X q.val.1)).inv ≫ F.map (p.leading q)) -
        ((H.dualIso (Y.X q.val.1)).inv ≫ F.map
          (d.gradedTranspose Y n p.leading q)))
    rw [p.firstBoundary, F.map_add, F.map_neg,
      F.map_sub, comp_add, comp_neg, comp_sub]
  higherBoundary s q := by
    change d'.pairingBoundary ((projectiveChainMapFunctor F).obj Y) (n+(s+2 : ℕ))
      (mapGradedPairing H Y (n+(s+2 : ℕ)) (p.higher (s+1))) ⟨q.val,by have _h:=q.property; omega⟩ =
      d'.pushPairing ((projectiveChainMapFunctor F).map f) ((n-1)+(s+2 : ℕ))
        (mapGradedPairing H X ((n-1)+(s+2 : ℕ)) (p.boundaryStructure.higher (s+1)))
          ⟨q.val,by have _h:=q.property; omega⟩ +
      -(mapGradedPairing H Y (n+(s+1 : ℕ)) (p.higher s) q +
        AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
          d'.gradedTranspose ((projectiveChainMapFunctor F).obj Y) (n+(s+1 : ℕ))
            (mapGradedPairing H Y (n+(s+1 : ℕ)) (p.higher s)) q)
    rw [← mapGradedPairing_boundary, ← mapGradedPairing_push, ← mapGradedPairing_transpose]
    change (H.dualIso (Y.X q.val.1)).inv ≫ F.map
      (d.pairingBoundary Y (n+(s+2 : ℕ)) (p.higher (s+1)) ⟨q.val,by have _h:=q.property; omega⟩) =
      ((H.dualIso (Y.X q.val.1)).inv ≫ F.map
        (d.pushPairing f ((n-1)+(s+2 : ℕ)) (p.boundaryStructure.higher (s+1))
          ⟨q.val,by have _h:=q.property; omega⟩)) +
      -(((H.dualIso (Y.X q.val.1)).inv ≫ F.map (p.higher s q)) +
        AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
          ((H.dualIso (Y.X q.val.1)).inv ≫ F.map
            (d.gradedTranspose Y (n+(s+1 : ℕ)) (p.higher s) q)))
    rw [p.higherBoundary, F.map_add, F.map_neg,
      F.map_add, F.map_zsmul, comp_add, comp_neg,
      comp_add, comp_zsmul]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def projectiveConeMapIso (F : Karoubi C ⥤ Karoubi D) [F.Additive] {X Y : AdditiveAdjoint.ProjectiveChain (C := C)}
    (f : X ⟶ Y) :
    (projectiveChainMapFunctor F).obj (HomologicalComplex.homotopyCofiber f) ≅
      HomologicalComplex.homotopyCofiber ((projectiveChainMapFunctor F).map f) :=
  HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso f F

theorem projectiveConeMapIso_inl (F : Karoubi C ⥤ Karoubi D) [F.Additive] {X Y : AdditiveAdjoint.ProjectiveChain (C := C)}
    (f : X ⟶ Y) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    F.map (HomologicalComplex.homotopyCofiber.inlX f i j hij) ≫
      (projectiveConeMapIso F f).hom.f j =
      HomologicalComplex.homotopyCofiber.inlX ((projectiveChainMapFunctor F).map f) i j hij := by
  change F.map (HomologicalComplex.homotopyCofiber.inlX f i j hij) ≫
    (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso f F j).hom = _
  rw [← HomologicalComplex.homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

theorem projectiveConeMapIso_inr (F : Karoubi C ⥤ Karoubi D) [F.Additive] {X Y : AdditiveAdjoint.ProjectiveChain (C := C)}
    (f : X ⟶ Y) (i : ℤ) :
    F.map (HomologicalComplex.homotopyCofiber.inrX f i) ≫
      (projectiveConeMapIso F f).hom.f i =
      HomologicalComplex.homotopyCofiber.inrX ((projectiveChainMapFunctor F).map f) i :=
  HomologicalComplex.homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom f F i

set_option backward.isDefEq.respectTransparency false in
theorem mapRelativeComponent {X Y : AdditiveAdjoint.ProjectiveChain (C := C)}
    {f : X ⟶ Y} {n : ℤ} (p : d.RelativeSymmetricStructure f n) (i : ℤ) :
    (H.dualIso (Y.X (n-i))).inv ≫
      F.map (p.relativeComponent d i) ≫
        (projectiveConeMapIso F f).hom.f i =
      (mapRelativeSymmetricStructure H p).relativeComponent d' i := by
  let a : AdditiveAdjoint.GradingIndex (n-1) := ⟨(n-i,i-1),by dsimp; omega⟩
  let b : AdditiveAdjoint.GradingIndex n := ⟨(n-i,i),by dsimp; omega⟩
  have hi : (ComplexShape.down ℤ).Rel i (i-1) := by change i-1+1=i; omega
  change (H.dualIso (Y.X (n-i))).inv ≫ F.map
    ((AdditiveAdjoint.orientationSign (n-i+1) • (d.projectiveAdjoint (f.f (n-i)) ≫
      p.boundaryStructure.leading a)) ≫ HomologicalComplex.homotopyCofiber.inlX f (i-1) i hi +
      p.leading b ≫ HomologicalComplex.homotopyCofiber.inrX f i) ≫ (projectiveConeMapIso F f).hom.f i =
    (AdditiveAdjoint.orientationSign (n-i+1) •
      (d'.projectiveAdjoint (F.map (f.f (n-i))) ≫
        ((H.dualIso (X.X (n-i))).inv ≫
          F.map (p.boundaryStructure.leading a)))) ≫
        HomologicalComplex.homotopyCofiber.inlX ((projectiveChainMapFunctor F).map f) (i-1) i hi +
    ((H.dualIso (Y.X (n-i))).inv ≫ F.map (p.leading b)) ≫
      HomologicalComplex.homotopyCofiber.inrX ((projectiveChainMapFunctor F).map f) i
  rw [F.map_add, F.map_comp,
    F.map_comp, F.map_zsmul,
    F.map_comp]
  simp only [Category.assoc, comp_add, add_comp, zsmul_comp, comp_zsmul, projectiveConeMapIso_inl, projectiveConeMapIso_inr]
  rw [← Category.assoc (H.dualIso (Y.X (n-i))).inv,
    ← projectiveDualMapIso_natural_inv H]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
def mapSymmetricPoincarePair {n : ℤ} (p : d.SymmetricPoincarePair n) :
    d'.SymmetricPoincarePair n := by
  let b := mapSymmetricPoincareComplex H (p.boundary d)
  let e₀ : HomotopyEquiv (d.projectiveDualChain n p.chain)
      (HomologicalComplex.homotopyCofiber p.inclusion) :=
    { hom := p.relativeForm
      inv := p.relativeInverse
      homotopyHomInvId := p.relativeFormInv
      homotopyInvHomId := p.relativeInvForm }
  let e₁ := (HomotopyEquiv.ofIso (projectiveDualChainIso H n p.chain).symm).trans
    (F.mapHomotopyEquiv e₀)
  let e := e₁.trans (HomotopyEquiv.ofIso (projectiveConeMapIso F p.inclusion))
  let s := mapRelativeSymmetricStructure H p.relativeStructure
  exact {
    boundaryChain := b.chain
    chain := (projectiveChainMapFunctor F).obj p.chain
    boundaryBounded := b.bounded
    bounded := mapBoundedProjectiveChain F p.bounded
    inclusion := (projectiveChainMapFunctor F).map p.inclusion
    relativeStructure := s
    boundaryInverse := b.homotopyInverse
    boundaryFormInv := b.formInv
    boundaryInvForm := b.invForm
    relativeForm := e.hom
    relativeFormula := by
      intro i
      change ((H.dualIso (p.chain.X (n-i))).inv ≫
        F.map (p.relativeForm.f i)) ≫ (projectiveConeMapIso F p.inclusion).hom.f i =
          s.relativeComponent d' i
      rw [Category.assoc, p.relativeFormula]
      exact mapRelativeComponent H p.relativeStructure i
    relativeInverse := e.inv
    relativeFormInv := e.homotopyHomInvId
    relativeInvForm := e.homotopyInvHomId }

theorem mapSymmetricPoincarePair_boundary {n : ℤ} (p : d.SymmetricPoincarePair n) :
    (mapSymmetricPoincarePair H p).boundary d' =
      mapSymmetricPoincareComplex H (p.boundary d) := rfl

def mapProjectivePairingHom (X Y : Karoubi C) :
    (d.projectiveDualObj X ⟶ Y) →+
      (d'.projectiveDualObj (F.obj X) ⟶
        F.obj Y) where
  toFun := mapProjectivePairing H
  map_zero' := by unfold mapProjectivePairing; rw [F.map_zero, comp_zero]
  map_add' p q := by unfold mapProjectivePairing; rw [F.map_add, comp_add]

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapStructureHomotopic {X : AdditiveAdjoint.ProjectiveChain (C := C)} {n : ℤ}
    {p q : d.SymmetricStructure X n} (hp : d.structureHomotopic p q) :
    d'.structureHomotopic (mapSymmetricStructure H p)
      (mapSymmetricStructure H q) := by
  obtain ⟨l,w,hl,h₀,h₁⟩ := hp
  refine ⟨mapGradedPairing H X (n+1) l, fun s => mapGradedPairing H X (n+(s+2 : ℕ)) (w s),
    ?_, ?_, ?_⟩
  · intro t
    rw [← mapGradedPairing_boundary]
    let m := mapProjectivePairingHom H (X.X t.val.1) (X.X t.val.2)
    change m (d.pairingBoundary X (n+1) l ⟨t.val,by have _h:=t.property; omega⟩) =
      m (q.leading t) - m (p.leading t)
    rw [hl, map_sub]
  · intro t
    change d'.pairingBoundary ((projectiveChainMapFunctor F).obj X) (n+2)
      (mapGradedPairing H X (n+2) (w 0)) ⟨t.val,by have _h:=t.property; omega⟩ =
      mapGradedPairing H X (n+1) (q.higher 0) t -
      mapGradedPairing H X (n+1) (p.higher 0) t -
      (mapGradedPairing H X (n+1) l t -
        d'.gradedTranspose ((projectiveChainMapFunctor F).obj X) (n+1)
          (mapGradedPairing H X (n+1) l) t)
    rw [← mapGradedPairing_boundary, ← mapGradedPairing_transpose]
    let m := mapProjectivePairingHom H (X.X t.val.1) (X.X t.val.2)
    change m (d.pairingBoundary X (n+2) (w 0) ⟨t.val,by have _h:=t.property; omega⟩) =
      m (q.higher 0 t) - m (p.higher 0 t) -
        (m (l t) - m (d.gradedTranspose X (n+1) l t))
    rw [h₀, map_sub, map_sub, map_sub]
  · intro s t
    change d'.pairingBoundary ((projectiveChainMapFunctor F).obj X) (n+(s+3 : ℕ))
      (mapGradedPairing H X (n+(s+3 : ℕ)) (w (s+1))) ⟨t.val,by have _h:=t.property; omega⟩ =
      mapGradedPairing H X (n+(s+2 : ℕ)) (q.higher (s+1)) t -
      mapGradedPairing H X (n+(s+2 : ℕ)) (p.higher (s+1)) t -
      (mapGradedPairing H X (n+(s+2 : ℕ)) (w s) t +
        AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
          d'.gradedTranspose ((projectiveChainMapFunctor F).obj X) (n+(s+2 : ℕ))
            (mapGradedPairing H X (n+(s+2 : ℕ)) (w s)) t)
    rw [← mapGradedPairing_boundary, ← mapGradedPairing_transpose]
    let m := mapProjectivePairingHom H (X.X t.val.1) (X.X t.val.2)
    change m (d.pairingBoundary X (n+(s+3 : ℕ)) (w (s+1))
      ⟨t.val,by have _h:=t.property; omega⟩) =
      m (q.higher (s+1) t) - m (p.higher (s+1) t) -
        (m (w s t) + AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
          m (d.gradedTranspose X (n+(s+2 : ℕ)) (w s) t))
    rw [h₁, map_sub, map_sub, map_add, map_zsmul]

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapPoincareEquivalent {n : ℤ} {p q : d.SymmetricPoincareComplex n}
    (he : p.equivalent d q) :
    (mapSymmetricPoincareComplex H p).equivalent d'
      (mapSymmetricPoincareComplex H q) := by
  obtain ⟨e,he⟩ := he
  refine ⟨F.mapHomotopyEquiv e, ?_⟩
  change d'.structureHomotopic
    (d'.pushSymmetricStructure ((projectiveChainMapFunctor F).map e.hom)
      (mapSymmetricStructure H p.structureData)) (mapSymmetricStructure H q.structureData)
  rw [← mapSymmetricStructure_push]
  exact mapStructureHomotopic H he

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapPoincareSum {n : ℤ} {p q r : d.SymmetricPoincareComplex n}
    (hs : p.orthogonalSum d q r) :
    (mapSymmetricPoincareComplex H p).orthogonalSum d'
      (mapSymmetricPoincareComplex H q) (mapSymmetricPoincareComplex H r) := by
  obtain ⟨i,j,π,ρ,hi,hj,hiρ,hjπ,hpr,hs⟩ := hs
  let K := projectiveChainMapFunctor F
  have : K.Additive := inferInstanceAs ((F.mapHomologicalComplex (ComplexShape.down ℤ)).Additive)
  refine ⟨K.map i,K.map j,K.map π,K.map ρ,?_,?_,?_,?_,?_,?_⟩
  · change K.map i ≫ K.map π = 𝟙 (K.obj p.chain)
    rw [← K.map_comp, hi, K.map_id]
  · change K.map j ≫ K.map ρ = 𝟙 (K.obj q.chain)
    rw [← K.map_comp, hj, K.map_id]
  · change K.map i ≫ K.map ρ = (0 : K.obj p.chain ⟶ K.obj q.chain)
    rw [← K.map_comp, hiρ, K.map_zero]
  · change K.map j ≫ K.map π = (0 : K.obj q.chain ⟶ K.obj p.chain)
    rw [← K.map_comp, hjπ, K.map_zero]
  · change K.map π ≫ K.map i + K.map ρ ≫ K.map j = 𝟙 (K.obj r.chain)
    rw [← K.map_comp, ← K.map_comp, ← K.map_add, hpr, K.map_id]
  · change d'.structureHomotopic
      (d'.addSymmetricStructures
        (d'.pushSymmetricStructure (K.map i) (mapSymmetricStructure H p.structureData))
        (d'.pushSymmetricStructure (K.map j) (mapSymmetricStructure H q.structureData)))
      (mapSymmetricStructure H r.structureData)
    rw [← mapSymmetricStructure_push, ← mapSymmetricStructure_push, ← mapSymmetricStructure_add]
    exact mapStructureHomotopic H hs

theorem mapNullCobordant {n : ℤ} {p : d.SymmetricPoincareComplex (n-1)}
    (hp : d.nullCobordant p) :
    d'.nullCobordant (mapSymmetricPoincareComplex H p) := by
  obtain ⟨q,hq⟩ := hp
  refine ⟨mapSymmetricPoincarePair H q, ?_⟩
  rw [mapSymmetricPoincarePair_boundary, hq]

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapPoincareCast {n m : ℤ} (e : n = m) (p : d.SymmetricPoincareComplex n) :
    cast (congrArg (d'.SymmetricPoincareComplex) e)
      (mapSymmetricPoincareComplex H p) =
    mapSymmetricPoincareComplex H (cast (congrArg (d.SymmetricPoincareComplex) e) p) := by
  subst e
  rfl

def projectiveSymmetricLMap (n : ℤ) :
    d.ProjectiveSymmetricL n →+ d'.ProjectiveSymmetricL n :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun p =>
    d'.symmetricLClass (mapSymmetricPoincareComplex H p)) (by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      cases hx with
      | equivalence p q e =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _ = 0
        simp only [map_sub, FreeAbelianGroup.lift_apply_of]
        rw [d'.symmetricLClass_equivalent _ _ (mapPoincareEquivalent H e), sub_self]
      | sum p q r e =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _ = 0
        simp only [map_sub, FreeAbelianGroup.lift_apply_of]
        rw [d'.symmetricLClass_sum _ _ _ (mapPoincareSum H e)]
        abel
      | boundary p hp =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _ = 0
        simp only [FreeAbelianGroup.lift_apply_of]
        unfold AdditiveAdjoint.symmetricLClass
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        apply AddSubgroup.subset_closure
        apply AdditiveAdjoint.SymmetricLRelation.boundary
        rw [mapPoincareCast H (show n=n+1-1 by omega) p]
        exact mapNullCobordant H hp)

@[simp] theorem projectiveSymmetricLMap_class {n : ℤ} (p : d.SymmetricPoincareComplex n) :
    projectiveSymmetricLMap H n (d.symmetricLClass p) =
      d'.symmetricLClass (mapSymmetricPoincareComplex H p) := by
  change (FreeAbelianGroup.lift (fun p => d'.symmetricLClass
    (mapSymmetricPoincareComplex H p))) (FreeAbelianGroup.of p) = _
  exact FreeAbelianGroup.lift_apply_of _ _



section Composition

variable {E : Type*} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {G : Karoubi D ⥤ Karoubi E} [G.Additive] {d'' : AdditiveAdjoint E}
    (K : DualityCompatibility G d' d'')

def DualityCompatibility.comp : DualityCompatibility (F⋙G) d d'' where
  dualIso X := (G.mapIso (H.dualIso X)).trans (K.dualIso (F.obj X))
  dual_natural f := by
    change G.map (F.map (d.projectiveAdjoint f)) ≫
      (G.map (H.dualIso _).hom ≫ (K.dualIso _).hom) =
      (G.map (H.dualIso _).hom ≫ (K.dualIso _).hom) ≫ d''.projectiveAdjoint (G.map (F.map f))
    rw [← Category.assoc,← G.map_comp,H.dual_natural,G.map_comp,Category.assoc,K.dual_natural]
    simp only [Category.assoc]
  pairing_transpose f := by
    change ((K.dualIso _).inv ≫ G.map (H.dualIso _).inv) ≫ G.map (F.map (d.pairingTranspose f)) =
      d''.pairingTranspose (((K.dualIso _).inv ≫ G.map (H.dualIso _).inv) ≫ G.map (F.map f))
    simp only [Category.assoc, ← G.map_comp, H.pairing_transpose]
    exact K.pairing_transpose _

omit [F.Additive] [HasFiniteBiproducts C] [HasFiniteBiproducts D] [HasFiniteBiproducts E] [G.Additive] in
theorem mapProjectivePairing_comp {X Y : Karoubi C} (p : d.projectiveDualObj X ⟶ Y) :
    mapProjectivePairing (H.comp K) p=mapProjectivePairing K (mapProjectivePairing H p) := by
  change ((K.dualIso _).inv ≫ G.map (H.dualIso _).inv) ≫ G.map (F.map p)=
    (K.dualIso _).inv ≫ G.map ((H.dualIso _).inv ≫ F.map p)
  rw [G.map_comp,Category.assoc]

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] [HasFiniteBiproducts E] in
theorem mapSymmetricStructure_comp {X : AdditiveAdjoint.ProjectiveChain (C:=C)} {n : ℤ}
    (p : d.SymmetricStructure X n) :
    mapSymmetricStructure (H.comp K) p=mapSymmetricStructure K (mapSymmetricStructure H p) := by
  apply symmetricStructure_eq
  · funext q
    exact mapProjectivePairing_comp H K (p.leading q)
  · funext s q
    exact mapProjectivePairing_comp H K (p.higher s q)

theorem projectiveSymmetricLMap_comp (n : ℤ) :
    projectiveSymmetricLMap (H.comp K) n=
      (projectiveSymmetricLMap K n).comp (projectiveSymmetricLMap H n) := by
  apply d.symmetricLClass_hom_ext
  intro p
  rw [projectiveSymmetricLMap_class,AddMonoidHom.comp_apply,projectiveSymmetricLMap_class,projectiveSymmetricLMap_class]
  apply d''.symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.refl _,?_⟩
  change d''.structureHomotopic (d''.pushSymmetricStructure (𝟙 _)
    (mapSymmetricStructure (H.comp K) p.structureData)) (mapSymmetricStructure K (mapSymmetricStructure H p.structureData))
  rw [pushSymmetricStructure_id,mapSymmetricStructure_comp]
  exact d''.structureHomotopic_refl _

end Composition

def DualityCompatibility.identity (d : AdditiveAdjoint C) : DualityCompatibility (𝟭 (Karoubi C)) d d where
  dualIso _ := Iso.refl _
  dual_natural _ := by simp
  pairing_transpose _ := by simp

omit [HasFiniteBiproducts C] in
theorem mapSymmetricStructure_identity {X : AdditiveAdjoint.ProjectiveChain (C:=C)} {n : ℤ}
    (p : d.SymmetricStructure X n) : mapSymmetricStructure (DualityCompatibility.identity d) p=p := by
  apply symmetricStructure_eq
  · funext q
    change 𝟙 _ ≫ p.leading q=p.leading q
    rw [Category.id_comp]
  · funext s q
    change 𝟙 _ ≫ p.higher s q=p.higher s q
    rw [Category.id_comp]

theorem projectiveSymmetricLMap_identity (d : AdditiveAdjoint C) (n : ℤ) :
    projectiveSymmetricLMap (DualityCompatibility.identity d) n=AddMonoidHom.id (d.ProjectiveSymmetricL n) := by
  apply d.symmetricLClass_hom_ext
  intro p
  rw [projectiveSymmetricLMap_class,AddMonoidHom.id_apply]
  apply d.symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.refl _,?_⟩
  change d.structureHomotopic
    (d.pushSymmetricStructure (𝟙 _) (mapSymmetricStructure (DualityCompatibility.identity d) p.structureData))
    p.structureData
  rw [pushSymmetricStructure_id,mapSymmetricStructure_identity]
  exact d.structureHomotopic_refl _

section NaturalIso

variable {G : Karoubi C ⥤ Karoubi D} [G.Additive] (K : DualityCompatibility G d d')
    (e : F ≅ G)
    (he : ∀ {P Q : Karoubi C} (p : d.projectiveDualObj P ⟶ Q),
      d'.projectiveAdjoint (e.hom.app P) ≫ mapProjectivePairing H p ≫ e.hom.app Q=
        mapProjectivePairing K p)

def projectiveChainNatIso : projectiveChainMapFunctor F ≅ projectiveChainMapFunctor G :=
  NatIso.mapHomologicalComplex e (ComplexShape.down ℤ)

include he in
omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapGradedPairing_natIso {X : AdditiveAdjoint.ProjectiveChain (C:=C)} {r : ℤ}
    (p : d.GradedPairing X r) :
    d'.pushPairing ((projectiveChainNatIso e).hom.app X) r (mapGradedPairing H X r p)=
      mapGradedPairing K X r p := by
  funext q
  exact he (p q)

include he in
omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapSymmetricStructure_natIso {X : AdditiveAdjoint.ProjectiveChain (C:=C)} {r : ℤ}
    (p : d.SymmetricStructure X r) :
    d'.pushSymmetricStructure ((projectiveChainNatIso e).hom.app X)
      (mapSymmetricStructure H p)=mapSymmetricStructure K p := by
  apply symmetricStructure_eq
  · exact mapGradedPairing_natIso H K e he p.leading
  · funext s
    exact mapGradedPairing_natIso H K e he (p.higher s)

include he in
theorem projectiveSymmetricLMap_unitaryNatIso (r : ℤ) :
    projectiveSymmetricLMap H r=projectiveSymmetricLMap K r := by
  apply d.symmetricLClass_hom_ext
  intro p
  rw [projectiveSymmetricLMap_class,projectiveSymmetricLMap_class]
  apply d'.symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.ofIso ((projectiveChainNatIso e).app p.chain),?_⟩
  change d'.structureHomotopic (d'.pushSymmetricStructure ((projectiveChainNatIso e).hom.app p.chain)
    (mapSymmetricStructure H p.structureData)) (mapSymmetricStructure K p.structureData)
  rw [mapSymmetricStructure_natIso H K e he]
  exact d'.structureHomotopic_refl _

end NaturalIso

end Novikov.ProjectiveLFunctor
