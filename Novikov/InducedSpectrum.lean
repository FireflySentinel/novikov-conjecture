module

public import NovikovDefinitions.ProjectiveLMap

public import Novikov.ProjectiveLSpectrum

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

theorem projectiveDualMapIso_hom_f (X : Karoubi (Mat_ C)) :
    (projectiveDualMapIso F d d' h X).hom.f = ((completedProjectiveFunctor F).obj ((d.matrixAdjointData).projectiveDualObj X)).p := by
  change (eqToHom (projectiveDualObj_map F d d' h X)).f = _
  rw [Karoubi.eqToHom_f]
  change F.mapMat_.map (d.matrixAdjoint X.p) ≫
    eqToHom (rfl : F.mapMat_.obj X.X = F.mapMat_.obj X.X) = F.mapMat_.map (d.matrixAdjoint X.p)
  rw [eqToHom_refl, Category.comp_id]

theorem projectiveDualMapIso_inv_f (X : Karoubi (Mat_ C)) :
    (projectiveDualMapIso F d d' h X).inv.f = ((completedProjectiveFunctor F).obj ((d.matrixAdjointData).projectiveDualObj X)).p := by
  change (eqToHom (projectiveDualObj_map F d d' h X).symm).f = _
  rw [Karoubi.eqToHom_f]
  change d'.matrixAdjoint (F.mapMat_.map X.p) ≫
    eqToHom (rfl : F.mapMat_.obj X.X = F.mapMat_.obj X.X) = F.mapMat_.map (d.matrixAdjoint X.p)
  rw [eqToHom_refl, Category.comp_id]
  exact (matrixAdjoint_map F d d' h X.p).symm

theorem projectiveDualMapIso_natural {X Y : Karoubi (Mat_ C)} (f : X ⟶ Y) :
    (completedProjectiveFunctor F).map ((d.matrixAdjointData).projectiveAdjoint f) ≫ (projectiveDualMapIso F d d' h X).hom =
      (projectiveDualMapIso F d d' h Y).hom ≫ (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f) := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f, Karoubi.comp_f, projectiveDualMapIso_hom_f, projectiveDualMapIso_hom_f]
  change F.mapMat_.map (d.matrixAdjoint f.f) ≫ F.mapMat_.map (d.matrixAdjoint X.p) =
    F.mapMat_.map (d.matrixAdjoint Y.p) ≫ d'.matrixAdjoint (F.mapMat_.map f.f)
  rw [matrixAdjoint_map F d d' h f.f, matrixAdjoint_map F d d' h X.p, matrixAdjoint_map F d d' h Y.p]
  let g := (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f)
  exact (Karoubi.comp_p g).trans (Karoubi.p_comp g).symm

theorem mapProjectivePairing_f {X Y : Karoubi (Mat_ C)} (f : (d.matrixAdjointData).projectiveDualObj X ⟶ Y) :
    (mapProjectivePairing F d d' h f).f = F.mapMat_.map f.f := by
  change ((projectiveDualMapIso F d d' h X).inv ≫ (completedProjectiveFunctor F).map f).f = _
  rw [Karoubi.comp_f, projectiveDualMapIso_inv_f]
  exact Karoubi.p_comp ((completedProjectiveFunctor F).map f)

theorem mapProjectivePairing_transpose {X Y : Karoubi (Mat_ C)}
    (f : (d.matrixAdjointData).projectiveDualObj X ⟶ Y) :
    mapProjectivePairing F d d' h ((d.matrixAdjointData).pairingTranspose f) =
      (d'.matrixAdjointData).pairingTranspose (mapProjectivePairing F d d' h f) := by
  apply Karoubi.hom_ext
  rw [mapProjectivePairing_f]
  change F.mapMat_.map (d.matrixAdjoint f.f) =
    d'.matrixAdjoint (mapProjectivePairing F d d' h f).f
  rw [mapProjectivePairing_f]
  exact matrixAdjoint_map F d d' h f.f

theorem mapBoundedProjectiveChain {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
    (hX : AdditiveAdjoint.boundedProjectiveChain X) :
    AdditiveAdjoint.boundedProjectiveChain ((projectiveChainMapFunctor F).obj X) := by
  obtain ⟨a,b,hX⟩ := hX
  refine ⟨a,b,fun i hi => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 ((completedProjectiveFunctor F).obj (X.X i)) = 0
  rw [← (completedProjectiveFunctor F).map_id, (IsZero.iff_id_eq_zero _).mp (hX i hi), (completedProjectiveFunctor F).map_zero]

theorem mapGradedPairing_transpose (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C))
    (r : ℤ) (p : (d.matrixAdjointData).GradedPairing X r) :
    mapGradedPairing F d d' h X r ((d.matrixAdjointData).gradedTranspose X r p) =
      (d'.matrixAdjointData).gradedTranspose ((projectiveChainMapFunctor F).obj X) r (mapGradedPairing F d d' h X r p) := by
  funext q
  let t : AdditiveAdjoint.GradingIndex r := ⟨(q.val.2,q.val.1), by have he := q.property; dsimp at he ⊢; omega⟩
  change mapProjectivePairing F d d' h
    (AdditiveAdjoint.orientationSign (q.val.1*q.val.2) • (d.matrixAdjointData).pairingTranspose (p t)) =
      AdditiveAdjoint.orientationSign (q.val.1*q.val.2) •
        (d'.matrixAdjointData).pairingTranspose (mapProjectivePairing F d d' h (p t))
  rw [← mapProjectivePairing_transpose F d d' h]
  change (projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫
    (completedProjectiveFunctor F).map (_ • (d.matrixAdjointData).pairingTranspose (p t)) =
      _ • ((projectiveDualMapIso F d d' h (X.X q.val.1)).inv ≫ (completedProjectiveFunctor F).map ((d.matrixAdjointData).pairingTranspose (p t)))
  rw [(completedProjectiveFunctor F).map_zsmul, comp_zsmul]

theorem projectiveDualMapIso_natural_inv {X Y : Karoubi (Mat_ C)} (f : X ⟶ Y) :
    (d'.matrixAdjointData).projectiveAdjoint ((completedProjectiveFunctor F).map f) ≫ (projectiveDualMapIso F d d' h X).inv =
      (projectiveDualMapIso F d d' h Y).inv ≫ (completedProjectiveFunctor F).map ((d.matrixAdjointData).projectiveAdjoint f) := by
  rw [← cancel_mono (projectiveDualMapIso F d d' h X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [projectiveDualMapIso_natural F d d' h]
  simp only [Iso.inv_hom_id_assoc]

theorem mapGradedPairing_boundary (X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C))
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
    projectiveDualMapIso_natural_inv F d d' h]
  simp only [Category.assoc]

theorem mapGradedPairing_push {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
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
  rw [← Category.assoc, ← projectiveDualMapIso_natural_inv F d d' h]
  simp only [Category.assoc]

theorem symmetricStructure_eq {K : Type*} [Category.{v} K] [Preadditive K]
    {e : AdditiveAdjoint K} {X : AdditiveAdjoint.ProjectiveChain (C := K)} {n : ℤ}
    {p q : e.SymmetricStructure X n} (h₀ : p.leading = q.leading)
    (h₁ : p.higher = q.higher) : p = q := by
  cases p
  cases q
  dsimp at h₀ h₁
  subst_vars
  rfl

theorem mapSymmetricStructure_push {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
    (f : X ⟶ Y) {n : ℤ} (p : d.matrixAdjointData.SymmetricStructure X n) :
    mapSymmetricStructure F d d' h (d.matrixAdjointData.pushSymmetricStructure f p) =
      d'.matrixAdjointData.pushSymmetricStructure ((projectiveChainMapFunctor F).map f)
        (mapSymmetricStructure F d d' h p) := by
  apply symmetricStructure_eq
  · exact mapGradedPairing_push F d d' h f n p.leading
  · funext s
    exact mapGradedPairing_push F d d' h f _ (p.higher s)

theorem mapSymmetricStructure_add {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
    {n : ℤ} (p q : d.matrixAdjointData.SymmetricStructure X n) :
    mapSymmetricStructure F d d' h (d.matrixAdjointData.addSymmetricStructures p q) =
      d'.matrixAdjointData.addSymmetricStructures (mapSymmetricStructure F d d' h p)
        (mapSymmetricStructure F d d' h q) := by
  apply symmetricStructure_eq
  · exact map_add (mapGradedPairing F d d' h X n) p.leading q.leading
  · funext s
    exact map_add (mapGradedPairing F d d' h X _) (p.higher s) (q.higher s)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem projectiveConeMapIso_inl {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
    (f : X ⟶ Y) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel j i) :
    (completedProjectiveFunctor F).map (HomologicalComplex.homotopyCofiber.inlX f i j hij) ≫
      (projectiveConeMapIso F f).hom.f j =
      HomologicalComplex.homotopyCofiber.inlX ((projectiveChainMapFunctor F).map f) i j hij := by
  change (completedProjectiveFunctor F).map (HomologicalComplex.homotopyCofiber.inlX f i j hij) ≫
    (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso f (completedProjectiveFunctor F) j).hom = _
  rw [← HomologicalComplex.homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv_assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

theorem projectiveConeMapIso_inr {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
    (f : X ⟶ Y) (i : ℤ) :
    (completedProjectiveFunctor F).map (HomologicalComplex.homotopyCofiber.inrX f i) ≫
      (projectiveConeMapIso F f).hom.f i =
      HomologicalComplex.homotopyCofiber.inrX ((projectiveChainMapFunctor F).map f) i :=
  HomologicalComplex.homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom f (completedProjectiveFunctor F) i

set_option backward.isDefEq.respectTransparency false in
theorem mapRelativeComponent {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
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
  simp only [Category.assoc, comp_add, add_comp, zsmul_comp, comp_zsmul, projectiveConeMapIso_inl, projectiveConeMapIso_inr]
  rw [← Category.assoc (projectiveDualMapIso F d d' h (Y.X (n-i))).inv,
    ← projectiveDualMapIso_natural_inv F d d' h]
  simp only [Category.assoc]

theorem mapSymmetricPoincarePair_boundary {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincarePair n) :
    (mapSymmetricPoincarePair F d d' h p).boundary (d'.matrixAdjointData) =
      mapSymmetricPoincareComplex F d d' h (p.boundary (d.matrixAdjointData)) := rfl

theorem mapStructureHomotopic {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)} {n : ℤ}
    {p q : d.matrixAdjointData.SymmetricStructure X n} (hp : d.matrixAdjointData.structureHomotopic p q) :
    d'.matrixAdjointData.structureHomotopic (mapSymmetricStructure F d d' h p)
      (mapSymmetricStructure F d d' h q) := by
  obtain ⟨l,w,hl,h₀,h₁⟩ := hp
  refine ⟨mapGradedPairing F d d' h X (n+1) l, fun s => mapGradedPairing F d d' h X (n+(s+2 : ℕ)) (w s),
    ?_, ?_, ?_⟩
  · intro t
    rw [← mapGradedPairing_boundary]
    let m := mapProjectivePairingHom F d d' h (X.X t.val.1) (X.X t.val.2)
    change m (d.matrixAdjointData.pairingBoundary X (n+1) l ⟨t.val,by have _h:=t.property; omega⟩) =
      m (q.leading t) - m (p.leading t)
    rw [hl, map_sub]
  · intro t
    change d'.matrixAdjointData.pairingBoundary ((projectiveChainMapFunctor F).obj X) (n+2)
      (mapGradedPairing F d d' h X (n+2) (w 0)) ⟨t.val,by have _h:=t.property; omega⟩ =
      mapGradedPairing F d d' h X (n+1) (q.higher 0) t -
      mapGradedPairing F d d' h X (n+1) (p.higher 0) t -
      (mapGradedPairing F d d' h X (n+1) l t -
        d'.matrixAdjointData.gradedTranspose ((projectiveChainMapFunctor F).obj X) (n+1)
          (mapGradedPairing F d d' h X (n+1) l) t)
    rw [← mapGradedPairing_boundary, ← mapGradedPairing_transpose]
    let m := mapProjectivePairingHom F d d' h (X.X t.val.1) (X.X t.val.2)
    change m (d.matrixAdjointData.pairingBoundary X (n+2) (w 0) ⟨t.val,by have _h:=t.property; omega⟩) =
      m (q.higher 0 t) - m (p.higher 0 t) -
        (m (l t) - m (d.matrixAdjointData.gradedTranspose X (n+1) l t))
    rw [h₀, map_sub, map_sub, map_sub]
  · intro s t
    change d'.matrixAdjointData.pairingBoundary ((projectiveChainMapFunctor F).obj X) (n+(s+3 : ℕ))
      (mapGradedPairing F d d' h X (n+(s+3 : ℕ)) (w (s+1))) ⟨t.val,by have _h:=t.property; omega⟩ =
      mapGradedPairing F d d' h X (n+(s+2 : ℕ)) (q.higher (s+1)) t -
      mapGradedPairing F d d' h X (n+(s+2 : ℕ)) (p.higher (s+1)) t -
      (mapGradedPairing F d d' h X (n+(s+2 : ℕ)) (w s) t +
        AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
          d'.matrixAdjointData.gradedTranspose ((projectiveChainMapFunctor F).obj X) (n+(s+2 : ℕ))
            (mapGradedPairing F d d' h X (n+(s+2 : ℕ)) (w s)) t)
    rw [← mapGradedPairing_boundary, ← mapGradedPairing_transpose]
    let m := mapProjectivePairingHom F d d' h (X.X t.val.1) (X.X t.val.2)
    change m (d.matrixAdjointData.pairingBoundary X (n+(s+3 : ℕ)) (w (s+1))
      ⟨t.val,by have _h:=t.property; omega⟩) =
      m (q.higher (s+1) t) - m (p.higher (s+1) t) -
        (m (w s t) + AdditiveAdjoint.orientationSign ((s+2 : ℕ) : ℤ) •
          m (d.matrixAdjointData.gradedTranspose X (n+(s+2 : ℕ)) (w s) t))
    rw [h₁, map_sub, map_sub, map_add, map_zsmul]

theorem mapPoincareEquivalent {n : ℤ} {p q : d.matrixAdjointData.SymmetricPoincareComplex n}
    (he : p.equivalent (d.matrixAdjointData) q) :
    (mapSymmetricPoincareComplex F d d' h p).equivalent (d'.matrixAdjointData)
      (mapSymmetricPoincareComplex F d d' h q) := by
  obtain ⟨e,he⟩ := he
  refine ⟨(completedProjectiveFunctor F).mapHomotopyEquiv e, ?_⟩
  change d'.matrixAdjointData.structureHomotopic
    (d'.matrixAdjointData.pushSymmetricStructure ((projectiveChainMapFunctor F).map e.hom)
      (mapSymmetricStructure F d d' h p.structureData)) (mapSymmetricStructure F d d' h q.structureData)
  rw [← mapSymmetricStructure_push]
  exact mapStructureHomotopic F d d' h he

theorem mapPoincareSum {n : ℤ} {p q r : d.matrixAdjointData.SymmetricPoincareComplex n}
    (hs : p.orthogonalSum (d.matrixAdjointData) q r) :
    (mapSymmetricPoincareComplex F d d' h p).orthogonalSum (d'.matrixAdjointData)
      (mapSymmetricPoincareComplex F d d' h q) (mapSymmetricPoincareComplex F d d' h r) := by
  obtain ⟨i,j,π,ρ,hi,hj,hiρ,hjπ,hpr,hs⟩ := hs
  let K := projectiveChainMapFunctor F
  have : K.Additive := inferInstanceAs (((completedProjectiveFunctor F).mapHomologicalComplex (ComplexShape.down ℤ)).Additive)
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
  · change d'.matrixAdjointData.structureHomotopic
      (d'.matrixAdjointData.addSymmetricStructures
        (d'.matrixAdjointData.pushSymmetricStructure (K.map i) (mapSymmetricStructure F d d' h p.structureData))
        (d'.matrixAdjointData.pushSymmetricStructure (K.map j) (mapSymmetricStructure F d d' h q.structureData)))
      (mapSymmetricStructure F d d' h r.structureData)
    rw [← mapSymmetricStructure_push, ← mapSymmetricStructure_push, ← mapSymmetricStructure_add]
    exact mapStructureHomotopic F d d' h hs

theorem mapNullCobordant {n : ℤ} {p : d.matrixAdjointData.SymmetricPoincareComplex (n-1)}
    (hp : d.matrixAdjointData.nullCobordant p) :
    d'.matrixAdjointData.nullCobordant (mapSymmetricPoincareComplex F d d' h p) := by
  obtain ⟨q,hq⟩ := hp
  refine ⟨mapSymmetricPoincarePair F d d' h q, ?_⟩
  rw [mapSymmetricPoincarePair_boundary, hq]

theorem mapPoincareCast {n m : ℤ} (e : n = m) (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    cast (congrArg (d'.matrixAdjointData.SymmetricPoincareComplex) e)
      (mapSymmetricPoincareComplex F d d' h p) =
    mapSymmetricPoincareComplex F d d' h (cast (congrArg (d.matrixAdjointData.SymmetricPoincareComplex) e) p) := by
  subst e
  rfl

@[simp] theorem projectiveSymmetricLMap_class {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
    projectiveSymmetricLMap F d d' h n (d.matrixAdjointData.symmetricLClass p) =
      d'.matrixAdjointData.symmetricLClass (mapSymmetricPoincareComplex F d d' h p) := by
  change (FreeAbelianGroup.lift (fun p => d'.matrixAdjointData.symmetricLClass
    (mapSymmetricPoincareComplex F d d' h p))) (FreeAbelianGroup.of p) = _
  exact FreeAbelianGroup.lift_apply_of _ _

end AdditiveFunctor

section Functoriality

variable {C : Type u} {D : Type w} {E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Preadditive C] [Preadditive D] [Preadditive E] (d : AdditiveAdjoint C)

theorem idAdjointCompatible : ∀ {X Y : C} (f : X ⟶ Y),
    (𝟭 C).map (d.adj X Y f) = d.adj ((𝟭 C).obj X) ((𝟭 C).obj Y) ((𝟭 C).map f) :=
  fun _ => rfl

theorem pushSymmetricStructure_id {X : AdditiveAdjoint.ProjectiveChain (C := C)} {n : ℤ}
    (p : d.SymmetricStructure X n) : d.pushSymmetricStructure (𝟙 X) p = p := by
  apply symmetricStructure_eq
  · exact d.pushPairing_id X n p.leading
  · funext s
    exact d.pushPairing_id X _ (p.higher s)

theorem mapSymmetricStructure_id {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)} {n : ℤ}
    (p : d.matrixAdjointData.SymmetricStructure X n) :
    mapSymmetricStructure (𝟭 C) d d (idAdjointCompatible d) p = p := by
  apply symmetricStructure_eq
  · funext q
    apply Karoubi.hom_ext
    exact mapProjectivePairing_f (𝟭 C) d d (idAdjointCompatible d) (p.leading q)
  · funext s q
    apply Karoubi.hom_ext
    exact mapProjectivePairing_f (𝟭 C) d d (idAdjointCompatible d) (p.higher s q)

theorem projectiveSymmetricLMap_id (n : ℤ) :
    projectiveSymmetricLMap (𝟭 C) d d (idAdjointCompatible d) n =
      AddMonoidHom.id (d.matrixAdjointData.ProjectiveSymmetricL n) := by
  apply d.matrixAdjointData.symmetricLClass_hom_ext
  intro p
  rw [projectiveSymmetricLMap_class]
  change d.matrixAdjointData.symmetricLClass (mapSymmetricPoincareComplex (𝟭 C) d d (idAdjointCompatible d) p) =
    d.matrixAdjointData.symmetricLClass p
  apply d.matrixAdjointData.symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.refl _, ?_⟩
  change d.matrixAdjointData.structureHomotopic
    (d.matrixAdjointData.pushSymmetricStructure (𝟙 p.chain)
      (mapSymmetricStructure (𝟭 C) d d (idAdjointCompatible d) p.structureData)) p.structureData
  rw [mapSymmetricStructure_id, pushSymmetricStructure_id]
  exact d.matrixAdjointData.structureHomotopic_refl _

variable (F : C ⥤ D) (K : D ⥤ E) [F.Additive] [K.Additive]
  (d' : AdditiveAdjoint D) (d'' : AdditiveAdjoint E)
  (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
  (k : ∀ {X Y : D} (f : X ⟶ Y), K.map (d'.adj X Y f) = d''.adj (K.obj X) (K.obj Y) (K.map f))

include h k in
omit [F.Additive] [K.Additive] in
theorem compAdjointCompatible {X Y : C} (f : X ⟶ Y) :
    (F⋙K).map (d.adj X Y f) = d''.adj ((F⋙K).obj X) ((F⋙K).obj Y) ((F⋙K).map f) := by
  change K.map (F.map (d.adj X Y f)) = d''.adj _ _ (K.map (F.map f))
  rw [h, k]

theorem mapSymmetricStructure_comp {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)} {n : ℤ}
    (p : d.matrixAdjointData.SymmetricStructure X n) :
    mapSymmetricStructure (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h k) p =
      mapSymmetricStructure K d' d'' k (mapSymmetricStructure F d d' h p) := by
  apply symmetricStructure_eq
  · funext q
    apply Karoubi.hom_ext
    change (mapProjectivePairing (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h k) (p.leading q)).f =
      (mapProjectivePairing K d' d'' k (mapProjectivePairing F d d' h (p.leading q))).f
    rw [mapProjectivePairing_f, mapProjectivePairing_f, mapProjectivePairing_f]
    rfl
  · funext s q
    apply Karoubi.hom_ext
    change (mapProjectivePairing (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h k) (p.higher s q)).f =
      (mapProjectivePairing K d' d'' k (mapProjectivePairing F d d' h (p.higher s q))).f
    rw [mapProjectivePairing_f, mapProjectivePairing_f, mapProjectivePairing_f]
    rfl

theorem projectiveSymmetricLMap_comp (n : ℤ) :
    projectiveSymmetricLMap (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h k) n =
      (projectiveSymmetricLMap K d' d'' k n).comp (projectiveSymmetricLMap F d d' h n) := by
  apply d.matrixAdjointData.symmetricLClass_hom_ext
  intro p
  rw [projectiveSymmetricLMap_class, AddMonoidHom.comp_apply, projectiveSymmetricLMap_class,
    projectiveSymmetricLMap_class]
  apply d''.matrixAdjointData.symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.refl _, ?_⟩
  change d''.matrixAdjointData.structureHomotopic
    (d''.matrixAdjointData.pushSymmetricStructure (𝟙 _)
      (mapSymmetricStructure (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h k) p.structureData))
      (mapSymmetricStructure K d' d'' k (mapSymmetricStructure F d d' h p.structureData))
  rw [pushSymmetricStructure_id, mapSymmetricStructure_comp]
  exact d''.matrixAdjointData.structureHomotopic_refl _

theorem projectiveSymmetricLMap_congr
    {F₁ F₂ : C ⥤ D} [F₁.Additive] [F₂.Additive] (e : F₁ = F₂)
    (d' : AdditiveAdjoint D)
    (h₁ : ∀ {X Y : C} (f : X ⟶ Y), F₁.map (d.adj X Y f) = d'.adj (F₁.obj X) (F₁.obj Y) (F₁.map f))
    (h₂ : ∀ {X Y : C} (f : X ⟶ Y), F₂.map (d.adj X Y f) = d'.adj (F₂.obj X) (F₂.obj Y) (F₂.map f))
    (n : ℤ) : projectiveSymmetricLMap F₁ d d' h₁ n = projectiveSymmetricLMap F₂ d d' h₂ n := by
  subst F₂
  rfl

end Functoriality

section UnitaryNaturalIso

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
  (F K : C ⥤ D) [F.Additive] [K.Additive] (e : F ≅ K)

def matrixFunctorNatIso : F.mapMat_ ≅ K.mapMat_ :=
  NatIso.ofComponents (fun X => matIsoOfPointwise (fun i => F.obj (X.X i))
    (fun i => K.obj (X.X i)) (fun i => e.app (X.X i))) (by
      intro X Y f
      apply Mat_.hom_ext
      intro i j
      change X.ι at i
      change Y.ι at j
      change (∑ k : Y.ι, F.map (f i k) ≫
        (if he : k=j then e.hom.app (Y.X k) ≫ eqToHom (congrArg (fun l => K.obj (Y.X l)) he) else 0)) =
        ∑ k : X.ι, (if he : i=k then e.hom.app (X.X i) ≫ eqToHom (congrArg (fun l => K.obj (X.X l)) he) else 0) ≫
          K.map (f k j)
      have h₁ : (∑ k : Y.ι, F.map (f i k) ≫
        (if he : k=j then e.hom.app (Y.X k) ≫ eqToHom (congrArg (fun l => K.obj (Y.X l)) he) else 0)) =
        F.map (f i j) ≫ e.hom.app (Y.X j) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          rw [dite_eq_right hk, comp_zero]
        · simp
      have h₂ : (∑ k : X.ι, (if he : i=k then e.hom.app (X.X i) ≫ eqToHom (congrArg (fun l => K.obj (X.X l)) he) else 0) ≫
          K.map (f k j)) = e.hom.app (X.X i) ≫ K.map (f i j) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          rw [dite_eq_right (Ne.symm hk), zero_comp]
        · simp
      rw [h₁,h₂]
      exact e.hom.naturality (f i j))

variable (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
  (hF : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
  (hK : ∀ {X Y : C} (f : X ⟶ Y), K.map (d.adj X Y f) = d'.adj (K.obj X) (K.obj Y) (K.map f))
  (he : ∀ X : C, d'.adj (F.obj X) (K.obj X) (e.hom.app X) = e.inv.app X)

include he in
theorem matrixFunctorNatIso_unitary (X : Mat_ C) :
    d'.matrixAdjoint ((matrixFunctorNatIso F K e).hom.app X) =
      (matrixFunctorNatIso F K e).inv.app X := by
  apply Mat_.hom_ext
  intro i j
  change X.ι at i j
  by_cases hij : i=j
  · subst j
    change d'.adj (F.obj (X.X i)) (K.obj (X.X i))
      (if h : i=i then e.hom.app (X.X i) ≫ eqToHom (congrArg (fun l => K.obj (X.X l)) h) else 0) =
      if h : i=i then e.inv.app (X.X i) ≫ eqToHom (congrArg (fun l => F.obj (X.X l)) h) else 0
    simp only [dite_eq_left rfl, eqToHom_refl, Category.comp_id, he]
  · change d'.adj (F.obj (X.X j)) (K.obj (X.X i))
      (if h : j=i then e.hom.app (X.X j) ≫ eqToHom (congrArg (fun l => K.obj (X.X l)) h) else 0) =
      if h : i=j then e.inv.app (X.X i) ≫ eqToHom (congrArg (fun l => F.obj (X.X l)) h) else 0
    rw [dite_eq_right (Ne.symm hij), dite_eq_right hij, map_zero]

def completedProjectiveNatIso : completedProjectiveFunctor F ≅ completedProjectiveFunctor K :=
  (functorExtension₂ (Mat_ C) (Mat_ D)).mapIso (matrixFunctorNatIso F K e)

def projectiveChainNatIso : projectiveChainMapFunctor F ≅ projectiveChainMapFunctor K :=
  NatIso.mapHomologicalComplex (completedProjectiveNatIso F K e) (ComplexShape.down ℤ)

theorem completedProjectiveNatIso_hom_f (P : Karoubi (Mat_ C)) :
    ((completedProjectiveNatIso F K e).hom.app P).f =
      F.mapMat_.map P.p ≫ (matrixFunctorNatIso F K e).hom.app P.X := rfl

include he in
set_option backward.isDefEq.respectTransparency false in
theorem completedProjectiveNatIso_pairing_f {P Q : Karoubi (Mat_ C)}
    (p : d.matrixAdjointData.projectiveDualObj P ⟶ Q) :
    (d'.matrixAdjointData.projectiveAdjoint ((completedProjectiveNatIso F K e).hom.app P)).f ≫
      (mapProjectivePairing F d d' hF p).f ≫ ((completedProjectiveNatIso F K e).hom.app Q).f =
      (mapProjectivePairing K d d' hK p).f := by
  change d'.matrixAdjoint ((completedProjectiveNatIso F K e).hom.app P).f ≫
    (mapProjectivePairing F d d' hF p).f ≫ ((completedProjectiveNatIso F K e).hom.app Q).f =
    (mapProjectivePairing K d d' hK p).f
  rw [completedProjectiveNatIso_hom_f, completedProjectiveNatIso_hom_f,
    mapProjectivePairing_f, mapProjectivePairing_f]
  let φ : P.X ⟶ Q.X := p.f
  change d'.matrixAdjoint (F.mapMat_.map P.p ≫ (matrixFunctorNatIso F K e).hom.app P.X) ≫
    F.mapMat_.map φ ≫ F.mapMat_.map Q.p ≫ (matrixFunctorNatIso F K e).hom.app Q.X = K.mapMat_.map φ
  rw [d'.matrixAdjoint_comp (F.mapMat_.map P.p) ((matrixFunctorNatIso F K e).hom.app P.X),
    matrixFunctorNatIso_unitary F K e d' he, ← matrixAdjoint_map F d d' hF]
  have hp₀ : d.matrixAdjoint P.p ≫ φ = φ := Karoubi.p_comp p
  have hq₀ : φ ≫ Q.p = φ := Karoubi.comp_p p
  have hp := congrArg F.mapMat_.map hp₀
  have hq := congrArg F.mapMat_.map hq₀
  rw [F.mapMat_.map_comp] at hp hq
  slice_lhs 2 3 => rw [hp]
  slice_lhs 2 3 => rw [hq]
  rw [(matrixFunctorNatIso F K e).hom.naturality φ]
  exact ((matrixFunctorNatIso F K e).app P.X).inv_hom_id_assoc _

include he in
theorem mapGradedPairing_natIso {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)} {r : ℤ}
    (p : d.matrixAdjointData.GradedPairing X r) :
    d'.matrixAdjointData.pushPairing ((projectiveChainNatIso F K e).hom.app X) r
      (mapGradedPairing F d d' hF X r p) =
      mapGradedPairing K d d' hK X r p := by
  funext q
  apply Karoubi.hom_ext
  change (d'.matrixAdjointData.projectiveAdjoint ((completedProjectiveNatIso F K e).hom.app (X.X q.val.1))).f ≫
      (mapProjectivePairing F d d' hF (p q)).f ≫ ((completedProjectiveNatIso F K e).hom.app (X.X q.val.2)).f =
      (mapProjectivePairing K d d' hK (p q)).f
  exact completedProjectiveNatIso_pairing_f F K e d d' hF hK he (p q)

include he in
theorem mapSymmetricStructure_natIso {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)} {r : ℤ}
    (p : d.matrixAdjointData.SymmetricStructure X r) :
    d'.matrixAdjointData.pushSymmetricStructure ((projectiveChainNatIso F K e).hom.app X)
      (mapSymmetricStructure F d d' hF p) =
      mapSymmetricStructure K d d' hK p := by
  apply symmetricStructure_eq
  · exact mapGradedPairing_natIso F K e d d' hF hK he p.leading
  · funext s
    exact mapGradedPairing_natIso F K e d d' hF hK he (p.higher s)

include he in
theorem projectiveSymmetricLMap_unitaryNatIso (r : ℤ) :
    projectiveSymmetricLMap F d d' hF r = projectiveSymmetricLMap K d d' hK r := by
  apply d.matrixAdjointData.symmetricLClass_hom_ext
  intro p
  rw [projectiveSymmetricLMap_class, projectiveSymmetricLMap_class]
  apply d'.matrixAdjointData.symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.ofIso ((projectiveChainNatIso F K e).app p.chain), ?_⟩
  change d'.matrixAdjointData.structureHomotopic
    (d'.matrixAdjointData.pushSymmetricStructure ((projectiveChainNatIso F K e).hom.app p.chain)
      (mapSymmetricStructure F d d' hF p.structureData)) (mapSymmetricStructure K d d' hK p.structureData)
  rw [mapSymmetricStructure_natIso F K e d d' hF hK he]
  exact d'.matrixAdjointData.structureHomotopic_refl _

end UnitaryNaturalIso

end Novikov
