module

public import NovikovDefinitions.RelativeExtension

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

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def projectiveSymmetricLMap (n : ℤ) :
    d.matrixAdjointData.ProjectiveSymmetricL n →+ d'.matrixAdjointData.ProjectiveSymmetricL n :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun p =>
    d'.matrixAdjointData.symmetricLClass (mapSymmetricPoincareComplex F d d' h p)) (by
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

      have symmetricStructure_eq
          {e : AdditiveAdjoint (Mat_ D)} {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ D)} {n : ℤ}
          {p q : e.SymmetricStructure X n} (h₀ : p.leading = q.leading)
          (h₁ : p.higher = q.higher) : p = q := by
        cases p
        cases q
        dsimp at h₀ h₁
        subst_vars
        rfl

      have mapSymmetricStructure_push {X Y : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
          (f : X ⟶ Y) {n : ℤ} (p : d.matrixAdjointData.SymmetricStructure X n) :
          mapSymmetricStructure F d d' h (d.matrixAdjointData.pushSymmetricStructure f p) =
            d'.matrixAdjointData.pushSymmetricStructure ((projectiveChainMapFunctor F).map f)
              (mapSymmetricStructure F d d' h p) := by
        apply symmetricStructure_eq
        · exact mapGradedPairing_push f n p.leading
        · funext s
          exact mapGradedPairing_push f _ (p.higher s)

      have mapSymmetricStructure_add {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)}
          {n : ℤ} (p q : d.matrixAdjointData.SymmetricStructure X n) :
          mapSymmetricStructure F d d' h (d.matrixAdjointData.addSymmetricStructures p q) =
            d'.matrixAdjointData.addSymmetricStructures (mapSymmetricStructure F d d' h p)
              (mapSymmetricStructure F d d' h q) := by
        apply symmetricStructure_eq
        · exact map_add (mapGradedPairing F d d' h X n) p.leading q.leading
        · funext s
          exact map_add (mapGradedPairing F d d' h X _) (p.higher s) (q.higher s)

      have mapSymmetricPoincarePair_boundary {n : ℤ} (p : d.matrixAdjointData.SymmetricPoincarePair n) :
          (mapSymmetricPoincarePair F d d' h p).boundary (d'.matrixAdjointData) =
            mapSymmetricPoincareComplex F d d' h (p.boundary (d.matrixAdjointData)) := rfl

      have mapStructureHomotopic {X : AdditiveAdjoint.ProjectiveChain (C := Mat_ C)} {n : ℤ}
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

      have mapPoincareEquivalent {n : ℤ} {p q : d.matrixAdjointData.SymmetricPoincareComplex n}
          (he : p.equivalent (d.matrixAdjointData) q) :
          (mapSymmetricPoincareComplex F d d' h p).equivalent (d'.matrixAdjointData)
            (mapSymmetricPoincareComplex F d d' h q) := by
        obtain ⟨e,he⟩ := he
        refine ⟨(completedProjectiveFunctor F).mapHomotopyEquiv e, ?_⟩
        change d'.matrixAdjointData.structureHomotopic
          (d'.matrixAdjointData.pushSymmetricStructure ((projectiveChainMapFunctor F).map e.hom)
            (mapSymmetricStructure F d d' h p.structureData)) (mapSymmetricStructure F d d' h q.structureData)
        rw [← mapSymmetricStructure_push]
        exact mapStructureHomotopic he

      have mapPoincareSum {n : ℤ} {p q r : d.matrixAdjointData.SymmetricPoincareComplex n}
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
          exact mapStructureHomotopic hs

      have mapNullCobordant {n : ℤ} {p : d.matrixAdjointData.SymmetricPoincareComplex (n-1)}
          (hp : d.matrixAdjointData.nullCobordant p) :
          d'.matrixAdjointData.nullCobordant (mapSymmetricPoincareComplex F d d' h p) := by
        obtain ⟨q,hq⟩ := hp
        refine ⟨mapSymmetricPoincarePair F d d' h q, ?_⟩
        rw [mapSymmetricPoincarePair_boundary, hq]

      have mapPoincareCast {n m : ℤ} (e : n = m) (p : d.matrixAdjointData.SymmetricPoincareComplex n) :
          cast (congrArg (d'.matrixAdjointData.SymmetricPoincareComplex) e)
            (mapSymmetricPoincareComplex F d d' h p) =
          mapSymmetricPoincareComplex F d d' h (cast (congrArg (d.matrixAdjointData.SymmetricPoincareComplex) e) p) := by
        subst e
        rfl
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      cases hx with
      | equivalence p q e =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _ = 0
        simp only [map_sub, FreeAbelianGroup.lift_apply_of]
        unfold AdditiveAdjoint.symmetricLClass
        rw [← map_sub]
        exact (QuotientAddGroup.eq_zero_iff _).mpr
          (AddSubgroup.subset_closure (.equivalence _ _ (mapPoincareEquivalent e)))
      | sum p q r e =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _ = 0
        simp only [map_sub, FreeAbelianGroup.lift_apply_of]
        unfold AdditiveAdjoint.symmetricLClass
        rw [← map_sub,← map_sub]
        exact (QuotientAddGroup.eq_zero_iff _).mpr
          (AddSubgroup.subset_closure (.sum _ _ _ (mapPoincareSum e)))
      | boundary p hp =>
        change (FreeAbelianGroup.lift _ : FreeAbelianGroup _ →+ _) _ = 0
        simp only [FreeAbelianGroup.lift_apply_of]
        unfold AdditiveAdjoint.symmetricLClass
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        apply AddSubgroup.subset_closure
        apply AdditiveAdjoint.SymmetricLRelation.boundary
        rw [mapPoincareCast (show n=n+1-1 by omega) p]
        exact mapNullCobordant hp)

end AdditiveFunctor

end Novikov
