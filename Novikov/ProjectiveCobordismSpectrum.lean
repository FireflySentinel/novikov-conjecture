module

public import Novikov.ProjectiveCobordism
public import Novikov.ProjectiveLFunctor
public import Novikov.WittLComparison
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Final

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial BigOperators ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

theorem projectiveAdFacet_length (S : SemiSimplexCategory) (h : 0 < S.len) (i : Fin (S.len+1)) :
    (projectiveAdFacet S h i).obj.left.len + 1 = S.len := by
  obtain ⟨m⟩ := S
  cases m with
  | zero => exact (Nat.not_lt_zero 0 h).elim
  | succ m => rfl

section AdNondegeneracy

variable [HasFiniteBiproducts C]

section ZeroAd

variable [HasZeroObject (Karoubi C)]

def zeroSymmetricStructure (X : ProjectiveChain (C := C)) (n : ℤ) : SymmetricStructure d X n where
  leading := 0
  higher _ := 0
  leadingCycle := map_zero _
  firstBoundary _ := by simp
  higherBoundary _ _ := by simp

def zeroRelativeSymmetricStructure {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (n : ℤ) :
    RelativeSymmetricStructure d f n where
  boundaryStructure := zeroSymmetricStructure d X (n-1)
  leading := 0
  higher _ := 0
  leadingBoundary := by simp [zeroSymmetricStructure]
  firstBoundary _ := by simp [zeroSymmetricStructure]
  higherBoundary _ _ := by simp [zeroSymmetricStructure]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem projectiveChain_isZero_of_components {X : ProjectiveChain (C := C)}
    (h : ∀ i, IsZero (X.X i)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext i
  exact (h i).eq_of_src _ _

omit [HasFiniteBiproducts C] in
theorem projectiveZeroChain_component (i : ℤ) : IsZero ((0 : ProjectiveChain (C := C)).X i) := by
  exact (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)

omit [HasFiniteBiproducts C] in
theorem projectiveZeroChain_bounded : boundedProjectiveChain (0 : ProjectiveChain (C := C)) :=
  ⟨0,0,fun i _ => projectiveZeroChain_component (C:=C) i⟩

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem projectiveDualChain_isZero_of_components (X : ProjectiveChain (C := C)) (n : ℤ)
    (h : ∀ i, IsZero (X.X i)) : IsZero (projectiveDualChain d n X) :=
  projectiveChain_isZero_of_components (fun i => projectiveDualObj_isZero d (h (n-i)))

omit [HasZeroObject (Karoubi C)] in
theorem zeroRelativeSymmetricNondegenerate {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (n : ℤ)
    (hX : ∀ i, IsZero (X.X i)) (hY : ∀ i, IsZero (Y.X i)) :
    relativeSymmetricNondegenerate d (zeroRelativeSymmetricStructure d f n) := by
  have hx := projectiveChain_isZero_of_components hX
  have hDx := projectiveDualChain_isZero_of_components d X (n-1) hX
  have hDy := projectiveDualChain_isZero_of_components d Y n hY
  have hC : IsZero (HomologicalComplex.homotopyCofiber f) :=
    projectiveChain_isZero_of_components fun i => HomologicalComplex.homotopyCofiber.isZero_X f i (hY i) (fun j _ => hX j)
  refine ⟨⟨HomotopyEquiv.ofIso (hDx.iso hx),hDx.eq_of_src _ _⟩,⟨HomotopyEquiv.ofIso (hDy.iso hC),?_⟩⟩
  intro i
  exact (projectiveDualObj_isZero d (hY (n-i))).eq_of_src _ _

omit [HasFiniteBiproducts C] in
theorem zeroProjectiveAdData_restrict (k : ℤ) {S T : SemiSimplexCategory} (f : T ⟶ S) :
    (zeroProjectiveAdData d k S).restrict d f = zeroProjectiveAdData d k T := by
  unfold ProjectiveAdData.restrict ProjectiveAdData.reindex zeroProjectiveAdData
  rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem quasiSymmetricCast_zero (X : ProjectiveChain (C := C)) {n m : ℤ} (h : n = m) :
    cast (congrArg (QuasiSymmetricStructure d X) h) (0 : QuasiSymmetricStructure d X n) = 0 := by
  subst m
  rfl

omit [HasFiniteBiproducts C] in
theorem zeroAdBoundaryPairing (k : ℤ) (S : SemiSimplexCategory)
    (c : Cocone (projectiveAdBoundaryDiagram d (zeroProjectiveAdData d k S))) :
    projectiveAdBoundaryPairing d (zeroProjectiveAdData d k S) c = 0 := by
  unfold projectiveAdBoundaryPairing
  split_ifs with h
  · apply Finset.sum_eq_zero
    intro i _
    let T := projectiveAdFacet S h i
    let a := quasiSymmetricPush d (c.ι.app T) ((T.obj.left.len : ℤ)-k)
    have hdim : ((T.obj.left.len : ℤ)-k) = (S.len : ℤ)-k-1 := by
      have he : T.obj.left.len+1 = S.len := projectiveAdFacet_length S h i
      omega
    change orientationSign (i.val : ℤ) • cast (congrArg (QuasiSymmetricStructure d c.pt) hdim) (a 0) = 0
    rw [map_zero a,quasiSymmetricCast_zero,smul_zero]
    exact hdim
  · rfl

def zeroAdBoundaryCocone (k : ℤ) (S : SemiSimplexCategory) :
    Cocone (projectiveAdBoundaryDiagram d (zeroProjectiveAdData d k S)) where
  pt := 0
  ι := { app _ := 0, naturality _ _ _ := by simp }

def zeroAdBoundaryIsColimit (k : ℤ) (S : SemiSimplexCategory) : IsColimit (zeroAdBoundaryCocone d k S) where
  desc _ := 0
  fac _s _E := (isZero_zero (ProjectiveChain (C:=C))).eq_of_src _ _
  uniq _s _m _ := (isZero_zero (ProjectiveChain (C:=C))).eq_of_src _ _

theorem zeroProjectiveAdTopPoincare (k : ℤ) (S : SemiSimplexCategory) :
    projectiveAdTopPoincare d (zeroProjectiveAdData d k S) := by
  let c := zeroAdBoundaryCocone d k S
  let hc := zeroAdBoundaryIsColimit d k S
  let f := hc.desc (projectiveAdBoundaryCocone d (zeroProjectiveAdData d k S))
  let p := zeroRelativeSymmetricStructure d f ((S.len : ℤ)-k)
  have hX : ∀ i : ℤ, IsZero (c.pt.X i) := projectiveZeroChain_component (C:=C)
  have hY : ∀ i : ℤ, IsZero ((zeroProjectiveAdData d k S).chain.obj (projectiveAdTop S) |>.X i) :=
    projectiveZeroChain_component (C:=C)
  refine ⟨c,hc,projectiveZeroChain_bounded (C:=C),fun i => ⟨⟨0,(hX i).eq_of_src _ _⟩⟩,p,?_,?_,?_⟩
  · change (0 : QuasiSymmetricStructure d c.pt ((S.len : ℤ)-k-1)) = projectiveAdBoundaryPairing d (zeroProjectiveAdData d k S) c
    exact (zeroAdBoundaryPairing d k S c).symm
  · apply Prod.ext
    · rfl
    · funext s
      exact smul_zero _
  · exact zeroRelativeSymmetricNondegenerate d f _ hX hY

theorem zeroProjectiveAdData_isAd (k : ℤ) (S : SemiSimplexCategory) : (zeroProjectiveAdData d k S).IsAd d := by
  refine ⟨fun _ => projectiveZeroChain_bounded (C:=C),fun E F f i =>
    ⟨⟨0,(projectiveZeroChain_component (C:=C) i).eq_of_src _ _⟩⟩,?_⟩
  intro T f
  rw [zeroProjectiveAdData_restrict]
  exact zeroProjectiveAdTopPoincare d k T

def zeroProjectiveAd (k : ℤ) (S : SemiSimplexCategory) : ProjectiveAd d k S :=
  ⟨zeroProjectiveAdData d k S,zeroProjectiveAdData_isAd d k S⟩

theorem zeroProjectiveAd_restrict (k : ℤ) {S T : SemiSimplexCategory} (f : T ⟶ S) :
    projectiveAdRestriction d f (zeroProjectiveAd d k S) = zeroProjectiveAd d k T :=
  Subtype.ext (zeroProjectiveAdData_restrict d k f)


omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem projectiveAdZeroBoundaryColimit_isZero {k : ℤ} {S : SemiSimplexCategory}
    (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A)) (hc : IsColimit c)
    (h : ∀ E : (properSimplexFaces S).FullSubcategory, IsZero (A.chain.obj E.obj)) : IsZero c.pt := by
  rw [IsZero.iff_id_eq_zero]
  apply hc.hom_ext
  intro E
  exact (h E).eq_of_src _ _

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem quasiSymmetric_of_zero_chain {X : ProjectiveChain (C := C)} (h : IsZero X) (n : ℤ)
    (p : QuasiSymmetricStructure d X n) : p = 0 := by
  have hz (i : ℤ) : IsZero (X.X i) := (HomologicalComplex.eval _ _ i).map_isZero h
  apply Prod.ext
  · funext t
    exact (hz t.val.2).eq_of_tgt _ _
  · funext s t
    exact (hz t.val.2).eq_of_tgt _ _

def zeroBoundaryCofiberRightIso {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (i : ℤ)
    (hX : IsZero X) : (HomologicalComplex.homotopyCofiber f).X i ≅ Y.X i where
  hom := HomologicalComplex.homotopyCofiber.sndX f i
  inv := HomologicalComplex.homotopyCofiber.inrX f i
  hom_inv_id := by
    apply HomologicalComplex.homotopyCofiber.ext_to_X f i (i-1) (by change i-1+1=i; omega)
    · exact ((HomologicalComplex.eval _ _ (i-1)).map_isZero hX).eq_of_tgt _ _
    · simp only [Category.assoc,HomologicalComplex.homotopyCofiber.inrX_sndX,Category.comp_id,Category.id_comp]
  inv_hom_id := HomologicalComplex.homotopyCofiber.inrX_sndX f i

omit [HasZeroObject (Karoubi C)] in
theorem zeroBoundaryCofiberInr_isIso {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y) (hX : IsZero X) :
    IsIso (HomologicalComplex.homotopyCofiber.inr f) := by
  let : ∀ i : ℤ, IsIso ((HomologicalComplex.homotopyCofiber.inr f).f i) :=
    fun i => (show IsIso (zeroBoundaryCofiberRightIso f i hX).inv from inferInstance)
  exact HomologicalComplex.Hom.isIso_of_components _

noncomputable def relativePoincareClosedStructure {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) (hX : IsZero X) : SymmetricStructure d Y n :=
  symmetricOfQuasi d (quasiOfRelative d p) (by
    rw [quasiSymmetricBoundary_ofRelative,
      quasiSymmetric_of_zero_chain d hX (n-1) (quasiOfSymmetric d p.boundaryStructure),map_zero])

def relativePoincareClosedComplex {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (p : RelativeSymmetricStructure d f n) (hX : IsZero X) (hY : boundedProjectiveChain Y)
    (hP : relativeSymmetricNondegenerate d p) : SymmetricPoincareComplex d n := by
  let s := relativePoincareClosedStructure d p hX
  let e := Classical.choose hP.2
  have he := Classical.choose_spec hP.2
  letI := zeroBoundaryCofiberInr_isIso f hX
  let I := asIso (HomologicalComplex.homotopyCofiber.inr f)
  have hform : s.chainMap d ≫ I.hom = e.hom := by
    apply HomologicalComplex.Hom.ext
    funext i
    change p.leading ⟨(n-i,i),by omega⟩ ≫ HomologicalComplex.homotopyCofiber.inrX f i = e.hom.f i
    rw [he i]
    unfold RelativeSymmetricStructure.relativeComponent
    have hz : IsZero (X.X (i-1)) := (HomologicalComplex.eval _ _ (i-1)).map_isZero hX
    have hr : (projectiveAdjoint d (f.f (n-i)) ≫ p.boundaryStructure.leading ⟨(n-i,i-1),by omega⟩) = 0 :=
      hz.eq_of_tgt _ _
    rw [hr,smul_zero,zero_comp,zero_add]
  let ee := e.trans (HomotopyEquiv.ofIso I.symm)
  have hh : ee.hom = s.chainMap d := by
    change e.hom ≫ I.inv = s.chainMap d
    rw [← hform,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  let e₀ := ee.copy (Homotopy.ofEq hh)
  exact ⟨Y,hY,s,e₀.inv,e₀.homotopyHomInvId,e₀.homotopyInvHomId⟩

def projectiveAdClosedComplexData {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAd d k S)
    (h : ∀ E : (properSimplexFaces S).FullSubcategory, IsZero (A.val.chain.obj E.obj)) :
    {p : SymmetricPoincareComplex d ((S.len : ℤ)-k) //
      p.chain = A.val.chain.obj (projectiveAdTop S) ∧
      HEq (quasiOfSymmetric d p.structureData) (A.val.pairing (projectiveAdTop S))} := by
  have hTop : projectiveAdTopPoincare d A.val := by
    have ht := A.property.2.2 S (𝟙 S)
    rwa [ProjectiveAdData.restrict_id] at ht
  let c := Classical.choose hTop
  let hc := Classical.choose (Classical.choose_spec hTop)
  have hRest := Classical.choose_spec (Classical.choose_spec hTop)
  let f := hc.desc (projectiveAdBoundaryCocone d A.val)
  let p := Classical.choose hRest.2.2
  have hp := Classical.choose_spec hRest.2.2
  refine ⟨relativePoincareClosedComplex d p (projectiveAdZeroBoundaryColimit_isZero d A.val c hc h)
    (A.property.1 (projectiveAdTop S)) hp.2.2,rfl,?_⟩
  change HEq (quasiOfRelative d p) _
  exact heq_of_eq hp.2.1

def projectiveAdClosedComplex {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAd d k S)
    (h : ∀ E : (properSimplexFaces S).FullSubcategory, IsZero (A.val.chain.obj E.obj)) :
    SymmetricPoincareComplex d ((S.len : ℤ)-k) :=
  (projectiveAdClosedComplexData d A h).val

omit [HasZeroObject (Karoubi C)] in
theorem projectiveAdClosedComplex_chain {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAd d k S)
    (h : ∀ E : (properSimplexFaces S).FullSubcategory, IsZero (A.val.chain.obj E.obj)) :
    (projectiveAdClosedComplex d A h).chain = A.val.chain.obj (projectiveAdTop S) :=
  (projectiveAdClosedComplexData d A h).property.1

omit [HasZeroObject (Karoubi C)] in
theorem projectiveAdClosedComplex_pairing {k : ℤ} {S : SemiSimplexCategory} (A : ProjectiveAd d k S)
    (h : ∀ E : (properSimplexFaces S).FullSubcategory, IsZero (A.val.chain.obj E.obj)) :
    HEq (quasiOfSymmetric d (projectiveAdClosedComplex d A h).structureData) (A.val.pairing (projectiveAdTop S)) :=
  (projectiveAdClosedComplexData d A h).property.2

def projectiveAdVertexComplex (k : ℤ) (A : ProjectiveAd d k ⦋0⦌ₛ) : SymmetricPoincareComplex d (-k) :=
  cast (congrArg (SymmetricPoincareComplex d) (by change (0:ℤ)-k = -k; omega : ((⦋0⦌ₛ.len : ℤ)-k) = -k))
    (projectiveAdClosedComplex d A (fun E => (Nat.not_lt_zero _ E.property).elim))

def projectiveAdVertexClass (k : ℤ) (A : ProjectiveAd d k ⦋0⦌ₛ) : ProjectiveSymmetricL d (-k) :=
  symmetricLClass d (projectiveAdVertexComplex d k A)

end ZeroAd


end AdNondegeneracy


section ConeFaces

theorem stripLast_coneOrderEmbedding {m n : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) :
    stripLastOrderEmbedding (coneOrderEmbedding f) (coneOrderEmbedding_last f) = f := by
  ext i
  apply congrArg Fin.val
  change ((coneOrderEmbedding f i.castSucc).castPred (by rw [coneOrderEmbedding_castSucc]; exact Fin.castSucc_ne_last _)) = f i
  rw [Fin.castPred_eq_iff_eq_castSucc,coneOrderEmbedding_castSucc]

instance coneFaceEmbedding_essSurj (S : SemiSimplexCategory) : (coneFaceEmbedding S).EssSurj where
  mem_essImage E := ⟨coneFaceStripObj S E,⟨(coneFaceProperty S).isoMk (eqToIso (coneFaceStripObj_image S E))⟩⟩

instance coneFaceEmbedding_equivalence (S : SemiSimplexCategory) : (coneFaceEmbedding S).IsEquivalence where

theorem coneFaceStripObj_cone (S : SemiSimplexCategory) (E : Over S) :
    coneFaceStripObj S ((coneFaceEmbedding S).obj E) = E := by
  rcases E with ⟨⟨m⟩,r,e⟩
  change Over.mk (SemiSimplexCategory.homEquiv.symm
    (stripLastOrderEmbedding (coneOrderEmbedding (SemiSimplexCategory.homEquiv e)) _)) = ⟨⟨m⟩,r,e⟩
  rw [stripLast_coneOrderEmbedding,Equiv.symm_apply_apply]
  cases r
  rfl

theorem coneFaceStripFunctor_map (S : SemiSimplexCategory) {E F : (coneFaceProperty S).FullSubcategory}
    (f : E ⟶ F) : (coneFaceEmbedding S).map ((coneFaceStripFunctor S).map f) =
      eqToHom (coneFaceStripObj_eq S E) ≫ f ≫ eqToHom (coneFaceStripObj_eq S F).symm :=
  CategoryTheory.Functor.map_preimage _ _

def coneFaceEquivalence (S : SemiSimplexCategory) : Over S ≌ (coneFaceProperty S).FullSubcategory :=
  CategoryTheory.Equivalence.mk (coneFaceEmbedding S) (coneFaceStripFunctor S)
    (NatIso.ofComponents (fun E => eqToIso (coneFaceStripObj_cone S E).symm) (fun {E F} f => by
      apply (coneFaceEmbedding S).map_injective
      change (coneFaceEmbedding S).map (f ≫ eqToHom (coneFaceStripObj_cone S F).symm) =
        (coneFaceEmbedding S).map (eqToHom (coneFaceStripObj_cone S E).symm ≫
          (coneFaceStripFunctor S).map ((coneFaceEmbedding S).map f))
      rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,eqToHom_map,
        eqToHom_map,coneFaceStripFunctor_map]
      simp [eqToHom_trans_assoc]))
    (NatIso.ofComponents (fun E => eqToIso (coneFaceStripObj_eq S E)) (fun {E F} f => by
      change (coneFaceEmbedding S).map ((coneFaceStripFunctor S).map f) ≫ eqToHom (coneFaceStripObj_eq S F) =
        eqToHom (coneFaceStripObj_eq S E) ≫ f
      rw [coneFaceStripFunctor_map]
      simp))

end ConeFaces


section ZeroExtension

variable {I D : Type*} [Category* I] [Category* D] [Preadditive D] [HasZeroObject D]
variable (P : ObjectProperty I) (up : ∀ {i j : I}, (i ⟶ j) → P i → P j)
variable (F : P.FullSubcategory ⥤ D)

abbrev zeroExtendObjIso (i : I) (h : P i) : (zeroExtendFunctor P up F).obj i ≅ F.obj ⟨i,h⟩ :=
  eqToIso (zeroExtendObject_eq P F i h)

theorem zeroExtendMap_nonzero {i j : I} (f : i ⟶ j) (h : P i) :
    (zeroExtendFunctor P up F).map f ≫ (zeroExtendObjIso P up F j (up f h)).hom =
      (zeroExtendObjIso P up F i h).hom ≫ F.map (ObjectProperty.homMk f) := by
  simp [zeroExtendFunctor,zeroExtendArrow,zeroExtendObjIso,h]

theorem zeroExtendMap_zero {i j : I} (f : i ⟶ j) (h : ¬ P i) :
    (zeroExtendFunctor P up F).map f = 0 := dite_eq_right h

theorem zeroExtendObj_zero (i : I) (h : ¬ P i) : IsZero ((zeroExtendFunctor P up F).obj i) := by
  change IsZero (zeroExtendObject P F i)
  rw [zeroExtendObject_eq_zero P F i h]
  exact isZero_zero D

def zeroExtendLeg (c : Cocone F) (i : I) : (zeroExtendFunctor P up F).obj i ⟶ c.pt :=
  if h : P i then (zeroExtendObjIso P up F i h).hom ≫ c.ι.app ⟨i,h⟩ else 0

abbrev zeroExtendCocone (c : Cocone F) : Cocone (zeroExtendFunctor P up F) where
  pt := c.pt
  ι := {
    app i := zeroExtendLeg P up F c i
    naturality i j f := by
      by_cases h : P i
      · have hj := up f h
        change (zeroExtendFunctor P up F).map f ≫ zeroExtendLeg P up F c j = zeroExtendLeg P up F c i ≫ 𝟙 _
        rw [zeroExtendLeg,dite_eq_left hj,zeroExtendLeg,dite_eq_left h,Category.comp_id,← Category.assoc,
          zeroExtendMap_nonzero P up F f h,Category.assoc]
        congr 1
        exact c.w (ObjectProperty.homMk (X:=⟨i,h⟩) (Y:=⟨j,hj⟩) f)
      · change (zeroExtendFunctor P up F).map f ≫ zeroExtendLeg P up F c j = zeroExtendLeg P up F c i ≫ 𝟙 _
        rw [zeroExtendMap_zero P up F f h,zero_comp,zeroExtendLeg,dite_eq_right h,zero_comp] }

abbrev zeroExtendRestrictCocone (c : Cocone (zeroExtendFunctor P up F)) : Cocone F where
  pt := c.pt
  ι := {
    app i := (zeroExtendObjIso P up F i.obj i.property).inv ≫ c.ι.app i.obj
    naturality i j f := by
      change F.map f ≫ (zeroExtendObjIso P up F j.obj j.property).inv ≫ c.ι.app j.obj =
        ((zeroExtendObjIso P up F i.obj i.property).inv ≫ c.ι.app i.obj) ≫ 𝟙 _
      rw [Category.comp_id,← Category.assoc]
      have hm := zeroExtendMap_nonzero P up F f.hom i.property
      have h : F.map f ≫ (zeroExtendObjIso P up F j.obj j.property).inv =
          (zeroExtendObjIso P up F i.obj i.property).inv ≫ (zeroExtendFunctor P up F).map f.hom := by
        apply (cancel_mono (zeroExtendObjIso P up F j.obj j.property).hom).mp
        rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,hm,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
        rfl
      rw [h,Category.assoc,c.w f.hom] }

def zeroExtendCoconeIsColimit (c : Cocone F) (hc : IsColimit c) : IsColimit (zeroExtendCocone P up F c) where
  desc s := hc.desc (zeroExtendRestrictCocone P up F s)
  fac s i := by
    by_cases h : P i
    · change (dite (P i) _ _) ≫ hc.desc (zeroExtendRestrictCocone P up F s) = s.ι.app i
      rw [dite_eq_left h,Category.assoc,hc.fac]
      change (zeroExtendObjIso P up F i h).hom ≫ (zeroExtendObjIso P up F i h).inv ≫ s.ι.app i = s.ι.app i
      rw [Iso.hom_inv_id_assoc]
    · exact (zeroExtendObj_zero P up F i h).eq_of_src _ _
  uniq s m h := by
    apply hc.uniq (zeroExtendRestrictCocone P up F s) m
    intro i
    have he := h i.obj
    change zeroExtendLeg P up F c i.obj ≫ m = s.ι.app i.obj at he
    rw [zeroExtendLeg,dite_eq_left i.property,Category.assoc] at he
    change c.ι.app i ≫ m = (zeroExtendObjIso P up F i.obj i.property).inv ≫ s.ι.app i.obj
    rw [← he,← Category.assoc,Iso.inv_hom_id,Category.id_comp]


def zeroExtendRestrictCoconeIsColimit (c : Cocone (zeroExtendFunctor P up F)) (hc : IsColimit c) :
    IsColimit (zeroExtendRestrictCocone P up F c) where
  desc s := hc.desc (zeroExtendCocone P up F s)
  fac s i := by
    change ((zeroExtendObjIso P up F i.obj i.property).inv ≫ c.ι.app i.obj) ≫
      hc.desc (zeroExtendCocone P up F s) = s.ι.app i
    rw [Category.assoc,hc.fac]
    change (zeroExtendObjIso P up F i.obj i.property).inv ≫ zeroExtendLeg P up F s i.obj = s.ι.app i
    rw [zeroExtendLeg,dite_eq_left i.property,Iso.inv_hom_id_assoc]
  uniq s m h := by
    apply hc.uniq (zeroExtendCocone P up F s) m
    intro i
    by_cases hi : P i
    · have he := h ⟨i,hi⟩
      change ((zeroExtendObjIso P up F i hi).inv ≫ c.ι.app i) ≫ m = s.ι.app ⟨i,hi⟩ at he
      change c.ι.app i ≫ m = zeroExtendLeg P up F s i
      rw [zeroExtendLeg,dite_eq_left hi,← he,Category.assoc,Iso.hom_inv_id_assoc]
    · exact (zeroExtendObj_zero P up F i hi).eq_of_src _ _

theorem zeroExtendFunctor_restrict_support : P.ι ⋙ zeroExtendFunctor P up F = F := by
  fapply CategoryTheory.Functor.ext
  · intro i
    exact zeroExtendObject_eq P F i.obj i.property
  · intro i j f
    exact dite_eq_left i.property

theorem zeroExtendFunctor_of_support (B : I ⥤ D) (hB : ∀ i, ¬ P i → B.obj i = 0) :
    zeroExtendFunctor P up (P.ι ⋙ B) = B := by
  have hObj (i : I) : (zeroExtendFunctor P up (P.ι ⋙ B)).obj i = B.obj i := by
    by_cases hi : P i
    · exact zeroExtendObject_eq P _ i hi
    · exact (zeroExtendObject_eq_zero P _ i hi).trans (hB i hi).symm
  fapply CategoryTheory.Functor.ext
  · exact hObj
  · intro i j f
    by_cases hi : P i
    · exact dite_eq_left hi
    · exact (zeroExtendObj_zero P up (P.ι ⋙ B) i hi).eq_of_src _ _

section Reindex

variable {J : Type*} [Category* J]

def zeroExtendLift (K : J ⥤ I) (Q : ObjectProperty J) (h : ∀ j, Q j → P (K.obj j)) :
    Q.FullSubcategory ⥤ P.FullSubcategory :=
  ObjectProperty.lift _ (Q.ι ⋙ K) (fun j => h j.obj j.property)

theorem zeroExtendFunctor_reindex (K : J ⥤ I) (Q : ObjectProperty J) (h : ∀ j, Q j ↔ P (K.obj j)) :
    K ⋙ zeroExtendFunctor P up F =
      zeroExtendFunctor Q (fun {i j} f hi => (h j).2 (up (K.map f) ((h i).1 hi)))
        (zeroExtendLift P K Q (fun j => (h j).1) ⋙ F) := by
  have hQ : Q = fun j => P (K.obj j) := funext (fun j => propext (h j))
  subst Q
  rfl

end Reindex

end ZeroExtension


section ConeAd

variable [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]
variable {k : ℤ} {S : SemiSimplexCategory}

theorem coneTop_property (S : SemiSimplexCategory) : coneFaceProperty S (projectiveAdTop (coneSimplex S)) := by
  refine ⟨Nat.zero_lt_succ _,?_⟩
  simp [projectiveAdTop]

theorem coneTop_image (S : SemiSimplexCategory) : (coneFaceEmbedding S).obj (projectiveAdTop S) =
    ⟨projectiveAdTop (coneSimplex S),coneTop_property S⟩ := by
  apply ObjectProperty.FullSubcategory.ext
  change Over.mk (coneSimplexMap (𝟙 S)) = Over.mk (𝟙 (coneSimplex S))
  rw [coneSimplexMap_id]

theorem coneTop_strip (S : SemiSimplexCategory) :
    coneFaceStripObj S ⟨projectiveAdTop (coneSimplex S),coneTop_property S⟩ = projectiveAdTop S :=
  (congrArg (coneFaceStripObj S) (coneTop_image S).symm).trans (coneFaceStripObj_cone S (projectiveAdTop S))

abbrev coneProperFaceProperty (S : SemiSimplexCategory) : ObjectProperty (properSimplexFaces (coneSimplex S)).FullSubcategory :=
  fun E => coneFaceProperty S E.obj

abbrev coneProperFaceLift (S : SemiSimplexCategory) :
    (coneProperFaceProperty S).FullSubcategory ⥤ (coneFaceProperty S).FullSubcategory :=
  ObjectProperty.lift _ ((coneProperFaceProperty S).ι ⋙ (properSimplexFaces (coneSimplex S)).ι) (fun E => E.property)

instance coneProperFaceLift_full (S : SemiSimplexCategory) : (coneProperFaceLift S).Full where
  map_surjective g := ⟨ObjectProperty.homMk (ObjectProperty.homMk g.hom),rfl⟩

instance coneProperFaceLift_faithful (S : SemiSimplexCategory) : (coneProperFaceLift S).Faithful where
  map_injective h := by
    apply ObjectProperty.hom_ext
    apply ObjectProperty.hom_ext
    exact congrArg (fun f => f.hom) h


instance coneFaceStripFunctor_isEquivalence (S : SemiSimplexCategory) : (coneFaceStripFunctor S).IsEquivalence :=
  (coneFaceEquivalence S).isEquivalence_inverse

instance coneFaceStripFunctor_full (S : SemiSimplexCategory) : (coneFaceStripFunctor S).Full :=
  (coneFaceEquivalence S).fullyFaithfulInverse.full
instance coneFaceStripFunctor_faithful (S : SemiSimplexCategory) : (coneFaceStripFunctor S).Faithful :=
  (coneFaceEquivalence S).fullyFaithfulInverse.faithful


abbrev coneProperStrip (S : SemiSimplexCategory) : (coneProperFaceProperty S).FullSubcategory ⥤
    (properSimplexFaces S).FullSubcategory :=
  ObjectProperty.lift _ (coneProperFaceLift S ⋙ coneFaceStripFunctor S) (fun E => by
    change (coneFaceStripObj S ((coneProperFaceLift S).obj E)).left.len < S.len
    have h := coneFaceStripObj_length S ((coneProperFaceLift S).obj E)
    have hp := E.obj.property
    change E.obj.obj.left.len < S.len+1 at hp
    change (coneFaceStripObj S ((coneProperFaceLift S).obj E)).left.len+1 = E.obj.obj.left.len at h
    omega)

instance coneProperStrip_full (S : SemiSimplexCategory) : (coneProperStrip S).Full := inferInstanceAs
  (ObjectProperty.lift _ (coneProperFaceLift S ⋙ coneFaceStripFunctor S) _).Full
instance coneProperStrip_faithful (S : SemiSimplexCategory) : (coneProperStrip S).Faithful := inferInstanceAs
  (ObjectProperty.lift _ (coneProperFaceLift S ⋙ coneFaceStripFunctor S) _).Faithful

instance coneProperStrip_essSurj (S : SemiSimplexCategory) : (coneProperStrip S).EssSurj where
  mem_essImage E := by
    let U : (properSimplexFaces (coneSimplex S)).FullSubcategory :=
      ⟨(coneFaceFunctor S).obj E.obj,by
        change E.obj.left.len+1 < S.len+1
        exact Nat.succ_lt_succ E.property⟩
    let V : (coneProperFaceProperty S).FullSubcategory := ⟨U,coneFaceFunctor_property S E.obj⟩
    refine ⟨V,⟨(properSimplexFaces S).isoMk (eqToIso ?_)⟩⟩
    change coneFaceStripObj S ((coneFaceEmbedding S).obj E.obj) = E.obj
    exact coneFaceStripObj_cone S E.obj

instance coneProperStrip_equivalence (S : SemiSimplexCategory) : (coneProperStrip S).IsEquivalence where

omit [HasFiniteBiproducts C] in
theorem coneAdChainTop_eq (A : ProjectiveAdData d k S) :
    (coneAdChain d A).obj (projectiveAdTop (coneSimplex S)) = A.chain.obj (projectiveAdTop S) :=
  (coneAdChain_eq d A _ (coneTop_property S)).trans (congrArg A.chain.obj (coneTop_strip S))

omit [HasFiniteBiproducts C] in
theorem coneAdData_pairing_zero (A : ProjectiveAdData d k S) (E : Over (coneSimplex S))
    (h : ¬ coneFaceProperty S E) : (coneAdData d A).pairing E = 0 := dite_eq_right h

omit [HasFiniteBiproducts C] in
theorem coneAdData_pairing_heq (A : ProjectiveAdData d k S) (E : Over (coneSimplex S))
    (h : coneFaceProperty S E) : HEq ((coneAdData d A).pairing E)
      (A.pairing (coneFaceStripObj S ⟨E,h⟩)) := by
  change HEq (dite (coneFaceProperty S E) _ _) _
  rw [dite_eq_left h]
  exact cast_heq _ _

omit [HasFiniteBiproducts C] in
theorem coneAdData_topPairing_heq (A : ProjectiveAdData d k S) :
    HEq ((coneAdData d A).pairing (projectiveAdTop (coneSimplex S))) (A.pairing (projectiveAdTop S)) := by
  exact (coneAdData_pairing_heq d A _ (coneTop_property S)).trans (by rw [coneTop_strip])

abbrev coneBoundarySupportFunctor (A : ProjectiveAdData d k S) :
    (coneProperFaceProperty S).FullSubcategory ⥤ ProjectiveChain (C:=C) :=
  coneProperStrip S ⋙ projectiveAdBoundaryDiagram d A

theorem coneProperFace_upward {S : SemiSimplexCategory} {E F : (properSimplexFaces (coneSimplex S)).FullSubcategory}
    (f : E ⟶ F) (h : coneProperFaceProperty S E) : coneProperFaceProperty S F :=
  coneFaceProperty_upward f.hom h

omit [HasFiniteBiproducts C] in
theorem coneAdBoundaryDiagram_eq (A : ProjectiveAdData d k S) :
    projectiveAdBoundaryDiagram d (coneAdData d A) =
      zeroExtendFunctor (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
        (coneBoundarySupportFunctor d A) := by
  rfl


abbrev coneAdBoundaryCocone (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A)) :
    Cocone (projectiveAdBoundaryDiagram d (coneAdData d A)) :=
  zeroExtendCocone (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
    (coneBoundarySupportFunctor d A) (c.whisker (coneProperStrip S))

abbrev coneAdBoundaryIsColimit (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (hc : IsColimit c) : IsColimit (coneAdBoundaryCocone d A c) :=
  zeroExtendCoconeIsColimit (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
    (coneBoundarySupportFunctor d A) (c.whisker (coneProperStrip S))
    ((CategoryTheory.Functor.Final.isColimitWhiskerEquiv (coneProperStrip S) c).symm hc)

omit [HasFiniteBiproducts C] in
theorem coneAdBoundaryLeg_nonzero (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (E : (properSimplexFaces (coneSimplex S)).FullSubcategory) (h : coneProperFaceProperty S E) :
    (coneAdBoundaryCocone d A c).ι.app E = eqToHom (coneAdChain_eq d A E.obj h) ≫
      c.ι.app ((coneProperStrip S).obj ⟨E,h⟩) := by
  change zeroExtendLeg _ _ _ _ E = _
  unfold zeroExtendLeg
  rw [dite_eq_left h]
  rfl

omit [HasFiniteBiproducts C] in
theorem coneAdBoundaryLeg_zero (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (E : (properSimplexFaces (coneSimplex S)).FullSubcategory) (h : ¬ coneProperFaceProperty S E) :
    (coneAdBoundaryCocone d A c).ι.app E = 0 := by
  change zeroExtendLeg _ _ _ _ E = _
  unfold zeroExtendLeg
  rw [dite_eq_right h]

theorem semiOver_hom_eq {T : SemiSimplexCategory} {E F : Over T} (f g : E ⟶ F) : f = g := by
  apply Over.OverMorphism.ext
  exact (cancel_mono F.hom).mp ((Over.w f).trans (Over.w g).symm)

omit [HasFiniteBiproducts C] in
theorem coneAdBoundaryDesc (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (hc : IsColimit c) :
    (coneAdBoundaryIsColimit d A c hc).desc (projectiveAdBoundaryCocone d (coneAdData d A)) ≫
      eqToHom (coneAdChainTop_eq d A) = hc.desc (projectiveAdBoundaryCocone d A) := by
  let c' := coneAdBoundaryCocone d A c
  let hc' := coneAdBoundaryIsColimit d A c hc
  apply hc'.hom_ext
  intro E
  rw [← Category.assoc,hc'.fac]
  by_cases h : coneProperFaceProperty S E
  · let g := projectiveAdTopInclusion E.obj
    have hTop := coneTop_property S
    let u := (coneFaceStripFunctor S).map (ObjectProperty.homMk (X:=⟨E.obj,h⟩) (Y:=⟨projectiveAdTop (coneSimplex S),hTop⟩) g)
    let v : (coneFaceStripObj S ⟨E.obj,h⟩) ⟶ projectiveAdTop S := projectiveAdTopInclusion _
    have hu : u ≫ eqToHom (coneTop_strip S) = v := semiOver_hom_eq _ _
    rw [coneAdBoundaryLeg_nonzero d A c E h,Category.assoc,hc.fac]
    change (coneAdChain d A).map g ≫ eqToHom (coneAdChainTop_eq d A) =
      eqToHom (coneAdChain_eq d A E.obj h) ≫ A.chain.map v
    change (coneAdChain d A).map g ≫ eqToHom ((coneAdChain_eq d A _ hTop).trans (congrArg A.chain.obj (coneTop_strip S))) = _
    rw [← eqToHom_trans (coneAdChain_eq d A _ hTop) (congrArg A.chain.obj (coneTop_strip S)),← Category.assoc]
    have hg := zeroExtendMap_nonzero (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
      (coneFaceStripFunctor S ⋙ A.chain) g h
    change (coneAdChain d A).map g ≫ eqToHom (coneAdChain_eq d A _ hTop) =
      eqToHom (coneAdChain_eq d A E.obj h) ≫ A.chain.map u at hg
    rw [hg,Category.assoc,← eqToHom_map A.chain (coneTop_strip S),← CategoryTheory.Functor.map_comp,hu]
  · exact (zeroExtendObj_zero (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
      (coneFaceStripFunctor S ⋙ A.chain) E.obj h).eq_of_src _ _

theorem coneOrderEmbedding_succAbove {m : ℕ} (i : Fin (m+2)) :
    coneOrderEmbedding (Fin.succAboveOrderEmb i) = Fin.succAboveOrderEmb i.castSucc := by
  ext j
  refine Fin.lastCases ?_ (fun a => ?_) j
  · rw [coneOrderEmbedding_last]
    exact congrArg Fin.val (Fin.succAbove_ne_last_last (Fin.castSucc_ne_last i)).symm
  · rw [coneOrderEmbedding_castSucc]
    change (i.succAbove a).val = (i.castSucc.succAbove a.castSucc).val
    by_cases h : a.castSucc < i
    · rw [Fin.succAbove_of_castSucc_lt _ _ h,
        Fin.succAbove_castSucc_of_lt _ _ h]
      rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
        Fin.succAbove_castSucc_of_le _ _ (le_of_not_gt h)]
      rfl


omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFacet_castSucc_image (S : SemiSimplexCategory) (h : 0 < S.len) (i : Fin (S.len+1)) :
    (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i.castSucc).obj =
      (coneFaceFunctor S).obj (projectiveAdFacet S h i).obj := by
  obtain ⟨m⟩ := S
  cases m with
  | zero => exact (Nat.not_lt_zero 0 h).elim
  | succ m =>
    change Over.mk (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i.castSucc)) =
      Over.mk (coneSimplexMap (SemiSimplexCategory.homEquiv.symm (Fin.succAboveOrderEmb i)))
    congr 1
    apply SemiSimplexCategory.hom_ext
    rw [coneSimplexMap,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact (coneOrderEmbedding_succAbove i).symm

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFacet_castSucc_property (S : SemiSimplexCategory) (h : 0 < S.len) (i : Fin (S.len+1)) :
    coneProperFaceProperty S (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i.castSucc) := by
  change coneFaceProperty S (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i.castSucc).obj
  rw [coneFacet_castSucc_image S h i]
  exact coneFaceFunctor_property S _

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFacet_castSucc_strip (S : SemiSimplexCategory) (h : 0 < S.len) (i : Fin (S.len+1)) :
    (coneProperStrip S).obj ⟨projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i.castSucc,
      coneFacet_castSucc_property S h i⟩ = projectiveAdFacet S h i := by
  apply ObjectProperty.FullSubcategory.ext
  change coneFaceStripObj S ⟨(projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i.castSucc).obj,_⟩ = _
  have he : (⟨(projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i.castSucc).obj,
      coneFacet_castSucc_property S h i⟩ : (coneFaceProperty S).FullSubcategory) =
      (coneFaceEmbedding S).obj (projectiveAdFacet S h i).obj :=
    ObjectProperty.FullSubcategory.ext (coneFacet_castSucc_image S h i)
  exact (congrArg (coneFaceStripObj S) he).trans (coneFaceStripObj_cone S _)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFacet_last_zero (S : SemiSimplexCategory) :
    ¬ coneProperFaceProperty S (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) (Fin.last (S.len+1))) := by
  intro h
  have he := h.2
  change (Fin.last (S.len+1)).succAbove (Fin.last S.len) = Fin.last (S.len+1) at he
  rw [Fin.succAbove_last] at he
  exact Fin.castSucc_ne_last _ he

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem quasiSymmetricPush_heq {X X' Y : ProjectiveChain (C:=C)} {r r' : ℤ}
    (hX : X = X') (hr : r = r') {f : X ⟶ Y} {g : X' ⟶ Y} (hf : HEq f g)
    {p : QuasiSymmetricStructure d X r} {q : QuasiSymmetricStructure d X' r'} (hp : HEq p q) :
    HEq (quasiSymmetricPush d f r p) (quasiSymmetricPush d g r' q) := by
  subst X'
  subst r'
  cases eq_of_heq hf
  cases eq_of_heq hp
  rfl

theorem eqToHom_comp_heq {D : Type*} [Category* D] {X Y Z : D} (h : X=Y) (f : Y ⟶ Z) : HEq (eqToHom h ≫ f) f := by
  subst Y
  simp

theorem dependentValue_heq {T : Type*} {V : T → Sort*} (f : ∀ t, V t) {x y : T} (h : x = y) : HEq (f x) (f y) := by
  subst y
  rfl


omit [HasFiniteBiproducts C] in
theorem coneFacet_castSucc_term_heq (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (h : 0 < S.len) (i : Fin (S.len+1)) :
    HEq (projectiveAdBoundaryFacetTerm d (coneAdData d A) (coneAdBoundaryCocone d A c)
      (Nat.zero_lt_succ _) i.castSucc) (projectiveAdBoundaryFacetTerm d A c h i) := by
  let E := projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i.castSucc
  let F := projectiveAdFacet S h i
  have hE : coneProperFaceProperty S E := coneFacet_castSucc_property S h i
  have hF : (coneProperStrip S).obj ⟨E,hE⟩ = F := coneFacet_castSucc_strip S h i
  have hStrip : coneFaceStripObj S ⟨E.obj,hE⟩ = F.obj := congrArg ObjectProperty.FullSubcategory.obj hF
  have hX := (coneAdChain_eq d A E.obj hE).trans (congrArg A.chain.obj hStrip)
  have hr : ((E.obj.left.len : ℤ)-(k+1)) = ((F.obj.left.len : ℤ)-k) := by
    have hdim := coneAdDegree_eq (k:=k) E.obj hE
    rw [hStrip] at hdim
    exact hdim.symm
  have hLeg : HEq ((coneAdBoundaryCocone d A c).ι.app E) (c.ι.app F) := by
    rw [coneAdBoundaryLeg_nonzero d A c E hE]
    exact (eqToHom_comp_heq (coneAdChain_eq d A E.obj hE) (c.ι.app ((coneProperStrip S).obj ⟨E,hE⟩))).trans
      (dependentValue_heq c.ι.app hF)
  have hp : HEq ((coneAdData d A).pairing E.obj) (A.pairing F.obj) :=
    (coneAdData_pairing_heq d A E.obj hE).trans (dependentValue_heq A.pairing hStrip)
  exact (cast_heq _ _).trans ((quasiSymmetricPush_heq d hX hr hLeg hp).trans (cast_heq _ _).symm)

omit [HasFiniteBiproducts C] in
theorem coneFacet_zero_term (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (i : Fin (S.len+2)) (h : ¬ coneProperFaceProperty S (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i)) :
    projectiveAdBoundaryFacetTerm d (coneAdData d A) (coneAdBoundaryCocone d A c) (Nat.zero_lt_succ _) i = 0 := by
  unfold projectiveAdBoundaryFacetTerm
  rw [coneAdData_pairing_zero d A _ h]
  rw [map_zero,quasiSymmetricCast_zero]
  have he := projectiveAdFacet_length (coneSimplex S) (Nat.zero_lt_succ S.len) i
  omega

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem quasiSymmetricSum_heq {ι : Type*} [Fintype ι] (X : ProjectiveChain (C:=C)) {r r' : ℤ}
    (h : r = r') {f : ι → QuasiSymmetricStructure d X r} {g : ι → QuasiSymmetricStructure d X r'}
    (hf : ∀ i, HEq (f i) (g i)) : HEq (∑ i,f i) (∑ i,g i) := by
  subst r'
  exact heq_of_eq (Finset.sum_congr rfl fun i _ => eq_of_heq (hf i))

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem quasiSymmetricSmul_heq (X : ProjectiveChain (C:=C)) {r r' : ℤ} (h : r = r')
    (a : ℤ) {p : QuasiSymmetricStructure d X r} {q : QuasiSymmetricStructure d X r'}
    (hp : HEq p q) : HEq (a • p) (a • q) := by
  subst r'
  cases eq_of_heq hp
  rfl

omit [HasFiniteBiproducts C] in
theorem coneAdBoundaryPairing_heq (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A)) :
    HEq (projectiveAdBoundaryPairing d (coneAdData d A) (coneAdBoundaryCocone d A c))
      (projectiveAdBoundaryPairing d A c) := by
  have hdim : ((coneSimplex S).len : ℤ)-(k+1)-1 = (S.len : ℤ)-k-1 := by change ((S.len+1 : ℕ):ℤ)-(k+1)-1 = _; omega
  by_cases h : 0 < S.len
  · unfold projectiveAdBoundaryPairing
    rw [dite_eq_left (Nat.zero_lt_succ S.len),dite_eq_left h,Fin.sum_univ_castSucc]
    rw [coneFacet_zero_term d A c _ (coneFacet_last_zero S),smul_zero,add_zero]
    apply quasiSymmetricSum_heq d c.pt hdim
    intro i
    exact quasiSymmetricSmul_heq d c.pt hdim (orientationSign (i.val:ℤ)) (coneFacet_castSucc_term_heq d A c h i)
  · have hz : S.len = 0 := Nat.eq_zero_of_not_pos h
    unfold projectiveAdBoundaryPairing
    rw [dite_eq_left (Nat.zero_lt_succ S.len),dite_eq_right h]
    have he : ∑ i : Fin (S.len+2), orientationSign (i.val:ℤ) • projectiveAdBoundaryFacetTerm d (coneAdData d A)
        (coneAdBoundaryCocone d A c) (Nat.zero_lt_succ _) i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : ¬ coneProperFaceProperty S (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i) := by
        intro hi
        have hh := projectiveAdFacet_length (coneSimplex S) (Nat.zero_lt_succ _) i
        change (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i).obj.left.len+1 = S.len+1 at hh
        have hpos := hi.1
        change 0 < (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i).obj.left.len at hpos
        omega
      rw [coneFacet_zero_term d A c i hi,smul_zero]
    rw [he]
    exact (cast_heq (congrArg (QuasiSymmetricStructure d c.pt) hdim) (0 : QuasiSymmetricStructure d c.pt _)).symm.trans
      (heq_of_eq (quasiSymmetricCast_zero d c.pt hdim))


def relativeSymmetricTransport {X Y Y' : ProjectiveChain (C:=C)} {f : X ⟶ Y} {g : X ⟶ Y'}
    {n n' : ℤ} (hY : Y = Y') (hf : HEq f g) (hn : n = n')
    (p : RelativeSymmetricStructure d f n) : RelativeSymmetricStructure d g n' := by
  subst Y'
  cases eq_of_heq hf
  subst n'
  exact p

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem relativeSymmetricTransport_boundary {X Y Y' : ProjectiveChain (C:=C)} {f : X ⟶ Y} {g : X ⟶ Y'}
    {n n' : ℤ} (hY : Y = Y') (hf : HEq f g) (hn : n = n')
    (p : RelativeSymmetricStructure d f n) :
    HEq (quasiOfSymmetric d (relativeSymmetricTransport d hY hf hn p).boundaryStructure)
      (quasiOfSymmetric d p.boundaryStructure) := by
  subst Y'
  cases eq_of_heq hf
  subst n'
  rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem relativeSymmetricTransport_pairing {X Y Y' : ProjectiveChain (C:=C)} {f : X ⟶ Y} {g : X ⟶ Y'}
    {n n' : ℤ} (hY : Y = Y') (hf : HEq f g) (hn : n = n')
    (p : RelativeSymmetricStructure d f n) :
    HEq (quasiOfRelative d (relativeSymmetricTransport d hY hf hn p)) (quasiOfRelative d p) := by
  subst Y'
  cases eq_of_heq hf
  subst n'
  rfl

omit [HasZeroObject (Karoubi C)] in
theorem relativeSymmetricTransport_nondegenerate {X Y Y' : ProjectiveChain (C:=C)} {f : X ⟶ Y} {g : X ⟶ Y'}
    {n n' : ℤ} (hY : Y = Y') (hf : HEq f g) (hn : n = n')
    (p : RelativeSymmetricStructure d f n) (hp : relativeSymmetricNondegenerate d p) :
    relativeSymmetricNondegenerate d (relativeSymmetricTransport d hY hf hn p) := by
  subst Y'
  cases eq_of_heq hf
  subst n'
  exact hp

theorem comp_eqToHom_heq {D : Type*} [Category* D] {X Y Z : D} (f : X ⟶ Y) (h : Y=Z) : HEq (f ≫ eqToHom h) f := by
  subst Z
  simp

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem splitMonoComponents_transport {X Y Y' : ProjectiveChain (C:=C)} {f : X ⟶ Y} {g : X ⟶ Y'}
    (hY : Y = Y') (hf : HEq f g) (hs : ∀ i, IsSplitMono (f.f i)) : ∀ i, IsSplitMono (g.f i) := by
  subst Y'
  cases eq_of_heq hf
  exact hs

theorem coneAdTopPoincare (A : ProjectiveAdData d k S) (hA : projectiveAdTopPoincare d A) :
    projectiveAdTopPoincare d (coneAdData d A) := by
  obtain ⟨c,hc,hcBound,hs,p,hBoundary,hPair,hND⟩ := hA
  let c' := coneAdBoundaryCocone d A c
  let hc' := coneAdBoundaryIsColimit d A c hc
  let f := hc.desc (projectiveAdBoundaryCocone d A)
  let f' := hc'.desc (projectiveAdBoundaryCocone d (coneAdData d A))
  have hY := (coneAdChainTop_eq d A).symm
  have hf : HEq f f' := (heq_of_eq (coneAdBoundaryDesc d A c hc).symm).trans
    (comp_eqToHom_heq f' (coneAdChainTop_eq d A))
  have hn : (S.len : ℤ)-k = ((coneSimplex S).len : ℤ)-(k+1) := by change _ = ((S.len+1 : ℕ):ℤ)-(k+1); omega
  let q := relativeSymmetricTransport d hY hf hn p
  refine ⟨c',hc',hcBound,splitMonoComponents_transport hY hf hs,q,?_,?_,?_⟩
  · exact eq_of_heq ((relativeSymmetricTransport_boundary d hY hf hn p).trans
      ((heq_of_eq hBoundary).trans (coneAdBoundaryPairing_heq d A c).symm))
  · exact eq_of_heq ((relativeSymmetricTransport_pairing d hY hf hn p).trans
      ((heq_of_eq hPair).trans (coneAdData_topPairing_heq d A).symm))
  · exact relativeSymmetricTransport_nondegenerate d hY hf hn p hND


omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFaceProperty_map_cone_iff {T : SemiSimplexCategory} (f : T ⟶ S) (E : Over (coneSimplex T)) :
    coneFaceProperty S ((Over.map (coneSimplexMap f)).obj E) ↔ coneFaceProperty T E := by
  let e := SemiSimplexCategory.homEquiv E.hom
  let u := coneOrderEmbedding (SemiSimplexCategory.homEquiv f)
  have he := SemiSimplexCategory.homEquiv_comp E.hom (coneSimplexMap f)
  have h' : SemiSimplexCategory.homEquiv ((Over.map (coneSimplexMap f)).obj E).hom = e.trans u := he
  unfold coneFaceProperty
  rw [h']
  change (0 < E.left.len ∧ u (e (Fin.last E.left.len)) = Fin.last (S.len+1)) ↔
    (0 < E.left.len ∧ e (Fin.last E.left.len) = Fin.last (T.len+1))
  rw [← coneOrderEmbedding_last (SemiSimplexCategory.homEquiv f)]
  exact and_congr_right (fun _ => u.injective.eq_iff)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFaceFunctor_obj_injective (S : SemiSimplexCategory) : Function.Injective (coneFaceFunctor S).obj := by
  intro E F h
  have he : (coneFaceEmbedding S).obj E = (coneFaceEmbedding S).obj F := ObjectProperty.FullSubcategory.ext h
  exact (coneFaceStripObj_cone S E).symm.trans ((congrArg (coneFaceStripObj S) he).trans (coneFaceStripObj_cone S F))

abbrev coneFaceMapLift {T : SemiSimplexCategory} (f : T ⟶ S) :
    (coneFaceProperty T).FullSubcategory ⥤ (coneFaceProperty S).FullSubcategory :=
  zeroExtendLift (coneFaceProperty S) (Over.map (coneSimplexMap f)) (coneFaceProperty T)
    (fun E => (coneFaceProperty_map_cone_iff f E).2)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFaceStrip_map_obj {T : SemiSimplexCategory} (f : T ⟶ S) (E : (coneFaceProperty T).FullSubcategory) :
    coneFaceStripObj S ((coneFaceMapLift f).obj E) = (Over.map f).obj (coneFaceStripObj T E) := by
  apply coneFaceFunctor_obj_injective S
  rw [coneFaceStripObj_image S ((coneFaceMapLift f).obj E)]
  calc
    _ = (Over.map (coneSimplexMap f)).obj ((coneFaceFunctor T).obj (coneFaceStripObj T E)) :=
      congrArg (Over.map (coneSimplexMap f)).obj (coneFaceStripObj_image T E).symm
    _ = _ := by
      change Over.mk (coneSimplexMap (coneFaceStripObj T E).hom ≫ coneSimplexMap f) =
        Over.mk (coneSimplexMap ((coneFaceStripObj T E).hom ≫ f))
      rw [coneSimplexMap_comp]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFaceStrip_natural {T : SemiSimplexCategory} (f : T ⟶ S) :
    coneFaceMapLift f ⋙ coneFaceStripFunctor S = coneFaceStripFunctor T ⋙ Over.map f := by
  fapply CategoryTheory.Functor.ext
  · intro E
    exact coneFaceStrip_map_obj f E
  · intro E F g
    exact semiOver_hom_eq _ _

omit [HasFiniteBiproducts C] in
theorem coneAdData_restrict_chain {T : SemiSimplexCategory} (A : ProjectiveAdData d k S) (f : T ⟶ S) :
    ((coneAdData d A).restrict d (coneSimplexMap f)).chain = (coneAdData d (A.restrict d f)).chain := by
  calc
    _ = Over.map (coneSimplexMap f) ⋙ coneAdChain d A := rfl
    _ = zeroExtendFunctor (coneFaceProperty T) (fun g h => coneFaceProperty_upward g h)
        (coneFaceMapLift f ⋙ coneFaceStripFunctor S ⋙ A.chain) :=
      zeroExtendFunctor_reindex _ _ _ _ _ (fun E => (coneFaceProperty_map_cone_iff f E).symm)
    _ = _ := by
      change zeroExtendFunctor _ _ ((coneFaceMapLift f ⋙ coneFaceStripFunctor S) ⋙ A.chain) = _
      rw [coneFaceStrip_natural]
      rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem projectiveAdData_ext_heq {T : SemiSimplexCategory} {l : ℤ} {A B : ProjectiveAdData d l T}
    (h : A.chain = B.chain) (hp : ∀ E, HEq (A.pairing E) (B.pairing E)) : A = B := by
  rcases A with ⟨F,p⟩
  rcases B with ⟨G,q⟩
  cases h
  have hEq : p = q := funext (fun E => eq_of_heq (hp E))
  cases hEq
  rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem projectiveAdData_restrict_pairing_heq {T : SemiSimplexCategory} (A : ProjectiveAdData d k S) (f : T ⟶ S)
    (E : Over T) : HEq ((A.restrict d f).pairing E) (A.pairing ((Over.map f).obj E)) := by
  change HEq (cast (congrArg (QuasiSymmetricStructure d (A.chain.obj ((Over.map f).obj E)))
    (show (((Over.map f).obj E).left.len : ℤ)-k = (E.left.len : ℤ)-k from rfl))
    (A.pairing ((Over.map f).obj E))) _
  exact cast_heq _ _

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem quasiSymmetricZero_heq {X Y : ProjectiveChain (C:=C)} {r r' : ℤ} (hX : X=Y) (hr : r=r') :
    HEq (0 : QuasiSymmetricStructure d X r) (0 : QuasiSymmetricStructure d Y r') := by
  subst Y
  subst r'
  rfl

omit [HasFiniteBiproducts C] in
theorem coneAdData_restrict_cone {T : SemiSimplexCategory} (A : ProjectiveAdData d k S) (f : T ⟶ S) :
    (coneAdData d A).restrict d (coneSimplexMap f) = coneAdData d (A.restrict d f) := by
  have hChain := coneAdData_restrict_chain d A f
  apply projectiveAdData_ext_heq d hChain
  intro E
  by_cases h : coneFaceProperty T E
  · have h' := (coneFaceProperty_map_cone_iff f E).2 h
    have he := coneFaceStrip_map_obj f (⟨E,h⟩ : (coneFaceProperty T).FullSubcategory)
    exact (projectiveAdData_restrict_pairing_heq d (coneAdData d A) _ E).trans
      ((coneAdData_pairing_heq d A _ h').trans ((dependentValue_heq A.pairing he).trans
        ((projectiveAdData_restrict_pairing_heq d A f (coneFaceStripObj T ⟨E,h⟩)).symm.trans
          (coneAdData_pairing_heq d (A.restrict d f) E h).symm)))
  · have h' : ¬ coneFaceProperty S ((Over.map (coneSimplexMap f)).obj E) :=
      fun he => h ((coneFaceProperty_map_cone_iff f E).1 he)
    have h₀ : ((coneAdData d A).restrict d (coneSimplexMap f)).pairing E = 0 := by
      change cast (congrArg (QuasiSymmetricStructure d _) (show _ = _ from rfl)) ((coneAdData d A).pairing ((Over.map (coneSimplexMap f)).obj E)) = 0
      rw [coneAdData_pairing_zero d A _ h',quasiSymmetricCast_zero]
      rfl
    have h₁ := coneAdData_pairing_zero d (A.restrict d f) E h
    exact (heq_of_eq h₀).trans ((quasiSymmetricZero_heq d (congrArg (fun F => F.obj E) hChain) rfl).trans (heq_of_eq h₁).symm)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneAdFace_of_not_coneTop {T : SemiSimplexCategory} {f : T ⟶ coneSimplex S}
    (h : ¬ coneFaceProperty S (Over.mk f)) (E : Over T) :
    ¬ coneFaceProperty S ((Over.map f).obj E) := by
  intro hE
  exact h (coneFaceProperty_upward (Over.homMk E.hom (by rfl)) hE)

omit [HasFiniteBiproducts C] in
theorem coneAdData_restrict_zero {T : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (f : T ⟶ coneSimplex S) (h : ¬ coneFaceProperty S (Over.mk f)) :
    (coneAdData d A).restrict d f = zeroProjectiveAdData d (k+1) T := by
  have hObj (E : Over T) : ((coneAdData d A).restrict d f).chain.obj E = 0 :=
    zeroExtendObject_eq_zero _ _ _ (coneAdFace_of_not_coneTop h E)
  have hChain : ((coneAdData d A).restrict d f).chain = (zeroProjectiveAdData d (k+1) T).chain := by
    fapply CategoryTheory.Functor.ext
    · exact hObj
    · intro E F g
      have hz : IsZero (((coneAdData d A).restrict d f).chain.obj E) := by rw [hObj]; exact isZero_zero _
      exact hz.eq_of_src _ _
  apply projectiveAdData_ext_heq d hChain
  intro E
  have h₀ : ((coneAdData d A).restrict d f).pairing E = 0 := by
    change cast (congrArg (QuasiSymmetricStructure d _) (show _ = _ from rfl))
      ((coneAdData d A).pairing ((Over.map f).obj E)) = 0
    rw [coneAdData_pairing_zero d A _ (coneAdFace_of_not_coneTop h E),quasiSymmetricCast_zero]
    rfl
  exact (heq_of_eq h₀).trans (quasiSymmetricZero_heq d (hObj E) rfl)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneAdFace_as_cone {T : SemiSimplexCategory} (f : T ⟶ coneSimplex S)
    (h : coneFaceProperty S (Over.mk f)) :
    ∃ (U : SemiSimplexCategory) (u : U ⟶ S) (hT : T = coneSimplex U),
      f = eqToHom hT ≫ coneSimplexMap u := by
  obtain ⟨m⟩ := T
  cases m with
  | zero => exact (Nat.not_lt_zero 0 h.1).elim
  | succ m =>
    let u : ⦋m⦌ₛ ⟶ S := SemiSimplexCategory.homEquiv.symm
      (stripLastOrderEmbedding (SemiSimplexCategory.homEquiv f) h.2)
    refine ⟨⦋m⦌ₛ,u,rfl,?_⟩
    rw [eqToHom_refl,Category.id_comp]
    apply SemiSimplexCategory.hom_ext
    simp only [u,coneSimplexMap,Equiv.apply_symm_apply,cone_stripLastOrderEmbedding]

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem splitMonoComponents_transport₂ {X X' Y Y' : ProjectiveChain (C:=C)} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hX : X = X') (hY : Y = Y') (hf : HEq f g) (hs : ∀ i, IsSplitMono (f.f i)) :
    ∀ i, IsSplitMono (g.f i) := by
  subst X'
  exact splitMonoComponents_transport hY hf hs

theorem coneAdData_isAd (A : ProjectiveAdData d k S) (hA : A.IsAd d) :
    (coneAdData d A).IsAd d := by
  refine ⟨?_,?_,?_⟩
  · intro E
    by_cases h : coneFaceProperty S E
    · change boundedProjectiveChain ((coneAdChain d A).obj E)
      rw [coneAdChain_eq d A E h]
      exact hA.1 _
    · change boundedProjectiveChain (zeroExtendObject (coneFaceProperty S) (coneFaceStripFunctor S ⋙ A.chain) E)
      rw [zeroExtendObject_eq_zero _ _ E h]
      exact projectiveZeroChain_bounded
  · intro E F f i
    by_cases h : coneFaceProperty S E
    · let hF := coneFaceProperty_upward f h
      let u := (coneFaceStripFunctor S).map (ObjectProperty.homMk (X:=⟨E,h⟩) (Y:=⟨F,hF⟩) f)
      have he := zeroExtendMap_nonzero (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
        (coneFaceStripFunctor S ⋙ A.chain) f h
      change (coneAdChain d A).map f ≫ eqToHom (coneAdChain_eq d A F hF) =
        eqToHom (coneAdChain_eq d A E h) ≫ A.chain.map u at he
      have hh : HEq (A.chain.map u) ((coneAdChain d A).map f) :=
        (eqToHom_comp_heq (coneAdChain_eq d A E h) (A.chain.map u)).symm.trans
          ((heq_of_eq he.symm).trans (comp_eqToHom_heq ((coneAdChain d A).map f) (coneAdChain_eq d A F hF)))
      exact splitMonoComponents_transport₂ (coneAdChain_eq d A E h).symm (coneAdChain_eq d A F hF).symm hh
        (hA.2.1 _ _ u) i
    · have hz : IsZero ((coneAdData d A).chain.obj E) :=
        zeroExtendObj_zero (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
          (coneFaceStripFunctor S ⋙ A.chain) E h
      exact ⟨⟨0,((HomologicalComplex.eval _ _ i).map_isZero hz).eq_of_src _ _⟩⟩
  · intro T f
    by_cases h : coneFaceProperty S (Over.mk f)
    · obtain ⟨U,u,hT,hu⟩ := coneAdFace_as_cone f h
      subst T
      rw [eqToHom_refl,Category.id_comp] at hu
      rw [hu,coneAdData_restrict_cone]
      exact coneAdTopPoincare d (A.restrict d u) (hA.2.2 U u)
    · rw [coneAdData_restrict_zero d A f h]
      exact zeroProjectiveAdTopPoincare d (k+1) T

def coneProjectiveAd (A : ProjectiveAd d k S) : ProjectiveAd d (k+1) (coneSimplex S) :=
  ⟨coneAdData d A.val,coneAdData_isAd d A.val A.property⟩

theorem coneProjectiveAd_restrict_cone {T : SemiSimplexCategory} (A : ProjectiveAd d k S) (f : T ⟶ S) :
    projectiveAdRestriction d (coneSimplexMap f) (coneProjectiveAd d A) =
      coneProjectiveAd d (projectiveAdRestriction d f A) :=
  Subtype.ext (coneAdData_restrict_cone d A.val f)

theorem coneProjectiveAd_restrict_zero {T : SemiSimplexCategory} (A : ProjectiveAd d k S)
    (f : T ⟶ coneSimplex S) (h : ¬ coneFaceProperty S (Over.mk f)) :
    projectiveAdRestriction d f (coneProjectiveAd d A) = zeroProjectiveAd d (k+1) T :=
  Subtype.ext (coneAdData_restrict_zero d A.val f h)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneBase_not_property (S : SemiSimplexCategory) : ¬ coneFaceProperty S (Over.mk (coneBase S)) := by
  intro h
  have he := h.2
  change (SemiSimplexCategory.homEquiv (coneBase S)) (Fin.last S.len) = Fin.last (S.len+1) at he
  rw [coneBase,Equiv.apply_symm_apply] at he
  exact Fin.castSucc_ne_last _ he

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneApex_not_property (S : SemiSimplexCategory) : ¬ coneFaceProperty S (Over.mk (coneApex S)) :=
  fun h => Nat.not_lt_zero 0 h.1

theorem coneProjectiveAd_base (A : ProjectiveAd d k S) :
    projectiveAdRestriction d (coneBase S) (coneProjectiveAd d A) = zeroProjectiveAd d (k+1) S :=
  coneProjectiveAd_restrict_zero d A (coneBase S) (coneBase_not_property S)

theorem coneProjectiveAd_apex (A : ProjectiveAd d k S) :
    projectiveAdRestriction d (coneApex S) (coneProjectiveAd d A) = zeroProjectiveAd d (k+1) ⦋0⦌ₛ :=
  coneProjectiveAd_restrict_zero d A (coneApex S) (coneApex_not_property S)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneBase_natural {T : SemiSimplexCategory} (f : T ⟶ S) :
    coneBase T ≫ coneSimplexMap f = f ≫ coneBase S := by
  apply SemiSimplexCategory.hom_ext
  ext i
  simp only [SemiSimplexCategory.homEquiv_comp,coneBase,coneSimplexMap,Equiv.apply_symm_apply]
  exact congrArg Fin.val (coneOrderEmbedding_castSucc (SemiSimplexCategory.homEquiv f) i)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneApex_natural {T : SemiSimplexCategory} (f : T ⟶ S) :
    coneApex T ≫ coneSimplexMap f = coneApex S := by
  apply SemiSimplexCategory.hom_ext
  ext i
  simp only [SemiSimplexCategory.homEquiv_comp,coneApex,coneSimplexMap,Equiv.apply_symm_apply]
  exact congrArg Fin.val (coneOrderEmbedding_last (SemiSimplexCategory.homEquiv f))

omit [HasZeroObject (Karoubi C)] in
theorem projectiveAdRestriction_comp {T U : SemiSimplexCategory} (f : U ⟶ T) (g : T ⟶ S)
    (A : ProjectiveAd d k S) :
    projectiveAdRestriction d f (projectiveAdRestriction d g A) = projectiveAdRestriction d (f ≫ g) A :=
  Subtype.ext (ProjectiveAdData.restrict_comp d A.val f g)

def ProjectiveLoopAd (k : ℤ) (S : SemiSimplexCategory) :=
  {A : ProjectiveAd d k (coneSimplex S) //
    projectiveAdRestriction d (coneBase S) A = zeroProjectiveAd d k S ∧
    projectiveAdRestriction d (coneApex S) A = zeroProjectiveAd d k ⦋0⦌ₛ}

def projectiveLoopAdRestriction {T : SemiSimplexCategory} (f : T ⟶ S) :
    ProjectiveLoopAd d k S → ProjectiveLoopAd d k T := fun A => by
  refine ⟨projectiveAdRestriction d (coneSimplexMap f) A.val,?_⟩
  constructor
  · rw [projectiveAdRestriction_comp,coneBase_natural,← projectiveAdRestriction_comp,A.property.1,
      zeroProjectiveAd_restrict]
  · rw [projectiveAdRestriction_comp,coneApex_natural,A.property.2]

def projectiveCobordismLoopLevel (k : ℤ) : SemiSimplexCategoryᵒᵖ ⥤ Type (max u v) where
  obj S := ProjectiveLoopAd d k S.unop
  map f := TypeCat.ofHom (projectiveLoopAdRestriction d f.unop)
  map_id S := ConcreteCategory.hom_ext _ _ (fun A => by
    apply Subtype.ext
    apply Subtype.ext
    change A.val.val.restrict d (coneSimplexMap (𝟙 S.unop)) = A.val.val
    rw [coneSimplexMap_id,ProjectiveAdData.restrict_id])
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun A => by
    apply Subtype.ext
    change projectiveAdRestriction d (coneSimplexMap (g.unop ≫ f.unop)) A.val =
      projectiveAdRestriction d (coneSimplexMap g.unop) (projectiveAdRestriction d (coneSimplexMap f.unop) A.val)
    rw [coneSimplexMap_comp,projectiveAdRestriction_comp])

def projectiveCobordismSuspension (k : ℤ) :
    projectiveCobordismLevel d k ⟶ projectiveCobordismLoopLevel d (k+1) where
  app _ := TypeCat.ofHom fun A => ⟨coneProjectiveAd d A,coneProjectiveAd_base d A,coneProjectiveAd_apex d A⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (fun A => Subtype.ext (coneProjectiveAd_restrict_cone d A f.unop).symm)

abbrev coneBoundaryRestrictedCocone (A : ProjectiveAdData d k S)
    (c : Cocone (projectiveAdBoundaryDiagram d (coneAdData d A))) :
    Cocone (coneBoundarySupportFunctor d A) :=
  zeroExtendRestrictCocone (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
    (coneBoundarySupportFunctor d A) c

abbrev coneBoundaryContractedCocone (A : ProjectiveAdData d k S)
    (c : Cocone (projectiveAdBoundaryDiagram d (coneAdData d A))) :
    Cocone (projectiveAdBoundaryDiagram d A) :=
  CategoryTheory.Functor.Final.extendCocone.obj (coneBoundaryRestrictedCocone d A c)

def coneBoundaryContractedIsColimit (A : ProjectiveAdData d k S)
    (c : Cocone (projectiveAdBoundaryDiagram d (coneAdData d A))) (hc : IsColimit c) :
    IsColimit (coneBoundaryContractedCocone d A c) :=
  (CategoryTheory.Functor.Final.isColimitExtendCoconeEquiv (coneProperStrip S) (coneBoundaryRestrictedCocone d A c)).symm
    (zeroExtendRestrictCoconeIsColimit (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
      (coneBoundarySupportFunctor d A) c hc)

omit [HasFiniteBiproducts C] in
theorem coneBoundaryContracted_leg (A : ProjectiveAdData d k S)
    (c : Cocone (projectiveAdBoundaryDiagram d (coneAdData d A)))
    (E : (properSimplexFaces (coneSimplex S)).FullSubcategory) :
    (coneAdBoundaryCocone d A (coneBoundaryContractedCocone d A c)).ι.app E = c.ι.app E := by
  by_cases h : coneProperFaceProperty S E
  · let V : (coneProperFaceProperty S).FullSubcategory := ⟨E,h⟩
    rw [coneAdBoundaryLeg_nonzero d A _ E h]
    have he : (coneBoundaryContractedCocone d A c).ι.app ((coneProperStrip S).obj V) =
        (coneBoundaryRestrictedCocone d A c).ι.app V := by
      exact CategoryTheory.Functor.Final.colimit_cocone_comp_aux (coneBoundaryRestrictedCocone d A c) V
    rw [he]
    change eqToHom (coneAdChain_eq d A E.obj h) ≫
      eqToHom (coneAdChain_eq d A E.obj h).symm ≫ c.ι.app E = c.ι.app E
    rw [eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  · exact (zeroExtendObj_zero (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
      (coneBoundarySupportFunctor d A) E h).eq_of_src _ _

omit [HasFiniteBiproducts C] in
theorem coneBoundaryContracted_pairing (A : ProjectiveAdData d k S)
    (c : Cocone (projectiveAdBoundaryDiagram d (coneAdData d A))) :
    projectiveAdBoundaryPairing d (coneAdData d A) (coneAdBoundaryCocone d A (coneBoundaryContractedCocone d A c)) =
      projectiveAdBoundaryPairing d (coneAdData d A) c := by
  unfold projectiveAdBoundaryPairing
  split_ifs with h
  · apply Finset.sum_congr rfl
    intro i _
    change orientationSign (i.val : ℤ) • cast _ (quasiSymmetricPush d
      ((coneAdBoundaryCocone d A (coneBoundaryContractedCocone d A c)).ι.app
        (projectiveAdFacet (coneSimplex S) h i)) _ _) =
      orientationSign (i.val : ℤ) • cast _ (quasiSymmetricPush d (c.ι.app (projectiveAdFacet (coneSimplex S) h i)) _ _)
    rw [coneBoundaryContracted_leg]
    rfl
  · rfl

theorem coneAdTopPoincare_reflect (A : ProjectiveAdData d k S) (hA : projectiveAdTopPoincare d (coneAdData d A)) :
    projectiveAdTopPoincare d A := by
  obtain ⟨c',hc',hcBound,hs,p,hBoundary,hPair,hND⟩ := hA
  let c := coneBoundaryContractedCocone d A c'
  let hc := coneBoundaryContractedIsColimit d A c' hc'
  let hc'' := coneAdBoundaryIsColimit d A c hc
  let f := hc.desc (projectiveAdBoundaryCocone d A)
  let f' := hc'.desc (projectiveAdBoundaryCocone d (coneAdData d A))
  have he : hc''.desc (projectiveAdBoundaryCocone d (coneAdData d A)) = f' := by
    apply hc'.hom_ext
    intro E
    rw [← coneBoundaryContracted_leg d A c' E]
    change (coneAdBoundaryCocone d A c).ι.app E ≫ hc''.desc _ =
      (coneAdBoundaryCocone d A c).ι.app E ≫ f'
    rw [hc''.fac,coneBoundaryContracted_leg]
    exact (hc'.fac _ E).symm
  have hf' : f' ≫ eqToHom (coneAdChainTop_eq d A) = f := he ▸ coneAdBoundaryDesc d A c hc
  have hf : HEq f' f := (comp_eqToHom_heq f' (coneAdChainTop_eq d A)).symm.trans (heq_of_eq hf')
  have hn : ((coneSimplex S).len : ℤ)-(k+1) = (S.len : ℤ)-k := by change ((S.len+1 : ℕ):ℤ)-(k+1) = _; omega
  let q := relativeSymmetricTransport d (coneAdChainTop_eq d A) hf hn p
  refine ⟨c,hc,hcBound,splitMonoComponents_transport (coneAdChainTop_eq d A) hf hs,q,?_,?_,?_⟩
  · exact eq_of_heq ((relativeSymmetricTransport_boundary d (coneAdChainTop_eq d A) hf hn p).trans
      ((heq_of_eq hBoundary).trans (((heq_of_eq (coneBoundaryContracted_pairing d A c')).symm).trans
        (coneAdBoundaryPairing_heq d A c))))
  · exact eq_of_heq ((relativeSymmetricTransport_pairing d (coneAdChainTop_eq d A) hf hn p).trans
      ((heq_of_eq hPair).trans (coneAdData_topPairing_heq d A)))
  · exact relativeSymmetricTransport_nondegenerate d (coneAdChainTop_eq d A) hf hn p hND

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFaceStrip_embedding (S : SemiSimplexCategory) :
    coneFaceEmbedding S ⋙ coneFaceStripFunctor S = 𝟭 (Over S) := by
  fapply CategoryTheory.Functor.ext
  · intro E
    exact coneFaceStripObj_cone S E
  · intro E F f
    exact semiOver_hom_eq _ _

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFaceStrip_then_cone (S : SemiSimplexCategory) :
    coneFaceStripFunctor S ⋙ coneFaceFunctor S = (coneFaceProperty S).ι := by
  fapply CategoryTheory.Functor.ext
  · intro E
    exact coneFaceStripObj_image S E
  · intro E F f
    exact semiOver_hom_eq _ _

def unconeAdData (B : ProjectiveAdData d (k+1) (coneSimplex S)) : ProjectiveAdData d k S where
  chain := coneFaceFunctor S ⋙ B.chain
  pairing E := cast (congrArg (QuasiSymmetricStructure d (B.chain.obj ((coneFaceFunctor S).obj E))) (by
    change ((E.left.len+1 : ℕ):ℤ)-(k+1) = (E.left.len : ℤ)-k
    omega)) (B.pairing ((coneFaceFunctor S).obj E))

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem unconeAdData_pairing_heq (B : ProjectiveAdData d (k+1) (coneSimplex S)) (E : Over S) :
    HEq ((unconeAdData d B).pairing E) (B.pairing ((coneFaceFunctor S).obj E)) := by
  change HEq (cast (congrArg (QuasiSymmetricStructure d (B.chain.obj ((coneFaceFunctor S).obj E)))
    (show ((E.left.len+1 : ℕ):ℤ)-(k+1) = (E.left.len : ℤ)-k by omega))
    (B.pairing ((coneFaceFunctor S).obj E))) _
  exact cast_heq _ _

omit [HasFiniteBiproducts C] in
theorem unconeAdData_cone_chain (A : ProjectiveAdData d k S) :
    (unconeAdData d (coneAdData d A)).chain = A.chain := by
  change coneFaceEmbedding S ⋙ ((coneFaceProperty S).ι ⋙ zeroExtendFunctor (coneFaceProperty S)
    (fun f h => coneFaceProperty_upward f h) (coneFaceStripFunctor S ⋙ A.chain)) = _
  rw [zeroExtendFunctor_restrict_support]
  change (coneFaceEmbedding S ⋙ coneFaceStripFunctor S) ⋙ A.chain = _
  rw [coneFaceStrip_embedding]
  rfl

omit [HasFiniteBiproducts C] in
theorem unconeAdData_cone (A : ProjectiveAdData d k S) : unconeAdData d (coneAdData d A) = A := by
  apply projectiveAdData_ext_heq d (unconeAdData_cone_chain d A)
  intro E
  exact (unconeAdData_pairing_heq d (coneAdData d A) E).trans
    ((coneAdData_pairing_heq d A _ (coneFaceFunctor_property S E)).trans
      (dependentValue_heq A.pairing (coneFaceStripObj_cone S E)))

omit [HasFiniteBiproducts C] in
theorem coneAdData_uncone_chain (B : ProjectiveAdData d (k+1) (coneSimplex S))
    (hB : ∀ E, ¬ coneFaceProperty S E → B.chain.obj E = 0) :
    (coneAdData d (unconeAdData d B)).chain = B.chain := by
  change zeroExtendFunctor _ _ ((coneFaceStripFunctor S ⋙ coneFaceFunctor S) ⋙ B.chain) = _
  rw [coneFaceStrip_then_cone]
  exact zeroExtendFunctor_of_support _ _ _ hB

omit [HasFiniteBiproducts C] in
theorem coneAdData_uncone (B : ProjectiveAdData d (k+1) (coneSimplex S))
    (hB : ∀ E, ¬ coneFaceProperty S E → B.chain.obj E = 0) :
    coneAdData d (unconeAdData d B) = B := by
  have hChain := coneAdData_uncone_chain d B hB
  apply projectiveAdData_ext_heq d hChain
  intro E
  by_cases h : coneFaceProperty S E
  · exact (coneAdData_pairing_heq d (unconeAdData d B) E h).trans
      ((unconeAdData_pairing_heq d B (coneFaceStripObj S ⟨E,h⟩)).trans
        (dependentValue_heq B.pairing (coneFaceStripObj_image S ⟨E,h⟩)))
  · have hz : IsZero (B.chain.obj E) := by rw [hB E h]; exact isZero_zero _
    exact (heq_of_eq (coneAdData_pairing_zero d (unconeAdData d B) E h)).trans
      ((quasiSymmetricZero_heq d (congrArg (fun F => F.obj E) hChain) rfl).trans
        (heq_of_eq (quasiSymmetric_of_zero_chain d hz _ (B.pairing E))).symm)

theorem coneAdData_isAd_reflect (A : ProjectiveAdData d k S) (hA : (coneAdData d A).IsAd d) :
    A.IsAd d := by
  have hChain := unconeAdData_cone_chain d A
  refine ⟨?_,?_,?_⟩
  · intro E
    rw [← hChain]
    exact hA.1 ((coneFaceFunctor S).obj E)
  · intro E F f i
    rw [← hChain]
    exact hA.2.1 _ _ ((coneFaceFunctor S).map f) i
  · intro T f
    apply coneAdTopPoincare_reflect d
    rw [← coneAdData_restrict_cone]
    exact hA.2.2 (coneSimplex T) (coneSimplexMap f)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFace_factor_base {T : SemiSimplexCategory} (f : T ⟶ coneSimplex S)
    (h : (SemiSimplexCategory.homEquiv f) (Fin.last T.len) ≠ Fin.last (S.len+1)) :
    ∃ g : T ⟶ S, f = g ≫ coneBase S := by
  let e := SemiSimplexCategory.homEquiv f
  have hn (i : Fin (T.len+1)) : e i ≠ Fin.last (S.len+1) := by
    intro he
    apply h
    exact le_antisymm (Fin.le_last _) (he ▸ e.monotone (Fin.le_last i))
  let g : T ⟶ S := SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono
    (fun i => (e i).castPred (hn i)) (by
      intro a b hab
      change (e a).val < (e b).val
      exact e.strictMono hab))
  refine ⟨g,?_⟩
  apply SemiSimplexCategory.hom_ext
  ext i
  simp only [SemiSimplexCategory.homEquiv_comp,g,coneBase,Equiv.apply_symm_apply]
  exact congrArg Fin.val (Fin.castSucc_castPred (e i) (hn i)).symm

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem coneFace_eq_apex (f : ⦋0⦌ₛ ⟶ coneSimplex S)
    (h : (SemiSimplexCategory.homEquiv f) (Fin.last 0) = Fin.last (S.len+1)) : f = coneApex S := by
  apply SemiSimplexCategory.hom_ext
  ext i
  have hi : i = Fin.last 0 := by
    apply Fin.eq_of_val_eq
    have hi := i.isLt
    change i.val < 1 at hi
    change i.val = 0
    omega
  rw [hi]
  exact congrArg Fin.val h

theorem projectiveLoopAd_restrict_zero (B : ProjectiveLoopAd d (k+1) S) {T : SemiSimplexCategory}
    (f : T ⟶ coneSimplex S) (h : ¬ coneFaceProperty S (Over.mk f)) :
    projectiveAdRestriction d f B.val = zeroProjectiveAd d (k+1) T := by
  by_cases he : (SemiSimplexCategory.homEquiv f) (Fin.last T.len) = Fin.last (S.len+1)
  · have hlen : ¬ 0 < T.len := fun hpos => h ⟨hpos,he⟩
    obtain ⟨n⟩ := T
    cases n with
    | zero =>
      rw [coneFace_eq_apex f he]
      exact B.property.2
    | succ n => exact (hlen (Nat.zero_lt_succ n)).elim
  · obtain ⟨g,hg⟩ := coneFace_factor_base f he
    rw [hg,← projectiveAdRestriction_comp,B.property.1,zeroProjectiveAd_restrict]

theorem projectiveLoopAd_zeroChain (B : ProjectiveLoopAd d (k+1) S)
    (E : Over (coneSimplex S)) (h : ¬ coneFaceProperty S E) : B.val.val.chain.obj E = 0 := by
  have hE : Over.mk E.hom = E := by
    rcases E with ⟨T,r,e⟩
    cases r
    rfl
  have he : ¬ coneFaceProperty S (Over.mk E.hom) := hE.symm ▸ h
  have hz := projectiveLoopAd_restrict_zero d B E.hom he
  have hc := congrArg (fun (A : ProjectiveAd d (k+1) E.left) => A.val.chain.obj (projectiveAdTop E.left)) hz
  change B.val.val.chain.obj ((Over.map E.hom).obj (projectiveAdTop E.left)) = 0 at hc
  have ho : (Over.map E.hom).obj (projectiveAdTop E.left) = E := by
    change Over.mk (𝟙 E.left ≫ E.hom) = E
    rw [Category.id_comp,hE]
  rw [ho] at hc
  exact hc

def unconeProjectiveAd (B : ProjectiveLoopAd d (k+1) S) : ProjectiveAd d k S :=
  ⟨unconeAdData d B.val.val,coneAdData_isAd_reflect d (unconeAdData d B.val.val)
    ((coneAdData_uncone d B.val.val (projectiveLoopAd_zeroChain d B)).symm ▸ B.val.property)⟩

def projectiveConeAdEquiv (k : ℤ) (S : SemiSimplexCategory) : ProjectiveAd d k S ≃ ProjectiveLoopAd d (k+1) S where
  toFun A := ⟨coneProjectiveAd d A,coneProjectiveAd_base d A,coneProjectiveAd_apex d A⟩
  invFun := unconeProjectiveAd d
  left_inv A := Subtype.ext (unconeAdData_cone d A.val)
  right_inv B := Subtype.ext (Subtype.ext (coneAdData_uncone d B.val.val (projectiveLoopAd_zeroChain d B)))

def projectiveCobordismLoopIso (k : ℤ) : projectiveCobordismLevel d k ≅ projectiveCobordismLoopLevel d (k+1) :=
  NatIso.ofComponents (fun S => Equiv.toIso (projectiveConeAdEquiv d k S.unop)) fun f =>
    (projectiveCobordismSuspension d k).naturality f

omit [HasFiniteBiproducts C] in
theorem unconeAdData_zero (k : ℤ) (S : SemiSimplexCategory) :
    unconeAdData d (zeroProjectiveAdData d (k+1) (coneSimplex S)) = zeroProjectiveAdData d k S := by
  have hChain : (unconeAdData d (zeroProjectiveAdData d (k+1) (coneSimplex S))).chain =
      (zeroProjectiveAdData d k S).chain := rfl
  apply projectiveAdData_ext_heq d hChain
  intro E
  change HEq (cast (congrArg (QuasiSymmetricStructure d _) (show ((E.left.len+1 : ℕ):ℤ)-(k+1) = (E.left.len : ℤ)-k by omega)) 0) 0
  rw [quasiSymmetricCast_zero]
  · rfl
  · omega

theorem coneProjectiveAd_zero (k : ℤ) (S : SemiSimplexCategory) :
    coneProjectiveAd d (zeroProjectiveAd d k S) = zeroProjectiveAd d (k+1) (coneSimplex S) := by
  apply Subtype.ext
  change coneAdData d (zeroProjectiveAdData d k S) = zeroProjectiveAdData d (k+1) (coneSimplex S)
  rw [← unconeAdData_zero d k S]
  exact coneAdData_uncone d (zeroProjectiveAdData d (k+1) (coneSimplex S)) (fun _ _ => rfl)

end ConeAd



universe w

structure PointedSemiSimplexSet where
  underlying : SemiSimplexCategoryᵒᵖ ⥤ Type w
  basepoint : ∀ S : SemiSimplexCategory, underlying.obj (op S)
  map_basepoint : ∀ {S T : SemiSimplexCategory} (f : T ⟶ S),
    underlying.map f.op (basepoint S) = basepoint T

def PointedSemiSimplexSet.ConeLoopSimplex (X : PointedSemiSimplexSet.{w}) (S : SemiSimplexCategory) :=
  {a : X.underlying.obj (op (coneSimplex S)) //
    X.underlying.map (coneBase S).op a = X.basepoint S ∧
    X.underlying.map (coneApex S).op a = X.basepoint ⦋0⦌ₛ}

def PointedSemiSimplexSet.ConeLoopSimplex.restrict (X : PointedSemiSimplexSet.{w}) {S T : SemiSimplexCategory}
    (f : T ⟶ S) (a : X.ConeLoopSimplex S) : X.ConeLoopSimplex T := by
  refine ⟨X.underlying.map (coneSimplexMap f).op a.val,?_⟩
  constructor
  · rw [← types_comp_apply,← CategoryTheory.Functor.map_comp,← op_comp,coneBase_natural,
      op_comp,CategoryTheory.Functor.map_comp,types_comp_apply,a.property.1,X.map_basepoint]
  · rw [← types_comp_apply,← CategoryTheory.Functor.map_comp,← op_comp,coneApex_natural,a.property.2]

def PointedSemiSimplexSet.coneLoopUnderlying (X : PointedSemiSimplexSet.{w}) :
    SemiSimplexCategoryᵒᵖ ⥤ Type w where
  obj S := X.ConeLoopSimplex S.unop
  map f := TypeCat.ofHom (PointedSemiSimplexSet.ConeLoopSimplex.restrict X f.unop)
  map_id S := ConcreteCategory.hom_ext _ _ (fun a => Subtype.ext (by
    change X.underlying.map (coneSimplexMap (𝟙 S.unop)).op a.val = a.val
    rw [coneSimplexMap_id,op_id,CategoryTheory.Functor.map_id,types_id_apply]))
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun a => Subtype.ext (by
    change X.underlying.map (coneSimplexMap (g.unop ≫ f.unop)).op a.val =
      X.underlying.map (coneSimplexMap g.unop).op (X.underlying.map (coneSimplexMap f.unop).op a.val)
    rw [coneSimplexMap_comp,op_comp,CategoryTheory.Functor.map_comp,types_comp_apply]))

def PointedSemiSimplexSet.coneLoop (X : PointedSemiSimplexSet.{w}) : PointedSemiSimplexSet.{w} where
  underlying := X.coneLoopUnderlying
  basepoint S := ⟨X.basepoint (coneSimplex S),X.map_basepoint (coneBase S),X.map_basepoint (coneApex S)⟩
  map_basepoint f := Subtype.ext (X.map_basepoint (coneSimplexMap f))

structure SemiSimplexOmegaSpectrum where
  level : ℕ → PointedSemiSimplexSet.{w}
  loopIso : ∀ k : ℕ, (level k).underlying ≅ (level (k+1)).coneLoop.underlying
  loopIso_basepoint : ∀ (k : ℕ) (S : SemiSimplexCategory),
    (loopIso k).hom.app (op S) ((level k).basepoint S) = (level (k+1)).coneLoop.basepoint S

section ProjectiveSpectrum

variable [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]

def pointedProjectiveCobordismLevel (k : ℤ) : PointedSemiSimplexSet.{max u v} where
  underlying := projectiveCobordismLevel d k
  basepoint S := zeroProjectiveAd d k S
  map_basepoint f := zeroProjectiveAd_restrict d k f

def projectiveCobordismSpectrum : SemiSimplexOmegaSpectrum.{max u v} where
  level k := pointedProjectiveCobordismLevel d k
  loopIso k := projectiveCobordismLoopIso d (k : ℤ)
  loopIso_basepoint k S := Subtype.ext (coneProjectiveAd_zero d (k : ℤ) S)

end ProjectiveSpectrum

end Novikov.AdditiveAdjoint
