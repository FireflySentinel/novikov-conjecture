module

public import Novikov.ProjectiveGeneralCylinder

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial BigOperators ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev edgeFacet (i : Fin 2) : (properSimplexFaces ⦋1⦌ₛ).FullSubcategory :=
  ⟨Over.mk (edgeVertex i),by change 0 < 1; decide⟩

theorem edgeFacet_eq_projectiveAdFacet (i : Fin 2) :
    edgeFacet i = projectiveAdFacet ⦋1⦌ₛ (by decide) i := rfl

theorem edgeVertex_eval_zero (i : Fin 2) :
    (SemiSimplexCategory.homEquiv (edgeVertex i)) 0 = i.rev := by
  fin_cases i <;> decide

theorem edgeVertex_injective : Function.Injective edgeVertex := by
  intro i j h
  have he := congrArg (fun f : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ => (SemiSimplexCategory.homEquiv f) 0) h
  rw [edgeVertex_eval_zero,edgeVertex_eval_zero] at he
  exact Fin.rev_injective he

theorem edgeFacet_injective : Function.Injective edgeFacet := by
  intro i j h
  have he := congrArg (fun E : (properSimplexFaces ⦋1⦌ₛ).FullSubcategory =>
    ((SemiSimplexCategory.homEquiv E.obj.hom) (Fin.last E.obj.left.len)).val) h
  have he' : ((SemiSimplexCategory.homEquiv (edgeVertex i)) 0).val =
      ((SemiSimplexCategory.homEquiv (edgeVertex j)) 0).val := he
  rw [edgeVertex_eval_zero,edgeVertex_eval_zero] at he'
  exact Fin.rev_injective (Fin.eq_of_val_eq he')

theorem properEdge_eq_facet (E : (properSimplexFaces ⦋1⦌ₛ).FullSubcategory) :
    ∃ i : Fin 2, E = edgeFacet i := by
  rcases E with ⟨⟨⟨m⟩,r,f⟩,h⟩
  have hm : m=0 := by change m<1 at h; omega
  subst m
  cases r
  let a := (SemiSimplexCategory.homEquiv f) 0
  refine ⟨a.rev,?_⟩
  apply ObjectProperty.FullSubcategory.ext
  change Over.mk f = Over.mk (edgeVertex a.rev)
  congr 1
  apply SemiSimplexCategory.hom_ext
  ext i
  have hi : i = 0 := by
    apply Fin.eq_of_val_eq
    have hi := i.isLt
    change i.val < 1 at hi
    change i.val = 0
    omega
  rw [hi,edgeVertex_eval_zero,Fin.rev_rev]

theorem properEdge_morphism_eq {E F : (properSimplexFaces ⦋1⦌ₛ).FullSubcategory} (f : E ⟶ F) : E = F := by
  obtain ⟨i,rfl⟩ := properEdge_eq_facet E
  obtain ⟨j,rfl⟩ := properEdge_eq_facet F
  have hleft : f.hom.left = 𝟙 ⦋0⦌ₛ :=
    semiSimplex_zero_hom_ext rfl f.hom.left (𝟙 _)
  have he : f.hom.left ≫ edgeVertex j = edgeVertex i := Over.w f.hom
  rw [hleft] at he
  have hji : edgeVertex j = edgeVertex i := (Category.id_comp _).symm.trans he
  rw [edgeVertex_injective hji]

section EdgeComparison

variable [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]
variable {k : ℤ} (A : ProjectiveAdData d k ⦋1⦌ₛ)

abbrev edgeFaceChain (i : Fin 2) : ProjectiveChain (C:=C) :=
  A.chain.obj (edgeFacet i).obj

abbrev edgeRetractionCocone (i : Fin 2) : Cocone (projectiveAdBoundaryDiagram d A) where
  pt := edgeFaceChain d A i
  ι := {
    app E := if h : E = edgeFacet i then eqToHom (congrArg (projectiveAdBoundaryDiagram d A).obj h) else 0
    naturality E F f := by
      cases properEdge_morphism_eq f
      have hf : f = 𝟙 E := by
        apply ObjectProperty.hom_ext
        exact semiOver_hom_eq _ _
      subst f
      rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id] }

abbrev edgeLeg (c : Cocone (projectiveAdBoundaryDiagram d A)) (i : Fin 2) : edgeFaceChain d A i ⟶ c.pt :=
  c.ι.app (edgeFacet i)

abbrev edgeLegRetraction (c : Cocone (projectiveAdBoundaryDiagram d A)) (hc : IsColimit c) (i : Fin 2) :
    c.pt ⟶ edgeFaceChain d A i :=
  hc.desc (edgeRetractionCocone d A i)

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem edgeLegRetraction_split (c : Cocone (projectiveAdBoundaryDiagram d A)) (hc : IsColimit c) (i : Fin 2) :
    edgeLeg d A c i ≫ edgeLegRetraction d A c hc i = 𝟙 _ := by
  unfold edgeLeg edgeLegRetraction
  rw [hc.fac]
  change dite _ _ _ = _
  rw [dite_eq_left rfl]
  rfl

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem edgeLegRetraction_cross (c : Cocone (projectiveAdBoundaryDiagram d A)) (hc : IsColimit c)
    (i j : Fin 2) (h : i ≠ j) :
    edgeLeg d A c i ≫ edgeLegRetraction d A c hc j = 0 := by
  unfold edgeLeg edgeLegRetraction
  rw [hc.fac]
  change dite _ _ _ = _
  exact dite_eq_right (fun he => h (edgeFacet_injective he))

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
theorem edgeLegRetraction_total (c : Cocone (projectiveAdBoundaryDiagram d A)) (hc : IsColimit c) :
    edgeLegRetraction d A c hc 0 ≫ edgeLeg d A c 0 +
      edgeLegRetraction d A c hc 1 ≫ edgeLeg d A c 1 = 𝟙 c.pt := by
  apply hc.hom_ext
  intro E
  obtain ⟨i,rfl⟩ := properEdge_eq_facet E
  fin_cases i
  · change edgeLeg d A c 0 ≫ _ = edgeLeg d A c 0 ≫ 𝟙 _
    rw [comp_add,← Category.assoc,← Category.assoc,edgeLegRetraction_split,
      edgeLegRetraction_cross d A c hc 0 1 (by decide),Category.id_comp,zero_comp,add_zero,Category.comp_id]
  · change edgeLeg d A c 1 ≫ _ = edgeLeg d A c 1 ≫ 𝟙 _
    rw [comp_add,← Category.assoc,← Category.assoc,edgeLegRetraction_split,
      edgeLegRetraction_cross d A c hc 1 0 (by decide),Category.id_comp,zero_comp,zero_add,Category.comp_id]

omit [HasZeroObject (Karoubi C)] in
theorem castPoincarePair_boundary {n m : ℤ} (h : n=m) (Q : SymmetricPoincarePair d n) :
    (cast (congrArg (SymmetricPoincarePair d) h) Q).boundary d =
      cast (congrArg (SymmetricPoincareComplex d) (congrArg (fun z : ℤ => z-1) h)) (Q.boundary d) := by
  subst m
  rfl

omit [HasZeroObject (Karoubi C)] in
theorem symmetricLClass_boundary_zero {n : ℤ} (Q : SymmetricPoincarePair d n) :
    symmetricLClass d (Q.boundary d) = 0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply AddSubgroup.subset_closure
  exact SymmetricLRelation.boundary (Q.boundary d)
    ⟨cast (congrArg (SymmetricPoincarePair d) (show n=n-1+1 by omega)) Q,
      castPoincarePair_boundary d (show n=n-1+1 by omega) Q⟩

omit [HasZeroObject (Karoubi C)] in
theorem castProjectiveSymmetricL_class {n m : ℤ} (h : n=m) (P : SymmetricPoincareComplex d n) :
    cast (congrArg (ProjectiveSymmetricL d) h) (symmetricLClass d P) =
      symmetricLClass d (cast (congrArg (SymmetricPoincareComplex d) h) P) := by
  subst m
  rfl

abbrev edgeBoundaryDegree (k : ℤ) : ℤ := ((⦋1⦌ₛ.len : ℤ)-k)-1

def edgeEndpointComplex {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ) (i : Fin 2) :
    SymmetricPoincareComplex d (edgeBoundaryDegree k) :=
  cast (congrArg (SymmetricPoincareComplex d) (by change -k=(1:ℤ)-k-1; omega))
    (projectiveAdVertexComplex d k (projectiveAdRestriction d (edgeVertex i) A))

theorem edgeEndpointTop (i : Fin 2) :
    (Over.map (edgeVertex i)).obj (projectiveAdTop ⦋0⦌ₛ) = (edgeFacet i).obj := by
  change Over.mk (𝟙 ⦋0⦌ₛ ≫ edgeVertex i) = Over.mk (edgeVertex i)
  exact congrArg Over.mk (Category.id_comp _)

omit [HasZeroObject (Karoubi C)] in
theorem edgeEndpointComplex_chain {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ) (i : Fin 2) :
    (edgeEndpointComplex d A i).chain = A.val.chain.obj (edgeFacet i).obj := by
  let B := projectiveAdRestriction d (edgeVertex i) A
  have hZ (E : (properSimplexFaces ⦋0⦌ₛ).FullSubcategory) : IsZero (B.val.chain.obj E.obj) :=
    False.elim ((Nat.not_lt_zero _) E.property)
  let h₁ : -k=edgeBoundaryDegree k := by change -k=(1:ℤ)-k-1; omega
  let h₂ : ((⦋0⦌ₛ.len : ℤ)-k) = -k := by change (0:ℤ)-k = -k; omega
  exact (castPoincareComplex_chain d h₁ _).trans ((castPoincareComplex_chain d h₂ _).trans
    ((projectiveAdClosedComplex_chain d B hZ).trans (congrArg A.val.chain.obj (edgeEndpointTop i))))

omit [HasZeroObject (Karoubi C)] in
theorem edgeEndpointComplex_pairing {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ) (i : Fin 2) :
    HEq (quasiOfSymmetric d (edgeEndpointComplex d A i).structureData) (A.val.pairing (edgeFacet i).obj) := by
  let B := projectiveAdRestriction d (edgeVertex i) A
  have hZ (E : (properSimplexFaces ⦋0⦌ₛ).FullSubcategory) : IsZero (B.val.chain.obj E.obj) :=
    False.elim ((Nat.not_lt_zero _) E.property)
  let h₁ : -k=edgeBoundaryDegree k := by change -k=(1:ℤ)-k-1; omega
  let h₂ : ((⦋0⦌ₛ.len : ℤ)-k) = -k := by change (0:ℤ)-k = -k; omega
  exact (castPoincareComplex_pairing d h₁ _).trans ((castPoincareComplex_pairing d h₂ _).trans
    ((projectiveAdClosedComplex_pairing d B hZ).trans
      ((projectiveAdData_restrict_pairing_heq d A.val (edgeVertex i) (projectiveAdTop ⦋0⦌ₛ)).trans
        (dependentValue_heq A.val.pairing (edgeEndpointTop i)))))

def edgeEndpointInclusion {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ)
    (c : Cocone (projectiveAdBoundaryDiagram d A.val)) (i : Fin 2) :
    (edgeEndpointComplex d A i).chain ⟶ c.pt :=
  eqToHom (edgeEndpointComplex_chain d A i) ≫ edgeLeg d A.val c i

def edgeEndpointProjection {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ)
    (c : Cocone (projectiveAdBoundaryDiagram d A.val)) (hc : IsColimit c) (i : Fin 2) :
    c.pt ⟶ (edgeEndpointComplex d A i).chain :=
  edgeLegRetraction d A.val c hc i ≫ eqToHom (edgeEndpointComplex_chain d A i).symm

omit [HasZeroObject (Karoubi C)] in
theorem edgeEndpoint_split {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ)
    (c : Cocone (projectiveAdBoundaryDiagram d A.val)) (hc : IsColimit c) (i : Fin 2) :
    edgeEndpointInclusion d A c i ≫ edgeEndpointProjection d A c hc i = 𝟙 _ := by
  unfold edgeEndpointInclusion edgeEndpointProjection
  rw [Category.assoc,← Category.assoc (edgeLeg d A.val c i),edgeLegRetraction_split,Category.id_comp,
    eqToHom_trans,eqToHom_refl]

omit [HasZeroObject (Karoubi C)] in
theorem edgeEndpoint_cross {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ)
    (c : Cocone (projectiveAdBoundaryDiagram d A.val)) (hc : IsColimit c) (i j : Fin 2) (h : i ≠ j) :
    edgeEndpointInclusion d A c i ≫ edgeEndpointProjection d A c hc j = 0 := by
  unfold edgeEndpointInclusion edgeEndpointProjection
  rw [Category.assoc,← Category.assoc (edgeLeg d A.val c i),edgeLegRetraction_cross d A.val c hc i j h,zero_comp,comp_zero]

omit [HasZeroObject (Karoubi C)] in
theorem edgeEndpoint_total {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ)
    (c : Cocone (projectiveAdBoundaryDiagram d A.val)) (hc : IsColimit c) :
    edgeEndpointProjection d A c hc 0 ≫ edgeEndpointInclusion d A c 0 +
      edgeEndpointProjection d A c hc 1 ≫ edgeEndpointInclusion d A c 1 = 𝟙 c.pt := by
  unfold edgeEndpointProjection edgeEndpointInclusion
  simp only [Category.assoc,eqToHom_trans_assoc,eqToHom_refl,Category.id_comp]
  exact edgeLegRetraction_total d A.val c hc

omit [HasZeroObject (Karoubi C)] in
theorem edgeEndpointFacetTerm {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ)
    (c : Cocone (projectiveAdBoundaryDiagram d A.val)) (i : Fin 2) :
    projectiveAdBoundaryFacetTerm d A.val c (by change 0 < 1; decide) i =
      quasiSymmetricPush d (edgeEndpointInclusion d A c i) (edgeBoundaryDegree k)
        (quasiOfSymmetric d (edgeEndpointComplex d A i).structureData) := by
  let X := A.val.chain.obj (edgeFacet i).obj
  let Y := (edgeEndpointComplex d A i).chain
  let hX : Y=X := edgeEndpointComplex_chain d A i
  let hdeg : ((edgeFacet i).obj.left.len : ℤ)-k = edgeBoundaryDegree k := by
    change (0:ℤ)-k=(1:ℤ)-k-1
    omega
  have hf : HEq (edgeEndpointInclusion d A c i) (edgeLeg d A.val c i) :=
    eqToHom_comp_heq hX (edgeLeg d A.val c i)
  have hpair := quasiSymmetricPush_heq d hX hdeg.symm hf (edgeEndpointComplex_pairing d A i)
  apply eq_of_heq
  change HEq (cast (congrArg (QuasiSymmetricStructure d c.pt) hdeg)
    (quasiSymmetricPush d (edgeLeg d A.val c i) _ (A.val.pairing (edgeFacet i).obj))) _
  exact (cast_heq _ _).trans hpair.symm

omit [HasZeroObject (Karoubi C)] in
theorem edgeBoundaryPairing_eq {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ)
    (c : Cocone (projectiveAdBoundaryDiagram d A.val)) :
    projectiveAdBoundaryPairing d A.val c =
      quasiSymmetricPush d (edgeEndpointInclusion d A c 0) (edgeBoundaryDegree k)
        (quasiOfSymmetric d (edgeEndpointComplex d A 0).structureData) -
      quasiSymmetricPush d (edgeEndpointInclusion d A c 1) (edgeBoundaryDegree k)
        (quasiOfSymmetric d (edgeEndpointComplex d A 1).structureData) := by
  unfold projectiveAdBoundaryPairing
  rw [dite_eq_left (show 0 < ⦋1⦌ₛ.len by change 0 < 1; decide)]
  change (∑ i : Fin 2, orientationSign (i.val : ℤ) • projectiveAdBoundaryFacetTerm d A.val c
    (by change 0 < 1; decide) i) = _
  rw [Fin.sum_univ_two,edgeEndpointFacetTerm,edgeEndpointFacetTerm]
  have h₀ : orientationSign ((0 : Fin 2).val : ℤ)=1 := by decide
  have h₁ : orientationSign ((1 : Fin 2).val : ℤ)= -1 := by decide
  rw [h₀,h₁,one_smul,neg_one_zsmul]
  exact (sub_eq_add_neg _ _).symm

abbrev relativePoincarePairOfNondegenerate {X Y : ProjectiveChain (C:=C)} {n : ℤ}
    {f : X ⟶ Y} (p : RelativeSymmetricStructure d f n)
    (hX : boundedProjectiveChain X) (hY : boundedProjectiveChain Y)
    (hn : relativeSymmetricNondegenerate d p) : SymmetricPoincarePair d n := by
  let B := Classical.choose hn.1
  let E := Classical.choose hn.2
  let B' := B.copy (Homotopy.ofEq (Classical.choose_spec hn.1))
  exact {
    boundaryChain := X
    chain := Y
    boundaryBounded := hX
    bounded := hY
    inclusion := f
    relativeStructure := p
    boundaryInverse := B'.inv
    boundaryFormInv := B'.homotopyHomInvId
    boundaryInvForm := B'.homotopyInvHomId
    relativeForm := E.hom
    relativeFormula := Classical.choose_spec hn.2
    relativeInverse := E.inv
    relativeFormInv := E.homotopyHomInvId
    relativeInvForm := E.homotopyInvHomId }

theorem projectiveAdEdgeEndpointClass_eq {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ) :
    symmetricLClass d (edgeEndpointComplex d A 0) = symmetricLClass d (edgeEndpointComplex d A 1) := by
  have hTop : projectiveAdTopPoincare d A.val := by
    have h := A.property.2.2 ⦋1⦌ₛ (𝟙 _)
    rwa [ProjectiveAdData.restrict_id] at h
  obtain ⟨c,hc,hcB,_hs,p,hBoundary,_hTopPair,hND⟩ := hTop
  let Q := relativePoincarePairOfNondegenerate d p hcB (A.property.1 (projectiveAdTop ⦋1⦌ₛ)) hND
  let P₀ := edgeEndpointComplex d A 0
  let P₁ := edgeEndpointComplex d A 1
  let N := negativeSymmetricComplex d P₁
  have hsum : P₀.orthogonalSum d N (Q.boundary d) := by
    refine ⟨edgeEndpointInclusion d A c 0,edgeEndpointInclusion d A c 1,
      edgeEndpointProjection d A c hc 0,edgeEndpointProjection d A c hc 1,
      edgeEndpoint_split d A c hc 0,edgeEndpoint_split d A c hc 1,
      edgeEndpoint_cross d A c hc 0 1 (by decide),edgeEndpoint_cross d A c hc 1 0 (by decide),
      edgeEndpoint_total d A c hc,?_⟩
    let q := addSymmetricStructures d
      (pushSymmetricStructure d (edgeEndpointInclusion d A c 0) P₀.structureData)
      (pushSymmetricStructure d (edgeEndpointInclusion d A c 1) N.structureData)
    have he : q = p.boundaryStructure := by
      apply quasiOfSymmetric_injective d
      change quasiSymmetricPush d (edgeEndpointInclusion d A c 0) (edgeBoundaryDegree k)
          (quasiOfSymmetric d P₀.structureData) +
        quasiSymmetricPush d (edgeEndpointInclusion d A c 1) (edgeBoundaryDegree k)
          (quasiOfSymmetric d (negativeSymmetricStructure d P₁.structureData)) = _
      rw [quasiOfSymmetric_negative,map_neg,← sub_eq_add_neg,hBoundary,edgeBoundaryPairing_eq d A c]
    change structureHomotopic d q p.boundaryStructure
    rw [he]
    exact structureHomotopic_refl d _
  have hzero := symmetricLClass_boundary_zero d Q
  rw [symmetricLClass_sum d P₀ N _ hsum,negativeSymmetricComplex_class d P₁,← sub_eq_add_neg] at hzero
  exact sub_eq_zero.mp hzero

theorem projectiveAdVertexClass_edge {k : ℤ} (A : ProjectiveAd d k ⦋1⦌ₛ) :
    projectiveAdVertexClass d k (projectiveAdRestriction d (edgeVertex 0) A) =
      projectiveAdVertexClass d k (projectiveAdRestriction d (edgeVertex 1) A) := by
  let h : -k=edgeBoundaryDegree k := by change -k=(1:ℤ)-k-1; omega
  apply (Equiv.cast (congrArg (ProjectiveSymmetricL d) h)).injective
  exact (castProjectiveSymmetricL_class d h _).trans ((projectiveAdEdgeEndpointClass_eq d A).trans
    (castProjectiveSymmetricL_class d h _).symm)

def projectiveCobordismPiZeroToL (k : ℤ) : projectiveCobordismPiZero d k → ProjectiveSymmetricL d (-k) :=
  Quot.lift (projectiveAdVertexClass d k) (by
    intro a b h
    obtain ⟨E,ha,hb⟩ := h
    have ha' : projectiveAdRestriction d (edgeVertex 0) E = a := Subtype.ext ha
    have hb' : projectiveAdRestriction d (edgeVertex 1) E = b := Subtype.ext hb
    rw [← ha',← hb']
    exact projectiveAdVertexClass_edge d E)

def zeroSymmetricPoincareComplex (n : ℤ) : SymmetricPoincareComplex d n := by
  let X : ProjectiveChain (C:=C) := 0
  let p := zeroSymmetricStructure d X n
  let hx : IsZero X := isZero_zero _
  let hd : IsZero (projectiveDualChain d n X) :=
    projectiveDualChain_isZero_of_components d X n (fun i => (HomologicalComplex.eval _ _ i).map_isZero hx)
  let e := HomotopyEquiv.ofIso (hd.iso hx)
  let e' := e.copy (Homotopy.ofEq (hd.eq_of_src e.hom (p.chainMap d)))
  exact ⟨X,projectiveZeroChain_bounded,p,e'.inv,e'.homotopyHomInvId,e'.homotopyInvHomId⟩

theorem symmetricLClass_surj (n : ℤ) : Function.Surjective (symmetricLClass d (n:=n)) := by
  intro x
  let q := QuotientAddGroup.mk' (symmetricLRelations d n)
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (symmetricLRelations d n) x
  change ∃ P : SymmetricPoincareComplex d n, symmetricLClass d P = q z
  induction z using FreeAbelianGroup.induction_on with
  | zero =>
    let P := zeroSymmetricPoincareComplex d n
    refine ⟨orthogonalPoincareComplex d P (negativeSymmetricComplex d P),?_⟩
    rw [orthogonalPoincareComplex_class,negativeSymmetricComplex_class,add_neg_cancel,map_zero]
  | of a => exact ⟨a,rfl⟩
  | neg a ha =>
    obtain ⟨P,hP⟩ := ha
    refine ⟨negativeSymmetricComplex d P,?_⟩
    rw [negativeSymmetricComplex_class,hP,map_neg]
  | add x y hx hy =>
    obtain ⟨P,hP⟩ := hx
    obtain ⟨Q,hQ⟩ := hy
    refine ⟨orthogonalPoincareComplex d P Q,?_⟩
    rw [orthogonalPoincareComplex_class,hP,hQ,map_add]

theorem projectiveCobordismPiZeroToL_surj (k : ℤ) : Function.Surjective (projectiveCobordismPiZeroToL d k) := by
  intro x
  obtain ⟨P,hP⟩ := symmetricLClass_surj d (-k) x
  refine ⟨Quot.mk _ (projectiveAdOfVertexComplex d k P),?_⟩
  change projectiveAdVertexClass d k (projectiveAdOfVertexComplex d k P) = x
  exact (projectiveAdOfVertexComplex_class d k P).trans hP

end EdgeComparison

end Novikov.AdditiveAdjoint
