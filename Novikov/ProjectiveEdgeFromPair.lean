module

public import Novikov.ProjectiveAdEdgeComparison
public import Novikov.ProjectivePoincareCofibration
public import Novikov.SurgeryOrthogonalDegree
public import Novikov.LZeroStrictComplex
public import Novikov.ProjectiveAdVertexIdentity

public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C)

private theorem edgeNonproper_eq_top (E : Over ⦋1⦌ₛ) (h : ¬ E.left.len < 1) :
    E=projectiveAdTop ⦋1⦌ₛ := by
  rcases E with ⟨⟨m⟩,r,a⟩
  have hm : m=1 := by
    have hh := semiSimplex_len_le a
    change m≤1 at hh
    change ¬m<1 at h
    omega
  subst m
  cases r
  have ha : (a : ⦋1⦌ₛ ⟶ ⦋1⦌ₛ)=𝟙 ⦋1⦌ₛ := by
    apply SemiSimplexCategory.hom_ext
    apply DFunLike.ext
    intro i
    change (SemiSimplexCategory.homEquiv a) i=i
    exact (SemiSimplexCategory.homEquiv a).strictMono.apply_eq
  exact congrArg (fun f : ⦋1⦌ₛ ⟶ ⦋1⦌ₛ => Over.mk f) ha

private def properEdgeIndex (E : Over ⦋1⦌ₛ) (h : E.left.len < 1) : Fin 2 :=
  (properEdge_eq_facet ⟨E,h⟩).choose

private theorem properEdgeIndex_eq (E : Over ⦋1⦌ₛ) (h : E.left.len < 1) :
    E=(edgeFacet (properEdgeIndex E h)).obj :=
  congrArg ObjectProperty.FullSubcategory.obj (properEdge_eq_facet ⟨E,h⟩).choose_spec

private theorem properEdgeIndex_facet (i : Fin 2) (h : (edgeFacet i).obj.left.len<1) :
    properEdgeIndex (edgeFacet i).obj h=i := by
  apply edgeFacet_injective
  apply ObjectProperty.FullSubcategory.ext
  exact (properEdgeIndex_eq (edgeFacet i).obj h).symm

private theorem edgeDistinctArrow_from_proper {E F : Over ⦋1⦌ₛ} (a : E ⟶ F) (hne : E≠F) :
    E.left.len<1 ∧ F=projectiveAdTop ⦋1⦌ₛ := by
  have hF : ¬F.left.len<1 := by
    intro hF
    have hE : E.left.len<1 := (semiSimplex_len_le a.left).trans_lt hF
    have h := properEdge_morphism_eq (show (⟨E,hE⟩ : (properSimplexFaces ⦋1⦌ₛ).FullSubcategory) ⟶ ⟨F,hF⟩
      from ObjectProperty.homMk a)
    exact hne (congrArg ObjectProperty.FullSubcategory.obj h)
  have hf := edgeNonproper_eq_top F hF
  refine ⟨?_,hf⟩
  by_contra hE
  exact hne ((edgeNonproper_eq_top E hE).trans hf.symm)

variable {k : ℤ}
    (P₀ P₁ : SymmetricPoincareComplex d ((1:ℤ)-k-1))

private def edgeEndpoint (i : Fin 2) : SymmetricPoincareComplex d ((1:ℤ)-k-1) :=
  if i=0 then P₀ else P₁

omit [HasFiniteBiproducts C] in
private theorem edgeEndpoint_zero : edgeEndpoint d P₀ P₁ 0=P₀ := by simp [edgeEndpoint]

omit [HasFiniteBiproducts C] in
private theorem edgeEndpoint_one : edgeEndpoint d P₀ P₁ 1=P₁ := by simp [edgeEndpoint]

structure EdgePairData where
  chain : ProjectiveChain (C:=C)
  bounded : boundedProjectiveChain chain
  inclusion : binaryChain P₀.chain P₁.chain ⟶ chain
  split : ∀ i, IsSplitMono (inclusion.f i)
  relativeStructure : RelativeSymmetricStructure d inclusion (1-k)
  boundary : relativeStructure.boundaryStructure =
    orthogonalSymmetricStructure d P₀.structureData (negativeSymmetricStructure d P₁.structureData)
  nondegenerate : relativeSymmetricNondegenerate d relativeStructure

variable (Q : EdgePairData d P₀ P₁)

private def edgeBoundaryInclusion (i : Fin 2) :
    (edgeEndpoint d P₀ P₁ i).chain ⟶ binaryChain P₀.chain P₁.chain :=
  if h : i=0 then
    eqToHom (congrArg SymmetricPoincareComplex.chain (show edgeEndpoint d P₀ P₁ i=P₀ by
      subst i
      exact edgeEndpoint_zero d P₀ P₁)) ≫ binaryChainInl _ _
  else
    eqToHom (congrArg SymmetricPoincareComplex.chain (show edgeEndpoint d P₀ P₁ i=P₁ by
      have hi : i=1 := by fin_cases i <;> simp_all
      subst i
      exact edgeEndpoint_one d P₀ P₁)) ≫ binaryChainInr _ _

private theorem edgeBoundaryInclusion_zero :
    edgeBoundaryInclusion d P₀ P₁ 0=
      eqToHom (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_zero d P₀ P₁)) ≫ binaryChainInl _ _ := by
  rw [edgeBoundaryInclusion,dite_eq_left rfl]

private theorem edgeBoundaryInclusion_one :
    edgeBoundaryInclusion d P₀ P₁ 1=
      eqToHom (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_one d P₀ P₁)) ≫ binaryChainInr _ _ := by
  rw [edgeBoundaryInclusion,dite_eq_right (by decide)]

private def edgePairInclusion (i : Fin 2) :
    (edgeEndpoint d P₀ P₁ i).chain ⟶ Q.chain :=
  edgeBoundaryInclusion d P₀ P₁ i ≫ Q.inclusion

private def edgeObjectChain (E : Over ⦋1⦌ₛ) : ProjectiveChain (C:=C) :=
  if h : E.left.len<1 then (edgeEndpoint d P₀ P₁ (properEdgeIndex E h)).chain else Q.chain

private theorem edgeObjectChain_facet (i : Fin 2) :
    edgeObjectChain d P₀ P₁ Q (edgeFacet i).obj=(edgeEndpoint d P₀ P₁ i).chain := by
  change dite _ _ _ = _
  rw [dite_eq_left (show (edgeFacet i).obj.left.len < 1 from Nat.zero_lt_one),properEdgeIndex_facet]

private theorem edgeObjectChain_top :
    edgeObjectChain d P₀ P₁ Q (projectiveAdTop ⦋1⦌ₛ)=Q.chain :=
  dite_eq_right (Nat.lt_irrefl 1)

private def edgeObjectMap {E F : Over ⦋1⦌ₛ} (a : E ⟶ F) :
    edgeObjectChain d P₀ P₁ Q E ⟶ edgeObjectChain d P₀ P₁ Q F :=
  if h : E=F then eqToHom (congrArg (edgeObjectChain d P₀ P₁ Q) h)
  else
    let he := edgeDistinctArrow_from_proper a h
    let i := properEdgeIndex E he.1
    eqToHom ((congrArg (edgeObjectChain d P₀ P₁ Q) (properEdgeIndex_eq E he.1)).trans
      (edgeObjectChain_facet d P₀ P₁ Q i)) ≫
      edgePairInclusion d P₀ P₁ Q i ≫
      eqToHom ((edgeObjectChain_top d P₀ P₁ Q).symm.trans
        (congrArg (edgeObjectChain d P₀ P₁ Q) he.2.symm))

private theorem edgeObjectMap_id (E : Over ⦋1⦌ₛ) :
    edgeObjectMap d P₀ P₁ Q (𝟙 E)=𝟙 _ := by rw [edgeObjectMap,dite_eq_left rfl]; rfl

private theorem edgeObjectMap_comp {E F H : Over ⦋1⦌ₛ} (a : E ⟶ F) (b : F ⟶ H) :
    edgeObjectMap d P₀ P₁ Q (a≫b)=edgeObjectMap d P₀ P₁ Q a≫edgeObjectMap d P₀ P₁ Q b := by
  by_cases hEF : E=F
  · subst F
    have ha : a=𝟙 E := semiOver_hom_eq _ _
    subst a
    rw [Category.id_comp,edgeObjectMap_id,Category.id_comp]
  by_cases hFH : F=H
  · subst H
    have hb : b=𝟙 F := semiOver_hom_eq _ _
    subst b
    rw [Category.comp_id,edgeObjectMap_id,Category.comp_id]
  · have ha := edgeDistinctArrow_from_proper a hEF
    have hb := edgeDistinctArrow_from_proper b hFH
    exact False.elim (by rw [ha.2] at hb; exact (Nat.lt_irrefl _) hb.1)

private abbrev edgeChainDiagram : Over ⦋1⦌ₛ ⥤ ProjectiveChain (C:=C) where
  obj := edgeObjectChain d P₀ P₁ Q
  map := edgeObjectMap d P₀ P₁ Q
  map_id := edgeObjectMap_id d P₀ P₁ Q
  map_comp := edgeObjectMap_comp d P₀ P₁ Q

private def edgeDataPairing (E : Over ⦋1⦌ₛ) :
    QuasiSymmetricStructure d (edgeObjectChain d P₀ P₁ Q E) ((E.left.len : ℤ)-k) :=
  if h : E.left.len<1 then
    cast (by
      rw [edgeObjectChain,dite_eq_left h]
      have he : E.left.len=0 := by omega
      rw [he]
      congr 1
      omega) (quasiOfSymmetric d (edgeEndpoint d P₀ P₁ (properEdgeIndex E h)).structureData)
  else
    cast (by
      rw [edgeObjectChain,dite_eq_right h]
      have he : E=projectiveAdTop ⦋1⦌ₛ := edgeNonproper_eq_top E h
      change QuasiSymmetricStructure d Q.chain (1-k)=_
      rw [he]
      rfl) (quasiOfRelative d Q.relativeStructure)

private abbrev edgeAdData : ProjectiveAdData d k ⦋1⦌ₛ where
  chain := edgeChainDiagram d P₀ P₁ Q
  pairing := edgeDataPairing d P₀ P₁ Q

private theorem edgeDataPairing_facet (i : Fin 2) :
    HEq (edgeDataPairing d P₀ P₁ Q (edgeFacet i).obj)
      (quasiOfSymmetric d (edgeEndpoint d P₀ P₁ i).structureData) := by
  unfold edgeDataPairing
  rw [dite_eq_left (show (edgeFacet i).obj.left.len<1 from Nat.zero_lt_one)]
  apply (cast_heq _ _).trans
  rw [properEdgeIndex_facet]

private theorem edgeDataPairing_top :
    HEq (edgeDataPairing d P₀ P₁ Q (projectiveAdTop ⦋1⦌ₛ)) (quasiOfRelative d Q.relativeStructure) := by
  unfold edgeDataPairing
  rw [dite_eq_right (show ¬(projectiveAdTop ⦋1⦌ₛ).left.len<1 by decide)]
  exact cast_heq _ _

private def edgeBoundaryLeg (E : (properSimplexFaces ⦋1⦌ₛ).FullSubcategory) :
    (edgeObjectChain d P₀ P₁ Q E.obj) ⟶ binaryChain P₀.chain P₁.chain :=
  have hE : E.obj.left.len<1 := E.property
  let i := properEdgeIndex E.obj hE
  eqToHom ((congrArg (edgeObjectChain d P₀ P₁ Q) (properEdgeIndex_eq E.obj hE)).trans
    (edgeObjectChain_facet d P₀ P₁ Q i)) ≫ edgeBoundaryInclusion d P₀ P₁ i

private abbrev edgePairBoundaryCocone : Cocone (projectiveAdBoundaryDiagram d (edgeAdData d P₀ P₁ Q)) where
  pt := binaryChain P₀.chain P₁.chain
  ι := {
    app E := edgeBoundaryLeg d P₀ P₁ Q E
    naturality E F a := by
      cases properEdge_morphism_eq a
      have ha : a=𝟙 E := by
        apply ObjectProperty.hom_ext
        exact semiOver_hom_eq _ _
      subst a
      rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm }

private theorem edgeBoundaryLeg_facet (i : Fin 2) :
    edgeBoundaryLeg d P₀ P₁ Q (edgeFacet i) =
      eqToHom (edgeObjectChain_facet d P₀ P₁ Q i) ≫ edgeBoundaryInclusion d P₀ P₁ i := by
  unfold edgeBoundaryLeg
  dsimp only
  have aux (j : Fin 2) (hE : (edgeFacet i).obj = (edgeFacet j).obj) (hj : j=i) :
      eqToHom ((congrArg (edgeObjectChain d P₀ P₁ Q) hE).trans
        (edgeObjectChain_facet d P₀ P₁ Q j)) ≫ edgeBoundaryInclusion d P₀ P₁ j =
        eqToHom (edgeObjectChain_facet d P₀ P₁ Q i) ≫ edgeBoundaryInclusion d P₀ P₁ i := by
    subst j
    rfl
  exact aux _ (properEdgeIndex_eq (edgeFacet i).obj (edgeFacet i).property)
    (properEdgeIndex_facet i (edgeFacet i).property)

private theorem edgeBoundaryLeg_zero :
    edgeBoundaryLeg d P₀ P₁ Q (edgeFacet 0) =
      eqToHom ((edgeObjectChain_facet d P₀ P₁ Q 0).trans (congrArg SymmetricPoincareComplex.chain
        (edgeEndpoint_zero d P₀ P₁))) ≫ binaryChainInl _ _ := by
  rw [edgeBoundaryLeg_facet,edgeBoundaryInclusion_zero,←Category.assoc,eqToHom_trans]

private theorem edgeBoundaryLeg_one :
    edgeBoundaryLeg d P₀ P₁ Q (edgeFacet 1) =
      eqToHom ((edgeObjectChain_facet d P₀ P₁ Q 1).trans (congrArg SymmetricPoincareComplex.chain
        (edgeEndpoint_one d P₀ P₁))) ≫ binaryChainInr _ _ := by
  rw [edgeBoundaryLeg_facet,edgeBoundaryInclusion_one,←Category.assoc,eqToHom_trans]

private abbrev edgeFacetZeroIso :
    edgeObjectChain d P₀ P₁ Q (edgeFacet 0).obj ≅ P₀.chain :=
  eqToIso ((edgeObjectChain_facet d P₀ P₁ Q 0).trans (congrArg SymmetricPoincareComplex.chain
    (edgeEndpoint_zero d P₀ P₁)))

private abbrev edgeFacetOneIso :
    edgeObjectChain d P₀ P₁ Q (edgeFacet 1).obj ≅ P₁.chain :=
  eqToIso ((edgeObjectChain_facet d P₀ P₁ Q 1).trans (congrArg SymmetricPoincareComplex.chain
    (edgeEndpoint_one d P₀ P₁)))

private def edgePairBoundaryIsColimit : IsColimit (edgePairBoundaryCocone d P₀ P₁ Q) where
  desc s := binaryChainDesc ((edgeFacetZeroIso d P₀ P₁ Q).inv ≫ s.ι.app (edgeFacet 0))
    ((edgeFacetOneIso d P₀ P₁ Q).inv ≫ s.ι.app (edgeFacet 1))
  fac s E := by
    obtain ⟨i,rfl⟩ := properEdge_eq_facet E
    fin_cases i
    · change edgeBoundaryLeg d P₀ P₁ Q (edgeFacet 0) ≫ _=_
      rw [edgeBoundaryLeg_zero,Category.assoc,binaryChainInl_desc]
      change (edgeFacetZeroIso d P₀ P₁ Q).hom ≫ (edgeFacetZeroIso d P₀ P₁ Q).inv ≫ _=_
      exact Iso.hom_inv_id_assoc _ _
    · change edgeBoundaryLeg d P₀ P₁ Q (edgeFacet 1) ≫ _=_
      rw [edgeBoundaryLeg_one,Category.assoc,binaryChainInr_desc]
      change (edgeFacetOneIso d P₀ P₁ Q).hom ≫ (edgeFacetOneIso d P₀ P₁ Q).inv ≫ _=_
      exact Iso.hom_inv_id_assoc _ _
  uniq s m hm := by
    apply binaryChain_hom_ext
    · have h := hm (edgeFacet 0)
      change edgeBoundaryLeg d P₀ P₁ Q (edgeFacet 0) ≫ m=_ at h
      rw [edgeBoundaryLeg_zero,Category.assoc] at h
      rw [binaryChainInl_desc]
      exact ((cancel_epi (edgeFacetZeroIso d P₀ P₁ Q).hom).mp (h.trans (Iso.hom_inv_id_assoc _ _).symm))
    · have h := hm (edgeFacet 1)
      change edgeBoundaryLeg d P₀ P₁ Q (edgeFacet 1) ≫ m=_ at h
      rw [edgeBoundaryLeg_one,Category.assoc] at h
      rw [binaryChainInr_desc]
      exact ((cancel_epi (edgeFacetOneIso d P₀ P₁ Q).hom).mp (h.trans (Iso.hom_inv_id_assoc _ _).symm))

private theorem edgeTopInclusion_map (E : (properSimplexFaces ⦋1⦌ₛ).FullSubcategory) :
    (edgeChainDiagram d P₀ P₁ Q).map (projectiveAdTopInclusion E.obj)=
      edgeBoundaryLeg d P₀ P₁ Q E ≫ Q.inclusion ≫ eqToHom (edgeObjectChain_top d P₀ P₁ Q).symm := by
  change edgeObjectMap d P₀ P₁ Q (projectiveAdTopInclusion E.obj)=_
  have hn : E.obj≠projectiveAdTop ⦋1⦌ₛ := by
    intro h
    have he := E.property
    change E.obj.left.len<1 at he
    rw [h] at he
    exact (Nat.lt_irrefl _) he
  rw [edgeObjectMap,dite_eq_right hn]
  unfold edgeBoundaryLeg edgePairInclusion
  simp only [Category.assoc]

private theorem edgePairBoundary_desc :
    (edgePairBoundaryIsColimit d P₀ P₁ Q).desc (projectiveAdBoundaryCocone d (edgeAdData d P₀ P₁ Q))=
      Q.inclusion ≫ eqToHom (edgeObjectChain_top d P₀ P₁ Q).symm := by
  let h := edgePairBoundaryIsColimit d P₀ P₁ Q
  apply h.hom_ext
  intro E
  rw [h.fac]
  change (edgeChainDiagram d P₀ P₁ Q).map (projectiveAdTopInclusion E.obj)=
    edgeBoundaryLeg d P₀ P₁ Q E ≫ Q.inclusion ≫ eqToHom (edgeObjectChain_top d P₀ P₁ Q).symm
  exact edgeTopInclusion_map d P₀ P₁ Q E

omit [HasFiniteBiproducts C] in
private theorem quasiPush_transport {X Y Z : ProjectiveChain (C:=C)} {n m : ℤ}
    (hXY : X=Y) (hn : n=m) (p : QuasiSymmetricStructure d X n) (q : QuasiSymmetricStructure d Y m)
    (hp : HEq p q) (f : Y ⟶ Z) :
    cast (congrArg (QuasiSymmetricStructure d Z) hn)
      (quasiSymmetricPush d (eqToHom hXY ≫ f) n p)=quasiSymmetricPush d f m q := by
  subst Y m
  have h : p=q := eq_of_heq hp
  subst q
  simp

private theorem edgeBoundaryFacetTerm_zero :
    projectiveAdBoundaryFacetTerm d (edgeAdData d P₀ P₁ Q) (edgePairBoundaryCocone d P₀ P₁ Q)
      (by decide) (0:Fin 2)=
      quasiSymmetricPush d (binaryChainInl P₀.chain P₁.chain) ((1:ℤ)-k-1)
        (quasiOfSymmetric d P₀.structureData) := by
  change cast _ (quasiSymmetricPush d (edgeBoundaryLeg d P₀ P₁ Q (edgeFacet 0)) _
    (edgeDataPairing d P₀ P₁ Q (edgeFacet 0).obj))=_
  rw [edgeBoundaryLeg_zero]
  apply quasiPush_transport d
  · change (0:ℤ)-k=1-k-1
    omega
  · exact (edgeDataPairing_facet d P₀ P₁ Q 0).trans (by rw [edgeEndpoint_zero])

private theorem edgeBoundaryFacetTerm_one :
    projectiveAdBoundaryFacetTerm d (edgeAdData d P₀ P₁ Q) (edgePairBoundaryCocone d P₀ P₁ Q)
      (by decide) (1:Fin 2)=
      quasiSymmetricPush d (binaryChainInr P₀.chain P₁.chain) ((1:ℤ)-k-1)
        (quasiOfSymmetric d P₁.structureData) := by
  change cast _ (quasiSymmetricPush d (edgeBoundaryLeg d P₀ P₁ Q (edgeFacet 1)) _
    (edgeDataPairing d P₀ P₁ Q (edgeFacet 1).obj))=_
  rw [edgeBoundaryLeg_one]
  apply quasiPush_transport d
  · change (0:ℤ)-k=1-k-1
    omega
  · exact (edgeDataPairing_facet d P₀ P₁ Q 1).trans (by rw [edgeEndpoint_one])

private theorem edgePairBoundary_pairing :
    quasiOfSymmetric d Q.relativeStructure.boundaryStructure =
      projectiveAdBoundaryPairing d (edgeAdData d P₀ P₁ Q) (edgePairBoundaryCocone d P₀ P₁ Q) := by
  rw [Q.boundary,projectiveAdBoundaryPairing,dite_eq_left (by decide),Fin.sum_univ_two,
    edgeBoundaryFacetTerm_zero,edgeBoundaryFacetTerm_one]
  have h₀ : orientationSign ((0:Fin 2).val:ℤ)=1 := by decide
  have h₁ : orientationSign ((1:Fin 2).val:ℤ)= -1 := by decide
  rw [h₀,h₁]
  change quasiOfSymmetric d (orthogonalSymmetricStructure d P₀.structureData
    (negativeSymmetricStructure d P₁.structureData)) =
      (1:ℤ) • quasiSymmetricPush d (binaryChainInl P₀.chain P₁.chain) _
        (quasiOfSymmetric d P₀.structureData) + (-1:ℤ) •
        quasiSymmetricPush d (binaryChainInr P₀.chain P₁.chain) _ (quasiOfSymmetric d P₁.structureData)
  rw [one_smul,neg_one_zsmul]
  apply Prod.ext
  · change pushPairing d (binaryChainInl P₀.chain P₁.chain) _ P₀.structureData.leading +
      pushPairing d (binaryChainInr P₀.chain P₁.chain) _ (-P₁.structureData.leading) =
      pushPairing d (binaryChainInl P₀.chain P₁.chain) _ P₀.structureData.leading -
        pushPairing d (binaryChainInr P₀.chain P₁.chain) _ P₁.structureData.leading
    rw [map_neg]
    exact (sub_eq_add_neg _ _).symm
  · funext s
    change pushPairing d (binaryChainInl P₀.chain P₁.chain) _ (P₀.structureData.higher s) +
      pushPairing d (binaryChainInr P₀.chain P₁.chain) _ (-P₁.structureData.higher s) =
      pushPairing d (binaryChainInl P₀.chain P₁.chain) _ (P₀.structureData.higher s) -
        pushPairing d (binaryChainInr P₀.chain P₁.chain) _ (P₁.structureData.higher s)
    rw [map_neg]
    exact (sub_eq_add_neg _ _).symm

private theorem edgeRelativeTransport {B X Y : ProjectiveChain (C:=C)} {n : ℤ}
    (e : X=Y) (f : B ⟶ X) (g : B ⟶ Y) (hg : g=f≫eqToHom e)
    (p : RelativeSymmetricStructure d f n) (hp : relativeSymmetricNondegenerate d p) :
    ∃ q : RelativeSymmetricStructure d g n,
      q.boundaryStructure=p.boundaryStructure ∧ HEq (quasiOfRelative d q) (quasiOfRelative d p) ∧
      relativeSymmetricNondegenerate d q := by
  subst Y
  rw [eqToHom_refl,Category.comp_id] at hg
  subst g
  exact ⟨p,rfl,HEq.rfl,hp⟩

private theorem edgePairTopPoincare : projectiveAdTopPoincare d (edgeAdData d P₀ P₁ Q) := by
  let c := edgePairBoundaryCocone d P₀ P₁ Q
  let hc := edgePairBoundaryIsColimit d P₀ P₁ Q
  let f := hc.desc (projectiveAdBoundaryCocone d (edgeAdData d P₀ P₁ Q))
  have hf : f=Q.inclusion ≫ eqToHom (edgeObjectChain_top d P₀ P₁ Q).symm :=
    edgePairBoundary_desc d P₀ P₁ Q
  obtain ⟨q,hq,hq',hn⟩ := edgeRelativeTransport d (edgeObjectChain_top d P₀ P₁ Q).symm
    Q.inclusion f hf Q.relativeStructure Q.nondegenerate
  refine ⟨c,hc,?_,?_,q,?_,?_,hn⟩
  · exact binaryProjectiveChain_bounded P₀.bounded P₁.bounded
  · intro i
    change IsSplitMono (f.f i)
    rw [hf,HomologicalComplex.comp_f,HomologicalComplex.eqToHom_f]
    let _ := Q.split i
    infer_instance
  · rw [hq]
    exact edgePairBoundary_pairing d P₀ P₁ Q
  · exact eq_of_heq (hq'.trans (edgeDataPairing_top d P₀ P₁ Q).symm)

private theorem overZero_mapVertex (i : Fin 2) (E : Over ⦋0⦌ₛ) :
    (Over.map (edgeVertex i)).obj E=(edgeFacet i).obj := by
  rw [vertexOver_eq_top E]
  change Over.mk (𝟙 ⦋0⦌ₛ ≫ edgeVertex i)=_
  rw [Category.id_comp]

private theorem edgeEndpointDegree (k : ℤ) : (1:ℤ)-k-1=(⦋0⦌ₛ.len:ℤ)-k := by
  change (1:ℤ)-k-1=0-k
  omega

private abbrev edgeEndpointAsVertex (i : Fin 2) : SymmetricPoincareComplex d ((⦋0⦌ₛ.len:ℤ)-k) :=
  cast (congrArg (SymmetricPoincareComplex d) (edgeEndpointDegree k))
    (edgeEndpoint d P₀ P₁ i)

private theorem edgeAdData_restrict_vertex (i : Fin 2) :
    (edgeAdData d P₀ P₁ Q).restrict d (edgeVertex i)=
      vertexAdData d rfl (edgeEndpointAsVertex d P₀ P₁ i) := by
  let A := (edgeAdData d P₀ P₁ Q).restrict d (edgeVertex i)
  let B := vertexAdData d rfl (edgeEndpointAsVertex d P₀ P₁ i)
  have ho (E : Over ⦋0⦌ₛ) : A.chain.obj E=B.chain.obj E := by
    change edgeObjectChain d P₀ P₁ Q ((Over.map (edgeVertex i)).obj E)=
      (edgeEndpointAsVertex d P₀ P₁ i).chain
    rw [overZero_mapVertex,edgeObjectChain_facet]
    exact (castPoincareComplex_chain d (edgeEndpointDegree k) (edgeEndpoint d P₀ P₁ i)).symm
  have hchain : A.chain=B.chain := by
    fapply CategoryTheory.Functor.ext
    · exact ho
    · intro E F a
      have he : E=F := (vertexOver_eq_top E).trans (vertexOver_eq_top F).symm
      subst F
      have ha : a=𝟙 E := semiOver_hom_eq _ _
      subst a
      rw [A.chain.map_id,B.chain.map_id,Category.id_comp,eqToHom_trans,eqToHom_refl]
  apply projectiveAdData_ext_heq d hchain
  intro E
  have ha := projectiveAdData_restrict_pairing_heq d (edgeAdData d P₀ P₁ Q) (edgeVertex i) E
  let P := edgeEndpointAsVertex d P₀ P₁ i
  have hb : HEq (B.pairing E) (quasiOfSymmetric d P.structureData) := by
    have he : (⦋0⦌ₛ.len:ℤ)-k = (E.left.len:ℤ)-k := by
      have hle := semiSimplex_len_le E.hom
      change E.left.len≤0 at hle
      change (0:ℤ)-k = (E.left.len:ℤ)-k
      omega
    change HEq (cast (congrArg (QuasiSymmetricStructure d P.chain) he)
      (quasiOfSymmetric d P.structureData)) _
    exact cast_heq _ _
  exact ha.trans ((dependentValue_heq (edgeDataPairing d P₀ P₁ Q) (overZero_mapVertex i E)).trans
    ((edgeDataPairing_facet d P₀ P₁ Q i).trans
      ((castPoincareComplex_pairing d (edgeEndpointDegree k) (edgeEndpoint d P₀ P₁ i)).symm.trans hb.symm)))

private theorem edgePairInclusion_split (i : Fin 2) (j : ℤ) :
    IsSplitMono ((edgePairInclusion d P₀ P₁ Q i).f j) := by
  fin_cases i
  · have h : edgePairInclusion d P₀ P₁ Q 0 =
        eqToHom (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_zero d P₀ P₁)) ≫
          binaryChainInl _ _ ≫ Q.inclusion := by rw [edgePairInclusion,edgeBoundaryInclusion_zero,Category.assoc]
    change IsSplitMono ((edgePairInclusion d P₀ P₁ Q 0).f j)
    rw [h,HomologicalComplex.comp_f,HomologicalComplex.comp_f,HomologicalComplex.eqToHom_f]
    let _ : IsSplitMono ((binaryChainInl P₀.chain P₁.chain).f j) :=
      ⟨⟨(binaryChainFst P₀.chain P₁.chain).f j,congrArg (fun a : P₀.chain ⟶ P₀.chain=>a.f j)
        (binaryChainInl_fst P₀.chain P₁.chain)⟩⟩
    let _ := Q.split j
    infer_instance
  · have h : edgePairInclusion d P₀ P₁ Q 1 =
        eqToHom (congrArg SymmetricPoincareComplex.chain (edgeEndpoint_one d P₀ P₁)) ≫
          binaryChainInr _ _ ≫ Q.inclusion := by rw [edgePairInclusion,edgeBoundaryInclusion_one,Category.assoc]
    change IsSplitMono ((edgePairInclusion d P₀ P₁ Q 1).f j)
    rw [h,HomologicalComplex.comp_f,HomologicalComplex.comp_f,HomologicalComplex.eqToHom_f]
    let _ : IsSplitMono ((binaryChainInr P₀.chain P₁.chain).f j) :=
      ⟨⟨(binaryChainSnd P₀.chain P₁.chain).f j,congrArg (fun a : P₁.chain ⟶ P₁.chain=>a.f j)
        (binaryChainInr_snd P₀.chain P₁.chain)⟩⟩
    let _ := Q.split j
    infer_instance

private theorem edgeObjectMap_split {E F : Over ⦋1⦌ₛ} (a : E ⟶ F) (i : ℤ) :
    IsSplitMono ((edgeObjectMap d P₀ P₁ Q a).f i) := by
  by_cases h : E=F
  · rw [edgeObjectMap,dite_eq_left h,HomologicalComplex.eqToHom_f]
    infer_instance
  · rw [edgeObjectMap,dite_eq_right h,HomologicalComplex.comp_f,HomologicalComplex.comp_f]
    simp only [HomologicalComplex.eqToHom_f]
    let _ := edgePairInclusion_split d P₀ P₁ Q (properEdgeIndex E (edgeDistinctArrow_from_proper a h).1) i
    infer_instance

variable [HasZeroObject (Karoubi C)]

private theorem edgeAdData_isAd : (edgeAdData d P₀ P₁ Q).IsAd d := by
  refine ⟨?_,?_,?_⟩
  · intro E
    change boundedProjectiveChain (edgeObjectChain d P₀ P₁ Q E)
    by_cases h : E.left.len<1
    · rw [edgeObjectChain,dite_eq_left h]
      exact (edgeEndpoint d P₀ P₁ (properEdgeIndex E h)).bounded
    · rw [edgeObjectChain,dite_eq_right h]
      exact Q.bounded
  · intro E F a i
    exact edgeObjectMap_split d P₀ P₁ Q a i
  · intro T f
    have hT := semiSimplex_len_le f
    rcases T with ⟨m⟩
    change m≤1 at hT
    have he : m=0 ∨ m=1 := by omega
    rcases he with rfl|rfl
    · obtain ⟨i,hi⟩ := properEdge_eq_facet ⟨Over.mk f,Nat.zero_lt_one⟩
      have hf : f=edgeVertex i := by
        apply SemiSimplexCategory.hom_ext
        apply DFunLike.ext
        intro a
        have he := congrArg (fun E : (properSimplexFaces ⦋1⦌ₛ).FullSubcategory =>
          ((SemiSimplexCategory.homEquiv E.obj.hom) (Fin.last E.obj.left.len)).val) hi
        have ha : a=0 := Fin.fin_one_eq_zero a
        subst a
        exact Fin.eq_of_val_eq he
      rw [hf,edgeAdData_restrict_vertex]
      exact vertexAdTopPoincare d rfl _
    · have hf : f=𝟙 ⦋1⦌ₛ := by
        apply SemiSimplexCategory.hom_ext
        rw [SemiSimplexCategory.homEquiv_id]
        apply DFunLike.ext
        intro i
        exact (SemiSimplexCategory.homEquiv f).strictMono.apply_eq
      rw [hf,ProjectiveAdData.restrict_id]
      exact edgePairTopPoincare d P₀ P₁ Q

def projectiveAdOfEdgePair : ProjectiveAd d k ⦋1⦌ₛ :=
  ⟨edgeAdData d P₀ P₁ Q,edgeAdData_isAd d P₀ P₁ Q⟩

private theorem projectiveAdOfEdgePair_vertex (i : Fin 2) :
    projectiveAdRestriction d (edgeVertex i) (projectiveAdOfEdgePair d P₀ P₁ Q)=
      projectiveAdOfVertexComplex d k
        (cast (congrArg (SymmetricPoincareComplex d) (by omega : (1:ℤ)-k-1= -k)) (edgeEndpoint d P₀ P₁ i)) := by
  apply Subtype.ext
  change (edgeAdData d P₀ P₁ Q).restrict d (edgeVertex i)=_
  rw [edgeAdData_restrict_vertex]
  unfold projectiveAdOfVertexComplex edgeEndpointAsVertex
  congr 1
  rw [cast_cast]

theorem projectiveAdOfEdgePair_vertex_zero :
    projectiveAdRestriction d (edgeVertex 0) (projectiveAdOfEdgePair d P₀ P₁ Q)=
      projectiveAdOfVertexComplex d k
        (cast (congrArg (SymmetricPoincareComplex d) (by omega : (1:ℤ)-k-1= -k)) P₀) := by
  rw [projectiveAdOfEdgePair_vertex,edgeEndpoint_zero]

theorem projectiveAdOfEdgePair_vertex_one :
    projectiveAdRestriction d (edgeVertex 1) (projectiveAdOfEdgePair d P₀ P₁ Q)=
      projectiveAdOfVertexComplex d k
        (cast (congrArg (SymmetricPoincareComplex d) (by omega : (1:ℤ)-k-1= -k)) P₁) := by
  rw [projectiveAdOfEdgePair_vertex,edgeEndpoint_one]

def EdgePairData.ofRelative {B Y : ProjectiveChain (C:=C)}
    (hB : B=binaryChain P₀.chain P₁.chain)
    (f : B ⟶ Y) (p : RelativeSymmetricStructure d f (1-k))
    (hY : boundedProjectiveChain Y) (hs : ∀ i, IsSplitMono (f.f i))
    (hS : HEq p.boundaryStructure
      (orthogonalSymmetricStructure d P₀.structureData (negativeSymmetricStructure d P₁.structureData)))
    (hp : relativeSymmetricNondegenerate d p) : EdgePairData d P₀ P₁ := by
  subst B
  exact ⟨Y,hY,f,hs,p,eq_of_heq hS,hp⟩

def EdgePairData.ofPoincarePair (R : SymmetricPoincarePair d (1-k))
    (hB : R.boundaryChain=binaryChain P₀.chain P₁.chain)
    (hS : HEq R.relativeStructure.boundaryStructure
      (orthogonalSymmetricStructure d P₀.structureData (negativeSymmetricStructure d P₁.structureData)))
    (hs : ∀ i, IsSplitMono (R.inclusion.f i)) : EdgePairData d P₀ P₁ :=
  EdgePairData.ofRelative d P₀ P₁ hB R.inclusion R.relativeStructure R.bounded hs hS
    (symmetricPoincarePair_nondegenerate d R)


end Novikov.AdditiveAdjoint
