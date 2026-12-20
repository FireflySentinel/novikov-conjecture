module

public import Novikov.ProjectiveStableHurewicz
public import Novikov.ProjectiveCobordismGroups
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Opposite HomologicalComplex
open scoped Classical Simplicial TensorProduct

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

private abbrev triangleFacet (i : Fin 3) : Over ⦋2⦌ₛ :=
  (projectiveAdFacet ⦋2⦌ₛ (by decide) i).obj

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
private theorem semiOver_eq_of_same_length {S : SemiSimplexCategory} {E F : Over S} (a : E ⟶ F)
    (h : E.left.len = F.left.len) : E = F := by
  apply semiSimplexOver_eq_of_range_eq
  apply Set.eq_of_subset_of_ncard_le
  · rintro j ⟨i,hi⟩
    refine ⟨SemiSimplexCategory.homEquiv a.left i,?_⟩
    have ha := congrArg SemiSimplexCategory.homEquiv (Over.w a)
    rw [SemiSimplexCategory.homEquiv_comp] at ha
    exact (congrArg (fun f => f i) ha).trans hi
  · rw [Set.ncard_range_of_injective (SemiSimplexCategory.homEquiv F.hom).injective,
      Set.ncard_range_of_injective (SemiSimplexCategory.homEquiv E.hom).injective]
    simp [h]
  · exact Set.toFinite _

private theorem triangleFacet_injective : Function.Injective triangleFacet := by
  intro i j h
  have hr : ({i} : Set (Fin 3))ᶜ = {j}ᶜ :=
    (projectiveAdFacet_range ⦋2⦌ₛ (by decide) i).symm.trans
      ((congrArg (fun E : Over ⦋2⦌ₛ => Set.range (SemiSimplexCategory.homEquiv E.hom)) h).trans
        (projectiveAdFacet_range ⦋2⦌ₛ (by decide) j))
  simpa using compl_injective hr

private theorem triangleFacet_exists (E : Over ⦋2⦌ₛ) (he : E.left.len = 1) :
    ∃ i : Fin 3, E = triangleFacet i := by
  let a := SemiSimplexCategory.homEquiv E.hom
  have hc : (Set.range a).ncard = 2 := by
    rw [Set.ncard_range_of_injective a.injective]
    simp [he]
  have h : ∃ i : Fin 3, i ∉ Set.range a := by
    by_contra! h
    have hr : Set.range a = Set.univ := Set.eq_univ_of_forall h
    rw [hr,Set.ncard_univ] at hc
    norm_num at hc
  obtain ⟨i,hi⟩ := h
  refine ⟨i,semiSimplexOver_eq_of_range_eq ?_⟩
  rw [projectiveAdFacet_range]
  apply Set.eq_of_subset_of_ncard_le
  · intro j hj
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    exact fun hji => hi (hji ▸ hj)
  · rw [Set.ncard_compl,hc]
    simp
  · exact Set.toFinite _

private def triangleFacetIndex (E : Over ⦋2⦌ₛ) (he : E.left.len = 1) : Fin 3 :=
  (triangleFacet_exists E he).choose

private theorem triangleFacetIndex_eq (E : Over ⦋2⦌ₛ) (he : E.left.len = 1) :
    E = triangleFacet (triangleFacetIndex E he) :=
  (triangleFacet_exists E he).choose_spec

private theorem triangleFacetIndex_facet (i : Fin 3) (he : (triangleFacet i).left.len = 1) :
    triangleFacetIndex (triangleFacet i) he = i :=
  triangleFacet_injective (triangleFacetIndex_eq _ _).symm

private def trianglePoincareBoundary {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n) :
    SymmetricPoincareComplex d n :=
  orthogonalPoincareComplex d (P 0)
    (orthogonalPoincareComplex d (negativeSymmetricComplex d (P 1)) (P 2))

private theorem trianglePoincareBoundary_null (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (h : symmetricLClass d (P 0) + symmetricLClass d (P 2) = symmetricLClass d (P 1)) :
    geometricNull d (trianglePoincareBoundary d P) := by
  apply geometricNull_of_symmetricLClass_zero d H J
  unfold trianglePoincareBoundary
  rw [orthogonalPoincareComplex_class,orthogonalPoincareComplex_class,negativeSymmetricComplex_class,←h]
  abel

private theorem trianglePoincarePair_exists (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) {k : ℤ}
    (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (h : symmetricLClass d (P 0) + symmetricLClass d (P 2) = symmetricLClass d (P 1)) :
    ∃ R : SymmetricPoincarePair d (2-(k+1)), R.boundary d = trianglePoincareBoundary d P ∧
      ∀ i, IsSplitMono (R.inclusion.f i) := by
  let B := trianglePoincareBoundary d P
  have hn := trianglePoincareBoundary_null d H J P h
  obtain ⟨T,hT⟩ := hn
  let e : (2-(k+1)-1)+1 = 2-(k+1) := by omega
  let T' := cast (congrArg (SymmetricPoincarePair d) e) T
  have hT' : T'.boundary d = B := by
    change (cast (congrArg (SymmetricPoincarePair d) e) T).boundary d = B
    rw [cast_symmetricPair_boundary d T e,hT,cast_cast]
    rfl
  obtain ⟨R,hR,hs⟩ := symmetricPoincarePair_splitMono d T'
  exact ⟨R,hR.trans hT',hs⟩

private abbrev triangleBoundaryChain {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n) :
    ProjectiveChain (C:=C) :=
  binaryChain (P 0).chain (binaryChain (P 1).chain (P 2).chain)

private def triangleBoundaryInclusion {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n) (i : Fin 3) :
    (P i).chain ⟶ triangleBoundaryChain d P := by
  let X := (P 0).chain
  let Y := (P 1).chain
  let Z := (P 2).chain
  refine Fin.cases (binaryChainInl X (binaryChain Y Z)) (Fin.cases
    (binaryChainInl Y Z ≫ binaryChainInr X (binaryChain Y Z)) (fun j => ?_)) i
  have h : j = 0 := Fin.fin_one_eq_zero j
  subst j
  exact binaryChainInr Y Z ≫ binaryChainInr X (binaryChain Y Z)

omit [HasZeroObject (Karoubi C)] in
private theorem triangleBoundaryInclusion_split {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (i : Fin 3) (a : ℤ) : IsSplitMono ((triangleBoundaryInclusion d P i).f a) := by
  let hleft (X Y : ProjectiveChain (C:=C)) : IsSplitMono ((binaryChainInl X Y).f a) :=
    ⟨⟨⟨(binaryChainFst X Y).f a,congrArg (fun f => f.f a) (binaryChainInl_fst X Y)⟩⟩⟩
  let hright (X Y : ProjectiveChain (C:=C)) : IsSplitMono ((binaryChainInr X Y).f a) :=
    ⟨⟨⟨(binaryChainSnd X Y).f a,congrArg (fun f => f.f a) (binaryChainInr_snd X Y)⟩⟩⟩
  fin_cases i
  · change IsSplitMono ((binaryChainInl (P 0).chain (binaryChain (P 1).chain (P 2).chain)).f a)
    infer_instance
  · change IsSplitMono ((binaryChainInl (P 1).chain (P 2).chain).f a ≫
      (binaryChainInr (P 0).chain (binaryChain (P 1).chain (P 2).chain)).f a)
    infer_instance
  · change IsSplitMono ((binaryChainInr (P 1).chain (P 2).chain).f a ≫
      (binaryChainInr (P 0).chain (binaryChain (P 1).chain (P 2).chain)).f a)
    infer_instance

private def triangleNonvertices : ObjectProperty (Over ⦋2⦌ₛ) :=
  fun E => 0 < E.left.len

private theorem triangleNonvertices_top : triangleNonvertices (projectiveAdTop ⦋2⦌ₛ) :=
  Nat.zero_lt_succ 1

private theorem triangleNonvertices_up {E F : Over ⦋2⦌ₛ} (f : E ⟶ F) :
    triangleNonvertices E → triangleNonvertices F :=
  fun h => h.trans_le (semiSimplex_len_le f.left)

private theorem triangleNonvertex_hom_lt {E F : triangleNonvertices.FullSubcategory} (f : E ⟶ F)
    (h : E ≠ F) : E.obj.left.len = 1 ∧ F.obj = projectiveAdTop ⦋2⦌ₛ := by
  have hE : 0 < E.obj.left.len := E.property
  have hF : F.obj.left.len ≤ 2 := semiSimplex_len_le F.obj.hom
  have hEF : E.obj.left.len < F.obj.left.len := by
    refine lt_of_le_of_ne (semiSimplex_len_le f.hom.left) (fun he => ?_)
    exact h (ObjectProperty.FullSubcategory.ext (semiOver_eq_of_same_length f.hom he))
  refine ⟨by omega,semiOver_eq_of_same_length (projectiveAdTopInclusion F.obj) ?_⟩
  change F.obj.left.len = 2
  omega

private abbrev triangleNonvertexObject {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (Y : ProjectiveChain (C:=C)) (E : triangleNonvertices.FullSubcategory) :
    ProjectiveChain (C:=C) :=
  if he : E.obj.left.len = 1 then (P (triangleFacetIndex E.obj he)).chain else Y

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
private theorem triangleNonvertexObject_top {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (Y : ProjectiveChain (C:=C)) :
    triangleNonvertexObject d P Y ⟨projectiveAdTop ⦋2⦌ₛ,triangleNonvertices_top⟩ = Y :=
  dite_eq_right (by change ¬ (2:ℕ) = 1; decide)

private def triangleNonvertexMap {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y)
    {E F : triangleNonvertices.FullSubcategory} (f : E ⟶ F) :
    triangleNonvertexObject d P Y E ⟶ triangleNonvertexObject d P Y F :=
  if h : E = F then eqToHom (congrArg (triangleNonvertexObject d P Y) h)
  else
    let he := triangleNonvertex_hom_lt f h
    let i := triangleFacetIndex E.obj he.1
    let eE : triangleNonvertexObject d P Y E = (P i).chain := dite_eq_left he.1
    let eF : triangleNonvertexObject d P Y F = Y :=
      (congrArg (triangleNonvertexObject d P Y)
        (ObjectProperty.FullSubcategory.ext he.2)).trans (triangleNonvertexObject_top d P Y)
    eqToHom eE ≫ triangleBoundaryInclusion d P i ≫ b ≫ eqToHom eF.symm

omit [HasZeroObject (Karoubi C)] in
private theorem triangleNonvertexMap_id {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y)
    (E : triangleNonvertices.FullSubcategory) :
    triangleNonvertexMap d P b (𝟙 E) = 𝟙 _ := by
  rw [triangleNonvertexMap,dite_eq_left rfl]
  rfl

private def triangleNonvertexDiagram {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) :
    triangleNonvertices.FullSubcategory ⥤ ProjectiveChain (C:=C) where
  obj := triangleNonvertexObject d P Y
  map := triangleNonvertexMap d P b
  map_id := triangleNonvertexMap_id d P b
  map_comp {E F G} f g := by
    by_cases hEF : E = F
    · subst F
      have h : f = 𝟙 E := ObjectProperty.hom_ext _ (semiOver_hom_eq _ _)
      subst f
      rw [Category.id_comp,triangleNonvertexMap_id,Category.id_comp]
    by_cases hFG : F = G
    · subst G
      have h : g = 𝟙 F := ObjectProperty.hom_ext _ (semiOver_hom_eq _ _)
      subst g
      rw [Category.comp_id,triangleNonvertexMap_id,Category.comp_id]
    have hf := (triangleNonvertex_hom_lt f hEF).2
    have hg := (triangleNonvertex_hom_lt g hFG).1
    rw [hf] at hg
    contradiction

private def triangleChain {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) :
    Over ⦋2⦌ₛ ⥤ ProjectiveChain (C:=C) :=
  zeroExtendFunctorAt z hz triangleNonvertices triangleNonvertices_up (triangleNonvertexDiagram d P b)

omit [HasZeroObject (Karoubi C)] in
private theorem triangleChain_edge {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y)
    (E : Over ⦋2⦌ₛ) (he : E.left.len = 1) :
    (triangleChain d P z hz b).obj E = (P (triangleFacetIndex E he)).chain := by
  have h : triangleNonvertices E := by change 0 < E.left.len; omega
  exact (zeroExtendObjectAt_eq z triangleNonvertices (triangleNonvertexDiagram d P b) E h).trans
    (dite_eq_left he)

omit [HasZeroObject (Karoubi C)] in
private theorem triangleChain_top {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) :
    (triangleChain d P z hz b).obj (projectiveAdTop ⦋2⦌ₛ) = Y :=
  (zeroExtendObjectAt_eq z _ _ _ triangleNonvertices_top).trans (triangleNonvertexObject_top d P Y)

omit [HasZeroObject (Karoubi C)] in
private theorem triangleChain_facet {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) (i : Fin 3) :
    (triangleChain d P z hz b).obj (triangleFacet i) = (P i).chain := by
  exact (triangleChain_edge d P z hz b _ rfl).trans
    (congrArg (fun j => (P j).chain) (triangleFacetIndex_facet i rfl))

private def triangleEdgeInclusion {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y)
    (E : Over ⦋2⦌ₛ) (he : E.left.len = 1) :
    (triangleChain d P z hz b).obj E ⟶ (triangleChain d P z hz b).obj (projectiveAdTop ⦋2⦌ₛ) :=
  let j := triangleFacetIndex E he
  let e : (triangleChain d P z hz b).obj E ⟶ (P j).chain :=
    eqToHom (triangleChain_edge d P z hz b E he)
  let t : Y ⟶ (triangleChain d P z hz b).obj (projectiveAdTop ⦋2⦌ₛ) :=
    eqToHom (triangleChain_top d P z hz b).symm
  e ≫ triangleBoundaryInclusion d P j ≫ b ≫ t

omit [HasZeroObject (Karoubi C)] in
private theorem triangleChain_map_from_edge {n : ℤ} (P₀ : Fin 3 → SymmetricPoincareComplex d n)
    (z₀ : ProjectiveChain (C:=C)) (hz₀ : IsZero z₀) {Y₀ : ProjectiveChain (C:=C)}
    (b₀ : triangleBoundaryChain d P₀ ⟶ Y₀) {E : Over ⦋2⦌ₛ} (he : E.left.len = 1) :
    (triangleChain d P₀ z₀ hz₀ b₀).map (projectiveAdTopInclusion E) =
      triangleEdgeInclusion d P₀ z₀ hz₀ b₀ E he := by
  let f := projectiveAdTopInclusion E
  have hp : triangleNonvertices E := by change 0 < E.left.len; omega
  have hne : (⟨E,hp⟩ : triangleNonvertices.FullSubcategory) ≠
      ⟨projectiveAdTop ⦋2⦌ₛ,triangleNonvertices_top⟩ := by
    intro h
    have hh := congrArg (fun F : triangleNonvertices.FullSubcategory => F.obj.left.len) h
    change E.left.len = 2 at hh
    omega
  change zeroExtendArrowAt z₀ triangleNonvertices triangleNonvertices_up (triangleNonvertexDiagram d P₀ b₀) f = _
  rw [zeroExtendArrowAt,dite_eq_left hp]
  change eqToHom _ ≫ triangleNonvertexMap d P₀ b₀ (ObjectProperty.homMk f) ≫ eqToHom _ = _
  rw [triangleNonvertexMap,dite_eq_right hne]
  let D := triangleNonvertexDiagram d P₀ b₀
  let T := projectiveAdTop ⦋2⦌ₛ
  let j := triangleFacetIndex E he
  let hE : (triangleChain d P₀ z₀ hz₀ b₀).obj E = D.obj ⟨E,hp⟩ :=
    zeroExtendObjectAt_eq z₀ triangleNonvertices D E hp
  let hE' : D.obj ⟨E,hp⟩ = (P₀ j).chain := dite_eq_left he
  let hT : Y₀ = D.obj ⟨T,triangleNonvertices_top⟩ :=
    (triangleNonvertexObject_top d P₀ Y₀).symm
  let hT' : D.obj ⟨T,triangleNonvertices_top⟩ = (triangleChain d P₀ z₀ hz₀ b₀).obj T :=
    (zeroExtendObjectAt_eq z₀ triangleNonvertices D T triangleNonvertices_top).symm
  change eqToHom hE ≫ (eqToHom hE' ≫ triangleBoundaryInclusion d P₀ j ≫ b₀ ≫ eqToHom hT) ≫ eqToHom hT' =
    eqToHom (hE.trans hE') ≫ triangleBoundaryInclusion d P₀ j ≫ b₀ ≫ eqToHom (hT.trans hT')
  simp only [Category.assoc,eqToHom_trans,eqToHom_trans_assoc]

omit [HasZeroObject (Karoubi C)] in
private theorem triangleChain_map_split {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) (hs : ∀ i, IsSplitMono (b.f i))
    {E F : Over ⦋2⦌ₛ} (a : E ⟶ F) (i : ℤ) :
    IsSplitMono (((triangleChain d P z hz b).map a).f i) := by
  by_cases hEF : E = F
  · subst F
    have h : a = 𝟙 E := semiOver_hom_eq _ _
    subst a
    rw [CategoryTheory.Functor.map_id,HomologicalComplex.id_f]
    infer_instance
  by_cases he : 0 < E.left.len
  · have hle := semiSimplex_len_le a.left
    have hlt : E.left.len < F.left.len :=
      lt_of_le_of_ne hle (fun h => hEF (semiOver_eq_of_same_length a h))
    have hf := semiSimplex_len_le F.hom
    change F.left.len ≤ 2 at hf
    have hF : F = projectiveAdTop ⦋2⦌ₛ :=
      semiOver_eq_of_same_length (projectiveAdTopInclusion F) (by change F.left.len = 2; omega)
    subst F
    rw [semiOver_hom_eq a (projectiveAdTopInclusion E),
      triangleChain_map_from_edge d P z hz b (by change _ < 2 at hlt; omega)]
    simp only [triangleEdgeInclusion,HomologicalComplex.comp_f,HomologicalComplex.eqToHom_f]
    let _ := triangleBoundaryInclusion_split d P (triangleFacetIndex E (by omega)) i
    let _ := hs i
    infer_instance
  · have h := zeroExtendObjAt_zero z hz triangleNonvertices triangleNonvertices_up
      (triangleNonvertexDiagram d P b) E he
    have hi := (HomologicalComplex.eval (Karoubi C) (ComplexShape.down ℤ) i).map_isZero h
    exact ⟨⟨⟨0,hi.eq_of_src _ _⟩⟩⟩

private def triangleBoundaryLeg {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) (E : (properSimplexFaces ⦋2⦌ₛ).FullSubcategory) :
    (triangleChain d P z hz b).obj E.obj ⟶ triangleBoundaryChain d P :=
  if he : E.obj.left.len = 1 then
    eqToHom (triangleChain_edge d P z hz b E.obj he) ≫
      triangleBoundaryInclusion d P (triangleFacetIndex E.obj he)
  else 0

omit [HasZeroObject (Karoubi C)] in
private theorem triangleBoundaryLeg_facet {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) (i : Fin 3) :
    triangleBoundaryLeg d P z hz b (projectiveAdFacet ⦋2⦌ₛ (by decide) i) =
      eqToHom (triangleChain_facet d P z hz b i) ≫ triangleBoundaryInclusion d P i := by
  unfold triangleBoundaryLeg
  rw [dite_eq_left (show (triangleFacet i).left.len = 1 from rfl)]
  have aux (j : Fin 3) (hj : j = i) (h : (triangleChain d P z hz b).obj (triangleFacet i) = (P j).chain) :
      eqToHom h ≫ triangleBoundaryInclusion d P j =
        eqToHom (triangleChain_facet d P z hz b i) ≫ triangleBoundaryInclusion d P i := by
    subst j
    rfl
  exact aux _ (triangleFacetIndex_facet i rfl) _

private theorem triangleProperFace_vertex_or_facet (E : (properSimplexFaces ⦋2⦌ₛ).FullSubcategory) :
    E.obj.left.len = 0 ∨ ∃ i : Fin 3, E = projectiveAdFacet ⦋2⦌ₛ (by decide) i := by
  have hE : E.obj.left.len < 2 := E.property
  by_cases he : E.obj.left.len = 1
  · obtain ⟨i,hi⟩ := triangleFacet_exists E.obj he
    exact Or.inr ⟨i,ObjectProperty.FullSubcategory.ext hi⟩
  · exact Or.inl (by omega)

omit [HasZeroObject (Karoubi C)] in
private theorem triangleChain_obj_zero {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) (E : Over ⦋2⦌ₛ) (he : E.left.len = 0) :
    IsZero ((triangleChain d P z hz b).obj E) :=
  zeroExtendObjAt_zero z hz triangleNonvertices triangleNonvertices_up (triangleNonvertexDiagram d P b) E
    (by change ¬ 0 < E.left.len; omega)

private def triangleBoundaryCocone {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) :
    Cocone ((properSimplexFaces ⦋2⦌ₛ).ι ⋙ triangleChain d P z hz b) where
  pt := triangleBoundaryChain d P
  ι := {
    app := triangleBoundaryLeg d P z hz b
    naturality E F f := by
      rcases triangleProperFace_vertex_or_facet E with h | ⟨i,rfl⟩
      · exact (triangleChain_obj_zero d P z hz b E.obj h).eq_of_src _ _
      · have hle : 1 ≤ F.obj.left.len := semiSimplex_len_le f.hom.left
        have hl : F.obj.left.len < 2 := F.property
        have he : (triangleFacet i).left.len = F.obj.left.len := by change 1 = _; omega
        have hEF : projectiveAdFacet ⦋2⦌ₛ (by decide) i = F :=
          ObjectProperty.FullSubcategory.ext (semiOver_eq_of_same_length f.hom he)
        subst F
        have hf : f = 𝟙 _ := ObjectProperty.hom_ext _ (semiOver_hom_eq _ _)
        subst f
        rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id] }

private def triangleBoundaryDesc {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) (s : Cocone ((properSimplexFaces ⦋2⦌ₛ).ι ⋙
    triangleChain d P z hz b)) : triangleBoundaryChain d P ⟶ s.pt :=
  let leg (i : Fin 3) := eqToHom (triangleChain_facet d P z hz b i).symm ≫
    s.ι.app (projectiveAdFacet ⦋2⦌ₛ (by decide) i)
  binaryChainDesc (leg 0) (binaryChainDesc (leg 1) (leg 2))

omit [HasZeroObject (Karoubi C)] in
private theorem triangleBoundaryDesc_inclusion {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y)
    (s : Cocone ((properSimplexFaces ⦋2⦌ₛ).ι ⋙ triangleChain d P z hz b)) (i : Fin 3) :
    triangleBoundaryInclusion d P i ≫ triangleBoundaryDesc d P z hz b s =
      eqToHom (triangleChain_facet d P z hz b i).symm ≫
        s.ι.app (projectiveAdFacet ⦋2⦌ₛ (by decide) i) := by
  fin_cases i
  · change binaryChainInl _ _ ≫ binaryChainDesc _ _ = _
    rw [binaryChainInl_desc]
    rfl
  · change (binaryChainInl _ _ ≫ binaryChainInr _ _) ≫ binaryChainDesc _ _ = _
    rw [Category.assoc,binaryChainInr_desc,binaryChainInl_desc]
    rfl
  · change (binaryChainInr _ _ ≫ binaryChainInr _ _) ≫ binaryChainDesc _ _ = _
    rw [Category.assoc,binaryChainInr_desc,binaryChainInr_desc]
    rfl

omit [HasZeroObject (Karoubi C)] in
private theorem triangleBoundaryDesc_uniq {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    {Z : ProjectiveChain (C:=C)} (f g : triangleBoundaryChain d P ⟶ Z)
    (h : ∀ i, triangleBoundaryInclusion d P i ≫ f = triangleBoundaryInclusion d P i ≫ g) : f = g := by
  apply binaryChain_hom_ext
  · exact h 0
  · apply binaryChain_hom_ext
    · let a := binaryChainInl (P 1).chain (P 2).chain
      let b := binaryChainInr (P 0).chain (binaryChain (P 1).chain (P 2).chain)
      change a ≫ b ≫ f = a ≫ b ≫ g
      exact (Category.assoc a b f).symm.trans ((h 1).trans (Category.assoc a b g))
    · let a := binaryChainInr (P 1).chain (P 2).chain
      let b := binaryChainInr (P 0).chain (binaryChain (P 1).chain (P 2).chain)
      change a ≫ b ≫ f = a ≫ b ≫ g
      exact (Category.assoc a b f).symm.trans ((h 2).trans (Category.assoc a b g))

private def triangleBoundaryIsColimit {n : ℤ} (P : Fin 3 → SymmetricPoincareComplex d n)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    {Y : ProjectiveChain (C:=C)} (b : triangleBoundaryChain d P ⟶ Y) : IsColimit (triangleBoundaryCocone d P z hz b) where
  desc := triangleBoundaryDesc d P z hz b
  fac s E := by
    rcases triangleProperFace_vertex_or_facet E with h | ⟨i,rfl⟩
    · exact (triangleChain_obj_zero d P z hz b E.obj h).eq_of_src _ _
    · change triangleBoundaryLeg d P z hz b _ ≫ triangleBoundaryDesc d P z hz b s = _
      rw [triangleBoundaryLeg_facet,Category.assoc,triangleBoundaryDesc_inclusion,
        ← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp]
  uniq s m hm := by
    apply triangleBoundaryDesc_uniq d P
    intro i
    let m' : triangleBoundaryChain d P ⟶ s.pt := m
    change triangleBoundaryInclusion d P i ≫ m' =
      triangleBoundaryInclusion d P i ≫ triangleBoundaryDesc d P z hz b s
    have h := hm (projectiveAdFacet ⦋2⦌ₛ (by decide) i)
    change triangleBoundaryLeg d P z hz b _ ≫ m' = _ at h
    rw [triangleBoundaryLeg_facet,Category.assoc] at h
    rw [triangleBoundaryDesc_inclusion]
    have hcancel := congrArg (fun f => eqToHom (triangleChain_facet d P z hz b i).symm ≫ f) h
    simpa only [← Category.assoc,eqToHom_trans,eqToHom_refl,Category.id_comp] using hcancel


omit [HasZeroObject (Karoubi C)] in
private theorem trianglePairBoundary_chain {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) :
    R.boundaryChain = triangleBoundaryChain d P :=
  congrArg SymmetricPoincareComplex.chain hR

private abbrev trianglePairInclusion {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) : triangleBoundaryChain d P ⟶ R.chain :=
  eqToHom (trianglePairBoundary_chain d P R hR).symm ≫ R.inclusion

private abbrev trianglePairChain {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) : Over ⦋2⦌ₛ ⥤ ProjectiveChain (C:=C) :=
  triangleChain d P z hz (trianglePairInclusion d P R hR)

omit [HasZeroObject (Karoubi C)] in
private theorem trianglePairChain_top {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) (E : Over ⦋2⦌ₛ) (he : E.left.len = 2) :
    (trianglePairChain d P z hz R hR).obj E = R.chain := by
  have h := semiOver_eq_of_same_length (projectiveAdTopInclusion E) he
  subst E
  exact triangleChain_top d P z hz _

private def triangleAdPairing {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) (E : Over ⦋2⦌ₛ) :
    QuasiSymmetricStructure d ((trianglePairChain d P z hz R hR).obj E) ((E.left.len : ℤ)-(k+1)) :=
  if he : E.left.len = 1 then
    cast (congrArg₂ (QuasiSymmetricStructure d) (triangleChain_edge d P z hz _ E he).symm
      (by omega : 2-(k+1)-1 = (E.left.len : ℤ)-(k+1)))
      (quasiOfSymmetric d (P (triangleFacetIndex E he)).structureData)
  else if he : E.left.len = 2 then
    cast (congrArg₂ (QuasiSymmetricStructure d) (trianglePairChain_top d P z hz R hR E he).symm
      (by rw [he]; rfl : 2-(k+1) = (E.left.len : ℤ)-(k+1))) (quasiOfRelative d R.relativeStructure)
  else 0

private abbrev triangleAdData {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) : ProjectiveAdData d (k+1) ⦋2⦌ₛ where
  chain := trianglePairChain d P z hz R hR
  pairing := triangleAdPairing d P z hz R hR

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdPairing_facet {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) (i : Fin 3) :
    HEq (triangleAdPairing d P z hz R hR (triangleFacet i)) (quasiOfSymmetric d (P i).structureData) := by
  rw [triangleAdPairing,dite_eq_left (show (triangleFacet i).left.len = 1 by rfl)]
  exact (cast_heq _ _).trans (by rw [triangleFacetIndex_facet])

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdPairing_top {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) :
    HEq (triangleAdPairing d P z hz R hR (projectiveAdTop ⦋2⦌ₛ)) (quasiOfRelative d R.relativeStructure) := by
  rw [triangleAdPairing,dite_eq_right (show ¬ (projectiveAdTop ⦋2⦌ₛ).left.len = 1 by change ¬ (2:ℕ) = 1; decide),
    dite_eq_left (show (projectiveAdTop ⦋2⦌ₛ).left.len = 2 by rfl)]
  exact cast_heq _ _

private abbrev triangleAdCocone {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) :
    Cocone (projectiveAdBoundaryDiagram d (triangleAdData d P z hz R hR)) :=
  triangleBoundaryCocone d P z hz (trianglePairInclusion d P R hR)

private def triangleAdCocone_isColimit {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) : IsColimit (triangleAdCocone d P z hz R hR) :=
  triangleBoundaryIsColimit d P z hz (trianglePairInclusion d P R hR)

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdCocone_desc {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) :
    (triangleAdCocone_isColimit d P z hz R hR).desc
        (projectiveAdBoundaryCocone d (triangleAdData d P z hz R hR)) =
      trianglePairInclusion d P R hR ≫
        eqToHom (triangleChain_top d P z hz (trianglePairInclusion d P R hR)).symm := by
  let hc := triangleAdCocone_isColimit d P z hz R hR
  apply hc.hom_ext
  intro E
  rw [hc.fac]
  rcases triangleProperFace_vertex_or_facet E with he | ⟨i,rfl⟩
  · exact (triangleChain_obj_zero d P z hz _ E.obj he).eq_of_src _ _
  · change (trianglePairChain d P z hz R hR).map (projectiveAdTopInclusion (triangleFacet i)) =
      triangleBoundaryLeg d P z hz _ _ ≫ trianglePairInclusion d P R hR ≫
        eqToHom (triangleChain_top d P z hz (trianglePairInclusion d P R hR)).symm
    rw [triangleChain_map_from_edge d P z hz _ (show (triangleFacet i).left.len = 1 by rfl),triangleEdgeInclusion,
      triangleBoundaryLeg_facet]
    have aux (j : Fin 3) (hj : j = i)
        (h : (trianglePairChain d P z hz R hR).obj (triangleFacet i) = (P j).chain) :
        eqToHom h ≫ triangleBoundaryInclusion d P j ≫ trianglePairInclusion d P R hR ≫
          eqToHom (triangleChain_top d P z hz (trianglePairInclusion d P R hR)).symm =
        (eqToHom (triangleChain_facet d P z hz _ i) ≫ triangleBoundaryInclusion d P i) ≫
          trianglePairInclusion d P R hR ≫
            eqToHom (triangleChain_top d P z hz (trianglePairInclusion d P R hR)).symm := by
      subst j
      let u := trianglePairInclusion d P R hR ≫
        eqToHom (triangleChain_top d P z hz (trianglePairInclusion d P R hR)).symm
      change eqToHom h ≫ triangleBoundaryInclusion d P i ≫ u =
        (eqToHom h ≫ triangleBoundaryInclusion d P i) ≫ u
      exact (Category.assoc _ _ _).symm
    exact aux _ (triangleFacetIndex_facet i rfl) _

omit [HasZeroObject (Karoubi C)] in
private theorem triangleBoundaryQuasi {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1)) :
    quasiOfSymmetric d (trianglePoincareBoundary d P).structureData =
      ∑ i : Fin 3, orientationSign (i.val : ℤ) •
        quasiSymmetricPush d (triangleBoundaryInclusion d P i) _ (quasiOfSymmetric d (P i).structureData) := by
  rw [Fin.sum_univ_three]
  have h₀ : orientationSign ((0:Fin 3).val : ℤ) = 1 := by decide
  have h₁ : orientationSign ((1:Fin 3).val : ℤ) = -1 := by decide
  have h₂ : orientationSign ((2:Fin 3).val : ℤ) = 1 := by decide
  rw [h₀,h₁,h₂,one_zsmul,neg_one_zsmul,one_zsmul]
  let X := (P 0).chain
  let Y := (P 1).chain
  let Z := (P 2).chain
  let p := quasiOfSymmetric d (P 0).structureData
  let q := quasiOfSymmetric d (P 1).structureData
  let r := quasiOfSymmetric d (P 2).structureData
  change quasiSymmetricPush d (binaryChainInl X (binaryChain Y Z)) _ p +
      quasiSymmetricPush d (binaryChainInr X (binaryChain Y Z)) _
        (quasiSymmetricPush d (binaryChainInl Y Z) _ (-q) + quasiSymmetricPush d (binaryChainInr Y Z) _ r) =
    quasiSymmetricPush d (binaryChainInl X (binaryChain Y Z)) _ p +
      -quasiSymmetricPush d (binaryChainInl Y Z ≫ binaryChainInr X (binaryChain Y Z)) _ q +
      quasiSymmetricPush d (binaryChainInr Y Z ≫ binaryChainInr X (binaryChain Y Z)) _ r
  rw [map_add,map_neg,map_neg,quasiSymmetricPush_comp,quasiSymmetricPush_comp,add_assoc]

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdBoundaryFacetTerm {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) (i : Fin 3) :
    projectiveAdBoundaryFacetTerm d (triangleAdData d P z hz R hR) (triangleAdCocone d P z hz R hR)
        (by decide) i =
      quasiSymmetricPush d (triangleBoundaryInclusion d P i) _ (quasiOfSymmetric d (P i).structureData) := by
  let E := triangleFacet i
  have hX := triangleChain_facet d P z hz (trianglePairInclusion d P R hR) i
  have hn : (E.left.len : ℤ)-(k+1) = 2-(k+1)-1 := by change (1:ℤ)-(k+1) = _; omega
  have hleg : HEq ((triangleAdCocone d P z hz R hR).ι.app (projectiveAdFacet ⦋2⦌ₛ (by decide) i))
      (triangleBoundaryInclusion d P i) := by
    change HEq (triangleBoundaryLeg d P z hz _ _) _
    rw [triangleBoundaryLeg_facet]
    exact eqToHom_comp_heq hX _
  apply eq_of_heq
  exact (cast_heq _ _).trans
    (quasiSymmetricPush_heq d hX hn hleg (triangleAdPairing_facet d P z hz R hR i))

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdBoundaryPairing {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) :
    projectiveAdBoundaryPairing d (triangleAdData d P z hz R hR) (triangleAdCocone d P z hz R hR) =
      quasiOfSymmetric d (trianglePoincareBoundary d P).structureData := by
  rw [projectiveAdBoundaryPairing,dite_eq_left (show 0 < (2:ℕ) by decide)]
  rw [triangleBoundaryQuasi]
  apply Finset.sum_congr rfl
  intro i _
  rw [triangleAdBoundaryFacetTerm]
  rfl

omit [HasZeroObject (Karoubi C)] in
private theorem triangleRelativeTransport {X X' Y Y' : ProjectiveChain (C:=C)} {f : X ⟶ Y} {m : ℤ}
    (p : RelativeSymmetricStructure d f m) (eX : X = X') (eY : Y = Y') (g : X' ⟶ Y')
    (hg : g = eqToHom eX.symm ≫ f ≫ eqToHom eY) (hp : relativeSymmetricNondegenerate d p) :
    ∃ q : RelativeSymmetricStructure d g m,
      HEq (quasiOfSymmetric d q.boundaryStructure) (quasiOfSymmetric d p.boundaryStructure) ∧
      HEq (quasiOfRelative d q) (quasiOfRelative d p) ∧ relativeSymmetricNondegenerate d q := by
  subst X' Y'
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp] at hg
  subst g
  exact ⟨p,HEq.rfl,HEq.rfl,hp⟩

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
private theorem triangleSplitTransport {X X' Y Y' : ProjectiveChain (C:=C)} {f : X ⟶ Y}
    (eX : X = X') (eY : Y = Y') (g : X' ⟶ Y')
    (hg : g = eqToHom eX.symm ≫ f ≫ eqToHom eY) (hs : ∀ i, IsSplitMono (f.f i)) :
    ∀ i, IsSplitMono (g.f i) := by
  subst X' Y'
  simp only [eqToHom_refl,Category.comp_id,Category.id_comp] at hg
  subst g
  exact hs

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdTopPoincare {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) (hs : ∀ i, IsSplitMono (R.inclusion.f i)) :
    projectiveAdTopPoincare d (triangleAdData d P z hz R hR) := by
  let A := triangleAdData d P z hz R hR
  let c := triangleAdCocone d P z hz R hR
  let hc := triangleAdCocone_isColimit d P z hz R hR
  let f := hc.desc (projectiveAdBoundaryCocone d A)
  have hf := triangleAdCocone_desc d P z hz R hR
  have hb := trianglePairBoundary_chain d P R hR
  have hY := triangleChain_top d P z hz (trianglePairInclusion d P R hR)
  have hg : f = eqToHom hb.symm ≫ R.inclusion ≫ eqToHom hY.symm := by
    exact hf.trans (Category.assoc (eqToHom hb.symm) R.inclusion (eqToHom hY.symm))
  obtain ⟨q,hq,hq',hnd⟩ := triangleRelativeTransport d R.relativeStructure hb hY.symm f hg
    (symmetricPoincarePair_nondegenerate d R)
  refine ⟨c,hc,(trianglePoincareBoundary d P).bounded,triangleSplitTransport hb hY.symm f hg hs,q,?_,?_,hnd⟩
  · rw [triangleAdBoundaryPairing]
    exact eq_of_heq (hq.trans (dependentValue_heq
      (fun B : SymmetricPoincareComplex d (2-(k+1)-1) => quasiOfSymmetric d B.structureData) hR))
  · exact eq_of_heq (hq'.trans (triangleAdPairing_top d P z hz R hR).symm)

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdData_restrict_vertex {k : ℤ} (P : Fin 3 → SymmetricPoincareComplex d (2-(k+1)-1))
    (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (R : SymmetricPoincarePair d (2-(k+1))) (hR : R.boundary d = trianglePoincareBoundary d P) {T : SemiSimplexCategory} (e : T ⟶ ⦋2⦌ₛ)
    (he : T.len = 0) :
    (triangleAdData d P z hz R hR).restrict d e = zeroProjectiveAdDataAt d z (k+1) T := by
  let A := triangleAdData d P z hz R hR
  have hl (E : Over T) : E.left.len = 0 := by
    have h := semiSimplex_len_le E.hom
    omega
  have hobj (E : Over T) : (A.restrict d e).chain.obj E = z :=
    zeroExtendObjectAt_eq_zero z triangleNonvertices _ _ (by
      change ¬ 0 < E.left.len
      rw [hl]
      exact Nat.lt_irrefl 0)
  have hc : (A.restrict d e).chain = (zeroProjectiveAdDataAt d z (k+1) T).chain := by
    fapply CategoryTheory.Functor.ext
    · exact hobj
    · intro E F f
      exact ((hobj E).symm ▸ hz).eq_of_src _ _
  apply projectiveAdData_ext_heq d hc
  intro E
  have hh : A.pairing ((Over.map e).obj E) = 0 := by
    change triangleAdPairing d P z hz R hR ((Over.map e).obj E) = 0
    have hh : ((Over.map e).obj E).left.len = 0 := hl E
    rw [triangleAdPairing,dite_eq_right (by omega),dite_eq_right (by omega)]
  exact (projectiveAdData_restrict_pairing_heq d A e E).trans
    ((heq_of_eq hh).trans (quasiSymmetricZero_heq d (hobj E) rfl))


private abbrev triangleVertexComplex {k : ℤ} (A : Fin 3 → ProjectiveAd d k ⦋0⦌ₛ) (i : Fin 3) :
    SymmetricPoincareComplex d (2-(k+1)-1) :=
  cast (congrArg (SymmetricPoincareComplex d) (by omega : -k = 2-(k+1)-1))
    (projectiveAdVertexComplex d k (A i))

private theorem triangleFacet_map_top (i : Fin 3) :
    (Over.map (semiSimplexFace i)).obj (projectiveAdTop ⦋1⦌ₛ) = triangleFacet i :=
  congrArg (fun f : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ => Over.mk f) (Category.id_comp (semiSimplexFace i))

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdData_restrict_facet {k : ℤ} (A : Fin 3 → ProjectiveAd d k ⦋0⦌ₛ)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z) (R : SymmetricPoincarePair d (2-(k+1)))
    (hR : R.boundary d = trianglePoincareBoundary d (triangleVertexComplex d A)) (i : Fin 3) :
    (triangleAdData d (triangleVertexComplex d A) z hz R hR).restrict d (semiSimplexFace i) =
      coneAdDataAt d z hz (A i).val := by
  let P := triangleVertexComplex d A
  let T := triangleAdData d P z hz R hR
  let B := coneAdDataAt d z hz (A i).val
  let u : ⦋1⦌ₛ ⟶ ⦋2⦌ₛ := semiSimplexFace i
  have hzero (E : Over ⦋1⦌ₛ) (h : E.left.len = 0) :
      (T.restrict d u).chain.obj E = z := by
    change (trianglePairChain d P z hz R hR).obj ((Over.map u).obj E) = z
    exact zeroExtendObjectAt_eq_zero z _ _ _ (by change ¬ 0 < E.left.len; omega)
  have hcone (E : Over ⦋1⦌ₛ) (h : E.left.len = 0) :
      ¬ coneFaceProperty ⦋0⦌ₛ E := by
    intro he
    have he' := he.1
    omega
  have hzero' (E : Over ⦋1⦌ₛ) (h : E.left.len = 0) : B.chain.obj E = z :=
    zeroExtendObjectAt_eq_zero z _ _ _ (hcone E h)
  have htop (E : Over ⦋1⦌ₛ) (h : E.left.len ≠ 0) : E = projectiveAdTop ⦋1⦌ₛ := by
    have hle : E.left.len ≤ 1 := semiSimplex_len_le E.hom
    exact semiOver_eq_of_same_length (projectiveAdTopInclusion E) (by change E.left.len = 1; omega)
  have hX : (P i).chain = (A i).val.chain.obj (projectiveAdTop ⦋0⦌ₛ) :=
    (castPoincareComplex_chain d (by omega : -k = 2-(k+1)-1) (projectiveAdVertexComplex d k (A i))).trans
      (projectiveAdVertexComplex_chain d k (A i))
  have hobj (E : Over ⦋1⦌ₛ) : (T.restrict d u).chain.obj E = B.chain.obj E := by
    by_cases he : E.left.len = 0
    · exact (hzero E he).trans (hzero' E he).symm
    · rw [htop E he]
      change T.chain.obj ((Over.map (semiSimplexFace i)).obj (projectiveAdTop ⦋1⦌ₛ)) =
        B.chain.obj (projectiveAdTop ⦋1⦌ₛ)
      rw [triangleFacet_map_top]
      exact (triangleChain_facet d P z hz _ i).trans
        (hX.trans (coneAdChainAtTop_eq d z hz (A i).val).symm)
  have hc : (T.restrict d u).chain = B.chain := by
    fapply CategoryTheory.Functor.ext
    · exact hobj
    · intro E F f
      by_cases he : E.left.len = 0
      · exact ((hzero E he).symm ▸ hz).eq_of_src _ _
      · have hF : F.left.len ≠ 0 := by
          have hle := semiSimplex_len_le f.left
          omega
        have hEF : E = F := (htop E he).trans (htop F hF).symm
        subst F
        have hf : f = 𝟙 E := semiOver_hom_eq _ _
        subst f
        rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp,
          eqToHom_trans,eqToHom_refl]
  apply projectiveAdData_ext_heq d hc
  intro E
  refine (projectiveAdData_restrict_pairing_heq d T u E).trans ?_
  by_cases he : E.left.len = 0
  · have h₁ : T.pairing ((Over.map u).obj E) = 0 := by
      have hh : ((Over.map u).obj E).left.len = 0 := he
      change triangleAdPairing d P z hz R hR ((Over.map u).obj E) = _
      rw [triangleAdPairing,dite_eq_right (by omega),dite_eq_right (by omega)]
    have h₂ := coneAdDataAt_pairing_zero d z hz (A i).val E (hcone E he)
    exact (heq_of_eq h₁).trans <|
      (quasiSymmetricZero_heq d (hobj E) rfl).trans (heq_of_eq h₂).symm
  · rw [htop E he]
    change HEq (T.pairing ((Over.map (semiSimplexFace i)).obj (projectiveAdTop ⦋1⦌ₛ)))
      (B.pairing (projectiveAdTop ⦋1⦌ₛ))
    rw [triangleFacet_map_top]
    exact (triangleAdPairing_facet d P z hz R hR i).trans <|
      (castPoincareComplex_pairing d (by omega : -k = 2-(k+1)-1) (projectiveAdVertexComplex d k (A i))).trans <|
      (projectiveAdVertexComplex_pairing_heq d k (A i)).trans
        (coneAdDataAt_topPairing_heq d z hz (A i).val).symm

omit [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)] in
private theorem projectiveAdData_restrict_identity {k : ℤ} {S : SemiSimplexCategory}
    (A : ProjectiveAdData d k S) : A.restrict d (𝟙 S) = A :=
  ConcreteCategory.congr_hom ((projectiveAdDataDiagram d k).map_id (op S)) A

omit [HasZeroObject (Karoubi C)] in
private theorem triangleAdData_isAd {k : ℤ} (A : Fin 3 → ProjectiveAd d k ⦋0⦌ₛ)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z) (R : SymmetricPoincarePair d (2-(k+1)))
    (hR : R.boundary d = trianglePoincareBoundary d (triangleVertexComplex d A))
    (hs : ∀ i, IsSplitMono (R.inclusion.f i)) :
    (triangleAdData d (triangleVertexComplex d A) z hz R hR).IsAd d := by
  let P := triangleVertexComplex d A
  let T := triangleAdData d P z hz R hR
  let b := trianglePairInclusion d P R hR
  have hb (i : ℤ) : IsSplitMono (b.f i) := by
    change IsSplitMono ((eqToHom (trianglePairBoundary_chain d P R hR).symm ≫ R.inclusion).f i)
    rw [HomologicalComplex.comp_f,HomologicalComplex.eqToHom_f]
    let _ := hs i
    infer_instance
  refine ⟨?_,fun E F a i => triangleChain_map_split d P z hz b hb (E:=E) (F:=F) a i,?_⟩
  · intro E
    by_cases he : E.left.len = 1
    · change boundedProjectiveChain ((triangleChain d P z hz b).obj E)
      rw [triangleChain_edge d P z hz b E he]
      exact (P _).bounded
    by_cases htop : E.left.len = 2
    · change boundedProjectiveChain ((trianglePairChain d P z hz R hR).obj E)
      rw [trianglePairChain_top d P z hz R hR E htop]
      exact R.bounded
    have hle : E.left.len ≤ 2 := semiSimplex_len_le E.hom
    have hzero := triangleChain_obj_zero d P z hz b E (by omega)
    exact ⟨0,0,fun i _ => (HomologicalComplex.eval _ _ i).map_isZero hzero⟩
  · rintro ⟨m⟩ e
    have hm : m ≤ 2 := semiSimplex_len_le e
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · rw [triangleAdData_restrict_vertex d P z hz R hR e rfl]
      exact zeroProjectiveAdTopPoincareAt d z hz (k+1) ⦋0⦌ₛ
    · obtain ⟨i,hi⟩ := triangleFacet_exists (Over.mk e) rfl
      have he : e = semiSimplexFace i := eq_of_heq (dependentValue_heq (fun E : Over ⦋2⦌ₛ => E.hom) hi)
      rw [he,triangleAdData_restrict_facet d A z hz R hR i]
      apply coneAdTopPoincareAt
      have h := (A i).property.2.2 ⦋0⦌ₛ (𝟙 _)
      rw [projectiveAdData_restrict_identity] at h
      exact h
    · have hi : (Over.mk e : Over ⦋2⦌ₛ) = projectiveAdTop ⦋2⦌ₛ :=
        semiOver_eq_of_same_length (projectiveAdTopInclusion (Over.mk e)) rfl
      have he : e = 𝟙 ⦋2⦌ₛ := eq_of_heq (dependentValue_heq (fun E : Over ⦋2⦌ₛ => E.hom) hi)
      rw [he,projectiveAdData_restrict_identity]
      exact triangleAdTopPoincare d P z hz R hR hs

omit [HasZeroObject (Karoubi C)] in
private theorem castProjectiveSymmetricL_add {n m : ℤ} (e : n = m) (a b : ProjectiveSymmetricL d n) :
    cast (congrArg (ProjectiveSymmetricL d) e) (a+b) =
      cast (congrArg (ProjectiveSymmetricL d) e) a + cast (congrArg (ProjectiveSymmetricL d) e) b := by
  subst m
  rfl

theorem projectiveStableSuspensionTriangle (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (k : ℤ) (A : Fin 3 → ProjectiveAd d k ⦋0⦌ₛ)
    (h : projectiveAdVertexClass d k (A 0) + projectiveAdVertexClass d k (A 2) =
      projectiveAdVertexClass d k (A 1)) :
    ∃ D : ProjectiveAd d (k+1) ⦋2⦌ₛ, ∀ i : Fin 3,
      projectiveAdRestriction d (semiSimplexFace i) D = coneProjectiveAdAt d z hz (A i) := by
  let P := triangleVertexComplex d A
  let e : -k = 2-(k+1)-1 := by omega
  have hP (i : Fin 3) : symmetricLClass d (P i) =
      cast (congrArg (ProjectiveSymmetricL d) e) (projectiveAdVertexClass d k (A i)) :=
    (castProjectiveSymmetricL_class d e (projectiveAdVertexComplex d k (A i))).symm
  have h' : symmetricLClass d (P 0) + symmetricLClass d (P 2) = symmetricLClass d (P 1) := by
    rw [hP,hP,hP,←castProjectiveSymmetricL_add d e,h]
  obtain ⟨R,hR,hs⟩ := trianglePoincarePair_exists d H J P h'
  refine ⟨⟨triangleAdData d P z hz R hR,triangleAdData_isAd d A z hz R hR hs⟩,?_⟩
  intro i
  exact Subtype.ext (triangleAdData_restrict_facet d A z hz R hR i)

theorem projectiveStableHurewiczAt_add_vertices (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) (z : ProjectiveChain (C:=C)) (hz : IsZero z)
    (k : ℤ) (A : Fin 3 → ProjectiveAd d k ⦋0⦌ₛ)
    (h : projectiveAdVertexClass d k (A 0) + projectiveAdVertexClass d k (A 2) =
      projectiveAdVertexClass d k (A 1)) :
    projectiveStableHurewiczAt d z hz k (Quot.mk _ (A 0)) +
      projectiveStableHurewiczAt d z hz k (Quot.mk _ (A 2)) =
      projectiveStableHurewiczAt d z hz k (Quot.mk _ (A 1)) := by
  let P := projectiveStableSemiSimplicialDataAt d z hz
  obtain ⟨D,hD⟩ := projectiveStableSuspensionTriangle d H J z hz k A h
  exact P.stableVertexHurewicz_triangle k D A (fun i =>
    congrArg Subtype.val (hD i))

def projectiveStableHurewiczL (H : ProjectiveHomUniqueHalf (C:=C)) (J : ProjectiveImaginary d)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z) (k : ℤ) :
    ProjectiveSymmetricL d (-k) →+ (projectiveStableRationalChainsAt d z hz).homology (-k) where
  toFun := projectiveStableHurewiczAt d z hz k ∘ (projectiveCobordismPiZeroEquiv d H J k).symm
  map_zero' := by
    let e := projectiveCobordismPiZeroEquiv d H J k
    have he : e.symm 0 = Quot.mk _ (zeroProjectiveAdAt d z hz k ⦋0⦌ₛ) := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact (projectiveCobordismPiZeroToL_zeroAt d k z hz).symm
    change projectiveStableHurewiczAt d z hz k (e.symm 0) = _
    rw [he,projectiveStableHurewiczAt_zero]
  map_add' x y := by
    let e := projectiveCobordismPiZeroEquiv d H J k
    obtain ⟨a,ha⟩ := Quot.exists_rep (e.symm x)
    obtain ⟨b,hb⟩ := Quot.exists_rep (e.symm (x+y))
    obtain ⟨c,hc⟩ := Quot.exists_rep (e.symm y)
    have hA (A : ProjectiveAd d k ⦋0⦌ₛ) (l : ProjectiveSymmetricL d (-k))
        (hl : Quot.mk _ A = e.symm l) : projectiveAdVertexClass d k A = l := by
      change e (Quot.mk _ A) = l
      rw [hl,Equiv.apply_symm_apply]
    let A : Fin 3 → ProjectiveAd d k ⦋0⦌ₛ := ![a,b,c]
    have h : projectiveAdVertexClass d k (A 0) + projectiveAdVertexClass d k (A 2) =
        projectiveAdVertexClass d k (A 1) := by
      change projectiveAdVertexClass d k a + projectiveAdVertexClass d k c =
        projectiveAdVertexClass d k b
      rw [hA a x ha,hA c y hc,hA b (x+y) hb]
    have hsum := projectiveStableHurewiczAt_add_vertices d H J z hz k A h
    change projectiveStableHurewiczAt d z hz k (Quot.mk _ a) +
      projectiveStableHurewiczAt d z hz k (Quot.mk _ c) =
      projectiveStableHurewiczAt d z hz k (Quot.mk _ b) at hsum
    rw [ha,hb,hc] at hsum
    exact hsum.symm

def projectiveStableRationalHurewicz (H : ProjectiveHomUniqueHalf (C:=C)) (J : ProjectiveImaginary d)
    (z : ProjectiveChain (C:=C)) (hz : IsZero z) (k : ℤ) :
    (ℚ ⊗[ℤ] ProjectiveSymmetricL d (-k)) →ₗ[ℚ] (projectiveStableRationalChainsAt d z hz).homology (-k) :=
  let h := projectiveStableHurewiczL d H J z hz k
  (TensorProduct.lift (LinearMap.mk₂ ℤ (fun (r : ℚ) x => r • h x)
    (fun r s x => add_smul r s (h x))
    (fun a r x => by
      rw [←Int.cast_smul_eq_zsmul ℚ a r,smul_eq_mul,mul_smul,Int.cast_smul_eq_zsmul])
    (fun r x y => by rw [map_add,smul_add])
    (fun a r x => by rw [map_zsmul,smul_comm]))).toAddMonoidHom.toRatLinearMap

theorem projectiveStableRationalHurewicz_tmul (H : ProjectiveHomUniqueHalf (C:=C))
    (J : ProjectiveImaginary d) (z : ProjectiveChain (C:=C)) (hz : IsZero z) (k : ℤ)
    (r : ℚ) (x : ProjectiveSymmetricL d (-k)) :
    projectiveStableRationalHurewicz d H J z hz k (r ⊗ₜ[ℤ] x) =
      r • projectiveStableHurewiczL d H J z hz k x :=
  rfl

end Novikov.AdditiveAdjoint
