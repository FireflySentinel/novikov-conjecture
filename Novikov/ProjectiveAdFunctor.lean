module

public import NovikovDefinitions.ProjectiveAdFunctor
public import Novikov.ProjectiveCobordismSpectrum
public import Novikov.InducedSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))

open AdditiveAdjoint

theorem mapQuasiSymmetric_cast (X : ProjectiveChain (C:=Mat_ C)) {n m : ℤ} (e : n=m)
    (p : d.matrixAdjointData.QuasiSymmetricStructure X n) :
    mapQuasiSymmetric F d d' h X m
      (cast (congrArg (QuasiSymmetricStructure d.matrixAdjointData X) e) p) =
    cast (congrArg (QuasiSymmetricStructure d'.matrixAdjointData ((projectiveChainMapFunctor F).obj X)) e)
      (mapQuasiSymmetric F d d' h X n p) := by
  subst m
  rfl

theorem mapQuasiSymmetric_push {X Y : ProjectiveChain (C:=Mat_ C)} (f : X ⟶ Y) (n : ℤ)
    (p : d.matrixAdjointData.QuasiSymmetricStructure X n) :
    mapQuasiSymmetric F d d' h Y n (quasiSymmetricPush d.matrixAdjointData f n p) =
      quasiSymmetricPush d'.matrixAdjointData ((projectiveChainMapFunctor F).map f) n
        (mapQuasiSymmetric F d d' h X n p) := by
  apply Prod.ext
  · exact mapGradedPairing_push F d d' h f n p.1
  · funext s
    exact mapGradedPairing_push F d d' h f _ (p.2 s)

theorem mapProjectiveAdData_restrict {k : ℤ} {T S : SemiSimplexCategory} (f : T ⟶ S)
    (A : d.matrixAdjointData.ProjectiveAdData k S) :
    mapProjectiveAdData F d d' h (A.restrict d.matrixAdjointData f) =
      (mapProjectiveAdData F d d' h A).restrict d'.matrixAdjointData f := by
  cases A
  rfl

def mapProjectiveAdBoundaryCocone {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAdData k S)
    (c : Cocone (projectiveAdBoundaryDiagram d.matrixAdjointData A)) :
    Cocone (projectiveAdBoundaryDiagram d'.matrixAdjointData (mapProjectiveAdData F d d' h A)) :=
  (projectiveChainMapFunctor F).mapCocone c

theorem mapProjectiveAdBoundaryFacetTerm {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAdData k S)
    (c : Cocone (projectiveAdBoundaryDiagram d.matrixAdjointData A))
    (hs : 0 < S.len) (i : Fin (S.len+1)) :
    mapQuasiSymmetric F d d' h c.pt ((S.len : ℤ)-k-1)
      (projectiveAdBoundaryFacetTerm d.matrixAdjointData A c hs i) =
    projectiveAdBoundaryFacetTerm d'.matrixAdjointData (mapProjectiveAdData F d d' h A)
      (mapProjectiveAdBoundaryCocone F d d' h A c) hs i := by
  have he : ((projectiveAdFacet S hs i).obj.left.len : ℤ)-k = (S.len : ℤ)-k-1 := by
    have hlen := projectiveAdFacet_length S hs i
    omega
  unfold projectiveAdBoundaryFacetTerm
  rw [mapQuasiSymmetric_cast F d d' h c.pt he,mapQuasiSymmetric_push]
  rfl

theorem mapProjectiveAdBoundaryPairing {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAdData k S)
    (c : Cocone (projectiveAdBoundaryDiagram d.matrixAdjointData A)) :
    mapQuasiSymmetric F d d' h c.pt ((S.len : ℤ)-k-1)
      (projectiveAdBoundaryPairing d.matrixAdjointData A c) =
    projectiveAdBoundaryPairing d'.matrixAdjointData (mapProjectiveAdData F d d' h A)
      (mapProjectiveAdBoundaryCocone F d d' h A c) := by
  unfold projectiveAdBoundaryPairing
  split_ifs with hs
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,mapProjectiveAdBoundaryFacetTerm]
    rfl
  · exact map_zero _

theorem mapQuasiSymmetric_ofSymmetric {X : ProjectiveChain (C:=Mat_ C)} {n : ℤ}
    (p : d.matrixAdjointData.SymmetricStructure X n) :
    mapQuasiSymmetric F d d' h X n (quasiOfSymmetric d.matrixAdjointData p) =
      quasiOfSymmetric d'.matrixAdjointData (mapSymmetricStructure F d d' h p) := rfl

theorem mapQuasiSymmetric_ofRelative {X Y : ProjectiveChain (C:=Mat_ C)}
    {f : X ⟶ Y} {n : ℤ} (p : d.matrixAdjointData.RelativeSymmetricStructure f n) :
    mapQuasiSymmetric F d d' h Y n (quasiOfRelative d.matrixAdjointData p) =
      quasiOfRelative d'.matrixAdjointData (mapRelativeSymmetricStructure F d d' h p) := by
  apply Prod.ext
  · rfl
  · funext s
    exact map_zsmul (mapGradedPairing F d d' h Y _) _ _

theorem mapRelativeSymmetricNondegenerate {X Y : ProjectiveChain (C:=Mat_ C)} {f : X ⟶ Y} {n : ℤ}
    (p : d.matrixAdjointData.RelativeSymmetricStructure f n)
    (hX : boundedProjectiveChain X) (hY : boundedProjectiveChain Y)
    (hp : relativeSymmetricNondegenerate d.matrixAdjointData p) :
    relativeSymmetricNondegenerate d'.matrixAdjointData (mapRelativeSymmetricStructure F d d' h p) := by
  obtain ⟨⟨e,he⟩,⟨a,ha⟩⟩ := hp
  let P : d.matrixAdjointData.SymmetricPoincarePair n := {
    boundaryChain := X
    chain := Y
    boundaryBounded := hX
    bounded := hY
    inclusion := f
    relativeStructure := p
    boundaryInverse := e.inv
    boundaryFormInv := he ▸ e.homotopyHomInvId
    boundaryInvForm := he ▸ e.homotopyInvHomId
    relativeForm := a.hom
    relativeFormula := ha
    relativeInverse := a.inv
    relativeFormInv := a.homotopyHomInvId
    relativeInvForm := a.homotopyInvHomId }
  let Q := mapSymmetricPoincarePair F d d' h P
  exact ⟨⟨{
    hom := Q.relativeStructure.boundaryStructure.chainMap d'.matrixAdjointData
    inv := Q.boundaryInverse
    homotopyHomInvId := Q.boundaryFormInv
    homotopyInvHomId := Q.boundaryInvForm }, rfl⟩,
    ⟨{
      hom := Q.relativeForm
      inv := Q.relativeInverse
      homotopyHomInvId := Q.relativeFormInv
      homotopyInvHomId := Q.relativeInvForm }, Q.relativeFormula⟩⟩

theorem mapProjectiveAdSplitMono {X Y : ProjectiveChain (C:=Mat_ C)} (f : X ⟶ Y) (i : ℤ)
    (hf : IsSplitMono (f.f i)) : IsSplitMono (((projectiveChainMapFunctor F).map f).f i) := by
  obtain ⟨e⟩ := hf.exists_splitMono
  refine ⟨⟨(completedProjectiveFunctor F).map e.retraction, ?_⟩⟩
  change (completedProjectiveFunctor F).map (f.f i) ≫
    (completedProjectiveFunctor F).map e.retraction = 𝟙 _
  rw [← (completedProjectiveFunctor F).map_comp,e.id,(completedProjectiveFunctor F).map_id]



theorem mapProjectiveAdData_id {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAdData k S) :
    mapProjectiveAdData (𝟭 C) d d (idAdjointCompatible d) A = A := by
  refine projectiveAdData_ext_heq d.matrixAdjointData (A:=mapProjectiveAdData (𝟭 C) d d (idAdjointCompatible d) A)
    (B:=A) rfl ?_
  intro E
  apply heq_of_eq
  apply Prod.ext
  · funext q
    apply Karoubi.hom_ext
    exact mapProjectivePairing_f (𝟭 C) d d (idAdjointCompatible d) ((A.pairing E).1 q)
  · funext j q
    apply Karoubi.hom_ext
    exact mapProjectivePairing_f (𝟭 C) d d (idAdjointCompatible d) ((A.pairing E).2 j q)

section Composition

variable {E : Type u} [Category.{v} E] [Preadditive E] (K : D ⥤ E) [K.Additive]
    (d'' : AdditiveAdjoint E)
    (g : ∀ {X Y : D} (f : X ⟶ Y), K.map (d'.adj X Y f) = d''.adj (K.obj X) (K.obj Y) (K.map f))

theorem mapProjectiveAdData_comp {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAdData k S) :
    mapProjectiveAdData (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h g) A =
      mapProjectiveAdData K d' d'' g (mapProjectiveAdData F d d' h A) := by
  refine projectiveAdData_ext_heq d''.matrixAdjointData
    (A:=mapProjectiveAdData (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h g) A)
    (B:=mapProjectiveAdData K d' d'' g (mapProjectiveAdData F d d' h A)) rfl ?_
  intro obj
  apply heq_of_eq
  apply Prod.ext
  · funext q
    apply Karoubi.hom_ext
    change (mapProjectivePairing (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h g) ((A.pairing obj).1 q)).f =
      (mapProjectivePairing K d' d'' g (mapProjectivePairing F d d' h ((A.pairing obj).1 q))).f
    rw [mapProjectivePairing_f,mapProjectivePairing_f,mapProjectivePairing_f]
    rfl
  · funext j q
    apply Karoubi.hom_ext
    change (mapProjectivePairing (F⋙K) d d'' (compAdjointCompatible d F K d' d'' h g) ((A.pairing obj).2 j q)).f =
      (mapProjectivePairing K d' d'' g (mapProjectivePairing F d d' h ((A.pairing obj).2 j q))).f
    rw [mapProjectivePairing_f,mapProjectivePairing_f,mapProjectivePairing_f]
    rfl

end Composition

def mapProjectiveAdLevel
    (valid : ∀ {k : ℤ} {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S),
      (mapProjectiveAdData F d d' h A.val).IsAd d'.matrixAdjointData)
    (k : ℤ) :
    projectiveCobordismLevel d.matrixAdjointData k ⟶ projectiveCobordismLevel d'.matrixAdjointData k where
  app S := TypeCat.ofHom fun A => ⟨mapProjectiveAdData F d d' h A.val,valid A⟩
  naturality S T m := by
    apply ConcreteCategory.hom_ext
    intro A
    apply Subtype.ext
    exact mapProjectiveAdData_restrict F d d' h m.unop A.val



theorem canonicalZeroProjectiveChain_isZero (C : Type u) [Category.{v} C] [Preadditive C] :
    IsZero (canonicalZeroProjectiveChain C) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext i
  apply Karoubi.hom_ext
  apply Mat_.hom_ext
  intro j
  exact j.elim

theorem mapCanonicalZeroMatrix :
    F.mapMat_.obj (canonicalZeroMatrix C) = canonicalZeroMatrix D := by
  let f : Empty → C := fun x => nomatch x
  let g : Empty → D := fun x => nomatch x
  exact congrArg (fun φ : Empty → D => (⟨Empty,φ⟩ : Mat_ D))
    (show (fun x => F.obj (f x)) = g from funext (fun x => nomatch x))

theorem mapCanonicalZeroProjective :
    (completedProjectiveFunctor F).obj (canonicalZeroProjective C) = canonicalZeroProjective D := by
  apply Karoubi.ext (mapCanonicalZeroMatrix F)
  apply Mat_.hom_ext
  intro j
  exact j.elim

theorem mapCanonicalZeroProjectiveChain :
    (projectiveChainMapFunctor F).obj (canonicalZeroProjectiveChain C) = canonicalZeroProjectiveChain D := by
  have hX (i : ℤ) : ((projectiveChainMapFunctor F).obj (canonicalZeroProjectiveChain C)).X i =
      (canonicalZeroProjectiveChain D).X i := mapCanonicalZeroProjective F
  apply HomologicalComplex.ext (funext hX)
  intro i j _
  change (completedProjectiveFunctor F).map (0 : canonicalZeroProjective C ⟶ canonicalZeroProjective C) ≫
    eqToHom (mapCanonicalZeroProjective F) = eqToHom (mapCanonicalZeroProjective F) ≫ 0
  exact ((congrArg (fun f => f ≫ eqToHom (mapCanonicalZeroProjective F))
    ((completedProjectiveFunctor F).map_zero _ _)).trans zero_comp).trans comp_zero.symm

theorem mapZeroProjectiveAdDataAt (k : ℤ) (S : SemiSimplexCategory) :
    mapProjectiveAdData F d d' h (zeroProjectiveAdDataAt d.matrixAdjointData (canonicalZeroProjectiveChain C) k S) =
      zeroProjectiveAdDataAt d'.matrixAdjointData (canonicalZeroProjectiveChain D) k S := by
  have hChain :
      (mapProjectiveAdData F d d' h (zeroProjectiveAdDataAt d.matrixAdjointData (canonicalZeroProjectiveChain C) k S)).chain =
      (zeroProjectiveAdDataAt d'.matrixAdjointData (canonicalZeroProjectiveChain D) k S).chain := by
    fapply CategoryTheory.Functor.ext
    · intro E
      exact mapCanonicalZeroProjectiveChain F
    · intro X Y f
      let hZ := mapCanonicalZeroProjectiveChain F
      change (projectiveChainMapFunctor F).map (𝟙 (canonicalZeroProjectiveChain C)) =
        eqToHom hZ ≫ 𝟙 (canonicalZeroProjectiveChain D) ≫ eqToHom hZ.symm
      rw [(projectiveChainMapFunctor F).map_id,Category.id_comp]
      exact (Iso.hom_inv_id (eqToIso hZ)).symm
  apply projectiveAdData_ext_heq _ hChain
  intro E
  change HEq (mapQuasiSymmetric F d d' h (canonicalZeroProjectiveChain C) _ 0) (0 : _)
  rw [map_zero]
  have hZero {X Y : ProjectiveChain (C:=Mat_ D)} (e : X=Y) (n : ℤ) :
      HEq (0 : d'.matrixAdjointData.QuasiSymmetricStructure X n)
        (0 : d'.matrixAdjointData.QuasiSymmetricStructure Y n) := by
    cases e
    rfl
  exact hZero (mapCanonicalZeroProjectiveChain F) _



section ZeroExtension

variable {I V W : Type*} [Category* I] [Category* V] [Category* W]
    [Preadditive V] [Preadditive W]
    (z : V) (hz : IsZero z) (z' : W) (hz' : IsZero z')
    (P : ObjectProperty I) (up : ∀ {i j : I}, (i ⟶ j) → P i → P j)
    (A : P.FullSubcategory ⥤ V) (L : V ⥤ W) [L.Additive] (hZ : L.obj z=z')

include hZ in
theorem zeroExtendFunctorAt_comp :
    zeroExtendFunctorAt z hz P up A ⋙ L =
      zeroExtendFunctorAt z' hz' P up (A ⋙ L) := by
  have hObj (i : I) : (zeroExtendFunctorAt z hz P up A ⋙ L).obj i =
      (zeroExtendFunctorAt z' hz' P up (A ⋙ L)).obj i := by
    change L.obj (zeroExtendObjectAt z P A i) = zeroExtendObjectAt z' P (A⋙L) i
    by_cases hi : P i
    · rw [zeroExtendObjectAt_eq z P A i hi,zeroExtendObjectAt_eq z' P (A⋙L) i hi]
      rfl
    · rw [zeroExtendObjectAt_eq_zero z P A i hi,zeroExtendObjectAt_eq_zero z' P (A⋙L) i hi,hZ]
  fapply CategoryTheory.Functor.ext
  · exact hObj
  · intro i j f
    change L.map (zeroExtendArrowAt z P up A f) =
      eqToHom (hObj i) ≫ zeroExtendArrowAt z' P up (A⋙L) f ≫ eqToHom (hObj j).symm
    by_cases hi : P i
    · rw [zeroExtendArrowAt,dite_eq_left hi,zeroExtendArrowAt,dite_eq_left hi]
      simp only [CategoryTheory.Functor.map_comp,eqToHom_map,Category.assoc,eqToHom_trans_assoc,eqToHom_trans]
      rfl
    · rw [zeroExtendArrowAt,dite_eq_right hi,zeroExtendArrowAt,dite_eq_right hi,L.map_zero,zero_comp,comp_zero]

end ZeroExtension

theorem mapQuasiSymmetric_heq {X Y : ProjectiveChain (C:=Mat_ C)} {n m : ℤ}
    (eX : X=Y) (eN : n=m)
    {p : d.matrixAdjointData.QuasiSymmetricStructure X n}
    {q : d.matrixAdjointData.QuasiSymmetricStructure Y m} (hp : HEq p q) :
    HEq (mapQuasiSymmetric F d d' h X n p) (mapQuasiSymmetric F d d' h Y m q) := by
  subst Y
  subst m
  cases hp
  rfl

theorem mapQuasiSymmetric_zero_heq {X Y : ProjectiveChain (C:=Mat_ D)} {n m : ℤ}
    (eX : X=Y) (eN : n=m) :
    HEq (0 : d'.matrixAdjointData.QuasiSymmetricStructure X n)
      (0 : d'.matrixAdjointData.QuasiSymmetricStructure Y m) := by
  subst Y
  subst m
  rfl

theorem mapConeProjectiveAdDataAt {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAdData k S) :
    mapProjectiveAdData F d d' h (coneAdDataAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
      (canonicalZeroProjectiveChain_isZero C) A) =
    coneAdDataAt d'.matrixAdjointData (canonicalZeroProjectiveChain D)
      (canonicalZeroProjectiveChain_isZero D) (mapProjectiveAdData F d d' h A) := by
  let B := coneAdDataAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
    (canonicalZeroProjectiveChain_isZero C) A
  let B' := coneAdDataAt d'.matrixAdjointData (canonicalZeroProjectiveChain D)
    (canonicalZeroProjectiveChain_isZero D) (mapProjectiveAdData F d d' h A)
  let _ : (projectiveChainMapFunctor F).Additive :=
    inferInstanceAs (((completedProjectiveFunctor F).mapHomologicalComplex (ComplexShape.down ℤ)).Additive)
  have hChain : (mapProjectiveAdData F d d' h B).chain = B'.chain :=
    zeroExtendFunctorAt_comp (canonicalZeroProjectiveChain C) (canonicalZeroProjectiveChain_isZero C)
      (canonicalZeroProjectiveChain D) (canonicalZeroProjectiveChain_isZero D)
      (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
      (coneFaceStripFunctor S ⋙ A.chain) (projectiveChainMapFunctor F) (mapCanonicalZeroProjectiveChain F)
  change mapProjectiveAdData F d d' h B = B'
  apply projectiveAdData_ext_heq _ hChain
  intro E
  by_cases hs : coneFaceProperty S E
  · have hc := coneAdChainAt_eq d.matrixAdjointData (canonicalZeroProjectiveChain C)
      (canonicalZeroProjectiveChain_isZero C) A E hs
    have hd := coneAdDegree_eq (k:=k) E hs
    have hp : HEq (B.pairing E) (A.pairing (coneFaceStripObj S ⟨E,hs⟩)) := by
      dsimp only [B,coneAdDataAt]
      rw [dite_eq_left hs]
      exact cast_heq _ _
    have hp' : HEq (B'.pairing E) ((mapProjectiveAdData F d d' h A).pairing (coneFaceStripObj S ⟨E,hs⟩)) := by
      dsimp only [B',coneAdDataAt]
      rw [dite_eq_left hs]
      exact cast_heq _ _
    exact (mapQuasiSymmetric_heq F d d' h hc hd.symm hp).trans hp'.symm
  · have hp : B.pairing E=0 := by
      dsimp only [B,coneAdDataAt]
      rw [dite_eq_right hs]
    have hp' : B'.pairing E=0 := by
      dsimp only [B',coneAdDataAt]
      rw [dite_eq_right hs]
    change HEq (mapQuasiSymmetric F d d' h _ _ (B.pairing E)) (B'.pairing E)
    rw [hp,hp',map_zero]
    exact mapQuasiSymmetric_zero_heq d' (congrArg (fun K => K.obj E) hChain) rfl



theorem mapProjectiveAdTopPoincare {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAdData k S)
    (hY : boundedProjectiveChain (A.chain.obj (projectiveAdTop S)))
    (hA : projectiveAdTopPoincare d.matrixAdjointData A)
    (preserves : ∀ c : Cocone (projectiveAdBoundaryDiagram d.matrixAdjointData A),
      IsColimit c → Nonempty (IsColimit (mapProjectiveAdBoundaryCocone F d d' h A c))) :
    projectiveAdTopPoincare d'.matrixAdjointData (mapProjectiveAdData F d d' h A) := by
  obtain ⟨c,hc,hX,hf,p,hp₀,hp₁,hp₂⟩ := hA
  let c' := mapProjectiveAdBoundaryCocone F d d' h A c
  obtain ⟨hc'⟩ := preserves c hc
  let t := projectiveAdBoundaryCocone d.matrixAdjointData A
  let t' := projectiveAdBoundaryCocone d'.matrixAdjointData (mapProjectiveAdData F d d' h A)
  let f := hc.desc t
  let f' := hc'.desc t'
  have hdesc : f' = (projectiveChainMapFunctor F).map f := by
    apply hc'.hom_ext
    intro i
    let L := projectiveChainMapFunctor F
    change L.map (c.ι.app i) ≫ hc'.desc t' = L.map (c.ι.app i) ≫ L.map f
    exact (hc'.fac t' i).trans ((congrArg L.map (hc.fac t i)).symm.trans (L.map_comp _ _))
  refine ⟨c',hc',mapBoundedProjectiveChain F hX,?_⟩
  change (∀ i, IsSplitMono (f'.f i)) ∧
    ∃ p' : d'.matrixAdjointData.RelativeSymmetricStructure f' ((S.len : ℤ)-k),
      quasiOfSymmetric d'.matrixAdjointData p'.boundaryStructure =
        projectiveAdBoundaryPairing d'.matrixAdjointData (mapProjectiveAdData F d d' h A) c' ∧
      quasiOfRelative d'.matrixAdjointData p' = (mapProjectiveAdData F d d' h A).pairing (projectiveAdTop S) ∧
      relativeSymmetricNondegenerate d'.matrixAdjointData p'
  rw [hdesc]
  refine ⟨fun i => mapProjectiveAdSplitMono F f i (hf i),mapRelativeSymmetricStructure F d d' h p,?_,?_,?_⟩
  · change quasiOfSymmetric d'.matrixAdjointData (mapSymmetricStructure F d d' h p.boundaryStructure) = _
    rw [← mapQuasiSymmetric_ofSymmetric,hp₀,mapProjectiveAdBoundaryPairing]
  · exact (mapQuasiSymmetric_ofRelative F d d' h p).symm.trans
      (congrArg (mapQuasiSymmetric F d d' h _ _) hp₁)
  · exact mapRelativeSymmetricNondegenerate F d d' h p hX hY hp₂

theorem mapProjectiveAdData_isAd_of_preserves {k : ℤ} {S : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAd k S)
    (preserves : ∀ (T : SemiSimplexCategory) (e : T ⟶ S)
      (c : Cocone (projectiveAdBoundaryDiagram d.matrixAdjointData (A.val.restrict d.matrixAdjointData e))),
      IsColimit c → Nonempty (IsColimit
        (mapProjectiveAdBoundaryCocone F d d' h (A.val.restrict d.matrixAdjointData e) c))) :
    (mapProjectiveAdData F d d' h A.val).IsAd d'.matrixAdjointData := by
  refine ⟨fun E => mapBoundedProjectiveChain F (A.property.1 E),
    fun E G f i => mapProjectiveAdSplitMono F (A.val.chain.map f) i (A.property.2.1 E G f i),?_⟩
  intro T e
  rw [← mapProjectiveAdData_restrict F d d' h]
  exact mapProjectiveAdTopPoincare F d d' h (A.val.restrict d.matrixAdjointData e)
    (A.property.1 _) (A.property.2.2 T e) (preserves T e)

end Novikov
