module

public import Novikov.ProjectiveCobordismSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open scoped Classical Simplicial BigOperators ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

section ZeroExtension

variable {I D : Type*} [Category* I] [Category* D] [Preadditive D]
variable (z₀ : D) (hz₀ : IsZero z₀)
variable (P : ObjectProperty I) (up : ∀ {i j : I}, (i ⟶ j) → P i → P j)
variable (F : P.FullSubcategory ⥤ D)

abbrev zeroExtendObjIsoAt (i : I) (h : P i) : (zeroExtendFunctorAt z₀ hz₀ P up F).obj i ≅ F.obj ⟨i,h⟩ :=
  eqToIso (zeroExtendObjectAt_eq z₀ P F i h)

theorem zeroExtendMapAt_nonzero {i j : I} (f : i ⟶ j) (h : P i) :
    (zeroExtendFunctorAt z₀ hz₀ P up F).map f ≫ (zeroExtendObjIsoAt z₀ hz₀ P up F j (up f h)).hom =
      (zeroExtendObjIsoAt z₀ hz₀ P up F i h).hom ≫ F.map (ObjectProperty.homMk f) := by
  simp [zeroExtendFunctorAt,zeroExtendArrowAt,zeroExtendObjIsoAt,h]

theorem zeroExtendMapAt_zero {i j : I} (f : i ⟶ j) (h : ¬ P i) :
    (zeroExtendFunctorAt z₀ hz₀ P up F).map f = 0 := dite_eq_right h

theorem zeroExtendObjAt_zero (i : I) (h : ¬ P i) : IsZero ((zeroExtendFunctorAt z₀ hz₀ P up F).obj i) := by
  change IsZero (zeroExtendObjectAt z₀ P F i)
  rw [zeroExtendObjectAt_eq_zero z₀ P F i h]
  exact hz₀

def zeroExtendLegAt (c : Cocone F) (i : I) : (zeroExtendFunctorAt z₀ hz₀ P up F).obj i ⟶ c.pt :=
  if h : P i then (zeroExtendObjIsoAt z₀ hz₀ P up F i h).hom ≫ c.ι.app ⟨i,h⟩ else 0

abbrev zeroExtendCoconeAt (c : Cocone F) : Cocone (zeroExtendFunctorAt z₀ hz₀ P up F) where
  pt := c.pt
  ι := {
    app i := zeroExtendLegAt z₀ hz₀ P up F c i
    naturality i j f := by
      by_cases h : P i
      · have hj := up f h
        change (zeroExtendFunctorAt z₀ hz₀ P up F).map f ≫ zeroExtendLegAt z₀ hz₀ P up F c j = zeroExtendLegAt z₀ hz₀ P up F c i ≫ 𝟙 _
        rw [zeroExtendLegAt,dite_eq_left hj,zeroExtendLegAt,dite_eq_left h,Category.comp_id,← Category.assoc,
          zeroExtendMapAt_nonzero z₀ hz₀ P up F f h,Category.assoc]
        congr 1
        exact c.w (ObjectProperty.homMk (X:=⟨i,h⟩) (Y:=⟨j,hj⟩) f)
      · change (zeroExtendFunctorAt z₀ hz₀ P up F).map f ≫ zeroExtendLegAt z₀ hz₀ P up F c j = zeroExtendLegAt z₀ hz₀ P up F c i ≫ 𝟙 _
        rw [zeroExtendMapAt_zero z₀ hz₀ P up F f h,zero_comp,zeroExtendLegAt,dite_eq_right h,zero_comp] }

abbrev zeroExtendRestrictCoconeAt (c : Cocone (zeroExtendFunctorAt z₀ hz₀ P up F)) : Cocone F where
  pt := c.pt
  ι := {
    app i := (zeroExtendObjIsoAt z₀ hz₀ P up F i.obj i.property).inv ≫ c.ι.app i.obj
    naturality i j f := by
      change F.map f ≫ (zeroExtendObjIsoAt z₀ hz₀ P up F j.obj j.property).inv ≫ c.ι.app j.obj =
        ((zeroExtendObjIsoAt z₀ hz₀ P up F i.obj i.property).inv ≫ c.ι.app i.obj) ≫ 𝟙 _
      rw [Category.comp_id,← Category.assoc]
      have hm := zeroExtendMapAt_nonzero z₀ hz₀ P up F f.hom i.property
      have h : F.map f ≫ (zeroExtendObjIsoAt z₀ hz₀ P up F j.obj j.property).inv =
          (zeroExtendObjIsoAt z₀ hz₀ P up F i.obj i.property).inv ≫ (zeroExtendFunctorAt z₀ hz₀ P up F).map f.hom := by
        apply (cancel_mono (zeroExtendObjIsoAt z₀ hz₀ P up F j.obj j.property).hom).mp
        rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc,hm,← Category.assoc,Iso.inv_hom_id,Category.id_comp]
        rfl
      rw [h,Category.assoc,c.w f.hom] }

def zeroExtendCoconeAtIsColimit (c : Cocone F) (hc : IsColimit c) : IsColimit (zeroExtendCoconeAt z₀ hz₀ P up F c) where
  desc s := hc.desc (zeroExtendRestrictCoconeAt z₀ hz₀ P up F s)
  fac s i := by
    by_cases h : P i
    · change (dite (P i) _ _) ≫ hc.desc (zeroExtendRestrictCoconeAt z₀ hz₀ P up F s) = s.ι.app i
      rw [dite_eq_left h,Category.assoc,hc.fac]
      change (zeroExtendObjIsoAt z₀ hz₀ P up F i h).hom ≫ (zeroExtendObjIsoAt z₀ hz₀ P up F i h).inv ≫ s.ι.app i = s.ι.app i
      rw [Iso.hom_inv_id_assoc]
    · exact (zeroExtendObjAt_zero z₀ hz₀ P up F i h).eq_of_src _ _
  uniq s m h := by
    apply hc.uniq (zeroExtendRestrictCoconeAt z₀ hz₀ P up F s) m
    intro i
    have he := h i.obj
    change zeroExtendLegAt z₀ hz₀ P up F c i.obj ≫ m = s.ι.app i.obj at he
    rw [zeroExtendLegAt,dite_eq_left i.property,Category.assoc] at he
    change c.ι.app i ≫ m = (zeroExtendObjIsoAt z₀ hz₀ P up F i.obj i.property).inv ≫ s.ι.app i.obj
    rw [← he,← Category.assoc,Iso.inv_hom_id,Category.id_comp]


section Reindex

variable {J : Type*} [Category* J]

theorem zeroExtendFunctorAt_reindex (K : J ⥤ I) (Q : ObjectProperty J) (h : ∀ j, Q j ↔ P (K.obj j)) :
    K ⋙ zeroExtendFunctorAt z₀ hz₀ P up F =
      zeroExtendFunctorAt z₀ hz₀ Q (fun {i j} f hi => (h j).2 (up (K.map f) ((h i).1 hi)))
        (zeroExtendLift P K Q (fun j => (h j).1) ⋙ F) := by
  have hQ : Q = fun j => P (K.obj j) := funext (fun j => propext (h j))
  subst Q
  rfl

end Reindex

end ZeroExtension

section ZeroAd

variable [HasFiniteBiproducts C]
variable (z₀ : ProjectiveChain (C:=C)) (hz₀ : IsZero z₀)

omit [HasFiniteBiproducts C] in
include hz₀ in
theorem explicitZeroChain_bounded : boundedProjectiveChain z₀ :=
  ⟨0,0,fun i _ => (HomologicalComplex.eval _ _ i).map_isZero hz₀⟩

omit [HasFiniteBiproducts C] in
theorem zeroProjectiveAdDataAt_restrict (k : ℤ) {S T : SemiSimplexCategory} (f : T ⟶ S) :
    (zeroProjectiveAdDataAt d z₀ k S).restrict d f = zeroProjectiveAdDataAt d z₀ k T := by
  unfold ProjectiveAdData.restrict ProjectiveAdData.reindex zeroProjectiveAdDataAt
  rfl

omit [HasFiniteBiproducts C] in
theorem zeroAdBoundaryPairingAt (k : ℤ) (S : SemiSimplexCategory)
    (c : Cocone (projectiveAdBoundaryDiagram d (zeroProjectiveAdDataAt d z₀ k S))) :
    projectiveAdBoundaryPairing d (zeroProjectiveAdDataAt d z₀ k S) c=0 := by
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

def zeroAdBoundaryCoconeAt (k : ℤ) (S : SemiSimplexCategory) :
    Cocone (projectiveAdBoundaryDiagram d (zeroProjectiveAdDataAt d z₀ k S)) where
  pt := z₀
  ι := { app _ := 0, naturality _ _ _ := by simp }

def zeroAdBoundaryIsColimitAt (k : ℤ) (S : SemiSimplexCategory) :
    IsColimit (zeroAdBoundaryCoconeAt d z₀ k S) where
  desc _ := 0
  fac _s _E := hz₀.eq_of_src _ _
  uniq _s _m _ := hz₀.eq_of_src _ _

include hz₀ in
theorem zeroProjectiveAdTopPoincareAt (k : ℤ) (S : SemiSimplexCategory) :
    projectiveAdTopPoincare d (zeroProjectiveAdDataAt d z₀ k S) := by
  let c := zeroAdBoundaryCoconeAt d z₀ k S
  let hc := zeroAdBoundaryIsColimitAt d z₀ hz₀ k S
  let f := hc.desc (projectiveAdBoundaryCocone d (zeroProjectiveAdDataAt d z₀ k S))
  let p := zeroRelativeSymmetricStructure d f ((S.len : ℤ)-k)
  have hZ : ∀ i : ℤ, IsZero (z₀.X i) := fun i => (HomologicalComplex.eval _ _ i).map_isZero hz₀
  refine ⟨c,hc,explicitZeroChain_bounded z₀ hz₀,fun i => ⟨⟨0,(hZ i).eq_of_src _ _⟩⟩,p,?_,?_,?_⟩
  · exact (zeroAdBoundaryPairingAt d z₀ k S c).symm
  · apply Prod.ext
    · rfl
    · funext s
      exact smul_zero _
  · exact zeroRelativeSymmetricNondegenerate d f _ hZ hZ

include hz₀ in
theorem zeroProjectiveAdDataAt_isAd (k : ℤ) (S : SemiSimplexCategory) :
    (zeroProjectiveAdDataAt d z₀ k S).IsAd d := by
  refine ⟨fun _ => explicitZeroChain_bounded z₀ hz₀,fun E F f i =>
    ⟨⟨0,((HomologicalComplex.eval _ _ i).map_isZero hz₀).eq_of_src _ _⟩⟩,?_⟩
  intro T f
  rw [zeroProjectiveAdDataAt_restrict]
  exact zeroProjectiveAdTopPoincareAt d z₀ hz₀ k T

def zeroProjectiveAdAt (k : ℤ) (S : SemiSimplexCategory) : ProjectiveAd d k S :=
  ⟨zeroProjectiveAdDataAt d z₀ k S,zeroProjectiveAdDataAt_isAd d z₀ hz₀ k S⟩

end ZeroAd

section ConeAd

variable [HasFiniteBiproducts C]
variable (z₀ : ProjectiveChain (C:=C)) (hz₀ : IsZero z₀)
variable {k : ℤ} {S : SemiSimplexCategory}

omit [HasFiniteBiproducts C] in
theorem coneAdChainAtTop_eq (A : ProjectiveAdData d k S) :
    (coneAdChainAt d z₀ hz₀ A).obj (projectiveAdTop (coneSimplex S)) = A.chain.obj (projectiveAdTop S) :=
  (coneAdChainAt_eq d z₀ hz₀ A _ (coneTop_property S)).trans (congrArg A.chain.obj (coneTop_strip S))

omit [HasFiniteBiproducts C] in
theorem coneAdDataAt_pairing_zero (A : ProjectiveAdData d k S) (E : Over (coneSimplex S))
    (h : ¬ coneFaceProperty S E) : (coneAdDataAt d z₀ hz₀ A).pairing E = 0 := dite_eq_right h

omit [HasFiniteBiproducts C] in
theorem coneAdDataAt_pairing_heq (A : ProjectiveAdData d k S) (E : Over (coneSimplex S))
    (h : coneFaceProperty S E) : HEq ((coneAdDataAt d z₀ hz₀ A).pairing E)
      (A.pairing (coneFaceStripObj S ⟨E,h⟩)) := by
  change HEq (dite (coneFaceProperty S E) _ _) _
  rw [dite_eq_left h]
  exact cast_heq _ _

omit [HasFiniteBiproducts C] in
theorem coneAdDataAt_topPairing_heq (A : ProjectiveAdData d k S) :
    HEq ((coneAdDataAt d z₀ hz₀ A).pairing (projectiveAdTop (coneSimplex S))) (A.pairing (projectiveAdTop S)) := by
  exact (coneAdDataAt_pairing_heq d z₀ hz₀ A _ (coneTop_property S)).trans (by rw [coneTop_strip])

abbrev coneAdBoundaryCoconeAt (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A)) :
    Cocone (projectiveAdBoundaryDiagram d (coneAdDataAt d z₀ hz₀ A)) :=
  zeroExtendCoconeAt z₀ hz₀ (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
    (coneBoundarySupportFunctor d A) (c.whisker (coneProperStrip S))

abbrev coneAdBoundaryIsColimitAt (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (hc : IsColimit c) : IsColimit (coneAdBoundaryCoconeAt d z₀ hz₀ A c) :=
  zeroExtendCoconeAtIsColimit z₀ hz₀ (coneProperFaceProperty S) (fun f h => coneProperFace_upward f h)
    (coneBoundarySupportFunctor d A) (c.whisker (coneProperStrip S))
    ((CategoryTheory.Functor.Final.isColimitWhiskerEquiv (coneProperStrip S) c).symm hc)

omit [HasFiniteBiproducts C] in
theorem coneAdBoundaryLegAt_nonzero (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (E : (properSimplexFaces (coneSimplex S)).FullSubcategory) (h : coneProperFaceProperty S E) :
    (coneAdBoundaryCoconeAt d z₀ hz₀ A c).ι.app E = eqToHom (coneAdChainAt_eq d z₀ hz₀ A E.obj h) ≫
      c.ι.app ((coneProperStrip S).obj ⟨E,h⟩) := by
  change zeroExtendLegAt z₀ hz₀ _ _ _ _ E = _
  unfold zeroExtendLegAt
  rw [dite_eq_left h]
  rfl

omit [HasFiniteBiproducts C] in
theorem coneAdBoundaryDescAt (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (hc : IsColimit c) :
    (coneAdBoundaryIsColimitAt d z₀ hz₀ A c hc).desc (projectiveAdBoundaryCocone d (coneAdDataAt d z₀ hz₀ A)) ≫
      eqToHom (coneAdChainAtTop_eq d z₀ hz₀ A) = hc.desc (projectiveAdBoundaryCocone d A) := by
  let c' := coneAdBoundaryCoconeAt d z₀ hz₀ A c
  let hc' := coneAdBoundaryIsColimitAt d z₀ hz₀ A c hc
  apply hc'.hom_ext
  intro E
  rw [← Category.assoc,hc'.fac]
  by_cases h : coneProperFaceProperty S E
  · let g := projectiveAdTopInclusion E.obj
    have hTop := coneTop_property S
    let u := (coneFaceStripFunctor S).map (ObjectProperty.homMk (X:=⟨E.obj,h⟩) (Y:=⟨projectiveAdTop (coneSimplex S),hTop⟩) g)
    let v : (coneFaceStripObj S ⟨E.obj,h⟩) ⟶ projectiveAdTop S := projectiveAdTopInclusion _
    have hu : u ≫ eqToHom (coneTop_strip S) = v := semiOver_hom_eq _ _
    rw [coneAdBoundaryLegAt_nonzero d z₀ hz₀ A c E h,Category.assoc,hc.fac]
    change (coneAdChainAt d z₀ hz₀ A).map g ≫ eqToHom (coneAdChainAtTop_eq d z₀ hz₀ A) =
      eqToHom (coneAdChainAt_eq d z₀ hz₀ A E.obj h) ≫ A.chain.map v
    change (coneAdChainAt d z₀ hz₀ A).map g ≫ eqToHom ((coneAdChainAt_eq d z₀ hz₀ A _ hTop).trans (congrArg A.chain.obj (coneTop_strip S))) = _
    rw [← eqToHom_trans (coneAdChainAt_eq d z₀ hz₀ A _ hTop) (congrArg A.chain.obj (coneTop_strip S)),← Category.assoc]
    have hg := zeroExtendMapAt_nonzero z₀ hz₀ (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
      (coneFaceStripFunctor S ⋙ A.chain) g h
    change (coneAdChainAt d z₀ hz₀ A).map g ≫ eqToHom (coneAdChainAt_eq d z₀ hz₀ A _ hTop) =
      eqToHom (coneAdChainAt_eq d z₀ hz₀ A E.obj h) ≫ A.chain.map u at hg
    rw [hg,Category.assoc,← eqToHom_map A.chain (coneTop_strip S),← CategoryTheory.Functor.map_comp,hu]
  · exact (zeroExtendObjAt_zero z₀ hz₀ (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
      (coneFaceStripFunctor S ⋙ A.chain) E.obj h).eq_of_src _ _

omit [HasFiniteBiproducts C] in
theorem coneFacet_castSucc_termAt_heq (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (h : 0 < S.len) (i : Fin (S.len+1)) :
    HEq (projectiveAdBoundaryFacetTerm d (coneAdDataAt d z₀ hz₀ A) (coneAdBoundaryCoconeAt d z₀ hz₀ A c)
      (Nat.zero_lt_succ _) i.castSucc) (projectiveAdBoundaryFacetTerm d A c h i) := by
  let E := projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i.castSucc
  let F := projectiveAdFacet S h i
  have hE : coneProperFaceProperty S E := coneFacet_castSucc_property S h i
  have hF : (coneProperStrip S).obj ⟨E,hE⟩ = F := coneFacet_castSucc_strip S h i
  have hStrip : coneFaceStripObj S ⟨E.obj,hE⟩ = F.obj := congrArg ObjectProperty.FullSubcategory.obj hF
  have hX := (coneAdChainAt_eq d z₀ hz₀ A E.obj hE).trans (congrArg A.chain.obj hStrip)
  have hr : ((E.obj.left.len : ℤ)-(k+1)) = ((F.obj.left.len : ℤ)-k) := by
    have hdim := coneAdDegree_eq (k:=k) E.obj hE
    rw [hStrip] at hdim
    exact hdim.symm
  have hLeg : HEq ((coneAdBoundaryCoconeAt d z₀ hz₀ A c).ι.app E) (c.ι.app F) := by
    rw [coneAdBoundaryLegAt_nonzero d z₀ hz₀ A c E hE]
    exact (eqToHom_comp_heq (coneAdChainAt_eq d z₀ hz₀ A E.obj hE) (c.ι.app ((coneProperStrip S).obj ⟨E,hE⟩))).trans
      (dependentValue_heq c.ι.app hF)
  have hp : HEq ((coneAdDataAt d z₀ hz₀ A).pairing E.obj) (A.pairing F.obj) :=
    (coneAdDataAt_pairing_heq d z₀ hz₀ A E.obj hE).trans (dependentValue_heq A.pairing hStrip)
  exact (cast_heq _ _).trans ((quasiSymmetricPush_heq d hX hr hLeg hp).trans (cast_heq _ _).symm)

omit [HasFiniteBiproducts C] in
theorem coneFacet_zero_termAt (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A))
    (i : Fin (S.len+2)) (h : ¬ coneProperFaceProperty S (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i)) :
    projectiveAdBoundaryFacetTerm d (coneAdDataAt d z₀ hz₀ A) (coneAdBoundaryCoconeAt d z₀ hz₀ A c) (Nat.zero_lt_succ _) i = 0 := by
  unfold projectiveAdBoundaryFacetTerm
  rw [coneAdDataAt_pairing_zero d z₀ hz₀ A _ h]
  rw [map_zero,quasiSymmetricCast_zero]
  have he := projectiveAdFacet_length (coneSimplex S) (Nat.zero_lt_succ S.len) i
  omega

omit [HasFiniteBiproducts C] in
theorem coneAdBoundaryPairingAt_heq (A : ProjectiveAdData d k S) (c : Cocone (projectiveAdBoundaryDiagram d A)) :
    HEq (projectiveAdBoundaryPairing d (coneAdDataAt d z₀ hz₀ A) (coneAdBoundaryCoconeAt d z₀ hz₀ A c))
      (projectiveAdBoundaryPairing d A c) := by
  have hdim : ((coneSimplex S).len : ℤ)-(k+1)-1 = (S.len : ℤ)-k-1 := by change ((S.len+1 : ℕ):ℤ)-(k+1)-1 = _; omega
  by_cases h : 0 < S.len
  · unfold projectiveAdBoundaryPairing
    rw [dite_eq_left (Nat.zero_lt_succ S.len),dite_eq_left h,Fin.sum_univ_castSucc]
    rw [coneFacet_zero_termAt d z₀ hz₀ A c _ (coneFacet_last_zero S),smul_zero,add_zero]
    apply quasiSymmetricSum_heq d c.pt hdim
    intro i
    exact quasiSymmetricSmul_heq d c.pt hdim (orientationSign (i.val:ℤ)) (coneFacet_castSucc_termAt_heq d z₀ hz₀ A c h i)
  · have hz : S.len = 0 := Nat.eq_zero_of_not_pos h
    unfold projectiveAdBoundaryPairing
    rw [dite_eq_left (Nat.zero_lt_succ S.len),dite_eq_right h]
    have he : ∑ i : Fin (S.len+2), orientationSign (i.val:ℤ) • projectiveAdBoundaryFacetTerm d (coneAdDataAt d z₀ hz₀ A)
        (coneAdBoundaryCoconeAt d z₀ hz₀ A c) (Nat.zero_lt_succ _) i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : ¬ coneProperFaceProperty S (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i) := by
        intro hi
        have hh := projectiveAdFacet_length (coneSimplex S) (Nat.zero_lt_succ _) i
        change (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i).obj.left.len+1 = S.len+1 at hh
        have hpos := hi.1
        change 0 < (projectiveAdFacet (coneSimplex S) (Nat.zero_lt_succ _) i).obj.left.len at hpos
        omega
      rw [coneFacet_zero_termAt d z₀ hz₀ A c i hi,smul_zero]
    rw [he]
    exact (cast_heq (congrArg (QuasiSymmetricStructure d c.pt) hdim) (0 : QuasiSymmetricStructure d c.pt _)).symm.trans
      (heq_of_eq (quasiSymmetricCast_zero d c.pt hdim))


theorem coneAdTopPoincareAt (A : ProjectiveAdData d k S) (hA : projectiveAdTopPoincare d A) :
    projectiveAdTopPoincare d (coneAdDataAt d z₀ hz₀ A) := by
  obtain ⟨c,hc,hcBound,hs,p,hBoundary,hPair,hND⟩ := hA
  let c' := coneAdBoundaryCoconeAt d z₀ hz₀ A c
  let hc' := coneAdBoundaryIsColimitAt d z₀ hz₀ A c hc
  let f := hc.desc (projectiveAdBoundaryCocone d A)
  let f' := hc'.desc (projectiveAdBoundaryCocone d (coneAdDataAt d z₀ hz₀ A))
  have hY := (coneAdChainAtTop_eq d z₀ hz₀ A).symm
  have hf : HEq f f' := (heq_of_eq (coneAdBoundaryDescAt d z₀ hz₀ A c hc).symm).trans
    (comp_eqToHom_heq f' (coneAdChainAtTop_eq d z₀ hz₀ A))
  have hn : (S.len : ℤ)-k = ((coneSimplex S).len : ℤ)-(k+1) := by change _ = ((S.len+1 : ℕ):ℤ)-(k+1); omega
  let q := relativeSymmetricTransport d hY hf hn p
  refine ⟨c',hc',hcBound,splitMonoComponents_transport hY hf hs,q,?_,?_,?_⟩
  · exact eq_of_heq ((relativeSymmetricTransport_boundary d hY hf hn p).trans
      ((heq_of_eq hBoundary).trans (coneAdBoundaryPairingAt_heq d z₀ hz₀ A c).symm))
  · exact eq_of_heq ((relativeSymmetricTransport_pairing d hY hf hn p).trans
      ((heq_of_eq hPair).trans (coneAdDataAt_topPairing_heq d z₀ hz₀ A).symm))
  · exact relativeSymmetricTransport_nondegenerate d hY hf hn p hND


omit [HasFiniteBiproducts C] in
theorem coneAdDataAt_restrict_chain {T : SemiSimplexCategory} (A : ProjectiveAdData d k S) (f : T ⟶ S) :
    ((coneAdDataAt d z₀ hz₀ A).restrict d (coneSimplexMap f)).chain = (coneAdDataAt d z₀ hz₀ (A.restrict d f)).chain := by
  calc
    _ = Over.map (coneSimplexMap f) ⋙ coneAdChainAt d z₀ hz₀ A := rfl
    _ = zeroExtendFunctorAt z₀ hz₀ (coneFaceProperty T) (fun g h => coneFaceProperty_upward g h)
        (coneFaceMapLift f ⋙ coneFaceStripFunctor S ⋙ A.chain) :=
      zeroExtendFunctorAt_reindex z₀ hz₀ (coneFaceProperty S) (fun g h => coneFaceProperty_upward g h)
        (coneFaceStripFunctor S ⋙ A.chain) (Over.map (coneSimplexMap f)) (coneFaceProperty T)
        (fun E => (coneFaceProperty_map_cone_iff f E).symm)
    _ = _ := by
      change zeroExtendFunctorAt z₀ hz₀ _ _ ((coneFaceMapLift f ⋙ coneFaceStripFunctor S) ⋙ A.chain) = _
      rw [coneFaceStrip_natural]
      rfl

omit [HasFiniteBiproducts C] in
theorem coneAdDataAt_restrict_cone {T : SemiSimplexCategory} (A : ProjectiveAdData d k S) (f : T ⟶ S) :
    (coneAdDataAt d z₀ hz₀ A).restrict d (coneSimplexMap f) = coneAdDataAt d z₀ hz₀ (A.restrict d f) := by
  have hChain := coneAdDataAt_restrict_chain d z₀ hz₀ A f
  apply projectiveAdData_ext_heq d hChain
  intro E
  by_cases h : coneFaceProperty T E
  · have h' := (coneFaceProperty_map_cone_iff f E).2 h
    have he := coneFaceStrip_map_obj f (⟨E,h⟩ : (coneFaceProperty T).FullSubcategory)
    exact (projectiveAdData_restrict_pairing_heq d (coneAdDataAt d z₀ hz₀ A) _ E).trans
      ((coneAdDataAt_pairing_heq d z₀ hz₀ A _ h').trans ((dependentValue_heq A.pairing he).trans
        ((projectiveAdData_restrict_pairing_heq d A f (coneFaceStripObj T ⟨E,h⟩)).symm.trans
          (coneAdDataAt_pairing_heq d z₀ hz₀ (A.restrict d f) E h).symm)))
  · have h' : ¬ coneFaceProperty S ((Over.map (coneSimplexMap f)).obj E) :=
      fun he => h ((coneFaceProperty_map_cone_iff f E).1 he)
    have h₀ : ((coneAdDataAt d z₀ hz₀ A).restrict d (coneSimplexMap f)).pairing E = 0 := by
      change cast (congrArg (QuasiSymmetricStructure d _) (show _ = _ from rfl)) ((coneAdDataAt d z₀ hz₀ A).pairing ((Over.map (coneSimplexMap f)).obj E)) = 0
      rw [coneAdDataAt_pairing_zero d z₀ hz₀ A _ h',quasiSymmetricCast_zero]
      rfl
    have h₁ := coneAdDataAt_pairing_zero d z₀ hz₀ (A.restrict d f) E h
    exact (heq_of_eq h₀).trans ((quasiSymmetricZero_heq d (congrArg (fun F => F.obj E) hChain) rfl).trans (heq_of_eq h₁).symm)

omit [HasFiniteBiproducts C] in
theorem coneAdDataAt_restrict_zero {T : SemiSimplexCategory} (A : ProjectiveAdData d k S)
    (f : T ⟶ coneSimplex S) (h : ¬ coneFaceProperty S (Over.mk f)) :
    (coneAdDataAt d z₀ hz₀ A).restrict d f = zeroProjectiveAdDataAt d z₀ (k+1) T := by
  have hObj (E : Over T) : ((coneAdDataAt d z₀ hz₀ A).restrict d f).chain.obj E = z₀ :=
    zeroExtendObjectAt_eq_zero z₀ _ _ _ (coneAdFace_of_not_coneTop h E)
  have hChain : ((coneAdDataAt d z₀ hz₀ A).restrict d f).chain = (zeroProjectiveAdDataAt d z₀ (k+1) T).chain := by
    fapply CategoryTheory.Functor.ext
    · exact hObj
    · intro E F g
      have hz : IsZero (((coneAdDataAt d z₀ hz₀ A).restrict d f).chain.obj E) := by rw [hObj]; exact hz₀
      exact hz.eq_of_src _ _
  apply projectiveAdData_ext_heq d hChain
  intro E
  have h₀ : ((coneAdDataAt d z₀ hz₀ A).restrict d f).pairing E = 0 := by
    change cast (congrArg (QuasiSymmetricStructure d _) (show _ = _ from rfl))
      ((coneAdDataAt d z₀ hz₀ A).pairing ((Over.map f).obj E)) = 0
    rw [coneAdDataAt_pairing_zero d z₀ hz₀ A _ (coneAdFace_of_not_coneTop h E),quasiSymmetricCast_zero]
    rfl
  exact (heq_of_eq h₀).trans (quasiSymmetricZero_heq d (hObj E) rfl)

theorem coneAdDataAt_isAd (A : ProjectiveAdData d k S) (hA : A.IsAd d) :
    (coneAdDataAt d z₀ hz₀ A).IsAd d := by
  refine ⟨?_,?_,?_⟩
  · intro E
    by_cases h : coneFaceProperty S E
    · change boundedProjectiveChain ((coneAdChainAt d z₀ hz₀ A).obj E)
      rw [coneAdChainAt_eq d z₀ hz₀ A E h]
      exact hA.1 _
    · change boundedProjectiveChain (zeroExtendObjectAt z₀ (coneFaceProperty S) (coneFaceStripFunctor S ⋙ A.chain) E)
      rw [zeroExtendObjectAt_eq_zero z₀ _ _ E h]
      exact explicitZeroChain_bounded z₀ hz₀
  · intro E F f i
    by_cases h : coneFaceProperty S E
    · let hF := coneFaceProperty_upward f h
      let u := (coneFaceStripFunctor S).map (ObjectProperty.homMk (X:=⟨E,h⟩) (Y:=⟨F,hF⟩) f)
      have he := zeroExtendMapAt_nonzero z₀ hz₀ (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
        (coneFaceStripFunctor S ⋙ A.chain) f h
      change (coneAdChainAt d z₀ hz₀ A).map f ≫ eqToHom (coneAdChainAt_eq d z₀ hz₀ A F hF) =
        eqToHom (coneAdChainAt_eq d z₀ hz₀ A E h) ≫ A.chain.map u at he
      have hh : HEq (A.chain.map u) ((coneAdChainAt d z₀ hz₀ A).map f) :=
        (eqToHom_comp_heq (coneAdChainAt_eq d z₀ hz₀ A E h) (A.chain.map u)).symm.trans
          ((heq_of_eq he.symm).trans (comp_eqToHom_heq ((coneAdChainAt d z₀ hz₀ A).map f) (coneAdChainAt_eq d z₀ hz₀ A F hF)))
      exact splitMonoComponents_transport₂ (coneAdChainAt_eq d z₀ hz₀ A E h).symm (coneAdChainAt_eq d z₀ hz₀ A F hF).symm hh
        (hA.2.1 _ _ u) i
    · have hz : IsZero ((coneAdDataAt d z₀ hz₀ A).chain.obj E) :=
        zeroExtendObjAt_zero z₀ hz₀ (coneFaceProperty S) (fun f h => coneFaceProperty_upward f h)
          (coneFaceStripFunctor S ⋙ A.chain) E h
      exact ⟨⟨0,((HomologicalComplex.eval _ _ i).map_isZero hz).eq_of_src _ _⟩⟩
  · intro T f
    by_cases h : coneFaceProperty S (Over.mk f)
    · obtain ⟨U,u,hT,hu⟩ := coneAdFace_as_cone f h
      subst T
      rw [eqToHom_refl,Category.id_comp] at hu
      rw [hu,coneAdDataAt_restrict_cone d z₀ hz₀]
      exact coneAdTopPoincareAt d z₀ hz₀ (A.restrict d u) (hA.2.2 U u)
    · rw [coneAdDataAt_restrict_zero d z₀ hz₀ A f h]
      exact zeroProjectiveAdTopPoincareAt d z₀ hz₀ (k+1) T

def coneProjectiveAdAt (A : ProjectiveAd d k S) : ProjectiveAd d (k+1) (coneSimplex S) :=
  ⟨coneAdDataAt d z₀ hz₀ A.val,coneAdDataAt_isAd d z₀ hz₀ A.val A.property⟩

theorem coneProjectiveAdAt_restrict_cone {T : SemiSimplexCategory} (A : ProjectiveAd d k S) (f : T ⟶ S) :
    projectiveAdRestriction d (coneSimplexMap f) (coneProjectiveAdAt d z₀ hz₀ A) =
      coneProjectiveAdAt d z₀ hz₀ (projectiveAdRestriction d f A) :=
  Subtype.ext (coneAdDataAt_restrict_cone d z₀ hz₀ A.val f)

theorem coneProjectiveAdAt_restrict_zero {T : SemiSimplexCategory} (A : ProjectiveAd d k S)
    (f : T ⟶ coneSimplex S) (h : ¬ coneFaceProperty S (Over.mk f)) :
    projectiveAdRestriction d f (coneProjectiveAdAt d z₀ hz₀ A) = zeroProjectiveAdAt d z₀ hz₀ (k+1) T :=
  Subtype.ext (coneAdDataAt_restrict_zero d z₀ hz₀ A.val f h)

theorem coneProjectiveAdAt_base (A : ProjectiveAd d k S) :
    projectiveAdRestriction d (coneBase S) (coneProjectiveAdAt d z₀ hz₀ A) =
      zeroProjectiveAdAt d z₀ hz₀ (k+1) S :=
  coneProjectiveAdAt_restrict_zero d z₀ hz₀ A _ (coneBase_not_property S)

theorem coneProjectiveAdAt_apex (A : ProjectiveAd d k S) :
    projectiveAdRestriction d (coneApex S) (coneProjectiveAdAt d z₀ hz₀ A) =
      zeroProjectiveAdAt d z₀ hz₀ (k+1) ⦋0⦌ₛ :=
  coneProjectiveAdAt_restrict_zero d z₀ hz₀ A _ (coneApex_not_property S)

omit [HasFiniteBiproducts C] in
theorem coneAdDataAt_zero (k : ℤ) (S : SemiSimplexCategory) :
    coneAdDataAt d z₀ hz₀ (zeroProjectiveAdDataAt d z₀ k S) =
      zeroProjectiveAdDataAt d z₀ (k+1) (coneSimplex S) := by
  let A := zeroProjectiveAdDataAt d z₀ k S
  have hObj (E : Over (coneSimplex S)) : (coneAdDataAt d z₀ hz₀ A).chain.obj E=z₀ := by
    by_cases h : coneFaceProperty S E
    · exact coneAdChainAt_eq d z₀ hz₀ A E h
    · exact zeroExtendObjectAt_eq_zero z₀ _ _ E h
  have hChain : (coneAdDataAt d z₀ hz₀ A).chain =
      (zeroProjectiveAdDataAt d z₀ (k+1) (coneSimplex S)).chain := by
    fapply CategoryTheory.Functor.ext
    · exact hObj
    · intro E F f
      have hE : IsZero ((coneAdDataAt d z₀ hz₀ A).chain.obj E) := (hObj E).symm ▸ hz₀
      exact hE.eq_of_src _ _
  apply projectiveAdData_ext_heq d hChain
  intro E
  have hp : (coneAdDataAt d z₀ hz₀ A).pairing E=0 := by
    by_cases h : coneFaceProperty S E
    · change dite (coneFaceProperty S E) _ _=_
      rw [dite_eq_left h]
      exact eq_of_heq ((cast_heq _ _).trans (quasiSymmetricZero_heq d (hObj E).symm (coneAdDegree_eq (k:=k) E h)))
    · exact coneAdDataAt_pairing_zero d z₀ hz₀ A E h
  exact (heq_of_eq hp).trans (quasiSymmetricZero_heq d (hObj E) rfl)

theorem coneProjectiveAdAt_zero (k : ℤ) (S : SemiSimplexCategory) :
    coneProjectiveAdAt d z₀ hz₀ (zeroProjectiveAdAt d z₀ hz₀ k S) =
      zeroProjectiveAdAt d z₀ hz₀ (k+1) (coneSimplex S) :=
  Subtype.ext (coneAdDataAt_zero d z₀ hz₀ k S)

end ConeAd

end Novikov.AdditiveAdjoint
