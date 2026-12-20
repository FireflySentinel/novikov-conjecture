module

public import Novikov.CoverSignedCochains
public import Novikov.CoverCapHomologyComparison
public import Novikov.CoverPoincareDuality
public import Novikov.GroupRingFiniteDomination
public import Novikov.MapExtend

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Representation
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {n : ℕ} (M : ClosedOrientedManifold.{u} n)
    (f : M.space ⟶ classifyingSpace G)

abbrev coverCompactComplex (f : M.space ⟶ classifyingSpace G) :=
  (coverCompactSignedComplex f).extend (ComplexShape.embeddingUpIntGE 0)

def coverFundamentalCapMap : groupRingCapSource (classifyingCoverSingularAction f) ⟶
    groupRingCapTarget (classifyingCoverSingularAction f) n :=
  groupRingCapComplexMap (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle
    (by intro k h; subst n; exact M.fundamentalFreeCycle_cycle k rfl)

def coverCompactCapComplexMap : coverCompactComplex M f ⟶
    groupRingCapTarget (classifyingCoverSingularAction f) n :=
  extendMap (coverCompactCochainTransferComplex f) (ComplexShape.embeddingUpIntGE 0) ≫
    coverFundamentalCapMap M f

abbrev coverOrdinaryCompactComplex :=
  (compactlySupportedCochainComplex (classifyingCoverTop f)).extend (ComplexShape.embeddingUpIntGE 0)

abbrev coverOrdinarySingularTarget :=
  (rationalSingularChains (classifyingCoverTop f)).extend (ComplexShape.embeddingUpIntLE n)

def coverCompactSourceIso :
    ((forgetCoverRep (G:=G)).mapHomologicalComplex (.up ℤ)).obj (coverCompactComplex M f) ≅
      coverOrdinaryCompactComplex M f :=
  mapExtendIso (forgetCoverRep (G:=G)) (ComplexShape.embeddingUpIntGE 0) (coverCompactSignedComplex f) ≪≫
    ((ComplexShape.embeddingUpIntGE 0).extendFunctor _).mapIso (coverCompactSignedIso f)

def coverSingularTargetIso :
    ((forgetCoverRep (G:=G)).mapHomologicalComplex (.up ℤ)).obj
      (groupRingCapTarget (classifyingCoverSingularAction f) n) ≅ coverOrdinarySingularTarget M f :=
  mapExtendIso (forgetCoverRep (G:=G)) (ComplexShape.embeddingUpIntLE n)
      (equivariantSimplicialComplex (classifyingCoverSingularAction f)) ≪≫
    ((ComplexShape.embeddingUpIntLE n).extendFunctor _).mapIso
      (equivariantForgetIso (classifyingCoverSingularAction f) ≪≫
        (simpChainFreeComplexIso (classifyingCoverSingular f)).symm)

def coverOrdinaryCapMap : coverOrdinaryCompactComplex M f ⟶ coverOrdinarySingularTarget M f :=
  (coverCompactSourceIso M f).inv ≫
    ((forgetCoverRep (G:=G)).mapHomologicalComplex (.up ℤ)).map (coverCompactCapComplexMap M f) ≫
    (coverSingularTargetIso M f).hom

theorem coverCompactCapComplexMap_component (p q : ℕ) (h : p+q=n) :
    (coverCompactCapComplexMap M f).f (p:ℤ) =
      ((coverCompactSignedComplex f).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).hom ≫
      (coverCompactCochainTransferComplex f).f p ≫
      groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n h M.fundamentalFreeCycle ≫
      ((equivariantSimplicialComplex (classifyingCoverSingularAction f)).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)).inv := by
  change (extendMap (coverCompactCochainTransferComplex f) (ComplexShape.embeddingUpIntGE 0)).f (p:ℤ) ≫
    groupRingCapComponent (classifyingCoverSingularFreeOrbit f) n M.fundamentalFreeCycle p = _
  rw [extendMap_f _ _ (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE]),
    groupRingCapComponent_nat _ p q n h]
  simp

theorem coverCompactSourceIso_hom_f (p : ℕ) :
    (coverCompactSourceIso M f).hom.f (p:ℤ) =
      (forgetCoverRep (G:=G)).map ((coverCompactSignedComplex f).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).hom ≫
      (coverCompactSignedIso f).hom.f p ≫
      ((compactlySupportedCochainComplex (classifyingCoverTop f)).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).inv := by
  unfold coverCompactSourceIso
  change (mapExtendIso _ _ _).hom.f (p:ℤ) ≫ (extendMap _ _).f (p:ℤ)=_
  rw [mapExtendIso_hom_f _ _ _ (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE]),
    extendMap_f _ _ (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])]
  simp

theorem coverSingularTargetIso_hom_f (p q : ℕ) (h : p+q=n) :
    (coverSingularTargetIso M f).hom.f (p:ℤ) =
      (forgetCoverRep (G:=G)).map ((equivariantSimplicialComplex (classifyingCoverSingularAction f)).extendXIso
        (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)).hom ≫
      freeToSimpChain (classifyingCoverSingular f) q ≫
      ((rationalSingularChains (classifyingCoverTop f)).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)).inv := by
  unfold coverSingularTargetIso
  change (mapExtendIso _ _ _).hom.f (p:ℤ) ≫ (extendMap _ _).f (p:ℤ)=_
  have hq : (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) := by change (n:ℤ)-q=p; omega
  rw [mapExtendIso_hom_f _ _ _ hq,extendMap_f _ _ hq]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coverOrdinaryCapMap_component (p q : ℕ) (h : p+q=n) :
    (coverOrdinaryCapMap M f).f (p:ℤ) =
      ((compactlySupportedCochainComplex (classifyingCoverTop f)).extendXIso (ComplexShape.embeddingUpIntGE 0)
        (show (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) by simp [ComplexShape.embeddingUpIntGE])).hom ≫
      (coverCompactSignedIso f).inv.f p ≫
      (forgetCoverRep (G:=G)).map ((coverCompactCochainTransferComplex f).f p) ≫
      (forgetCoverRep (G:=G)).map (groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n h M.fundamentalFreeCycle) ≫
      freeToSimpChain (classifyingCoverSingular f) q ≫
      ((rationalSingularChains (classifyingCoverTop f)).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)).inv := by
  let e := (coverCompactSourceIso M f).hom
  have : IsIso (e.f (p:ℤ)) := by dsimp [e]; infer_instance
  apply (cancel_epi (e.f (p:ℤ))).mp
  have he : e.f (p:ℤ) ≫ (coverCompactSourceIso M f).inv.f (p:ℤ)=𝟙 _ :=
    congrArg (fun F=>F.f (p:ℤ)) (coverCompactSourceIso M f).hom_inv_id
  change e.f (p:ℤ) ≫ ((coverCompactSourceIso M f).inv.f (p:ℤ) ≫
    (forgetCoverRep (G:=G)).map ((coverCompactCapComplexMap M f).f (p:ℤ)) ≫
    (coverSingularTargetIso M f).hom.f (p:ℤ)) = _
  rw [←Category.assoc,he,Category.id_comp,coverCompactCapComplexMap_component M f p q h,
    coverSingularTargetIso_hom_f M f p q h]
  rw [Functor.map_comp,Functor.map_comp,Functor.map_comp]
  simp only [Category.assoc]
  let a := (equivariantSimplicialComplex (classifyingCoverSingularAction f)).extendXIso (ComplexShape.embeddingUpIntLE n)
        (show (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) by change (n:ℤ)-q=p; omega)
  have ha : (forgetCoverRep (G:=G)).map a.inv ≫ (forgetCoverRep (G:=G)).map a.hom = 𝟙 _ :=
    (Functor.map_comp _ _ _).symm.trans (by rw [Iso.inv_hom_id]; exact (forgetCoverRep (G:=G)).map_id _)
  rw [←Category.assoc ((forgetCoverRep (G:=G)).map a.inv),ha,Category.id_comp]
  dsimp only [e]
  rw [coverCompactSourceIso_hom_f M f p]
  have hs : (coverCompactSignedIso f).hom.f p ≫ (coverCompactSignedIso f).inv.f p = 𝟙 _ :=
    congrArg (fun F=>F.f p) (coverCompactSignedIso f).hom_inv_id
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [←Category.assoc ((coverCompactSignedIso f).hom.f p),hs,Category.id_comp]

end Novikov
