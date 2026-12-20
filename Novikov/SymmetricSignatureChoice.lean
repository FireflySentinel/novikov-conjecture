module

public import Novikov.ActualSymmetricSignature
public import Novikov.MatrixCoverChoice
public import Novikov.ChainMapPairingHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

section ModelComparison

variable {G : Type} [Group G] {n : ℕ} {M M' : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G} {f' : M'.space ⟶ classifyingSpace G}
    (P : MatrixCoverModel M f) (Q : MatrixCoverModel M' f')
    (E : HomotopyEquiv (matrixCoverRepChain P.K) (matrixCoverRepChain Q.K))

abbrev coverModelEquivDual :=
  extendMap (repSignedDualMap E.hom) (ComplexShape.embeddingUpIntGE 0)

abbrev coverModelEquivTarget :=
  extendMap E.hom (ComplexShape.embeddingUpIntLE n)

set_option backward.isDefEq.respectTransparency false in
theorem coverModelEquivTarget_eq :
    (coverRealizedTargetIso P).inv ≫ reversedCoverRepMap n (matrixModelExtendedEquivOfRep P Q E).hom ≫
      (coverRealizedTargetIso Q).hom = coverModelEquivTarget P Q E := by
  change (coverRealizedTargetIso P).inv ≫
    reversedCoverRepMap n (extendMap (matrixModelEquivOfRep P Q E).hom naturalChainEmbedding) ≫
      (coverRealizedTargetIso Q).hom = _
  rw [coverRealizedTargetIso_map P Q,matrixModelEquivOfRep_map P Q]

set_option backward.isDefEq.respectTransparency false in
theorem coverModelEquivDual_eq :
    (coverRealizedDualIso Q).inv ≫ reversedCoverRepMap n
      (projectiveDualChainMap (coverAdjoint G) n (matrixModelExtendedEquivOfRep P Q E).hom) ≫
        (coverRealizedDualIso P).hom = coverModelEquivDual P Q E := by
  change (coverRealizedDualIso Q).inv ≫ reversedCoverRepMap n
    (projectiveDualChainMap (coverAdjoint G) n
      (extendMap (matrixModelEquivOfRep P Q E).hom naturalChainEmbedding)) ≫
        (coverRealizedDualIso P).hom = _
  rw [coverRealizedDualIso_map P Q,matrixModelEquivOfRep_map P Q]

set_option backward.isDefEq.respectTransparency false in
theorem coverRealizedCapPush_eq :
    (coverRealizedDualIso Q).inv ≫ reversedCoverRepMap n
      (projectiveDualChainMap (coverAdjoint G) n (matrixModelExtendedEquivOfRep P Q E).hom ≫
        coverMatrixRawCap P ≫ (matrixModelExtendedEquivOfRep P Q E).hom) ≫ (coverRealizedTargetIso Q).hom =
      coverModelEquivDual P Q E ≫ coverMatrixCapMap P ≫ coverModelEquivTarget P Q E := by
  let d := coverAdjoint G
  let e := (matrixModelExtendedEquivOfRep P Q E).hom
  let a := coverRealizedDualIso Q
  let b := coverRealizedDualIso P
  let c := coverRealizedTargetIso P
  let o := coverRealizedTargetIso Q
  let k := coverMatrixRawCap P
  rw [←coverModelEquivDual_eq P Q E,←coverModelEquivTarget_eq P Q E,coverMatrixCapMap]
  let F := (matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ) ⋙
    (reverseChainEmbedding n).restrictionFunctor (Rep ℚ G)
  change a.inv ≫ F.map (projectiveDualChainMap d n e ≫ k ≫ e) ≫ o.hom =
    (a.inv ≫ F.map (projectiveDualChainMap d n e) ≫ b.hom) ≫
      (b.inv ≫ F.map k ≫ c.hom) ≫ (c.inv ≫ F.map e ≫ o.hom)
  simp only [Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
def coverModelRawCap_homotopy (h : Homotopy
    (coverModelEquivDual P Q E ≫ coverMatrixCapMap P ≫ coverModelEquivTarget P Q E)
    (coverMatrixCapMap Q)) :
    Homotopy (projectiveDualChainMap (coverAdjoint G) n (matrixModelExtendedEquivOfRep P Q E).hom ≫
      coverMatrixRawCap P ≫ (matrixModelExtendedEquivOfRep P Q E).hom) (coverMatrixRawCap Q) := by
  let a := coverRealizedDualIso Q
  let b := coverRealizedTargetIso Q
  let u := projectiveDualChainMap (coverAdjoint G) n (matrixModelExtendedEquivOfRep P Q E).hom ≫
      coverMatrixRawCap P ≫ (matrixModelExtendedEquivOfRep P Q E).hom
  let v := coverMatrixRawCap Q
  rw [←coverRealizedCapPush_eq P Q E,coverMatrixCapMap] at h
  have h' := (h.compLeft a.hom).compRight b.inv
  have hh : Homotopy (reversedCoverRepMap n u) (reversedCoverRepMap n v) := by
    simpa only [a,b,u,v,Category.assoc,Iso.hom_inv_id_assoc,Iso.hom_inv_id,Category.comp_id] using h'
  exact mapReverseHomotopyLift (matrixCoverRepFunctor (G:=G)) n hh

set_option backward.isDefEq.respectTransparency false in
theorem actualSymmetricSignatureOfModel_eq_of_cap_homotopy
    (h : Homotopy
      (coverModelEquivDual P Q E ≫ coverMatrixCapMap P ≫ coverModelEquivTarget P Q E)
      (coverMatrixCapMap Q)) :
    actualSymmetricSignatureOfModel P = actualSymmetricSignatureOfModel Q := by
  let d := coverAdjoint G
  let e := matrixModelExtendedEquivOfRep P Q E
  let X := matrixCoverModelExtended Q
  let a := pushPairing d e.hom n (coverMatrixDiagonal P)
  let b := coverMatrixDiagonal Q
  have ha : pairingBoundary d X n a=0 := by
    change pairingBoundary d X n (pushPairing d e.hom n (coverMatrixDiagonal P))=0
    rw [pushPairing_boundary,coverMatrixDiagonal_cycle,map_zero]
  have hb := coverMatrixDiagonal_cycle Q
  have hc : pairingChainMap d X n a ha =
      projectiveDualChainMap d n e.hom ≫ coverMatrixRawCap P ≫ e.hom := rfl
  have hh := (coverModelRawCap_homotopy P Q E h).symm
  change Homotopy (pairingChainMap d X n b hb)
    (projectiveDualChainMap d n e.hom ≫ coverMatrixRawCap P ≫ e.hom) at hh
  rw [←hc] at hh
  let B := pairingFromChainHomotopy d X n hh
  have hB := pairingFromChainHomotopy_boundary d X n a b ha hb hh
  have hstruct : structureHomotopic d
      (pushSymmetricStructure d e.hom (actualCoverSymmetricStructure P)) (actualCoverSymmetricStructure Q) := by
    change structureHomotopic d (pushSymmetricStructure d e.hom
      (symmetricStructureOfDiagonal d coverUniqueHalf (coverMatrixDiagonal P) (coverMatrixDiagonal_cycle P)))
      (symmetricStructureOfDiagonal d coverUniqueHalf b hb)
    rw [symmetricStructureOfDiagonal_push]
    exact symmetricStructureOfDiagonal_homotopic d coverUniqueHalf ha hb B hB
  exact symmetricLClass_equivalent d _ _ ⟨e,hstruct⟩

end ModelComparison

section ModelChoice

variable {G : Type} [Group G] {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G} (P Q : MatrixCoverModel M f)

def coverModelChoiceSingular_homotopy :
    Homotopy (P.equivalence.inv ≫ (matrixModelRepEquiv P Q).hom) Q.equivalence.inv := by
  have h := P.equivalence.homotopyInvHomId.compRightId Q.equivalence.inv
  exact (Homotopy.ofEq (by
    change P.equivalence.inv ≫ P.equivalence.hom ≫ Q.equivalence.inv =
      (P.equivalence.inv ≫ P.equivalence.hom) ≫ Q.equivalence.inv
    exact (Category.assoc _ _ _).symm)).trans h

def coverModelChoiceTarget_homotopy :
    Homotopy (coverSingularToModelTarget P ≫ coverModelEquivTarget P Q (matrixModelRepEquiv P Q))
      (coverSingularToModelTarget Q) := by
  have h := (coverModelChoiceSingular_homotopy P Q).extend (ComplexShape.embeddingUpIntLE n)
  rw [HomologicalComplex.extendMap_comp] at h
  exact h

def coverModelChoiceDual_homotopy :
    Homotopy (coverModelEquivDual P Q (matrixModelRepEquiv P Q) ≫ coverModelToSingularDual P)
      (coverModelToSingularDual Q) := by
  let iso := repSignedDual_equivariantSingularIso (classifyingCoverSingularAction f)
  have h := (repSignedDualHomotopy (coverModelChoiceSingular_homotopy P Q)).compRight iso.hom
  rw [repSignedDualMap_comp] at h
  have h' : Homotopy (repSignedDualMap (matrixModelRepEquiv P Q).hom ≫
      (repSignedDualMap P.equivalence.inv ≫ iso.hom)) (repSignedDualMap Q.equivalence.inv ≫ iso.hom) :=
    (Homotopy.ofEq (Category.assoc _ _ _).symm).trans h
  have he := h'.extend (ComplexShape.embeddingUpIntGE 0)
  rw [HomologicalComplex.extendMap_comp] at he
  exact he

theorem actualSymmetricSignatureOfModel_eq :
    actualSymmetricSignatureOfModel P = actualSymmetricSignatureOfModel Q := by
  let E := matrixModelRepEquiv P Q
  let a := coverModelEquivDual P Q E
  let b := coverModelEquivTarget P Q E
  let u := coverModelToSingularDual P
  let v := coverModelToSingularDual Q
  let c := coverFundamentalCapMap M f
  let s := coverSingularToModelTarget P
  let t := coverSingularToModelTarget Q
  have h₁ : Homotopy (a ≫ u ≫ c ≫ s ≫ b) (v ≫ c ≫ s ≫ b) := by
    simpa only [Category.assoc] using
      (coverModelChoiceDual_homotopy P Q).compRight (c ≫ s ≫ b)
  have h₂ : Homotopy (v ≫ c ≫ s ≫ b) (v ≫ c ≫ t) := by
    simpa only [Category.assoc] using (coverModelChoiceTarget_homotopy P Q).compLeft (v ≫ c)
  apply actualSymmetricSignatureOfModel_eq_of_cap_homotopy P Q E
  rw [coverMatrixCapMap_comparison,coverMatrixCapMap_comparison]
  simpa only [Category.assoc] using h₁.trans h₂

end ModelChoice

end Novikov
