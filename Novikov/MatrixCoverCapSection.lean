module

public import Novikov.MatrixCoverCapMap
public import Novikov.ProjectiveAWExchange
public import Novikov.ProjectiveDualGeneral

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Representation HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G] {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G} (P : MatrixCoverModel M f)

abbrev coverModelTransfer :=
  extendMap (coverCompactCochainTransferComplex f ≫
    (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction f)).inv ≫
      repSignedDualMap P.equivalence.hom) (ComplexShape.embeddingUpIntGE 0)

abbrev coverModelToSingularTarget := extendMap P.equivalence.hom (ComplexShape.embeddingUpIntLE n)

def coverModelTransfer_homotopy :
    Homotopy (coverModelTransfer P ≫ coverModelToSingularDual P)
      (extendMap (coverCompactCochainTransferComplex f) (ComplexShape.embeddingUpIntGE 0)) := by
  let O := repSignedDual_equivariantSingularIso (classifyingCoverSingularAction f)
  let t := coverCompactCochainTransferComplex f
  have h := repSignedDualHomotopy P.equivalence.homotopyInvHomId
  rw [repSignedDualMap_comp,repSignedDualMap_id] at h
  have hh := (h.compLeft (t ≫ O.inv)).compRight O.hom
  have hh' : Homotopy ((t ≫ O.inv ≫ repSignedDualMap P.equivalence.hom) ≫
      (repSignedDualMap P.equivalence.inv ≫ O.hom)) t := by
    simpa only [Category.assoc,Category.comp_id,Iso.inv_hom_id,Category.id_comp] using hh
  have he := hh'.extend (ComplexShape.embeddingUpIntGE 0)
  rw [HomologicalComplex.extendMap_comp] at he
  exact he

def originalCoverCapSection :
    Σ g : groupRingCapTarget (classifyingCoverSingularAction f) n ⟶ coverCompactComplex M f,
      Homotopy (g ≫ coverCompactCapComplexMap M f) (𝟙 _) := by
  let _ := groupRingCapTarget_isKProjective (classifyingCoverSingularFreeOrbit f) n
  let h := quasiIso_has_homotopy_section (coverCompactCapComplexMap M f) (coverCompactCapComplexMap_quasiIso M f)
  exact ⟨Classical.choose h,(Classical.choose_spec h).some⟩

def coverModelCapSection : coverModelRepTarget P ⟶ coverModelRepDual P :=
  coverModelToSingularTarget P ≫ (originalCoverCapSection (M:=M) (f:=f)).1 ≫ coverModelTransfer P

def coverModelCapSection_homotopy : Homotopy (coverModelCapSection P ≫ coverMatrixCapMap P) (𝟙 _) := by
  let e := P.equivalence
  let a := coverModelToSingularTarget P
  let b := coverSingularToModelTarget P
  let g := originalCoverCapSection (M:=M) (f:=f)
  let t := coverModelTransfer P
  let c := coverModelToSingularDual P
  let cap := coverFundamentalCapMap M f
  let z := extendMap (coverCompactCochainTransferComplex f) (ComplexShape.embeddingUpIntGE 0)
  have he : Homotopy (a ≫ b) (𝟙 _) := by
    have hh := e.homotopyHomInvId.extend (ComplexShape.embeddingUpIntLE n)
    rw [HomologicalComplex.extendMap_comp,HomologicalComplex.extendMap_id] at hh
    exact hh
  have htransfer := ((coverModelTransfer_homotopy P).compLeft (a ≫ g.1)).compRight (cap ≫ b)
  have h₁ : Homotopy (coverModelCapSection P ≫ coverMatrixCapMap P)
      (a ≫ g.1 ≫ z ≫ cap ≫ b) := by
    rw [coverMatrixCapMap_comparison]
    exact Homotopy.trans (Homotopy.ofEq (by dsimp only [a,b,g,cap]; simp only [coverModelCapSection,Category.assoc]))
      (htransfer.trans (Homotopy.ofEq (by dsimp only [z]; simp only [Category.assoc])))
  have h₂ : Homotopy (a ≫ g.1 ≫ z ≫ cap ≫ b) (a ≫ b) := by
    have h := (g.2.compLeft a).compRight b
    exact Homotopy.trans (Homotopy.ofEq (by dsimp only [z,cap]; simp only [coverCompactCapComplexMap,Category.assoc]))
      (h.trans (Homotopy.ofEq (by simp)))
  exact h₁.trans (h₂.trans he)

def coverRealizedCapSection : coverRealizedTarget P ⟶ coverRealizedDual P :=
  (coverRealizedTargetIso P).hom ≫ coverModelCapSection P ≫ (coverRealizedDualIso P).inv

def coverRealizedCapSection_homotopy : Homotopy
    (coverRealizedCapSection P ≫ reversedCoverRepMap n (coverMatrixRawCap P)) (𝟙 _) := by
  let e := coverRealizedDualIso P
  let a := coverRealizedTargetIso P
  have h := ((coverModelCapSection_homotopy P).compLeft a.hom).compRight a.inv
  refine (Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq ?_))
  · dsimp only [a]
    simp only [coverRealizedCapSection,coverMatrixCapMap,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · simp

end Novikov
