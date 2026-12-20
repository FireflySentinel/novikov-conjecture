module

public import Novikov.SymmetricSignatureChoice
public import Novikov.ComplexSymmetricSignature
public import Novikov.CoverMapHomotopy
public import Novikov.GroupRingCapNaturality
public import Novikov.GroupRingCapCycleHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G] {n : ℕ} {M M' : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G} (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (P : MatrixCoverModel M' (coverBaseTo ψ ≫ f)) (Q : MatrixCoverModel M f)

abbrev coverNaturalModelRepEquiv :
    HomotopyEquiv (matrixCoverRepChain P.K) (matrixCoverRepChain Q.K) :=
  P.equivalence.trans ((coverMapChainEquiv f ψ).trans Q.equivalence.symm)

abbrev coverNaturalModelDual :=
  coverModelEquivDual P Q (coverNaturalModelRepEquiv ψ P Q)

abbrev coverNaturalModelTarget :=
  coverModelEquivTarget P Q (coverNaturalModelRepEquiv ψ P Q)

abbrev coverNaturalSingularDual :=
  extendMap (signedGroupRingDualMap
    (TopCat.toSSet.map (classifyingCoverMap f (coverBaseTo ψ)))
    (classifyingCoverMap_simplicialEquivariant f (coverBaseTo ψ))) (ComplexShape.embeddingUpIntGE 0)

abbrev coverNaturalSingularTarget := extendMap (coverMapChain f ψ) (ComplexShape.embeddingUpIntLE n)

def coverNaturalModelSingular_homotopy :
    Homotopy (P.equivalence.inv ≫ (coverNaturalModelRepEquiv ψ P Q).hom)
      (coverMapChain f ψ ≫ Q.equivalence.inv) := by
  have h := P.equivalence.homotopyInvHomId.compRightId (coverMapChain f ψ ≫ Q.equivalence.inv)
  exact (Homotopy.ofEq (by
    change P.equivalence.inv ≫ P.equivalence.hom ≫ (coverMapChainEquiv f ψ).hom ≫ Q.equivalence.inv =
      (P.equivalence.inv ≫ P.equivalence.hom) ≫ coverMapChain f ψ ≫ Q.equivalence.inv
    simp only [coverMapChainEquiv_hom,Category.assoc])).trans h

def coverNaturalModelTarget_homotopy :
    Homotopy (coverSingularToModelTarget P ≫ coverNaturalModelTarget ψ P Q)
      (coverNaturalSingularTarget ψ ≫ coverSingularToModelTarget Q) := by
  have h := (coverNaturalModelSingular_homotopy ψ P Q).extend (ComplexShape.embeddingUpIntLE n)
  rw [HomologicalComplex.extendMap_comp,HomologicalComplex.extendMap_comp] at h
  exact h

def coverNaturalModelDual_homotopy :
    Homotopy (coverNaturalModelDual ψ P Q ≫ coverModelToSingularDual P)
      (coverModelToSingularDual Q ≫ coverNaturalSingularDual ψ) := by
  let A := classifyingCoverSingularAction (coverBaseTo ψ ≫ f)
  let B := classifyingCoverSingularAction f
  let I := repSignedDual_equivariantSingularIso A
  let J := repSignedDual_equivariantSingularIso B
  have h := (repSignedDualHomotopy (coverNaturalModelSingular_homotopy ψ P Q)).compRight I.hom
  rw [repSignedDualMap_comp,repSignedDualMap_comp] at h
  have h' : Homotopy (repSignedDualMap (coverNaturalModelRepEquiv ψ P Q).hom ≫
      (repSignedDualMap P.equivalence.inv ≫ I.hom))
      ((repSignedDualMap Q.equivalence.inv ≫ J.hom) ≫
        (J.inv ≫ repSignedDualMap (coverMapChain f ψ) ≫ I.hom)) := by
    exact (Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      (h.trans (Homotopy.ofEq (by simp only [Category.assoc,Iso.hom_inv_id_assoc])))
  change Homotopy (extendMap (repSignedDualMap (coverNaturalModelRepEquiv ψ P Q).hom) (ComplexShape.embeddingUpIntGE 0) ≫
      extendMap (repSignedDualMap P.equivalence.inv ≫ I.hom) (ComplexShape.embeddingUpIntGE 0))
      (extendMap (repSignedDualMap Q.equivalence.inv ≫ J.hom) (ComplexShape.embeddingUpIntGE 0) ≫
        extendMap (J.inv ≫ repSignedDualMap (coverMapChain f ψ) ≫ I.hom) (ComplexShape.embeddingUpIntGE 0))
  rw [←HomologicalComplex.extendMap_comp,←HomologicalComplex.extendMap_comp]
  exact h'.extend (ComplexShape.embeddingUpIntGE 0)

theorem coverNaturalPushCap_homotopy (hψ : OrientationPreserving M M' ψ) :
    Nonempty (Homotopy (coverNaturalSingularDual ψ ≫ coverFundamentalCapMap M' (coverBaseTo ψ ≫ f) ≫
      coverNaturalSingularTarget ψ) (coverFundamentalCapMap M f)) := by
  let a := coverBaseTo ψ
  let S := classifyingCoverSingularFreeOrbit (a ≫ f)
  let T := classifyingCoverSingularFreeOrbit f
  let z := freeSimplicialMap (TopCat.toSSet.map a) n M'.fundamentalFreeCycle
  have hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary _ k (cast (congrArg (freeSimplicialChain (TopCat.toSSet.obj M.space)) h) z)=0 := by
    intro k h
    subst n
    change freeSimplicialBoundary _ k (freeSimplicialMap (TopCat.toSSet.map a) (k+1) M'.fundamentalFreeCycle)=0
    rw [freeSimplicialMap_boundary]
    have hh : freeSimplicialBoundary (TopCat.toSSet.obj M'.space) k M'.fundamentalFreeCycle=0 :=
      M'.fundamentalFreeCycle_cycle k rfl
    rw [hh,map_zero]
  have he := groupRingCapComplexMap_natural
    (TopCat.toSSet.map (classifyingCoverMap f a)) (classifyingCoverMap_simplicialEquivariant f a)
    S T (TopCat.toSSet.map a) (classifyingCoverMap_simplicialSquare f a) n M'.fundamentalFreeCycle
    (fun k h=>by subst n; exact M'.fundamentalFreeCycle_cycle k rfl) (fun k h=>by subst n; exact hz k rfl)
  obtain ⟨w,hw⟩ := M.fundamentalFreeCycle_natural M' ψ hψ
  have hh := groupRingCapComplexMap_homotopy T n M.fundamentalFreeCycle z
    (fun k h=>by subst n; exact M.fundamentalFreeCycle_cycle k rfl) (fun k h=>by subst n; exact hz k rfl) w hw
  exact ⟨(Homotopy.ofEq he).trans hh.symm⟩

theorem coverNaturalModelCap_homotopy (hψ : OrientationPreserving M M' ψ) :
    Nonempty (Homotopy (coverNaturalModelDual ψ P Q ≫ coverMatrixCapMap P ≫ coverNaturalModelTarget ψ P Q)
      (coverMatrixCapMap Q)) := by
  let a := coverNaturalModelDual ψ P Q
  let b := coverNaturalModelTarget ψ P Q
  let u := coverModelToSingularDual P
  let v := coverModelToSingularDual Q
  let c := coverFundamentalCapMap M' (coverBaseTo ψ ≫ f)
  let s := coverSingularToModelTarget P
  let t := coverSingularToModelTarget Q
  let x := coverNaturalSingularDual (f:=f) ψ
  let y := coverNaturalSingularTarget (f:=f) ψ
  have h₁ : Homotopy (a ≫ u ≫ c ≫ s ≫ b) (v ≫ x ≫ c ≫ s ≫ b) := by
    simpa only [Category.assoc] using (coverNaturalModelDual_homotopy ψ P Q).compRight (c ≫ s ≫ b)
  have h₂ : Homotopy (v ≫ x ≫ c ≫ s ≫ b) (v ≫ x ≫ c ≫ y ≫ t) := by
    simpa only [Category.assoc] using (coverNaturalModelTarget_homotopy ψ P Q).compLeft (v ≫ x ≫ c)
  obtain ⟨h₃⟩ := coverNaturalPushCap_homotopy (f:=f) ψ hψ
  have h₄ : Homotopy (v ≫ x ≫ c ≫ y ≫ t) (v ≫ coverFundamentalCapMap M f ≫ t) := by
    simpa only [Category.assoc] using (h₃.compLeft v).compRight t
  rw [coverMatrixCapMap_comparison,coverMatrixCapMap_comparison]
  exact ⟨by simpa only [Category.assoc] using h₁.trans (h₂.trans h₄)⟩

theorem actualSymmetricSignatureOfModel_natural (hψ : OrientationPreserving M M' ψ) :
    actualSymmetricSignatureOfModel P = actualSymmetricSignatureOfModel Q := by
  obtain ⟨h⟩ := coverNaturalModelCap_homotopy ψ P Q hψ
  exact actualSymmetricSignatureOfModel_eq_of_cap_homotopy P Q (coverNaturalModelRepEquiv ψ P Q) h

theorem actualSymmetricSignature_natural (hψ : OrientationPreserving M M' ψ) :
    actualSymmetricSignature M' (coverBaseTo ψ ≫ f)=actualSymmetricSignature M f :=
  actualSymmetricSignatureOfModel_natural ψ (matrixCoverModel_exists M' (coverBaseTo ψ ≫ f)).some
    (matrixCoverModel_exists M f).some hψ

theorem complexSymmetricSignature_natural (hψ : OrientationPreserving M M' ψ) :
    complexSymmetricSignature M' (coverBaseTo ψ ≫ f)=complexSymmetricSignature M f := by
  rw [complexSymmetricSignature,complexSymmetricSignature,actualSymmetricSignature_natural ψ hψ]

theorem rationalComplexSymmetricSignature_natural (hψ : OrientationPreserving M M' ψ) :
    rationalComplexSymmetricSignature M' (coverBaseTo ψ ≫ f)=rationalComplexSymmetricSignature M f := by
  rw [rationalComplexSymmetricSignature,rationalComplexSymmetricSignature,complexSymmetricSignature_natural ψ hψ]

end Novikov
