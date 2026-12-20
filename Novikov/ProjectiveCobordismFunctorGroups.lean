module

public import Novikov.ProjectiveAdFunctor
public import Novikov.ProjectiveAdEdgeComparison
public import Novikov.ProjectiveAdVertexIdentity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical Simplicial ZeroObject

namespace Novikov

open AdditiveAdjoint

universe u v

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (d : AdditiveAdjoint C) (d' : AdditiveAdjoint D)
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map (d.adj X Y f) = d'.adj (F.obj X) (F.obj Y) (F.map f))
variable [HasZeroObject (Karoubi (Mat_ C))] [HasZeroObject (Karoubi (Mat_ D))]

omit [HasZeroObject (Karoubi (Mat_ C))] [HasZeroObject (Karoubi (Mat_ D))] in
theorem mapProjectiveAdVertexClass {k : ℤ} (A : d.matrixAdjointData.ProjectiveAd k ⦋0⦌ₛ)
    (hA : (mapProjectiveAdData F d d' h A.val).IsAd d'.matrixAdjointData) :
    projectiveAdVertexClass d'.matrixAdjointData k ⟨mapProjectiveAdData F d d' h A.val,hA⟩ =
      projectiveSymmetricLMap F d d' h (-k) (projectiveAdVertexClass d.matrixAdjointData k A) := by
  let B : d'.matrixAdjointData.ProjectiveAd k ⦋0⦌ₛ := ⟨mapProjectiveAdData F d d' h A.val,hA⟩
  let P := projectiveAdVertexComplex d.matrixAdjointData k A
  let Q := projectiveAdVertexComplex d'.matrixAdjointData k B
  change symmetricLClass d'.matrixAdjointData Q =
    projectiveSymmetricLMap F d d' h (-k) (symmetricLClass d.matrixAdjointData P)
  rw [projectiveSymmetricLMap_class]
  let E := projectiveAdTop ⦋0⦌ₛ
  apply symmetricLClass_of_same_pairing
  · exact (projectiveAdVertexComplex_chain d'.matrixAdjointData k B).trans
      (congrArg (projectiveChainMapFunctor F).obj (projectiveAdVertexComplex_chain d.matrixAdjointData k A).symm)
  · have hP := projectiveAdVertexComplex_pairing_heq d.matrixAdjointData k A
    have hQ := projectiveAdVertexComplex_pairing_heq d'.matrixAdjointData k B
    have hX : P.chain=A.val.chain.obj E := projectiveAdVertexComplex_chain d.matrixAdjointData k A
    have hdeg : -k=(E.left.len:ℤ)-k := by change -k=(0:ℤ)-k; omega
    have he := mapQuasiSymmetric_heq F d d' h hX hdeg hP
    change HEq (mapQuasiSymmetric F d d' h P.chain (-k)
      (quasiOfSymmetric d.matrixAdjointData P.structureData)) (B.val.pairing E) at he
    rw [mapQuasiSymmetric_ofSymmetric] at he
    exact hQ.trans he.symm

def mapProjectiveAdPiZero (k : ℤ)
    (valid : ∀ {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S),
      (mapProjectiveAdData F d d' h A.val).IsAd d'.matrixAdjointData) :
    projectiveCobordismPiZero d.matrixAdjointData k → projectiveCobordismPiZero d'.matrixAdjointData k :=
  Quot.map (fun A => ⟨mapProjectiveAdData F d d' h A.val,valid A⟩) (by
    intro A B hp
    obtain ⟨E,hA,hB⟩ := hp
    refine ⟨⟨mapProjectiveAdData F d d' h E.val,valid E⟩,?_,?_⟩
    · change (mapProjectiveAdData F d d' h E.val).restrict d'.matrixAdjointData (edgeVertex 0) =
        mapProjectiveAdData F d d' h A.val
      rw [← mapProjectiveAdData_restrict F d d' h, hA]
    · change (mapProjectiveAdData F d d' h E.val).restrict d'.matrixAdjointData (edgeVertex 1) =
        mapProjectiveAdData F d d' h B.val
      rw [← mapProjectiveAdData_restrict F d d' h, hB])

theorem mapProjectiveAdPiZeroToL (k : ℤ)
    (valid : ∀ {S : SemiSimplexCategory} (A : d.matrixAdjointData.ProjectiveAd k S),
      (mapProjectiveAdData F d d' h A.val).IsAd d'.matrixAdjointData)
    (x : projectiveCobordismPiZero d.matrixAdjointData k) :
    projectiveCobordismPiZeroToL d'.matrixAdjointData k (mapProjectiveAdPiZero F d d' h k valid x) =
      projectiveSymmetricLMap F d d' h (-k) (projectiveCobordismPiZeroToL d.matrixAdjointData k x) := by
  induction x using Quot.ind with
  | mk A => exact mapProjectiveAdVertexClass F d d' h A (valid A)

end Novikov
