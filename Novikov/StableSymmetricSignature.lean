module

public import Novikov.ProjectiveStableHurewicz
public import Novikov.SymmetricSignatureNaturality
public import Novikov.ProjectiveCobordismGroups
public import Novikov.ComplexRingLPeriodicity
public import Novikov.RelativeAssemblyCharacter
public import NovikovDefinitions.OrbitProjectiveSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Simplicial

namespace Novikov

open AdditiveAdjoint

local instance signatureSingleObjLinear (R : Type) [Ring R] [Algebra ℂ R] :
    CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c a b := mul_smul_comm c (b : R) (a : R)
  comp_smul _ _ _ a c b := smul_mul_assoc c (b : R) (a : R)

variable {G : Type} [Group G]

abbrev complexGroupRingAdjoint (G : Type) [Group G] :=
  (singleObjAdjointData (MonoidAlgebra ℂ G)).matrixAdjointData

def complexSymmetricSignaturePoincare {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) : (complexGroupRingAdjoint G).SymmetricPoincareComplex n :=
  mapSymmetricPoincareComplex (ringFunctor (rationalGroupRingComplexification G))
    (singleObjAdjointData (MonoidAlgebra ℚ G)) (singleObjAdjointData (MonoidAlgebra ℂ G))
    (fun a => rationalGroupRingComplexification_star a)
    (actualCoverSymmetricPoincare (matrixCoverModel_exists M f).some)

theorem complexSymmetricSignaturePoincare_class {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) :
    symmetricLClass (complexGroupRingAdjoint G) (complexSymmetricSignaturePoincare M f) =
      complexSymmetricSignature M f := by
  unfold complexSymmetricSignature projectiveRingLMap actualSymmetricSignature actualSymmetricSignatureOfModel
  exact (projectiveSymmetricLMap_class _ _ _ _ _).symm

def complexSymmetricSignatureAd {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) : (complexGroupRingAdjoint G).ProjectiveAd (-(n:ℤ)) ⦋0⦌ₛ :=
  projectiveAdOfVertexComplex (complexGroupRingAdjoint G) (-(n:ℤ))
    (cast (congrArg (SymmetricPoincareComplex (complexGroupRingAdjoint G)) (neg_neg (n:ℤ)).symm)
      (complexSymmetricSignaturePoincare M f))

theorem complexSymmetricSignatureAd_class {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) :
    cast (congrArg (ProjectiveSymmetricL (complexGroupRingAdjoint G)) (neg_neg (n:ℤ)))
      (projectiveCobordismPiZeroToL (complexGroupRingAdjoint G) (-(n:ℤ))
        (Quot.mk _ (complexSymmetricSignatureAd M f))) = complexSymmetricSignature M f := by
  let d := complexGroupRingAdjoint G
  let e := neg_neg (n:ℤ)
  change cast (congrArg (ProjectiveSymmetricL d) e)
    (projectiveAdVertexClass d (-(n:ℤ)) (complexSymmetricSignatureAd M f)) = _
  rw [complexSymmetricSignatureAd,projectiveAdOfVertexComplex_class,castProjectiveSymmetricL_class d e,cast_cast]
  exact complexSymmetricSignaturePoincare_class M f

def complexSymmetricSignatureStableClass {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) :
    (canonicalProjectiveStableChains (singleObjAdjointData (MonoidAlgebra ℂ G))).homology n :=
  cast (congrArg (fun j => ((canonicalProjectiveStableChains
    (singleObjAdjointData (MonoidAlgebra ℂ G))).homology j : Type 1)) (neg_neg (n:ℤ)))
    ((canonicalProjectiveStableData (singleObjAdjointData (MonoidAlgebra ℂ G))).stableVertexHurewicz
      (-(n:ℤ)) (complexSymmetricSignatureAd M f))

theorem complexSymmetricSignatureStableClass_natural {n : ℕ} {M M' : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G} (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ) :
    complexSymmetricSignatureStableClass M' (TopCat.ofHom ψ.toFun ≫ f) =
      complexSymmetricSignatureStableClass M f := by
  let d := complexGroupRingAdjoint G
  let k : ℤ := -(n:ℤ)
  let f' := TopCat.ofHom ψ.toFun ≫ f
  let A := complexSymmetricSignatureAd M' f'
  let B := complexSymmetricSignatureAd M f
  have hclass : projectiveAdVertexClass d k A = projectiveAdVertexClass d k B := by
    apply (Equiv.cast (congrArg (ProjectiveSymmetricL d) (show -k = n from neg_neg (n:ℤ)))).injective
    change cast (congrArg (ProjectiveSymmetricL d) (neg_neg (n:ℤ)))
        (projectiveCobordismPiZeroToL d k (Quot.mk _ A)) =
      cast (congrArg (ProjectiveSymmetricL d) (neg_neg (n:ℤ)))
        (projectiveCobordismPiZeroToL d k (Quot.mk _ B))
    rw [complexSymmetricSignatureAd_class, complexSymmetricSignatureAd_class]
    exact complexSymmetricSignature_natural ψ hψ
  obtain ⟨E,hA,hB⟩ := projectiveAdPath_of_class_eq d
    (karoubiComplexUniqueHalf (C:=Mat_ (SingleObj (MonoidAlgebra ℂ G))))
    (complexRingProjectiveImaginary (MonoidAlgebra ℂ G)) A B hclass
  unfold complexSymmetricSignatureStableClass
  exact congrArg (cast (congrArg (fun j => ((canonicalProjectiveStableChains
    (singleObjAdjointData (MonoidAlgebra ℂ G))).homology j : Type 1)) (neg_neg (n:ℤ))))
    ((canonicalProjectiveStableData (singleObjAdjointData (MonoidAlgebra ℂ G))).stableVertexHurewicz_edge
      k E A B (Subtype.ext hA) (Subtype.ext hB))

end Novikov
