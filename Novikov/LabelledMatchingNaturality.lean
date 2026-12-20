module

public import Novikov.LabelledTransportCoefficient
public import Novikov.ProjectiveProductCompatibility

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct
open scoped Classical TensorProduct

namespace Novikov

open FiniteCategoryProjectives FiniteTransportProjectives ProjectiveLFunctor

section Conjugation

variable {R S T U : Type} [Ring R] [StarRing R] [Ring S] [StarRing S]
    [Ring T] [StarRing T] [Ring U] [StarRing U]

theorem projectiveRingLStarEquiv_ringLMap (e : R ≃⋆+* S) (n : ℤ) (a : RingProjectiveL R n) :
    projectiveRingLStarEquiv e n a=ringLMap e.toNonUnitalStarRingHom n a :=
  (DFunLike.congr_fun (ringLMap_of_unital e.toRingHom (map_star e) n) a).symm

theorem ringLMap_conjugation (e : R ≃⋆+* T) (f : S ≃⋆+* U) (m : T →⋆ₙ+* U)
    (h : R →⋆ₙ+* S) (he : m.comp e.toNonUnitalStarRingHom=f.toNonUnitalStarRingHom.comp h)
    (n : ℤ) (a : RingProjectiveL R n) :
    ringLMap m n (projectiveRingLStarEquiv e n a)=
      projectiveRingLStarEquiv f n (ringLMap h n a) := by
  rw [projectiveRingLStarEquiv_ringLMap,projectiveRingLStarEquiv_ringLMap,
    ← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,← ringLMap_comp,
    ← ringLMap_comp,he]

end Conjugation

variable {G S A B : Type} [Group G] [MulAction G S] [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]
    {ι : Type} [Fintype ι] (x : ι → S) (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a)=β g (f a))

theorem labelledGeneratorMatching_comp :
    (NonUnitalStarRingHom.ofClass (matchingUnitalCoefficientHom α β x f hf)).comp
      (labelledGeneratorMatchingEquiv α x).toNonUnitalStarRingHom=
    (labelledGeneratorMatchingEquiv β x).toNonUnitalStarRingHom.comp
      (labelledGeneratorCoefficientMap α β x f hf) := by
  apply NonUnitalStarRingHom.ext
  intro k
  change matchingUnitalCoefficientHom α β x f hf (labelledGeneratorMatchingEquiv α x k)=
    labelledGeneratorMatchingEquiv β x ((labelledGeneratorMatchingEquiv β x).symm
      (matchingUnitalCoefficientHom α β x f hf (labelledGeneratorMatchingEquiv α x k)))
  rw [StarRingEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
theorem labelledTransportLEquiv_natural (n : ℤ)
    (a : (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n) :
    projectiveRingLMap (matchingUnitalCoefficientHom α β x f hf).toRingHom
      (map_star (matchingUnitalCoefficientHom α β x f hf)) n (labelledTransportLEquiv α x n a)=
    labelledTransportLEquiv β x n (labelledCoefficientLMap α β x f hf n a) := by
  let E := labelledGeneratorMatchingEquiv α x
  let F := labelledGeneratorMatchingEquiv β x
  let m := matchingUnitalCoefficientHom α β x f hf
  let b := finiteCategoryProjectiveLEquiv (labelledTransportAdjoint α x) n a
  let h := labelledGeneratorCoefficientMap α β x f hf
  change projectiveRingLMap m.toRingHom (map_star m) n (projectiveRingLStarEquiv E n b)=
    projectiveRingLStarEquiv F n (finiteCategoryProjectiveLEquiv (labelledTransportAdjoint β x) n
      (labelledCoefficientLMap α β x f hf n a))
  rw [← labelledGeneratorCoefficientMap_natural α β x f hf n a]
  change projectiveRingLMap m.toRingHom (map_star m) n (projectiveRingLStarEquiv E n b)=
    projectiveRingLStarEquiv F n (ringLMap h n b)
  rw [← ringLMap_of_unital m.toRingHom (map_star m)]
  exact ringLMap_conjugation E F (NonUnitalStarRingHom.ofClass m) h
    (labelledGeneratorMatching_comp α β x f hf) n b

def labelledTransportRationalLEquiv (n : ℤ) :
    (ℚ ⊗[ℤ] (labelledTransportAdjoint α x).matrixAdjointData.ProjectiveSymmetricL n) ≃ₗ[ℤ]
      rationalProjectiveRingL (matchingUnitalAlgebra α x) n :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (labelledTransportLEquiv α x n).toIntLinearEquiv

end Novikov
