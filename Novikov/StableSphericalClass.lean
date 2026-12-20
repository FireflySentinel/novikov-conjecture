module

public import Novikov.ProjectiveStableHurewicz
public import Novikov.ProjectiveVertexComparison
public import Novikov.ProjectiveCobordismGroups
public import Novikov.ProjectiveAdFunctor
public import NovikovDefinitions.OrbitProjectiveSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial

namespace Novikov

open AdditiveAdjoint

variable {C : Type} [Category.{0} C] [Preadditive C]

theorem canonicalStableGenerator_spherical (d : AdditiveAdjoint C)
    (H : ProjectiveHomUniqueHalf (C := Mat_ C)) (J : d.matrixAdjointData.ProjectiveImaginary)
    (m : ℕ) (k j : ℤ) (h : (m : ℤ) - k = -j)
    (A : d.matrixAdjointData.ProjectiveAd k ⦋m⦌ₛ)
    (hA : projectiveSphericalSimplexAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
      (canonicalZeroProjectiveChain_isZero C) k m A)
    (P : d.matrixAdjointData.SymmetricPoincareComplex (-j))
    (hX : A.val.chain.obj (projectiveAdTop ⦋m⦌ₛ) = P.chain)
    (hp : HEq (A.val.pairing (projectiveAdTop ⦋m⦌ₛ))
      (quasiOfSymmetric d.matrixAdjointData P.structureData)) :
    let Q := canonicalProjectiveStableData d
    let S := Q.stableVertexShortComplex j
    ∃ hc : S.g (Q.stableGenerator k m (-j) h A) = 0,
      (Q.stableVertexDegreeHomologyIso j).inv
          (ShortComplex.cycleClass S (Q.stableGenerator k m (-j) h A) hc) =
        Q.stableVertexHurewicz j (projectiveAdOfVertexComplex d.matrixAdjointData j P) := by
  intro Q S
  obtain ⟨B, hB, hBX, hBp⟩ := projectiveSphericalSimplexAt_stable_vertex d.matrixAdjointData
    (canonicalZeroProjectiveChain C) (canonicalZeroProjectiveChain_isZero C) m k j h A hA
  have hZ (E : (properSimplexFaces ⦋0⦌ₛ).FullSubcategory) : IsZero (B.val.chain.obj E.obj) :=
    False.elim ((Nat.not_lt_zero _) E.property)
  have hdeg : ((⦋0⦌ₛ.len : ℤ) - j) = -j := by
    change (0 : ℤ) - j = -j
    omega
  have hclass : projectiveAdVertexClass d.matrixAdjointData j B =
      projectiveAdVertexClass d.matrixAdjointData j
        (projectiveAdOfVertexComplex d.matrixAdjointData j P) := by
    rw [projectiveAdOfVertexComplex_class]
    apply symmetricLClass_of_same_pairing
    · exact (castPoincareComplex_chain d.matrixAdjointData hdeg
        (projectiveAdClosedComplex d.matrixAdjointData B hZ)).trans
          ((projectiveAdClosedComplex_chain d.matrixAdjointData B hZ).trans (hBX.trans hX))
    · exact (castPoincareComplex_pairing d.matrixAdjointData hdeg
        (projectiveAdClosedComplex d.matrixAdjointData B hZ)).trans
          ((projectiveAdClosedComplex_pairing d.matrixAdjointData B hZ).trans (hBp.trans hp))
  obtain ⟨E, h₀, h₁⟩ := projectiveAdPath_of_class_eq d.matrixAdjointData H J B
    (projectiveAdOfVertexComplex d.matrixAdjointData j P) hclass
  let a := Q.stableGenerator k m (-j) h A
  let b := Q.stableGenerator j 0 (-j) (zero_sub j) B
  have hab : a = b := hB
  have hb : S.g b = 0 := Q.stableGenerator_boundary_vertex j (-j) (zero_sub j) B
  have hc : S.g a = 0 := (congrArg (fun t : S.X₂ => S.g t) hab).trans hb
  refine ⟨hc, ?_⟩
  have hl : ShortComplex.cycleClass S b hb = ShortComplex.cycleClass S a hc :=
    (ShortComplex.cycleClass_eq_iff S b a hb hc).mpr
      ⟨0, (map_zero S.f.hom).trans (sub_eq_zero.mpr hab.symm).symm⟩
  exact (congrArg (fun t : S.homology => (Q.stableVertexDegreeHomologyIso j).inv t) hl).symm.trans
    (Q.stableVertexHurewicz_edge j E B _ (Subtype.ext h₀) (Subtype.ext h₁))

end Novikov
