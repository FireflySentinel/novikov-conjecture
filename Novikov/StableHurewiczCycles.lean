module

public import Novikov.StableHurewiczBottom
public import Novikov.StableRationalHurewicz

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents HomologicalComplex
open scoped Classical Simplicial TensorProduct nonZeroDivisors

namespace Novikov

open AdditiveAdjoint

variable {C : Type} [Category.{0} C] [Preadditive C] (d : AdditiveAdjoint C)

theorem stageBottomClass_vertex (j : ℤ) (A : stageAd d j 0) :
    HEq (stageBottomClass d j 0 A) (projectiveAdVertexClass d.matrixAdjointData j A) := by
  have h : adVanishingBelow d 0 A := fun T _ ht => (Nat.not_lt_zero T.len ht).elim
  have hdeg : ((0:ℕ):ℤ)-j = -j := zero_sub j
  rw [stageBottomClass_of_vanishing d A h]
  exact (cast_heq (congrArg d.matrixAdjointData.ProjectiveSymmetricL hdeg) _).symm.trans
    (heq_of_eq (castProjectiveSymmetricL_class d.matrixAdjointData hdeg _))

theorem stageBottomClass_cone (m : ℕ) (k : ℤ) (B : stageAd d k m) (hB : adVanishingBelow d m B) :
    HEq (stageBottomClass d (k+1) (m+1) (coneProjectiveAdAt d.matrixAdjointData
      (canonicalZeroProjectiveChain C) (canonicalZeroProjectiveChain_isZero C) B))
      (stageBottomClass d k m B) := by
  rw [stageBottomClass_of_vanishing d _ (adVanishingBelow_cone d m B hB),
    stageBottomClass_of_vanishing d B hB]
  have hdeg : ((m+1:ℕ):ℤ)-(k+1) = (m:ℤ)-k := by omega
  apply symmetricLClass_heq_of_heq d.matrixAdjointData hdeg
  · rw [projectiveAdClosedComplex_chain d.matrixAdjointData]
    refine Eq.trans ?_ (projectiveAdClosedComplex_chain d.matrixAdjointData B _).symm
    exact coneAdChainAtTop_eq d.matrixAdjointData (canonicalZeroProjectiveChain C)
      (canonicalZeroProjectiveChain_isZero C) B.val
  · exact (projectiveAdClosedComplex_pairing d.matrixAdjointData _ _).trans
      ((coneAdDataAt_topPairing_heq d.matrixAdjointData (canonicalZeroProjectiveChain C)
        (canonicalZeroProjectiveChain_isZero C) B.val).trans
        (projectiveAdClosedComplex_pairing d.matrixAdjointData B _).symm)

theorem stageSphere_exists (m : ℕ) (k j : ℤ) (h : (m:ℤ)-k = -j) (A : stageAd d j 0) :
    let P := canonicalProjectiveStableData d
    ∃ B : stageAd d k m, adVanishingBelow d m B ∧
      HEq (stageBottomClass d k m B) (projectiveAdVertexClass d.matrixAdjointData j A) ∧
      stageRealization d k m (-j) h (stageAtom d k m B) =
        P.stableGenerator j 0 (-j) (zero_sub j) A := by
  intro P
  induction m generalizing k with
  | zero =>
    have he : k=j := by omega
    subst k
    exact ⟨A, fun T _ ht => (Nat.not_lt_zero T.len ht).elim, stageBottomClass_vertex d j A,
      stageRealization_atom d j 0 (-j) h A⟩
  | succ m ih =>
    obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
    obtain ⟨B,hB,hc,he⟩ := ih l (by omega)
    let D := coneProjectiveAdAt d.matrixAdjointData (canonicalZeroProjectiveChain C)
      (canonicalZeroProjectiveChain_isZero C) B
    refine ⟨D,adVanishingBelow_cone d m B hB,(stageBottomClass_cone d m l B hB).trans hc,?_⟩
    rw [stageRealization_atom] at he ⊢
    exact (P.stableGenerator_suspension l m (-j) (by omega) B D rfl).trans he

theorem stableVertex_boundary_stage (j k₀ : ℤ) (A : stageAd d j 0)
    (ha : (canonicalProjectiveStableData d).stableVertexHurewicz j A = 0) :
    ∃ k ≥ k₀, ∃ (n r : ℕ) (h : (n:ℤ)-k = -j), n+3 < 2*r ∧
      ∃ (B : stageAd d k n), adVanishingBelow d n B ∧
        HEq (stageBottomClass d k n B) (projectiveAdVertexClass d.matrixAdjointData j A) ∧
        stageRealization d k n (-j) h (stageAtom d k n B) =
          (canonicalProjectiveStableData d).stableGenerator j 0 (-j) (zero_sub j) A ∧
        ∃ y ∈ stageSkeletonChains d k (n+1) r, stageBoundary d k n y = stageAtom d k n B := by
  let P := canonicalProjectiveStableData d
  let S := P.stableVertexShortComplex j
  let a := P.stableGenerator j 0 (-j) (zero_sub j) A
  have hcycle : S.g a=0 := P.stableGenerator_boundary_vertex j (-j) (zero_sub j) A
  have he : ShortComplex.cycleClass S a hcycle=0 := by
    apply (ConcreteCategory.bijective_of_isIso (P.stableVertexDegreeHomologyIso j).inv).injective
    exact ha.trans (map_zero (P.stableVertexDegreeHomologyIso j).inv.hom).symm
  obtain ⟨x,hx⟩ := (ShortComplex.cycleClass_zero_iff S a hcycle).mp he
  obtain ⟨k,hk,r,hr,hs⟩ := canonicalStableChain_exists_stage d (1-j) (max k₀ j) x
  let n := (k-j).toNat
  have hn : (n:ℤ)-k= -j := by unfold n; omega
  have hn' : ((n+1:ℕ):ℤ)-k=1-j := by omega
  obtain ⟨y,hy,ey⟩ := stageRealization_lift d k (n+1) r (1-j) hn' x hs
  obtain ⟨B,hB,hc,eB⟩ := stageSphere_exists d n k j hn A
  refine ⟨k, le_trans (le_max_left _ _) hk,n,r,hn,by omega,B,hB,hc,eB,y,hy,?_⟩
  have hy' := stageSkeletonChains_le d k (n+1) r hy
  apply stageRealization_injective d k n (-j) hn (stageBoundary_mem d k n y hy')
    (Submodule.subset_span ⟨B,rfl⟩)
  rw [stageRealization_boundary d k n (1-j) (-j) hn' hn y hy',ey,eB]
  exact hx

end Novikov
