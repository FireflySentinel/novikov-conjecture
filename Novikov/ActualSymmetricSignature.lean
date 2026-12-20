module

public import Novikov.MatrixCoverCapSection
public import Novikov.ReverseChainLift

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Representation HomologicalComplex Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

universe u v w

section Zero

variable {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    {G : Type u} [Group G] {S T : SSet.{u}} (A : SimplicialGroupAction G S)
    (d : AdditiveAdjoint C) {X : ProjectiveChain (C:=C)} (L : EquivariantProjectiveChainMap A d X)
    {f : S ⟶ T} (P : FreeSimplicialOrbit A f)

theorem zeroDiagonal_transpose (hu : pairingTranspose d L.unitPairing=L.unitPairing)
    (z : freeSimplicialChain T 0) :
    gradedTranspose d X 0 (projectiveDiagonal A d L P 0 z)=projectiveDiagonal A d L P 0 z := by
  funext t
  obtain ⟨⟨i,j⟩,ht⟩ := t
  change i+j=0 at ht
  change orientationSign (i*j) • pairingTranspose d (projectiveDiagonalComponent A d L P 0 z
    ⟨(j,i),by omega⟩)=projectiveDiagonalComponent A d L P 0 z ⟨(i,j),ht⟩
  by_cases hi : i < 0
  · rw [projectiveDiagonalComponent_neg_right A d L P _ _ _ hi,pairingTranspose_zero,
      projectiveDiagonalComponent_neg_left A d L P _ _ _ hi,smul_zero]
  by_cases hj : j < 0
  · rw [projectiveDiagonalComponent_neg_left A d L P _ _ _ hj,pairingTranspose_zero,
      projectiveDiagonalComponent_neg_right A d L P _ _ _ hj,smul_zero]
  have hi' : i=0 := by omega
  have hj' : j=0 := by omega
  subst i j
  have hp := fun z : freeSimplicialChain T 0 => projectiveDiagonalComponent_nat A d L P 0 0 0 rfl z
  rw [show orientationSign (0*0)=1 by norm_num [orientationSign],one_smul]
  change pairingTranspose d (projectiveDiagonalComponent A d L P 0 z ⟨((0:ℕ),(0:ℕ)),by norm_num⟩)=_
  rw [hp z]
  change pairingTranspose d (diagonalOrbitToPairing A d L 0 0
    (orbitAlexanderWhitneyComponent P 0 0 0 rfl z)) =
      diagonalOrbitToPairing A d L 0 0 (orbitAlexanderWhitneyComponent P 0 0 0 rfl z)
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,pairingTranspose_zero]
  | add a b ha hb => rw [map_add,map_add,pairingTranspose_add,ha,hb]
  | single a r =>
    rw [orbitAlexanderWhitneyComponent,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
      diagonalOrbitToPairing_single,pairingTranspose_rat]
    let v := orbitSection P 0 a
    let b := (alexanderWhitneyPair S 0 0 0 rfl v)
    have hb : b.swap=b := rfl
    change r • pairingTranspose d (vertexPairing A d L 0 0 b)=r • vertexPairing A d L 0 0 b
    rw [vertexPairing_swap A d L hu,hb]

end Zero

variable {G : Type} [Group G] {n : ℕ} {M : ClosedOrientedManifold n}
    {f : M.space ⟶ classifyingSpace G} (P : MatrixCoverModel M f)

abbrev actualCoverSymmetricStructure : SymmetricStructure (coverAdjoint G) (matrixCoverModelExtended P) n :=
  symmetricStructureOfDiagonal (coverAdjoint G) coverUniqueHalf (coverMatrixDiagonal P) (coverMatrixDiagonal_cycle P)

theorem actualCoverSymmetricStructure_transpose :
    gradedTranspose (coverAdjoint G) (matrixCoverModelExtended P) n
      (actualCoverSymmetricStructure P).leading=(actualCoverSymmetricStructure P).leading :=
  averageGradedPairing_transpose (coverAdjoint G) coverUniqueHalf _ _ _

def actualCoverRawSym_homotopy :
    Homotopy (coverMatrixRawCap P) ((actualCoverSymmetricStructure P).chainMap (coverAdjoint G)) := by
  let A := classifyingCoverSingularAction f
  let d := coverAdjoint G
  let L := matrixCoverEquivariantPath P
  let T := classifyingCoverSingularFreeOrbit f
  let X := matrixCoverModelExtended P
  cases n with
  | zero =>
    have h := zeroDiagonal_transpose A d L T (coverMatrixUnitPairing_transpose G) M.fundamentalFreeCycle
    have he : averageGradedPairing d coverUniqueHalf X 0 (coverMatrixDiagonal P)=coverMatrixDiagonal P := by
      rw [averageGradedPairing_apply]
      change halfPairing d coverUniqueHalf X 0 (coverMatrixDiagonal P+gradedTranspose d X 0 (coverMatrixDiagonal P))=_
      rw [show gradedTranspose d X 0 (coverMatrixDiagonal P)=_ from h]
      apply (gradedPairingUniqueHalf d coverUniqueHalf X 0).injective
      exact halfPairing_double d coverUniqueHalf X 0 (coverMatrixDiagonal P+coverMatrixDiagonal P)
    apply Homotopy.ofEq
    apply HomologicalComplex.Hom.ext
    funext i
    exact congrFun he.symm _
  | succ k =>
    let B := orbitFamilyPairing A d L (k+2) (orbitAWExchangeHomotopy T (k+1) M.fundamentalFreeCycle)
    have hb : ∀ t : GradingIndex ((k+1:ℕ):ℤ), pairingBoundary d X (↑(k+1)+1) B
      ⟨t.val,by have _ht:=t.property; omega⟩ =
      coverMatrixDiagonal P t - gradedTranspose d X (k+1:ℕ) (coverMatrixDiagonal P) t :=
      projectiveAWExchange_boundary A d L T (coverMatrixUnitPairing_transpose G)
        (classifyingCoverSingularAction_full f) k M.fundamentalFreeCycle (M.fundamentalFreeCycle_cycle k rfl)
    exact symmetricPairing_homotopy_of_exchange d coverUniqueHalf (k+1:ℕ)
      (coverMatrixDiagonal P) (coverMatrixDiagonal_cycle P) B hb

def actualCoverCapInverse : matrixCoverModelExtended P ⟶
    projectiveDualChain (coverAdjoint G) n (matrixCoverModelExtended P) :=
  mapReverseSectionLift (matrixCoverRepFunctor (G:=G)) n (coverRealizedCapSection P)

def actualCoverCapRightInverse :
    Homotopy (actualCoverCapInverse P ≫ (actualCoverSymmetricStructure P).chainMap (coverAdjoint G)) (𝟙 _) := by
  have h := mapReverseSectionLift_homotopy (matrixCoverRepFunctor (G:=G)) n
    (coverMatrixRawCap P) (coverRealizedCapSection P) (coverRealizedCapSection_homotopy P)
  exact ((actualCoverRawSym_homotopy P).compLeft (actualCoverCapInverse P)).symm.trans h

def actualCoverSymmetricPoincare : SymmetricPoincareComplex (coverAdjoint G) n where
  chain := matrixCoverModelExtended P
  bounded := ⟨0,n,matrixCoverModelExtended_bounded P⟩
  structureData := actualCoverSymmetricStructure P
  homotopyInverse := actualCoverCapInverse P
  formInv := (symmetricPairing_section_inverse (coverAdjoint G)
    (actualCoverSymmetricStructure P).leading (actualCoverSymmetricStructure P).leadingCycle
    (actualCoverSymmetricStructure_transpose P) (actualCoverCapInverse P) (actualCoverCapRightInverse P)).some
  invForm := actualCoverCapRightInverse P

def actualSymmetricSignatureOfModel : ProjectiveSymmetricL (coverAdjoint G) n :=
  symmetricLClass (coverAdjoint G) (actualCoverSymmetricPoincare P)

def actualSymmetricSignature (M : ClosedOrientedManifold n) (f : M.space ⟶ classifyingSpace G) :
    ProjectiveSymmetricL (coverAdjoint G) n :=
  actualSymmetricSignatureOfModel (matrixCoverModel_exists M f).some

end Novikov
