module

public import Novikov.LFormationSwapNondegenerate
public import Novikov.SurgeryOddCylinder
public import Novikov.SurgeryOddLefschetzEquivalence

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def formationSwapPoincarePair {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (s : Q ⟶ (projectiveDualObj d P ⊞ P)) (k : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q)
    (hs : s≫formationProjection d f b=𝟙 _) (hk : formationInclusion d f b≫k=𝟙 _)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hsk : formationProjection d f b≫s+k≫formationInclusion d f b=𝟙 _)
    (hi' : formationInclusion d b (formationSwappedPairing d f)≫
      formationProjection d b (formationSwappedPairing d f)=0) :
    SymmetricPoincarePair d 2 := by
  let B := formationSwapBoundary d f b
  let Y := formationSwapMiddle d f b
  let g := formationSwapBoundaryMap d f b
  let S := formationSwapRelativeStructure d f b hi hi'
  let H := formationSwapRowSplit d f b s k hs hk hi hsk
  let s₀ := H.choose
  let k₀ := H.choose_spec.choose
  have h := H.choose_spec.choose_spec
  let α := formationSwapRelativeEquivalence d f b hi hi' s₀ k₀ h.1 h.2.1 h.2.2.1 h.2.2.2
  have hS : gradedTranspose d B 1 S.boundaryStructure.leading=S.boundaryStructure.leading :=
    formationSwapBoundaryPairing_symm d f b
  have hT : gradedTranspose d Y 2 S.leading=S.leading := formationSwapRelativePairing_symm d f b
  let e := oddRelativeLefschetzBoundaryEquiv d S hS hT α rfl
  exact {
    boundaryChain := B
    chain := Y
    boundaryBounded := ⟨0,1,fun i hi => formationSwapBoundary_support d f b i (by omega) (by omega)⟩
    bounded := ⟨0,1,fun i hi => formationSwapMiddle_support d f b i (by omega) (by omega)⟩
    inclusion := g
    relativeStructure := S
    boundaryInverse := e.inv
    boundaryFormInv := e.homotopyHomInvId
    boundaryInvForm := e.homotopyInvHomId
    relativeForm := α.hom
    relativeFormula _ := rfl
    relativeInverse := α.inv
    relativeFormInv := α.homotopyHomInvId
    relativeInvForm := α.homotopyInvHomId }

set_option backward.isDefEq.respectTransparency false in
theorem formation_swap_class {P Q : Karoubi C} (f : P ⟶ Q) (b : projectiveDualObj d P ⟶ Q)
    (s : Q ⟶ (projectiveDualObj d P ⊞ P)) (k : (projectiveDualObj d P ⊞ P) ⟶ projectiveDualObj d Q)
    (hs : s≫formationProjection d f b=𝟙 _) (hk : formationInclusion d f b≫k=𝟙 _)
    (hi : formationInclusion d f b≫formationProjection d f b=0)
    (hsk : formationProjection d f b≫s+k≫formationInclusion d f b=𝟙 _)
    (s' : Q ⟶ (projectiveDualObj d (projectiveDualObj d P) ⊞ projectiveDualObj d P))
    (k' : (projectiveDualObj d (projectiveDualObj d P) ⊞ projectiveDualObj d P) ⟶ projectiveDualObj d Q)
    (hs' : s'≫formationProjection d b (formationSwappedPairing d f)=𝟙 _)
    (hk' : formationInclusion d b (formationSwappedPairing d f)≫k'=𝟙 _)
    (hi' : formationInclusion d b (formationSwappedPairing d f)≫formationProjection d b (formationSwappedPairing d f)=0)
    (hsk' : formationProjection d b (formationSwappedPairing d f)≫s'+k'≫
      formationInclusion d b (formationSwappedPairing d f)=𝟙 _) :
    symmetricLClass d (formationPoincareComplex d f b s k hs hk hi hsk) =
      symmetricLClass d (formationPoincareComplex d b (formationSwappedPairing d f) s' k' hs' hk' hi' hsk') := by
  let p := formationPoincareComplex d f b s k hs hk hi hsk
  let q := formationPoincareComplex d b (formationSwappedPairing d f) s' k' hs' hk' hi' hsk'
  have ht : gradedTranspose d q.chain 1 q.structureData.leading = q.structureData.leading :=
    formationPairing_symmetric d b (formationSwappedPairing d f)
  let r := strictNegativeComplex d q ht
  let c := formationSwapPoincarePair d f b s k hs hk hi hsk hi'
  have hc : c.relativeStructure.boundaryStructure = orthogonalSymmetricStructure d p.structureData r.structureData := by
    apply symmetricStructure_eq_of_components d
    · change formationSwapBoundaryPairing d f b =
        pushPairing d (binaryChainInl (formationChain f) (formationChain b)) 1 (formationPairing d f b) +
        pushPairing d (binaryChainInr (formationChain f) (formationChain b)) 1 (-formationPairing d b (formationSwappedPairing d f))
      unfold formationSwapBoundaryPairing
      rw [map_neg,sub_eq_add_neg]
    · intro j
      exact (orthogonalSymmetricStructure_higher d _ _ (fun _ => rfl) (fun _ => rfl) j).symm
  have hsum := orthogonalSymmetricStructure_orthogonalSum d p r (c.boundary d) ⟨rfl,hc⟩
  have hzero := symmetricLClass_oddPoincarePair_zero d c
  rw [symmetricLClass_sum d _ _ _ hsum,strictOddNegativeComplex_class d q ht (fun _ => rfl),
    ← sub_eq_add_neg] at hzero
  exact sub_eq_zero.mp hzero

end Novikov.AdditiveAdjoint
