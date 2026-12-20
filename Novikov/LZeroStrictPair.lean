module

public import Novikov.LZeroStrictComplex
public import Novikov.LBoundaryTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def strictRelativeNegativeStructure {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n)
    (hB : gradedTranspose d X (n-1) s.boundaryStructure.leading=s.boundaryStructure.leading)
    (hS : gradedTranspose d Y n s.leading=s.leading) : RelativeSymmetricStructure d f n :=
  relativeSymmetricPairingStructure d (-s.boundaryStructure.leading)
    (by rw [map_neg,s.boundaryStructure.leadingCycle,neg_zero])
    (by rw [map_neg,hB])
    (-s.leading) (by rw [map_neg,s.leadingBoundary,map_neg]) (by rw [map_neg,hS])

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem strictRelativeNegativeStructure_map {X Y : ProjectiveChain (C := C)} {f : X ⟶ Y} {n : ℤ}
    (s : RelativeSymmetricStructure d f n)
    (hB : gradedTranspose d X (n-1) s.boundaryStructure.leading=s.boundaryStructure.leading)
    (hS : gradedTranspose d Y n s.leading=s.leading) :
    relativeStructureChainMap d (strictRelativeNegativeStructure d s hB hS) = -relativeStructureChainMap d s := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := n-i
  have h : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let β := projectiveAdjoint d (f.f a)
  let ψ := s.boundaryStructure.leading ⟨(a,j),by dsimp [a,j]; omega⟩
  let ξ := s.leading ⟨(a,i),by dsimp [a]; omega⟩
  change (orientationSign (a+1) • (β ≫ (-ψ))) ≫ inlX f j i h + (-ξ) ≫ inrX f i =
    -((orientationSign (a+1) • (β≫ψ)) ≫ inlX f j i h + ξ ≫ inrX f i)
  rw [comp_neg,smul_neg,neg_comp,neg_comp,neg_add]

set_option backward.isDefEq.respectTransparency false in
def strictRelativeNegativePair {n : ℤ} (p : SymmetricPoincarePair d n)
    (hB : gradedTranspose d p.boundaryChain (n-1) p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hS : gradedTranspose d p.chain n p.relativeStructure.leading=p.relativeStructure.leading) :
    SymmetricPoincarePair d n := by
  let s := strictRelativeNegativeStructure d p.relativeStructure hB hS
  let q := strictNegativeComplex d (p.boundary d) hB
  have hp : relativeStructureChainMap d p.relativeStructure=p.relativeForm := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact (p.relativeFormula i).symm
  have hs : relativeStructureChainMap d s = -p.relativeForm := by
    rw [strictRelativeNegativeStructure_map,hp]
  exact {
    boundaryChain := p.boundaryChain
    chain := p.chain
    boundaryBounded := p.boundaryBounded
    bounded := p.bounded
    inclusion := p.inclusion
    relativeStructure := s
    boundaryInverse := q.homotopyInverse
    boundaryFormInv := q.formInv
    boundaryInvForm := q.invForm
    relativeForm := relativeStructureChainMap d s
    relativeFormula _ := rfl
    relativeInverse := -p.relativeInverse
    relativeFormInv := by rw [hs,CategoryTheory.Preadditive.neg_comp_neg]; exact p.relativeFormInv
    relativeInvForm := by rw [hs,CategoryTheory.Preadditive.neg_comp_neg]; exact p.relativeInvForm }

omit [HasZeroObject (Karoubi C)] in
theorem strictRelativeNegativePair_boundary {n : ℤ} (p : SymmetricPoincarePair d n)
    (hB : gradedTranspose d p.boundaryChain (n-1) p.relativeStructure.boundaryStructure.leading =
      p.relativeStructure.boundaryStructure.leading)
    (hS : gradedTranspose d p.chain n p.relativeStructure.leading=p.relativeStructure.leading) :
    (strictRelativeNegativePair d p hB hS).boundary d = strictNegativeComplex d (p.boundary d) hB := rfl

end Novikov.AdditiveAdjoint
