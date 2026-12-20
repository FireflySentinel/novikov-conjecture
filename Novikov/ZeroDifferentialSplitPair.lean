module

public import Novikov.SemisimpleOddL

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber
open scoped Classical

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable [HasZeroObject (Karoubi C)] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (p : SymmetricPoincareComplex d 2)
variable {A B : ProjectiveChain (C := C)} {q : p.chain ⟶ A} {g : B ⟶ p.chain}
variable (S : DegreewiseSplit g q)
variable (hA : ∀ i j, A.d i j=0) (hB : ∀ i j, B.d i j=0)
variable (hT : gradedTranspose d p.chain 2 p.structureData.leading=p.structureData.leading)
variable (hI : pushPairing d q 2 p.structureData.leading=0)

def zeroDifferentialSplitRelativeTop : projectiveDualChain d 3 A ⟶ degreeShiftUp B where
  f i := orientationSign (3-i+1) • (projectiveAdjoint d (q.f (3-i)) ≫
    p.structureData.leading ⟨(3-i,i-1),by dsimp; omega⟩ ≫ S.retract (i-1))
  comm' i j _ := by
    change _ ≫ (-(B.d (i-1) (j-1))) =
      (orientationSign (3-i+1) • projectiveAdjoint d (A.d (3-j) (3-i))) ≫ _
    rw [hA,hB,neg_zero,projectiveAdjoint_zero,smul_zero,comp_zero,zero_comp]

def zeroDifferentialSplitRelativeStructure : RelativeSymmetricStructure d q 3 :=
  relativeSymmetricPairingStructure d p.structureData.leading p.structureData.leadingCycle hT 0
    (by rw [map_zero]; exact hI.symm) (map_zero _)

set_option backward.isDefEq.respectTransparency false in
theorem zeroDifferentialSplitRelative_factor :
    relativeStructureChainMap d (zeroDifferentialSplitRelativeStructure d p hT hI) =
      zeroDifferentialSplitRelativeTop d p S hA hB ≫ (coneSplitEpiKernelEquiv S).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  let a := 3-i
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  let e := coneSplitEpiKernelEquiv S
  let ψ := projectiveAdjoint d (q.f a) ≫ p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩
  have hi : ψ ≫ q.f j=0 := by
    have h := congrFun hI (⟨(a,j),by dsimp [a,j]; omega⟩ : GradingIndex 2)
    change projectiveAdjoint d (q.f a) ≫ p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ q.f j=0 at h
    exact (Category.assoc _ _ _).trans h
  have hψ : ψ ≫ S.retract j ≫ g.f j=ψ := by
    have he := congrArg (ψ ≫ ·) (S.split_identity j)
    rw [comp_add,Category.comp_id,←Category.assoc ψ (q.f j),hi,zero_comp,add_zero] at he
    simpa only [Category.assoc] using he
  have he : e.hom.f i = g.f j ≫ inlX q j i hij := by
    have hh := coneSplitEpiKernelEquiv_component S i j hij
    change e.hom.f i = eqToHom (rfl : B.X j=B.X j) ≫ g.f j ≫ inlX q j i hij at hh
    simpa only [eqToHom_refl,Category.id_comp] using hh
  change (zeroDifferentialSplitRelativeStructure d p hT hI).relativeComponent d i =
    (zeroDifferentialSplitRelativeTop d p S hA hB).f i ≫ e.hom.f i
  change (orientationSign (3-i+1) • ψ) ≫ inlX q j i hij +
    (0 : projectiveDualObj d (A.X a) ⟶ A.X i) ≫ inrX q i =
      (orientationSign (3-i+1) • (projectiveAdjoint d (q.f a) ≫
        p.structureData.leading ⟨(a,j),by dsimp [a,j]; omega⟩ ≫ S.retract j)) ≫ e.hom.f i
  rw [he,zero_comp,add_zero,zsmul_comp,zsmul_comp]
  simp only [Category.assoc]
  have heψ : ψ ≫ S.retract j ≫ g.f j ≫ inlX q j i hij=ψ ≫ inlX q j i hij := by
    simpa only [Category.assoc] using congrArg (fun u => u ≫ inlX q j i hij) hψ
  simpa only [ψ,Category.assoc] using congrArg (orientationSign (3-i+1) • ·) heψ.symm

set_option backward.isDefEq.respectTransparency false in
def zeroDifferentialSplitPoincarePair (hb : boundedProjectiveChain A)
    (ht : IsIso (zeroDifferentialSplitRelativeTop d p S hA hB)) : SymmetricPoincarePair d 3 := by
  let s := zeroDifferentialSplitRelativeStructure d p hT hI
  let t := zeroDifferentialSplitRelativeTop d p S hA hB
  letI : IsIso t := ht
  let e := (HomotopyEquiv.ofIso (asIso t)).trans (coneSplitEpiKernelEquiv S)
  have he : e.hom = relativeStructureChainMap d s := (zeroDifferentialSplitRelative_factor d p S hA hB hT hI).symm
  let e' := e.copy (Homotopy.ofEq he)
  exact {
    boundaryChain := p.chain
    chain := A
    boundaryBounded := p.bounded
    bounded := hb
    inclusion := q
    relativeStructure := s
    boundaryInverse := p.homotopyInverse
    boundaryFormInv := p.formInv
    boundaryInvForm := p.invForm
    relativeForm := e'.hom
    relativeFormula _ := rfl
    relativeInverse := e'.inv
    relativeFormInv := e'.homotopyHomInvId
    relativeInvForm := e'.homotopyInvHomId }

theorem zeroDifferentialSplitPoincarePair_boundary (hb : boundedProjectiveChain A)
    (ht : IsIso (zeroDifferentialSplitRelativeTop d p S hA hB)) (hh : ∀ j, p.structureData.higher j=0) :
    (zeroDifferentialSplitPoincarePair d p S hA hB hT hI hb ht).boundary d = p := by
  obtain ⟨X,hX,ψ,g,hl,hr⟩ := p
  obtain ⟨φ,γ,hc,h₁,hn⟩ := ψ
  have hγ : γ=fun _ => 0 := funext hh
  subst γ
  rfl

include hT hI in
theorem zeroDifferentialSplitLClass_zero (hb : boundedProjectiveChain A)
    (ht : IsIso (zeroDifferentialSplitRelativeTop d p S hA hB)) (hh : ∀ j, p.structureData.higher j=0) :
    symmetricLClass d p = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure
    (.boundary p ⟨zeroDifferentialSplitPoincarePair d p S hA hB hT hI hb ht,
      zeroDifferentialSplitPoincarePair_boundary d p S hA hB hT hI hb ht hh⟩))

end Novikov.AdditiveAdjoint
