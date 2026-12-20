module

public import Novikov.ProjectiveAdEdgeComparison
public import Novikov.LBoundaryTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical ZeroObject

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

theorem structureHomotopic_symm {X : ProjectiveChain (C:=C)} {n : ℤ}
    {p q : SymmetricStructure d X n} (h : structureHomotopic d p q) :
    structureHomotopic d q p := by
  obtain ⟨η,ξ,h₀,h₁,h₂⟩ := h
  refine ⟨-η,fun j => -ξ j,?_,?_,?_⟩
  · intro t
    simp only [map_neg,Pi.neg_apply]
    rw [h₀]
    abel
  · intro t
    simp only [map_neg,Pi.neg_apply]
    rw [h₁]
    abel
  · intro s t
    simp only [map_neg,Pi.neg_apply,smul_neg]
    rw [h₂]
    abel

section RelativePair

variable [HasFiniteBiproducts C]

def relativeBoundaryTransportGeneral {n : ℤ}
    (p : SymmetricPoincarePair d n) (B : SymmetricPoincareComplex d (n-1))
    (e : HomotopyEquiv B.chain p.boundaryChain)
    (h : structureHomotopic d (pushSymmetricStructure d e.hom B.structureData)
      p.relativeStructure.boundaryStructure) : SymmetricPoincarePair d n := by
  have H := exists_relativeBoundaryReplace d p.relativeStructure (pushSymmetricStructure d e.hom B.structureData)
    (structureHomotopic_symm d h)
  let r := Classical.choose H
  have hr := (Classical.choose_spec H).1
  let s := relativeBoundaryChainPull d r e.hom B.structureData hr.symm
  let E := chainConeMapHomotopyEquiv e (HomotopyEquiv.refl p.chain)
    (Category.comp_id (e.hom ≫ p.inclusion))
  let F := relativeStructureChainMap d s
  have hF : F ≫ E.hom = relativeStructureChainMap d r := relativeBoundaryChainPull_chainMap d r _ _ hr.symm
  let G : HomotopyEquiv (projectiveDualChain d n p.chain) (HomologicalComplex.homotopyCofiber p.inclusion) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  let K := G.trans E.symm
  have hg : G.hom = relativeStructureChainMap d p.relativeStructure := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact p.relativeFormula i
  let HH := Classical.choice (Classical.choose_spec H).2
  have hG : Homotopy G.hom (relativeStructureChainMap d r) := (Homotopy.ofEq hg).trans HH.symm
  have hK : Homotopy K.hom F := by
    let h₁ := hG.compRight E.inv
    rw [← hF,Category.assoc] at h₁
    exact h₁.trans (E.homotopyHomInvId.compLeftId F)
  let K' := K.copy hK
  exact {
    boundaryChain := B.chain
    chain := p.chain
    boundaryBounded := B.bounded
    bounded := p.bounded
    inclusion := e.hom ≫ p.inclusion
    relativeStructure := s
    boundaryInverse := B.homotopyInverse
    boundaryFormInv := B.formInv
    boundaryInvForm := B.invForm
    relativeForm := K'.hom
    relativeFormula _ := rfl
    relativeInverse := K'.inv
    relativeFormInv := K'.homotopyHomInvId
    relativeInvForm := K'.homotopyInvHomId }

theorem relativeBoundaryTransportGeneral_boundary {n : ℤ}
    (p : SymmetricPoincarePair d n) (B : SymmetricPoincareComplex d (n-1))
    (e : HomotopyEquiv B.chain p.boundaryChain)
    (h : structureHomotopic d (pushSymmetricStructure d e.hom B.structureData)
      p.relativeStructure.boundaryStructure) :
    (relativeBoundaryTransportGeneral d p B e h).boundary d = B := rfl

theorem nullCobordant_of_equivalent {n : ℤ} (P Q : SymmetricPoincareComplex d (n-1))
    (h : P.equivalent d Q) (hn : nullCobordant d Q) : nullCobordant d P := by
  obtain ⟨B,rfl⟩ := hn
  obtain ⟨e,he⟩ := h
  exact ⟨relativeBoundaryTransportGeneral d B P e he,relativeBoundaryTransportGeneral_boundary d B P e he⟩

end RelativePair

end Novikov.AdditiveAdjoint
