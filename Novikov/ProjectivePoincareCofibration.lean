module

public import Novikov.ProjectiveAdHornFilling

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (d : AdditiveAdjoint C)

theorem symmetricPoincarePair_nondegenerate {n : ℤ} (P : SymmetricPoincarePair d n) :
    relativeSymmetricNondegenerate d P.relativeStructure := by
  refine ⟨⟨⟨P.relativeStructure.boundaryStructure.chainMap d,P.boundaryInverse,P.boundaryFormInv,P.boundaryInvForm⟩,rfl⟩,
    ⟨⟨P.relativeForm,P.relativeInverse,P.relativeFormInv,P.relativeInvForm⟩,P.relativeFormula⟩⟩

theorem symmetricPoincarePair_cofibration {n : ℤ} (P : SymmetricPoincarePair d n) :
    ∃ Q : SymmetricPoincarePair d n, Q.boundary d=P.boundary d ∧
      (∀ i, IsSplitMono (Q.inclusion.f i)) ∧
      ∃ e : HomotopyEquiv Q.chain P.chain,
        HEq (Q.inclusion ≫ e.hom) P.inclusion ∧
        quasiSymmetricPush d e.hom n (quasiOfRelative d Q.relativeStructure)=quasiOfRelative d P.relativeStructure := by
  obtain ⟨q,hb,hq,hn⟩ := hornCylinder_relative_lift d P.inclusion P.relativeStructure
  obtain ⟨r,hr⟩ := (hn (symmetricPoincarePair_nondegenerate d P)).2
  let Q : SymmetricPoincarePair d n :=
    { boundaryChain := P.boundaryChain
      chain := hornCylinder P.inclusion
      boundaryBounded := P.boundaryBounded
      bounded := hornCylinder_bounded P.inclusion P.boundaryBounded P.bounded
      inclusion := hornCylinderInclusion P.inclusion
      relativeStructure := q
      boundaryInverse := P.boundaryInverse
      boundaryFormInv := cast (congrArg (fun s : SymmetricStructure d P.boundaryChain (n-1) =>
        Homotopy (s.chainMap d ≫ P.boundaryInverse) (𝟙 _)) hb.symm) P.boundaryFormInv
      boundaryInvForm := cast (congrArg (fun s : SymmetricStructure d P.boundaryChain (n-1) =>
        Homotopy (P.boundaryInverse ≫ s.chainMap d) (𝟙 _)) hb.symm) P.boundaryInvForm
      relativeForm := r.hom
      relativeFormula := hr
      relativeInverse := r.inv
      relativeFormInv := r.homotopyHomInvId
      relativeInvForm := r.homotopyInvHomId }
  refine ⟨Q,?_,hornCylinderInclusion_split P.inclusion,⟨hornCylinderEquivalence P.inclusion,?_,hq⟩⟩
  · have h (s : SymmetricStructure d P.boundaryChain (n-1))
        (hst : s=P.relativeStructure.boundaryStructure) :
        (⟨P.boundaryChain,P.boundaryBounded,s,P.boundaryInverse,
          cast (congrArg (fun s : SymmetricStructure d P.boundaryChain (n-1) =>
            Homotopy (s.chainMap d ≫ P.boundaryInverse) (𝟙 _)) hst.symm) P.boundaryFormInv,
          cast (congrArg (fun s : SymmetricStructure d P.boundaryChain (n-1) =>
            Homotopy (P.boundaryInverse ≫ s.chainMap d) (𝟙 _)) hst.symm) P.boundaryInvForm⟩ :
          SymmetricPoincareComplex d (n-1)) = P.boundary d := by
      subst s
      rfl
    exact h q.boundaryStructure hb
  · exact heq_of_eq (hornCylinderInclusion_projection P.inclusion)

theorem symmetricPoincarePair_splitMono {n : ℤ} (P : SymmetricPoincarePair d n) :
    ∃ Q : SymmetricPoincarePair d n, Q.boundary d=P.boundary d ∧ ∀ i, IsSplitMono (Q.inclusion.f i) := by
  obtain ⟨Q,hb,hs,-⟩ := symmetricPoincarePair_cofibration d P
  exact ⟨Q,hb,hs⟩

end Novikov.AdditiveAdjoint
