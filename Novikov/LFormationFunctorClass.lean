module

public import Novikov.LFormationFunctor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint.SplitFormation

open ProjectiveLFunctor

universe u v w
variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  {F : Karoubi C ⥤ Karoubi D} [F.Additive] {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D}
  (H : DualityCompatibility F d d')

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
theorem map_class {P Q : Karoubi C} (x : SplitFormation d P Q) :
    ProjectiveLFunctor.projectiveSymmetricLMap H 1 x.lClass=(x.map H).lClass := by
  let p := x.complex
  let q := ProjectiveLFunctor.mapSymmetricPoincareComplex H p
  have hs : ∀ i, i≠0 → i≠1 → IsZero (q.chain.X i) := by
    intro i h₀ h₁
    have h : IsZero (p.chain.X i) := formationChain_isZero x.differential h₀ h₁
    rw [IsZero.iff_id_eq_zero] at h ⊢
    change 𝟙 (F.obj (p.chain.X i))=0
    rw [← F.map_id,h,F.map_zero]
  have ht : gradedTranspose d' q.chain 1 q.structureData.leading=q.structureData.leading := by
    change gradedTranspose d' ((ProjectiveLFunctor.projectiveChainMapFunctor F).obj p.chain) 1
      (ProjectiveLFunctor.mapGradedPairing H p.chain 1 p.structureData.leading)=_
    have h : gradedTranspose d p.chain 1 p.structureData.leading=p.structureData.leading :=
      formationPairing_symmetric d x.differential x.pairing
    rw [← ProjectiveLFunctor.mapGradedPairing_transpose,h]
    rfl
  have hz : ∀ k, q.structureData.higher k=0 := by
    intro k
    change ProjectiveLFunctor.mapGradedPairing H _ _ 0=0
    exact map_zero _
  obtain ⟨s,k,hs',hk,hi,hsk,hEq⟩ := degreeOnePoincare_equivalent_formation d' q hs ht hz
  let y : SplitFormation d' (F.obj P) (F.obj Q) :=
    ⟨q.chain.d 1 0,(q.structureData.chainMap d').f 0,s,k,hs',hk,hi,hsk⟩
  have hf : y.differential=(x.map H).differential := by
    change F.map ((formationChain x.differential).d 1 0)=F.map x.differential
    rw [formationChain_d]
  have hb : y.pairing=(x.map H).pairing := by
    change ProjectiveLFunctor.mapProjectivePairing H (formationPairing d x.differential x.pairing ⟨(1,0),rfl⟩)=
      ProjectiveLFunctor.mapProjectivePairing H x.pairing
    rw [formationPairing_one_zero]
  change ProjectiveLFunctor.projectiveSymmetricLMap H 1 (symmetricLClass d p)=_
  rw [ProjectiveLFunctor.projectiveSymmetricLMap_class]
  exact (symmetricLClass_equivalent d' q y.complex hEq).trans (class_congr y (x.map H) hf hb)

end Novikov.AdditiveAdjoint.SplitFormation
