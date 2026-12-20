module

public import Novikov.ProjectiveFullPairLift
public import Novikov.FiniteProjectiveSupport
public import Novikov.LBoundaryTransport
public import Novikov.SurgeryRelativePush
public import Novikov.ProjectiveLPeriodicity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false in
def pullPoincarePairBoundary {n : ℤ} (p : SymmetricPoincarePair d n) (B : SymmetricPoincareComplex d (n-1))
    (e : HomotopyEquiv B.chain p.boundaryChain)
    (h : pushSymmetricStructure d e.hom B.structureData=p.relativeStructure.boundaryStructure) : SymmetricPoincarePair d n := by
  let s := relativeBoundaryChainPull d p.relativeStructure e.hom B.structureData h
  let E := chainConeMapHomotopyEquiv e (HomotopyEquiv.refl p.chain) (Category.comp_id (e.hom≫p.inclusion))
  let G : HomotopyEquiv (projectiveDualChain d n p.chain) (HomologicalComplex.homotopyCofiber p.inclusion) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  let K := G.trans E.symm
  have hv : p.relativeForm=relativeStructureChainMap d p.relativeStructure := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact p.relativeFormula i
  have hg : relativeStructureChainMap d s≫E.hom=p.relativeForm := by
    rw [hv]
    exact relativeBoundaryChainPull_chainMap d p.relativeStructure _ _ h
  have hK : Homotopy K.hom (relativeStructureChainMap d s) := by
    change Homotopy (p.relativeForm≫E.inv) (relativeStructureChainMap d s)
    rw [← hg,Category.assoc]
    exact E.homotopyHomInvId.compLeftId _
  let E' := K.copy hK
  exact {
    boundaryChain := B.chain
    chain := p.chain
    boundaryBounded := B.bounded
    bounded := p.bounded
    inclusion := e.hom≫p.inclusion
    relativeStructure := s
    boundaryInverse := B.homotopyInverse
    boundaryFormInv := B.formInv
    boundaryInvForm := B.invForm
    relativeForm := E'.hom
    relativeFormula _ := rfl
    relativeInverse := E'.inv
    relativeFormInv := E'.homotopyHomInvId
    relativeInvForm := E'.homotopyInvHomId }

theorem pullPoincarePairBoundary_boundary {n : ℤ} (p : SymmetricPoincarePair d n) (B : SymmetricPoincareComplex d (n-1))
    (e : HomotopyEquiv B.chain p.boundaryChain)
    (h : pushSymmetricStructure d e.hom B.structureData=p.relativeStructure.boundaryStructure) :
    (pullPoincarePairBoundary d p B e h).boundary d=B := rfl

theorem symmetricLClass_boundary {n : ℤ} (p : SymmetricPoincarePair d n) : symmetricLClass d (p.boundary d)=0 := by
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply AddSubgroup.subset_closure
  apply SymmetricLRelation.boundary
  let h : n=n-1+1 := by omega
  refine ⟨cast (congrArg (SymmetricPoincarePair d) h) p,?_⟩
  exact cast_symmetricPair_boundary d p h

omit [HasFiniteBiproducts C] in
theorem castRelative_boundary {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y} (h : f=g) {n : ℤ}
    (s : RelativeSymmetricStructure d f n) : (h ▸ s : RelativeSymmetricStructure d g n).boundaryStructure=s.boundaryStructure := by
  cases h
  rfl

theorem castRelative_homotopyEquiv_hom {X Y : ProjectiveChain (C:=C)} {f g : X ⟶ Y} (h : f=g) {n : ℤ}
    (s : RelativeSymmetricStructure d f n)
    (e : HomotopyEquiv (projectiveDualChain d n Y) (HomologicalComplex.homotopyCofiber f))
    (he : e.hom=relativeStructureChainMap d s) :
    (h ▸ e : HomotopyEquiv (projectiveDualChain d n Y) (HomologicalComplex.homotopyCofiber g)).hom=
      relativeStructureChainMap d (h ▸ s) := by
  cases h
  exact he

end Novikov.AdditiveAdjoint

namespace Novikov.ProjectiveLFunctor

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]
variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable {F : Karoubi C ⥤ Karoubi D} [F.Additive] [F.Full] [F.Faithful]
variable {d : AdditiveAdjoint C} {d' : AdditiveAdjoint D} (H : DualityCompatibility F d d')

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
theorem mapSymmetricStructure_injective_aux {X : ProjectiveChain (C:=C)} {n : ℤ} :
    Function.Injective (mapSymmetricStructure H (X:=X) (n:=n)) := by
  intro p q h
  apply symmetricStructure_eq
  · exact (mapGradedPairingEquiv H X n).injective (congrArg SymmetricStructure.leading h)
  · funext j
    exact (mapGradedPairingEquiv H X (n+(j+1:ℕ))).injective (congrFun (congrArg SymmetricStructure.higher h) j)

set_option backward.isDefEq.respectTransparency false in
theorem liftNullPair {n : ℤ} (B : SymmetricPoincareComplex d (n-1))
    (p : SymmetricPoincarePair d' n) (eB : HomotopyEquiv ((projectiveChainMapFunctor F).obj B.chain) p.boundaryChain)
    (hB : pushSymmetricStructure d' eB.hom (mapSymmetricStructure H B.structureData)=p.relativeStructure.boundaryStructure)
    (Y : ProjectiveChain (C:=C)) (eY : HomotopyEquiv p.chain ((projectiveChainMapFunctor F).obj Y))
    (hY : boundedProjectiveChain ((projectiveChainMapFunctor F).obj Y)) : symmetricLClass d B=0 := by
  let M := projectiveChainMapFunctor F
  let _ : M.Full := inferInstanceAs ((F.mapHomologicalComplex (ComplexShape.down ℤ)).Full)
  let b := mapSymmetricPoincareComplex H B
  let p' := pullPoincarePairBoundary d' (pushPoincarePairRight d' p eY hY) b eB hB
  let f := M.preimage p'.inclusion
  have hf : M.map f=p'.inclusion := M.map_preimage _
  let s : RelativeSymmetricStructure d' (M.map f) n := hf.symm ▸ p'.relativeStructure
  let E₀ : HomotopyEquiv (projectiveDualChain d' n (M.obj Y)) (HomologicalComplex.homotopyCofiber p'.inclusion) :=
    ⟨p'.relativeForm,p'.relativeInverse,p'.relativeFormInv,p'.relativeInvForm⟩
  let E : HomotopyEquiv (projectiveDualChain d' n (M.obj Y)) (HomologicalComplex.homotopyCofiber (M.map f)) := hf.symm ▸ E₀
  have hE : E.hom=relativeStructureChainMap d' s := by
    apply castRelative_homotopyEquiv_hom d' hf.symm p'.relativeStructure E₀
    apply HomologicalComplex.Hom.ext
    funext i
    exact p'.relativeFormula i
  let B' : HomotopyEquiv (projectiveDualChain d' (n-1) (M.obj B.chain)) (M.obj B.chain) :=
    ⟨b.structureData.chainMap d',b.homotopyInverse,b.formInv,b.invForm⟩
  have hs : s.boundaryStructure=b.structureData := by
    exact castRelative_boundary d' hf.symm p'.relativeStructure
  let Q := liftPoincarePair H s B' (congrArg (fun x => x.chainMap d') hs).symm E hE b.bounded hY
  have hQ : (Q.boundary d).structureData=B.structureData := by
    apply mapSymmetricStructure_injective_aux H
    change mapSymmetricStructure H (pullSymmetricStructure H s.boundaryStructure)=mapSymmetricStructure H B.structureData
    rw [map_pullSymmetricStructure,hs]
    rfl
  have he : (Q.boundary d).equivalent d B := by
    refine ⟨HomotopyEquiv.refl _,?_⟩
    change structureHomotopic d (pushSymmetricStructure d (𝟙 _) _) _
    rw [pushSymmetricStructure_id,hQ]
    exact structureHomotopic_refl _ _
  rw [← symmetricLClass_equivalent d _ _ he]
  exact symmetricLClass_boundary d Q

end Novikov.ProjectiveLFunctor
