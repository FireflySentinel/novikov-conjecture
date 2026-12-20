module

public import Novikov.FiniteStageMaps
public import Novikov.FinitePairSupport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Novikov.AdditiveAdjoint
open scoped Classical

namespace Novikov

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

def finiteStageComplexMap {s t : Finset C} (h : s ⊆ t) {n : ℤ}
    (p : (finiteFullAdjoint d s).matrixAdjointData.SymmetricPoincareComplex n) :
    (finiteFullAdjoint d t).matrixAdjointData.SymmetricPoincareComplex n :=
  mapSymmetricPoincareComplex (finiteStageTransition h) _ _ (fun _ => rfl) p

abbrev finiteAmbientComplexMap {s : Finset C} {n : ℤ}
    (p : (finiteFullAdjoint d s).matrixAdjointData.SymmetricPoincareComplex n) :
    d.matrixAdjointData.SymmetricPoincareComplex n :=
  mapSymmetricPoincareComplex (finiteStageInclusion s) _ _ (fun _ => rfl) p

theorem finiteStageComplexMap_structure {s t : Finset C} (h : s ⊆ t) {n : ℤ}
    (p : (finiteFullAdjoint d s).matrixAdjointData.SymmetricPoincareComplex n) :
    (finiteAmbientComplexMap d p).structureData =
      ProjectiveLFunctor.mapSymmetricStructure (finiteProjectiveDuality d t) (finiteStageComplexMap d h p).structureData :=
  mapSymmetricStructure_comp (finiteFullAdjoint d s) (finiteStageTransition h) (finiteStageInclusion t)
    (finiteFullAdjoint d t) d (fun _ => rfl) (fun _ => rfl) p.structureData

theorem pushStructure_of_complex_eq {A : Type*} [Category.{v} A] [Preadditive A]
    (e : AdditiveAdjoint A) {n : ℤ} {p q : SymmetricPoincareComplex e n} (h : p=q) :
    pushSymmetricStructure e (eqToHom (congrArg SymmetricPoincareComplex.chain h)) p.structureData=q.structureData := by
  subst q
  exact pushSymmetricStructure_id e _

set_option backward.isDefEq.respectTransparency false in
theorem finiteStageNull_lift {s : Finset C} {n : ℤ}
    (p : (finiteFullAdjoint d s).matrixAdjointData.SymmetricPoincareComplex (n-1))
    (hp : nullCobordant d.matrixAdjointData (finiteAmbientComplexMap d p)) :
    ∃ (t : Finset C) (h : s ⊆ t), finiteStageLMap d h (n-1) (symmetricLClass _ p)=0 := by
  obtain ⟨P,hP⟩ := hp
  obtain ⟨l,r,hb⟩ := P.bounded
  let t := s ∪ projectiveChainObjectSupport P.chain l r
  have ht : s ⊆ t := Finset.subset_union_left
  have hs : projectiveChainObjectSupport P.chain l r ⊆ t := Finset.subset_union_right
  let B := finiteStageComplexMap d ht p
  let Y := liftBoundedChain P.chain l r hb t hs
  let eY := mappedLiftBoundedChainIso P.chain l r hb t hs
  have hY : boundedProjectiveChain ((ProjectiveLFunctor.projectiveChainMapFunctor (finiteProjectiveInclusion t)).obj Y) :=
    ⟨l,r,fun i hi => boundedChain_of_iso eY.symm l r hb i hi⟩
  let eB : HomotopyEquiv ((ProjectiveLFunctor.projectiveChainMapFunctor (finiteProjectiveInclusion t)).obj B.chain) P.boundaryChain :=
    HomotopyEquiv.ofIso (eqToIso (congrArg SymmetricPoincareComplex.chain hP.symm))
  have hB : pushSymmetricStructure d.matrixAdjointData eB.hom
      (ProjectiveLFunctor.mapSymmetricStructure (finiteProjectiveDuality d t) B.structureData)=P.relativeStructure.boundaryStructure := by
    rw [← finiteStageComplexMap_structure d ht p]
    exact pushStructure_of_complex_eq d.matrixAdjointData hP.symm
  refine ⟨t,ht,?_⟩
  rw [finiteStageLMap,projectiveSymmetricLMap_class (finiteStageTransition ht) (finiteFullAdjoint d s) (finiteFullAdjoint d t) (fun _ => rfl)]
  exact ProjectiveLFunctor.liftNullPair (finiteProjectiveDuality d t) B P eB hB Y (HomotopyEquiv.ofIso eY.symm) hY

end Novikov
