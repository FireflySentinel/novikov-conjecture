module

public import Novikov.CircleAtlas
public import Novikov.ChernEvaluation

@[expose] public section

noncomputable section

namespace Novikov.CircleAtlas.OpenCover

open CategoryTheory HomologicalComplex

variable {X ι κ : Type} [TopologicalSpace X] {A : CircleAtlas X ι}

def decorated (C : A.OpenCover κ) : A.chartNerve.Subcomplex := C.small.preimage A.chartNerve_forget

def decoratedBase (C : A.OpenCover κ) : (C.decorated : SSet.{0}) ⟶ C.small := C.small.fromPreimage A.chartNerve_forget

def decoratedClassify (C : A.OpenCover κ) : (C.decorated : SSet.{0}) ⟶ additiveBarSimplicialSet RealCircle :=
  C.decorated.ι ≫ A.chartNerve_classify

theorem decoratedClassify_homology (C : A.OpenCover κ) (n : ℕ) :
    homologyMap (freeSimplicialComplexMap C.decoratedClassify) n=
      homologyMap (freeSimplicialComplexMap C.decoratedBase) n≫homologyMap (freeSimplicialComplexMap C.classifying) n := by
  have hf : C.decorated.ι≫A.chartNerve_forget=(C.decoratedBase≫C.chartSection)≫A.chartNerve_forget := by
    rw [Category.assoc,C.chartSection_forget]
    exact (C.small.fromPreimage_ι A.chartNerve_forget).symm
  have hh := freeSimplicialHomologyMap_homotopy (A.chartNerve_homotopy C.decorated.ι (C.decoratedBase≫C.chartSection) hf) n
  unfold decoratedClassify classifying
  rw [freeSimplicialComplexMap_comp_exact,homologyMap_comp,hh,
    freeSimplicialComplexMap_comp_exact,homologyMap_comp,freeSimplicialComplexMap_comp_exact,homologyMap_comp,Category.assoc]

theorem eval_decorated (C : A.OpenCover κ)
    (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex C.decorated) 2).g.hom) :
    C.firstChern ((C.homologyIso 2).hom (homologyMap (freeSimplicialComplexMap C.decoratedBase) 2 (chainClass _ 2 z)))=
      simplicialFreeEval firstChernCochain (freeSimplicialMap C.decoratedClassify 2 z.val) := by
  let w := homologyMap (freeSimplicialComplexMap C.decoratedBase) 2 (chainClass _ 2 z)
  have hw : (C.homologyIso 2).inv ((C.homologyIso 2).hom w)=w :=
    ConcreteCategory.congr_hom (C.homologyIso 2).hom_inv_id w
  unfold firstChern classifyingHomology
  change firstChernSimplicialClass (homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv 2
    (homologyMap (freeSimplicialComplexMap C.classifying) 2 ((C.homologyIso 2).inv ((C.homologyIso 2).hom w))))=_
  rw [hw]
  have he := ConcreteCategory.congr_hom (C.decoratedClassify_homology 2) (chainClass _ 2 z)
  change homologyMap (freeSimplicialComplexMap C.decoratedClassify) 2 (chainClass _ 2 z)=
    homologyMap (freeSimplicialComplexMap C.classifying) 2 w at he
  rw [←he,chainClass_natural,firstChernSimplicialClass_eval_free]
  rfl

end Novikov.CircleAtlas.OpenCover
