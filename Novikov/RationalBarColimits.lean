module

public import Novikov.RationalSpectrumBarExact

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open scoped Simplicial

namespace Novikov

variable {C : Type} [Category.{0} C]

abbrev RationalBarChain := ChainComplex (ModuleCat.{1} ℚ) ℤ

instance rationalBarChain_hasDiscreteColimits (I : Type) :
    HasColimitsOfShape (Discrete I) RationalBarChain := by
  have h : HasColimitsOfShape (Discrete I) (ModuleCat.{1} ℚ) := inferInstance
  constructor
  intro F
  exact HasColimit.mk ⟨HomologicalComplex.coconeOfHasColimitEval F,
    HomologicalComplex.isColimitCoconeOfHasColimitEval F⟩

def barFirstObjectFunctor (Δ : SimplexCategoryᵒᵖ) :
    Discrete (SpectrumBarIndex (C := C) Δ) ⥤ C :=
  Discrete.functor (fun x => x.obj 0)

def rationalBarSimplicialFunctor :
    (C ⥤ RationalBarChain) ⥤ SimplicialObject RationalBarChain where
  obj := rationalSpectrumBarSimplicial
  map {F E} η := rationalSpectrumBarTransform F E (𝟭 C) η
  map_id F := rationalSpectrumBarTransform_id F
  map_comp {F E K} η θ := (rationalSpectrumBarTransform_comp F E K (𝟭 C) (𝟭 C) η θ).symm

def rationalBarSimplicialIndexIso (Δ : SimplexCategoryᵒᵖ) (F : C ⥤ RationalBarChain) :
    Discrete.functor (fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)) ≅
      barFirstObjectFunctor Δ ⋙ F :=
  Discrete.natIso (fun _ => Iso.refl _)

def rationalBarSimplicialEvalIso (Δ : SimplexCategoryᵒᵖ) :
    rationalBarSimplicialFunctor (C:=C) ⋙ (evaluation _ RationalBarChain).obj Δ ≅
      (Functor.whiskeringLeft (Discrete (SpectrumBarIndex (C := C) Δ)) C RationalBarChain).obj
        (barFirstObjectFunctor Δ) ⋙
        colim (J := Discrete (SpectrumBarIndex (C := C) Δ)) (C := RationalBarChain) := by
  refine NatIso.ofComponents (fun F => HasColimit.isoOfNatIso (rationalBarSimplicialIndexIso Δ F)) ?_
  intro F E η
  change rationalSpectrumBarTransformLevel F E (𝟭 C) η Δ ≫
        (HasColimit.isoOfNatIso (rationalBarSimplicialIndexIso Δ E)).hom =
    (HasColimit.isoOfNatIso (rationalBarSimplicialIndexIso Δ F)).hom ≫
      colimMap (Functor.whiskerLeft (barFirstObjectFunctor Δ) η)
  apply Sigma.hom_ext
  intro x
  rw [rationalSpectrumBarTransformLevel_ι_assoc]
  change η.app (x.obj 0) ≫
      colimit.ι (Discrete.functor (fun y : SpectrumBarIndex (C:=C) Δ => E.obj (y.obj 0))) ⟨x⟩ ≫
        (HasColimit.isoOfNatIso (rationalBarSimplicialIndexIso Δ E)).hom =
    colimit.ι (Discrete.functor (fun y : SpectrumBarIndex (C:=C) Δ => F.obj (y.obj 0))) ⟨x⟩ ≫
      (HasColimit.isoOfNatIso (rationalBarSimplicialIndexIso Δ F)).hom ≫
        colimMap (Functor.whiskerLeft (barFirstObjectFunctor Δ) η)
  rw [HasColimit.ι_isoOfNatIso_hom, HasColimit.ι_isoOfNatIso_hom_assoc]
  change η.app (x.obj 0) ≫ 𝟙 _ ≫ _ = 𝟙 _ ≫ _ ≫ _
  let a := colimit.ι (barFirstObjectFunctor Δ ⋙ E) (Discrete.mk x)
  let b := colimit.ι (barFirstObjectFunctor Δ ⋙ F) (Discrete.mk x)
  let t := Functor.whiskerLeft (barFirstObjectFunctor Δ) η
  have h₁ := congrArg (fun k => η.app (x.obj 0) ≫ k) (Category.id_comp a)
  have h₂ : η.app (x.obj 0) ≫ a = b ≫ colimMap t := (ι_colimMap t (Discrete.mk x)).symm
  exact h₁.trans (h₂.trans (Category.id_comp (b ≫ colimMap t)).symm)

instance rationalBarSimplicialFunctor_preservesColimitsOfShape {J : Type} [Category.{0} J] :
    PreservesColimitsOfShape J (rationalBarSimplicialFunctor (C:=C)) :=
  preservesColimitsOfShape_of_evaluation _ J (fun Δ =>
    preservesColimitsOfShape_of_natIso (rationalBarSimplicialEvalIso Δ).symm)

abbrev rationalBarAlternatingFaces :=
  alternatingFaceMapComplex RationalBarChain

instance rationalBarAlternatingFaces_preservesColimitsOfShape {J : Type} [Category.{0} J] :
    PreservesColimitsOfShape J rationalBarAlternatingFaces :=
  preservesColimitsOfShape_of_eval _ (fun n =>
    inferInstanceAs (PreservesColimitsOfShape J ((evaluation _ RationalBarChain).obj (op ⦋n⦌))))

abbrev RationalBarBicomplex :=
  HomologicalComplex₂ (ModuleCat.{1} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ)

abbrev rationalBarTotal :=
  HomologicalComplex₂.totalFunctor (ModuleCat.{1} ℚ)
    (ComplexShape.down ℕ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)

abbrev TotalDegreeIndex (n : ℤ) := {p : ℕ × ℤ // (p.1:ℤ)+p.2=n}

def totalDegreeDiagram (n : ℤ) :
    RationalBarBicomplex ⥤ Discrete (TotalDegreeIndex n) ⥤ ModuleCat.{1} ℚ where
  obj K := Discrete.functor (fun i => (K.X i.val.1).X i.val.2)
  map φ := Discrete.natTrans (fun i => (φ.f i.as.val.1).f i.as.val.2)
  map_id _ := by ext i; rfl
  map_comp _ _ := by ext i; rfl

def rationalBarTotalEvalIso (n : ℤ) :
    rationalBarTotal ⋙ eval _ _ n ≅ totalDegreeDiagram n ⋙ colim := by
  refine NatIso.ofComponents (fun K => Iso.refl _) ?_
  intro K L φ
  change (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)).f n ≫ 𝟙 _ =
    𝟙 _ ≫ colimMap ((totalDegreeDiagram n).map φ)
  rw [Category.comp_id,Category.id_comp]
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  rw [HomologicalComplex₂.ιTotal_map]
  exact (ι_colimMap ((totalDegreeDiagram n).map φ) ⟨⟨(p,q),h⟩⟩).symm

instance totalDegreeDiagram_preservesColimitsOfShape (n : ℤ) {J : Type} [Category.{0} J] :
    PreservesColimitsOfShape J (totalDegreeDiagram n) :=
  preservesColimitsOfShape_of_evaluation _ J (fun i =>
    inferInstanceAs (PreservesColimitsOfShape J
      (eval (ChainComplex (ModuleCat.{1} ℚ) ℤ) (ComplexShape.down ℕ) i.as.val.1 ⋙
        eval _ (ComplexShape.down ℤ) i.as.val.2)))

instance rationalBarTotal_preservesColimitsOfShape {J : Type} [Category.{0} J] :
    PreservesColimitsOfShape J rationalBarTotal :=
  preservesColimitsOfShape_of_eval _ (fun n =>
    preservesColimitsOfShape_of_natIso (rationalBarTotalEvalIso n).symm)

instance rationalSpectrumBarFunctor_preservesColimitsOfShape {J : Type} [Category.{0} J] :
    PreservesColimitsOfShape J (rationalSpectrumBarFunctor.{0,1} (C:=C)) := by
  let e : rationalSpectrumBarFunctor.{0,1} (C:=C) ≅
      rationalBarSimplicialFunctor (C:=C) ⋙ rationalBarAlternatingFaces ⋙ rationalBarTotal :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp; rfl)
  exact preservesColimitsOfShape_of_natIso e.symm

end Novikov
