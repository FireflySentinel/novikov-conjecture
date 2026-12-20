module

public import Novikov.RationalSpectrumBar
public import Novikov.RelativeAssemblyConstant

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicTopology Opposite
open scoped Simplicial

namespace Novikov

universe u v

section SpectrumBarComposition

variable {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (F' : D ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (F'' : E ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (J : C ⥤ D) (K : D ⥤ E)
    (η : F ⟶ J ⋙ F') (θ : F' ⟶ K ⋙ F'')

set_option backward.isDefEq.respectTransparency false in
theorem rationalSpectrumBarTransform_comp :
    rationalSpectrumBarTransform F F' J η ≫ rationalSpectrumBarTransform F' F'' K θ =
      rationalSpectrumBarTransform F F'' (J ⋙ K) (η ≫ Functor.whiskerLeft J θ) := by
  apply NatTrans.ext
  funext Δ
  change rationalSpectrumBarTransformLevel F F' J η Δ ≫
      rationalSpectrumBarTransformLevel F' F'' K θ Δ = _
  apply Sigma.hom_ext
  intro x
  rw [← Category.assoc]
  erw [rationalSpectrumBarTransformLevel_ι, rationalSpectrumBarTransformLevel_ι]
  rw [Category.assoc]
  erw [rationalSpectrumBarTransformLevel_ι]
  rfl

theorem rationalSpectrumBarTotalMap_comp :
    rationalSpectrumBarTotalMap F F' J η ≫ rationalSpectrumBarTotalMap F' F'' K θ =
      rationalSpectrumBarTotalMap F F'' (J ⋙ K) (η ≫ Functor.whiskerLeft J θ) := by
  let a := rationalSpectrumBarBicomplexMap F F' J η
  let b := rationalSpectrumBarBicomplexMap F' F'' K θ
  have h : a ≫ b = rationalSpectrumBarBicomplexMap F F'' (J ⋙ K)
      (η ≫ Functor.whiskerLeft J θ) := by
    unfold a b rationalSpectrumBarBicomplexMap
    rw [← Functor.map_comp, rationalSpectrumBarTransform_comp]
  change HomologicalComplex₂.total.map a (ComplexShape.down ℤ) ≫
      HomologicalComplex₂.total.map b (ComplexShape.down ℤ) = _
  exact (HomologicalComplex₂.total.map_comp a b (ComplexShape.down ℤ)).symm.trans
    (congrArg (fun f => HomologicalComplex₂.total.map f (ComplexShape.down ℤ)) h)

end SpectrumBarComposition

section SpectrumBarAugmentation

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (E : D ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (J : C ⥤ D) (η : F ⟶ J ⋙ E)
    {X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ}

theorem rationalSpectrumBarAugmentation_transform (c : E ⟶ (Functor.const D).obj X) :
    rationalSpectrumBarTotalMap F E J η ≫ rationalSpectrumBarAugmentation E c =
      rationalSpectrumBarAugmentation F (η ≫ Functor.whiskerLeft J c) := by
  apply HomologicalComplex.Hom.ext
  funext n
  let φ := rationalSpectrumBarBicomplexMap F E J η
  let a := rationalSpectrumBarAugmentLevel E c (op ⦋0⦌)
  let b := rationalSpectrumBarAugmentLevel F (η ≫ Functor.whiskerLeft J c) (op ⦋0⦌)
  change (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)).f n ≫
    rationalTotalAugmentationDegree (rationalSpectrumBarBicomplex E) a n =
      rationalTotalAugmentationDegree (rationalSpectrumBarBicomplex F) b n
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  change (p:ℤ)+q=n at h
  simp only [HomologicalComplex₂.ιTotal_map_assoc, rationalTotalAugmentationDegree_ι]
  cases p with
  | zero =>
    have hq : q=n := by simpa using h
    subst q
    simp only [rationalTotalAugmentationComponent_zero]
    have he : rationalSpectrumBarTransformLevel F E J η (op ⦋0⦌) ≫
        rationalSpectrumBarAugmentLevel E c (op ⦋0⦌) =
          rationalSpectrumBarAugmentLevel F (η ≫ Functor.whiskerLeft J c) (op ⦋0⦌) := by
      apply Sigma.hom_ext
      intro x
      rw [← Category.assoc]
      erw [rationalSpectrumBarTransformLevel_ι]
      rw [Category.assoc, rationalSpectrumBarAugmentLevel_ι, rationalSpectrumBarAugmentLevel_ι]
      rfl
    exact congrArg (fun f => f.f n) he
  | succ p =>
    simp only [rationalTotalAugmentationComponent_succ, comp_zero]

end SpectrumBarAugmentation

section SpectrumRelativeAssembly

variable {G : Type u} [Group G]
  (F : Orbit G ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
  {P Q : ObjectProperty (Orbit G)} (h : P ≤ Q)

def relativeSpectrumBarMap :
    rationalSpectrumBarTotal (P.ι ⋙ F) ⟶ rationalSpectrumBarTotal (Q.ι ⋙ F) :=
  rationalSpectrumBarTotalMap (P.ι ⋙ F) (Q.ι ⋙ F) (ObjectProperty.ιOfLE h) (𝟙 _)

variable {X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ}
    (c : F ⟶ (Functor.const (Orbit G)).obj X)

def spectrumFamilyAugmentation (P : ObjectProperty (Orbit G)) :
    rationalSpectrumBarTotal (P.ι ⋙ F) ⟶
      rationalSpectrumBarTotal ((Functor.const P.FullSubcategory).obj X) :=
  rationalSpectrumBarTotalMap (P.ι ⋙ F) ((Functor.const P.FullSubcategory).obj X)
    (𝟭 _) (Functor.whiskerLeft P.ι c)

def relativeConstantSpectrumBarMap :
    rationalSpectrumBarTotal ((Functor.const P.FullSubcategory).obj X) ⟶
      rationalSpectrumBarTotal ((Functor.const Q.FullSubcategory).obj X) :=
  rationalSpectrumBarTotalMap ((Functor.const P.FullSubcategory).obj X)
    ((Functor.const Q.FullSubcategory).obj X) (ObjectProperty.ιOfLE h) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
theorem relativeSpectrumAugmentation_square :
    relativeSpectrumBarMap F h ≫ spectrumFamilyAugmentation F c Q =
      spectrumFamilyAugmentation F c P ≫ relativeConstantSpectrumBarMap (X:=X) h := by
  unfold relativeSpectrumBarMap spectrumFamilyAugmentation relativeConstantSpectrumBarMap
  rw [rationalSpectrumBarTotalMap_comp, rationalSpectrumBarTotalMap_comp]
  congr 1

theorem relativeSpectrumBarMap_injective_of_augmentation
    (hc : QuasiIso (spectrumFamilyAugmentation F c P))
    (hh : QuasiIso (relativeConstantSpectrumBarMap (X:=X) h))
    (n : ℤ) : Function.Injective (homologyMap (relativeSpectrumBarMap F h) n) := by
  have hs := congrArg (fun f => homologyMap f n) (relativeSpectrumAugmentation_square F h c)
  rw [homologyMap_comp, homologyMap_comp] at hs
  have ha : IsIso (homologyMap (spectrumFamilyAugmentation F c P) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hc.quasiIsoAt n)
  have hb : IsIso (homologyMap (relativeConstantSpectrumBarMap (X:=X) h) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hh.quasiIsoAt n)
  have hi : Function.Injective
      (homologyMap (spectrumFamilyAugmentation F c P) n ≫
        homologyMap (relativeConstantSpectrumBarMap (X:=X) h) n) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp hb).1.comp
      ((ConcreteCategory.isIso_iff_bijective _).mp ha).1
  rw [← hs] at hi
  intro a b e
  apply hi
  exact congrArg (homologyMap (spectrumFamilyAugmentation F c Q) n) e

end SpectrumRelativeAssembly

end Novikov
