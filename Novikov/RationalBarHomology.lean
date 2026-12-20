module

public import Novikov.RationalChainCoproductHomology
public import Novikov.ModuleBarAugmentation
public import Novikov.RationalSpectrumBar

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open scoped Classical Simplicial DirectSum

namespace Novikov

universe u v

variable {C : Type u} [Category.{u} C] (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)

abbrev rationalSpectrumHomologyDiagram (q : ℤ) :=
  F ⋙ homologyFunctor (ModuleCat.{max u v} ℚ) (ComplexShape.down ℤ) q

def rationalBarHomologySimplicialIso (q : ℤ) :
    simplicialModuleBar (rationalSpectrumHomologyDiagram F q) ≅
      rationalSpectrumBarSimplicial F ⋙ homologyFunctor (ModuleCat.{max u v} ℚ) (ComplexShape.down ℤ) q :=
  NatIso.ofComponents (fun Δ => (rationalChainCoproductHomologyEquiv
    (fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)) q).toModuleIso) (by
    intro Δ Γ f
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro x
    apply LinearMap.ext
    intro a
    let A := fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)
    let B := fun x : SpectrumBarIndex (C:=C) Γ => F.obj (x.obj 0)
    let eΔ := rationalChainCoproductHomologyEquiv A q
    let eΓ := rationalChainCoproductHomologyEquiv B q
    let z : SpectrumBarIndex (C:=C) Γ := x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
    let m := F.map (x.map (spectrumBarFirstArrow f))
    change eΓ (moduleBarMap (rationalSpectrumHomologyDiagram F q) f (DirectSum.lof ℚ _ _ x a)) =
      homologyMap (rationalSpectrumBarSimplicialMap F f) q (eΔ (DirectSum.lof ℚ _ _ x a))
    have hΔ := rationalChainCoproductHomologyEquiv_lof A q x a
    have hΓ := rationalChainCoproductHomologyEquiv_lof B q z (homologyMap m q a)
    have hι : Sigma.ι A x ≫ rationalSpectrumBarSimplicialMap F f = m ≫ Sigma.ι B z :=
      rationalSpectrumBarSimplicialMap_ι F f x
    have hc : homologyMap m q ≫ homologyMap (Sigma.ι B z) q =
      homologyMap (Sigma.ι A x) q ≫ homologyMap (rationalSpectrumBarSimplicialMap F f) q :=
      (homologyMap_comp m (Sigma.ι B z) q).symm.trans
        ((congrArg (fun k : A x ⟶ ∐ B => homologyMap k q) hι.symm).trans
          (homologyMap_comp (Sigma.ι A x) (rationalSpectrumBarSimplicialMap F f) q))
    exact (congrArg eΓ (moduleBarMap_lof (rationalSpectrumHomologyDiagram F q) f x a)).trans
      (hΓ.trans ((ConcreteCategory.congr_hom hc a).trans
        (congrArg (homologyMap (rationalSpectrumBarSimplicialMap F f) q) hΔ).symm)))

variable {X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ} (c : F ⟶ (Functor.const C).obj X)

def rationalSpectrumHomologyCocone (q : ℤ) :
    rationalSpectrumHomologyDiagram F q ⟶ (Functor.const C).obj (X.homology q) where
  app x := homologyMap (c.app x) q
  naturality x y f := by
    change homologyMap (F.map f) q ≫ homologyMap (c.app y) q=homologyMap (c.app x) q ≫ 𝟙 _
    let μ := fun g : F.obj x ⟶ X => homologyMap g q
    exact (homologyMap_comp (F.map f) (c.app y) q).symm.trans
      ((congrArg μ (c.naturality f)).trans
        ((congrArg μ (Category.comp_id (c.app x))).trans (Category.comp_id _).symm))

theorem rationalBarHomologySimplicialIso_augmentation (q : ℤ) (Δ : SimplexCategoryᵒᵖ) :
    (rationalBarHomologySimplicialIso F q).hom.app Δ ≫ homologyMap (rationalSpectrumBarAugmentLevel F c Δ) q =
      (moduleBarAugmentSimplicial (rationalSpectrumHomologyDiagram F q) (rationalSpectrumHomologyCocone F c q)).app Δ := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro a
  let A := fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)
  let e := rationalChainCoproductHomologyEquiv A q
  change homologyMap (rationalSpectrumBarAugmentLevel F c Δ) q
      (e (DirectSum.lof ℚ _ _ x a)) =
    moduleBarAugmentLinear (rationalSpectrumHomologyDiagram F q) (rationalSpectrumHomologyCocone F c q)
      Δ (DirectSum.lof ℚ _ _ x a)
  have hl := rationalChainCoproductHomologyEquiv_lof A q x a
  have hι : Sigma.ι A x ≫ rationalSpectrumBarAugmentLevel F c Δ=c.app (x.obj 0) :=
    rationalSpectrumBarAugmentLevel_ι F c Δ x
  have hc : homologyMap (Sigma.ι A x) q ≫ homologyMap (rationalSpectrumBarAugmentLevel F c Δ) q =
      homologyMap (c.app (x.obj 0)) q :=
    (homologyMap_comp (Sigma.ι A x) (rationalSpectrumBarAugmentLevel F c Δ) q).symm.trans
      (congrArg (fun k : A x ⟶ X => homologyMap k q) hι)
  exact (congrArg (homologyMap (rationalSpectrumBarAugmentLevel F c Δ) q) hl).trans
    ((ConcreteCategory.congr_hom hc a).trans (moduleBarAugmentLinear_lof
      (rationalSpectrumHomologyDiagram F q) (rationalSpectrumHomologyCocone F c q) Δ x a).symm)

end Novikov
