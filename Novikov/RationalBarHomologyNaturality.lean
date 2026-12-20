module

public import Novikov.RationalBarHomology
public import Novikov.RationalColumnHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open scoped Classical Simplicial DirectSum

namespace Novikov

universe u v

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (E : D ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (J : C ⥤ D) (η : F ⟶ J ⋙ E)

abbrev rationalSpectrumHomologyTransform (q : ℤ) :
    rationalSpectrumHomologyDiagram F q ⟶ J ⋙ rationalSpectrumHomologyDiagram E q :=
  Functor.whiskerRight η (homologyFunctor (ModuleCat.{max u v} ℚ) (ComplexShape.down ℤ) q)

theorem rationalSpectrumHomologyTransform_id (q : ℤ) :
    rationalSpectrumHomologyTransform (J ⋙ E) E J (𝟙 _) q = 𝟙 _ := by
  apply NatTrans.ext
  funext x
  exact (homologyFunctor (ModuleCat.{max u v} ℚ) (ComplexShape.down ℤ) q).map_id ((J ⋙ E).obj x)

set_option backward.isDefEq.respectTransparency false in
theorem rationalBarHomologySimplicialIso_transform (q : ℤ) :
    moduleBarTransform (rationalSpectrumHomologyDiagram F q) (rationalSpectrumHomologyDiagram E q)
        J (rationalSpectrumHomologyTransform F E J η q) ≫ (rationalBarHomologySimplicialIso E q).hom =
      (rationalBarHomologySimplicialIso F q).hom ≫ Functor.whiskerRight
        (rationalSpectrumBarTransform F E J η)
        (homologyFunctor (ModuleCat.{max u v} ℚ) (ComplexShape.down ℤ) q) := by
  ext1 Δ
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro x
  apply LinearMap.ext
  intro a
  let A := fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0)
  let B := fun x : SpectrumBarIndex (C:=D) Δ => E.obj (x.obj 0)
  let eA := rationalChainCoproductHomologyEquiv A q
  let eB := rationalChainCoproductHomologyEquiv B q
  let z : SpectrumBarIndex (C:=D) Δ := x ⋙ J
  let m := η.app (x.obj 0)
  let t := rationalSpectrumBarTransformLevel F E J η Δ
  change eB
      (moduleBarTransformLinear (rationalSpectrumHomologyDiagram F q)
        (rationalSpectrumHomologyDiagram E q) J (rationalSpectrumHomologyTransform F E J η q)
        Δ (DirectSum.lof ℚ _ _ x a)) =
    homologyMap t q (eA (DirectSum.lof ℚ _ _ x a))
  have hA := rationalChainCoproductHomologyEquiv_lof A q x a
  have hB := rationalChainCoproductHomologyEquiv_lof B q z (homologyMap m q a)
  have hι : Sigma.ι A x ≫ t = m ≫ Sigma.ι B z :=
    rationalSpectrumBarTransformLevel_ι F E J η Δ x
  have hc : homologyMap m q ≫ homologyMap (Sigma.ι B z) q =
      homologyMap (Sigma.ι A x) q ≫ homologyMap t q :=
    (homologyMap_comp m (Sigma.ι B z) q).symm.trans
      ((congrArg (fun k : A x ⟶ ∐ B => homologyMap k q) hι.symm).trans
        (homologyMap_comp (Sigma.ι A x) t q))
  exact (congrArg eB (moduleBarTransformLinear_lof (rationalSpectrumHomologyDiagram F q)
    (rationalSpectrumHomologyDiagram E q) J (rationalSpectrumHomologyTransform F E J η q) Δ x a)).trans
      (hB.trans ((ConcreteCategory.congr_hom hc a).trans (congrArg (homologyMap t q) hA).symm))

theorem rationalSpectrumBarTotalMap_quasiIso_of_moduleBars
    (h : ∀ q : ℤ, QuasiIso ((alternatingFaceMapComplex _).map
      (moduleBarTransform (rationalSpectrumHomologyDiagram F q) (rationalSpectrumHomologyDiagram E q)
        J (rationalSpectrumHomologyTransform F E J η q)))) :
    QuasiIso (rationalSpectrumBarTotalMap F E J η) := by
  apply totalQuasiIso_of_homologicalRows (rationalSpectrumBarBicomplexMap F E J η)
  intro q
  let H := homologyFunctor (ModuleCat.{max u v} ℚ) (ComplexShape.down ℤ) q
  let τ := rationalSpectrumBarTransform F E J η
  let α := moduleBarTransform (rationalSpectrumHomologyDiagram F q) (rationalSpectrumHomologyDiagram E q)
    J (rationalSpectrumHomologyTransform F E J η q)
  let e := alternatingFaceMapComplexCompMapHomologicalComplexIso H
  let cF := (alternatingFaceMapComplex _).mapIso (rationalBarHomologySimplicialIso F q)
  let cE := (alternatingFaceMapComplex _).mapIso (rationalBarHomologySimplicialIso E q)
  let t := (alternatingFaceMapComplex _).map (Functor.whiskerRight τ H)
  have h1 : (alternatingFaceMapComplex _).map α ≫ cE.hom = cF.hom ≫ t := by
    change (alternatingFaceMapComplex _).map α ≫
        (alternatingFaceMapComplex _).map (rationalBarHomologySimplicialIso E q).hom =
      (alternatingFaceMapComplex _).map (rationalBarHomologySimplicialIso F q).hom ≫ t
    dsimp only [t,α]
    rw [←CategoryTheory.Functor.map_comp,←CategoryTheory.Functor.map_comp,
      rationalBarHomologySimplicialIso_transform]
  have hco : QuasiIso (cF.hom ≫ t) := by
    rw [←h1]
    exact quasiIso_comp _ _ (hφ := h q)
  have ht : QuasiIso t := quasiIso_of_comp_left cF.hom t (hφφ' := hco)
  let s := (H.mapHomologicalComplex (ComplexShape.down ℕ)).map (rationalSpectrumBarBicomplexMap F E J η)
  have h2 : s ≫ e.hom.app (rationalSpectrumBarSimplicial E) =
    e.hom.app (rationalSpectrumBarSimplicial F) ≫ t := e.hom.naturality τ
  have hs : QuasiIso (s ≫ e.hom.app (rationalSpectrumBarSimplicial E)) := by
    rw [h2]
    exact quasiIso_comp _ _ (hφ' := ht)
  exact quasiIso_of_comp_right s (e.hom.app (rationalSpectrumBarSimplicial E)) (hφφ' := hs)

end Novikov
