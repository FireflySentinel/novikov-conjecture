module

public import Novikov.UniversalBundle
public import Novikov.SimplicialFreeChains
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity MonoidalCategory HomologicalComplex
open scoped Simplicial Classical

namespace Novikov

universe u

def tupleSimplicialContraction {A : Type u} (a : A) :
    tupleSimplicial A ⊗ Δ[1] ⟶ tupleSimplicial A where
  app n := TypeCat.ofHom (fun x i => if (SSet.stdSimplex.objEquiv x.2) i = 0 then x.1 i else a)
  naturality {n m} f := by
    ext x
    funext i
    rfl

def tupleSimplicialHomotopy {A : Type u} (a : A) :
    SSet.Homotopy (𝟙 (tupleSimplicial A)) (SSet.const (fun _ : Fin 1 => a)) where
  h := tupleSimplicialContraction a
  h₀ := by
    ext n x
    rcases n with ⟨n⟩
    cases n using SimplexCategory.rec with
    | _ n =>
      funext i
      change (if (SSet.stdSimplex.objEquiv (SSet.ι₀.app _ x).2) i = 0 then x i else a) = x i
      have h : (SSet.stdSimplex.objEquiv (SSet.ι₀.app _ x).2) i = 0 := rfl
      rw [h,ite_eq_left rfl]
  h₁ := by
    ext n x
    rcases n with ⟨n⟩
    cases n using SimplexCategory.rec with
    | _ n =>
      funext i
      change (if (SSet.stdSimplex.objEquiv (SSet.ι₁.app _ x).2) i = 0 then x i else a) = a
      have h : (SSet.stdSimplex.objEquiv (SSet.ι₁.app _ x).2) i = 1 := rfl
      rw [h,ite_eq_right (by decide)]
  rel := by
    apply SSet.hom_ext
    intro n
    ext x
    exact (False.elim x.1.2)

def tupleRealizationCompare {A : Type u} :
    tupleSimplicial A ⟶ TopCat.toSSet.obj (TopCat.of (RealizationModel (tupleSimplicial A))) :=
  realizationModelNat _

def tupleRealizationCompareInv {A : Type u} (a : A) :
    TopCat.toSSet.obj (TopCat.of (RealizationModel (tupleSimplicial A))) ⟶ tupleSimplicial A :=
  SSet.const (fun _ : Fin 1 => a)

lemma tupleRealizationCompare_hom_inv {A : Type u} (a : A) :
    tupleRealizationCompare ≫ tupleRealizationCompareInv a = SSet.const (fun _ : Fin 1 => a) :=
  SSet.comp_const _ _

lemma tupleRealizationCompare_inv_hom {A : Type u} (a : A) :
    tupleRealizationCompareInv a ≫ tupleRealizationCompare =
      TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const (RealizationModel (tupleSimplicial A)) (tuplePoint a))) := by
  ext n x
  apply ((TopCat.of (RealizationModel (tupleSimplicial A))).toSSetObjEquiv n).injective
  ext t
  change realizationModelMk (tupleSimplicial A) n.unop (fun _ => a) t = tuplePoint a
  let f : n.unop ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  have h := Quot.sound (RealizationRelation.step (X := tupleSimplicial A) f (fun _ => a) t)
  change realizationModelMk (tupleSimplicial A) n.unop (fun _ => a) t =
    realizationModelMk (tupleSimplicial A) ⦋0⦌ (fun _ => a) (StdSimplex.map f t) at h
  rw [show StdSimplex.map f t = StdSimplex.single 0 by
    exact Subsingleton.elim _ _] at h
  exact h

theorem tupleRealizationCompare_quasiIso {A : Type u} (a : A) :
    QuasiIso (SSet.chainComplexMap (tupleRealizationCompare (A := A)) rationalCoefficient.{u}) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let f := SSet.homologyMap (tupleRealizationCompare (A := A)) rationalCoefficient.{u} n
  let g := SSet.homologyMap (tupleRealizationCompareInv a) rationalCoefficient.{u} n
  have hfg : f ≫ g = 𝟙 _ := by
    change SSet.homologyMap (tupleRealizationCompare (A := A)) rationalCoefficient.{u} n ≫
      SSet.homologyMap (tupleRealizationCompareInv a) rationalCoefficient.{u} n = _
    rw [←SSet.homologyMap_comp,tupleRealizationCompare_hom_inv,←(tupleSimplicialHomotopy a).congr_homologyMap,
      SSet.homologyMap_id]
  have hgf : g ≫ f = 𝟙 _ := by
    change SSet.homologyMap (tupleRealizationCompareInv a) rationalCoefficient.{u} n ≫
      SSet.homologyMap (tupleRealizationCompare (A := A)) rationalCoefficient.{u} n = _
    let X := TopCat.of (RealizationModel (tupleSimplicial A))
    let H := singularTopologicalHomotopy
      (f := 𝟙 X) (g := TopCat.ofHom (ContinuousMap.const (RealizationModel (tupleSimplicial A)) (tuplePoint a)))
      (tupleContraction a)
    rw [←SSet.homologyMap_comp,tupleRealizationCompare_inv_hom,←H.congr_homologyMap]
    simp [X]
  exact ⟨g,hfg,hgf⟩

end Novikov
