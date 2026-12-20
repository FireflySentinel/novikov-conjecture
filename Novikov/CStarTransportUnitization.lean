module

public import NovikovDefinitions.OrbitCoefficient

public import Novikov.Assembly
public import Novikov.CrossedProduct.CoefficientMap
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section

open CategoryTheory Bost Bost.CrossedProduct

namespace Novikov

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem cstarUnitizationActionHom_fst (g : G) (a : Unitization ℂ A) :
    (cstarUnitizationActionHom α g a).fst=a.fst := by
  induction a using Unitization.ind with
  | inl_add_inr r a => simp [cstarUnitizationActionHom,Unitization.algebraMap_eq_inl]

theorem cstarUnitizationActionHom_snd (g : G) (a : Unitization ℂ A) :
    (cstarUnitizationActionHom α g a).snd=α g a.snd := by
  induction a using Unitization.ind with
  | inl_add_inr r a => simp [cstarUnitizationActionHom,actionStarHom,Unitization.algebraMap_eq_inl]

end Novikov
