module

public import Novikov.RationalSpectrumRowHomologyCore
public import Novikov.RationalBarAcyclic

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Classical

namespace Novikov

universe u v

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (E : D ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    (J : C ⥤ D) (η : F ⟶ J ⋙ E)

theorem rationalSpectrumBarTotalMap_quasiIso_of_rows
    (h : ∀ q, QuasiIso ((columnBicomplexMap (rationalSpectrumBarBicomplexMap F E J η)).rowMap q)) :
    QuasiIso (rationalSpectrumBarTotalMap F E J η) := by
  let φ := rationalSpectrumBarBicomplexMap F E J η
  let e := columnTotalIso (rationalSpectrumBarBicomplex F)
  let e' := columnTotalIso (rationalSpectrumBarBicomplex E)
  have ht : QuasiIso (columnBicomplexMap φ).totalMap := (columnBicomplexMap φ).totalMap_quasiIso_of_rows h
  have he : QuasiIso (e.hom ≫ (columnBicomplexMap φ).totalMap) := inferInstance
  have hcomp : QuasiIso (rationalSpectrumBarTotalMap F E J η ≫ e'.hom) := by
    change QuasiIso (HomologicalComplex₂.total.map φ (ComplexShape.down ℤ) ≫ e'.hom)
    rw [columnTotalIso_natural]
    exact he
  have he' : QuasiIso e'.hom :=
    inferInstanceAs (QuasiIso (columnTotalIso (rationalSpectrumBarBicomplex E)).hom)
  exact quasiIso_of_comp_right (rationalSpectrumBarTotalMap F E J η) e'.hom
    (hφ := he') (hφφ' := hcomp)

end Novikov
