module

public import Novikov.RationalBarHomologyNaturality
public import Novikov.RelativeAssemblyComplexification

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology
open scoped Classical

namespace Novikov

universe u

variable {G : Type u} [Group G]
    (F : Orbit G ⥤ ChainComplex (ModuleCat.{max u 1} ℚ) ℤ)

abbrev finiteCyclicSpectrumFamily := (Orbit.FiniteCyclicOrbits G).ι ⋙ F

abbrev finiteSpectrumFamily := (Orbit.FiniteOrbits G).ι ⋙ F

abbrev finiteCyclicSpectrumInclusion :=
  ObjectProperty.ιOfLE (Orbit.finiteCyclic_le_finite G)

abbrev finiteCyclicSpectrumBarMap :
    rationalSpectrumBarTotal (finiteCyclicSpectrumFamily F) ⟶
      rationalSpectrumBarTotal (finiteSpectrumFamily F) :=
  rationalSpectrumBarTotalMap (finiteCyclicSpectrumFamily F) (finiteSpectrumFamily F)
    (finiteCyclicSpectrumInclusion (G:=G)) (𝟙 _)

theorem finiteCyclicSpectrumBarMap_quasiIso_of_coefficients
    (e : ∀ q : ℤ, rationalSpectrumHomologyDiagram F q ≅ rationalProjectiveLDiagram G q) :
    QuasiIso (finiteCyclicSpectrumBarMap F) := by
  apply rationalSpectrumBarTotalMap_quasiIso_of_moduleBars
  intro q
  let P := Orbit.FiniteCyclicOrbits G
  let Q := Orbit.FiniteOrbits G
  let J := ObjectProperty.ιOfLE (Orbit.finiteCyclic_le_finite G)
  let Fq := rationalSpectrumHomologyDiagram F q
  let Lq := rationalProjectiveLDiagram G q
  change QuasiIso ((alternatingFaceMapComplex _).map
    (moduleBarTransform (P.ι ⋙ Fq) (Q.ι ⋙ Fq) J
      (rationalSpectrumHomologyTransform (finiteCyclicSpectrumFamily F) (finiteSpectrumFamily F)
        J (𝟙 _) q)))
  rw [rationalSpectrumHomologyTransform_id]
  let a := moduleBarTransform (P.ι ⋙ Fq) (Q.ι ⋙ Fq) J (𝟙 _)
  let b := moduleBarTransform (P.ι ⋙ Lq) (Q.ι ⋙ Lq) J (𝟙 _)
  let e₁ := moduleBarCoefficientIso (Functor.isoWhiskerLeft P.ι (e q))
  let e₂ := moduleBarCoefficientIso (Functor.isoWhiskerLeft Q.ι (e q))
  have hs : a ≫ e₂.hom = e₁.hom ≫ b := by
    apply NatTrans.ext
    funext Δ
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro x
    apply LinearMap.ext
    intro y
    change moduleBarTransformLinear (Q.ι ⋙ Fq) (Q.ι ⋙ Lq) (𝟭 Q.FullSubcategory)
        (Functor.whiskerLeft Q.ι (e q).hom) Δ
        (moduleBarTransformLinear (P.ι ⋙ Fq) (Q.ι ⋙ Fq) J (𝟙 _) Δ (DirectSum.lof ℚ _ _ x y)) =
      moduleBarTransformLinear (P.ι ⋙ Lq) (Q.ι ⋙ Lq) J (𝟙 _) Δ
        (moduleBarTransformLinear (P.ι ⋙ Fq) (P.ι ⋙ Lq) (𝟭 P.FullSubcategory)
          (Functor.whiskerLeft P.ι (e q).hom) Δ (DirectSum.lof ℚ _ _ x y))
    rw [moduleBarTransformLinear_lof,moduleBarTransformLinear_lof,
      moduleBarTransformLinear_lof,moduleBarTransformLinear_lof]
    rfl
  let B := alternatingFaceMapComplex (ModuleCat.{max u 1} ℚ)
  have he : QuasiIso (B.map a ≫ (B.mapIso e₂).hom) := by
    change QuasiIso (B.map a ≫ B.map e₂.hom)
    rw [←B.map_comp,hs,B.map_comp]
    exact quasiIso_comp (B.mapIso e₁).hom (B.map b) (hφ' := relativeCyclicFinite_quasiIso G q)
  exact quasiIso_of_comp_right (B.map a) (B.mapIso e₂).hom (hφφ' := he)

end Novikov
