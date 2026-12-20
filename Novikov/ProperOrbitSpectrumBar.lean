module

public import Novikov.OrbitDerivedTensor
public import Novikov.ModuleBarAdjunction
public import Novikov.RationalBarHomologyNaturality
public import Novikov.RelativeSpectrumAssembly

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology

namespace Novikov

universe u v

variable {G : Type u} [Group G]
    (F : Orbit G ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)

abbrev finiteOrbitRationalSpectrum := (Orbit.FiniteOrbits G).ι ⋙ F

abbrev properOrbitRationalSpectrum :=
  properGrothendieckFiniteProjection G ⋙ finiteOrbitRationalSpectrum F

abbrev properOrbitRationalSpectrumComparison :
    rationalSpectrumBarTotal (properOrbitRationalSpectrum F) ⟶
      rationalSpectrumBarTotal (finiteOrbitRationalSpectrum F) :=
  rationalSpectrumBarTotalMap (properOrbitRationalSpectrum F) (finiteOrbitRationalSpectrum F)
    (properGrothendieckFiniteProjection G) (𝟙 _)

theorem properOrbitRationalSpectrumComparison_quasiIso :
    QuasiIso (properOrbitRationalSpectrumComparison F) := by
  apply rationalSpectrumBarTotalMap_quasiIso_of_moduleBars
  intro q
  rw [rationalSpectrumHomologyTransform_id]
  exact inferInstanceAs (QuasiIso ((moduleBarRightAdjointHomotopyEquiv
    (rationalSpectrumHomologyDiagram (finiteOrbitRationalSpectrum F) q)
    (properGrothendieckAdjunction G)).hom))

theorem properOrbitRationalSpectrumComparison_augmentation
    {X : ChainComplex (ModuleCat.{max u v} ℚ) ℤ}
    (c : finiteOrbitRationalSpectrum F ⟶
      (Functor.const (Orbit.FiniteOrbits G).FullSubcategory).obj X) :
    properOrbitRationalSpectrumComparison F ≫ rationalSpectrumBarAugmentation (finiteOrbitRationalSpectrum F) c =
      rationalSpectrumBarAugmentation (properOrbitRationalSpectrum F)
        (Functor.whiskerLeft (properGrothendieckFiniteProjection G) c) := by
  let J := properGrothendieckFiniteProjection G
  calc
    _ = rationalSpectrumBarAugmentation (properOrbitRationalSpectrum F)
          (𝟙 _ ≫ Functor.whiskerLeft J c) :=
      rationalSpectrumBarAugmentation_transform
        (properOrbitRationalSpectrum F) (finiteOrbitRationalSpectrum F) J (𝟙 _) c
    _ = _ := congrArg (rationalSpectrumBarAugmentation (properOrbitRationalSpectrum F))
      (Category.id_comp (Functor.whiskerLeft J c))

end Novikov
