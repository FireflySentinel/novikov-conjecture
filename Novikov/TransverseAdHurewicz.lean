module

public import Novikov.TransverseAdMap
public import Novikov.StableSetChainMap
public import NovikovDefinitions.OrbitProjectiveSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

namespace Novikov

variable (q k : ℕ) (Y : Type) [TopologicalSpace Y]

def transverseAdForget : TransverseAdSimplex.level q k Y ⟶
    (canonicalProjectiveStableData (pathLinearAdjoint Y)).level (k:ℤ) where
  app _ := TypeCat.ofHom fun X => X.ad
  naturality _ _ _ := rfl

abbrev transverseAdChains : ChainComplex (ModuleCat.{1} ℚ) ℤ :=
  RationalStableSemiSimplicialData.shiftedSetChains (k:ℤ) (TransverseAdSimplex.level q k Y)

def transverseAdStableMap :
    transverseAdChains q k Y ⟶ canonicalProjectiveStableChains (pathLinearAdjoint Y) :=
  (canonicalProjectiveStableData (pathLinearAdjoint Y)).shiftedSetStableMap (transverseAdForget q k Y)

theorem transverseAdStableMap_generator (n : ℕ) (j : ℤ) (h : (n:ℤ)-(k:ℤ) = j)
    (X : TransverseAdSimplex q k Y n) :
    (transverseAdStableMap q k Y).f j
        (((semiSimplicialModuleChains
            (TransverseAdSimplex.level q k Y ⋙ stableRationalFree.{1})).extendXIso
          (stableLevelEmbedding (k:ℤ)) h).inv (Finsupp.single X (1:ℚ))) =
      ((canonicalProjectiveStableData (pathLinearAdjoint Y)).relationSubmodule j).mkQ
        ((canonicalProjectiveStableData (pathLinearAdjoint Y)).rawGenerator (k:ℤ) n j h X.ad) :=
  (canonicalProjectiveStableData (pathLinearAdjoint Y)).shiftedSetStableMap_generator
    (transverseAdForget q k Y) n j h X

variable {Y} {Y' : Type} [TopologicalSpace Y'] (g : C(Y, Y'))

def pathStableMap : canonicalProjectiveStableChains (pathLinearAdjoint Y) ⟶
    canonicalProjectiveStableChains (pathLinearAdjoint Y') :=
  projectiveStableMapOfValidity (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
    (fun a => pathLinearMap_adj g a)
    (fun A => strictProjectiveAdTransport (pathLinearMap g) (pathLinearAdjoint Y)
      (pathLinearAdjoint Y') (fun a => pathLinearMap_adj g a) A)

theorem transverseAdStableMap_natural :
    RationalStableSemiSimplicialData.shiftedSetChainMap (TransverseAdSimplex.levelMap q k g) (k:ℤ) ≫
        transverseAdStableMap q k Y' =
      transverseAdStableMap q k Y ≫ pathStableMap g := by
  refine (canonicalProjectiveStableData (pathLinearAdjoint Y)).shiftedSetStableMap_natural
    (transverseAdForget q k Y) (canonicalProjectiveStableData (pathLinearAdjoint Y'))
    (fun l => mapProjectiveAdLevel (pathLinearMap g) (pathLinearAdjoint Y) (pathLinearAdjoint Y')
      (fun a => pathLinearMap_adj g a)
      (fun A => strictProjectiveAdTransport (pathLinearMap g) (pathLinearAdjoint Y)
        (pathLinearAdjoint Y') (fun a => pathLinearMap_adj g a) A) l)
    (pathStableMap g) ?_ (TransverseAdSimplex.levelMap q k g) (transverseAdForget q k Y') ?_
  · refine HomologicalComplex.Hom.ext (funext fun j => ?_)
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

end Novikov
