module

public import Novikov.TransverseAdSingular
public import Novikov.TransverseAdBoundaryExtension
public import Novikov.TransverseAdNondegenerateAll
public import Novikov.TransverseAdProjectiveModels
public import Novikov.BorelSimplexBar
public import Novikov.BorelSlantAugmentation

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial

namespace Novikov

open RationalStableSemiSimplicialData

def thomSingularDataIso (q k : ℕ) (Y : Type) [TopologicalSpace Y] :
    thomSingularData q k Y ≅ singularDeltaSet (ThomSpace q k Y) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

theorem quasiIso_transverseAdSimplexMap (q k : ℕ) (Y : Type) [TopologicalSpace Y]
    (hY : ∃ (G : Type) (_ : Group G) (ψ : C(RealizationModel (groupNerve G), Y))
      (c : C(Y, RealizationModel (groupNerve G))), (ψ.comp c).Homotopic (ContinuousMap.id Y)) :
    QuasiIso (shiftedSetChainMap (transverseAdSimplexMap q k Y) (k:ℤ)) := by
  have h₁ : QuasiIso (transverseAdSingularMap q k Y) :=
    quasiIso_transverseAdSingularMap_of_boundaryExtensions q k
      (boundaryExtensions_transverseAd (fun _ => exists_projectiveCoverModel hY)
        (fun _ => boundaryNondegeneracy hY))
  have h₂ : transverseAdSimplexMap q k Y =
      transverseSingularData q k Y ≫ (thomSingularDataIso q k Y).hom := rfl
  have : IsIso (shiftedSetChainMap (thomSingularDataIso q k Y).hom (k:ℤ)) :=
    ⟨shiftedSetChainMap (thomSingularDataIso q k Y).inv (k:ℤ),
      by rw [← shiftedSetChainMap_comp, Iso.hom_inv_id, shiftedSetChainMap_id],
      by rw [← shiftedSetChainMap_comp, Iso.inv_hom_id, shiftedSetChainMap_id]⟩
  rw [h₂, shiftedSetChainMap_comp]
  exact quasiIso_comp (transverseAdSingularMap q k Y) _

theorem exists_classifyingRetract_of_contractible (Y : Type) [TopologicalSpace Y]
    [ContractibleSpace Y] :
    ∃ (G : Type) (_ : Group G) (ψ : C(RealizationModel (groupNerve G), Y))
      (c : C(Y, RealizationModel (groupNerve G))), (ψ.comp c).Homotopic (ContinuousMap.id Y) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  exact ⟨PUnit, inferInstance, ContinuousMap.const _ y,
    ContinuousMap.const _ (universalGroupProjection PUnit (universalBaseVertex PUnit)), hy.symm⟩

theorem exists_classifyingRetract_classifyingSpace (G : Type) [Group G] :
    ∃ (G' : Type) (_ : Group G') (ψ : C(RealizationModel (groupNerve G'), classifyingSpace G))
      (c : C(classifyingSpace G, RealizationModel (groupNerve G'))),
      (ψ.comp c).Homotopic (ContinuousMap.id (classifyingSpace G)) := by
  refine ⟨G, inferInstance, (realizationModelIso (groupNerve G)).inv.hom,
    (realizationModelIso (groupNerve G)).hom.hom, ?_⟩
  have h : (realizationModelIso (groupNerve G)).inv.hom.comp
      (realizationModelIso (groupNerve G)).hom.hom = ContinuousMap.id (classifyingSpace G) :=
    congrArg TopCat.Hom.hom (realizationModelIso (groupNerve G)).hom_inv_id
  exact h ▸ ContinuousMap.Homotopic.refl _

theorem quasiIso_transverseAdSimplexMap_point (q k : ℕ) :
    QuasiIso (shiftedSetChainMap (transverseAdSimplexMap q k PUnit) (k:ℤ)) :=
  quasiIso_transverseAdSimplexMap q k PUnit (exists_classifyingRetract_of_contractible PUnit)

theorem quasiIso_transverseAdSimplexMap_classifyingSpace (q k : ℕ) (G : Type) [Group G] :
    QuasiIso (shiftedSetChainMap (transverseAdSimplexMap q k (classifyingSpace G)) (k:ℤ)) :=
  quasiIso_transverseAdSimplexMap q k _ (exists_classifyingRetract_classifyingSpace G)

theorem quasiIso_transverseAdSimplexMap_borelOrbit (q k : ℕ) (G : Type) [Group G]
    (K : (Orbit.TrivialOrbits G).FullSubcategory) :
    QuasiIso (shiftedSetChainMap
      (transverseAdSimplexMap q k (borelOrbitSpace G (G ⧸ K.obj.subgroup))) (k:ℤ)) := by
  have := borelOrbitSpace_contractible G K
  exact quasiIso_transverseAdSimplexMap q k _ (exists_classifyingRetract_of_contractible _)

end Novikov
