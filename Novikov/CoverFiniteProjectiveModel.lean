module

public import Novikov.FiniteProjectiveModel
public import Novikov.FiniteDominationBounded

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Representation HomologicalComplex
open scoped Classical Simplicial

namespace Novikov

variable {G : Type} [Group G]

abbrev coverModuleFunctor := (Rep.equivalenceModuleMonoidAlgebra (k:=ℚ) (G:=G)).functor
instance coverModuleFunctor_additive : (coverModuleFunctor (G:=G)).Additive where
  map_add {_ _} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

abbrev coverGroupRingChains {X : TopCat} (f : X ⟶ classifyingSpace G) :=
  (coverModuleFunctor (G:=G)).mapHomologicalComplex (.down ℕ) |>.obj (equivariantSimplicialComplex (classifyingCoverSingularAction f))

theorem coverModuleFiniteProjectiveModel {n : ℕ} (M : ClosedOrientedManifold n)
    (f : M.space ⟶ classifyingSpace G) :
    ∃ D : ChainComplex (ModuleCat (MonoidAlgebra ℚ G)) ℕ,
      Nonempty (HomotopyEquiv D (coverGroupRingChains f)) ∧
      (∀ q, Projective (D.X q)) ∧ (∀ q, n<q → IsZero (D.X q)) ∧
      (∀ q, Module.Finite (MonoidAlgebra ℚ G) (D.X q)) := by
  let P := classifyingCoverSingularFreeOrbit f
  let z := M.fundamentalFreeCycle
  let E := Rep.equivalenceModuleMonoidAlgebra (k:=ℚ) (G:=G)
  let F := faceSupportCoverChain P n z
  let C := equivariantSimplicialComplex (classifyingCoverSingularAction f)
  let C' := (E.functor.mapHomologicalComplex (.down ℕ)).obj C
  let F' := (E.functor.mapHomologicalComplex (.down ℕ)).obj F
  have hF (q : ℕ) : Module.Finite (MonoidAlgebra ℚ G) (F'.X q) := by
    obtain ⟨e⟩ := faceSupportCoverFree P n z q
    let v := E.functor.mapIso e
    have he : Module.Finite (MonoidAlgebra ℚ G) (E.functor.obj (Rep.free ℚ G
        {x : (TopCat.toSSet.obj M.space) _⦋q⦌ // x∈simplexFaceSupport n z q})) := by
      change Module.Finite (MonoidAlgebra ℚ G) (Representation.free ℚ G _).asModule
      exact Module.Finite.of_basis (Representation.freeAsModuleBasis ℚ G _)
    exact moduleFinite_of_iso v he
  have hC (q : ℕ) : Projective (C'.X q) :=
    (E.map_projective_iff _).mpr (orbitChain_projective P q)
  have hFzero (q : ℕ) (hq : n<q) : IsZero (F'.X q) :=
    E.functor.map_isZero (faceSupportCoverZero P n z q hq)
  obtain ⟨g,⟨hg⟩⟩ := chainFiniteDomination_cover M f
  let g' : C' ⟶ F' := (E.functor.mapHomologicalComplex (.down ℕ)).map g
  let i' : F' ⟶ C' := (E.functor.mapHomologicalComplex (.down ℕ)).map (faceSupportCoverInclusion P n z)
  let _ : E.functor.Additive := coverModuleFunctor_additive
  have hh := E.functor.mapHomotopy hg.symm
  rw [(E.functor.mapHomologicalComplex (.down ℕ)).map_id,
    (E.functor.mapHomologicalComplex (.down ℕ)).map_comp] at hh
  let K := boundedDominatedChain g' i' hh n
  let e := boundedDominatedChainEquiv g' i' hh n hFzero
  let HD : ChainDomination C' F' := ⟨g',i',hh⟩
  have hk : ∀ q, Projective (K.X q) := boundedDominatedChain_projective g' i' hh n hFzero hC
  have hkzero : ∀ q, n<q → IsZero (K.X q) := boundedDominatedChain_zero g' i' hh n hFzero
  obtain ⟨D,⟨e'⟩,hp,hb,hfinite⟩ := finiteProjectiveModel_of_bounded_domination (HD.transport e) n hF hk hkzero
  exact ⟨D,⟨e'.trans e⟩,hp,hb,hfinite⟩

end Novikov
