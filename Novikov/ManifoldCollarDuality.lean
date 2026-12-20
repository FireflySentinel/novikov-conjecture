module

public import Novikov.ManifoldCollar
public import Novikov.RelativeCompactDuality

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HomologicalComplex
open scoped Classical Topology

namespace Novikov

namespace ManifoldCollar

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X] {A : Set X} (C : ManifoldCollar X A)

def core : Compacts (↥(Aᶜ)) :=
  subspaceCompact Aᶜ ⟨(C.neighborhood 1)ᶜ,(C.open_initial.isClosed_compl).isCompact⟩
    (Set.compl_subset_compl.mpr (C.boundary_subset_neighborhood 1 zero_lt_one))

omit [T2Space X] in
lemma core_ambient : (ambientCompact Aᶜ C.core : Set X) = (C.neighborhood 1)ᶜ := by
  unfold core
  rw [ambientCompact_subspaceCompact]
  rfl

omit [CompactSpace X] [T2Space X] in
set_option backward.isDefEq.respectTransparency false in
lemma neighborhood_subspaceHomology_bijective (t : ℝ) (ht : 0<t) (hAB : A ⊆ C.neighborhood t) (n : ℕ) :
    Function.Bijective (rationalHomologyMap (X := TopCat.of A) (Y := TopCat.of (C.neighborhood t))
      (relativePairSubspaceMap (𝟙 X) A (C.neighborhood t) hAB) n) := by
  have he : relativePairSubspaceMap (𝟙 X) A (C.neighborhood t) hAB = TopCat.ofHom (C.neighborhoodHomotopyEquiv t ht).toFun := rfl
  rw [he]
  exact (rationalHomologyEquivOfHomotopy (X := TopCat.of A) (Y := TopCat.of (C.neighborhood t)) (C.neighborhoodHomotopyEquiv t ht) n).bijective

omit [CompactSpace X] [T2Space X] in
set_option backward.isDefEq.respectTransparency false in
theorem neighborhood_pair_quasiIso (t : ℝ) (ht : 0<t) (B : Set X) (h : B=C.neighborhood t) (hAB : A ⊆ B) :
    QuasiIso (relativePairComplexMap (𝟙 X) A B hAB) := by
  subst B
  apply relativePairComplexMap_quasiIso_of_bijective
  · intro n
    rw [rationalHomologyMap_id]
    exact Function.bijective_id
  · exact C.neighborhood_subspaceHomology_bijective t ht hAB

omit [T2Space X] in
set_option backward.isDefEq.respectTransparency false in
theorem core_pair_quasiIso : QuasiIso (boundaryCompactChainMap A C.core) := by
  have hB : (ambientCompact Aᶜ C.core : Set X)ᶜ = C.neighborhood 1 := by rw [C.core_ambient,compl_compl]
  exact C.neighborhood_pair_quasiIso 1 zero_lt_one _ hB (boundary_avoids_compact A C.core)

include C in
omit [CompactSpace X] [T2Space X] in
set_option backward.isDefEq.respectTransparency false in
theorem interiorHomology_bijective (n : ℕ) : Function.Bijective (rationalHomologyMap (X := TopCat.of (Aᶜ : Set X)) (Y := X) (singularSubspaceIncl Aᶜ) n) :=
  (rationalHomologyEquivOfHomotopy (X := TopCat.of (Aᶜ : Set X)) (Y := X) C.interiorHomotopyEquiv n).bijective

include C in
set_option backward.isDefEq.respectTransparency false in
theorem relativePoincareLefschetz (hA : IsClosed A) {d : ℕ} [ChartedSpace (Fin d → ℝ) (↥(Aᶜ))]
    (z : (relativeSingularComplex A).homology d) (hz : ∀ x : ↥(Aᶜ), (relativeOrientationOnInterior (X := X) A hA z).value ({x} : Compacts (↥(Aᶜ))) ≠ 0)
    (p q : ℕ) (h : p+q=d) : Function.Bijective (relativeCapProduct (X := X) A p q d h z) := by
  have hC := compactToBoundaryCohomology_surjective_of_iso A hA C.core C.core_pair_quasiIso q
  have hD := (chartedSpace_hasCompactDuality d (TopCat.of (Aᶜ : Set X)) (relativeOrientationOnInterior (X := X) A hA z) hz).1 p q h
  have hH := C.interiorHomology_bijective p
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨b,rfl⟩ := hC a
    rw [compactToBoundaryCohomology_cap A hA z p q h b] at ha
    have hb : compactSupportCap (X := TopCat.of (Aᶜ : Set X)) (relativeOrientationOnInterior (X := X) A hA z) p q h b = 0 := hH.injective (ha.trans (map_zero _).symm)
    have hzero : b=0 := hD.injective (hb.trans (map_zero _).symm)
    rw [hzero,map_zero]
  · intro w
    obtain ⟨v,rfl⟩ := hH.surjective w
    obtain ⟨b,rfl⟩ := hD.surjective v
    exact ⟨compactToBoundaryCohomology A hA q b,compactToBoundaryCohomology_cap A hA z p q h b⟩

end ManifoldCollar

end Novikov
