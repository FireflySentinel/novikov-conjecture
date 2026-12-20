module

public import Novikov.EuclideanRelativeBall
public import Novikov.CompactSupportOpenNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

omit [NormedSpace ℝ E] [ProperSpace E] in
lemma compactSubsetClosedBall (K : Set E) (hK : IsCompact K) : ∃ R : ℝ, 0 ≤ R ∧ K ⊆ Metric.closedBall 0 R := by
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : E)
  exact ⟨R,hR.le,hKR⟩

omit [NormedSpace ℝ E] [ProperSpace E] in
lemma radialOutsideBall_eq_compl (R : ℝ) : radialOutsideBall E R = (Metric.closedBall (0:E) R)ᶜ := by
  ext x
  change R < ‖x‖ ↔ x ∉ Metric.closedBall 0 R
  rw [Metric.mem_closedBall,dist_zero_right,not_le]

omit [NormedSpace ℝ E] [ProperSpace E] in
lemma radialPuncture_eq_compl : radialPuncture E = ({0} : Set E)ᶜ := rfl

omit [ProperSpace E] in
set_option backward.isDefEq.respectTransparency false in
theorem cohomologySingletonToClosedBall_isIso (R : ℝ) (hR : 0≤R) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (relativeSupportCochainMap (X := TopCat.of E) {0} (Metric.closedBall 0 R) (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hR))) n) := by
  let A : Set (TopCat.of E) := Metric.closedBall 0 R
  let K : Set (TopCat.of E) := {0}
  have hKA : K ⊆ A := Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hR)
  have ha : Aᶜ = radialOutsideBall E R := (radialOutsideBall_eq_compl E R).symm
  have hk : Kᶜ = radialPuncture E := rfl
  suffices hq : ∀ (A' K' : Set (TopCat.of E)) (h₁ : A' = radialOutsideBall E R) (h₂ : K' = radialPuncture E) (h : A' ⊆ K'),
      QuasiIso (dualRationalChainMap (relativePairComplexMap (𝟙 (TopCat.of E)) A' K' h)) by
    have : QuasiIso (relativeSupportCochainMap K A hKA) := hq Aᶜ Kᶜ ha hk (Set.compl_subset_compl.mpr hKA)
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance
  intro A' K' h₁ h₂ h
  subst A'; subst K'
  exact dualRationalChainMap_quasiIso _ (relativeOutsideClosedBall_quasiIso E R hR)

set_option backward.isDefEq.respectTransparency false in
theorem compactRelativeSingletonCohomology_bijective (n : ℕ) :
    Function.Bijective (compactRelativeCohomologyMap (X := TopCat.of E) {0} isCompact_singleton n) := by
  let X := TopCat.of E
  let K₀ : Set X := {0}
  have hK₀ : IsCompact K₀ := isCompact_singleton
  let hmap := compactRelativeCohomologyMap (X := X) K₀ hK₀ n
  constructor
  · apply (injective_iff_map_eq_zero hmap.hom).mpr
    intro a ha
    obtain ⟨K,hK,h₀,hz⟩ := compactRelativeCohomology_eventually_zero K₀ hK₀ n a ha
    obtain ⟨R,hR,hKR⟩ := compactSubsetClosedBall E K hK
    let L : Set X := Metric.closedBall 0 R
    have h₀L : K₀ ⊆ L := Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hR)
    have hRiso := cohomologySingletonToClosedBall_isIso E R hR n
    apply ((ConcreteCategory.isIso_iff_bijective _).mp hRiso).injective
    rw [map_zero]
    have hc : relativeSupportCochainMap K₀ K h₀ ≫ relativeSupportCochainMap K L hKR = relativeSupportCochainMap K₀ L h₀L := by
      ext i : 1
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      change Module.Dual ℚ (relativeSingularDegree K₀ᶜ i) at φ
      apply LinearMap.ext
      intro c
      change φ (relativePairDegreeMap (𝟙 X) Kᶜ K₀ᶜ i (relativePairDegreeMap (𝟙 X) Lᶜ Kᶜ i c)) =
        φ (relativePairDegreeMap (𝟙 X) Lᶜ K₀ᶜ i c)
      rw [←basisProjection_retract (singularInside Lᶜ i) c,
        relativePairDegreeMap_id_project _ _ (Set.compl_subset_compl.mpr hKR),
        relativePairDegreeMap_id_project _ _ (Set.compl_subset_compl.mpr h₀),
        relativePairDegreeMap_id_project _ _ (Set.compl_subset_compl.mpr h₀L)]
    have he := congrArg (fun f => HomologicalComplex.homologyMap f n) hc
    rw [HomologicalComplex.homologyMap_comp] at he
    have hev := ConcreteCategory.congr_hom he a
    change HomologicalComplex.homologyMap (relativeSupportCochainMap K L hKR) n
      (HomologicalComplex.homologyMap (relativeSupportCochainMap K₀ K h₀) n a) =
        HomologicalComplex.homologyMap (relativeSupportCochainMap K₀ L h₀L) n a at hev
    rw [hz,map_zero] at hev
    exact hev.symm
  · intro a
    obtain ⟨K,hK,b,hb⟩ := compactlySupportedCohomology_relative_surjective X n a
    obtain ⟨R,hR,hKR⟩ := compactSubsetClosedBall E K hK
    let L : Set X := Metric.closedBall 0 R
    have h₀L : K₀ ⊆ L := Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hR)
    have hL : IsCompact L := isCompact_closedBall _ _
    have hRiso := cohomologySingletonToClosedBall_isIso E R hR n
    obtain ⟨b₀,hb₀⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hRiso).surjective
      (HomologicalComplex.homologyMap (relativeSupportCochainMap K L hKR) n b)
    refine ⟨b₀,?_⟩
    have hcomp (J : Set X) (hJ : IsCompact J) (hJL : J ⊆ L) (c : relativeCohomology Jᶜ n) :
        compactRelativeCohomologyMap L hL n (HomologicalComplex.homologyMap (relativeSupportCochainMap J L hJL) n c) = compactRelativeCohomologyMap J hJ n c := by
      have hr := congrArg (fun f => HomologicalComplex.homologyMap f n) (relativeSupportCochainMap_compatible J L hJ hL hJL)
      rw [HomologicalComplex.homologyMap_comp] at hr
      exact ConcreteCategory.congr_hom hr c
    change compactRelativeCohomologyMap K₀ hK₀ n b₀ = a
    rw [←hcomp K₀ hK₀ h₀L b₀, hb₀, hcomp K hK hKR b, hb]

def compactRelativeSingletonCohomologyEquiv (n : ℕ) : relativeCohomology (X := TopCat.of E) ({0}ᶜ : Set E) n ≃ₗ[ℚ] compactlySupportedCohomology (TopCat.of E) n :=
  LinearEquiv.ofBijective (compactRelativeCohomologyMap (X := TopCat.of E) {0} isCompact_singleton n).hom (compactRelativeSingletonCohomology_bijective E n)

end Novikov
