module

public import Novikov.ManifoldCollarDuality
public import Novikov.RelativeBoundaryCap
public import Novikov.MetabolicIntersection

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace HomologicalComplex
open scoped Classical Topology

namespace Novikov

variable {k : ℕ} (M : ClosedOrientedManifold.{0} (4*k))
variable {X : TopCat.{0}} [CompactSpace X] [T2Space X] {A : Set X} (hA : IsClosed A)
variable (C : ManifoldCollar X A) [ChartedSpace (Fin (4*k+1) → ℝ) (↥(Aᶜ))]
variable (e : M.space ≃ₜ A) (z : (relativeSingularComplex A).homology (4*k+1))

abbrev fillingInclusion : M.space ⟶ X := TopCat.ofHom (e : ContinuousMap M.space A) ≫ singularSubspaceIncl A

def fillingLagrangian : Submodule ℚ (rationalCohomology M.space (2*k)) := LinearMap.range (rationalCohomologyMap (fillingInclusion M e) (2*k))

omit [CompactSpace X] [T2Space X] [ChartedSpace (Fin (4*k+1) → ℝ) (↥(Aᶜ))] in
set_option backward.isDefEq.respectTransparency false in
theorem fillingIntersection_pairing (hboundary : relativeBoundaryHomology A (4*k) z = rationalHomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (4*k) M.rationalFundamentalClass)
    (a : rationalCohomology X (2*k)) (b : rationalCohomology (TopCat.of A) (2*k)) :
    rationalIntersectionForm M (2*k) (by omega) (rationalCohomologyMap (fillingInclusion M e) (2*k) a)
      (rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (2*k) b) =
        (-1 : ℚ)^(2*k) * a (relativeCapProduct A (2*k) (2*k+1) (4*k+1) (by omega) z (relativeBoundaryCohomology A (2*k) b)) := by
  unfold fillingInclusion
  rw [show rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap M.space A) ≫ singularSubspaceIncl A) (2*k) a =
    rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (2*k) (rationalCohomologyMap (singularSubspaceIncl A) (2*k) a) from by ext x; simp only [rationalCohomologyMap_apply,rationalHomologyMap_comp,LinearMap.comp_apply]]
  change rationalCupProduct M.space (2*k) (2*k) (4*k) (by omega)
    (rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (2*k) (rationalCohomologyMap (singularSubspaceIncl A) (2*k) a))
    (rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (2*k) b) M.rationalFundamentalClass = _
  rw [←rationalCupProduct_pullback,rationalCohomologyMap_apply,←hboundary]
  exact (relativeBoundaryCap_pairing_at A (2*k) (2*k) (4*k) (by omega) z a b).symm

include C in
set_option backward.isDefEq.respectTransparency false in
theorem fillingLagrangian_self_orthogonal
    (hz : ∀ x : ↥(Aᶜ), (relativeOrientationOnInterior A hA z).value ({x} : Compacts (↥(Aᶜ))) ≠ 0)
    (hboundary : relativeBoundaryHomology A (4*k) z = rationalHomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (4*k) M.rationalFundamentalClass) :
    (rationalIntersectionForm M (2*k) (by omega)).orthogonal (fillingLagrangian M e) = fillingLagrangian M e := by
  let m := 2*k
  let L := fillingLagrangian M e
  let B := rationalIntersectionForm M m (by dsimp [m]; omega)
  let E := rationalCohomologyEquivOfHomotopy (X := M.space) (Y := TopCat.of A) e.toHomotopyEquiv m
  have hP := (C.relativePoincareLefschetz hA z hz m (m+1) (by dsimp [m]; omega)).injective
  have hE (b : rationalCohomology (TopCat.of A) m) : E b = rationalCohomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) m b := rfl
  have hcomp (a : rationalCohomology X m) : rationalCohomologyMap (fillingInclusion M e) m a = E (rationalCohomologyMap (singularSubspaceIncl A) m a) := by
    rw [hE]
    ext x
    simp only [fillingInclusion,rationalCohomologyMap_apply,rationalHomologyMap_comp,LinearMap.comp_apply]
  have hpair (a : rationalCohomology X m) (b : rationalCohomology (TopCat.of A) m) :
      B (rationalCohomologyMap (fillingInclusion M e) m a) (E b) = (-1 : ℚ)^m * a (relativeCapProduct A m (m+1) (4*k+1) (by dsimp [m]; omega) z (relativeBoundaryCohomology A m b)) :=
    fillingIntersection_pairing M e z hboundary a b
  change B.orthogonal L = L
  ext v
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hv
    obtain ⟨b,rfl⟩ := E.surjective v
    have hcap : relativeCapProduct A m (m+1) (4*k+1) (by dsimp [m]; omega) z (relativeBoundaryCohomology A m b) = 0 := by
      apply rationalHomology_eq_of_pairings_eq
      intro a
      have ha := hv _ (LinearMap.mem_range_self (rationalCohomologyMap (fillingInclusion M e) m) a)
      rw [hpair] at ha
      rw [map_zero]
      exact (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ (by norm_num))
    have hb : relativeBoundaryCohomology A m b = 0 := hP (hcap.trans (map_zero _).symm)
    have hm : b ∈ LinearMap.range (rationalCohomologyMap (singularSubspaceIncl A) m) := (relativeBoundaryCohomology_exact A m).symm ▸ LinearMap.mem_ker.mpr hb
    obtain ⟨a,rfl⟩ := hm
    exact ⟨a,hcomp a⟩
  · rintro ⟨a,rfl⟩ _ ⟨b,rfl⟩
    rw [hcomp a,hpair]
    have ha : rationalCohomologyMap (singularSubspaceIncl A) m a ∈ LinearMap.range (rationalCohomologyMap (singularSubspaceIncl A) m) := LinearMap.mem_range_self _ _
    rw [relativeBoundaryCohomology_exact A m] at ha
    rw [LinearMap.mem_ker.mp ha,map_zero,map_zero,mul_zero]

include C in
set_option backward.isDefEq.respectTransparency false in
theorem intersectionWittClass_boundary
    (hz : ∀ x : ↥(Aᶜ), (relativeOrientationOnInterior A hA z).value ({x} : Compacts (↥(Aᶜ))) ≠ 0)
    (hboundary : relativeBoundaryHomology A (4*k) z = rationalHomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (4*k) M.rationalFundamentalClass) :
    intersectionWittClass M = 0 := by
  let := M.rationalCohomology_finiteDimensional (2*k)
  exact hermitianDataOfBilinForm_metabolic (rationalIntersectionForm M (2*k) (by omega)) (Module.finBasis ℚ _)
    (rationalIntersectionForm_nondegenerate M (2*k) (by omega)) (rationalIntersectionForm_symmetric M) (fillingLagrangian M e)
      (fillingLagrangian_self_orthogonal M hA C e z hz hboundary)

include C in
theorem ordinarySignature_boundary
    (hz : ∀ x : ↥(Aᶜ), (relativeOrientationOnInterior A hA z).value ({x} : Compacts (↥(Aᶜ))) ≠ 0)
    (hboundary : relativeBoundaryHomology A (4*k) z = rationalHomologyMap (TopCat.ofHom (e : ContinuousMap M.space A)) (4*k) M.rationalFundamentalClass) :
    ordinarySignature M = 0 := by
  unfold ordinarySignature
  rw [intersectionWittClass_boundary M hA C e z hz hboundary,map_zero,map_zero]

end Novikov
