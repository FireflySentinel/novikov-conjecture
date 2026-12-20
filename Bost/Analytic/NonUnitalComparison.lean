module

public import Bost.Analytic.RelativeK
public import Bost.Analytic.UnitizedAlgebraMap

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open WithLp Topology

namespace Bost.Analytic

section UnitizedComparison

variable {𝕜 : Type} [RCLike 𝕜] {E R : Type*}
    [NonUnitalNormedRing E] [NonUnitalNormedRing R]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 R]
    [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]

def unitizationCoordinates (E : Type*) [NonUnitalNormedRing E] [NormedSpace 𝕜 E] :
    BanachUnitization 𝕜 E ≃ₜ 𝕜 × E :=
  (uniformEquiv_unitization_addEquiv_prod 𝕜 E).toHomeomorph.trans (homeomorphProd 1 𝕜 E)

variable (f : E →ₙₐ[𝕜] R)

theorem continuous_unitizedComparison (hf' : Continuous f) :
    Continuous (unitizedComparison f) := by
  have hc : (unitizationCoordinates R) ∘ unitizedComparison f =
      fun x => ((unitizationCoordinates E x).1, f (unitizationCoordinates E x).2) := by
    funext x
    exact congrArg Unitization.toProd (unitizedComparison_apply f x)
  apply (unitizationCoordinates R).isEmbedding.continuous_iff.mpr
  rw [hc]
  exact (unitizationCoordinates E).continuous.fst.prodMk
    (hf'.comp (unitizationCoordinates E).continuous.snd)

omit f in
theorem continuous_unitizedComparison_family {X : Type*} [TopologicalSpace X]
    (f : X → E →ₙₐ[𝕜] R) (hf : Continuous fun z : X × E => f z.1 z.2) :
    Continuous fun z : X × BanachUnitization 𝕜 E => unitizedComparison (f z.1) z.2 := by
  apply (unitizationCoordinates R).isEmbedding.continuous_iff.mpr
  have he : (unitizationCoordinates R) ∘
      (fun z : X × BanachUnitization 𝕜 E => unitizedComparison (f z.1) z.2) =
        fun z => ((unitizationCoordinates E z.2).1, f z.1 (unitizationCoordinates E z.2).2) := by
    funext z
    exact congrArg Unitization.toProd (unitizedComparison_apply (f z.1) z.2)
  rw [he]
  have hc := (unitizationCoordinates E).continuous.comp
    (continuous_snd : Continuous fun z : X × BanachUnitization 𝕜 E => z.2)
  exact hc.fst.prodMk (hf.comp (continuous_fst.prodMk hc.snd))

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] (hc : Continuous f)

def unitizedComparisonContinuous : BanachUnitization 𝕜 E →A[𝕜] BanachUnitization 𝕜 R :=
  ⟨unitizedComparison f, continuous_unitizedComparison f hc⟩

theorem nonUnitalKComparison_square (j : ℤ) :
    (TopK.map (scalarQuotient 𝕜 (I := R)) j).comp
      (TopK.map (unitizedComparisonContinuous f hc) j) =
    (AddMonoidHom.id _).comp (TopK.map (scalarQuotient 𝕜 (I := E)) j) := by
  have he : (scalarQuotient 𝕜 (I := R)).comp (unitizedComparisonContinuous f hc) =
      scalarQuotient 𝕜 (I := E) :=
    ContinuousAlgHom.ext (unitizedComparison_square f)
  rw [← TopK.map_comp, he, AddMonoidHom.id_comp]

def nonUnitalKComparisonMap (j : ℤ) :
    NonUnitalK 𝕜 (I := E) j →+ NonUnitalK 𝕜 (I := R) j :=
  kernelMap _ _ (TopK.map (unitizedComparisonContinuous f hc) j) (AddMonoidHom.id _)
    (nonUnitalKComparison_square f hc j)

end UnitizedComparison

end Bost.Analytic
