module

public import Novikov.FreeOrbitStableComparison
public import Novikov.StableRationalHurewicz
public import Novikov.RelativeAssemblyConstant

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace Novikov

open AdditiveAdjoint

variable (G : Type) [Group G]

abbrev regularOrbitHurewicz (k : ℤ) :=
  canonicalStableRationalHurewicz (algebraicAdjointData G G) karoubiComplexUniqueHalf
    (algebraicTransportImaginary G G) k

variable (h : ∀ k, Function.Bijective (regularOrbitHurewicz G k))

include h in
theorem regularOrbitVertexSpan_eq_top (k : ℤ) :
    stableVertexSpan (algebraicAdjointData G G) k = ⊤ := by
  rw [← canonicalStableRationalHurewicz_range _ karoubiComplexUniqueHalf
    (algebraicTransportImaginary G G)]
  exact LinearMap.range_eq_top.mpr (h k).surjective

def regularOrbitCoefficientIso (q : ℤ) :
    (algebraicTransportProjectiveChains G G).homology q ≅ augmentationModule G q := by
  rw [← neg_neg q]
  exact (LinearEquiv.ofBijective (regularOrbitHurewicz G (-q)) (h (-q))).symm.toModuleIso

end Novikov
