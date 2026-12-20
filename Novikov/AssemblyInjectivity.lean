module

public import Novikov.AssemblySpectrumMap
public import Novikov.OrbitSpectrumAugmentation
public import Novikov.FreeOrbitRationalCoefficients
public import Novikov.StableSymmetricSignature

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace Novikov

variable (G : Type) [Group G]

theorem actualAssemblyMap_bijective_iff (j : ℤ) :
    (∃ D : AssemblySpectrumData G, Function.Bijective (D.assemblyMap j)) ↔
      Function.Bijective ((actualAssemblySpectrumData strictProjectiveAdTransport G).assemblyMap j) := by
  constructor
  · rintro ⟨D, hD⟩
    have e : D = actualAssemblySpectrumData strictProjectiveAdTransport G := assemblySpectrumData_unique G _ _
    subst D
    exact hD
  · exact fun h => ⟨actualAssemblySpectrumData strictProjectiveAdTransport G, h⟩

variable (h : ∀ k, Function.Bijective (regularOrbitHurewicz G k))

include h in
theorem freeOrbitAugmentation_quasiIso (K : (Orbit.TrivialOrbits G).FullSubcategory) :
    QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup)
      strictProjectiveAdTransport) :=
  freeOrbitStableAugmentation_quasiIso_of_span strictProjectiveAdTransport
    ((1:G) : G ⧸ K.obj.subgroup) (trivialOrbit_free G _ K.property)
    (regularOrbitVertexSpan_eq_top G h)

def assembledHigherSignature {d : ℕ} (M : ClosedOrientedManifold d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i)) (f : M.space ⟶ classifyingSpace G) :=
  assemblyGeometricLHomologyClass strictProjectiveAdTransport G (freeOrbitAugmentation_quasiIso G h)
    (regularOrbitCoefficientIso G h) M L f

theorem higherSignatures_eq_of_symmetricSignature_comparison
    {d : ℕ} (M M' : ClosedOrientedManifold d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ)
    (f : M.space ⟶ classifyingSpace G)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (L' : ∀ i : ℕ, rationalCohomology M'.space (4*i))
    (hA : ∃ D : AssemblySpectrumData G, Function.Bijective (D.assemblyMap (d:ℤ)))
    (hM : assembledHigherSignature G h M L f = complexSymmetricSignatureStableClass M f)
    (hM' : assembledHigherSignature G h M' L' (TopCat.ofHom ψ.toFun ≫ f) =
      complexSymmetricSignatureStableClass M' (TopCat.ofHom ψ.toFun ≫ f))
    (i : ℕ) (hi : 4*i ≤ d) (x : rationalCohomology (classifyingSpace G) (d-4*i)) :
    cupCharacteristicNumber M' (TopCat.ofHom ψ.toFun ≫ f) (d-4*i) (4*i) (by omega) x (L' i) =
      cupCharacteristicNumber M f (d-4*i) (4*i) (by omega) x (L i) := by
  exact higherSignatures_eq_of_assembledGeometricLHomologyClass_eq strictProjectiveAdTransport G
    (freeOrbitAugmentation_quasiIso G h) (regularOrbitCoefficientIso G h)
    M' M L' L (TopCat.ofHom ψ.toFun ≫ f) f
    ((actualAssemblyMap_bijective_iff G d).mp hA).injective
    (hM'.trans ((complexSymmetricSignatureStableClass_natural ψ hψ).trans hM.symm)) i hi x

end Novikov
