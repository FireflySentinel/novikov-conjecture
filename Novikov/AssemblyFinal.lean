module

public import Novikov.AssemblyTheorem
public import Novikov.AssemblyConeExact
public import Novikov.AssemblyConeOddShift
public import Novikov.AssemblyConeDegreeOne
public import Novikov.AssemblyConeMonodromy

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace Novikov.Banach

theorem coneCofiber_bijective_one (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]
    [CompleteSpace D] :
    Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) 1) :=
  coneCofiber_bijective_one_of_monodromy D (coneKernelMonodromy D) (coneKernelMonodromy_bijective D)
    (fun a T HT => coneKernelMonodromy_val D a T HT (kernelFormClass D a).property)

end Novikov.Banach

namespace Novikov

theorem assembly_of_degreeOne
    (h : ∀ (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
      [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D],
      Function.Bijective (homologyMap (Banach.stableBanachExtensionCofiberMap (Banach.coneEnd D)) 1))
    (G : Type) [Group G] [Countable G] (j : ℤ) :
    ∃ D : AssemblySpectrumData G, Function.Bijective (D.assemblyMap j) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact assembly_of_coneExact G (fun K => KK.coefficientConeExact_of_oddCrossedCone K
    (fun _ m => Banach.coneCofiber_bijective_odd _ (h _) m)) j

theorem assembly (G : Type) [Group G] [Countable G] (j : ℤ) :
    ∃ D : AssemblySpectrumData G, Function.Bijective (D.assemblyMap j) :=
  assembly_of_degreeOne (fun D => Banach.coneCofiber_bijective_one D) G j

end Novikov
