module

public import Novikov.InducedOrbitBar
public import Novikov.OrbitProjectiveSpectrum
public import Novikov.RationalBarTotalAugmentation
public import NovikovDefinitions.Assembly

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost Opposite AlgebraicTopology TopologicalSpace

namespace Novikov

variable {G A : Type} [Group G] [NonUnitalCStarAlgebra A]
    (valid : StrictProjectiveAdTransport)
    (α : IsometricAction ℂ G A) [α.PreservesStar]

abbrev reducedOrbitRationalSpectrumAssembly :=
  orbitAssemblyChainMap G (reducedOrbitRationalSpectrumDiagram valid α)

variable (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar]

theorem inducedAssembly_of_spectrumHomology [Finite H]
    (h : ∀ n : ℤ, rationalSpectrumHomologyDiagram (reducedOrbitRationalSpectrumDiagram valid
      (inducedAction H β)) n ≅ reducedOrbitLQDiagram (inducedAction H β) n) :
    QuasiIso (reducedOrbitRationalSpectrumAssembly valid (inducedAction H β)) := by
  unfold reducedOrbitRationalSpectrumAssembly orbitAssemblyChainMap
  apply rationalSpectrumBarAugmentation_quasiIso_of_homologyBar
  intro n
  let F := (Orbit.FiniteOrbits G).ι ⋙ reducedOrbitRationalSpectrumDiagram valid (inducedAction H β)
  let E := inducedFiniteOrbitCoefficient H β n
  let c := rationalSpectrumHomologyCocone F
    (orbitAssemblyCocone G (reducedOrbitRationalSpectrumDiagram valid (inducedAction H β))) n
  let d := inducedFiniteOrbitCocone H β n
  let i := Functor.isoWhiskerLeft (Orbit.FiniteOrbits G).ι (h n)
  let t := (h n).app (Orbit.terminal G)
  have hnat (K : FiniteOrbitCategory (G:=G)) : c.app K ≫ t.hom=i.hom.app K ≫ d.app K :=
    (h n).hom.naturality (Orbit.terminalIsTerminal.from K.obj)
  have hh := moduleBarAugmentation_compare (rationalSpectrumHomologyDiagram F n) c
      E (𝟭 _) i.hom d t.hom hnat
  let e := (alternatingFaceMapComplex _).mapIso (moduleBarCoefficientIso i)
  change moduleBarAugmentation (rationalSpectrumHomologyDiagram F n) c ≫
      (ChainComplex.single₀ _).map t.hom = e.hom ≫ moduleBarAugmentation E d at hh
  have hq : QuasiIso (e.hom ≫ moduleBarAugmentation E d) :=
    quasiIso_comp e.hom (moduleBarAugmentation E d) (hφ':=inducedOrbitModuleBarAugmentation_quasiIso H β n)
  have hq' : QuasiIso (moduleBarAugmentation (rationalSpectrumHomologyDiagram F n) c ≫
      (ChainComplex.single₀ _).map t.hom) := by
    rw [hh]
    exact hq
  exact quasiIso_of_comp_right _ ((ChainComplex.single₀ _).map t.hom) (hφφ':=hq')

end Novikov
