module

public import NovikovDefinitions.RationalSpectrumBar
public import NovikovDefinitions.OrbitProjectiveSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Novikov

abbrev AssemblyChainComplex := ChainComplex (ModuleCat.{1} ℚ) ℤ

variable (G : Type) [Group G]

def orbitAssemblyCocone (F : Orbit G ⥤ AssemblyChainComplex) :
    (Orbit.FiniteOrbits G).ι ⋙ F ⟶
      (Functor.const (Orbit.FiniteOrbits G).FullSubcategory).obj (F.obj (Orbit.terminal G)) where
  app K := F.map (Orbit.terminalIsTerminal.from K.obj)
  naturality K L f := by
    let t := Orbit.terminalIsTerminal (G:=G)
    change F.map f.hom ≫ F.map (t.from L.obj)=F.map (t.from K.obj) ≫ 𝟙 _
    have ht : f.hom ≫ t.from L.obj = t.from K.obj := t.hom_ext _ _
    exact (F.map_comp f.hom (t.from L.obj)).symm.trans
      ((congrArg F.map ht).trans (Category.comp_id _).symm)

def orbitAssemblyChainMap (F : Orbit G ⥤ AssemblyChainComplex) :=
  rationalSpectrumBarAugmentation ((Orbit.FiniteOrbits G).ι ⋙ F) (orbitAssemblyCocone G F)

abbrev algebraicAssemblySpectrum (K : Orbit G) : AssemblyChainComplex :=
  canonicalProjectiveStableChains (algebraicAdjointData G (G ⧸ K.subgroup))

abbrev completedAssemblySpectrum (K : Orbit G) : AssemblyChainComplex :=
  canonicalProjectiveStableChains
    (transportAdjointData (S := G ⧸ K.subgroup) (AlgebraicTransport.trivialAction (G := G)))

abbrev groupAlgebraAssemblySpectrum : AssemblyChainComplex :=
  canonicalProjectiveStableChains (singleObjAdjointData (L1GroupAlgebra G))

structure AssemblySpectrumDiagram (X : Orbit G → AssemblyChainComplex) where
  map : ∀ {K L : Orbit G}, (K ⟶ L) → (X K ⟶ X L)
  map_id : ∀ K, map (𝟙 K) = 𝟙 (X K)
  map_comp : ∀ {K L M : Orbit G} (f : K ⟶ L) (g : L ⟶ M), map (f ≫ g) = map f ≫ map g

def AssemblySpectrumDiagram.toFunctor {X : Orbit G → AssemblyChainComplex}
    (D : AssemblySpectrumDiagram G X) : Orbit G ⥤ AssemblyChainComplex where
  obj := X
  map := D.map
  map_id := D.map_id
  map_comp := D.map_comp

variable {G}

abbrev IsAlgebraicAssemblySpectrumMap {K L : Orbit G} (m : K ⟶ L)
    (f : algebraicAssemblySpectrum G K ⟶ algebraicAssemblySpectrum G L) : Prop :=
  IsCanonicalProjectiveStableMap (AlgebraicTransport.mapObjects m)
    (algebraicAdjointData G (G ⧸ K.subgroup)) (algebraicAdjointData G (G ⧸ L.subgroup))
    (fun _ => Subtype.ext rfl) f

abbrev IsCompletedAssemblySpectrumMap {K L : Orbit G} (m : K ⟶ L)
    (f : completedAssemblySpectrum G K ⟶ completedAssemblySpectrum G L) : Prop :=
  IsCanonicalProjectiveStableMap (TransportCategory.mapObjects (α := AlgebraicTransport.trivialAction) m)
    (transportAdjointData AlgebraicTransport.trivialAction)
    (transportAdjointData AlgebraicTransport.trivialAction)
    (fun _ => Subtype.ext rfl) f

abbrev IsAssemblySpectrumCompletion (K : Orbit G)
    (f : algebraicAssemblySpectrum G K ⟶ completedAssemblySpectrum G K) : Prop :=
  IsCanonicalProjectiveStableMap (AlgebraicTransport.completion (G := G) (S := G ⧸ K.subgroup))
    (algebraicAdjointData G (G ⧸ K.subgroup)) (transportAdjointData AlgebraicTransport.trivialAction)
    (fun a => Subtype.ext (map_star (groupRingCompletionStar G) a.val)) f

abbrev IsAssemblyTerminalSpectrumMap
    (f : completedAssemblySpectrum G (Orbit.terminal G) ⟶ groupAlgebraAssemblySpectrum G) : Prop :=
  IsCanonicalProjectiveStableMap (terminalTransportToRing G)
    (transportAdjointData AlgebraicTransport.trivialAction) (singleObjAdjointData (L1GroupAlgebra G))
    (fun _ => rfl) f

structure AssemblySpectrumData (G : Type) [Group G] where
  algebraic : AssemblySpectrumDiagram G (algebraicAssemblySpectrum G)
  completed : AssemblySpectrumDiagram G (completedAssemblySpectrum G)
  completion : algebraic.toFunctor G ⟶ completed.toFunctor G
  terminal : completedAssemblySpectrum G (Orbit.terminal G) ⟶ groupAlgebraAssemblySpectrum G
  algebraic_canonical : ∀ {K L : Orbit G} (f : K ⟶ L), IsAlgebraicAssemblySpectrumMap f (algebraic.map f)
  completed_canonical : ∀ {K L : Orbit G} (f : K ⟶ L), IsCompletedAssemblySpectrumMap f (completed.map f)
  completion_canonical : ∀ K, IsAssemblySpectrumCompletion K (completion.app K)
  terminal_canonical : IsAssemblyTerminalSpectrumMap terminal

namespace AssemblySpectrumData

variable (D : AssemblySpectrumData G)

abbrev finiteAlgebraic : (Orbit.FiniteOrbits G).FullSubcategory ⥤ AssemblyChainComplex :=
  (Orbit.FiniteOrbits G).ι ⋙ D.algebraic.toFunctor G

abbrev algebraicCocone :=
  orbitAssemblyCocone G (D.algebraic.toFunctor G)

def assemblyChainMap : rationalSpectrumBarTotal D.finiteAlgebraic ⟶ groupAlgebraAssemblySpectrum G :=
  rationalSpectrumBarAugmentation D.finiteAlgebraic D.algebraicCocone ≫
    D.completion.app (Orbit.terminal G) ≫ D.terminal

def assemblyMap (j : ℤ) :=
  homologyMap D.assemblyChainMap j

end AssemblySpectrumData

end Novikov
