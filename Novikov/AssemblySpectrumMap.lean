module

public import NovikovDefinitions.Assembly
public import Novikov.OrbitProjectiveSpectrum
public import Novikov.RationalSpectrumBarExact

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Novikov

variable (valid : StrictProjectiveAdTransport) (G : Type) [Group G]

abbrev completedProjectiveSpectrumDiagram :=
  transportOrbitProjectiveSpectrum valid (AlgebraicTransport.trivialAction (G := G))

abbrev finiteAlgebraicProjectiveSpectrum :=
  (Orbit.FiniteOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum valid G

def assemblyCompletionCocone :
    finiteAlgebraicProjectiveSpectrum valid G ⟶
      (Functor.const (Orbit.FiniteOrbits G).FullSubcategory).obj
        ((completedProjectiveSpectrumDiagram valid G).obj (Orbit.terminal G)) :=
  (finiteOrbitSpectrumCompletionIso valid G).hom ≫ orbitAssemblyCocone G (completedProjectiveSpectrumDiagram valid G)

abbrev properEquivariantProjectiveHomology (j : ℤ) :=
  (rationalSpectrumBarTotal (finiteAlgebraicProjectiveSpectrum valid G)).homology j

def assemblyCompletionChainMap :=
  rationalSpectrumBarAugmentation (finiteAlgebraicProjectiveSpectrum valid G) (assemblyCompletionCocone valid G)

def assemblyCompletionMap (j : ℤ) :=
  homologyMap (assemblyCompletionChainMap valid G) j

theorem assemblyCompletionChainMap_factor :
    assemblyCompletionChainMap valid G =
      rationalSpectrumBarNatMap (finiteOrbitSpectrumCompletionIso valid G).hom ≫
        orbitAssemblyChainMap G (completedProjectiveSpectrumDiagram valid G) := by
  exact (rationalSpectrumBarAugmentation_natural _ _).symm

theorem assemblyCompletion_quasiIso_of_completed
    (h : QuasiIso (orbitAssemblyChainMap G (completedProjectiveSpectrumDiagram valid G))) :
    QuasiIso (assemblyCompletionChainMap valid G) := by
  have hbar : QuasiIso (rationalSpectrumBarNatMap (finiteOrbitSpectrumCompletionIso valid G).hom) :=
    rationalSpectrumBarNatMap_quasiIso _ (fun _ => inferInstance)
  rw [assemblyCompletionChainMap_factor]
  infer_instance

def assemblySpectrumDiagramOfFunctor (F : Orbit G ⥤ AssemblyChainComplex) :
    AssemblySpectrumDiagram G F.obj where
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

def actualAssemblySpectrumData : AssemblySpectrumData G where
  algebraic := assemblySpectrumDiagramOfFunctor G (algebraicOrbitProjectiveSpectrum valid G)
  completed := assemblySpectrumDiagramOfFunctor G (completedProjectiveSpectrumDiagram valid G)
  completion := orbitSpectrumCompletion valid G
  terminal := (terminalTransportSpectrumIso valid G).hom
  algebraic_canonical f := projectiveStableMapOfValidity_spec _ _ _ (algebraicTransportObjectsAdjoint f)
    (valid _ _ _ (algebraicTransportObjectsAdjoint f))
  completed_canonical f := projectiveStableMapOfValidity_spec _ _ _ (transportObjectsAdjoint _ f)
    (valid _ _ _ (transportObjectsAdjoint _ f))
  completion_canonical _ := projectiveStableMapOfValidity_spec _ _ _ AlgebraicTransport.completion_adjoint
    (valid _ _ _ AlgebraicTransport.completion_adjoint)
  terminal_canonical := projectiveStableMapOfValidity_spec _ _ _ (terminalTransportToRing_adjoint G)
    (valid _ _ _ (terminalTransportToRing_adjoint G))

private theorem assemblySpectrumDiagram_ext {X : Orbit G → AssemblyChainComplex}
    {D E : AssemblySpectrumDiagram G X}
    (h : ∀ {K L : Orbit G} (f : K ⟶ L), D.map f=E.map f) : D=E := by
  cases D with
  | mk f fi fc =>
    cases E with
    | mk g gi gc =>
      have hfg : @f=@g := by
        funext K L m
        exact h m
      subst g
      rfl

theorem assemblySpectrumData_unique (D E : AssemblySpectrumData G) : D=E := by
  obtain ⟨a,b,c,t,ha,hb,hc,ht⟩ := D
  obtain ⟨a',b',c',t',ha',hb',hc',ht'⟩ := E
  have ea : a=a' := assemblySpectrumDiagram_ext G
    (fun f => canonicalProjectiveStableMap_ext _ _ _ (algebraicTransportObjectsAdjoint f) (ha f) (ha' f))
  subst a'
  have eb : b=b' := assemblySpectrumDiagram_ext G
    (fun f => canonicalProjectiveStableMap_ext _ _ _ (transportObjectsAdjoint _ f) (hb f) (hb' f))
  subst b'
  have ec : c=c' := by
    apply NatTrans.ext
    funext K
    exact canonicalProjectiveStableMap_ext _ _ _ AlgebraicTransport.completion_adjoint (hc K) (hc' K)
  subst c'
  have et : t=t' := canonicalProjectiveStableMap_ext _ _ _ (terminalTransportToRing_adjoint G) ht ht'
  subst t'
  rfl

private theorem assemblyCompletionCocone_algebraic :
    orbitAssemblyCocone G (algebraicOrbitProjectiveSpectrum valid G) ≫
      (Functor.const (Orbit.FiniteOrbits G).FullSubcategory).map
        ((orbitSpectrumCompletion valid G).app (Orbit.terminal G)) = assemblyCompletionCocone valid G := by
  apply NatTrans.ext
  funext K
  let f := (Orbit.terminalIsTerminal (G:=G)).from K.obj
  change (algebraicOrbitProjectiveSpectrum valid G).map f ≫ (orbitSpectrumCompletion valid G).app (Orbit.terminal G) =
    (orbitSpectrumCompletion valid G).app K.obj ≫ (completedProjectiveSpectrumDiagram valid G).map f
  exact (orbitSpectrumCompletion valid G).naturality f

theorem actualAssemblySpectrumChainMap :
    (actualAssemblySpectrumData valid G).assemblyChainMap =
      assemblyCompletionChainMap valid G ≫ (terminalTransportSpectrumIso valid G).hom := by
  change orbitAssemblyChainMap G (algebraicOrbitProjectiveSpectrum valid G) ≫
      (orbitSpectrumCompletion valid G).app (Orbit.terminal G) ≫
      (terminalTransportSpectrumIso valid G).hom = _
  rw [← Category.assoc,orbitAssemblyChainMap,rationalSpectrumBarAugmentation_postcomp,assemblyCompletionCocone_algebraic]
  rfl

theorem actualAssemblySpectrumChainMap_factor_algebraic :
    (actualAssemblySpectrumData valid G).assemblyChainMap =
      (orbitAssemblyChainMap G (algebraicOrbitProjectiveSpectrum valid G) ≫
        (terminalAlgebraicTransportSpectrumIso valid G).hom) ≫
      projectiveStableMap valid (ringFunctor (groupRingCompletion G))
        (singleObjAdjointData (MonoidAlgebra ℂ G)) (singleObjAdjointData (L1GroupAlgebra G))
        (fun f => groupRingCompletion_involution G f) := by
  unfold AssemblySpectrumData.assemblyChainMap
  change orbitAssemblyChainMap G (algebraicOrbitProjectiveSpectrum valid G) ≫
      (orbitSpectrumCompletion valid G).app (Orbit.terminal G) ≫
      (terminalTransportSpectrumIso valid G).hom = _
  rw [terminalTransportSpectrumCompletion_natural,Category.assoc]

theorem actualAssemblySpectrum_quasiIso_of_completed
    (h : QuasiIso (orbitAssemblyChainMap G (completedProjectiveSpectrumDiagram valid G))) :
    QuasiIso (actualAssemblySpectrumData valid G).assemblyChainMap := by
  rw [actualAssemblySpectrumChainMap]
  exact quasiIso_comp _ _ (hφ := assemblyCompletion_quasiIso_of_completed valid G h)
    (hφ' := quasiIso_of_isIso (terminalTransportSpectrumIso valid G).hom)

theorem actualAssemblySpectrum_bijective_of_completed (j : ℤ)
    (h : QuasiIso (orbitAssemblyChainMap G (completedProjectiveSpectrumDiagram valid G))) :
    Function.Bijective ((actualAssemblySpectrumData valid G).assemblyMap j) := by
  have hq := actualAssemblySpectrum_quasiIso_of_completed valid G h
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    ((quasiIsoAt_iff_isIso_homologyMap _ _).mp (hq.quasiIsoAt j))

end Novikov
