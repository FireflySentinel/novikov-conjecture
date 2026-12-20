module

public import Novikov.OrbitProjectiveSpectrum
public import Novikov.RationalSpectrumBarEvaluation
public import Novikov.ConstantBarUniverseLift
public import Novikov.AssemblySpectrumMap
public import Novikov.LFundamentalClass

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped DirectSum

namespace Novikov

variable (valid : StrictProjectiveAdTransport)

section RegularAugmentation

variable {G S T : Type} [Group G] [MulAction G S] [MulAction G T]

def algebraicTransportRegularAugmentation :
    algebraicTransportProjectiveChains G S ⟶ algebraicTransportProjectiveChains G G :=
  projectiveStableMap valid (algebraicAugmentFree (G:=G) (S:=S))
    (algebraicAdjointData G S) (algebraicAdjointData G G) algebraicAugmentFree_adjoint

theorem algebraicTransportRegularAugmentation_natural (f : S →[G] T) :
    algebraicTransportProjectiveChainMap valid f ≫
      algebraicTransportRegularAugmentation (S:=T) valid =
      algebraicTransportRegularAugmentation (S:=S) valid := by
  let F := AlgebraicTransport.mapObjects f
  let K := algebraicAugmentFree (G:=G) (S:=T)
  let d := algebraicAdjointData G S
  let d' := algebraicAdjointData G T
  let d'' := algebraicAdjointData G G
  let hF {X Y : AlgebraicTransport.Obj G S} (a : X ⟶ Y) := algebraicTransportObjectsAdjoint f a
  let hK {X Y : AlgebraicTransport.Obj G T} (a : X ⟶ Y) := algebraicAugmentFree_adjoint a
  exact (projectiveStableMap_comp valid F d d' hF K d'' hK).symm.trans
    (projectiveStableMap_congr valid (algebraicAugmentFree_natural f) d d''
      (compAdjointCompatible d F K d' d'' hF hK) algebraicAugmentFree_adjoint)

end RegularAugmentation

variable (G : Type) [Group G]

def algebraicOrbitRegularAugmentation :
    algebraicOrbitProjectiveSpectrum valid G ⟶
      (Functor.const (Orbit G)).obj (algebraicTransportProjectiveChains G G) where
  app K := algebraicTransportRegularAugmentation (S:=G ⧸ K.subgroup) valid
  naturality _ _ f := by
    change algebraicTransportProjectiveChainMap valid f ≫ algebraicTransportRegularAugmentation valid =
      algebraicTransportRegularAugmentation valid ≫ 𝟙 _
    rw [algebraicTransportRegularAugmentation_natural, Category.comp_id]

def trivialToFiniteOrbitSpectrumMap :
    rationalSpectrumBarTotal ((Orbit.TrivialOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum valid G) ⟶
      rationalSpectrumBarTotal ((Orbit.FiniteOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum valid G) :=
  relativeSpectrumBarMap (algebraicOrbitProjectiveSpectrum valid G)
    ((Orbit.trivial_le_finiteCyclic G).trans (Orbit.finiteCyclic_le_finite G))

def trivialOrbitAlgebraicAssembly :
    rationalSpectrumBarTotal ((Orbit.TrivialOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum valid G) ⟶
      (algebraicOrbitProjectiveSpectrum valid G).obj (Orbit.terminal G) :=
  let h := (Orbit.trivial_le_finiteCyclic G).trans (Orbit.finiteCyclic_le_finite G)
  rationalSpectrumBarAugmentation _
    (Functor.whiskerLeft (ObjectProperty.ιOfLE h)
      (orbitAssemblyCocone G (algebraicOrbitProjectiveSpectrum valid G)))

private theorem trivialOrbitAlgebraicAssembly_factor :
    trivialToFiniteOrbitSpectrumMap valid G ≫
        orbitAssemblyChainMap G (algebraicOrbitProjectiveSpectrum valid G) =
      trivialOrbitAlgebraicAssembly valid G := by
  unfold trivialOrbitAlgebraicAssembly trivialToFiniteOrbitSpectrumMap relativeSpectrumBarMap
    orbitAssemblyChainMap
  rw [rationalSpectrumBarAugmentation_transform, Category.id_comp]

def trivialOrbitGroupRingAssembly :=
  trivialOrbitAlgebraicAssembly valid G ≫ (terminalAlgebraicTransportSpectrumIso valid G).hom

abbrev groupRingCompletionStableChainMap :=
  projectiveStableMap valid (ringFunctor (groupRingCompletion G))
    (singleObjAdjointData (MonoidAlgebra ℂ G)) (singleObjAdjointData (L1GroupAlgebra G))
    (fun f => groupRingCompletion_involution G f)

theorem trivialOrbitGroupRingAssembly_completion :
    trivialOrbitGroupRingAssembly valid G ≫ groupRingCompletionStableChainMap valid G =
    trivialToFiniteOrbitSpectrumMap valid G ≫ (actualAssemblySpectrumData valid G).assemblyChainMap := by
  unfold trivialOrbitGroupRingAssembly groupRingCompletionStableChainMap
  simp only [← trivialOrbitAlgebraicAssembly_factor, actualAssemblySpectrumChainMap_factor_algebraic,
    Category.assoc]

theorem trivialOrbitSpectrumAugmentation_quasiIso
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup) valid)) :
    QuasiIso (spectrumFamilyAugmentation (algebraicOrbitProjectiveSpectrum valid G)
      (algebraicOrbitRegularAugmentation valid G) (Orbit.TrivialOrbits G)) :=
  rationalSpectrumBarNatMap_quasiIso _ h

theorem trivialToFiniteOrbitSpectrumMap_injective
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup) valid)) (n : ℤ) :
    Function.Injective (homologyMap (trivialToFiniteOrbitSpectrumMap valid G) n) := by
  let hle := (Orbit.trivial_le_finiteCyclic G).trans (Orbit.finiteCyclic_le_finite G)
  apply relativeSpectrumBarMap_injective_of_augmentation
      (algebraicOrbitProjectiveSpectrum valid G) hle (algebraicOrbitRegularAugmentation valid G)
  · exact trivialOrbitSpectrumAugmentation_quasiIso valid G h
  · exact relativeConstantSpectrumBarMap_quasiIso hle _
      (fun K hK => by change K.subgroup = ⊥ at hK; rw [hK]; infer_instance)
      (fun _ hK => hK) le_rfl hle

theorem trivialOrbitAlgebraicAssembly_completed_injective
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup) valid))
    (n : ℤ) (hcomplete : Function.Injective ((actualAssemblySpectrumData valid G).assemblyMap n)) :
    Function.Injective (homologyMap (trivialOrbitGroupRingAssembly valid G ≫
      groupRingCompletionStableChainMap valid G) n) := by
  rw [trivialOrbitGroupRingAssembly_completion]
  let f := trivialToFiniteOrbitSpectrumMap valid G
  let g : rationalSpectrumBarTotal ((Orbit.FiniteOrbits G).ι ⋙ algebraicOrbitProjectiveSpectrum valid G) ⟶
      groupAlgebraAssemblySpectrum G := (actualAssemblySpectrumData valid G).assemblyChainMap
  change Function.Injective (homologyMap (f ≫ g) n)
  have hcomp : homologyMap (f ≫ g) n = homologyMap f n ≫ homologyMap g n := homologyMap_comp f g n
  have hf : Function.Injective (homologyMap f n) := trivialToFiniteOrbitSpectrumMap_injective valid G h n
  have hg : Function.Injective (homologyMap g n) := hcomplete
  intro x y hxy
  apply hf
  apply hg
  exact (ConcreteCategory.congr_hom hcomp x).symm.trans
    (hxy.trans (ConcreteCategory.congr_hom hcomp y))

def trivialOrbitSpectrumHomologyEquiv
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup) valid))
    (e : ∀ q : ℤ, (algebraicTransportProjectiveChains G G).homology q ≅ augmentationModule G q)
    (n : ℤ) : (rationalSpectrumBarTotal ((Orbit.TrivialOrbits G).ι ⋙
      algebraicOrbitProjectiveSpectrum valid G)).homology n ≃ₗ[ℚ]
      rationalPeriodicHomology (classifyingSpace G) 2 n := by
  let P := Orbit.TrivialOrbits G
  let a := spectrumFamilyAugmentation (algebraicOrbitProjectiveSpectrum valid G)
    (algebraicOrbitRegularAugmentation valid G) P
  have ha : QuasiIso a := trivialOrbitSpectrumAugmentation_quasiIso valid G h
  let : IsIso (homologyMap a n) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (ha.quasiIsoAt n)
  let rows := constantSpectrumBarHomologyEquiv (C:=P.FullSubcategory) (algebraicTransportProjectiveChains G G) n
  let coeff (p : ℕ) := ((Functor.const P.FullSubcategory).mapIso (e (n-(p:ℤ)))) ≪≫
    (trivialRationalAugmentationIso G (n-(p:ℤ))).symm
  let rowEquiv (p : ℕ) := ((homologyFunctor _ _ p).mapIso
    (moduleBarComplexCoefficientIso (coeff p))).toLinearEquiv
  exact (asIso (homologyMap a n)).toLinearEquiv.trans
    (rows.trans ((DirectSum.congrLinearEquiv rowEquiv).trans (trivialFamilyLTwoPeriodicEquiv G n)))

def assemblyGeometricLHomologyClass
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup) valid))
    (e : ∀ q : ℤ, (algebraicTransportProjectiveChains G G).homology q ≅ augmentationModule G q)
    {d : ℕ} (M : ClosedOrientedManifold d) (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (f : M.space ⟶ classifyingSpace G) :=
  homologyMap (trivialOrbitGroupRingAssembly valid G) (d:ℤ)
    ((trivialOrbitSpectrumHomologyEquiv valid G h e d).symm
      (fourToTwoPeriodicHomology (classifyingSpace G) d
        (rationalPeriodicHomologyMap f 4 (d:ℤ) (geometricLHomologyClass M L))))

theorem higherSignatures_eq_of_assembledGeometricLHomologyClass_eq
    (h : ∀ K : (Orbit.TrivialOrbits G).FullSubcategory,
      QuasiIso (algebraicTransportRegularAugmentation (G:=G) (S:=G ⧸ K.obj.subgroup) valid))
    (e : ∀ q : ℤ, (algebraicTransportProjectiveChains G G).homology q ≅ augmentationModule G q)
    {d : ℕ} (M M' : ClosedOrientedManifold d)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (L' : ∀ i : ℕ, rationalCohomology M'.space (4*i))
    (f : M.space ⟶ classifyingSpace G) (f' : M'.space ⟶ classifyingSpace G)
    (hcomplete : Function.Injective ((actualAssemblySpectrumData valid G).assemblyMap (d:ℤ)))
    (he : assemblyGeometricLHomologyClass valid G h e M L f =
      assemblyGeometricLHomologyClass valid G h e M' L' f')
    (i : ℕ) (hi : 4*i ≤ d) (x : rationalCohomology (classifyingSpace G) (d-4*i)) :
    cupCharacteristicNumber M f (d-4*i) (4*i) (by omega) x (L i) =
      cupCharacteristicNumber M' f' (d-4*i) (4*i) (by omega) x (L' i) := by
  apply geometricLHomologyClass_push_pairing_eq M M' L L' f f' _ i hi x
  apply fourToTwoPeriodicHomology_injective
  apply (trivialOrbitSpectrumHomologyEquiv valid G h e d).symm.injective
  apply trivialOrbitAlgebraicAssembly_completed_injective valid G h d hcomplete
  rw [homologyMap_comp]
  exact congrArg (homologyMap (groupRingCompletionStableChainMap valid G) (d:ℤ)) he

end Novikov
