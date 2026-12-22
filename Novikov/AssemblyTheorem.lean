module

public import Novikov.AssemblyTarget
public import Novikov.AssemblyFunctorLift
public import Novikov.KKTheorem
public import Novikov.AssemblyOrbitKK
public import Novikov.AssemblyScalarComparison
public import Novikov.AssemblyCone
public import Novikov.AssemblyTransportHurewicz
public import Novikov.InducedTheorem
public import Novikov.FreeOrbitRationalCoefficients

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Bost.KK Bost.Criterion Bost.MeyerNest

namespace Novikov.KK

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

variable (S : ℤ → StarObj.{0} ℂ G ⥤ AddCommGrpCat.{1})
    (hH : ∀ j, HomotopyInvariant (S j))
    (hS : ∀ j, Stable (S j))
    (hE : ∀ j, SplitExact (S j))

def assemblySourceSuspensionComparison (j : ℤ) :
    toKK ⋙ (suspension ⋙ assemblySourceLift S hH hS hE j) ≅ starSuspension ⋙ S j :=
  NatIso.ofComponents (fun X => (assemblySourceLiftRestriction S hH hS hE j).app
    ((X : Obj.{0} ℂ G).susp : StarObj.{0} ℂ G)) (fun f => by
      change (assemblySourceLift S hH hS hE j).map (suspension.map (ofHom f)) ≫ _ =
        _ ≫ (S j).map f.susp
      erw [suspension_map_ofHom]
      exact (assemblySourceLiftRestriction S hH hS hE j).hom.naturality f.susp)

def assemblySourceLiftSuspensionIso (e : ∀ j, starSuspension ⋙ S j ≅ S (j+1)) (j : ℤ) :
    suspension ⋙ assemblySourceLift S hH hS hE j ≅ assemblySourceLift S hH hS hE (j+1) :=
  liftNaturalIso (assemblySourceSuspensionComparison S hH hS hE j ≪≫ e j ≪≫
    (assemblySourceLiftRestriction S hH hS hE (j+1)).symm)

variable (η : ∀ j, S j ⟶ projectiveF (G := G) j)

def liftedAssembly (j : ℤ) :
    assemblySourceLift S hH hS hE j ⟶ projectiveLift (G := G) j :=
  liftNaturalTransformation ((assemblySourceLiftRestriction S hH hS hE j).hom ≫
    η j ≫ (projectiveLiftComparison j).inv)

theorem liftedAssembly_isIso_iff (X : Obj.{0} ℂ G) (j : ℤ) :
    IsIso ((liftedAssembly S hH hS hE η j).app X) ↔
      IsIso ((η j).app (X : StarObj.{0} ℂ G)) := by
  let i := (assemblySourceLiftRestriction S hH hS hE j).app (X : StarObj.{0} ℂ G)
  let k := (projectiveLiftComparison j).app (X : StarObj.{0} ℂ G)
  have h : (liftedAssembly S hH hS hE η j).app X =
      i.hom ≫ (η j).app (X : StarObj.{0} ℂ G) ≫ k.inv := rfl
  constructor
  · intro hi
    have := hi
    have he : (η j).app (X : StarObj.{0} ℂ G) = i.inv ≫
        (liftedAssembly S hH hS hE η j).app X ≫ k.hom := by
      exact (Iso.eq_inv_comp i).mpr
        ((Iso.eq_comp_inv k).mp (h.trans (Category.assoc _ _ _).symm)).symm
    exact he.symm ▸ IsIso.comp_isIso' i.isIso_inv (IsIso.comp_isIso' hi k.isIso_hom)
  · intro hi
    have := hi
    exact IsIso.comp_isIso' i.isIso_hom (IsIso.comp_isIso' hi k.isIso_inv)

variable
    (he : ∀ j {A B : Obj.{0} ℂ G} (f : EquivHom A B),
      Function.Exact ((S j).map f.susp) ((S j).map (KKCone.incl f)) ∧
      Function.Exact ((S j).map (KKCone.incl f)) ((S j).map (KKCone.proj f)) ∧
      Function.Exact ((S j).map (KKCone.proj f)) ((S j).map f))
    (hp : ∀ {ι : Type} [Countable ι] (A : ι → Obj.{0} ℂ G) (j : ℤ),
      Nonempty (IsColimit (Cofan.mk ((S j).obj (Bost.KK.Coproduct.obj A : StarObj.{0} ℂ G))
        (fun i => (S j).map (Bost.KK.Coproduct.ιHom A i)) :
          Cofan (fun i => (S j).obj (A i : StarObj.{0} ℂ G)))))
    (es : ∀ j, starSuspension ⋙ S j ≅ S (j+1))
    (hs : ∀ X : Obj.{0} ℂ G,
      (∀ j, IsIso ((η j).app (X.susp : StarObj.{0} ℂ G))) ↔
        ∀ j, IsIso ((η j).app (X : StarObj.{0} ℂ G)))
    (hi : ∀ (H : FiniteSubgroup G) (A : Obj.{0} ℂ H.1) (j : ℤ),
      IsIso ((η j).app (compactInduced H A : StarObj.{0} ℂ G)))
    (hn : ∀ X : Obj.{0} ℂ G, TrivialOnFinite X → ∀ j,
      Subsingleton ((S j).obj (X : StarObj.{0} ℂ G)))

include hH hS hE he hp es hs hi hn in
theorem assembly_of_homological_orbit_source (X : Obj.{0} ℂ G) (j : ℤ) :
    IsIso ((η j).app (X : StarObj.{0} ℂ G)) := by
  let η' := liftedAssembly S hH hS hE η
  let i (A : Obj.{0} ℂ G) (m : ℤ) := liftedAssembly_isIso_iff S hH hS hE η A m
  have hshift (A : Obj.{0} ℂ G) :
      AssemblyEquivalenceAt η' A.susp ↔ AssemblyEquivalenceAt η' A := by
    constructor
    · intro h m
      exact (i A m).mpr ((hs A).mp (fun n => (i A.susp n).mp (h n)) m)
    · intro h m
      exact (i A.susp m).mpr ((hs A).mpr (fun n => (i A n).mp (h n)) m)
  have hInd (H : FiniteSubgroup G) (A : Obj.{0} ℂ H.1) :
      AssemblyEquivalenceAt η' (compactInduced H A) :=
    fun m => (i (compactInduced H A) m).mpr (hi H A m)
  have hN (A : Obj.{0} ℂ G) (hA : TrivialOnFinite A) (m : ℤ) :
      Subsingleton ((assemblySourceLift S hH hS hE m).obj A) :=
    hn A hA m
  apply (i X j).mp
  exact assemblyEquivalence_of_finite_restriction
    (assemblySourceLift_exact S hH hS hE he) projectiveLiftExactFamily hshift
    (fun A m => assemblySourceLift_preservesCountable S hH hS hE hp A m)
    (fun _ _ => inferInstance) hInd
    (assemblySourceLiftSuspensionIso S hH hS hE es)
    projectiveLiftSuspensionIso hN
    (fun _ hA => hA.projectiveLift) X j

section ReducedAssembly

variable {valid : StrictProjectiveAdTransport} (e : OrbitSpectrumKKIdentification (G:=G) valid)
  (target : ∀ j, reducedAssemblyTarget (G:=G) valid j ≅ projectiveF j)

def reducedProjectiveAssembly (j : ℤ) : reducedAssemblySource (G:=G) valid j ⟶ projectiveF j :=
  reducedAssemblyHomology valid j ≫ (target j).hom

omit [Countable G] [DiscreteTopology G] in
theorem reducedProjectiveAssembly_isIso_iff (X : Obj.{0} ℂ G) (j : ℤ) :
    IsIso ((reducedProjectiveAssembly target j).app (X : StarObj.{0} ℂ G)) ↔
      QuasiIsoAt ((reducedAssemblyChain valid).app (X : StarObj.{0} ℂ G)) j := by
  let M := forget₂ (ModuleCat.{1} ℚ) AddCommGrpCat.{1}
  let φ := homologyMap ((reducedAssemblyChain valid).app (X : StarObj.{0} ℂ G)) j
  let τ := (target j).hom.app (X : StarObj.{0} ℂ G)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (M.map φ ≫ τ) ↔ IsIso φ
  constructor
  · intro h
    have := h
    have hφ : M.map φ = (M.map φ ≫ τ) ≫ (target j).inv.app (X : StarObj.{0} ℂ G) :=
      ((Category.assoc _ _ _).trans ((congrArg (M.map φ ≫ ·)
        ((target j).hom_inv_id_app (X : StarObj.{0} ℂ G))).trans (Category.comp_id _))).symm
    have : IsIso (M.map φ) := hφ.symm ▸
      IsIso.comp_isIso' h ((target j).app (X : StarObj.{0} ℂ G)).isIso_inv
    exact (ConcreteCategory.isIso_iff_bijective φ).mpr (ConcreteCategory.bijective_of_isIso (M.map φ))
  · intro h
    have := h
    exact IsIso.comp_isIso' (M.map_isIso φ) ((target j).app (X : StarObj.{0} ℂ G)).isIso_hom

include e target in
theorem reducedAssembly_quasiIso_of_homological_source
    (he : ∀ j {A B : Obj.{0} ℂ G} (f : EquivHom A B),
      Function.Exact ((reducedAssemblySource valid j).map f.susp) ((reducedAssemblySource valid j).map (KKCone.incl f)) ∧
      Function.Exact ((reducedAssemblySource valid j).map (KKCone.incl f)) ((reducedAssemblySource valid j).map (KKCone.proj f)) ∧
      Function.Exact ((reducedAssemblySource valid j).map (KKCone.proj f)) ((reducedAssemblySource valid j).map f))
    (es : ∀ j, starSuspension ⋙ reducedAssemblySource (G:=G) valid j ≅ reducedAssemblySource valid (j+1))
    (hs : ∀ X : Obj.{0} ℂ G,
      QuasiIso ((reducedAssemblyChain valid).app (X.susp : StarObj.{0} ℂ G)) ↔
      QuasiIso ((reducedAssemblyChain valid).app (X : StarObj.{0} ℂ G)))
    (hi : ∀ (H : FiniteSubgroup G) (A : Obj.{0} ℂ H.1),
      QuasiIso ((reducedAssemblyChain valid).app (compactInduced H A : StarObj.{0} ℂ G)))
    (X : Obj.{0} ℂ G) : QuasiIso ((reducedAssemblyChain valid).app (X : StarObj.{0} ℂ G)) := by
  constructor
  intro j
  apply (reducedProjectiveAssembly_isIso_iff target X j).mp
  refine assembly_of_homological_orbit_source (reducedAssemblySource valid)
    (reducedAssemblySource_homotopyInvariant_of_orbitKK e) (reducedAssemblySource_stable e)
    (reducedAssemblySource_splitExact e) (reducedProjectiveAssembly target) he
    (fun A j => ⟨reducedAssemblySource_preservesCountableCofan e A j⟩) es ?_ ?_
    (fun N h j => reducedAssemblySource_vanishesOnFiniteRestriction e N h j) X j
  · intro A
    constructor
    · intro h n
      apply (reducedProjectiveAssembly_isIso_iff target A n).mpr
      have hsusp : QuasiIso ((reducedAssemblyChain valid).app (A.susp : StarObj.{0} ℂ G)) :=
        ⟨fun k => (reducedProjectiveAssembly_isIso_iff target A.susp k).mp (h k)⟩
      have := (hs A).mp hsusp
      infer_instance
    · intro h n
      apply (reducedProjectiveAssembly_isIso_iff target A.susp n).mpr
      have hA : QuasiIso ((reducedAssemblyChain valid).app (A : StarObj.{0} ℂ G)) :=
        ⟨fun k => (reducedProjectiveAssembly_isIso_iff target A k).mp (h k)⟩
      have := (hs A).mpr hA
      infer_instance
  · intro H A n
    apply (reducedProjectiveAssembly_isIso_iff target (compactInduced H A) n).mpr
    have := hi H A
    infer_instance

private theorem identityCoefficientCone_isZero (A : Obj.{0} ℂ G) : IsZero (KKCone.obj (EquivHom.id A)) := by
  have : IsIso (ofHom (EquivHom.id A)) := by rw [ofHom_id]; infer_instance
  exact (IsZero.iff_id_eq_zero _).mpr (KKCone.cone_id_zero (EquivHom.id A))

include e target in
theorem reducedAssembly_quasiIso_of_pointwiseCofibers
    (h : ∀ K : Orbit G, CoefficientConeExact (orbitSpectrumPointwiseChain valid K))
    (hi : ∀ (H : FiniteSubgroup G) (A : Obj.{0} ℂ H.1),
      QuasiIso ((reducedAssemblyChain valid).app (compactInduced H A : StarObj.{0} ℂ G)))
    (X : Obj.{0} ℂ G) : QuasiIso ((reducedAssemblyChain valid).app (X : StarObj.{0} ℂ G)) := by
  let Es := reducedAssemblySource_coefficientConeExact (G:=G) valid (fun K => h K.obj)
  let Et : CoefficientConeExact (reducedAssemblyTargetChain (G:=G) valid) := h (Orbit.terminal G)
  have hpoint (K : Orbit G) (A : Obj.{0} ℂ G) :
      ((orbitSpectrumPointwiseChain valid K).obj (KKCone.obj (EquivHom.id A) : StarObj.{0} ℂ G)).Acyclic :=
    orbitSpectrumPointwise_acyclic e K (KKCone.obj (EquivHom.id A))
      ((Bost.KK.res K.subgroup).map_isZero (identityCoefficientCone_isZero A))
  have hs (A : Obj.{0} ℂ G) :
      ((reducedAssemblySourceChain valid).obj (KKCone.obj (EquivHom.id A) : StarObj.{0} ℂ G)).Acyclic :=
    reducedAssemblySourceChain_acyclic valid _ (fun K => hpoint K.obj A)
  have ht (A : Obj.{0} ℂ G) :
      ((reducedAssemblyTargetChain valid).obj (KKCone.obj (EquivHom.id A) : StarObj.{0} ℂ G)).Acyclic :=
    hpoint (Orbit.terminal G) A
  exact reducedAssembly_quasiIso_of_homological_source e target
    (fun j _ _ f => Es.homology_coneExact hs f j) (Es.suspensionHomologyIso hs)
    (fun A => Es.transformation_quasiIso_susp_iff hs Et (reducedAssemblyChain valid) ht A) hi X

end ReducedAssembly

def scalarAssemblyCoefficient : Obj.{0} ℂ G where
  alg := { carrier := ℂ, action := AlgebraicTransport.trivialAction (G:=G) }
  admissible := ⟨inferInstance, Bost.KK.BottTensor.scalar_isCStar, inferInstance⟩
  continuous := ⟨fun _ => continuous_of_discreteTopology⟩

theorem assemblySpectrum_bijective_of_pointwiseCofibers
    (valid : StrictProjectiveAdTransport) (e : OrbitSpectrumKKIdentification (G:=G) valid)
    (h : ∀ K : Orbit G, CoefficientConeExact (orbitSpectrumPointwiseChain valid K))
    (hi : ∀ (H : FiniteSubgroup G) (A : Obj.{0} ℂ H.1),
      QuasiIso ((reducedAssemblyChain valid).app (compactInduced H A : StarObj.{0} ℂ G)))
    (hs : ∀ K : Orbit G, QuasiIso ((scalarOrbitSpectrumProjection G valid).app K)) (j : ℤ) :
    Function.Bijective ((actualAssemblySpectrumData valid G).assemblyMap j) := by
  apply actualAssemblySpectrum_bijective_of_completed
  apply completedAssembly_of_scalarReduced G valid hs
  exact reducedAssembly_quasiIso_of_pointwiseCofibers e (reducedAssemblyTargetComparison e)
    h hi (scalarAssemblyCoefficient (G:=G))

theorem assemblySpectrum_bijective_of_transportHomology
    (valid : StrictProjectiveAdTransport) (e : AssemblyTransportHomologyIdentification (G:=G) valid)
    (h : ∀ K : Orbit G, CoefficientConeExact (orbitSpectrumPointwiseChain valid K)) (j : ℤ) :
    Function.Bijective ((actualAssemblySpectrumData valid G).assemblyMap j) := by
  refine assemblySpectrum_bijective_of_pointwiseCofibers valid e.toOrbitKK h ?_
    (scalarOrbitProjection_of_transportHomology e) j
  intro H A
  have hH : Finite H.1 := H.2
  change QuasiIso (reducedOrbitRationalSpectrumAssembly valid (inducedAction H.1 A.alg.action))
  exact inducedAssembly_of_spectrumHomology valid H.1 A.alg.action (e.reducedDiagram _)

theorem assemblySpectrum_bijective_of_coneExact
    (hc : ∀ K : Orbit G, CoefficientConeExact (orbitSpectrumPointwiseChain strictProjectiveAdTransport K))
    (j : ℤ) :
    Function.Bijective ((actualAssemblySpectrumData strictProjectiveAdTransport G).assemblyMap j) :=
  assemblySpectrum_bijective_of_transportHomology strictProjectiveAdTransport
    (assemblyTransportIdentification_of_hurewicz strictProjectiveAdTransport
      (@fun _ _ γ _ K i => transportStableRationalHurewiczAt_bijective (S:=G ⧸ K.subgroup) γ i (-i) (neg_neg i)))
    hc j

end Novikov.KK

namespace Novikov

theorem assembly_of_coneExact
    (G : Type) [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    (hc : ∀ K : Orbit G, KK.CoefficientConeExact (KK.orbitSpectrumPointwiseChain strictProjectiveAdTransport K))
    (j : ℤ) : ∃ D : AssemblySpectrumData G, Function.Bijective (D.assemblyMap j) :=
  ⟨actualAssemblySpectrumData strictProjectiveAdTransport G,
    KK.assemblySpectrum_bijective_of_coneExact hc j⟩

end Novikov
