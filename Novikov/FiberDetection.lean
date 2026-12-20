module

public import Novikov.RealLocalHomology
public import OAI.AlgebraicGeometry.CycleClass.Geometric.ManifoldCompactSupport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov

def pointDetectionChainIso (X : TopCat.{0}) :
    LocalHomology.Cycles.integralSingularChains X ≅ oaiIntegralChain (singularComplex ℤ X) :=
  RealLocalHomology.Cycles.coefficientIso.app X ≪≫ integralSingularOAI_iso X

theorem pointDetectionChainIso_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    LocalHomology.Cycles.integralSingularChainFunctor.map f ≫ (pointDetectionChainIso Y).hom =
      (pointDetectionChainIso X).hom ≫ oaiIntegralChainMap (inducedMap ℤ f.hom) := by
  change LocalHomology.Cycles.integralSingularChainFunctor.map f ≫
      (RealLocalHomology.Cycles.coefficientIso.hom.app Y ≫ (integralSingularOAI_iso Y).hom) =
    (RealLocalHomology.Cycles.coefficientIso.hom.app X ≫ (integralSingularOAI_iso X).hom) ≫
      oaiIntegralChainMap (inducedMap ℤ f.hom)
  rw [← Category.assoc,RealLocalHomology.Cycles.coefficientIso.hom.naturality,Category.assoc,
    Category.assoc,integralSingularOAI_iso_natural]

def pointDetectionIso (X : TopCat.{0}) (U : Set X) :
    LocalHomology.Cycles.relativeSingularChains X U ≅ oaiIntegralChain (Relative.complex ℤ U) :=
  cokernel.mapIso _ (oaiIntegralRelativeInclusion X U) (pointDetectionChainIso (TopCat.of U))
    (pointDetectionChainIso X)
    (pointDetectionChainIso_natural (LocalHomology.Cycles.subspaceInclusion X U)) ≪≫
      oaiIntegralRelativeCokernelIso X U

theorem pointDetectionIso_projection (X : TopCat.{0}) (U : Set X) :
    LocalHomology.Cycles.relativeChainProjection X U ≫ (pointDetectionIso X U).hom =
      (pointDetectionChainIso X).hom ≫ oaiIntegralRelativeProjection X U := by
  rw [← oaiIntegralRelativeCokernelIso_projection,← Category.assoc]
  unfold pointDetectionIso
  rw [Iso.trans_hom,← Category.assoc]
  exact congrArg (· ≫ (oaiIntegralRelativeCokernelIso X U).hom) (cokernel.π_desc _ _ _)

theorem pointDetectionIso_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {U : Set X} {V : Set Y}
    (h : Set.MapsTo f U V) :
    LocalHomology.Cycles.relativeSingularChainsMap f h ≫ (pointDetectionIso Y V).hom =
      (pointDetectionIso X U).hom ≫
        oaiIntegralChainMap (Relative.inducedMap ℤ U V f.hom h) := by
  apply (cancel_epi (LocalHomology.Cycles.relativeChainProjection X U)).mp
  have hsq : oaiIntegralChainMap (inducedMap ℤ f.hom) ≫ oaiIntegralRelativeProjection Y V =
      oaiIntegralRelativeProjection X U ≫
        oaiIntegralChainMap (Relative.inducedMap ℤ U V f.hom h) := by
    apply HomologicalComplex.Hom.ext
    funext n
    rfl
  rw [LocalHomology.Cycles.relativeChainProjection_naturality_assoc,pointDetectionIso_projection,
    ← Category.assoc,pointDetectionChainIso_natural,Category.assoc,hsq,
    reassoc_of% (pointDetectionIso_projection X U)]

def pointDetectionEquiv (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    LocalHomology.Cycles.relativeSingularHomology X U n ≃ₗ[ℤ] Relative.Homology ℤ U n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (pointDetectionIso X U)).toLinearEquiv.trans
      (oaiIntegralHomologyEquiv (Relative.complex ℤ U) n)

theorem pointDetectionEquiv_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {U : Set X} {V : Set Y}
    (h : Set.MapsTo f U V) (n : ℕ) (a : LocalHomology.Cycles.relativeSingularHomology X U n) :
    pointDetectionEquiv Y V n (LocalHomology.Cycles.relativeSingularHomologyMap f h n a) =
      (Relative.inducedMap ℤ U V f.hom h).homologyMap n (pointDetectionEquiv X U n a) := by
  have hm := congrArg (fun g => HomologicalComplex.homologyMap g n) (pointDetectionIso_natural f h)
  simp only [HomologicalComplex.homologyMap_comp] at hm
  refine Eq.trans ?_ (oaiIntegralHomologyEquiv_natural (Relative.inducedMap ℤ U V f.hom h) n _)
  exact congrArg (oaiIntegralHomologyEquiv (Relative.complex ℤ V) n)
    (ConcreteCategory.congr_hom hm a)

theorem pointDetection_cycle {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : Chains ℤ X (n+1)) (hc : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ A n) :
    (Chains.supportedIn ℤ A (n+1)).mkQ c ∈ (Relative.complex ℤ A).cycles (n+1) := by
  refine (Complex.mem_cycles_succ ..).mpr ?_
  change (Chains.supportedIn ℤ A n).mkQ (Chains.boundary ℤ n c) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr hc

def pointDetectionClass (X : TopCat.{0}) (A : Set X) (n : ℕ) (c : Chains ℤ X (n+1))
    (hc : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ A n) :
    LocalHomology.Cycles.relativeSingularHomology X A (n+1) :=
  (pointDetectionEquiv X A (n+1)).symm
    ((Relative.complex ℤ A).cycleClass _ (pointDetection_cycle A n c hc))

theorem pointDetectionClass_eq_zero_iff (X : TopCat.{0}) (A : Set X) (n : ℕ)
    (c : Chains ℤ X (n+1)) (hc : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ A n) :
    pointDetectionClass X A n c hc = 0 ↔
      ∃ w, c - Chains.boundary ℤ (n+1) w ∈ Chains.supportedIn ℤ A (n+1) := by
  refine (LinearEquiv.map_eq_zero_iff (pointDetectionEquiv X A (n+1)).symm).trans
    ((Complex.cycleClass_eq_zero_iff ..).trans ?_)
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := (Chains.supportedIn ℤ A (n+2)).mkQ_surjective y
    change (Chains.supportedIn ℤ A (n+1)).mkQ (Chains.boundary ℤ (n+1) w) =
      (Chains.supportedIn ℤ A (n+1)).mkQ c at hy
    exact ⟨w,(Submodule.Quotient.eq _).mp hy.symm⟩
  · rintro ⟨w,hw⟩
    exact ⟨(Chains.supportedIn ℤ A (n+2)).mkQ w,((Submodule.Quotient.eq _).mpr hw).symm⟩

theorem pointDetectionClass_restrict (X : TopCat.{0}) {A B : Set X} (h : Set.MapsTo (𝟙 X) A B)
    (n : ℕ) (c : Chains ℤ X (n+1))
    (hc : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ A n)
    (hc' : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ B n) :
    LocalHomology.Cycles.relativeSingularHomologyMap (𝟙 X) h (n+1)
      (pointDetectionClass X A n c hc) = pointDetectionClass X B n c hc' := by
  refine (pointDetectionEquiv X B (n+1)).injective ?_
  rw [pointDetectionEquiv_natural,pointDetectionClass,pointDetectionClass,
    LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  erw [ChainMap.homologyMap_cycleClass]
  refine congrArg ((Relative.complex ℤ B).quotientMap (n+1)) (Subtype.ext ?_)
  change (Chains.supportedIn ℤ B (n+1)).mkQ (Chains.push ℤ (.id X) (n+1) c) =
    (Chains.supportedIn ℤ B (n+1)).mkQ c
  rw [OAI.Topology.SingularHomology.push_id]

theorem exists_boundary_of_pointwise {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin (n+1) → ℝ) X] (K : Set X) (hK : IsCompact K) (c : Chains ℤ X (n+1))
    (hc : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ Kᶜ n)
    (h : ∀ x ∈ K, ∃ w, c - Chains.boundary ℤ (n+1) w ∈ Chains.supportedIn ℤ {x}ᶜ (n+1)) :
    ∃ w, c - Chains.boundary ℤ (n+1) w ∈ Chains.supportedIn ℤ Kᶜ (n+1) := by
  refine (pointDetectionClass_eq_zero_iff (TopCat.of X) Kᶜ n c hc).mp ?_
  refine ManifoldCompactSupport.Cycles.realManifold_compactSupport_point_ext (n+1) K hK
    fun x hx => ?_
  rw [map_zero]
  have hm : Set.MapsTo (𝟙 (TopCat.of X)) (Kᶜ : Set X) ({x}ᶜ : Set X) :=
    fun y hy (e : y = x) => hy (e.symm ▸ hx)
  have hc' : Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ ({x}ᶜ : Set X) n :=
    Finsupp.supported_mono (show Chains.simplicesIn (Kᶜ : Set X) n ⊆
      Chains.simplicesIn ({x}ᶜ : Set X) n from fun _ hσ t => hm (hσ t)) hc
  exact (pointDetectionClass_restrict (TopCat.of X) hm n c hc hc').trans
    ((pointDetectionClass_eq_zero_iff (TopCat.of X) _ n c hc').mpr (h x hx))

end Novikov
