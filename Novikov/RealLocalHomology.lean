module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology
public import Novikov.IntegralLocalHomologyComparison
public import Novikov.IntegralEuclideanLocalHomology

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.RealLocalHomology.Cycles

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicTopology
open OAI.Topology.SingularHomology Novikov

def coefficientIso :
    LocalHomology.Cycles.integralSingularChainFunctor ≅ Novikov.integralSingularChainFunctor.{0} :=
  (singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso
    (ULift.moduleEquiv.{0, 0, 0} (R := ℤ) (M := ℤ)).symm.toModuleIso

def localChainsIso (X : TopCat.{0}) (x : X) :
    LocalHomology.Cycles.relativeSingularChains X ({x}ᶜ : Set X) ≅ localIntegralChainComplex X x :=
  cokernel.mapIso _ _ (coefficientIso.app (TopCat.of ({x}ᶜ : Set X))) (coefficientIso.app X)
    (coefficientIso.hom.naturality (puncturedSpaceInclusion X x))

def localEquivRelative (X : TopCat.{0}) (x : X) (n : ℕ) :
    LocalHomology.Cycles.localSingularHomology X x n ≃ₗ[ℤ] Relative.Homology ℤ ({x}ᶜ : Set X) n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (localChainsIso X x)).toLinearEquiv.trans (integralLocalHomologyEquiv X x n)

instance subsingleton_emptyHomology (X : Type) [TopologicalSpace X] [IsEmpty X] (n : ℕ) :
    Subsingleton (OAI.Topology.SingularHomology.Homology ℤ X n) := by
  have hs : IsEmpty (SingularSimplex X n) :=
    ⟨fun f => isEmptyElim (f (vertex 0))⟩
  have : Subsingleton ((singularComplex ℤ X).M n) :=
    inferInstanceAs (Subsingleton (SingularSimplex X n →₀ ℤ))
  refine ⟨fun a b => ?_⟩
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ X).exists_representative n a
  obtain ⟨c', hc', rfl⟩ := (singularComplex ℤ X).exists_representative n b
  obtain rfl : c = c' := Subsingleton.elim c c'
  rfl

instance isEmpty_puncturedZero : IsEmpty ↥({0}ᶜ : Set (Fin 0 → ℝ)) :=
  ⟨fun x => x.2 (Subsingleton.elim _ _)⟩

lemma subsingleton_zeroSupported (n : ℕ) :
    Subsingleton ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin 0 → ℝ))).complex.Homology n) :=
  (Relative.subspaceEquiv ℤ ({0}ᶜ : Set (Fin 0 → ℝ)) n).symm.injective.subsingleton

def topEquivZero : Relative.Homology ℤ ({0}ᶜ : Set (Fin 0 → ℝ)) 0 ≃ₗ[ℤ] ℤ := by
  let U : Set (Fin 0 → ℝ) := {0}ᶜ
  have : Subsingleton ((Chains.supportedComplex ℤ U).complex.Homology 0) := subsingleton_zeroSupported 0
  have h : Function.Bijective ((Chains.supportedComplex ℤ U).projection.homologyMap 0) :=
    ⟨ExactPair.injective_of_subsingleton ((Chains.supportedComplex ℤ U).shortExact.exact_middle 0),
      (Chains.supportedComplex ℤ U).shortExact.surjective_zero⟩
  exact (LinearEquiv.ofBijective _ h).symm.trans
    (OAI.Topology.SingularHomology.Homology.equivOfPathConnected ℤ (Fin 0 → ℝ))

def topEquivOne : Relative.Homology ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) 1 ≃ₗ[ℤ] ℤ := by
  let U : Set (Fin 1 → ℝ) := {0}ᶜ
  let A := Chains.supportedComplex ℤ U
  have : Subsingleton ((singularComplex ℤ (Fin 1 → ℝ)).Homology 1) :=
    Chains.subsingleton_of_contractible ℤ 0
  have hinj : Function.Injective (A.shortExact.connecting 0) :=
    ExactPair.injective_of_subsingleton (A.shortExact.exact_right 0)
  have hker : LinearMap.range (A.shortExact.connecting 0) = LinearMap.ker (A.inclusion.homologyMap 0) :=
    (A.shortExact.exact_left 0).linearMap_ker_eq.symm
  have hred : (oaiReducedH0 ℤ (↥U)).map (Relative.subspaceEquiv ℤ U 0).toLinearMap =
      LinearMap.ker (A.inclusion.homologyMap 0) := by
    have key (x : OAI.Topology.SingularHomology.Homology ℤ (↥U) 0) :
        A.inclusion.homologyMap 0 (Relative.subspaceEquiv ℤ U 0 x) = 0 ↔
          OAI.Topology.SingularHomology.Homology.augment ℤ x = 0 := by
      rw [Relative.inclusion_subspaceEquiv,
        ← OAI.Topology.SingularHomology.Homology.augment_map ℤ (Chains.inclusion U) x]
      exact ((OAI.Topology.SingularHomology.Homology.equivOfPathConnected ℤ
        (Fin 1 → ℝ)).map_eq_zero_iff).symm
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact LinearMap.mem_ker.mpr ((key x).mpr (LinearMap.mem_ker.mp hx))
    · intro hz
      obtain ⟨x, rfl⟩ := (Relative.subspaceEquiv ℤ U 0).surjective z
      exact ⟨x, LinearMap.mem_ker.mpr ((key x).mp (LinearMap.mem_ker.mp hz)), rfl⟩
  exact (LinearEquiv.ofInjective _ hinj).trans <| (LinearEquiv.ofEq _ _ (hker.trans hred.symm)).trans <|
    ((Relative.subspaceEquiv ℤ U 0).submoduleMap _).symm.trans <|
      (oaiReducedH0HomotopyEquiv ℤ
        (puncturedEuclideanOneHomeomorph.toHomotopyEquiv.trans puncturedRealSignHomotopyEquiv)).trans
          (oaiBoolReducedH0Equiv ℤ)

def topEquiv : (d : ℕ) → Relative.Homology ℤ ({0}ᶜ : Set (Fin d → ℝ)) d ≃ₗ[ℤ] ℤ
  | 0 => topEquivZero
  | 1 => topEquivOne
  | d + 2 => oaiLocalEuclideanTopEquiv ℤ d

lemma subsingleton_above (d n : ℕ) (hn : d < n) :
    Subsingleton (Relative.Homology ℤ ({0}ᶜ : Set (Fin d → ℝ)) n) := by
  match d, hn with
  | 0, hn =>
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = q + 1 := ⟨n - 1, by omega⟩
    let A := Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin 0 → ℝ))
    have : Subsingleton ((singularComplex ℤ (Fin 0 → ℝ)).Homology (q + 1)) :=
      Chains.subsingleton_of_contractible ℤ q
    have : Subsingleton (A.complex.Homology q) := subsingleton_zeroSupported q
    exact (ExactPair.injective_of_subsingleton (A.shortExact.exact_right q)).subsingleton
  | 1, hn =>
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = q + 2 := ⟨n - 2, by omega⟩
    have : Subsingleton (OAIH ℤ (↥({0}ᶜ : Set (Fin 1 → ℝ))) (q + 1)) :=
      oaiPuncturedEuclideanAbove ℤ 0 q (Nat.zero_le q)
    exact (Relative.connectingEquiv ℤ ({0}ᶜ : Set (Fin 1 → ℝ)) q).injective.subsingleton
  | d + 2, hn => exact oaiLocalEuclideanAbove ℤ d n hn

def topIso (d : ℕ) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of (Fin d → ℝ)) 0 d ≅ ModuleCat.of ℤ ℤ :=
  ((localEquivRelative (TopCat.of (Fin d → ℝ)) 0 d).trans (topEquiv d)).toModuleIso

theorem isZero_of_lt (d n : ℕ) (hn : d < n) :
    IsZero (LocalHomology.Cycles.localSingularHomology (TopCat.of (Fin d → ℝ)) 0 n) := by
  have := subsingleton_above d n hn
  exact ModuleCat.isZero_iff_subsingleton.mpr
    (localEquivRelative (TopCat.of (Fin d → ℝ)) 0 n).injective.subsingleton

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.RealLocalHomology.Cycles
