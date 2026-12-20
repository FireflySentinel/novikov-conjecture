module

public import OAI.AlgebraicTopology.Cohomology.Singular.ChainDual
public import OAI.AlgebraicTopology.Cohomology.Singular.Representatives
public import OAI.AlgebraicTopology.Cohomology.Singular.ChainRepresentatives
public import OAI.AlgebraicTopology.Cohomology.Singular.Evaluation
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace OAI.AlgebraicTopology.Cohomology.Singular.UniversalCoefficient

noncomputable section

open _root_.CategoryTheory

variable {F : Type} [Field F]

theorem functionalFactors_of_vanishesOnKernel
    {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (f : V →ₗ[F] W) (φ : V →ₗ[F] F)
    (hφ : ∀ v : V, f v = 0 → φ v = 0) :
    ∃ ψ : W →ₗ[F] F, ψ.comp f = φ := by
  have hmem : φ ∈ (LinearMap.ker f).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    exact hφ
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker f] at hmem
  exact hmem

theorem cochainClass_eq_zero_of_vanishesOnCycles (K : SSet.{0}) (n : ℕ)
    (c : Representatives.cochainCocycles (Basic.simplicialCochains K (ModuleCat.of F F)) n)
    (hc : ∀ z : ChainRepresentatives.chainCycles (ChainDual.simplicialScalarChains (R := F) K) n,
      ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) n c.val z.val = 0) :
    Representatives.cochainClass (Basic.simplicialCochains K (ModuleCat.of F F)) n c = 0 := by
  let C := ChainDual.simplicialScalarChains (R := F) K
  let D := Basic.simplicialCochains K (ModuleCat.of F F)
  let φ : C.X n →ₗ[F] F := ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) n c.val
  obtain ⟨ψ, hψ⟩ := functionalFactors_of_vanishesOnKernel (C.sc n).g.hom φ
    (fun z hz => hc ⟨z, hz⟩)
  let p : (D.sc n).X₁ :=
    (ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) ((ComplexShape.up ℕ).prev n)).symm ψ
  have hp : (D.sc n).f p = (c : D.X n) := by
    apply (ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) n).injective
    change ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) n
      (D.d ((ComplexShape.up ℕ).prev n) n p) = φ
    rw [ChainDual.degreewiseChainDualEquiv_d]
    have he : ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F)
        ((ComplexShape.up ℕ).prev n) p = ψ :=
      (ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F)
        ((ComplexShape.up ℕ).prev n)).apply_symm_apply ψ
    rw [he]
    exact hψ
  apply (Representatives.cochainClass_eq_zero_iff D n c).mpr
  exact ⟨p, Subtype.ext hp⟩

theorem exists_cocycle_realizing_homologyFunctional (K : SSet.{0}) (n : ℕ)
    (L : (ChainDual.simplicialScalarChains (R := F) K).homology n →ₗ[F] F) :
    ∃ c : Representatives.cochainCocycles (Basic.simplicialCochains K (ModuleCat.of F F)) n,
      ∀ z : ChainRepresentatives.chainCycles (ChainDual.simplicialScalarChains (R := F) K) n,
        ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) n c.val z.val =
          L (ChainRepresentatives.chainClass (ChainDual.simplicialScalarChains (R := F) K) n z) := by
  let C := ChainDual.simplicialScalarChains (R := F) K
  let D := Basic.simplicialCochains K (ModuleCat.of F F)
  obtain ⟨φ, hφ⟩ := (L.comp (ChainRepresentatives.chainClass C n)).exists_extend
  let c : D.X n := (ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) n).symm φ
  have hbound : φ.comp (C.sc n).f.hom = 0 := by
    ext z
    have hz := LinearMap.congr_fun hφ (ChainRepresentatives.chainBoundaryMap C n z)
    change φ ((C.sc n).f z) = L (ChainRepresentatives.chainClass C n (ChainRepresentatives.chainBoundaryMap C n z)) at hz
    rw [ChainRepresentatives.chainClass_boundary, map_zero] at hz
    change φ ((C.sc n).f z) = 0
    exact hz
  have hc : c ∈ Representatives.cochainCocycles D n := by
    change (D.d n ((ComplexShape.up ℕ).next n)) c = 0
    apply (ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) ((ComplexShape.up ℕ).next n)).injective
    rw [ChainDual.degreewiseChainDualEquiv_d, map_zero]
    have he : ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) n c = φ :=
      (ChainDual.degreewiseChainDualEquiv K (ModuleCat.of F F) n).apply_symm_apply φ
    rw [he]
    exact hbound
  refine ⟨⟨c, hc⟩, fun z => ?_⟩
  have hz := LinearMap.congr_fun hφ z
  simpa only [c, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    Submodule.subtype_apply] using hz

theorem simplicialHomologyEvaluation_injective (K : SSet.{0}) (n : ℕ) :
    Function.Injective (Evaluation.simplicialHomologyEvaluation K (ModuleCat.of F F) n) := by
  intro a b hab
  let C := ChainDual.simplicialScalarChains (R := F) K
  let D := Basic.simplicialCochains K (ModuleCat.of F F)
  have hzero : Evaluation.simplicialHomologyEvaluation K (ModuleCat.of F F) n (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  obtain ⟨c, hc⟩ := Representatives.cochainClass_surjective D n (a - b)
  have hc0 : Representatives.cochainClass D n c = 0 := by
    apply cochainClass_eq_zero_of_vanishesOnCycles K n c
    intro z
    have hz : Evaluation.simplicialHomologyEvaluation K (ModuleCat.of F F) n
        (Representatives.cochainClass D n c) (ChainRepresentatives.chainClass C n z) = 0 := by
      rw [hc, hzero]
      rfl
    exact (Evaluation.simplicialHomologyEvaluation_class_class K (ModuleCat.of F F) n c z).symm.trans hz
  exact sub_eq_zero.mp (hc.symm.trans hc0)

theorem simplicialHomologyEvaluation_surjective (K : SSet.{0}) (n : ℕ) :
    Function.Surjective (Evaluation.simplicialHomologyEvaluation K (ModuleCat.of F F) n) := by
  intro L
  obtain ⟨c, hc⟩ := exists_cocycle_realizing_homologyFunctional K n L
  refine ⟨Representatives.cochainClass (Basic.simplicialCochains K (ModuleCat.of F F)) n c, ?_⟩
  ext h
  obtain ⟨z, rfl⟩ := ChainRepresentatives.chainClass_surjective (ChainDual.simplicialScalarChains (R := F) K) n h
  rw [Evaluation.simplicialHomologyEvaluation_class_class]
  exact hc z

def simplicialUniversalCoefficientEquiv (K : SSet.{0}) (n : ℕ) :
    (Basic.simplicialCochains K (ModuleCat.of F F)).homology n ≃ₗ[F]
      Module.Dual F ((ChainDual.simplicialScalarChains (R := F) K).homology n) :=
  LinearEquiv.ofBijective (Evaluation.simplicialHomologyEvaluation K (ModuleCat.of F F) n)
    ⟨simplicialHomologyEvaluation_injective K n,
      simplicialHomologyEvaluation_surjective K n⟩

@[simp]
theorem simplicialUniversalCoefficientEquiv_apply (K : SSet.{0}) (n : ℕ)
    (c : (Basic.simplicialCochains K (ModuleCat.of F F)).homology n) :
    simplicialUniversalCoefficientEquiv K n c =
      Evaluation.simplicialHomologyEvaluation K (ModuleCat.of F F) n c := rfl

def singularUniversalCoefficientEquiv (X : TopCat.{0}) (n : ℕ) :
    Basic.singularCohomology (ModuleCat.of F F) X n ≃ₗ[F]
      Module.Dual F ((Evaluation.singularScalarChains (R := F) X).homology n) :=
  simplicialUniversalCoefficientEquiv (TopCat.toSSet.obj X) n

@[simp]
theorem singularUniversalCoefficientEquiv_apply (X : TopCat.{0}) (n : ℕ)
    (c : Basic.singularCohomology (ModuleCat.of F F) X n) :
    singularUniversalCoefficientEquiv X n c =
      Evaluation.singularEvaluation (ModuleCat.of F F) X n c := rfl

end

end OAI.AlgebraicTopology.Cohomology.Singular.UniversalCoefficient
