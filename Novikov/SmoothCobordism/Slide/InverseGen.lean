module

public import Novikov.SmoothCobordism.Slide.InversePairs

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u
theorem unit_of_generators {M H : Type*} [AddCommGroup M] [AddCommGroup H] (E₀ e : M ≃ₗ[ℤ] ℤ)
    (MI : M) (w : ℤˣ) (he : e.symm 1 = (w : ℤ) • MI) (T : M →ₗ[ℤ] H) :
    ∃ v : ℤˣ, T (E₀.symm 1) = (v : ℤ) • T MI := by
  have h₄ : (w : ℤ) * e MI = 1 := by
    have h₅ := congrArg e he
    rw [e.apply_symm_apply, map_zsmul, zsmul_eq_mul, Int.cast_id] at h₅
    exact h₅.symm
  have hMIE : MI = E₀ MI • E₀.symm 1 := by
    apply E₀.injective
    rw [map_zsmul, E₀.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id]
  have h₆ : e MI = E₀ MI * e (E₀.symm 1) := by
    conv_lhs => rw [hMIE]
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  have hunit : IsUnit (E₀ MI) := by
    rw [h₆] at h₄
    exact IsUnit.of_mul_eq_one (e (E₀.symm 1) * w) (by linear_combination h₄)
  obtain ⟨v, hv⟩ := hunit
  refine ⟨v, ?_⟩
  have h₇ : T MI = (v : ℤ) • T (E₀.symm 1) := by
    rw [hv, ← map_zsmul]
    exact congrArg T hMIE
  rw [h₇, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

theorem relative_triple_comp {K L A B : Type*} [TopologicalSpace K] [TopologicalSpace L]
    [TopologicalSpace A] [TopologicalSpace B] (f : C(K, L)) (g : C(L, A)) (h : C(A, B))
    (l : C(K, B)) (hl : h.comp (g.comp f) = l) {N : Set K} {M : Set L} {P : Set A} {Q : Set B}
    (hf : MapsTo f N M) (hg : MapsTo g M P) (hh : MapsTo h P Q) (hlm : MapsTo l N Q) (n : ℕ)
    (γ : Relative.Homology ℤ N n) :
    (Relative.inducedMap ℤ P Q h hh).homologyMap n
        ((Relative.inducedMap ℤ M P g hg).homologyMap n
          ((Relative.inducedMap ℤ N M f hf).homologyMap n γ)) =
      (Relative.inducedMap ℤ N Q l hlm).homologyMap n γ := by
  obtain ⟨z, hz, rfl⟩ := (Relative.complex ℤ N).exists_representative n γ
  obtain ⟨d, rfl⟩ := (supportedComplex ℤ N).shortExact.surjective n z
  change Chains ℤ K n at d
  subst hl
  rw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass,
    ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
  refine congrArg ((Relative.complex ℤ Q).quotientMap n) (Subtype.ext ?_)
  change (supportedComplex ℤ Q).projection.f n (push ℤ h n (push ℤ g n (push ℤ f n d))) =
    (supportedComplex ℤ Q).projection.f n (push ℤ (h.comp (g.comp f)) n d)
  rw [push_comp, push_comp]
  rfl

end Novikov.SmoothCobordism.Slide.Inverse
