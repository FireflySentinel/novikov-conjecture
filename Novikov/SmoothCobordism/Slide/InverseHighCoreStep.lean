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

section Exact

variable {R : Type*} [CommRing R] {A B C : OAI.Topology.SingularHomology.Complex.{u} R}
  {f : ChainMap A B} {g : ChainMap B C} (S : ShortExact f g)

def connectingDeg (n m : ℕ) (h : n + 1 = m) : C.Homology m →ₗ[R] A.Homology n := by
  subst h
  exact S.connecting n

theorem range_connectingDeg_comp (n m : ℕ) (h : n + 1 = m) {H : Type*} [AddCommGroup H]
    [Module R H] (ι : H →ₗ[R] C.Homology m) (hι : Function.Surjective ι) (w : A.Homology n) :
    (∃ v, connectingDeg S n m h (ι v) = w) ↔ f.homologyMap n w = 0 := by
  subst h
  refine ⟨?_, fun hw => ?_⟩
  · rintro ⟨v, rfl⟩
    exact (S.exact_left n).apply_apply_eq_zero (ι v)
  · obtain ⟨t, ht⟩ := (S.exact_left n w).mp hw
    obtain ⟨v, rfl⟩ := hι t
    exact ⟨v, ht⟩

theorem injective_connectingDeg_comp (n m : ℕ) (h : n + 1 = m) {H : Type*} [AddCommGroup H]
    [Module R H] (ι : H →ₗ[R] C.Homology m) (hι : Function.Injective ι)
    (hB : Subsingleton (B.Homology m)) : Function.Injective fun v => connectingDeg S n m h (ι v) := by
  subst h
  refine Function.Injective.comp (g := S.connecting n) (f := ι) ?_ hι
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  obtain ⟨w', rfl⟩ := (S.exact_right n w).mp hw
  rw [Subsingleton.elim w' 0, map_zero]

include S in
theorem surjective_of_subsingleton_right (n : ℕ) (hC : Subsingleton (C.Homology n)) :
    Function.Surjective (f.homologyMap n) := fun w =>
  (S.exact_middle n w).mp (Subsingleton.elim _ _)

end Exact

universe v w

theorem connecting_of_chains {R : Type*} [CommRing R]
    {A B C : OAI.Topology.SingularHomology.Complex.{u} R}
    {K : OAI.Topology.SingularHomology.Complex.{v} R}
    {Z : OAI.Topology.SingularHomology.Complex.{w} R}
    {f : ChainMap A B} {g : ChainMap B C} (S : ShortExact f g) (n : ℕ) (x' : A.M n)
    (y' : B.M (n + 1)) (h : f.f n x' = B.d n y') (cK : ChainMap K C) (cZ : ChainMap Z A)
    (κ : K.M (n + 1)) (hκ : κ ∈ K.cycles (n + 1)) (ζ : Z.M n) (hζ : ζ ∈ Z.cycles n)
    (e₁ : cK.f (n + 1) κ = g.f (n + 1) y') (e₂ : cZ.f n ζ = x') :
    S.connecting n (cK.homologyMap (n + 1) (K.cycleClass κ hκ)) =
      cZ.homologyMap n (Z.cycleClass ζ hζ) := by
  have h₁ : cK.homologyMap (n + 1) (K.cycleClass κ hκ) =
      C.cycleClass _ (S.image_cycle n x' y' h) := by
    rw [ChainMap.homologyMap_cycleClass]
    exact congrArg (C.quotientMap (n + 1)) (Subtype.ext e₁)
  have h₂ : cZ.homologyMap n (Z.cycleClass ζ hζ) = A.cycleClass x' (S.preimage_cycle n x' y' h) := by
    rw [ChainMap.homologyMap_cycleClass]
    exact congrArg (A.quotientMap n) (Subtype.ext e₂)
  rw [h₁, h₂]
  exact S.connecting_apply h

end Novikov.SmoothCobordism.Slide.Inverse
