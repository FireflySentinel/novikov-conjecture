module

public import Novikov.SmoothCobordism.Slide.InverseHandles

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Novikov.Fibering Inverse

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s : ℕ} {x : c.total}

theorem subsingleton_relative_of_cover {X E E' : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace E'] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E'] (p : C(E, X)) (p' : C(E', X))
    (hp : IsCoveringMap p) (hp' : IsCoveringMap p') (hs : Surjective p) (A : Set X) (n : ℕ)
    (h : Subsingleton (Relative.Homology ℤ (p ⁻¹' A) n)) :
    Subsingleton (Relative.Homology ℤ (p' ⁻¹' A) n) := by
  obtain ⟨y⟩ : Nonempty E' := PathConnectedSpace.nonempty
  obtain ⟨z, hz⟩ := hs (p' y)
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp'.existsUnique_continuousMap_lifts p z y hz.symm
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := hp.existsUnique_continuousMap_lifts p' y z hz
  have hFp (a : E) : p' (F a) = p a := congrFun hF a
  have hGp (a : E') : p (G a) = p' a := congrFun hG a
  have hFG : F.comp G = ContinuousMap.id E' := by
    refine DFunLike.coe_injective (hp'.eq_of_comp_eq (F.comp G).continuous continuous_id
      (funext fun a => ?_) y ?_)
    · change p' (F (G a)) = p' a
      rw [hFp, hGp]
    · change F (G y) = y
      rw [hG0, hF0]
  have hG' : MapsTo G (p' ⁻¹' A) (p ⁻¹' A) := fun a ha => by
    change p (G a) ∈ A
    rw [hGp]
    exact ha
  have hF' : MapsTo F (p ⁻¹' A) (p' ⁻¹' A) := fun a ha => by
    change p' (F a) ∈ A
    rw [hFp]
    exact ha
  have hcomp : (Relative.inducedMap ℤ _ _ F hF').comp (Relative.inducedMap ℤ _ _ G hG') =
      ChainMap.id (Relative.complex ℤ (p' ⁻¹' A)) := by
    refine ChainMap.ext (funext fun m => LinearMap.ext fun w => ?_)
    obtain ⟨w, rfl⟩ := (supportedComplex ℤ (p' ⁻¹' A)).shortExact.surjective m w
    refine congrArg ((supportedComplex ℤ (p' ⁻¹' A)).projection.f m) ?_
    have e (w : Chains ℤ E' m) : push ℤ F m (push ℤ G m w) = w := by
      rw [push_comp, hFG, push_id]
    exact e w
  refine subsingleton_of_forall_eq 0 fun w => ?_
  have e : w = (Relative.inducedMap ℤ _ _ F hF').homologyMap n
      ((Relative.inducedMap ℤ _ _ G hG').homologyMap n w) := by
    rw [← LinearMap.comp_apply, ← ChainMap.homologyMap_comp, hcomp, ChainMap.homologyMap_id,
      LinearMap.id_apply]
  rw [e, Subsingleton.elim ((Relative.inducedMap ℤ _ _ G hG').homologyMap n w) 0, map_zero]

theorem exists_sum_lift_eq {π H γ : Type*} [Group π] [AddCommGroup H] [Fintype γ] [DecidableEq γ]
    (T : π →* Module.End ℤ H) (t : γ → H)
    (ht : Surjective (Finsupp.linearCombination ℤ fun y : π × γ => T y.1 (t y.2))) (v : H) :
    ∃ u : γ → MonoidAlgebra ℤ π, ∑ i, MonoidAlgebra.lift ℤ (Module.End ℤ H) π T (u i) (t i) = v := by
  let φ : (γ → MonoidAlgebra ℤ π) →+ H := AddMonoidHom.mk'
    (fun u => ∑ i, MonoidAlgebra.lift ℤ (Module.End ℤ H) π T (u i) (t i)) fun u u' => by
      simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  suffices h : v ∈ φ.range from h
  obtain ⟨y, rfl⟩ := ht v
  rw [Finsupp.linearCombination_apply]
  refine sum_mem fun a _ => zsmul_mem (AddMonoidHom.mem_range.mpr
    ⟨Pi.single a.2 (MonoidAlgebra.single a.1 1), ?_⟩) _
  change ∑ i, MonoidAlgebra.lift ℤ (Module.End ℤ H) π T
    (Pi.single (M := fun _ => MonoidAlgebra ℤ π) a.2 (MonoidAlgebra.single a.1 1) i) (t i) = _
  rw [Finset.sum_eq_single a.2]
  · rw [Pi.single_eq_same, MonoidAlgebra.lift_single, one_smul]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, map_zero, LinearMap.zero_apply]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem Marking.exists_leftInverse {α β : ℕ} [ConnectedSpace c.total] {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (h0 : ∀ l < q + 2, ξ.criticalOfIndex l = ∅) {E : Type u} [TopologicalSpace E]
    [SimplyConnectedSpace E] {π : Type u} [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π)
    (hH : Subsingleton (Relative.Homology ℤ (p ⁻¹' range c.lower) (q + 2))) :
    ∃ N : Matrix (Fin β) (Fin α) (MonoidAlgebra ℤ (FundamentalGroup c.total x)),
      N * Matrix.of m.entry = 1 := by
  obtain ⟨H, _, T, b, t, hb, ht, hs, -⟩ := Inverse.exists_handle_data m hord h0
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  have : SimplyConnectedSpace (PathCover x) := simplyConnectedSpace_pathCover
  have : LocallyPathConnectedSpace E :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hp.isCoveringMap.isLocalHomeomorph
  have : LocallyPathConnectedSpace (PathCover x) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hcov.isLocalHomeomorph
  have hsurj := hs (subsingleton_relative_of_cover p (coverProj c x) hp.isCoveringMap hcov
    hp.surjective _ _ hH)
  have Bb := bijective_sum_lift T b hb
  choose N hN using fun j => exists_sum_lift_eq T t hsurj (b j)
  refine ⟨Matrix.of N, ?_⟩
  set A := MonoidAlgebra.lift ℤ (Module.End ℤ H) (FundamentalGroup c.total x) T with hA
  have e : ∀ j, (Matrix.of N * Matrix.of m.entry) j =
      (1 : Matrix (Fin β) (Fin β) (MonoidAlgebra ℤ (FundamentalGroup c.total x))) j := by
    intro j
    have hj : ∑ l, A ((Matrix.of N * Matrix.of m.entry) j l) (b l) =
        ∑ l, A ((1 : Matrix (Fin β) (Fin β)
          (MonoidAlgebra ℤ (FundamentalGroup c.total x))) j l) (b l) := by
      have h1 : ∑ l, A ((1 : Matrix (Fin β) (Fin β)
          (MonoidAlgebra ℤ (FundamentalGroup c.total x))) j l) (b l) = b j := by
        rw [Finset.sum_eq_single j]
        · rw [Matrix.one_apply_eq, map_one, Module.End.one_apply]
        · intro l _ hl
          rw [Matrix.one_apply_ne hl.symm, map_zero, LinearMap.zero_apply]
        · exact fun h => (h (Finset.mem_univ j)).elim
      rw [h1]
      refine Eq.trans ?_ (hN j)
      simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, LinearMap.sum_apply, map_mul,
        Module.End.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_sum, ← ht]
    exact Bb.1 hj
  exact funext e

end Novikov.SmoothCobordism.Slide
