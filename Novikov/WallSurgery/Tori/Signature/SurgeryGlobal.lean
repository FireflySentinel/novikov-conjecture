module

public import Novikov.WallSurgery.Tori.Signature.SurgeryChains

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

theorem mem_range_sup_of_forall_local {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin (m + 1) → ℝ) M] (W : Set M) (hW : IsOpen W)
    (s : Chains ℤ M (m + 1)) (hs : boundary ℤ m s ∈ supportedIn ℤ W m)
    (h : ∀ x ∉ W, s ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ ({x}ᶜ : Set M) (m + 1)) :
    s ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ W (m + 1) := by
  obtain ⟨K, hK, rfl⟩ : ∃ K : Set M, IsCompact K ∧ Kᶜ = W :=
    ⟨Wᶜ, hW.isClosed_compl.isCompact, compl_compl W⟩
  have hc : (Chains.supportedComplex ℤ Kᶜ).projection.f (m + 1) s ∈
      (Relative.complex ℤ Kᶜ).cycles (m + 1) :=
    (Chains.supportedComplex ℤ Kᶜ).projection_mem_cycles.mpr hs
  have zero : (Relative.complex ℤ Kᶜ).cycleClass _ hc = 0 := by
    refine relative_point_ext (m + 1) K hK _ 0 (fun x hx => ?_)
    have hmaps : MapsTo (ContinuousMap.id M) Kᶜ ({x}ᶜ : Set M) :=
      fun y hy (e : y = x) => hy (by
        rw [e]
        exact hx)
    have hx' : (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f (m + 1)
        (push ℤ (ContinuousMap.id M) (m + 1) s) ∈
          (Relative.complex ℤ ({x}ᶜ : Set M)).cycles (m + 1) :=
      ChainMap.maps_cycles (Relative.inducedMap ℤ _ _ (ContinuousMap.id M) hmaps) hc
    rw [map_zero]
    refine (ChainMap.homologyMap_cycleClass _ _).trans
      (cycleClass_eq_zero_of_mem_range_sup ({x}ᶜ : Set M) (m + 1) _ hx' ?_)
    rw [push_id]
    exact h x (fun hxK => hxK hx)
  exact mem_range_sup_of_cycleClass_eq_zero _ _ _ hc zero

theorem push_eq_of_eqOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y))
    (S : Set X) (h : EqOn f g S) {n : ℕ} (c : Chains ℤ X n) (hc : c ∈ supportedIn ℤ S n) :
    push ℤ f n c = push ℤ g n c := by
  let val : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hv : c ∈ supportedIn ℤ (val '' univ) n := by
    rw [image_univ, show range val = S from Subtype.range_coe]
    exact hc
  obtain ⟨c', -, rfl⟩ := exists_push_eq val IsInducing.subtypeVal univ hv
  rw [push_comp, push_comp]
  exact congrArg (fun k => push ℤ k n c') (ContinuousMap.ext fun x => h x.2)

end Novikov.WallSurgery.Tori
