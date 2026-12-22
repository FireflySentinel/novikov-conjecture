module

public import Novikov.CollaredBoundaryClass

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov

theorem exists_generator_smul {A : Type*} [AddCommGroup A] {a : A}
    (h : ∃ e : A ≃ₗ[ℤ] ℤ, e a = 1) {s : ℤ} (hs : IsUnit s) :
    ∃ e : A ≃ₗ[ℤ] ℤ, e (s • a) = 1 := by
  obtain ⟨e, he⟩ := h
  have hss : s * s = 1 := by
    rcases Int.isUnit_iff.mp hs with rfl | rfl <;> rfl
  refine ⟨e.trans (LinearEquiv.smulOfUnit hs.unit), ?_⟩
  change s • e (s • a) = 1
  rw [map_zsmul, he, smul_eq_mul, smul_eq_mul, mul_one, hss]

theorem pointClass_push {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (n : ℕ)
    (i : C(M, N)) (hi : Function.Injective i) (c : Chains ℤ M n)
    (hc : c ∈ (singularComplex ℤ M).cycles n)
    (hc' : Chains.push ℤ i n c ∈ (singularComplex ℤ N).cycles n) (y : M) :
    pointClass n (Chains.push ℤ i n c) hc' (i y) =
      (Relative.inducedMap ℤ ({y}ᶜ : Set M) ({i y}ᶜ : Set N) i
        (fun _ hz e => hz (hi e))).homologyMap n (pointClass n c hc y) := by
  unfold pointClass
  refine (ChainMap.homologyMap_cycleClass _ _).trans (Eq.trans ?_
    (congrArg _ (ChainMap.homologyMap_cycleClass _ _)).symm)
  refine Eq.trans ?_ (ChainMap.homologyMap_cycleClass _ _).symm
  refine congrArg ((Relative.complex ℤ ({i y}ᶜ : Set N)).quotientMap n) (Subtype.ext ?_)
  rfl

theorem pointClass_push_of_notMem {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (n : ℕ)
    (i : C(M, N)) (c : Chains ℤ M n)
    (hc' : Chains.push ℤ i n c ∈ (singularComplex ℤ N).cycles n) (x : N) (hx : x ∉ range i) :
    pointClass n (Chains.push ℤ i n c) hc' x = 0 := by
  unfold pointClass
  refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
  have h0 : (Chains.supportedComplex ℤ ({x}ᶜ : Set N)).projection.f n (Chains.push ℤ i n c) =
      0 := by
    refine (Chains.supportedComplex ℤ ({x}ᶜ : Set N)).projection_eq_zero_iff.mpr ?_
    exact Chains.push_supportedIn ℤ i (U := ({x}ᶜ : Set N)) (A := univ)
      (fun y _ (e : i y = x) => hx ⟨y, e⟩) n
      (Chains.mem_supportedIn_univ c)
  have hz : (Chains.supportedComplex ℤ ({x}ᶜ : Set N)).projection.f n (Chains.push ℤ i n c) ∈
      (Relative.complex ℤ ({x}ᶜ : Set N)).cycles n := by
    rw [h0]
    exact Submodule.zero_mem _
  exact (congrArg ((Relative.complex ℤ ({x}ᶜ : Set N)).quotientMap n)
    (show (⟨_, hz⟩ : (Relative.complex ℤ ({x}ᶜ : Set N)).cycles n) = 0 from
      Subtype.ext h0)).trans (map_zero _)

end Novikov
