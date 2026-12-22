module

public import Novikov.WallSurgery.Tori.Normal.NovikovKunneth

@[expose] public section

noncomputable section

open CategoryTheory Set Function Module
open Novikov.PontryaginDef
open scoped TensorProduct

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

theorem mem_span_crossAt (m n i j q : ℕ) (h : i + j = q)
    (v : rationalCohomology (sphereTop (m+1)) (m+1))
    (hv0 : ∀ w : rationalCohomology (sphereTop (m+1)) 0,
      ∃ c : ℚ, w = c • rationalCohomologyUnit (sphereTop (m+1)))
    (hv1 : ∀ w : rationalCohomology (sphereTop (m+1)) (m+1), ∃ d : ℚ, w = d • v)
    (hv2 : ∀ j, j ≠ 0 → j ≠ m+1 → ∀ w : rationalCohomology (sphereTop (m+1)) j, w = 0)
    (a : rationalCohomology (torusTop n) i) (w : rationalCohomology (sphereTop (m+1)) j) :
    rationalCrossProductAt (torusTop n) (sphereTop (m+1)) i j q h a w ∈
      LinearMap.range
          (rationalCohomologyMap (topologicalProductFst (torusTop n) (sphereTop (m+1))) q) ⊔
        ⨆ h : m+1 ≤ q, LinearMap.range (crossMap (n := n) v q h) := by
  by_cases hj0 : j = 0
  · subst hj0
    subst h
    obtain ⟨c, rfl⟩ := hv0 w
    have e : rationalCrossProductAt (torusTop n) (sphereTop (m+1)) i 0 (i+0) rfl a
          (c • rationalCohomologyUnit (sphereTop (m+1))) =
        c • rationalCohomologyMap (topologicalProductFst (torusTop n) (sphereTop (m+1))) (i+0) a := by
      unfold rationalCrossProductAt
      rw [map_smul, rationalCohomologyUnit_pullback, rationalCupProduct_smul_right]
      exact congrArg (c • ·) (rationalCupProduct_unit_right _ i _)
    rw [e]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ c (LinearMap.mem_range_self _ _))
  by_cases hj : j = m+1
  · subst hj
    have hk : m+1 ≤ q := by omega
    have hi : i = q - (m+1) := by omega
    subst hi
    obtain ⟨d, rfl⟩ := hv1 w
    have e : rationalCrossProductAt (torusTop n) (sphereTop (m+1)) (q - (m+1)) (m+1) q h a
          (d • v) = d • crossMap (n := n) v q hk a := by
      unfold rationalCrossProductAt
      rw [map_smul, rationalCupProduct_smul_right]
      rfl
    rw [e]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem hk
      (Submodule.smul_mem _ d (LinearMap.mem_range_self _ _)))
  · have e : rationalCrossProductAt (torusTop n) (sphereTop (m+1)) i j q h a w = 0 := by
      unfold rationalCrossProductAt
      rw [hv2 j hj0 hj w, map_zero, cup_zero_right]
    rw [e]
    exact Submodule.zero_mem _

theorem mem_span_insert (m n i j q : ℕ) (h : i + j = q)
    (v : rationalCohomology (sphereTop (m+1)) (m+1))
    (hv0 : ∀ w : rationalCohomology (sphereTop (m+1)) 0,
      ∃ c : ℚ, w = c • rationalCohomologyUnit (sphereTop (m+1)))
    (hv1 : ∀ w : rationalCohomology (sphereTop (m+1)) (m+1), ∃ d : ℚ, w = d • v)
    (hv2 : ∀ j, j ≠ 0 → j ≠ m+1 → ∀ w : rationalCohomology (sphereTop (m+1)) j, w = 0)
    [∀ p, FiniteDimensional ℚ (rationalHomology (torusTop n) p)]
    [∀ p, FiniteDimensional ℚ (rationalHomology (sphereTop (m+1)) p)]
    (t : kunnethFamily n m i j) :
    singularCohomologyKunnethEquiv (torusTop n) (sphereTop (m+1)) q
        (gradedBidegreeInsert (kunnethFamily n m) q i j h t) ∈
      LinearMap.range
          (rationalCohomologyMap (topologicalProductFst (torusTop n) (sphereTop (m+1))) q) ⊔
        ⨆ h : m+1 ≤ q, LinearMap.range (crossMap (n := n) v q h) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy
  | tmul a w =>
    rw [kunneth_insert]
    exact mem_span_crossAt m n i j q h v hv0 hv1 hv2 a w

theorem mem_span_cross (m n q : ℕ)
    (v : rationalCohomology (sphereTop (m+1)) (m+1))
    (hv0 : ∀ w : rationalCohomology (sphereTop (m+1)) 0,
      ∃ c : ℚ, w = c • rationalCohomologyUnit (sphereTop (m+1)))
    (hv1 : ∀ w : rationalCohomology (sphereTop (m+1)) (m+1), ∃ d : ℚ, w = d • v)
    (hv2 : ∀ j, j ≠ 0 → j ≠ m+1 → ∀ w : rationalCohomology (sphereTop (m+1)) j, w = 0)
    (γ : rationalCohomology (topologicalProduct (torusTop n) (sphereTop (m+1))) q) :
    γ ∈ LinearMap.range
        (rationalCohomologyMap (topologicalProductFst (torusTop n) (sphereTop (m+1))) q) ⊔
      ⨆ h : m+1 ≤ q, LinearMap.range (crossMap (n := n) v q h) := by
  have hfT : ∀ p, FiniteDimensional ℚ (rationalHomology (torusTop n) p) :=
    finiteDimensional_torus_homology n
  have hfS : ∀ p, FiniteDimensional ℚ (rationalHomology (sphereTop (m+1)) p) :=
    finiteDimensional_sphere_homology (m+1)
  obtain ⟨φ, rfl⟩ :=
    (singularCohomologyKunnethEquiv (torusTop n) (sphereTop (m+1)) q).surjective γ
  have e : φ = ∑ i : Fin (q+1), gradedBidegreeInsert (kunnethFamily n m) q i.val (q - i.val)
      (by omega) (φ i.val (q - i.val) ⟨by omega⟩) :=
    bidegreeTotal_eq_sum (kunnethFamily n m) q φ
  rw [e, map_sum]
  exact Submodule.sum_mem _ fun i _ =>
    mem_span_insert m n i.val (q - i.val) q (by omega) v hv0 hv1 hv2 _

end Novikov.WallSurgery.Tori
