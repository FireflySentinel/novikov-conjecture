module

public import Novikov.WallSurgery.Tori.Signature.SurgeryAssemblyNumber
public import Novikov.WallSurgery.Tori.Signature.SurgeryAssemblyPiece
public import Novikov.WallSurgery.Tori.Signature.SurgeryAssemblyChart
public import Novikov.WallSurgery.Tori.CobordismEquiv
public import Novikov.HomotopySphere.EvenSurgery.Closing.AlmostParallelizable

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold closedModel)
open HomotopySphere (IsParallelizable)

attribute [local instance] ClosedOrientedManifold.charts

theorem Cobordism.exists_surgery_stack_of_box {k n : ℕ} (h : 5 ≤ k + n) (he : Even (k + n))
    (s : SignatureIndex k n) :
    ∃ (m : ℕ) (C : CollarChart (q := m + 1) k n s.complement.length s.1.card)
      (_ : s.complement.length + (m + 1) = k + 1 + n)
      (M : CompactManifold.{0} (closedModel (m + 1))) (D : HomotopySphere.EvenSurgery.Closing.Disc M)
      (_ : IsParallelizable D.exterior),
      ∀ {y : StructureRep k n} (c₁ : Cobordism y y) (_ : c₁.Marking), c₁.HasObstruction 0 →
        ∀ (B : NormalBox (shrinkRep c₁.data.2) s.complement.length m), B.manifold = M →
          (∀ p : c₁.data.2.manifold,
            15 / 16 ≤ ‖((c₁.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ →
              p ∈ B.outside) →
          (∀ a w, (c₁.data.2.map (B.box (a, w))).2 = torusMk (C.torusPoint a w)) →
          ∃ (cs : Cobordism y y) (κ : ℚ), κ ≠ 0 ∧
            ∀ (ms : cs.Marking) (Cs : Cobordism.Closure ms) (s' : SignatureIndex k n),
              Cs.number s' = if s' = s then κ else 0 := by
  have hdeg : 0 < s.degree :=
    Nat.div_pos (Nat.le_of_dvd (by omega) s.2) (by omega)
  obtain ⟨j, hj⟩ : ∃ j, s.degree = j + 1 := ⟨s.degree - 1, by omega⟩
  have h4 : 4 * s.degree = k + 1 + s.1.card := Nat.mul_div_cancel' s.2
  have hm : 4 * j + 3 + 1 = 4 * s.degree := by omega
  obtain ⟨C, hC⟩ := exists_signatureChart s (q := 4 * j + 3 + 1) (by omega)
  obtain ⟨N₀, M, e₀, D, hMc, par, -, hsig₀⟩ :=
    HomotopySphere.EvenSurgery.exists_almostParallelizable_signature_ne_zero j
  obtain ⟨N, e, hN, hNc, hsig⟩ : ∃ (N : ClosedOrientedManifold.{0} (4 * s.degree))
      (_ : M.carrier ≃ₘ⟮closedModel (4 * j + 3 + 1), 𝓘(ℝ, Fin (4 * s.degree) → ℝ)⟯ N.space),
      PontryaginDef.IsSmoothAtlas N ∧ ConnectedSpace N.space ∧ ordinarySignature N ≠ 0 := by
    rw [hj]
    exact exists_smoothModel (by omega) M N₀ e₀ hsig₀
  have hd : s.complement.length + (4 * j + 3 + 1) = k + 1 + n := by
    have h₁ := s.length_add
    omega
  refine ⟨4 * j + 3, C, hd, M, D, par, fun {y} c₁ m₁ hc₁ B hB outer hτ => ?_⟩
  obtain ⟨Cz⟩ := Cobordism.nonempty_closure h he m₁
  subst hB
  obtain ⟨cs, mc, C₁, κ, hκ, hnum⟩ := exists_number_of_box h he s hm c₁ m₁ Cz
    (fun C₀ s' => C₀.number_eq_zero h hc₁ s') B outer
    ⟨fun p => chartTorus C p.1 p.2, continuous_chartTorus C⟩
    (fun a w => (hτ a w).trans (torusMk_torusPoint C a w)) hC N hN hsig e
  obtain ⟨θ, hθ⟩ := cs.exists_obstruction h he
  refine ⟨cs, κ, hκ, fun ms Cs s' => ?_⟩
  rw [Cs.number_eq_of_obstruction h he C₁ hθ hθ s', hnum]

theorem Cobordism.exists_surgery_stack_pos {k n : ℕ} (h : 5 ≤ k + n) (he : Even (k + n))
    (y : StructureRep k n) (hk : 0 < k) (s : SignatureIndex k n) :
    ∃ (cs : Cobordism y y) (κ : ℚ), κ ≠ 0 ∧
      ∀ (ms : cs.Marking) (Cs : Cobordism.Closure ms) (s' : SignatureIndex k n),
        Cs.number s' = if s' = s then κ else 0 := by
  obtain ⟨m, C, hd, M, D, par, H⟩ := Cobordism.exists_surgery_stack_of_box h he s
  obtain ⟨c₁, hc₁⟩ := Cobordism.of_sEquiv h he (sEquiv_refl y)
  obtain ⟨m₁⟩ := c₁.nonempty_marking
  refine H c₁ m₁ hc₁ (C.normalBox hk c₁.data.2 hd M D par) rfl (fun p hp => ?_) fun a w => ?_
  · rintro ⟨q, -, rfl⟩
    change 15 / 16 ≤ ‖((c₁.data.2.map (c₁.data.2.collar.toFun (C.point hk q))).1 :
      EuclideanSpace ℝ (Fin (k + 1)))‖ at hp
    rw [c₁.data.2.collar.map_toFun, C.radius_point hk q] at hp
    have h₁ := (CollarChart.heightBall_mem (C.fiber q.2).2.1).1
    linarith
  · change (c₁.data.2.map (c₁.data.2.collar.toFun (C.point hk (a, w)))).2 = _
    rw [c₁.data.2.collar.map_toFun, chartTorus_eq_box C a w hk, torusMk_torusPoint]

end Novikov.WallSurgery.Tori
