module

public import Novikov.SmoothStructure.Handle.EngulfSheet
public import Novikov.SmoothStructure.Handle.SphereDomain

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

theorem exists_engulf_sphere {k n q : ℕ} (h : k + n = q + 2) (hn : 2 ≤ n) (hq : 3 ≤ q)
    {τ σ : DiffStructure (manifoldModel (q + 1 + 1))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))}
    (hτ : (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) id univ)
    (Γ : τ.Concordance σ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (U : Opens ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hU : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      2 - δ < ‖w.1.1‖ ∨ (w.2 : ℝ) < δ → w ∈ U)
    (hΓ : Γ.total.restrict U = (τ.prod interval).restrict U)
    (K : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval))
    (hK : IsCompact K) (hK2 : ∀ w ∈ K, ‖w.1.1‖ ≤ 2)
    (hK0 : ∀ w ∈ K, ‖w.1.1‖ = 2 ∨ w.2 = 0 → ‖w.1.2‖ < 2) :
    ∃ θ : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      Γ.total.Smooth Γ.total θ ∧ Γ.total.Smooth Γ.total θ.symm ∧
      (∃ C : Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval),
        IsCompact C ∧ (∀ w ∈ C, ‖w.1.1‖ < 2 ∧ 0 < (w.2 : ℝ)) ∧ ∀ w ∉ C, θ w = w) ∧
      (∀ w, (θ w).2 = 1 ↔ w.2 = 1) ∧
      ∀ w ∈ K, ‖(θ.symm w).1.2‖ < 2 := by
  have bd : ∀ m : SphereDomain h, ‖first (sphereConstraint h) m‖ = 1 ↔
      m ∈ (manifoldModel (q + 1)).boundary (SphereDomain h) := fun m =>
    (HandleDomain.mem_boundary_iff (sphereConstraint h) m).symm
  have unit : ‖(EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  have m0 : SphereDomain h := spherePoint h 0 (EuclideanSpace.single ⟨0, by omega⟩ 1)
    (by rw [norm_zero]; exact zero_le_one) unit
  have sph : ∀ x : SphereDomain h, PathConnectedSpace (SphereDomain h) ∧
      ∃ r : ℕ, Nonempty (FundamentalGroup (SphereDomain h) x ≃* Multiplicative (Fin r → ℤ)) :=
    fun x => exists_fundamentalGroup_sphereDomain h hn x
  have : PathConnectedSpace (SphereDomain h) := (sph m0).1
  obtain ⟨p0, low⟩ : ∃ p : SphereDomain h, ‖first (sphereConstraint h) p‖ < 1 := by
    refine ⟨spherePoint h 0 (EuclideanSpace.single ⟨0, by omega⟩ 1)
      (by rw [norm_zero]; exact zero_le_one) unit, ?_⟩
    have a : first (sphereConstraint h)
        (spherePoint h 0 (EuclideanSpace.single ⟨0, by omega⟩ 1)
          (by rw [norm_zero]; exact zero_le_one) unit) = 0 :=
      first_point (sphereConstraint h) _ _
    rw [a, norm_zero]
    exact zero_lt_one
  obtain ⟨e, -, ef, es, et, ei⟩ := exists_local_polar h (p0, 0) low
  have inΩ : ∀ p : SphereDomain h × ℝ, ((2 : ℝ) • first (sphereConstraint h) p.1,
      Real.exp p.2 • second (sphereConstraint h) p.1) ∈ e.target ↔
      ‖first (sphereConstraint h) p.1‖ < 1 := by
    intro p
    rw [et]
    change ‖(polar h p).1‖ < 2 ∧ (polar h p).2 ≠ 0 ↔ _
    rw [norm_polar_first]
    refine ⟨fun a => by linarith [a.1], fun a => ⟨by linarith, fun c => ?_⟩⟩
    have := norm_polar_second h p
    rw [c, norm_zero] at this
    exact (Real.exp_pos p.2).ne this
  have left : ∀ p : SphereDomain h × ℝ, ‖first (sphereConstraint h) p.1‖ < 1 →
      e.symm ((2 : ℝ) • first (sphereConstraint h) p.1,
        Real.exp p.2 • second (sphereConstraint h) p.1) = p := by
    intro p hp
    have a : p ∈ e.source := by
      rw [es]
      exact hp
    have b := e.left_inv a
    rw [ef] at b
    exact b
  have right : ∀ z ∈ e.target, ((2 : ℝ) • first (sphereConstraint h) (e.symm z).1,
      Real.exp (e.symm z).2 • second (sphereConstraint h) (e.symm z).1) = z := by
    intro z hz
    have a := e.right_inv hz
    rw [ef] at a
    exact a
  obtain ⟨θ, θs, θi, ⟨C, Cc, Cp, out⟩, top, Kp⟩ := exists_sheet_engulf (M := SphereDomain h) hq
    (fun x => (sph x).2) (first (sphereConstraint h)) (second (sphereConstraint h))
    (contMDiff_first (sphereConstraint h)) (contMDiff_second (sphereConstraint h))
    (norm_first_le (sphereConstraint h)) bd (norm_second_sphere h) e.target e.open_target
    e.symm ei inΩ left right hτ hτ' Γ hδ hδ1 U hU hΓ K hK hK0
  refine ⟨θ, θs, θi, ⟨C, Cc, fun w hw => (Cp w hw).2, out⟩, top, fun w hw => ?_⟩
  by_cases c : w.1 ∈ e.target
  · exact (Kp w hw c).2
  have a : θ.symm w = w := by
    have b := out w fun k => c (Cp w k).1
    conv_lhs => rw [← b]
    exact θ.symm_apply_apply w
  rw [a]
  by_cases x2 : ‖w.1.1‖ = 2
  · exact hK0 w hw (Or.inl x2)
  have z : w.1.2 = 0 := by
    by_contra ne
    refine c ?_
    rw [et]
    exact ⟨lt_of_le_of_ne (hK2 w hw) x2, ne⟩
  rw [z, norm_zero]
  exact two_pos

end Novikov
