module

public import Novikov.WallSurgery.Tori.Signature.TraceCompat

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)
open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts instHausdorffSheet instCompactSheet
  instSecondCountableSheet

namespace Trace

variable {m r q : ℕ} (T : Trace m r q)

variable (A : Attach T)

theorem side_cases (y : A.target.space) (θ : I) :
    ∃ b, ∃ u : boxComplement (T.sheet b) (T.box b), A.map b u = y ∧
      ((u.1 ∉ openBox (T.sheet b) (T.box b) 2 ∧
          T.side A (y, θ) = T.pt b u.1 (1 - (θ : ℝ) / 2)) ∨
        ∃ t w, u.1 = T.box b (t, w) ∧ Real.sqrt 2 ≤ ‖w‖ ∧ ‖w‖ < 2 ∧
          T.side A (y, θ) = T.neckPoint b t w (neckCoordinate ‖w‖) ((θ : ℝ) / 2)) := by
  obtain ⟨b, u, rfl⟩ := A.cover y
  by_cases hu : u.1 ∈ openBox (T.sheet b) (T.box b) 2
  swap
  · exact ⟨b, u, rfl, Or.inl ⟨hu, by rw [T.side_map, T.half_outer hu]⟩⟩
  obtain ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩ := hu
  have h₂ : ‖w‖ < 2 := mem_ball_zero_iff.1 hw
  have h₁ : 1 < ‖w‖ := (T.mem_boxComplement (b := b) (z := (t, w))).1 (e.symm ▸ u.2)
  have pos : 0 < ‖w‖ := zero_lt_one.trans h₁
  rcases le_or_gt 0 (neckCoordinate ‖w‖) with ha | ha
  · refine ⟨b, u, rfl, Or.inr ⟨t, w, e.symm, sqrt_two_le_of_nonneg pos ha, h₂, ?_⟩⟩
    rw [T.side_map, ← e, T.half_box (z := (t, w)) h₂]
    change T.neckPoint (if 0 ≤ neckCoordinate ‖w‖ then b else !b) t w |neckCoordinate ‖w‖|
      ((θ : ℝ) / 2) = _
    rw [ite_eq_left ha, abs_of_nonneg ha]
  · obtain ⟨v, hv, hmap⟩ := T.exists_opposite A e.symm h₁ h₂
    have other : ‖(2 / ‖w‖ ^ 2) • w‖ < 2 := by
      rw [norm_inversion pos, div_lt_iff₀ pos]
      linarith
    have na : neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ = -neckCoordinate ‖w‖ := by
      rw [norm_inversion pos, neckCoordinate_two_div]
    have ha' : 0 ≤ neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ := na ▸ neg_nonneg.2 ha.le
    have pos' : 0 < ‖(2 / ‖w‖ ^ 2) • w‖ := by
      rw [norm_inversion pos]
      positivity
    refine ⟨!b, v, hmap, Or.inr ⟨t, _, hv, sqrt_two_le_of_nonneg pos' ha', other, ?_⟩⟩
    rw [← hmap, T.side_map, hv, T.half_box (z := (t, (2 / ‖w‖ ^ 2) • w)) other]
    change T.neckPoint (if 0 ≤ neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ then !b else !(!b)) t
      ((2 / ‖w‖ ^ 2) • w) |neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖| ((θ : ℝ) / 2) = _
    rw [ite_eq_left ha', abs_of_nonneg ha']

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
