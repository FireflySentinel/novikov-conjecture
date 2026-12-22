module

public import Novikov.WallSurgery.Tori.Signature.TraceGlue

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

theorem half_compat {b c : Bool} (hc : c = (!b)) (u : boxComplement (T.sheet b) (T.box b))
    (v : boxComplement (T.sheet c) (T.box c)) (θ : I) (h : A.map b u = A.map c v) :
    T.half b u.1 θ = T.half c v.1 θ := by
  obtain ⟨t, w, h₁, h₂, hu, hv⟩ := T.overlap_data A hc h
  have pos : 0 < ‖w‖ := zero_lt_one.trans h₁
  have other : ‖(2 / ‖w‖ ^ 2) • w‖ < 2 := by
    rw [norm_inversion pos, div_lt_iff₀ pos]
    linarith
  have na : neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ = -neckCoordinate ‖w‖ := by
    rw [norm_inversion pos, neckCoordinate_two_div]
  rw [hu, hv, T.half_box (z := (t, w)) h₂, T.half_box (z := (t, (2 / ‖w‖ ^ 2) • w)) other]
  change T.neckPoint (if 0 ≤ neckCoordinate ‖w‖ then b else !b) t w |neckCoordinate ‖w‖|
      ((θ : ℝ) / 2) = T.neckPoint
    (if 0 ≤ neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ then c else !c) t ((2 / ‖w‖ ^ 2) • w)
      |neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖| ((θ : ℝ) / 2)
  rw [T.neckPoint_inversion _ _ pos, na, abs_neg]
  have cb : (!c) = b := by rw [hc, Bool.not_not]
  rcases lt_trichotomy (neckCoordinate ‖w‖) 0 with ha | ha | ha
  · rw [ite_eq_right (not_le.2 ha), ite_eq_left (neg_nonneg.2 ha.le), hc]
  · rw [ha, neg_zero, abs_zero, ite_eq_left le_rfl, ite_eq_left le_rfl]
    exact T.neckPoint_zero _ _ _ pos (div_nonneg θ.2.1 zero_le_two) (by linarith [θ.2.2])
  · rw [ite_eq_left ha.le, ite_eq_right (not_le.2 (neg_neg_of_pos ha)), cb]

theorem exists_side : ∃ G : C(A.target.space × I, T.Total),
    ∀ b u θ, G (A.map b u, θ) = T.half b u.1 θ :=
  T.exists_glue (W := I) A (fun b p => T.half b p.1.1 p.2) (fun b => T.continuous_half b)
    fun _ _ hc u v θ h => T.half_compat A hc u v θ h

def side : C(A.target.space × I, T.Total) := (T.exists_side A).choose

theorem side_map (b : Bool) (u : boxComplement (T.sheet b) (T.box b)) (θ : I) :
    T.side A (A.map b u, θ) = T.half b u.1 θ := (T.exists_side A).choose_spec b u θ

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
