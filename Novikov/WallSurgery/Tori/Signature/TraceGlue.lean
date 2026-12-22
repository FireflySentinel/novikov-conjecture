module

public import Novikov.WallSurgery.Tori.Signature.TraceHalfContinuous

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

theorem exists_glue {S W : Type} [TopologicalSpace S] [TopologicalSpace W]
    (F : ∀ b, boxComplement (T.sheet b) (T.box b) × W → S) (hF : ∀ b, Continuous (F b))
    (compat : ∀ b c, c = (!b) → ∀ u v w, A.map b u = A.map c v → F b (u, w) = F c (v, w)) :
    ∃ G : C(A.target.space × W, S), ∀ b u w, G (A.map b u, w) = F b (u, w) := by
  choose side point eq using A.cover
  have value (b : Bool) (u : boxComplement (T.sheet b) (T.box b)) (w : W) :
      F (side (A.map b u)) (point (A.map b u), w) = F b (u, w) := by
    have h := eq (A.map b u)
    generalize point (A.map b u) = v at h ⊢
    generalize side (A.map b u) = c at v h ⊢
    rcases Bool.eq_or_eq_not c b with rfl | hc
    · rw [(A.isOpen c).injective h]
    · exact (compat b c hc u v w h.symm).symm
  refine ⟨⟨fun p => F (side p.1) (point p.1, p.2), ?_⟩, value⟩
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨y, w⟩ := p
  obtain ⟨b, u, rfl⟩ : ∃ b u, A.map b u = y := ⟨_, _, eq y⟩
  have j : IsOpenEmbedding (Prod.map (A.map b) (id : W → W)) :=
    (A.isOpen b).prodMap IsOpenEmbedding.id
  refine (j.continuousAt_iff (x := (u, w))).1 ?_
  refine (hF b).continuousAt.congr (Eventually.of_forall fun v => ?_)
  exact (value b v.1 v.2).symm

theorem overlap_data {b c : Bool} (hc : c = (!b)) {u : boxComplement (T.sheet b) (T.box b)}
    {v : boxComplement (T.sheet c) (T.box c)} (h : A.map b u = A.map c v) :
    ∃ t w, 1 < ‖w‖ ∧ ‖w‖ < 2 ∧ u.1 = T.box b (t, w) ∧ v.1 = T.box c (t, (2 / ‖w‖ ^ 2) • w) :=
  (A.overlap b c hc u v).1 h

theorem exists_opposite {b : Bool} {u : boxComplement (T.sheet b) (T.box b)} {t : Torus r}
    {w : EuclideanSpace ℝ (Fin q)} (hu : u.1 = T.box b (t, w)) (h₁ : 1 < ‖w‖) (h₂ : ‖w‖ < 2) :
    ∃ v : boxComplement (T.sheet (!b)) (T.box (!b)),
      v.1 = T.box (!b) (t, (2 / ‖w‖ ^ 2) • w) ∧ A.map (!b) v = A.map b u := by
  have pos : 0 < ‖w‖ := zero_lt_one.trans h₁
  have far : 1 < ‖(2 / ‖w‖ ^ 2) • w‖ := by
    rw [norm_inversion pos, one_lt_div pos]
    exact h₂
  have mem : T.box (!b) (t, (2 / ‖w‖ ^ 2) • w) ∈ boxComplement (T.sheet (!b)) (T.box (!b)) :=
    (T.mem_boxComplement (b := !b) (z := (t, (2 / ‖w‖ ^ 2) • w))).2 far
  refine ⟨⟨T.box (!b) (t, (2 / ‖w‖ ^ 2) • w), mem⟩, rfl, ?_⟩
  exact ((A.overlap b (!b) rfl u _).2 ⟨t, w, h₁, h₂, hu, rfl⟩).symm

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
