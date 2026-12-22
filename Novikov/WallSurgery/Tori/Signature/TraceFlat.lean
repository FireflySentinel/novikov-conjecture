module

public import Novikov.WallSurgery.Tori.Signature.TraceNeck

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

def flatValue {V : Type} [TopologicalSpace V] (a : ∀ b, C((T.sheet b).space, V)) (b : Bool)
    (p : (Torus r × EuclideanSpace ℝ (Fin q)) × I) : V :=
  a b (T.box b (p.1.1,
    (((1 - (p.2 : ℝ)) * (1 + neckCoordinate ‖p.1.2‖ ^ 2) + p.2 * max 2 ‖p.1.2‖) /
      ‖p.1.2‖) • p.1.2))

theorem continuousOn_flatValue {V : Type} [TopologicalSpace V]
    (a : ∀ b, C((T.sheet b).space, V)) (b : Bool) : ContinuousOn (T.flatValue a b)
      {p : (Torus r × EuclideanSpace ℝ (Fin q)) × I | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 3} := by
  have level : Continuous fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have length : Continuous fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I => ‖p.1.2‖ :=
    (continuous_snd.comp continuous_fst).norm
  have R : ContinuousOn (fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I =>
      (1 - (p.2 : ℝ)) * (1 + neckCoordinate ‖p.1.2‖ ^ 2) + p.2 * max 2 ‖p.1.2‖)
      {p | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 3} :=
    ((continuousOn_const.sub level.continuousOn).mul
      (continuousOn_const.add ((continuousOn_neckCoordinate 3).pow 2))).add
        (level.continuousOn.mul (continuousOn_const.sup length.continuousOn))
  exact ((a b).continuous.comp (T.box b).continuous).comp_continuousOn (continuousOn_radial _ _ R)

theorem flatValue_far {V : Type} [TopologicalSpace V] (a : ∀ b, C((T.sheet b).space, V))
    (b : Bool) (z : Torus r × EuclideanSpace ℝ (Fin q)) (θ : I) (h : 8 / 5 ≤ ‖z.2‖)
    (h₂ : 2 ≤ ‖z.2‖) : T.flatValue a b (z, θ) = a b (T.box b z) := by
  obtain ⟨sq, -⟩ := neckCoordinate_sq h
  have pos : 0 < ‖z.2‖ := by linarith
  rw [flatValue]
  change a b (T.box b (z.1, (((1 - (θ : ℝ)) * (1 + neckCoordinate ‖z.2‖ ^ 2) +
    θ * max 2 ‖z.2‖) / ‖z.2‖) • z.2)) = _
  rw [sq, max_eq_right h₂,
    show (1 - (θ : ℝ)) * (1 + (‖z.2‖ - 1)) + θ * ‖z.2‖ = ‖z.2‖ by ring, div_self pos.ne',
    one_smul]

variable (A : Attach T)

theorem flat_compat {V : Type} [TopologicalSpace V] (a : ∀ b, C((T.sheet b).space, V))
    (glue : ∀ b z, ‖z.2‖ ≤ 2 → a b (T.box b z) = a (!b) (T.box (!b) z))
    (b d : Bool) (hd : d = (!b)) (u : boxComplement (T.sheet b) (T.box b))
    (v : boxComplement (T.sheet d) (T.box d)) (θ : I) (h : A.map b u = A.map d v) :
    ∃ z z' : Torus r × EuclideanSpace ℝ (Fin q), u.1 = T.box b z ∧ v.1 = T.box d z' ∧
      ‖z.2‖ < 2 ∧ ‖z'.2‖ < 2 ∧ T.flatValue a b (z, θ) = T.flatValue a d (z', θ) := by
  obtain ⟨t, w, w₁, w₂, hu, hv⟩ := T.overlap_data A hd h
  have pos : 0 < ‖w‖ := zero_lt_one.trans w₁
  have other : ‖(2 / ‖w‖ ^ 2) • w‖ < 2 := by
    rw [norm_inversion pos, div_lt_iff₀ pos]
    linarith
  have na : neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ = -neckCoordinate ‖w‖ := by
    rw [norm_inversion pos, neckCoordinate_two_div]
  refine ⟨(t, w), (t, (2 / ‖w‖ ^ 2) • w), hu, hv, w₂, other, ?_⟩
  change a b (T.box b (t, (((1 - (θ : ℝ)) * (1 + neckCoordinate ‖w‖ ^ 2) + θ * max 2 ‖w‖) /
    ‖w‖) • w)) = a d (T.box d (t, (((1 - (θ : ℝ)) *
      (1 + neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ ^ 2) + θ * max 2 ‖(2 / ‖w‖ ^ 2) • w‖) /
        ‖(2 / ‖w‖ ^ 2) • w‖) • ((2 / ‖w‖ ^ 2) • w)))
  rw [smul_inversion pos, na, neg_sq, max_eq_left w₂.le, max_eq_left other.le, hd]
  refine glue b _ ?_
  have sq := neckCoordinate_sq_le_one w₁ w₂
  have t0 := θ.2.1
  have t1 := θ.2.2
  have nn : 0 ≤ (1 - (θ : ℝ)) * (1 + neckCoordinate ‖w‖ ^ 2) + θ * 2 :=
    add_nonneg (mul_nonneg (sub_nonneg.2 t1) (add_nonneg zero_le_one (sq_nonneg _)))
      (mul_nonneg t0 zero_le_two)
  change ‖(((1 - (θ : ℝ)) * (1 + neckCoordinate ‖w‖ ^ 2) + θ * 2) / ‖w‖) • w‖ ≤ 2
  rw [norm_smul_div pos nn]
  nlinarith [mul_le_mul_of_nonneg_left sq (sub_nonneg.2 t1)]

theorem exists_flat {V : Type} [TopologicalSpace V] (a : ∀ b, C((T.sheet b).space, V))
    (glue : ∀ b z, ‖z.2‖ ≤ 2 → a b (T.box b z) = a (!b) (T.box (!b) z)) :
    ∃ H : C(A.target.space × I, V),
      (∀ b (u : boxComplement (T.sheet b) (T.box b)) z (θ : I), u.1 = T.box b z →
        ‖z.2‖ < 3 → H (A.map b u, θ) = T.flatValue a b (z, θ)) ∧
      ∀ b (u : boxComplement (T.sheet b) (T.box b)) (θ : I),
        u.1 ∉ T.box b '' (univ ×ˢ closedBall 0 (5 / 2)) → H (A.map b u, θ) = a b u.1 := by
  have pieces (b : Bool) := T.continuous_boxPieces (S := V) b
    (ρ₀ := 5 / 2) (ρ₁ := 3) (by norm_num) (T.flatValue a b)
    (fun p => a b p.1) (T.continuousOn_flatValue a b) ((a b).continuous.comp continuous_fst)
    (fun z θ h₁ _ => T.flatValue_far a b z θ (by linarith) (by linarith))
  choose P Pc Pin Pout using pieces
  have compat (b d : Bool) (hd : d = (!b)) (u : boxComplement (T.sheet b) (T.box b))
      (v : boxComplement (T.sheet d) (T.box d)) (θ : I) (h : A.map b u = A.map d v) :
      P b (u, θ) = P d (v, θ) := by
    obtain ⟨z, z', hu, hv, hz, hz', e⟩ := T.flat_compat A a glue b d hd u v θ h
    rw [Pin b u z θ hu (lt_trans hz (by norm_num)), Pin d v z' θ hv (lt_trans hz' (by norm_num))]
    exact e
  obtain ⟨H, Hv⟩ := T.exists_glue (W := I) A P Pc compat
  refine ⟨H, fun b u z θ hu hz => ?_, fun b u θ hu => ?_⟩
  · rw [Hv]
    exact Pin b u z θ hu hz
  · rw [Hv]
    exact Pout b u θ hu


end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
