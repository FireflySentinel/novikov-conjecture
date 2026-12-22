module

public import Novikov.WallSurgery.Tori.Signature.TraceShrink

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

theorem neckCoordinate_sq {ρ : ℝ} (h : 8 / 5 ≤ ρ) :
    neckCoordinate ρ ^ 2 = ρ - 1 ∧ 0 ≤ neckCoordinate ρ := by
  rw [neckCoordinate_eq_sqrt h]
  exact ⟨Real.sq_sqrt (by linarith), Real.sqrt_nonneg _⟩

theorem continuousOn_neckCoordinate (ρ : ℝ) :
    ContinuousOn (fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I => neckCoordinate ‖p.1.2‖)
      {p | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < ρ} := by
  have outer : ContinuousOn neckCoordinate (Ioi 0) := fun x hx =>
    (contDiffAt_neckCoordinate (ne_of_gt hx)).continuousAt.continuousWithinAt
  have inner : Continuous fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I => ‖p.1.2‖ :=
    (continuous_snd.comp continuous_fst).norm
  exact ContinuousOn.comp (g := neckCoordinate)
    (f := fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I => ‖p.1.2‖) outer inner.continuousOn
    fun _ hp => lt_trans one_pos hp.1

theorem continuousOn_radial (ρ : ℝ) (R : (Torus r × EuclideanSpace ℝ (Fin q)) × I → ℝ)
    (hR : ContinuousOn R {p | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < ρ}) :
    ContinuousOn (fun p => (p.1.1, (R p / ‖p.1.2‖) • p.1.2))
      {p : (Torus r × EuclideanSpace ℝ (Fin q)) × I | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < ρ} :=
  ((continuous_fst.comp continuous_fst).continuousOn).prodMk
    ((hR.div (continuous_snd.comp continuous_fst).norm.continuousOn
      fun _ hp => (lt_trans one_pos hp.1).ne').smul
        (continuous_snd.comp continuous_fst).continuousOn)

def neckRadius (ρ θ : ℝ) : ℝ := (1 - θ) * (1 + neckCoordinate ρ ^ 2) + θ

def neckValue (b : Bool) (p : (Torus r × EuclideanSpace ℝ (Fin q)) × I) : T.Total :=
  T.pt (if 0 ≤ neckCoordinate ‖p.1.2‖ then b else !b)
    (T.box (if 0 ≤ neckCoordinate ‖p.1.2‖ then b else !b)
      (p.1.1, (neckRadius ‖p.1.2‖ p.2 / ‖p.1.2‖) • p.1.2)) 1

theorem neck_at_one (b c : Bool) (p : (Torus r × EuclideanSpace ℝ (Fin q)) × I)
    (pos : 0 < ‖p.1.2‖) (e : neckRadius ‖p.1.2‖ p.2 = 1) :
    T.pt b (T.box b (p.1.1, (neckRadius ‖p.1.2‖ p.2 / ‖p.1.2‖) • p.1.2)) 1 =
      T.pt c (T.box c (p.1.1, (neckRadius ‖p.1.2‖ p.2 / ‖p.1.2‖) • p.1.2)) 1 := by
  refine T.pt_glue _ ?_
  change ‖(neckRadius ‖p.1.2‖ p.2 / ‖p.1.2‖) • p.1.2‖ ≤ 1
  rw [norm_smul_div pos (e ▸ zero_le_one), e]

theorem continuousOn_neckValue (b : Bool) : ContinuousOn (T.neckValue b)
    {p : (Torus r × EuclideanSpace ℝ (Fin q)) × I | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 5 / 2} := by
  have level : Continuous fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have R : ContinuousOn (fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I =>
      neckRadius ‖p.1.2‖ p.2) {p | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 5 / 2} :=
    ((continuousOn_const.sub level.continuousOn).mul
      (continuousOn_const.add ((continuousOn_neckCoordinate (5 / 2)).pow 2))).add
        level.continuousOn
  have branch (c : Bool) : ContinuousOn (fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I =>
      T.pt c (T.box c (p.1.1, (neckRadius ‖p.1.2‖ p.2 / ‖p.1.2‖) • p.1.2)) 1)
      {p | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 5 / 2} :=
    (T.continuous_pt c).comp_continuousOn
      (((T.box c).continuous.comp_continuousOn (continuousOn_radial _ _ R)).prodMk
        continuousOn_const)
  have joined : ContinuousOn (fun p : (Torus r × EuclideanSpace ℝ (Fin q)) × I =>
      if 0 ≤ neckCoordinate ‖p.1.2‖
      then T.pt b (T.box b (p.1.1, (neckRadius ‖p.1.2‖ p.2 / ‖p.1.2‖) • p.1.2)) 1
      else T.pt (!b) (T.box (!b) (p.1.1, (neckRadius ‖p.1.2‖ p.2 / ‖p.1.2‖) • p.1.2)) 1)
      {p | 1 < ‖p.1.2‖ ∧ ‖p.1.2‖ < 5 / 2} := by
    have a := continuousOn_neckCoordinate (r := r) (q := q) (5 / 2)
    rw [continuousOn_iff_continuous_domRestrict] at a ⊢
    refine Continuous.if_le (branch b).domRestrict (branch (!b)).domRestrict
      continuous_const a fun p hp => ?_
    change (0 : ℝ) = neckCoordinate ‖p.1.1.2‖ at hp
    refine T.neck_at_one b (!b) p.1 (lt_trans one_pos p.2.1) ?_
    rw [neckRadius, ← hp]
    ring
  refine joined.congr fun p _ => ?_
  exact apply_ite (fun c => T.pt c
    (T.box c (p.1.1, (neckRadius ‖p.1.2‖ p.2 / ‖p.1.2‖) • p.1.2)) 1) _ _ _

theorem neckValue_far (b : Bool) (S : C(I × (T.sheet b).space, (T.sheet b).space))
    (Sbox : ∀ (θ : I) z, S (θ, T.box b z) =
      T.box b (z.1, ((1 - (θ : ℝ)) + θ * shrinkFactor ‖z.2‖) • z.2))
    (z : Torus r × EuclideanSpace ℝ (Fin q)) (θ : I) (h₁ : 8 / 5 < ‖z.2‖) (h₂ : ‖z.2‖ < 5 / 2) :
    T.neckValue b (z, θ) = T.pt b (S (θ, T.box b z)) 1 := by
  obtain ⟨sq, nn⟩ := neckCoordinate_sq h₁.le
  have pos : 0 < ‖z.2‖ := by linarith
  have e : neckRadius ‖z.2‖ θ / ‖z.2‖ = (1 - (θ : ℝ)) + θ * shrinkFactor ‖z.2‖ := by
    have k := shrinkFactor_mul (ρ := ‖z.2‖) (by linarith) h₂.le
    rw [neckRadius, sq, div_eq_iff pos.ne']
    linear_combination -(θ : ℝ) * k
  rw [neckValue, ite_eq_left nn, Sbox, e]

variable (A : Attach T)

theorem neck_compat (b d : Bool) (hd : d = (!b)) (u : boxComplement (T.sheet b) (T.box b))
    (v : boxComplement (T.sheet d) (T.box d)) (θ : I) (h : A.map b u = A.map d v) :
    ∃ z z' : Torus r × EuclideanSpace ℝ (Fin q), u.1 = T.box b z ∧ v.1 = T.box d z' ∧
      ‖z.2‖ < 2 ∧ ‖z'.2‖ < 2 ∧ T.neckValue b (z, θ) = T.neckValue d (z', θ) := by
  obtain ⟨t, w, w₁, w₂, hu, hv⟩ := T.overlap_data A hd h
  have pos : 0 < ‖w‖ := zero_lt_one.trans w₁
  have other : ‖(2 / ‖w‖ ^ 2) • w‖ < 2 := by
    rw [norm_inversion pos, div_lt_iff₀ pos]
    linarith
  have na : neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ = -neckCoordinate ‖w‖ := by
    rw [norm_inversion pos, neckCoordinate_two_div]
  have RR : neckRadius ‖(2 / ‖w‖ ^ 2) • w‖ θ = neckRadius ‖w‖ θ := by
    rw [neckRadius, neckRadius, na, neg_sq]
  refine ⟨(t, w), (t, (2 / ‖w‖ ^ 2) • w), hu, hv, w₂, other, ?_⟩
  change T.pt (if 0 ≤ neckCoordinate ‖w‖ then b else !b)
    (T.box (if 0 ≤ neckCoordinate ‖w‖ then b else !b) (t, (neckRadius ‖w‖ θ / ‖w‖) • w)) 1 =
    T.pt (if 0 ≤ neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ then d else !d)
      (T.box (if 0 ≤ neckCoordinate ‖(2 / ‖w‖ ^ 2) • w‖ then d else !d)
        (t, (neckRadius ‖(2 / ‖w‖ ^ 2) • w‖ θ / ‖(2 / ‖w‖ ^ 2) • w‖) •
          ((2 / ‖w‖ ^ 2) • w))) 1
  rw [RR, smul_inversion pos, na]
  have db : (!d) = b := by rw [hd, Bool.not_not]
  rcases lt_trichotomy (neckCoordinate ‖w‖) 0 with ha | ha | ha
  · rw [ite_eq_right (not_le.2 ha), ite_eq_left (neg_nonneg.2 ha.le), hd]
  · rw [ha, neg_zero, ite_eq_left le_rfl, ite_eq_left le_rfl]
    refine T.neck_at_one b d ((t, w), θ) pos ?_
    change neckRadius ‖w‖ θ = 1
    rw [neckRadius, ha]
    ring
  · rw [ite_eq_left ha.le, ite_eq_right (not_le.2 (neg_neg_of_pos ha)), db]

theorem exists_neck (S : ∀ b, C(I × (T.sheet b).space, (T.sheet b).space))
    (Sbox : ∀ b (θ : I) z, S b (θ, T.box b z) =
      T.box b (z.1, ((1 - (θ : ℝ)) + θ * shrinkFactor ‖z.2‖) • z.2)) :
    ∃ H : C(A.target.space × I, T.Total),
      (∀ b (u : boxComplement (T.sheet b) (T.box b)) z (θ : I), u.1 = T.box b z →
        ‖z.2‖ < 5 / 2 → H (A.map b u, θ) = T.neckValue b (z, θ)) ∧
      ∀ b (u : boxComplement (T.sheet b) (T.box b)) (θ : I),
        u.1 ∉ T.box b '' (univ ×ˢ closedBall 0 (8 / 5)) →
          H (A.map b u, θ) = T.pt b (S b (θ, u.1)) 1 := by
  have outer (b : Bool) : Continuous fun p : (T.sheet b).space × I =>
      T.pt b (S b (p.2, p.1)) 1 :=
    (T.continuous_pt b).comp (((S b).continuous.comp
      (continuous_snd.prodMk continuous_fst)).prodMk continuous_const)
  have pieces (b : Bool) := T.continuous_boxPieces (S := T.Total) b
    (ρ₀ := 8 / 5) (ρ₁ := 5 / 2) (by norm_num) (T.neckValue b)
    (fun p => T.pt b (S b (p.2, p.1)) 1) (T.continuousOn_neckValue b) (outer b)
    (T.neckValue_far b (S b) (Sbox b))
  choose P Pc Pin Pout using pieces
  have compat (b d : Bool) (hd : d = (!b)) (u : boxComplement (T.sheet b) (T.box b))
      (v : boxComplement (T.sheet d) (T.box d)) (θ : I) (h : A.map b u = A.map d v) :
      P b (u, θ) = P d (v, θ) := by
    obtain ⟨z, z', hu, hv, hz, hz', e⟩ := T.neck_compat A b d hd u v θ h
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
