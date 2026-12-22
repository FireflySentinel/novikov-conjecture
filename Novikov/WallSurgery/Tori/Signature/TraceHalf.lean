module

public import Novikov.WallSurgery.Tori.Signature.TraceInterior
public import Novikov.WallSurgery.Tori.Signature.TraceProfile

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)
open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts instHausdorffSheet instCompactSheet
  instSecondCountableSheet

structure Attach {m r q : ℕ} (T : Trace m r q) where
  target : ClosedOrientedManifold.{0} (m + 1)
  smooth : IsSmoothAtlas target
  map : ∀ b, C(boxComplement (T.sheet b) (T.box b), target.space)
  isOpen : ∀ b, IsOpenEmbedding (map b)
  localDiffeo : ∀ b (f : (T.sheet b).space → target.space),
    (∀ u : boxComplement (T.sheet b) (T.box b), f u.1 = map b u) →
      ∀ u ∈ boxComplement (T.sheet b) (T.box b),
        IsLocalDiffeomorphAt (closedModel (m + 1)) (closedModel (m + 1)) ∞ f u
  cover : ∀ y, ∃ b u, map b u = y
  overlap : ∀ b c, c = (!b) → ∀ u v, map b u = map c v ↔
    ∃ t w, 1 < ‖w‖ ∧ ‖w‖ < 2 ∧ u.1 = T.box b (t, w) ∧ v.1 = T.box c (t, (2 / ‖w‖ ^ 2) • w)

theorem norm_inversion {q : ℕ} {w : EuclideanSpace ℝ (Fin q)} (hw : 0 < ‖w‖) :
    ‖(2 / ‖w‖ ^ 2) • w‖ = 2 / ‖w‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

namespace Trace

variable {m r q : ℕ} (T : Trace m r q)

theorem mem_boxComplement {b : Bool} {z : Torus r × EuclideanSpace ℝ (Fin q)} :
    T.box b z ∈ boxComplement (T.sheet b) (T.box b) ↔ 1 < ‖z.2‖ := by
  constructor
  · intro h
    by_contra hn
    exact h ⟨z, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hn)⟩, rfl⟩
  · rintro h ⟨w, ⟨-, hw⟩, e⟩
    rw [(T.box_open b).injective e, mem_closedBall_zero_iff] at hw
    exact not_lt.2 hw h

theorem notMem_boxComplement_of_notMem {b : Bool} {x : (T.sheet b).space}
    (h : x ∉ openBox (T.sheet b) (T.box b) 2) : x ∈ boxComplement (T.sheet b) (T.box b) := by
  rintro ⟨w, ⟨-, hw⟩, e⟩
  refine h ⟨w, ⟨mem_univ _, ?_⟩, e⟩
  rw [mem_ball_zero_iff]
  rw [mem_closedBall_zero_iff] at hw
  linarith

def neckPoint (b : Bool) (t : Torus r) (w : EuclideanSpace ℝ (Fin q)) (a s : ℝ) : T.Total :=
  T.pt b (T.box b (t, (radius a s / ‖w‖) • w)) (1 - depth a s)

def half (b : Bool) (x : (T.sheet b).space) (θ : ℝ) : T.Total :=
  open Classical in
  if x ∈ openBox (T.sheet b) (T.box b) 2 then
    T.neckPoint
      (if 0 ≤ neckCoordinate ‖(invFun (T.box b) x).2‖ then b else !b)
      (invFun (T.box b) x).1 (invFun (T.box b) x).2
      |neckCoordinate ‖(invFun (T.box b) x).2‖| (θ / 2)
  else T.pt b x (1 - θ / 2)

theorem half_outer {b : Bool} {x : (T.sheet b).space}
    (h : x ∉ openBox (T.sheet b) (T.box b) 2) (θ : ℝ) : T.half b x θ = T.pt b x (1 - θ / 2) :=
  ite_eq_right h

theorem half_box {b : Bool} {z : Torus r × EuclideanSpace ℝ (Fin q)} (h : ‖z.2‖ < 2) (θ : ℝ) :
    T.half b (T.box b z) θ =
      T.neckPoint (if 0 ≤ neckCoordinate ‖z.2‖ then b else !b) z.1 z.2
        |neckCoordinate ‖z.2‖| (θ / 2) := by
  have e : invFun (T.box b) (T.box b z) = z := leftInverse_invFun (T.box_open b).injective z
  rw [half, ite_eq_left (T.box_mem_openBox.2 h), e]

theorem half_far {b : Bool} {x : (T.sheet b).space}
    (h : x ∉ T.box b '' (univ ×ˢ closedBall 0 (8 / 5))) (θ : ℝ) :
    T.half b x θ = T.pt b x (1 - θ / 2) := by
  by_cases hx : x ∈ openBox (T.sheet b) (T.box b) 2
  swap
  · exact T.half_outer hx θ
  obtain ⟨z, ⟨-, hz⟩, rfl⟩ := hx
  rw [mem_ball_zero_iff] at hz
  have far : 8 / 5 < ‖z.2‖ := by
    by_contra hn
    exact h ⟨z, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hn)⟩, rfl⟩
  have a : neckCoordinate ‖z.2‖ = Real.sqrt (‖z.2‖ - 1) := neckCoordinate_eq_sqrt far.le
  have big : 1 / 2 ≤ Real.sqrt (‖z.2‖ - 1) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have nonneg : 0 ≤ neckCoordinate ‖z.2‖ := a ▸ Real.sqrt_nonneg _
  have R : radius (Real.sqrt (‖z.2‖ - 1)) (θ / 2) = ‖z.2‖ := by
    rw [radius, damping_eq_zero big, Real.sq_sqrt (by linarith)]
    ring
  have D : depth (Real.sqrt (‖z.2‖ - 1)) (θ / 2) = θ / 2 := by
    rw [depth, slope_eq_one big, mul_one]
  rw [T.half_box hz, ite_eq_left nonneg, abs_of_nonneg nonneg, a, neckPoint, R, D,
    div_self (by linarith), one_smul]

theorem neckPoint_zero (b c : Bool) (t : Torus r) {w : EuclideanSpace ℝ (Fin q)} (hw : 0 < ‖w‖)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) : T.neckPoint b t w 0 s = T.neckPoint c t w 0 s := by
  by_cases h : c = b
  · rw [h]
  have D : depth 0 s = 0 := by rw [depth, slope_eq_two_mul (by norm_num), mul_zero, mul_zero]
  have R : radius 0 s = 1 - s ^ 2 := by
    rw [radius, damping_eq_one (by norm_num)]
    ring
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [neckPoint, neckPoint, D, sub_zero]
  refine (T.pt_eq_other h one one).2 ⟨rfl, rfl, (t, (radius 0 s / ‖w‖) • w), ?_, rfl, rfl⟩
  have nn : 0 ≤ 1 - s ^ 2 := by nlinarith
  change ‖(radius 0 s / ‖w‖) • w‖ ≤ 1
  rw [norm_smul, R, Real.norm_of_nonneg (div_nonneg nn hw.le), div_mul_cancel₀ _ hw.ne']
  linarith [sq_nonneg s]

theorem neckPoint_inversion (b : Bool) (t : Torus r) {w : EuclideanSpace ℝ (Fin q)}
    (hw : 0 < ‖w‖) (a s : ℝ) :
    T.neckPoint b t ((2 / ‖w‖ ^ 2) • w) a s = T.neckPoint b t w a s := by
  have e : (radius a s / ‖(2 / ‖w‖ ^ 2) • w‖) • ((2 / ‖w‖ ^ 2) • w) =
      (radius a s / ‖w‖) • w := by
    rw [norm_inversion hw, smul_smul]
    congr 1
    field_simp
  rw [neckPoint, neckPoint, e]

theorem continuousOn_neckPoint (b : Bool) {X : Type} [TopologicalSpace X] {S : Set X}
    {t : X → Torus r} {w : X → EuclideanSpace ℝ (Fin q)} {a s : X → ℝ} (ht : ContinuousOn t S)
    (hw : ContinuousOn w S) (ha : ContinuousOn a S) (hs : ContinuousOn s S)
    (h0 : ∀ x ∈ S, 0 < ‖w x‖) :
    ContinuousOn (fun x => T.neckPoint b (t x) (w x) (a x) (s x)) S := by
  have R : ContinuousOn (fun x => radius (a x) (s x)) S :=
    (continuousOn_const.add (ha.pow 2)).sub
      ((contDiff_damping.continuous.comp_continuousOn ha).mul (hs.pow 2))
  have D : ContinuousOn (fun x => depth (a x) (s x)) S :=
    hs.mul (contDiff_slope.continuous.comp_continuousOn ha)
  have scaled : ContinuousOn (fun x => (radius (a x) (s x) / ‖w x‖) • w x) S :=
    (R.div hw.norm fun x hx => (h0 x hx).ne').smul hw
  exact (T.continuous_pt b).comp_continuousOn
    (((T.box b).continuous.comp_continuousOn (ht.prodMk scaled)).prodMk (continuousOn_const.sub D))

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
