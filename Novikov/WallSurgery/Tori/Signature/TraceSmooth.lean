module

public import Novikov.WallSurgery.Tori.Signature.TraceCollar
public import Novikov.WallSurgery.Tori.Signature.TraceLocal

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)
open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts instHausdorffSheet instCompactSheet
  instSecondCountableSheet

def clip (t : ℝ) : I :=
  ⟨if t ∈ Ioo (0 : ℝ) 1 then t else 1 / 2, by
    split_ifs with h
    · exact ⟨h.1.le, h.2.le⟩
    · norm_num⟩

theorem clip_of_mem {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : (clip t : ℝ) = t := ite_eq_left h

theorem clip_pos (t : ℝ) : 0 < (clip t : ℝ) := by
  change 0 < if t ∈ Ioo (0 : ℝ) 1 then t else 1 / 2
  split_ifs with h
  · exact h.1
  · norm_num

namespace Trace

variable {m r q : ℕ} (T : Trace m r q) (A : Attach T)

theorem range_collarMap_zero : range (fun z => T.collarMap A (z, 0)) = T.boundary := by
  have zero : ((0 : I) : ℝ) = 0 := rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    rcases T.edge_cases A z with ⟨b, x, rfl⟩ | ⟨y, rfl⟩
    · refine Or.inl ⟨b, x, ?_⟩
      change T.collarMap A (T.wall A b x, 0) = _
      rw [T.collarMap_wall, zero, zero_div]
    obtain ⟨b, u, x, τ, -, t0, t1, e, d⟩ := T.side_data A y 0
    have τ0 : τ = 0 := by
      rw [zero, zero_div] at t1
      exact le_antisymm t1 t0
    refine Or.inr ⟨b, x, ?_, ?_⟩
    swap
    · change T.collarMap A (T.cap A y, 0) = _
      rw [T.collarMap_cap, e, τ0, sub_zero]
    rcases d with ⟨o, ox, -⟩ | ⟨t, w, -, w₁, w₂, ex, -⟩
    · rintro ⟨z, ⟨-, hz⟩, ez⟩
      refine o ⟨z, ⟨mem_univ _, ?_⟩, ez.trans ox⟩
      rw [mem_ball_zero_iff] at hz ⊢
      exact hz.trans one_lt_two
    have n := neck_radius w₁ w₂ (s := ((0 : I) : ℝ) / 2) (by rw [zero]; norm_num)
      (by rw [zero]; norm_num)
    have one : 1 ≤ radius (neckCoordinate ‖w‖) (((0 : I) : ℝ) / 2) := by
      rw [zero, zero_div, radius]
      nlinarith [sq_nonneg (neckCoordinate ‖w‖)]
    intro h
    rw [ex] at h
    have h' := T.box_mem_openBox.1 h
    change ‖(radius (neckCoordinate ‖w‖) (((0 : I) : ℝ) / 2) / ‖w‖) • w‖ < 1 at h'
    rw [n.2.2.1] at h'
    exact not_lt.2 one h'
  · rintro z (⟨b, x, rfl⟩ | ⟨b, x, hx, rfl⟩)
    · refine ⟨T.wall A b x, ?_⟩
      change T.collarMap A (T.wall A b x, 0) = _
      rw [T.collarMap_wall, zero, zero_div]
    by_cases h2 : x ∈ openBox (T.sheet b) (T.box b) 2
    swap
    · refine ⟨T.cap A (A.map b ⟨x, T.notMem_boxComplement_of_notMem h2⟩), ?_⟩
      change T.collarMap A (_, 0) = _
      rw [T.collarMap_cap, T.side_map, T.half_outer h2, zero, zero_div, sub_zero]
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := h2
    have w₂ : ‖w‖ < 2 := mem_ball_zero_iff.1 hw
    have w₁ : 1 ≤ ‖w‖ := not_lt.1 fun h => hx (T.box_mem_openBox.2 h)
    have pos : 0 < ‖w‖ := zero_lt_one.trans_le w₁
    set a := Real.sqrt (‖w‖ - 1) with ha
    have a1 : a < 1 := (Real.sqrt_lt' one_pos).2 (by linarith)
    obtain ⟨ρ, ρ₁, ρ₂, eρ⟩ := exists_neckCoordinate_eq (Real.sqrt_nonneg _) a1
    have ρpos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) ρ₁
    set w' := (ρ / ‖w‖) • w with hw'
    have nw : ‖w'‖ = ρ := by
      rw [hw', norm_smul, Real.norm_of_nonneg (div_nonneg ρpos.le pos.le),
        div_mul_cancel₀ _ pos.ne']
    have far : 1 < ‖w'‖ := by
      rw [nw]
      exact lt_of_lt_of_le (lt_trans (by norm_num) five_quarters_lt_sqrt_two) ρ₁
    let u : boxComplement (T.sheet b) (T.box b) :=
      ⟨T.box b (t, w'), (T.mem_boxComplement (b := b) (z := (t, w'))).2 far⟩
    refine ⟨T.cap A (A.map b u), ?_⟩
    have na : neckCoordinate ‖w'‖ = a := by rw [nw, eρ]
    have a0 : 0 ≤ a := Real.sqrt_nonneg _
    have D : depth a 0 = 0 := by rw [depth, zero_mul]
    have R : radius a 0 = ‖w‖ := by
      rw [radius, ha, Real.sq_sqrt (by linarith)]
      ring
    have back : (‖w‖ / ρ) • w' = w := by
      rw [hw', smul_smul, show ‖w‖ / ρ * (ρ / ‖w‖) = 1 by field_simp, one_smul]
    change T.collarMap A (_, 0) = _
    rw [T.collarMap_cap, T.side_map]
    change T.half b (T.box b (t, w')) ((0 : I) : ℝ) = _
    rw [T.half_box (z := (t, w')) (show ‖w'‖ < 2 by rw [nw]; exact ρ₂)]
    change T.neckPoint (if 0 ≤ neckCoordinate ‖w'‖ then b else !b) t w' |neckCoordinate ‖w'‖|
      (((0 : I) : ℝ) / 2) = _
    rw [na, ite_eq_left a0, abs_of_nonneg a0, zero, zero_div, neckPoint, D, R, nw, back, sub_zero]

theorem isOpen_collar : IsOpen (T.collarMap A '' {p | (p.2 : ℝ) < 1}) := by
  obtain ⟨U, hU, hP⟩ := exists_open_profile
  refine T.isOpen_total fun b => ?_
  set S₁ : Set ((T.sheet b).space × I) := {p | (p.2 : ℝ) < 1 / 4} with hS₁
  set S₂ : Set ((T.sheet b).space × I) :=
    {p | 1 / 2 < (p.2 : ℝ) ∧ p.1 ∉ T.box b '' (univ ×ˢ closedBall 0 (8 / 5))} with hS₂
  set S₃ : Set ((T.sheet b).space × I) := Prod.map (T.box b) (id : I → I) ''
    {p | (‖p.1.2‖, 1 - (p.2 : ℝ)) ∈ U} with hS₃
  have level : Continuous fun p : (T.sheet b).space × I => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have o₁ : IsOpen S₁ := isOpen_lt level continuous_const
  have o₂ : IsOpen S₂ := (isOpen_lt continuous_const level).inter
    (((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (T.box b).continuous).isClosed.isOpen_compl.preimage continuous_fst)
  have o₃ : IsOpen S₃ := by
    refine ((T.box_open b).isOpenMap.prodMap IsOpenMap.id) _ (hU.preimage ?_)
    exact (continuous_snd.comp continuous_fst).norm.prodMk
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
  have e : {p : (T.sheet b).space × I | T.pt b p.1 p.2 ∈
      T.collarMap A '' {p | (p.2 : ℝ) < 1}} = S₁ ∪ S₂ ∪ S₃ := by
    ext ⟨x, t⟩
    have t0 := t.2.1
    have t1 := t.2.2
    have tm : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
    constructor
    · rintro ⟨⟨z, θ⟩, hθ, e⟩
      change (θ : ℝ) < 1 at hθ
      have θ0 := θ.2.1
      rcases T.edge_cases A z with ⟨b', x', rfl⟩ | ⟨y, rfl⟩
      · rw [T.collarMap_wall] at e
        have mem : (θ : ℝ) / 4 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        rcases Bool.eq_or_eq_not b b' with same | diff
        · subst same
          have := ((T.pt_eq_same mem tm).1 e).2
          refine Or.inl (Or.inl ?_)
          change (t : ℝ) < 1 / 4
          linarith
        · have := ((T.pt_eq_other (diff ▸ Bool.not_ne_self b') mem tm).1 e).1
          linarith
      rw [T.collarMap_cap] at e
      obtain ⟨b', u, x', τ, -, τ0, τ1, e', d⟩ := T.side_data A y θ
      have small : τ < 1 / 2 := by linarith
      have mem : 1 - τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have E : T.pt b' x' (1 - τ) = T.pt b x t := e'.symm.trans e
      have profile (R : ℝ) (w : EuclideanSpace ℝ (Fin q)) (w₁ : Real.sqrt 2 ≤ ‖w‖)
          (hR : R = radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2))
          (hτ : τ = depth (neckCoordinate ‖w‖) ((θ : ℝ) / 2)) : (R, τ) ∈ U := by
        have a0 : 0 ≤ neckCoordinate ‖w‖ := by
          rw [← neckCoordinate_sqrt_two]
          exact strictMonoOn_neckCoordinate.monotoneOn (Real.sqrt_pos.2 two_pos)
            (lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) w₁) w₁
        exact (hP R τ τ0).2 ⟨_, _, a0, by linarith, by linarith, hR.symm, hτ.symm⟩
      rcases Bool.eq_or_eq_not b b' with same | diff
      · subst same
        obtain ⟨ex, et⟩ := (T.pt_eq_same mem tm).1 E
        rcases d with ⟨o, ox, -⟩ | ⟨s, w, -, w₁, w₂, ex₁, eτ⟩
        · refine Or.inl (Or.inr ⟨show 1 / 2 < (t : ℝ) by linarith, ?_⟩)
          rintro ⟨z, ⟨-, hz⟩, ez⟩
          refine o ⟨z, ⟨mem_univ _, ?_⟩, ez.trans (ex.symm.trans ox)⟩
          rw [mem_ball_zero_iff]
          exact (mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)
        have n := neck_radius w₁ w₂ (s := (θ : ℝ) / 2) (by linarith) (by linarith)
        refine Or.inr ⟨((s, (radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2) / ‖w‖) • w), t), ?_, ?_⟩
        · change (‖(radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2) / ‖w‖) • w‖, 1 - (t : ℝ)) ∈ U
          rw [n.2.2.1, show 1 - (t : ℝ) = τ by linarith]
          exact profile _ w w₁ rfl eτ
        · exact Prod.ext (ex₁.symm.trans ex) rfl
      · obtain ⟨h1, h1', z, hz, ex', ex⟩ :=
          (T.pt_eq_other (diff ▸ Bool.not_ne_self b') mem tm).1 E
        have τz : τ = 0 := by linarith
        rcases d with ⟨o, ox, -⟩ | ⟨s, w, -, w₁, w₂, ex₁, eτ⟩
        · refine absurd ?_ o
          rw [← ox, ex']
          exact T.box_mem_openBox.2 (hz.trans_lt one_lt_two)
        have n := neck_radius w₁ w₂ (s := (θ : ℝ) / 2) (by linarith) (by linarith)
        have ez := (T.box_open b').injective (ex'.symm.trans ex₁)
        refine Or.inr ⟨(z, t), ?_, Prod.ext ex.symm rfl⟩
        change (‖z.2‖, 1 - (t : ℝ)) ∈ U
        have nz : ‖z.2‖ = radius (neckCoordinate ‖w‖) ((θ : ℝ) / 2) := by
          rw [ez]
          exact n.2.2.1
        rw [show 1 - (t : ℝ) = τ by linarith]
        exact profile _ w w₁ nz eτ
    · rintro ((h | ⟨h, out⟩) | ⟨⟨z, s⟩, h, e⟩)
      · change (t : ℝ) < 1 / 4 at h
        refine ⟨(T.wall A b x, ⟨4 * t, by linarith, by linarith⟩),
          show 4 * (t : ℝ) < 1 by linarith, ?_⟩
        rw [T.collarMap_wall]
        change T.pt b x (4 * (t : ℝ) / 4) = T.pt b x t
        rw [mul_div_cancel_left₀ _ (four_ne_zero' ℝ)]
      · change x ∉ _ at out
        change 1 / 2 < (t : ℝ) at h
        have mem : x ∈ boxComplement (T.sheet b) (T.box b) := by
          rintro ⟨z, ⟨-, hz⟩, ez⟩
          refine out ⟨z, ⟨mem_univ _, ?_⟩, ez⟩
          rw [mem_closedBall_zero_iff] at hz ⊢
          linarith
        refine ⟨(T.cap A (A.map b ⟨x, mem⟩), ⟨2 * (1 - t), by linarith, by linarith⟩),
          show 2 * (1 - (t : ℝ)) < 1 by linarith, ?_⟩
        rw [T.collarMap_cap, T.side_map]
        change T.half b x (2 * (1 - (t : ℝ))) = T.pt b x t
        rw [T.half_far out]
        congr 1
        ring
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        change (‖z.2‖, 1 - (s : ℝ)) ∈ U at h
        obtain ⟨a, c, a0, c0, c1, eR, eτ⟩ := (hP _ _ (sub_nonneg.2 t1)).1 h
        change depth a c = 1 - (s : ℝ) at eτ
        have zpos : 0 < ‖z.2‖ := eR ▸ radius_pos a c0 c1.le
        change ∃ p ∈ {p : (T.edge A).space × I | (p.2 : ℝ) < 1},
          T.collarMap A p = T.pt b (T.box b z) s
        rcases lt_or_ge a 1 with a1 | a1
        · obtain ⟨ρ, ρ₁, ρ₂, eρ⟩ := exists_neckCoordinate_eq a0 a1
          have ρpos : 0 < ρ := lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) ρ₁
          set w := (ρ / ‖z.2‖) • z.2 with hw
          have nw : ‖w‖ = ρ := by
            rw [hw, norm_smul, Real.norm_of_nonneg (div_nonneg ρpos.le zpos.le),
              div_mul_cancel₀ _ zpos.ne']
          have far : 1 < ‖w‖ := by
            rw [nw]
            exact lt_of_lt_of_le (lt_trans (by norm_num) five_quarters_lt_sqrt_two) ρ₁
          let u : boxComplement (T.sheet b) (T.box b) :=
            ⟨T.box b (z.1, w), (T.mem_boxComplement (b := b) (z := (z.1, w))).2 far⟩
          refine ⟨(T.cap A (A.map b u), ⟨2 * c, by linarith, by linarith⟩),
            show 2 * c < 1 by linarith, ?_⟩
          have na : neckCoordinate ‖w‖ = a := by rw [nw, eρ]
          have back : (‖z.2‖ / ρ) • w = z.2 := by
            rw [hw, smul_smul, show ‖z.2‖ / ρ * (ρ / ‖z.2‖) = 1 by field_simp, one_smul]
          rw [T.collarMap_cap, T.side_map]
          change T.half b (T.box b (z.1, w)) (2 * c) = _
          rw [T.half_box (z := (z.1, w)) (show ‖w‖ < 2 by rw [nw]; exact ρ₂)]
          change T.neckPoint (if 0 ≤ neckCoordinate ‖w‖ then b else !b) z.1 w |neckCoordinate ‖w‖|
            (2 * c / 2) = _
          rw [na, ite_eq_left a0, abs_of_nonneg a0, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
            neckPoint, eR, eτ, nw, back, sub_sub_cancel]
        · have big : 1 / 2 ≤ a := le_trans (by norm_num) a1
          have R : ‖z.2‖ = 1 + a ^ 2 := by
            rw [← eR, radius, damping_eq_zero big, zero_mul, sub_zero]
          have D : c = 1 - (s : ℝ) := by
            rw [← eτ, depth, slope_eq_one big, mul_one]
          have out : T.box b z ∉ openBox (T.sheet b) (T.box b) 2 := by
            intro h
            have := T.box_mem_openBox.1 h
            nlinarith
          refine ⟨(T.cap A (A.map b ⟨_, T.notMem_boxComplement_of_notMem out⟩),
            ⟨2 * c, by linarith, by linarith⟩), show 2 * c < 1 by linarith, ?_⟩
          rw [T.collarMap_cap, T.side_map]
          change T.half b (T.box b z) (2 * c) = _
          rw [T.half_outer out, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), D, sub_sub_cancel]
  rw [e]
  exact (o₁.union o₂).union o₃

theorem collarMap_notMem_boundary (z : (T.edge A).space) {θ : I} (h : 0 < (θ : ℝ)) :
    T.collarMap A (z, θ) ∉ T.boundary := by
  rw [← T.range_collarMap_zero A]
  rintro ⟨z', e⟩
  have := congrArg (fun p : (T.edge A).space × I => (p.2 : ℝ)) (T.injective_collarMap A e)
  exact h.ne this

def lower (p : Cyl (T.edge A).space) : ↥(T.boundaryᶜ) :=
  ⟨T.collarMap A (cylBase p, clip (cylHeight p)),
    T.collarMap_notMem_boundary A _ (clip_pos _)⟩

theorem lower_val {p : Cyl (T.edge A).space} (h : cylHeight p ∈ Ioo (0 : ℝ) 1) :
    (T.lower A p).1 = T.collarMap A (cylBase p, ⟨cylHeight p, h.1.le, h.2.le⟩) :=
  congrArg (fun θ => T.collarMap A (cylBase p, θ)) (Subtype.ext (clip_of_mem h))

theorem isLocalDiffeomorphAt_wall (b : Bool) (x : (T.sheet b).space) :
    IsLocalDiffeomorphAt (closedModel (m + 1)) (closedModel (m + 1)) ∞
      (fun y => (T.wall A b y : (T.edge A).space)) x := by
  have := A.smooth
  change IsManifold (closedModel (m + 1)) ∞ A.target.space at this
  cases b
  · exact IsLocalDiffeomorphAt.comp (K := closedModel (m + 1))
      (P := ((T.sheet true).space ⊕ (T.sheet false).space) ⊕ A.target.space)
      (isLocalDiffeomorphAt_inr (A := (T.sheet true).space) x)
      (isLocalDiffeomorphAt_inl (B := A.target.space) _)
  · exact IsLocalDiffeomorphAt.comp (K := closedModel (m + 1))
      (P := ((T.sheet true).space ⊕ (T.sheet false).space) ⊕ A.target.space)
      (isLocalDiffeomorphAt_inl (B := (T.sheet false).space) x)
      (isLocalDiffeomorphAt_inl (B := A.target.space) _)

theorem isLocalDiffeomorphAt_cap (y : A.target.space) :
    IsLocalDiffeomorphAt (closedModel (m + 1)) (closedModel (m + 1)) ∞
      (fun y => (T.cap A y : (T.edge A).space)) y := by
  have := A.smooth
  change IsManifold (closedModel (m + 1)) ∞ A.target.space at this
  exact isLocalDiffeomorphAt_inr (A := (T.sheet true).space ⊕ (T.sheet false).space) y

theorem smooth_edge : IsSmoothAtlas (T.edge A) := by
  have := A.smooth
  change IsManifold (closedModel (m + 1)) ∞ A.target.space at this
  change IsManifold (closedModel (m + 1)) ∞
    (((T.sheet true).space ⊕ (T.sheet false).space) ⊕ A.target.space)
  infer_instance

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
