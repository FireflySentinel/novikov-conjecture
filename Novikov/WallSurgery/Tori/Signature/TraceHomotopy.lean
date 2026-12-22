module

public import Novikov.WallSurgery.Tori.Signature.TraceFlat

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

theorem exists_surgery_homotopies {V : Type} [TopologicalSpace V]
    (a : ∀ b, C((T.sheet b).space, V)) (c : C(A.target.space, V))
    (glue : ∀ b z, ‖z.2‖ ≤ 2 → a b (T.box b z) = a (!b) (T.box (!b) z))
    (cO : ∀ b (u : boxComplement (T.sheet b) (T.box b)),
      u.1 ∉ openBox (T.sheet b) (T.box b) 2 → c (A.map b u) = a b u.1)
    (cN : ∀ b (u : boxComplement (T.sheet b) (T.box b)) t w, u.1 = T.box b (t, w) → ‖w‖ < 2 →
      c (A.map b u) = a b (T.box b (t, (2 / ‖w‖) • w)))
    (g : C(T.Total, V)) (hg : ∀ b x (h : ℝ), g (T.pt b x h) = a b x) :
    ∃ (a' : ∀ b, C((T.sheet b).space, T.Total)) (c' : C(A.target.space, T.Total)),
      (∀ t w, ‖w‖ ≤ 2 → a' true (T.box true (t, w)) = a' false (T.box false (t, w))) ∧
      (∀ b (u : boxComplement (T.sheet b) (T.box b)),
        u.1 ∉ openBox (T.sheet b) (T.box b) 2 → c' (A.map b u) = a' b u.1) ∧
      (∀ b (u : boxComplement (T.sheet b) (T.box b)) t w, u.1 = T.box b (t, w) → ‖w‖ < 2 →
        c' (A.map b u) = a' b (T.box b (t, (2 / ‖w‖) • w))) ∧
      (∀ b, ∃ H : C(I × (T.sheet b).space, T.Total),
        (∀ x, H (0, x) = T.pt b x 0) ∧ ∀ x, H (1, x) = a' b x) ∧
      (∃ H : C(I × A.target.space, T.Total),
        (∀ y, H (0, y) = T.side A (y, 0)) ∧ ∀ y, H (1, y) = c' y) ∧
      ∃ H : C(I × A.target.space, V),
        (∀ y, H (0, y) = g (T.side A (y, 0))) ∧ ∀ y, H (1, y) = c y := by
  choose S Sbox Sout using fun b => exists_shrink (T.box b) (T.box_open b)
  have zero : ((0 : I) : ℝ) = 0 := rfl
  have one : ((1 : I) : ℝ) = 1 := rfl
  obtain ⟨H₁, H₁in, H₁out⟩ := T.exists_neck A S Sbox
  obtain ⟨H₂, H₂in, H₂out⟩ := T.exists_flat A a glue
  set a' : ∀ b, C((T.sheet b).space, T.Total) := fun b =>
    ⟨fun x => T.pt b (S b (1, x)) 1, (T.continuous_pt b).comp
      (((S b).continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩
    with ha'
  set c' : C(A.target.space, T.Total) :=
    ⟨fun y => H₁ (y, 1), H₁.continuous.comp (continuous_id.prodMk continuous_const)⟩ with hc'
  have moved (b : Bool) (z : Torus r × EuclideanSpace ℝ (Fin q)) :
      a' b (T.box b z) = T.pt b (T.box b (z.1, shrinkFactor ‖z.2‖ • z.2)) 1 := by
    change T.pt b (S b (1, T.box b z)) 1 = _
    rw [Sbox, one, sub_self, zero_add, one_mul]
  have still (b : Bool) (x : (T.sheet b).space) : S b (0, x) = x := by
    by_cases hx : x ∈ range (T.box b)
    · obtain ⟨z, rfl⟩ := hx
      rw [Sbox, zero, sub_zero, zero_mul, add_zero, one_smul]
    · exact Sout b 0 x hx
  have outside (b : Bool) (x : (T.sheet b).space) (ρ : ℝ)
      (hx : x ∉ openBox (T.sheet b) (T.box b) 2) (hρ : ρ < 2) :
      x ∉ T.box b '' (univ ×ˢ closedBall 0 ρ) := by
    rintro ⟨z, ⟨-, hz⟩, e⟩
    exact hx ⟨z, ⟨mem_univ _, mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hz).trans_lt hρ)⟩, e⟩
  have inside (b : Bool) (x : (T.sheet b).space) (ρ : ℝ)
      (hx : x ∈ openBox (T.sheet b) (T.box b) ρ) (hn : x ∉ openBox (T.sheet b) (T.box b) 2) :
      ∃ z, T.box b z = x ∧ 2 ≤ ‖z.2‖ ∧ ‖z.2‖ < ρ := by
    obtain ⟨z, ⟨-, hz⟩, e⟩ := hx
    rw [mem_ball_zero_iff] at hz
    refine ⟨z, e, not_lt.1 fun h => hn ?_, hz⟩
    rw [← e]
    exact T.box_mem_openBox.2 h
  have out_c (b : Bool) (u : boxComplement (T.sheet b) (T.box b))
      (hu : u.1 ∉ openBox (T.sheet b) (T.box b) 2) : c' (A.map b u) = a' b u.1 := by
    change H₁ (A.map b u, 1) = T.pt b (S b (1, u.1)) 1
    by_cases hm : u.1 ∈ openBox (T.sheet b) (T.box b) (5 / 2)
    swap
    · refine H₁out b u 1 ?_
      rintro ⟨z, ⟨-, hz⟩, e⟩
      exact hm ⟨z, ⟨mem_univ _, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))⟩, e⟩
    obtain ⟨z, e, two, hz⟩ := inside b u.1 _ hm hu
    rw [H₁in b u z 1 e.symm hz, T.neckValue_far b (S b) (Sbox b) z 1 (by linarith) hz, e]
  have in_c (b : Bool) (u : boxComplement (T.sheet b) (T.box b)) (t : Torus r)
      (w : EuclideanSpace ℝ (Fin q)) (hu : u.1 = T.box b (t, w)) (w₂ : ‖w‖ < 2) :
      c' (A.map b u) = a' b (T.box b (t, (2 / ‖w‖) • w)) := by
    have w₁ : 1 < ‖w‖ := (T.mem_boxComplement (b := b) (z := (t, w))).1 (hu ▸ u.2)
    have pos : 0 < ‖w‖ := zero_lt_one.trans w₁
    have two : ‖(2 / ‖w‖) • w‖ = 2 := norm_smul_div pos zero_le_two
    change H₁ (A.map b u, 1) = _
    rw [H₁in b u (t, w) 1 hu (lt_trans w₂ (by norm_num)), moved]
    have R1 : neckRadius ‖w‖ ((1 : I) : ℝ) = 1 := by
      rw [neckRadius, one, sub_self, zero_mul, zero_add]
    have k : shrinkFactor ‖(2 / ‖w‖) • w‖ • ((2 / ‖w‖) • w) =
        (neckRadius ‖w‖ ((1 : I) : ℝ) / ‖w‖) • w := by
      have k2 := shrinkFactor_mul (ρ := 2) one_le_two (by norm_num)
      rw [two, smul_smul, R1]
      congr 1
      rw [← mul_div_assoc, k2]
    change T.neckValue b ((t, w), 1) = T.pt b (T.box b (t, shrinkFactor ‖(2 / ‖w‖) • w‖ •
      ((2 / ‖w‖) • w))) 1
    rw [k]
    exact T.neck_at_one _ b ((t, w), 1) pos R1
  refine ⟨a', c', ?_, out_c, in_c, fun b => ?_, ?_, ?_⟩
  · intro t w hw
    rw [moved true (t, w), moved false (t, w)]
    refine T.pt_glue _ ?_
    change ‖shrinkFactor ‖w‖ • w‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (shrinkFactor_nonneg _)]
    exact shrinkFactor_mul_le (norm_nonneg _) (hw.trans (by norm_num))
  · refine ⟨⟨fun p => T.pt b (S b (p.1, p.2)) p.1, (T.continuous_pt b).comp
      ((S b).continuous.prodMk (continuous_subtype_val.comp continuous_fst))⟩,
      fun x => ?_, fun x => rfl⟩
    change T.pt b (S b (0, x)) ((0 : I) : ℝ) = _
    rw [still, zero]
  · refine ⟨H₁.comp ⟨Prod.swap, continuous_swap⟩, fun y => ?_, fun y => rfl⟩
    change H₁ (y, 0) = T.side A (y, 0)
    obtain ⟨b, u, rfl⟩ := A.cover y
    rw [T.side_map]
    by_cases hm : u.1 ∈ openBox (T.sheet b) (T.box b) 2
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩ := hm
      rw [mem_ball_zero_iff] at hw
      change ‖w‖ < 2 at hw
      rw [H₁in b u (t, w) 0 e.symm (lt_trans hw (by norm_num)), ← e,
        T.half_box (z := (t, w)) hw, neckValue, neckPoint]
      have e₁ : radius |neckCoordinate ‖w‖| (((0 : I) : ℝ) / 2) =
          neckRadius ‖w‖ ((0 : I) : ℝ) := by
        rw [radius, neckRadius, zero, zero_div, sq_abs]
        ring
      have e₂ : depth |neckCoordinate ‖w‖| (((0 : I) : ℝ) / 2) = 0 := by
        rw [depth, zero, zero_div, zero_mul]
      rw [e₁, e₂, sub_zero]
    · rw [T.half_outer hm, zero, zero_div, sub_zero,
        H₁out b u 0 (outside b _ _ hm (by norm_num)), still]
  · refine ⟨H₂.comp ⟨Prod.swap, continuous_swap⟩, fun y => ?_, fun y => ?_⟩
    · change H₂ (y, 0) = g (T.side A (y, 0))
      obtain ⟨b, u, rfl⟩ := A.cover y
      rw [T.side_map]
      by_cases hm : u.1 ∈ openBox (T.sheet b) (T.box b) 2
      · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩ := hm
        rw [mem_ball_zero_iff] at hw
        change ‖w‖ < 2 at hw
        have w₁ : 1 < ‖w‖ := (T.mem_boxComplement (b := b) (z := (t, w))).1 (e.symm ▸ u.2)
        have pos : 0 < ‖w‖ := zero_lt_one.trans w₁
        rw [H₂in b u (t, w) 0 e.symm (lt_trans hw (by norm_num)), ← e,
          T.half_box (z := (t, w)) hw, neckPoint, hg, flatValue]
        change a b (T.box b (t, (((1 - ((0 : I) : ℝ)) * (1 + neckCoordinate ‖w‖ ^ 2) +
          ((0 : I) : ℝ) * max 2 ‖w‖) / ‖w‖) • w)) =
          a (if 0 ≤ neckCoordinate ‖w‖ then b else !b)
            (T.box (if 0 ≤ neckCoordinate ‖w‖ then b else !b)
              (t, (radius |neckCoordinate ‖w‖| (((0 : I) : ℝ) / 2) / ‖w‖) • w))
        have e₁ : radius |neckCoordinate ‖w‖| (((0 : I) : ℝ) / 2) =
            1 + neckCoordinate ‖w‖ ^ 2 := by
          rw [radius, zero, zero_div, sq_abs]
          ring
        rw [e₁, zero, sub_zero, one_mul, zero_mul, add_zero]
        have either (s : Bool) (z : Torus r × EuclideanSpace ℝ (Fin q)) (hz : ‖z.2‖ ≤ 2) :
            a b (T.box b z) = a s (T.box s z) := by
          rcases Bool.eq_or_eq_not s b with rfl | rfl
          · rfl
          · exact glue b z hz
        refine either _ _ ?_
        change ‖((1 + neckCoordinate ‖w‖ ^ 2) / ‖w‖) • w‖ ≤ 2
        rw [norm_smul_div pos (add_nonneg zero_le_one (sq_nonneg _))]
        linarith [neckCoordinate_sq_le_one w₁ hw]
      · rw [T.half_outer hm, hg]
        by_cases h3 : u.1 ∈ openBox (T.sheet b) (T.box b) 3
        swap
        · refine H₂out b u 0 ?_
          rintro ⟨z, ⟨-, hz⟩, e⟩
          exact h3 ⟨z, ⟨mem_univ _, mem_ball_zero_iff.2
            ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))⟩, e⟩
        obtain ⟨z, e, two, hz⟩ := inside b u.1 _ h3 hm
        rw [H₂in b u z 0 e.symm hz, T.flatValue_far a b z 0 (by linarith) two, e]
    · change H₂ (y, 1) = c y
      obtain ⟨b, u, rfl⟩ := A.cover y
      by_cases hm : u.1 ∈ openBox (T.sheet b) (T.box b) 2
      · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, e⟩ := hm
        rw [mem_ball_zero_iff] at hw
        change ‖w‖ < 2 at hw
        rw [H₂in b u (t, w) 1 e.symm (lt_trans hw (by norm_num)), cN b u t w e.symm hw, flatValue]
        change a b (T.box b (t, (((1 - ((1 : I) : ℝ)) * (1 + neckCoordinate ‖w‖ ^ 2) +
          ((1 : I) : ℝ) * max 2 ‖w‖) / ‖w‖) • w)) = _
        rw [one, sub_self, zero_mul, zero_add, one_mul, max_eq_left hw.le]
      · rw [cO b u hm]
        by_cases h3 : u.1 ∈ openBox (T.sheet b) (T.box b) 3
        swap
        · refine H₂out b u 1 ?_
          rintro ⟨z, ⟨-, hz⟩, e⟩
          exact h3 ⟨z, ⟨mem_univ _, mem_ball_zero_iff.2
            ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num))⟩, e⟩
        obtain ⟨z, e, two, hz⟩ := inside b u.1 _ h3 hm
        rw [H₂in b u z 1 e.symm hz, T.flatValue_far a b z 1 (by linarith) two, e]


end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
