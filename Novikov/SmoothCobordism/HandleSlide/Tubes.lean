module

public import Novikov.SmoothCobordism.HandleSlide.Charts

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Real
open scoped ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

variable {a b n : ℕ}

def shrink (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (8 : ℝ)⁻¹ • OpenPartialHomeomorph.univUnitBall z

def grow (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  OpenPartialHomeomorph.univUnitBall.symm ((8 : ℝ) • z)

def radius (z : EuclideanSpace ℝ (Fin n)) : ℝ := √(1 + ‖z‖ ^ 2)

theorem norm_shrink_lt (z : EuclideanSpace ℝ (Fin n)) : ‖shrink z‖ < 1 / 8 := by
  have h : OpenPartialHomeomorph.univUnitBall z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
  rw [mem_ball_zero_iff] at h
  rw [shrink, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

theorem mem_ball_of_norm_lt {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1 / 8) :
    (8 : ℝ) • z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

theorem grow_shrink (z : EuclideanSpace ℝ (Fin n)) : grow (shrink z) = z := by
  rw [grow, shrink, smul_inv_smul₀ (by norm_num : (8 : ℝ) ≠ 0)]
  exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ z)

theorem shrink_grow {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1 / 8) : shrink (grow z) = z := by
  have h : OpenPartialHomeomorph.univUnitBall
      (OpenPartialHomeomorph.univUnitBall.symm ((8 : ℝ) • z)) = (8 : ℝ) • z :=
    OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_of_norm_lt hz)
  rw [shrink, grow, h, inv_smul_smul₀ (by norm_num : (8 : ℝ) ≠ 0)]

theorem contDiff_shrink : ContDiff ℝ ∞ (shrink (n := n)) :=
  OpenPartialHomeomorph.contDiff_univUnitBall.const_smul _

theorem contDiffAt_grow {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1 / 8) :
    ContDiffAt ℝ ∞ grow z := by
  have h : ContDiffAt ℝ ∞ OpenPartialHomeomorph.univUnitBall.symm ((8 : ℝ) • z) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_of_norm_lt hz))
  exact h.comp z (contDiffAt_id.const_smul (8 : ℝ))

theorem shrink_zero : shrink (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [shrink, OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero]

theorem radius_pos (z : EuclideanSpace ℝ (Fin n)) : 0 < radius z :=
  sqrt_pos.2 (by positivity)

theorem radius_sq (z : EuclideanSpace ℝ (Fin n)) : radius z ^ 2 = 1 + ‖z‖ ^ 2 :=
  sq_sqrt (by positivity)

theorem radius_zero : radius (0 : EuclideanSpace ℝ (Fin n)) = 1 := by simp [radius]

theorem contDiff_radius : ContDiff ℝ ∞ (radius (n := n)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity

theorem radius_shrink_le (z : EuclideanSpace ℝ (Fin n)) : radius (shrink z) ≤ 101 / 100 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_shrink_lt z).le 2
  refine (sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
  nlinarith

theorem abs_radius_smul_head_le {m : ℕ} (u : EuclideanSpace ℝ (Fin (m + 1))) (hu : ‖u‖ = 1)
    (z : EuclideanSpace ℝ (Fin n)) : |(radius (shrink z) • u) 0| ≤ 101 / 100 := by
  refine (abs_head_le _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (radius_pos _).le, hu, mul_one]
  exact radius_shrink_le z

theorem value_of_mem {u : Model a b} (h₁ : -(7 / 2) < u.1) (h₂ : u.1 ≤ 7 / 2)
    (ht : sqr u < 4) : value u = profile u.1 + (‖u.2.2‖ ^ 2 - ‖u.2.1‖ ^ 2) :=
  value_of_core (abs_le.2 ⟨h₁.le, h₂⟩) ht.le

def leftTube (p : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)) : Model a b :=
  leftMap (radius (shrink p.2) • p.1, shrink p.2)

def leftTubeInv (m : Model a b) : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b) :=
  ((radius m.2.2)⁻¹ • (leftBack m).1, grow m.2.2)

def leftRegion (a b : ℕ) : Set (Model a b) :=
  {m | -(7 / 2) < m.1 ∧ m.1 < π / 2 ∧ sqr m < 4 ∧ ‖m.2.2‖ < 1 / 8}

theorem isOpen_leftRegion : IsOpen (leftRegion a b) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt contDiff_sqr.continuous continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const)))

theorem leftTube_zero (u : EuclideanSpace ℝ (Fin (a + 1))) :
    leftTube (u, (0 : EuclideanSpace ℝ (Fin b))) = leftMap (u, 0) := by
  simp only [leftTube, shrink_zero, radius_zero, one_smul]

theorem contDiffAt_leftTube {p : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b)}
    (hp : ‖p.1‖ = 1) : ContDiffAt ℝ ∞ leftTube p := by
  have hz : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b) =>
      shrink q.2) p := (contDiff_shrink.comp contDiff_snd).contDiffAt
  have h : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (a + 1)) × EuclideanSpace ℝ (Fin b) =>
      (radius (shrink q.2) • q.1, shrink q.2)) p :=
    (((contDiff_radius.comp (contDiff_shrink.comp contDiff_snd)).smul
      contDiff_fst).contDiffAt).prodMk hz
  exact (contDiffAt_leftMap (lt_of_le_of_lt (abs_radius_smul_head_le p.1 hp p.2)
    (by norm_num))).comp p h

theorem contDiffAt_leftTubeInv {m : Model a b} (hm : m ∈ leftRegion a b) :
    ContDiffAt ℝ ∞ leftTubeInv m := by
  have h₁ : ContDiffAt ℝ ∞ (fun v : Model a b => (radius v.2.2)⁻¹) m :=
    ((contDiff_radius.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).inv
      (radius_pos _).ne'
  have h₂ : ContDiffAt ℝ ∞ (fun v : Model a b => grow v.2.2) m :=
    ContDiffAt.comp (g := grow) (f := fun v : Model a b => v.2.2) m (contDiffAt_grow hm.2.2.2)
      (contDiff_snd.comp contDiff_snd).contDiffAt
  exact (h₁.smul (contDiff_fst.comp contDiff_leftBack).contDiffAt).prodMk h₂

theorem leftTube_spec (u : EuclideanSpace ℝ (Fin (a + 1))) (hu : ‖u‖ = 1)
    (z : EuclideanSpace ℝ (Fin b)) :
    leftTube (u, z) ∈ leftRegion a b ∧ value (leftTube (u, z)) = 0 ∧
      leftTubeInv (leftTube (u, z)) = (u, z) := by
  have h₃ := pi_gt_three
  have hhead := abs_radius_smul_head_le (n := b) u hu z
  have hx := leftInv_mem_tube hhead
  set w : EuclideanSpace ℝ (Fin (a + 1)) := radius (shrink z) • u with hw
  have hnorm : ‖w‖ ^ 2 = 1 + ‖shrink z‖ ^ 2 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (radius_pos _).le, hu, mul_one, radius_sq]
  have h75 : |w 0| ≤ 7 / 5 := hhead.trans (by norm_num)
  have hz := norm_shrink_lt z
  have hsplit := norm_sq_split w
  have hzsq := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
  have hsq : sqr (leftTube (u, z)) < 4 := by
    change ‖tail w‖ ^ 2 + ‖shrink z‖ ^ 2 < 4
    have := sq_nonneg (w 0)
    nlinarith
  have h₁ : -(7 / 2) < (leftTube (u, z)).1 ∨ (leftTube (u, z)).1 = -(7 / 2) :=
    hx.1.eq_or_lt.elim (fun h => Or.inr h.symm) Or.inl
  have hlow : -(7 / 2) < (leftTube (u, z)).1 := by
    have h := abs_leftInv_add_le (c := 9 / 10) hhead (by norm_num) (by norm_num)
      (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        show (707 : ℝ) / 500 < √2 by rw [lt_sqrt (by norm_num)]; norm_num])
    have h₂ := (abs_le.1 h).1
    have h₄ := pi_lt_d2
    change -(7 / 2) < leftInv (w 0)
    linarith
  have hhigh : (leftTube (u, z)).1 < π / 2 := lt_of_le_of_lt hx.2 (by linarith)
  refine ⟨⟨hlow, hhigh, hsq, hz⟩, ?_, ?_⟩
  · have h := value_leftMap (p := (w, shrink z)) h75
      (abs_le.2 ⟨hx.1, hx.2.trans (by norm_num)⟩) (le_of_lt hsq)
    change value (leftTube (u, z)) = 1 - ‖w‖ ^ 2 + ‖shrink z‖ ^ 2 at h
    rw [h, hnorm]
    ring
  · have h : leftBack (leftTube (u, z)) = (w, shrink z) := leftBack_leftMap (p := (w, shrink z)) h75
    have h₄ : (leftTube (u, z)).2.2 = shrink z := rfl
    rw [leftTubeInv, h, h₄, grow_shrink]
    change (_, z) = (u, z)
    rw [hw, inv_smul_smul₀ (radius_pos _).ne']

theorem leftTube_leftTubeInv {m : Model a b} (hm : m ∈ leftRegion a b) (h0 : value m = 0) :
    ‖(leftTubeInv m).1‖ = 1 ∧ leftTube (leftTubeInv m) = m := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  obtain ⟨h₁, h₂, ht, hz⟩ := hm
  have hv := value_of_mem h₁ (by linarith) ht
  rw [h0] at hv
  have hx : |m.1| ≤ 7 / 2 := abs_le.2 ⟨h₁.le, by linarith⟩
  have hnorm : ‖(leftBack m).1‖ = radius m.2.2 := by
    refine (pow_left_inj₀ (norm_nonneg _) (radius_pos _).le two_ne_zero).1 ?_
    change ‖cons (leftCoord m.1) m.2.1‖ ^ 2 = _
    rw [norm_sq_cons, radius_sq, leftCoord_sq]
    rw [profile_of_abs_le hx] at hv
    linarith
  refine ⟨?_, ?_⟩
  · change ‖(radius m.2.2)⁻¹ • (leftBack m).1‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (radius_pos _).le, hnorm,
      inv_mul_cancel₀ (radius_pos _).ne']
  · have h₅ : shrink (grow m.2.2) = m.2.2 := shrink_grow hz
    change leftMap (radius (shrink (grow m.2.2)) • (radius m.2.2)⁻¹ • (leftBack m).1,
      shrink (grow m.2.2)) = m
    rw [h₅, smul_inv_smul₀ (radius_pos _).ne']
    exact leftMap_leftBack (by linarith) h₂.le

def rightTube (p : EuclideanSpace ℝ (Fin (b + 1)) × EuclideanSpace ℝ (Fin a)) : Model a b :=
  rightMap (shrink p.2, radius (shrink p.2) • p.1)

def rightTubeInv (m : Model a b) : EuclideanSpace ℝ (Fin (b + 1)) × EuclideanSpace ℝ (Fin a) :=
  ((radius m.2.1)⁻¹ • (rightBack m).2, grow m.2.1)

def rightRegion (a b : ℕ) : Set (Model a b) :=
  {m | -(π / 2) < m.1 ∧ m.1 < 7 / 2 ∧ sqr m < 4 ∧ ‖m.2.1‖ < 1 / 8}

theorem isOpen_rightRegion : IsOpen (rightRegion a b) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt contDiff_sqr.continuous continuous_const).inter
        (isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const)))

theorem rightTube_zero (u : EuclideanSpace ℝ (Fin (b + 1))) :
    rightTube (u, (0 : EuclideanSpace ℝ (Fin a))) = rightMap (0, u) := by
  simp only [rightTube, shrink_zero, radius_zero, one_smul]

theorem contDiffAt_rightTube {p : EuclideanSpace ℝ (Fin (b + 1)) × EuclideanSpace ℝ (Fin a)}
    (hp : ‖p.1‖ = 1) : ContDiffAt ℝ ∞ rightTube p := by
  have hz : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (b + 1)) × EuclideanSpace ℝ (Fin a) =>
      shrink q.2) p := (contDiff_shrink.comp contDiff_snd).contDiffAt
  have h : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (b + 1)) × EuclideanSpace ℝ (Fin a) =>
      (shrink q.2, radius (shrink q.2) • q.1)) p :=
    hz.prodMk (((contDiff_radius.comp (contDiff_shrink.comp contDiff_snd)).smul
      contDiff_fst).contDiffAt)
  exact (contDiffAt_rightMap (lt_of_le_of_lt (abs_radius_smul_head_le p.1 hp p.2)
    (by norm_num))).comp p h

theorem contDiffAt_rightTubeInv {m : Model a b} (hm : m ∈ rightRegion a b) :
    ContDiffAt ℝ ∞ rightTubeInv m := by
  have h₁ : ContDiffAt ℝ ∞ (fun v : Model a b => (radius v.2.1)⁻¹) m :=
    ((contDiff_radius.comp (contDiff_fst.comp contDiff_snd)).contDiffAt).inv
      (radius_pos _).ne'
  have h₂ : ContDiffAt ℝ ∞ (fun v : Model a b => grow v.2.1) m :=
    ContDiffAt.comp (g := grow) (f := fun v : Model a b => v.2.1) m (contDiffAt_grow hm.2.2.2)
      (contDiff_fst.comp contDiff_snd).contDiffAt
  exact (h₁.smul (contDiff_snd.comp contDiff_rightBack).contDiffAt).prodMk h₂

theorem rightTube_spec (u : EuclideanSpace ℝ (Fin (b + 1))) (hu : ‖u‖ = 1)
    (z : EuclideanSpace ℝ (Fin a)) :
    rightTube (u, z) ∈ rightRegion a b ∧ value (rightTube (u, z)) = 0 ∧
      rightTubeInv (rightTube (u, z)) = (u, z) := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have hhead := abs_radius_smul_head_le (n := a) u hu z
  set w : EuclideanSpace ℝ (Fin (b + 1)) := radius (shrink z) • u with hw
  have hhead' : |-w 0| ≤ 101 / 100 := by rwa [abs_neg]
  have hx := leftInv_mem_tube hhead'
  have hnorm : ‖w‖ ^ 2 = 1 + ‖shrink z‖ ^ 2 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (radius_pos _).le, hu, mul_one, radius_sq]
  have h75 : |w 0| ≤ 7 / 5 := hhead.trans (by norm_num)
  have hz := norm_shrink_lt z
  have hsplit := norm_sq_split w
  have hzsq := pow_le_pow_left₀ (norm_nonneg _) hz.le 2
  have hsq : sqr (rightTube (u, z)) < 4 := by
    change ‖shrink z‖ ^ 2 + ‖tail w‖ ^ 2 < 4
    have := sq_nonneg (w 0)
    nlinarith
  have hhigh : (rightTube (u, z)).1 < 7 / 2 := by
    have h := abs_leftInv_add_le (c := 9 / 10) hhead' (by norm_num) (by norm_num)
      (by nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        show (707 : ℝ) / 500 < √2 by rw [lt_sqrt (by norm_num)]; norm_num])
    have h₂ := (abs_le.1 h).1
    change -leftInv (-w 0) < 7 / 2
    linarith
  have hlow : -(π / 2) < (rightTube (u, z)).1 := by
    change -(π / 2) < -leftInv (-w 0)
    have := hx.2
    linarith
  refine ⟨⟨hlow, hhigh, hsq, hz⟩, ?_, ?_⟩
  · have h := value_rightMap (p := (shrink z, w)) h75
      (abs_le.2 ⟨by change -(7 / 2) ≤ -leftInv (-w 0); linarith [hx.2],
        by change -leftInv (-w 0) ≤ 7 / 2; linarith [hx.1]⟩) (le_of_lt hsq)
    change value (rightTube (u, z)) = -1 - ‖shrink z‖ ^ 2 + ‖w‖ ^ 2 at h
    rw [h, hnorm]
    ring
  · have h : rightBack (rightTube (u, z)) = (shrink z, w) :=
      rightBack_rightMap (p := (shrink z, w)) h75
    have h₅ : (rightTube (u, z)).2.1 = shrink z := rfl
    rw [rightTubeInv, h, h₅, grow_shrink]
    change (_, z) = (u, z)
    rw [hw, inv_smul_smul₀ (radius_pos _).ne']

theorem rightTube_rightTubeInv {m : Model a b} (hm : m ∈ rightRegion a b) (h0 : value m = 0) :
    ‖(rightTubeInv m).1‖ = 1 ∧ rightTube (rightTubeInv m) = m := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  obtain ⟨h₁, h₂, ht, hy⟩ := hm
  have hv := value_of_mem (u := m) (by linarith) h₂.le ht
  rw [h0] at hv
  have hx : |m.1| ≤ 7 / 2 := abs_le.2 ⟨by linarith, h₂.le⟩
  have hnorm : ‖(rightBack m).2‖ = radius m.2.1 := by
    refine (pow_left_inj₀ (norm_nonneg _) (radius_pos _).le two_ne_zero).1 ?_
    change ‖cons (rightCoord m.1) m.2.2‖ ^ 2 = _
    rw [norm_sq_cons, radius_sq, rightCoord, neg_sq, leftCoord_sq, sin_neg]
    rw [profile_of_abs_le hx] at hv
    linarith
  refine ⟨?_, ?_⟩
  · change ‖(radius m.2.1)⁻¹ • (rightBack m).2‖ = 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (radius_pos _).le, hnorm,
      inv_mul_cancel₀ (radius_pos _).ne']
  · have h₅ : shrink (grow m.2.1) = m.2.1 := shrink_grow hy
    change rightMap (shrink (grow m.2.1),
      radius (shrink (grow m.2.1)) • (radius m.2.1)⁻¹ • (rightBack m).2) = m
    rw [h₅, smul_inv_smul₀ (radius_pos _).ne']
    exact rightMap_rightBack h₁.le (by linarith)

theorem leftTube_eq_rightTube_iff {u : EuclideanSpace ℝ (Fin (a + 1))} (hu : ‖u‖ = 1)
    {v : EuclideanSpace ℝ (Fin (b + 1))} (hv : ‖v‖ = 1) :
    leftMap (u, (0 : EuclideanSpace ℝ (Fin b))) = rightMap ((0 : EuclideanSpace ℝ (Fin a)), v) ↔
      u = cons 1 0 ∧ v = cons (-1) 0 := by
  have h₃ := pi_gt_three
  have h₄ := pi_lt_d2
  have hu0 : |u 0| ≤ 1 := hu ▸ abs_head_le u
  have hv0 : |v 0| ≤ 1 := hv ▸ abs_head_le v
  have h1 : leftCoord 0 = 1 := by
    have h := leftCoord_sq 0
    rw [sin_zero, add_zero] at h
    have hpos : 0 ≤ leftCoord 0 := by
      refine mul_nonneg (sqrt_nonneg _) (sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;> linarith
    exact (pow_eq_one_iff_of_nonneg hpos two_ne_zero).1 h
  constructor
  · intro h
    have hx : leftInv (u 0) = rightInv (v 0) := congrArg Prod.fst h
    have hy : tail u = 0 := congrArg (fun m : Model a b => m.2.1) h
    have hz : (0 : EuclideanSpace ℝ (Fin b)) = tail v := congrArg (fun m : Model a b => m.2.2) h
    have hl := leftInv_mem_unit hu0
    have hr := leftInv_mem_unit (u := -v 0) (by rwa [abs_neg])
    have hx0 : leftInv (u 0) = 0 := by
      refine le_antisymm hl.2 ?_
      rw [hx, rightInv]
      linarith [hr.2]
    have hu1 : u 0 = 1 := by
      have h' := congrArg leftCoord hx0
      rwa [leftCoord_leftInv (hu0.trans (by norm_num)), h1] at h'
    have hv1 : v 0 = -1 := by
      have h' := congrArg rightCoord (hx.symm.trans hx0)
      rwa [rightCoord_rightInv (hv0.trans (by norm_num)), rightCoord, neg_zero, h1] at h'
    exact ⟨by rw [← cons_tail u, hu1, hy], by rw [← cons_tail v, hv1, ← hz]⟩
  · rintro ⟨rfl, rfl⟩
    have e₁ : leftInv 1 = 0 := by
      rw [← h1, leftInv_leftCoord (by linarith) (by positivity)]
    change (leftInv 1, ((0 : EuclideanSpace ℝ (Fin a)), (0 : EuclideanSpace ℝ (Fin b)))) =
      (rightInv (-1), (0, 0))
    rw [rightInv, neg_neg, e₁, neg_zero]

end Novikov.SmoothCobordism.HandleSlide
