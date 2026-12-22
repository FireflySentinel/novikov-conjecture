module

public import Novikov.WallSurgery.Tori.Signature.Additivity
public import Novikov.WallSurgery.Tori.Signature.Fold
public import Novikov.WallSurgery.Tori.Normal.DoubleHomotopy
public import Novikov.WallSurgery.Tori.GluingLemma

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped unitInterval NNReal Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere)

variable {k n : ℕ}

def headCoords (x : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => x i.castSucc

theorem continuous_headCoords : Continuous (headCoords (k := k)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)

theorem norm_sq_headCoords (x : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖x‖ ^ 2 = ‖headCoords x‖ ^ 2 + x (Fin.last k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  rfl

theorem norm_headCoords_le (x : EuclideanSpace ℝ (Fin (k + 1))) : ‖headCoords x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (by rw [norm_sq_headCoords x]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem foldRadius_eq (x : EuclideanSpace ℝ (Fin (k + 1))) :
    foldRadius x = √(1 - ‖headCoords x‖ ^ 2) := by
  rw [foldRadius, EuclideanSpace.real_norm_sq_eq]
  rfl

def foldCapVector (ε : ℝ) (w : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => w i) (ε * √(1 - ‖w‖ ^ 2)))

theorem headCoords_capVector (ε : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    headCoords (foldCapVector ε w) = w :=
  PiLp.ext fun i => by simp [headCoords, foldCapVector]

theorem capVector_last (ε : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    foldCapVector ε w (Fin.last k) = ε * √(1 - ‖w‖ ^ 2) := by
  simp [foldCapVector]

theorem norm_capVector {ε : ℝ} (hε : ε ^ 2 = 1) {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) :
    ‖foldCapVector ε w‖ = 1 := by
  have h : ‖foldCapVector ε w‖ ^ 2 = 1 := by
    rw [norm_sq_headCoords, headCoords_capVector, capVector_last, mul_pow, hε, one_mul,
      Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg w) hw))]
    ring
  exact (sq_eq_one_iff.1 h).resolve_right fun c => by
    linarith [norm_nonneg (foldCapVector ε w)]

theorem continuous_capVector (ε : ℝ) : Continuous (foldCapVector (k := k) ε) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    fun_prop
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact PiLp.continuous_apply 2 _ i

theorem capVector_headCoords {ε : ℝ} {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ = 1)
    (h : x (Fin.last k) = ε * |x (Fin.last k)|) : foldCapVector ε (headCoords x) = x := by
  have e : √(1 - ‖headCoords x‖ ^ 2) = |x (Fin.last k)| := by
    have c := norm_sq_headCoords x
    rw [hx] at c
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  refine PiLp.ext fun i => ?_
  induction i using Fin.lastCases with
  | last => rw [capVector_last, e, ← h]
  | cast i => simp [foldCapVector, headCoords]

def foldCapPoint (ε : ℝ) (hε : ε ^ 2 = 1) : C(Target k n, HandleSphere (k + 1) × Torus n) :=
  ⟨fun z => (⟨foldCapVector ε z.1.1,
      mem_sphere_zero_iff_norm.2 (norm_capVector hε (mem_closedBall_zero_iff.1 z.1.2))⟩, z.2),
    ((continuous_capVector ε).comp (continuous_subtype_val.comp continuous_fst)
      |>.subtype_mk _).prodMk continuous_snd⟩

def capProjection (k n : ℕ) : C(HandleSphere (k + 1) × Torus n, Target k n) :=
  ⟨fun x => (⟨headCoords x.1.1, mem_closedBall_zero_iff.2
      ((norm_headCoords_le _).trans (norm_coe_sphere x.1).le)⟩, x.2),
    ((continuous_headCoords.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
      _).prodMk continuous_snd⟩

def edgeInclusion (k n : ℕ) : C(HandleSphere k × Torus n, Target k n) :=
  ⟨fun a => edgeTarget k n (a, 0),
    (edgeTarget k n).continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem coe_edgeInclusion (a : HandleSphere k × Torus n) :
    ((edgeInclusion k n a).1 : EuclideanSpace ℝ (Fin k)) = a.1 := by
  change edgeRadius 0 • (a.1 : EuclideanSpace ℝ (Fin k)) = a.1
  simp [edgeRadius]

theorem hasHEP_edgeInclusion (k n : ℕ) : HasHEP (edgeInclusion k n) :=
  hasHEP_of_collar _ (edgeTarget k n) isOpenEmbedding_edgeTarget fun _ => rfl

theorem isGluing_sphere (k n : ℕ) :
    IsGluing (edgeInclusion k n) (edgeInclusion k n) (foldCapPoint (-1) (by norm_num))
      (foldCapPoint 1 (by norm_num)) := by
  have edge : ∀ (ε : ℝ) (hε : ε ^ 2 = 1) (a : HandleSphere k × Torus n),
      ((foldCapPoint ε hε (edgeInclusion k n a)).1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
        foldCapVector 0 (a.1 : EuclideanSpace ℝ (Fin k)) := by
    intro ε hε a
    change foldCapVector ε ((edgeInclusion k n a).1 : EuclideanSpace ℝ (Fin k)) = _
    rw [coe_edgeInclusion, foldCapVector, foldCapVector, norm_coe_sphere]
    simp
  refine ⟨ContinuousMap.ext fun a => Prod.ext (Subtype.ext ?_) rfl, fun x => ?_,
    fun Z _ u v huv => ?_⟩
  · exact (edge (-1) (by norm_num) a).trans (edge 1 (by norm_num) a).symm
  · have h1 : ‖(x.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := norm_coe_sphere x.1
    rcases le_total ((x.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) 0 with h | h
    · refine Or.inl ⟨capProjection k n x, Prod.ext (Subtype.ext ?_) rfl⟩
      exact capVector_headCoords h1 (by rw [abs_of_nonpos h]; ring)
    · refine Or.inr ⟨capProjection k n x, Prod.ext (Subtype.ext ?_) rfl⟩
      exact capVector_headCoords h1 (by rw [abs_of_nonneg h, one_mul])
  · let last : HandleSphere (k + 1) × Torus n → ℝ := fun x =>
      (x.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
    have lc : Continuous last := (PiLp.continuous_apply 2 _ (Fin.last k)).comp
      (continuous_subtype_val.comp continuous_fst)
    have agree : ∀ x, last x = 0 → u (capProjection k n x) = v (capProjection k n x) := by
      intro x hx
      have c : ‖headCoords (x.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
        have d := norm_sq_headCoords (x.1 : EuclideanSpace ℝ (Fin (k + 1)))
        rw [norm_coe_sphere, show (x.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0 from hx]
          at d
        exact (sq_eq_one_iff.1 (by linarith)).resolve_right fun e => by
          linarith [norm_nonneg (headCoords (x.1 : EuclideanSpace ℝ (Fin (k + 1))))]
      have e : edgeInclusion k n (⟨_, mem_sphere_zero_iff_norm.2 c⟩, x.2) =
          capProjection k n x := Prod.ext (Subtype.ext (coe_edgeInclusion _)) rfl
      rw [← e]
      exact DFunLike.congr_fun huv _
    let w : C(HandleSphere (k + 1) × Torus n, Z) :=
      ⟨fun x => if last x ≤ 0 then u (capProjection k n x) else v (capProjection k n x),
        continuous_if_le lc continuous_const (u.continuous.comp
          (capProjection k n).continuous).continuousOn (v.continuous.comp
          (capProjection k n).continuous).continuousOn agree⟩
    have proj : ∀ (ε : ℝ) (hε : ε ^ 2 = 1) (z : Target k n),
        capProjection k n (foldCapPoint ε hε z) = z := fun ε hε z =>
      Prod.ext (Subtype.ext (headCoords_capVector ε _)) rfl
    have height : ∀ (ε : ℝ) (hε : ε ^ 2 = 1) (z : Target k n),
        last (foldCapPoint ε hε z) = ε * √(1 - ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) :=
      fun ε hε z => capVector_last ε _
    refine ⟨w, ContinuousMap.ext fun z => ?_, ContinuousMap.ext fun z => ?_⟩
    · change (if last (foldCapPoint (-1) (by norm_num) z) ≤ 0 then _ else _) = u z
      have s := Real.sqrt_nonneg (1 - ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2)
      rw [ite_eq_left (by rw [height]; linarith), proj]
    · change (if last (foldCapPoint 1 (by norm_num) z) ≤ 0 then _ else _) = v z
      split_ifs with h
      · have c : last (foldCapPoint 1 (by norm_num) z) = 0 :=
          le_antisymm h (by rw [height, one_mul]; exact Real.sqrt_nonneg _)
        rw [agree _ c, proj]
      · rw [proj]

def radialSine (k : ℕ) : C(Disc k, Disc k) :=
  ⟨fun w => ⟨(Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖)) •
      (w : EuclideanSpace ℝ (Fin k)), mem_closedBall_zero_iff.2 (by
      rcases eq_or_ne (w : EuclideanSpace ℝ (Fin k)) 0 with h | h
      · rw [h, smul_zero, norm_zero]
        exact zero_le_one
      have h' : Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖ ≠ 0 :=
        mul_ne_zero (by positivity) (norm_ne_zero_iff.2 h)
      have e : Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖) *
          ‖(w : EuclideanSpace ℝ (Fin k))‖ =
            Real.sin (Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖) := by
        have hn : ‖(w : EuclideanSpace ℝ (Fin k))‖ ≠ 0 := norm_ne_zero_iff.2 h
        rw [Real.sinc_of_ne_zero h']
        field_simp
      rw [norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg
        (w : EuclideanSpace ℝ (Fin k))), ← abs_mul, abs_norm, e]
      exact Real.abs_sin_le_one _)⟩,
    (((continuous_const.mul (Real.continuous_sinc.comp (continuous_const.mul
      continuous_subtype_val.norm))).smul continuous_subtype_val)).subtype_mk _⟩

theorem coe_radialSine (w : Disc k) (i : Fin k) :
    (radialSine k w : EuclideanSpace ℝ (Fin k)) i =
      Real.sin (Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖) /
        ‖(w : EuclideanSpace ℝ (Fin k))‖ * (w : EuclideanSpace ℝ (Fin k)) i := by
  change Real.pi / 2 * Real.sinc (Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖) *
    (w : EuclideanSpace ℝ (Fin k)) i = _
  rcases eq_or_ne (w : EuclideanSpace ℝ (Fin k)) 0 with h | h
  · simp [h]
  have hn : ‖(w : EuclideanSpace ℝ (Fin k))‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [Real.sinc_of_ne_zero (mul_ne_zero (by positivity) hn)]
  field_simp

theorem norm_radialSine (w : Disc k) :
    ‖(radialSine k w : EuclideanSpace ℝ (Fin k))‖ =
      Real.sin (Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖) := by
  have h1 : ‖(w : EuclideanSpace ℝ (Fin k))‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have s : 0 ≤ Real.sin (Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos, norm_nonneg (w : EuclideanSpace ℝ (Fin k))])
  have e : (radialSine k w : EuclideanSpace ℝ (Fin k)) =
      (Real.sin (Real.pi / 2 * ‖(w : EuclideanSpace ℝ (Fin k))‖) /
        ‖(w : EuclideanSpace ℝ (Fin k))‖) • (w : EuclideanSpace ℝ (Fin k)) :=
    PiLp.ext fun i => coe_radialSine w i
  rcases eq_or_ne (w : EuclideanSpace ℝ (Fin k)) 0 with h | h
  · rw [e, h]
    simp
  rw [e, norm_smul, Real.norm_of_nonneg (div_nonneg s (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

theorem radialSine_homotopic (k : ℕ) : (radialSine k).Homotopic (ContinuousMap.id (Disc k)) := by
  refine ⟨{ toFun := fun p => ⟨(1 - (p.1 : ℝ)) • (radialSine k p.2 : EuclideanSpace ℝ (Fin k)) +
      (p.1 : ℝ) • (p.2 : EuclideanSpace ℝ (Fin k)),
      convex_closedBall _ _ (radialSine k p.2).2 p.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1
        (sub_add_cancel _ _)⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun w => Subtype.ext (by simp)
            map_one_left := fun w => Subtype.ext (by simp) }⟩

theorem exists_eq_of_norm_one (y : StructureRep k n) {x x' : y.manifold} (h : y.map x = y.map x')
    (hx : ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1) : x = x' := by
  have half : (1 / 2 : ℝ) < ‖discVec y x‖ := by
    change 1 / 2 < ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖
    rw [hx]
    norm_num
  obtain ⟨c, hc⟩ := exists_collar_eq y (q := x) half
  obtain ⟨c', hc'⟩ := exists_collar_eq y (q := x') (by
    rw [← h]
    exact half)
  have q : (collarPoint c'.1 : Target k n) = collarPoint c.1 := by
    rw [← y.collar.map_toFun, ← y.collar.map_toFun, hc, hc', h]
  exact (hc'.symm.trans ((collar_eq_of_collarPoint_eq y q).trans hc)).symm

theorem foldDisc_coe (z : Disc (k + 1)) :
    ((foldDisc k z).1 : EuclideanSpace ℝ (Fin (k + 2))) = WithLp.toLp 2 (foldCoordinates z.1) :=
  rfl

theorem foldDisc_surjective (k : ℕ) : Surjective (foldDisc k) := by
  intro s
  set x : EuclideanSpace ℝ (Fin (k + 2)) := s.1 with hx
  set w : EuclideanSpace ℝ (Fin k) := headCoords (headCoords x) with hw
  set a := x (Fin.last k).castSucc with ha
  set b := x (Fin.last (k + 1)) with hb
  have total : ‖w‖ ^ 2 + a ^ 2 + b ^ 2 = 1 := by
    have h1 := norm_sq_headCoords x
    have h2 := norm_sq_headCoords (headCoords x)
    rw [show ‖x‖ = 1 from norm_coe_sphere s, one_pow] at h1
    have h3 : headCoords x (Fin.last k) = a := rfl
    rw [h1, h2, h3]
  have hw1 : ‖w‖ ≤ 1 := by
    nlinarith [sq_nonneg a, sq_nonneg b, norm_nonneg w]
  set r : ℝ := √(1 - ‖w‖ ^ 2) with hr
  have r2 : r ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hr, Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg w) hw1))]
    linarith
  set c : ℂ := ⟨-a, -b⟩ with hc
  have cn : ‖c‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg c) (Real.sqrt_nonneg _), r2, Complex.sq_norm,
      Complex.normSq_apply]
    change -a * -a + -b * -b = a ^ 2 + b ^ 2
    ring
  set θ := Complex.arg c with hθ
  set t : ℝ := r * θ / Real.pi with ht
  have tr : t ^ 2 ≤ r ^ 2 := by
    have h1 : |θ| ≤ Real.pi := Complex.abs_arg_le_pi c
    have h2 : |t| ≤ r := by
      rw [ht, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _ : 0 ≤ r),
        abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
      exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    exact sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  set z : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => w i) t) with hz
  have zw : headCoords z = w := PiLp.ext fun i => by simp [hz, headCoords]
  have zt : z (Fin.last k) = t := by simp [hz]
  have zn : ‖z‖ ≤ 1 := by
    have h := norm_sq_headCoords z
    rw [zw, zt] at h
    have : ‖z‖ ^ 2 ≤ 1 := by
      rw [h]
      linarith [sq_nonneg a, sq_nonneg b]
    nlinarith [norm_nonneg z]
  have zr : foldRadius z = r := by rw [foldRadius_eq, zw]
  have angle : r * Real.cos (Real.pi * (t / r)) = -a ∧
      r * Real.sin (Real.pi * (t / r)) = -b := by
    rcases eq_or_ne r 0 with h | h
    · have h0 : a ^ 2 + b ^ 2 = 0 := by rw [← r2, h]; ring
      have a0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have b0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      simp [h, a0, b0]
    have e : Real.pi * (t / r) = θ := by
      rw [ht]
      field_simp
    rw [e, ← cn, hθ]
    exact ⟨Complex.norm_mul_cos_arg c, Complex.norm_mul_sin_arg c⟩
  refine ⟨⟨z, mem_closedBall_zero_iff.2 zn⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
  rw [foldDisc_coe]
  change foldCoordinates z i = x i
  induction i using Fin.lastCases with
  | last =>
    simp only [foldCoordinates, Fin.snoc_last]
    rw [zr, zt, angle.2, neg_neg]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [foldCoordinates, Fin.snoc_castSucc, Fin.snoc_last]
      rw [zr, zt, angle.1, neg_neg]
    | cast i =>
      simp only [foldCoordinates, Fin.snoc_castSucc]
      simp [hz, hw, headCoords]

theorem foldDisc_sphere (z : Disc (k + 1))
    (hz : ‖(z : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) (i : Fin (k + 2)) :
    foldCoordinates z.1 i = foldCapVector 0 (foldCapVector 1
      (headCoords (z : EuclideanSpace ℝ (Fin (k + 1))))) i := by
  have r : foldRadius z.1 = |z.1 (Fin.last k)| := by
    have c := norm_sq_headCoords z.1
    rw [hz] at c
    rw [foldRadius_eq, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  have angle : foldRadius z.1 * Real.cos (Real.pi * (z.1 (Fin.last k) / foldRadius z.1)) =
      -foldRadius z.1 ∧
        foldRadius z.1 * Real.sin (Real.pi * (z.1 (Fin.last k) / foldRadius z.1)) = 0 := by
    rcases eq_or_ne (foldRadius z.1) 0 with h | h
    · simp [h]
    have h0 : z.1 (Fin.last k) ≠ 0 := fun c => h (by rw [r, c, abs_zero])
    rcases lt_or_gt_of_ne h0 with s | s
    · have e : z.1 (Fin.last k) / foldRadius z.1 = -1 := by
        rw [r, abs_of_neg s, div_neg, div_self h0]
      rw [e, mul_neg_one, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
      simp
    · have e : z.1 (Fin.last k) / foldRadius z.1 = 1 := by
        rw [r, abs_of_pos s, div_self h0]
      rw [e, mul_one, Real.cos_pi, Real.sin_pi]
      simp
  have n1 : ‖foldCapVector 1 (headCoords z.1)‖ = 1 :=
    norm_capVector (one_pow 2) ((norm_headCoords_le _).trans hz.le)
  have top : √(1 - ‖headCoords z.1‖ ^ 2) = foldRadius z.1 := (foldRadius_eq _).symm
  induction i using Fin.lastCases with
  | last =>
    simp only [foldCoordinates, Fin.snoc_last]
    rw [angle.2, capVector_last, zero_mul, neg_zero]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      simp only [foldCoordinates, Fin.snoc_castSucc, Fin.snoc_last]
      rw [angle.1, neg_neg, ← top]
      simp [foldCapVector]
    | cast i =>
      simp only [foldCoordinates, Fin.snoc_castSucc]
      simp [foldCapVector, headCoords]

theorem foldDisc_eq_iff {z z' : Disc (k + 1)} (h : foldDisc k z = foldDisc k z') :
    z = z' ∨ ‖(z : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ∧
      ‖(z' : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ∧
        headCoords (z : EuclideanSpace ℝ (Fin (k + 1))) =
          headCoords (z' : EuclideanSpace ℝ (Fin (k + 1))) := by
  have e : foldCoordinates z.1 = foldCoordinates z'.1 :=
    congrArg (fun v : SphereModel k => WithLp.ofLp (v.1 : EuclideanSpace ℝ (Fin (k + 2)))) h
  have ew : headCoords z.1 = headCoords z'.1 := PiLp.ext fun i => by
    have := congrFun e i.castSucc.castSucc
    simpa only [foldCoordinates, Fin.snoc_castSucc, headCoords, PiLp.toLp_apply] using this
  have er : foldRadius z.1 = foldRadius z'.1 := by rw [foldRadius_eq, foldRadius_eq, ew]
  have ec := congrFun e (Fin.last k).castSucc
  have es := congrFun e (Fin.last (k + 1))
  simp only [foldCoordinates, Fin.snoc_castSucc, Fin.snoc_last, neg_inj] at ec es
  rw [← er] at ec es
  have bound : ∀ u : Disc (k + 1), |u.1 (Fin.last k)| ≤ foldRadius u.1 := by
    intro u
    have c := norm_sq_headCoords u.1
    have d : ‖u.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 u.2)
    rw [foldRadius_eq, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have onSphere : ∀ u : Disc (k + 1), |u.1 (Fin.last k)| = foldRadius u.1 → ‖u.1‖ = 1 := by
    intro u hu
    have c := norm_sq_headCoords u.1
    have d : ‖headCoords u.1‖ ≤ 1 :=
      (norm_headCoords_le _).trans (mem_closedBall_zero_iff.1 u.2)
    rw [← sq_abs (u.1 (Fin.last k)), hu, foldRadius_eq,
      Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) d))] at c
    exact (sq_eq_one_iff.1 (by linarith)).resolve_right fun f => by
      linarith [norm_nonneg u.1]
  have same : z.1 (Fin.last k) = z'.1 (Fin.last k) → z = z' := by
    intro t
    refine Subtype.ext (PiLp.ext fun i => ?_)
    induction i using Fin.lastCases with
    | last => exact t
    | cast i => exact congrArg (fun v : EuclideanSpace ℝ (Fin k) => v i) ew
  have b := bound z
  have b' := bound z'
  rw [← er] at b'
  rcases eq_or_ne (foldRadius z.1) 0 with h0 | h0
  · rw [h0] at b b'
    exact Or.inl (same ((abs_nonpos_iff.1 b).trans (abs_nonpos_iff.1 b').symm))
  have rp : 0 < foldRadius z.1 := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
  set s := z.1 (Fin.last k) / foldRadius z.1 with hs
  set s' := z'.1 (Fin.last k) / foldRadius z.1 with hs'
  have sb : |s| ≤ 1 := by
    rw [hs, abs_div, abs_of_pos rp, div_le_one rp]
    exact b
  have sb' : |s'| ≤ 1 := by
    rw [hs', abs_div, abs_of_pos rp, div_le_one rp]
    exact b'
  have ang : ((Real.pi * s : ℝ) : Real.Angle) = ((Real.pi * s' : ℝ) : Real.Angle) :=
    Real.Angle.cos_sin_inj (by simpa only [Real.Angle.cos_coe] using mul_left_cancel₀ h0 ec)
      (by simpa only [Real.Angle.sin_coe] using mul_left_cancel₀ h0 es)
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ang
  have d : s - s' = 2 * m := by
    have : Real.pi * (s - s') = Real.pi * (2 * m) := by
      rw [mul_sub, hm]
      ring
    exact mul_left_cancel₀ Real.pi_ne_zero this
  have l := abs_le.1 sb
  have l' := abs_le.1 sb'
  have mb : -1 ≤ m ∧ m ≤ 1 := by
    constructor
    · have : (-1 : ℝ) ≤ m := by linarith [l.1, l'.2]
      exact_mod_cast this
    · have : (m : ℝ) ≤ 1 := by linarith [l.2, l'.1]
      exact_mod_cast this
  have back : ∀ u : ℝ, u / foldRadius z.1 * foldRadius z.1 = u := fun u => div_mul_cancel₀ u h0
  obtain ⟨m1, m2⟩ := mb
  have cases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  rcases cases with c | c | c
  · subst c
    push_cast at d
    have e1 : s = -1 := by linarith [l.1, l'.2]
    have e2 : s' = 1 := by linarith [l.1, l'.2]
    have t1 : z.1 (Fin.last k) = -foldRadius z.1 := by
      rw [← back (z.1 (Fin.last k)), ← hs, e1, neg_one_mul]
    have t2 : z'.1 (Fin.last k) = foldRadius z.1 := by
      rw [← back (z'.1 (Fin.last k)), ← hs', e2, one_mul]
    refine Or.inr ⟨onSphere z (by rw [t1, abs_neg, abs_of_pos rp]),
      onSphere z' (by rw [t2, abs_of_pos rp, er]), ew⟩
  · subst c
    push_cast at d
    refine Or.inl (same ?_)
    rw [← back (z.1 (Fin.last k)), ← back (z'.1 (Fin.last k)), ← hs, ← hs',
      show s = s' by linarith]
  · subst c
    push_cast at d
    have e1 : s = 1 := by linarith [l.2, l'.1]
    have e2 : s' = -1 := by linarith [l.2, l'.1]
    have t1 : z.1 (Fin.last k) = foldRadius z.1 := by
      rw [← back (z.1 (Fin.last k)), ← hs, e1, one_mul]
    have t2 : z'.1 (Fin.last k) = -foldRadius z.1 := by
      rw [← back (z'.1 (Fin.last k)), ← hs', e2, neg_one_mul]
    refine Or.inr ⟨onSphere z (by rw [t1, abs_of_pos rp]),
      onSphere z' (by rw [t2, abs_neg, abs_of_pos rp, er]), ew⟩

theorem isGluing_fold (k n : ℕ) :
    IsGluing (edgeInclusion (k + 1) n) (capProjection k n) (foldTarget k n)
      (((foldTarget k n).comp (edgeInclusion (k + 1) n)).comp (foldCapPoint 1 (by norm_num))) := by
  have fiber : ∀ x x' : HandleSphere (k + 1) × Torus n, capProjection k n x = capProjection k n x' →
      foldTarget k n (edgeInclusion (k + 1) n x) =
        foldTarget k n (edgeInclusion (k + 1) n x') := by
    intro x x' h
    have h1 : headCoords (x.1 : EuclideanSpace ℝ (Fin (k + 1))) =
        headCoords (x'.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
      congrArg (fun z : Target k n => (z.1 : EuclideanSpace ℝ (Fin k))) h
    have onS : ∀ u : HandleSphere (k + 1) × Torus n,
        ‖((edgeInclusion (k + 1) n u).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := fun u => by
      rw [coe_edgeInclusion, norm_coe_sphere]
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_))
      (congrArg (fun z : Target k n => z.2) h)
    change foldCoordinates (edgeInclusion (k + 1) n x).1.1 i =
      foldCoordinates (edgeInclusion (k + 1) n x').1.1 i
    rw [foldDisc_sphere _ (onS x), foldDisc_sphere _ (onS x'), coe_edgeInclusion,
      coe_edgeInclusion, h1]
  have cap : ∀ x, capProjection k n (foldCapPoint 1 (by norm_num) (capProjection k n x)) =
      capProjection k n x := fun x => Prod.ext (Subtype.ext (headCoords_capVector 1 _)) rfl
  have qs : Surjective (foldTarget k n) := fun z => by
    obtain ⟨d, hd⟩ := foldDisc_surjective k z.1
    exact ⟨(d, z.2), Prod.ext hd rfl⟩
  have hq : IsQuotientMap (foldTarget k n) :=
    (foldTarget k n).continuous.isClosedMap.isQuotientMap (foldTarget k n).continuous qs
  refine ⟨ContinuousMap.ext fun x => (fiber _ _ (cap x)).symm, fun z => Or.inl (qs z),
    fun Z _ u v huv => ?_⟩
  have uv : ∀ x, u (edgeInclusion (k + 1) n x) = v (capProjection k n x) :=
    DFunLike.congr_fun huv
  have fac : FactorsThrough u (foldTarget k n) := by
    intro a b h
    have hd : foldDisc k a.1 = foldDisc k b.1 := congrArg Prod.fst h
    have ht : a.2 = b.2 := by
      have s := congrArg Prod.snd h
      exact s
    rcases foldDisc_eq_iff hd with e | ⟨na, nb, e⟩
    · rw [Prod.ext e ht]
    have pa : edgeInclusion (k + 1) n (⟨_, mem_sphere_zero_iff_norm.2 na⟩, a.2) = a :=
      Prod.ext (Subtype.ext (coe_edgeInclusion _)) rfl
    have pb : edgeInclusion (k + 1) n (⟨_, mem_sphere_zero_iff_norm.2 nb⟩, b.2) = b :=
      Prod.ext (Subtype.ext (coe_edgeInclusion _)) rfl
    rw [← pa, ← pb, uv, uv]
    exact congrArg v (Prod.ext (Subtype.ext e) ht)
  refine ⟨hq.lift u fac, hq.lift_comp u fac, ContinuousMap.ext fun w => ?_⟩
  set x := foldCapPoint 1 (by norm_num) w with hx
  have px : capProjection k n x = w := Prod.ext (Subtype.ext (headCoords_capVector 1 _)) rfl
  change hq.lift u fac (foldTarget k n (edgeInclusion (k + 1) n x)) = v w
  exact (DFunLike.congr_fun (hq.lift_comp u fac) _).trans ((uv x).trans (congrArg v px))

theorem hasHEP_boundary {m : ℕ} (hm : m = k + n)
    (V : CompactManifold.{0} (manifoldModel (k + 1 + n))) {A : Type} [TopologicalSpace A]
    [CompactSpace A] (β : A ≃ₜ (manifoldModel (k + 1 + n)).boundary V) (i : C(A, V))
    (hi : ∀ a, i a = (β a).1) : HasHEP i := by
  obtain ⟨⟨C⟩, -⟩ := LefschetzDuality.IsCollaredManifold.exists_collar
    (isCollaredManifold_boundary_of_eq (by omega : k + 1 + n = m + 1) V)
  let τ : ℝ≥0 ≃ₜ Iio (1 : I) :=
    { toFun := fun s => ⟨⟨(s : ℝ) / (1 + s), by positivity,
          (div_le_one (by positivity)).2 (by linarith)⟩, by
        change (s : ℝ) / (1 + s) < 1
        rw [div_lt_one (by positivity)]
        linarith⟩
      invFun := fun t => ⟨(t.1 : ℝ) / (1 - t.1),
        div_nonneg t.1.2.1 (sub_nonneg.2 t.1.2.2)⟩
      left_inv := fun s => NNReal.eq (by
        change (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s
        have : (1 : ℝ) + s ≠ 0 := by positivity
        field_simp
        ring)
      right_inv := fun t => Subtype.ext (Subtype.ext (by
        change (t.1 : ℝ) / (1 - t.1) / (1 + t.1 / (1 - t.1)) = t.1
        have : (1 : ℝ) - t.1 ≠ 0 := (sub_pos.2 (show (t.1 : ℝ) < 1 from t.2)).ne'
        field_simp
        ring))
      continuous_toFun := by
        refine ((NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
          fun s => (add_pos_of_pos_of_nonneg one_pos s.2).ne').subtype_mk _).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.div
          (continuous_subtype_val.comp continuous_subtype_val)
          (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))
          fun t => (sub_pos.2 (show (t.1 : ℝ) < 1 from t.2)).ne') _ }
  have τo : IsOpenEmbedding fun s => (τ s).1 :=
    (isOpen_Iio.isOpenEmbedding_subtypeVal).comp τ.isOpenEmbedding
  set W := fun z : A × ℝ≥0 => (β z.1, (τ z.2).1) with hW
  have Wo : IsOpenEmbedding W := β.isOpenEmbedding.prodMap τo
  have κo : IsOpenEmbedding (C.map ∘ W) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (C.closedEmbedding.continuous.comp Wo.continuous)
      (C.closedEmbedding.injective.comp Wo.injective) fun U hU => ?_
    obtain ⟨T, hT, eT⟩ := C.closedEmbedding.isInducing.isOpen_iff.1 (Wo.isOpenMap U hU)
    have e : (C.map ∘ W) '' U = T ∩ C.map '' {p | (p.2 : ℝ) < 1} := by
      rw [image_comp]
      refine Subset.antisymm (subset_inter ?_ (image_mono ?_)) ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact eT.symm.subset hp
      · rintro _ ⟨z, -, rfl⟩
        exact (τ z.2).2
      · rintro _ ⟨hx, p, -, rfl⟩
        exact ⟨p, eT.subset hx, rfl⟩
    rw [e]
    exact hT.inter C.open_initial
  refine hasHEP_of_collar i (C.map ∘ W) κo fun a => ?_
  have z : (τ 0).1 = 0 := Subtype.ext (by
    change ((0 : ℝ≥0) : ℝ) / (1 + (0 : ℝ≥0)) = 0
    simp)
  change C.map (β a, (τ 0).1) = i a
  rw [z, C.zero, hi]

theorem exists_homotopyEquiv_sphereTorus_of_fold {k n : ℕ} {y : StructureRep k n}
    {c : Cobordism y y} (m : c.Marking)
    (V' : CompactManifold.{0} (manifoldModel (k + 1 + n)))
    (R : C(V', Target (k + 1) n))
    (hR : ∃ e : ContinuousMap.HomotopyEquiv V' (Target (k + 1) n), ⇑e.toFun = R)
    (β : c.boundarySet ≃ₜ (manifoldModel (k + 1 + n)).boundary V')
    (hβ : ∀ p, R (β p).1 = c.data.2.map p.1)
    (Q : Type) [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] (q : C(V', Q))
    (hq : Surjective q)
    (hqq : ∀ a b, q a = q b ↔
      a = b ∨ ∃ p p' : c.boundarySet, a = (β p).1 ∧ b = (β p').1 ∧ Cobordism.FoldRel m p.1 p'.1) :
    ∃ e : ContinuousMap.HomotopyEquiv Q (SphereModel k × Torus n),
      ∀ a, e.toFun (q a) = foldTarget k n (R a) := by
  have : CompactSpace c.boundarySet :=
    isCompact_iff_compactSpace.1 c.isClosed_boundarySet.isCompact
  obtain ⟨eR, heR⟩ := hR
  obtain ⟨κ, κo, κv⟩ := exists_edgeSource y
  let i₁ : C(HandleSphere k × Torus n, y.manifold) := ⟨fun a => κ (a, 0),
    κo.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have yi : ∀ a, y.map (i₁ a) = edgeInclusion k n a := fun a => κv _
  have hi₁ : HasHEP i₁ := hasHEP_of_collar i₁ κ κo fun _ => rfl
  let low : C(y.manifold, c.boundarySet) := ⟨fun x => ⟨m.lower x, m.lower_mem x⟩,
    m.isSmoothEmbedding_lower.isEmbedding.continuous.subtype_mk _⟩
  let up : C(y.manifold, c.boundarySet) := ⟨fun x => ⟨m.upper x, m.upper_mem x⟩,
    m.isSmoothEmbedding_upper.isEmbedding.continuous.subtype_mk _⟩
  have one : ∀ a, ‖((y.map (i₁ a)).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := fun a => by
    rw [yi, coe_edgeInclusion, norm_coe_sphere]
  have surj : ∀ p : c.boundarySet, (∃ x, low x = p) ∨ ∃ x, up x = p := by
    rintro ⟨p, hp⟩
    rw [m.boundarySet_eq] at hp
    rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  have hA : IsGluing i₁ i₁ low up := by
    refine ⟨ContinuousMap.ext fun a => Subtype.ext
      ((m.lower_eq_upper_iff _ _).2 ⟨rfl, one a⟩), surj, fun Z _ u v huv => ?_⟩
    let φ : C(y.manifold ⊕ y.manifold, c.boundarySet) :=
      ⟨Sum.elim low up, low.continuous.sumElim up.continuous⟩
    have φs : Surjective φ := fun p => by
      rcases surj p with ⟨x, hx⟩ | ⟨x, hx⟩
      exacts [⟨Sum.inl x, hx⟩, ⟨Sum.inr x, hx⟩]
    have φq : IsQuotientMap φ := φ.continuous.isClosedMap.isQuotientMap φ.continuous φs
    let uv : C(y.manifold ⊕ y.manifold, Z) :=
      ⟨Sum.elim u v, u.continuous.sumElim v.continuous⟩
    have cross : ∀ x x', low x = up x' → u x = v x' := by
      intro x x' h
      obtain ⟨rfl, h1⟩ := (m.lower_eq_upper_iff _ _).1 (congrArg Subtype.val h)
      have e : edgeInclusion k n (⟨_, mem_sphere_zero_iff_norm.2 h1⟩, (y.map x).2) = y.map x :=
        Prod.ext (Subtype.ext (coe_edgeInclusion _)) rfl
      have ex : i₁ (⟨_, mem_sphere_zero_iff_norm.2 h1⟩, (y.map x).2) = x :=
        (exists_eq_of_norm_one y ((yi _).trans e).symm h1).symm
      rw [← ex]
      exact DFunLike.congr_fun huv _
    have fac : FactorsThrough uv φ := by
      rintro (x | x) (x' | x') h
      · exact congrArg u (m.isSmoothEmbedding_lower.isEmbedding.injective
          (congrArg Subtype.val h))
      · exact cross x x' h
      · exact (cross x' x h.symm).symm
      · exact congrArg v (m.isSmoothEmbedding_upper.isEmbedding.injective
          (congrArg Subtype.val h))
    have l := φq.lift_comp uv fac
    exact ⟨φq.lift uv fac,
      ContinuousMap.ext fun x => DFunLike.congr_fun l (Sum.inl x),
      ContinuousMap.ext fun x => DFunLike.congr_fun l (Sum.inr x)⟩
  obtain ⟨E, hE⟩ := y.isHomotopyEquiv
  set gmap : C(y.manifold, Target k n) :=
    ((radialSine k).prodMap (ContinuousMap.id (Torus n))).comp y.map with hgmap
  have near : gmap.Homotopic E.toFun := by
    have h := ((radialSine_homotopic k).prodMap
      (ContinuousMap.Homotopic.refl (ContinuousMap.id (Torus n)))).comp
        (ContinuousMap.Homotopic.refl y.map)
    rw [hE]
    exact h
  let g : ContinuousMap.HomotopyEquiv y.manifold (Target k n) :=
    ⟨gmap, E.invFun, ((ContinuousMap.Homotopic.refl _).comp near).trans E.left_inv,
      (near.comp (ContinuousMap.Homotopic.refl _)).trans E.right_inv⟩
  have gi : ∀ a, g (i₁ a) = edgeInclusion k n a := fun a => by
    change (radialSine k (y.map (i₁ a)).1, (y.map (i₁ a)).2) = _
    rw [yi]
    refine Prod.ext (Subtype.ext (PiLp.ext fun j => ?_)) rfl
    change (radialSine k (edgeInclusion k n a).1 : EuclideanSpace ℝ (Fin k)) j =
      ((edgeInclusion k n a).1 : EuclideanSpace ℝ (Fin k)) j
    rw [coe_radialSine, coe_edgeInclusion, norm_coe_sphere, mul_one, Real.sin_pi_div_two,
      div_one, one_mul]
  have hB := isGluing_sphere k n
  obtain ⟨f, flow, fup⟩ := hA.desc _ ((foldCapPoint (-1) (by norm_num)).comp g.toFun)
    ((foldCapPoint 1 (by norm_num)).comp g.toFun) (ContinuousMap.ext fun a => by
      change foldCapPoint (-1) (by norm_num) (g (i₁ a)) = foldCapPoint 1 (by norm_num) (g (i₁ a))
      rw [gi]
      exact DFunLike.congr_fun hB.comm a)
  obtain ⟨h, hh⟩ := exists_homotopyEquiv_of_isGluing hA hB hi₁ (hasHEP_edgeInclusion k n)
    (ContinuousMap.HomotopyEquiv.refl _) g g gi gi f (DFunLike.congr_fun flow)
    (DFunLike.congr_fun fup)
  have hlow : ∀ x, h (low x) = foldCapPoint (-1) (by norm_num) (g x) := fun x => by
    rw [hh]
    exact DFunLike.congr_fun flow x
  have hup : ∀ x, h (up x) = foldCapPoint 1 (by norm_num) (g x) := fun x => by
    rw [hh]
    exact DFunLike.congr_fun fup x
  obtain ⟨p, plow, pup⟩ := hA.desc _ (ContinuousMap.id y.manifold)
    (ContinuousMap.id y.manifold) rfl
  let i : C(c.boundarySet, V') := ⟨fun a => (β a).1, continuous_subtype_val.comp β.continuous⟩
  have hQ : IsGluing i p q ((q.comp i).comp low) := by
    have plowx : ∀ x, p (low x) = x := DFunLike.congr_fun plow
    have pupx : ∀ x, p (up x) = x := DFunLike.congr_fun pup
    have same : ∀ x, q (i (up x)) = q (i (low x)) := fun x =>
      (hqq _ _).2 (Or.inr ⟨up x, low x, rfl, rfl, Or.inr ⟨x, Or.inr ⟨rfl, rfl⟩⟩⟩)
    refine ⟨ContinuousMap.ext fun a => ?_, fun z => Or.inl (hq z), fun Z _ u v huv => ?_⟩
    · change q (i a) = q (i (low (p a)))
      rcases surj a with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · rw [plowx]
      · rw [pupx]
        exact same x
    have uv : ∀ a, u (i a) = v (p a) := DFunLike.congr_fun huv
    have qq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hq
    have fac : FactorsThrough u q := by
      intro a b hab
      rcases (hqq a b).1 hab with rfl | ⟨s, t, rfl, rfl, hst⟩
      · rfl
      rcases hst with e | ⟨x, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
      · rw [Subtype.ext e]
      · rw [show s = low x from Subtype.ext e1, show t = up x from Subtype.ext e2]
        exact (uv _).trans ((congrArg v ((plowx x).trans (pupx x).symm)).trans (uv _).symm)
      · rw [show s = up x from Subtype.ext e1, show t = low x from Subtype.ext e2]
        exact (uv _).trans ((congrArg v ((pupx x).trans (plowx x).symm)).trans (uv _).symm)
    have l := qq.lift_comp u fac
    refine ⟨qq.lift u fac, l, ContinuousMap.ext fun x => ?_⟩
    exact (DFunLike.congr_fun l (i (low x))).trans ((uv _).trans (congrArg v (plowx x)))
  have hS := isGluing_fold k n
  have hRh : ∀ a, eR (i a) = edgeInclusion (k + 1) n (h a) := by
    intro a
    have value : eR (i a) = c.data.2.map a.1 := by
      change eR.toFun (β a).1 = _
      rw [heR]
      exact hβ a
    have coe : ∀ z : HandleSphere (k + 1) × Torus n,
        ((edgeInclusion (k + 1) n z).1 : EuclideanSpace ℝ (Fin (k + 1))) = z.1 :=
      coe_edgeInclusion
    have radial : ∀ (x : y.manifold) (ε : ℝ) (j : Fin (k + 1)),
        foldCapVector ε (g x).1.1 j = WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
          (fun l => Real.sin (Real.pi / 2 * ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖) /
            ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ *
              ((y.map x).1 : EuclideanSpace ℝ (Fin k)) l)
          (ε * Real.cos (Real.pi / 2 * ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖))) j := by
      intro x ε j
      have h1 : ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (y.map x).1.2
      have root : √(1 - ‖((g x).1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) =
          Real.cos (Real.pi / 2 * ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖) := by
        change √(1 - ‖(radialSine k (y.map x).1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) = _
        rw [norm_radialSine, ← Real.cos_sq', Real.sqrt_sq]
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
        · nlinarith [Real.pi_pos, norm_nonneg ((y.map x).1 : EuclideanSpace ℝ (Fin k))]
        · nlinarith [Real.pi_pos]
      simp only [foldCapVector, PiLp.toLp_apply]
      rw [root]
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]
      | cast l =>
        simp only [Fin.snoc_castSucc]
        exact coe_radialSine (y.map x).1 l
    rw [value]
    rcases surj a with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [hlow]
      refine Prod.ext (Subtype.ext ?_) (m.map_lower x).2
      rw [coe]
      change ((c.data.2.map (m.lower x)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        foldCapVector (-1) (g x).1.1
      rw [(m.map_lower x).1]
      refine PiLp.ext fun j => ?_
      rw [radial, reflectedHemisphere, neg_one_mul]
    · rw [hup]
      refine Prod.ext (Subtype.ext ?_) (m.map_upper x).2
      rw [coe]
      change ((c.data.2.map (m.upper x)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
        foldCapVector 1 (g x).1.1
      rw [(m.map_upper x).1]
      refine PiLp.ext fun j => ?_
      rw [radial, hemisphere, one_mul]
  have hgh : ∀ a, g (p a) = capProjection k n (h a) := by
    intro a
    have proj : ∀ (ε : ℝ) (hε : ε ^ 2 = 1) (z : Target k n),
        capProjection k n (foldCapPoint ε hε z) = z := fun ε hε z =>
      Prod.ext (Subtype.ext (headCoords_capVector ε _)) rfl
    rcases surj a with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [show p (low x) = x from DFunLike.congr_fun plow x, hlow, proj]
    · rw [show p (up x) = x from DFunLike.congr_fun pup x, hup, proj]
  obtain ⟨F, Fq, Fm⟩ := hQ.desc _ ((foldTarget k n).comp eR.toFun)
    ((((foldTarget k n).comp (edgeInclusion (k + 1) n)).comp (foldCapPoint 1 (by norm_num))).comp
      g.toFun) (ContinuousMap.ext fun a => by
      change foldTarget k n (eR (i a)) = _
      rw [hRh]
      refine (DFunLike.congr_fun hS.comm (h a)).trans ?_
      change _ = foldTarget k n (edgeInclusion (k + 1) n (foldCapPoint 1 (by norm_num) (g (p a))))
      rw [hgh]
      rfl)
  obtain ⟨e, he⟩ := exists_homotopyEquiv_of_isGluing hQ hS
    (hasHEP_boundary (m := k + n) rfl V' β i fun _ => rfl) (hasHEP_edgeInclusion (k + 1) n) h eR g
    hRh hgh F (DFunLike.congr_fun Fq) (DFunLike.congr_fun Fm)
  refine ⟨e, fun a => ?_⟩
  rw [he, ← heR]
  exact DFunLike.congr_fun Fq a

end Novikov.WallSurgery.Tori
