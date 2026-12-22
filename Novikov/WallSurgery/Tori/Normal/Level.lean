module

public import Novikov.WallSurgery.Tori.Normal.Ambient
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.SmoothApprox
public import OAI.Analysis.Sard.CriticalValues

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {K k n : ℕ}

theorem surjective_fderiv_of_comp {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : V → W} {ι : U → V} {g : U → W} {u : U} {p : V} (h₀ : ι u = p)
    (hF : DifferentiableAt ℝ F p) (hι : DifferentiableAt ℝ ι u)
    (hg : Surjective (fderiv ℝ g u)) (he : F ∘ ι =ᶠ[𝓝 u] g) : Surjective (fderiv ℝ F p) := by
  subst h₀
  intro c
  obtain ⟨v, hv⟩ := hg c
  refine ⟨fderiv ℝ ι u v, ?_⟩
  rw [← hv, ← he.fderiv_eq, fderiv_comp u hF hι]
  rfl

theorem eq_hemiBall {s : ℝ} (hs : s ^ 2 = 1) {u : EuclideanSpace ℝ (Fin (k + 1))} (hu : ‖u‖ = 1)
    (h : 0 ≤ s * u (Fin.last k)) : u = hemiBall s (discArcsin (initCoords u)) := by
  have h1 := norm_sq_eq_init_add_last u
  rw [hu, one_pow] at h1
  have h2 : ‖initCoords u‖ ≤ 1 := by
    have h3 : ‖initCoords u‖ ^ 2 ≤ 1 := by
      rw [h1]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
  refine eq_of_initCoords_eq (initCoords_hemiBall_discArcsin s h2).symm ?_
  rw [hemiBall_last, hemiCos_discArcsin]
  have h4 : 1 - ‖initCoords u‖ ^ 2 = (s * u (Fin.last k)) ^ 2 := by
    rw [mul_pow, hs, one_mul, h1]
    ring
  rw [h4, sqrt_sq h, ← mul_assoc, ← sq, hs, one_mul]

theorem norm_initCoords_lt_one {u : EuclideanSpace ℝ (Fin (k + 1))} (hu : ‖u‖ = 1)
    (h : u (Fin.last k) ≠ 0) : ‖initCoords u‖ < 1 := by
  have h1 := norm_sq_eq_init_add_last u
  rw [hu, one_pow] at h1
  refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [h1]
  exact lt_add_of_pos_right _ (by positivity)

theorem three_quarters_lt_norm_discArcsin {u : EuclideanSpace ℝ (Fin (k + 1))} (hu : ‖u‖ = 1)
    (h : |u (Fin.last k)| < sin (π / 8)) : 3 / 4 < ‖discArcsin (initCoords u)‖ := by
  have h1 := norm_sq_eq_init_add_last u
  rw [hu, one_pow] at h1
  have h2 : sin (3 * π / 8) < ‖initCoords u‖ := by
    have e : sin (3 * π / 8) = cos (π / 8) := by
      rw [← cos_pi_div_two_sub]
      congr 1
      ring
    have h0 : 0 ≤ cos (π / 8) := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have h3 : u (Fin.last k) ^ 2 < sin (π / 8) ^ 2 := by
      refine sq_lt_sq.2 (h.trans_le (le_abs_self _))
    rw [e]
    refine (pow_lt_pow_iff_left₀ h0 (norm_nonneg _) two_ne_zero).1 ?_
    have h4 := cos_sq_add_sin_sq (π / 8)
    linarith
  have h5 : 3 * π / 8 < arcsin ‖initCoords u‖ := by
    have h6 : ‖initCoords u‖ ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [h1]
      exact le_add_of_nonneg_right (sq_nonneg _)
    refine (lt_arcsin_iff_sin_lt ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [norm_nonneg (initCoords u)], h6⟩).2 h2
  rw [norm_discArcsin, div_mul_eq_mul_div, lt_div_iff₀ pi_pos]
  linarith

def fillPoint (p : unitInterval × Disc k) : Disc (k + 1) :=
  ⟨hemiBall (2 * (p.1 : ℝ) - 1) p.2.1, by
    have hs : (2 * (p.1 : ℝ) - 1) ^ 2 ≤ 1 :=
      sq_le_one_iff_abs_le_one _ |>.2 (abs_le.2 ⟨by linarith [p.1.2.1], by linarith [p.1.2.2]⟩)
    have h := hemiCos_sq_add (sq_nonneg ‖p.2.1‖)
    rw [mem_closedBall_zero_iff]
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_eq_init_add_last, initCoords_hemiBall, hemiBall_last, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, sq_abs]
    have h' := mul_le_mul_of_nonneg_right hs (sq_nonneg (hemiCos (‖p.2.1‖ ^ 2)))
    linarith⟩

theorem continuous_fillPoint : Continuous (fillPoint (k := k)) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hv : Continuous fun p : unitInterval × Disc k => (p.2.1 : EuclideanSpace ℝ (Fin k)) :=
    continuous_subtype_val.comp continuous_snd
  have hn : Continuous fun p : unitInterval × Disc k => ‖(p.2.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2 :=
    hv.norm.pow 2
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
      continuous_const).mul (contDiff_hemiCos.continuous.comp hn)
  · simp only [Fin.snoc_castSucc]
    exact (contDiff_hemiSin.continuous.comp hn).mul ((PiLp.continuous_apply 2 _ j).comp hv)

theorem surjective_fillPoint : Surjective (fillPoint (k := k)) := by
  intro b
  have hb : ‖b.1‖ ≤ 1 := mem_closedBall_zero_iff.1 b.2
  have h1 := norm_sq_eq_init_add_last b.1
  have h2 : ‖b.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
  set z := b.1 (Fin.last k) with hz
  set ρ := √(1 - ‖initCoords b.1‖ ^ 2) with hρ
  have hx : ‖initCoords b.1‖ ≤ 1 := by
    refine (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg z]
  have hzρ : |z| ≤ ρ := by
    rw [hρ, ← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (by linarith)
  have hρ0 : 0 ≤ ρ := sqrt_nonneg _
  have hq : |z / ρ| ≤ 1 := by
    rw [abs_div, abs_of_nonneg hρ0]
    exact div_le_one_of_le₀ hzρ hρ0
  obtain ⟨hq₁, hq₂⟩ := abs_le.1 hq
  refine ⟨(⟨(1 + z / ρ) / 2, by linarith, by linarith⟩, ⟨discArcsin (initCoords b.1),
    mem_closedBall_zero_iff.2 (norm_discArcsin_le _)⟩), Subtype.ext ?_⟩
  change hemiBall (2 * ((1 + z / ρ) / 2) - 1) (discArcsin (initCoords b.1)) = b.1
  have e : 2 * ((1 + z / ρ) / 2) - 1 = z / ρ := by ring
  rw [e]
  refine eq_of_initCoords_eq (initCoords_hemiBall_discArcsin _ hx) ?_
  rw [hemiBall_last, hemiCos_discArcsin, ← hρ, ← hz]
  refine div_mul_cancel_of_imp fun h => ?_
  rw [h] at hzρ
  exact abs_nonpos_iff.1 hzρ

theorem fillPoint_eq_fillPoint {p q : unitInterval × Disc k} (h : fillPoint p = fillPoint q) :
    p = q ∨ p.2 = q.2 ∧ ‖p.2.1‖ = 1 := by
  have h' : hemiBall (2 * (p.1 : ℝ) - 1) p.2.1 = hemiBall (2 * (q.1 : ℝ) - 1) q.2.1 :=
    congrArg Subtype.val h
  have hp : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  have hq : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
  have hv : p.2.1 = q.2.1 := by
    have e := congrArg (fun x => discArcsin (initCoords x)) h'
    simpa only [discArcsin_initCoords_hemiBall _ hp, discArcsin_initCoords_hemiBall _ hq] using e
  have hl := congrArg (fun x : EuclideanSpace ℝ (Fin (k + 1)) => x (Fin.last k)) h'
  simp only [hemiBall_last, hv] at hl
  rcases eq_or_ne (hemiCos (‖q.2.1‖ ^ 2)) 0 with h0 | h0
  · refine Or.inr ⟨Subtype.ext hv, ?_⟩
    rw [hv]
    refine le_antisymm hq (not_lt.1 fun hlt => ?_)
    rw [hemiCos_sq] at h0
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' h0
    · nlinarith [pi_pos, norm_nonneg q.2.1]
    · nlinarith [pi_pos]
  · have h1 := mul_right_cancel₀ h0 hl
    exact Or.inl (Prod.ext (Subtype.ext (by linarith)) (Subtype.ext hv))

variable {γ : Twist k K} {y y' : StructureRep k n}

namespace TwistedEmbedding

variable (e : TwistedEmbedding K γ y)

theorem collapseFun_of_le_norm (v : Disc k) (t : Torus n) (hv : 3 / 4 ≤ ‖v.1‖) (w : Fibre K) :
    e.collapseFun ((v, t), (w : FibreSphere K)) =
      (Ring.inverse (twistOp γ v.1) w : FibreSphere K) := by
  have hv0 : v.1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv
  have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
  have hs : ∀ i, ∃ s : ℝ, (s : AddCircle (1 : ℝ)) = t i := fun i =>
    QuotientAddGroup.mk_surjective (t i)
  choose s hs using hs
  have hI : 2 * (1 - ‖v.1‖) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1 : 2 * (1 - ‖v.1‖) < 1 := by linarith
  let a : collarDomain k n ⊤ :=
    ⟨(spherePoint v.1 hv0, s, ⟨2 * (1 - ‖v.1‖), hI⟩), trivial, h1⟩
  have ha : (a.1.2.2 : ℝ) ≤ 1 / 2 := by
    change 2 * (1 - ‖v.1‖) ≤ 1 / 2
    linarith
  have hp : collarPoint a.1 = (v, t) := by
    refine Prod.ext (Subtype.ext ?_) (funext hs)
    change (1 - 2 * (1 - ‖v.1‖) / 2) • (‖v.1‖⁻¹ • v.1) = v.1
    have e₁ : 1 - 2 * (1 - ‖v.1‖) / 2 = ‖v.1‖ := by ring
    rw [e₁, smul_inv_smul₀ (norm_ne_zero_iff.2 hv0)]
  have h := e.collapseFun_collar a ha w
  rw [hp] at h
  rw [h, inverse_twistOp_of_ne γ hv0]

end TwistedEmbedding

section Fill

variable {e : TwistedEmbedding K γ y} {e' : TwistedEmbedding K γ y'}
  (H : ContinuousMap.Homotopy e.collapse e'.collapse)

def fillSource : C((unitInterval × Disc k) × (Torus n × FibreSphere K), FibreSphere K) :=
  ⟨fun x => (H (x.1.1, x.2.1)).1 (x.1.2, x.2.2),
    ContinuousEval.continuous_eval.comp
      ((continuous_subtype_val.comp (H.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))).prodMk
        ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)))⟩

def fillBase : C((unitInterval × Disc k) × (Torus n × FibreSphere K),
    Disc (k + 1) × (Torus n × FibreSphere K)) :=
  ⟨Prod.map fillPoint id, continuous_fillPoint.prodMap continuous_id⟩

theorem isQuotientMap_fillBase : IsQuotientMap (fillBase (K := K) (k := k) (n := n)) :=
  (fillBase (K := K) (k := k) (n := n)).continuous.isClosedMap.isQuotientMap
    (fillBase (K := K) (k := k) (n := n)).continuous (surjective_fillPoint.prodMap surjective_id)

theorem factorsThrough_fillSource :
    FactorsThrough (fillSource H) (fillBase (K := K) (k := k) (n := n)) := by
  rintro ⟨⟨s, v⟩, t, σ⟩ ⟨⟨s', v'⟩, t', σ'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₂
  rcases fillPoint_eq_fillPoint h₁ with h | ⟨hv, hn⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl
  dsimp only at hv hn
  subst hv
  change (H (s, t)).1 (v, σ) = (H (s', t)).1 (v, σ)
  have hu : v.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := mem_sphere_zero_iff_norm.2 hn
  induction σ using OnePoint.rec with
  | infty => rw [(H (s, t)).2.1, (H (s', t)).2.1]
  | coe w => exact ((H (s, t)).2.2 ⟨v.1, hu⟩ w).trans ((H (s', t)).2.2 ⟨v.1, hu⟩ w).symm

def fill : C(Disc (k + 1) × (Torus n × FibreSphere K), FibreSphere K) :=
  isQuotientMap_fillBase.lift (fillSource H) (factorsThrough_fillSource H)

theorem fill_fillPoint (s : unitInterval) (v : Disc k) (t : Torus n) (σ : FibreSphere K) :
    fill H (fillPoint (s, v), t, σ) = (H (s, t)).1 (v, σ) :=
  DFunLike.congr_fun (isQuotientMap_fillBase.lift_comp (fillSource H)
    (factorsThrough_fillSource H)) ((s, v), t, σ)

theorem fill_infty (b : Disc (k + 1)) (t : Torus n) :
    fill H (b, t, OnePoint.infty) = OnePoint.infty := by
  obtain ⟨⟨s, v⟩, rfl⟩ := surjective_fillPoint b
  rw [fill_fillPoint]
  exact (H (s, t)).2.1 v

def clampBall (b : EuclideanSpace ℝ (Fin (k + 1))) : Disc (k + 1) :=
  ⟨(max ‖b‖ (1 / 4))⁻¹ • b, by
    have h : (0 : ℝ) < max ‖b‖ (1 / 4) := lt_max_of_lt_right (by norm_num)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
    exact le_max_left _ _⟩

theorem continuous_clampBall : Continuous (clampBall (k := k)) := by
  have h : ∀ b : EuclideanSpace ℝ (Fin (k + 1)), max ‖b‖ (1 / 4) ≠ 0 := fun b =>
    (lt_max_of_lt_right (show (0 : ℝ) < 1 / 4 by norm_num)).ne'
  exact (((continuous_norm.max continuous_const).inv₀ h).smul continuous_id).subtype_mk _

theorem clampBall_smul {r : ℝ} (hr : 1 / 4 ≤ r) {u : EuclideanSpace ℝ (Fin (k + 1))}
    (hu : ‖u‖ = 1) : (clampBall (r • u)).1 = u := by
  have h0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have h : ‖r • u‖ = r := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg h0.le]
  change (max ‖r • u‖ (1 / 4))⁻¹ • r • u = u
  rw [h, max_eq_left hr, inv_smul_smul₀ h0.ne']

def levelValue (p : LevelAmbient K k n) : FibreSphere K :=
  fill H (clampBall p.2.1, fun i => torusOf (p.1 i), (p.2.2 : FibreSphere K))

theorem continuousOn_levelValue : ContinuousOn (levelValue H) {p | ∀ i, p.1 i ≠ 0} := by
  have h : ContinuousOn (fun p : LevelAmbient K k n => fun i => torusOf (p.1 i))
      {p | ∀ i, p.1 i ≠ 0} :=
    continuousOn_pi.2 fun i => continuousOn_torusOf.comp
      ((continuous_apply i).comp continuous_fst).continuousOn fun p hp => hp i
  exact (fill H).continuous.comp_continuousOn
    ((continuous_clampBall.comp (continuous_fst.comp continuous_snd)).continuousOn.prodMk
      (h.prodMk (OnePoint.continuous_coe.comp
        (continuous_snd.comp continuous_snd)).continuousOn))

theorem levelValue_hemiBall {r : ℝ} (hr : 1 / 4 ≤ r) (s : unitInterval)
    (hs : (2 * (s : ℝ) - 1) ^ 2 = 1) (v : Disc k) (p : LevelAmbient K k n)
    (hb : p.2.1 = r • hemiBall (2 * (s : ℝ) - 1) v.1) :
    levelValue H p = (H (s, fun i => torusOf (p.1 i))).1 (v, (p.2.2 : FibreSphere K)) := by
  have h : clampBall p.2.1 = fillPoint (s, v) := by
    refine Subtype.ext ?_
    rw [hb]
    exact clampBall_smul hr (norm_hemiBall hs v.1)
  rw [levelValue, h, fill_fillPoint]

theorem levelValue_lower {r : ℝ} (hr : 1 / 4 ≤ r) (v : Disc k) (p : LevelAmbient K k n)
    (hb : p.2.1 = r • hemiBall (-1) v.1) :
    levelValue H p =
      e.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)) := by
  have h : 2 * ((0 : unitInterval) : ℝ) - 1 = -1 := by norm_num
  rw [levelValue_hemiBall H hr 0 (by rw [h, neg_one_sq]) v p (by rw [h]; exact hb),
    H.apply_zero]
  rfl

theorem levelValue_upper {r : ℝ} (hr : 1 / 4 ≤ r) (v : Disc k) (p : LevelAmbient K k n)
    (hb : p.2.1 = r • hemiBall 1 v.1) :
    levelValue H p =
      e'.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)) := by
  have h : 2 * ((1 : unitInterval) : ℝ) - 1 = 1 := by norm_num
  rw [levelValue_hemiBall H hr 1 (by rw [h, one_pow]) v p (by rw [h]; exact hb),
    H.apply_one]
  rfl

theorem levelValue_band (p : LevelAmbient K k n) (hr : 1 / 4 ≤ ‖p.2.1‖)
    (hz : |p.2.1 (Fin.last k)| < sin (π / 8) * ‖p.2.1‖) :
    initCoords p.2.1 ≠ 0 ∧
      levelValue H p = (Ring.inverse (twistOp γ (initCoords p.2.1)) p.2.2 : FibreSphere K) := by
  set b := p.2.1 with hb
  have h0 : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hr
  set u := ‖b‖⁻¹ • b with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have hbu : b = ‖b‖ • u := by rw [hu, smul_inv_smul₀ h0.ne']
  have hzu : |u (Fin.last k)| < sin (π / 8) := by
    change |‖b‖⁻¹ * b (Fin.last k)| < _
    rw [abs_mul, abs_inv, abs_norm, inv_mul_lt_iff₀ h0, mul_comm]
    exact hz
  set v := discArcsin (initCoords u) with hv
  have hv34 := three_quarters_lt_norm_discArcsin hu1 hzu
  have hv0 : v ≠ 0 := by
    intro h
    rw [← hv, h, norm_zero] at hv34
    norm_num at hv34
  have hiu : initCoords u ≠ 0 := by
    intro h
    refine hv0 ?_
    rw [hv, h]
    simp [discArcsin]
  have hib : initCoords b ≠ 0 := by
    intro h
    refine hiu ?_
    rw [hu, map_smul, h, smul_zero]
  refine ⟨hib, ?_⟩
  set c := 2 / π * arcsin ‖initCoords u‖ / ‖initCoords u‖ * ‖b‖⁻¹ with hc
  have hc0 : 0 < c := by
    have h1 : 0 < arcsin ‖initCoords u‖ := arcsin_pos.2 (norm_pos_iff.2 hiu)
    have h2 := norm_pos_iff.2 hiu
    positivity
  have hvb : v = c • initCoords b := by
    rw [hv, discArcsin, hc, mul_smul, ← map_smul initCoords ‖b‖⁻¹, ← hu]
  have htw : twistOp γ v = twistOp γ (initCoords b) := by
    have hsp : spherePoint v hv0 = spherePoint (initCoords b) hib := by
      refine Subtype.ext ?_
      change ‖v‖⁻¹ • v = ‖initCoords b‖⁻¹ • initCoords b
      rw [hvb, norm_smul, Real.norm_of_nonneg hc0.le, smul_smul, mul_inv, mul_comm c⁻¹,
        inv_mul_cancel_right₀ hc0.ne']
    rw [twistOp_of_ne γ hv0, twistOp_of_ne γ hib, hsp]
  let V : Disc k := ⟨v, mem_closedBall_zero_iff.2 (norm_discArcsin_le _)⟩
  rw [← htw]
  rcases le_or_gt (u (Fin.last k)) 0 with h | h
  · have hh := eq_hemiBall (s := -1) neg_one_sq hu1 (by linarith)
    rw [levelValue_lower H hr V p (hb.symm.trans (hbu.trans (congrArg _ hh)))]
    exact e.collapseFun_of_le_norm V _ hv34.le _
  · have hh := eq_hemiBall (s := 1) (one_pow 2) hu1 (by linarith)
    rw [levelValue_upper H hr V p (hb.symm.trans (hbu.trans (congrArg _ hh)))]
    exact e'.collapseFun_of_le_norm V _ hv34.le _

def levelDom : Set (LevelAmbient K k n) :=
  {p | (∀ i, p.1 i ≠ 0) ∧ levelValue H p ≠ OnePoint.infty}

def levelFun (p : LevelAmbient K k n) : Fibre K := (levelValue H p).elim 0 id

theorem levelFun_of_eq {p : LevelAmbient K k n} {w : Fibre K}
    (h : levelValue H p = (w : FibreSphere K)) : levelFun H p = w := by
  rw [levelFun, h]
  rfl

theorem coe_levelFun {p : LevelAmbient K k n} (h : p ∈ levelDom H) :
    (levelFun H p : FibreSphere K) = levelValue H p := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h.2
  rw [levelFun_of_eq H hw.symm, hw]

theorem mem_levelDom_of_eq {p : LevelAmbient K k n} (h : ∀ i, p.1 i ≠ 0) {w : Fibre K}
    (hw : levelValue H p = (w : FibreSphere K)) : p ∈ levelDom H :=
  ⟨h, hw ▸ OnePoint.coe_ne_infty w⟩

theorem isOpen_levelDom : IsOpen (levelDom H) := by
  have ho : IsOpen {p : LevelAmbient K k n | ∀ i, p.1 i ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne.preimage ((continuous_apply i).comp continuous_fst)
  exact (continuousOn_levelValue H).isOpen_inter_preimage ho OnePoint.isClosed_infty.isOpen_compl

theorem continuousOn_levelFun : ContinuousOn (levelFun H) (levelDom H) := by
  have h : ContinuousOn (fun p => (levelFun H p : FibreSphere K)) (levelDom H) :=
    ((continuousOn_levelValue H).mono fun p hp => hp.1).congr fun p hp => coe_levelFun H hp
  exact OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 h

theorem levelFun_contDiffAt_of_band {p : LevelAmbient K k n} (hr : 1 / 4 < ‖p.2.1‖) (hz : |p.2.1 (Fin.last k)| < sin (π / 8) * ‖p.2.1‖) :
    ContDiffAt ℝ ∞ (levelFun H) p ∧ Surjective (fderiv ℝ (levelFun H) p) := by
  have hbc : Continuous fun q : LevelAmbient K k n => q.2.1 := continuous_fst.comp continuous_snd
  have hev : ∀ᶠ q in 𝓝 p, 1 / 4 < ‖q.2.1‖ ∧ |q.2.1 (Fin.last k)| < sin (π / 8) * ‖q.2.1‖ :=
    (hbc.norm.continuousAt.eventually_const_lt hr).and
      (((PiLp.continuous_apply 2 _ (Fin.last k)).comp hbc).abs.continuousAt.eventually_lt
        (continuous_const.mul hbc.norm).continuousAt hz)
  have heq : levelFun H =ᶠ[𝓝 p]
      fun q => Ring.inverse (twistOp γ (initCoords q.2.1)) q.2.2 := by
    filter_upwards [hev] with q hq
    exact levelFun_of_eq H (levelValue_band H q hq.1.le hq.2).2
  have hib := (levelValue_band H p hr.le hz).1
  have htw : ContDiffAt ℝ ∞ (fun q : LevelAmbient K k n =>
      Ring.inverse (twistOp γ (initCoords q.2.1))) p := by
    have h₁ : ContDiffAt ℝ ∞ (twistOp γ) (initCoords p.2.1) :=
      e.contDiffOn_twistOp.contDiffAt (isOpen_ne.mem_nhds hib)
    have h₂ : ContDiffAt ℝ ∞ (fun q : LevelAmbient K k n => initCoords q.2.1) p :=
      initCoords.contDiff.contDiffAt.comp p (contDiffAt_fst.comp p contDiffAt_snd)
    obtain ⟨c, hc⟩ := isUnit_twistOp γ (initCoords p.2.1)
    have h₃ : ContDiffAt ℝ ∞ Ring.inverse (twistOp γ (initCoords p.2.1)) :=
      hc ▸ contDiffAt_ringInverse ℝ c
    exact h₃.comp p (h₁.comp p h₂)
  have hs : ContDiffAt ℝ ∞ (levelFun H) p :=
    (htw.clm_apply (contDiffAt_snd.comp p contDiffAt_snd)).congr_of_eventuallyEq heq
  refine ⟨hs, ?_⟩
  set ι : Fibre K → LevelAmbient K k n := fun w => (p.1, p.2.1, w) with hι
  set A := Ring.inverse (twistOp γ (initCoords p.2.1)) with hA
  have hιc : Continuous ι := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hιd : DifferentiableAt ℝ ι p.2.2 :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
  refine surjective_fderiv_of_comp (ι := ι) (g := fun w => A w) (u := p.2.2) rfl
    (hs.differentiableAt (by simp)) hιd ?_ ?_
  · rw [A.fderiv]
    obtain ⟨c, hc⟩ := isUnit_twistOp γ (initCoords p.2.1)
    intro w
    refine ⟨(c : Fibre K →L[ℝ] Fibre K) w, ?_⟩
    change (A * (c : Fibre K →L[ℝ] Fibre K)) w = w
    rw [hA, ← hc, Ring.inverse_unit, Units.inv_mul]
    rfl
  · exact (hιc.continuousAt (x := p.2.2)).eventually heq

theorem levelFun_contDiffAt_of_face {y₁ : StructureRep k n} (f : TwistedEmbedding K γ y₁)
    {s : ℝ} (hs : s ^ 2 = 1)
    (hf : ∀ (r : ℝ), 1 / 4 ≤ r → ∀ (v : Disc k) (p : LevelAmbient K k n),
      p.2.1 = r • hemiBall s v.1 →
        levelValue H p = f.collapseFun ((v, fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)))
    {p : LevelAmbient K k n} (hp : p ∈ levelDom H) (hr : 1 / 4 < ‖p.2.1‖)
    (hz : 0 < s * p.2.1 (Fin.last k)) :
    ContDiffAt ℝ ∞ (levelFun H) p ∧ Surjective (fderiv ℝ (levelFun H) p) := by
  set b := p.2.1 with hb
  have h0 : 0 < ‖b‖ := lt_trans (by norm_num) hr
  set V : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin k) :=
    fun c => discArcsin (initCoords (‖c‖⁻¹ • c)) with hV
  have hunit : ∀ c : EuclideanSpace ℝ (Fin (k + 1)), 0 < ‖c‖ → ‖‖c‖⁻¹ • c‖ = 1 := by
    intro c hc
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc.ne']
  have hdec : ∀ c : EuclideanSpace ℝ (Fin (k + 1)), 0 < ‖c‖ → 0 < s * c (Fin.last k) →
      c = ‖c‖ • hemiBall s (V c) := by
    intro c hc hcz
    have h₁ : 0 ≤ s * (‖c‖⁻¹ • c) (Fin.last k) := by
      change 0 ≤ s * (‖c‖⁻¹ * c (Fin.last k))
      rw [mul_left_comm]
      exact mul_nonneg (inv_nonneg.2 hc.le) hcz.le
    rw [hV]
    dsimp only
    rw [← eq_hemiBall hs (hunit c hc) h₁, smul_inv_smul₀ hc.ne']
  have hVle : ∀ c, ‖V c‖ ≤ 1 := fun c => norm_discArcsin_le _
  have hsz : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hV1 : ‖initCoords (‖b‖⁻¹ • b)‖ < 1 := by
    refine norm_initCoords_lt_one (hunit b h0) ?_
    change ‖b‖⁻¹ * b (Fin.last k) ≠ 0
    exact mul_ne_zero (inv_ne_zero h0.ne') fun h => by
      rw [h, mul_zero] at hz
      exact lt_irrefl _ hz
  have hVb : ‖V b‖ < 1 := by
    change ‖discArcsin (initCoords (‖b‖⁻¹ • b))‖ < 1
    rw [norm_discArcsin, div_mul_eq_mul_div, div_lt_one pi_pos]
    have h := arcsin_lt_pi_div_two.2 hV1
    linarith
  set w := levelFun H p with hw
  have hval : f.collapseFun ((⟨V b, mem_closedBall_zero_iff.2 (hVle b)⟩,
      fun i => torusOf (p.1 i)), (p.2.2 : FibreSphere K)) = (w : FibreSphere K) := by
    rw [← hf ‖b‖ hr.le ⟨V b, mem_closedBall_zero_iff.2 (hVle b)⟩ p (hdec b h0 hz), hw,
      coe_levelFun H hp]
  obtain ⟨q, hq₁, hq₂, hq₃⟩ := (f.collapseFun_eq_coe_iff _ _ _).1 hval
  have hlift : ∀ i, ∃ t : ℝ, (t : AddCircle (1 : ℝ)) = torusOf (p.1 i) := fun i =>
    QuotientAddGroup.mk_surjective _
  choose t ht using hlift
  choose θ hθs hθ₀ hθ using fun i => exists_torus_lift (hp.1 i) (ht i)
  set z₀ : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K := ((V b, t), p.2.2) with hz₀
  have hqq : (q.1, q.2) = q := rfl
  have h₁ : ((f.toFun (q.1, q.2)).1.1 : EuclideanSpace ℝ (Fin k)) = z₀.1.1 := by
    rw [hqq, hq₂]
  have h₂ : (f.toFun (q.1, q.2)).1.2 = torusMk z₀.1.2 := by
    rw [hqq, hq₂]
    exact funext fun i => (ht i).symm
  have h₃ : (f.toFun (q.1, q.2)).2 = z₀.2 := by
    rw [hqq]
    exact OnePoint.coe_injective hq₃
  obtain ⟨g, hgs, hgd, hg⟩ := f.exists_smooth_collapse q.1 q.2 z₀ h₁ h₂ h₃ hVb
  set χ : LevelAmbient K k n → (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K :=
    fun c => ((V c.2.1, fun i => θ i (c.1 i)), c.2.2) with hχ
  have hbc : ContDiffAt ℝ ∞ (fun c : LevelAmbient K k n => c.2.1) p :=
    contDiffAt_fst.comp p contDiffAt_snd
  have hVs : ContDiffAt ℝ ∞ (fun c : LevelAmbient K k n => V c.2.1) p := by
    have h₄ : ContDiffAt ℝ ∞ (fun c : EuclideanSpace ℝ (Fin (k + 1)) => initCoords (‖c‖⁻¹ • c)) b :=
      initCoords.contDiff.contDiffAt.comp b
        (((contDiffAt_norm ℝ (norm_pos_iff.1 h0)).inv h0.ne').smul contDiffAt_id)
    exact ContDiffAt.comp (g := V) (f := fun c : LevelAmbient K k n => c.2.1) p
      (ContDiffAt.comp (g := discArcsin) b (contDiffAt_discArcsin hV1) h₄) hbc
  have hθs' : ContDiffAt ℝ ∞ (fun c : LevelAmbient K k n => fun i => θ i (c.1 i)) p :=
    contDiffAt_pi.2 fun i => ContDiffAt.comp (g := θ i) (f := fun c : LevelAmbient K k n => c.1 i) p
      (hθs i) (show ContDiff ℝ ∞ (fun c : LevelAmbient K k n => c.1 i) from
        contDiff_pi.1 contDiff_fst i).contDiffAt
  have hχs : ContDiffAt ℝ ∞ χ p := (hVs.prodMk hθs').prodMk (contDiffAt_snd.comp p contDiffAt_snd)
  have hχ₀ : χ p = z₀ := Prod.ext (Prod.ext rfl (funext hθ₀)) rfl
  have hev : ∀ᶠ c in 𝓝 p, 1 / 4 < ‖c.2.1‖ ∧ 0 < s * c.2.1 (Fin.last k) ∧
      ∀ i, (θ i (c.1 i) : AddCircle (1 : ℝ)) = torusOf (c.1 i) := by
    have hc : Continuous fun c : LevelAmbient K k n => c.2.1 := continuous_fst.comp continuous_snd
    refine (hc.norm.continuousAt.eventually_const_lt hr).and
      (((continuous_const.mul ((PiLp.continuous_apply 2 _ (Fin.last k)).comp
        hc)).continuousAt.eventually_const_lt hz).and (eventually_all.2 fun i => ?_))
    exact ((continuous_apply i).comp continuous_fst).continuousAt.eventually (hθ i)
  have heq : levelFun H =ᶠ[𝓝 p] g ∘ χ := by
    have hg' : ∀ᶠ c in 𝓝 p, ∀ h : ‖(χ c).1.1‖ ≤ 1,
        f.collapseFun ((⟨(χ c).1.1, mem_closedBall_zero_iff.2 h⟩, torusMk (χ c).1.2),
          ((χ c).2 : FibreSphere K)) = (g (χ c) : FibreSphere K) :=
      hχs.continuousAt.eventually (hχ₀.symm ▸ hg)
    filter_upwards [hev, hg'] with c hc hcg
    refine levelFun_of_eq H ?_
    have hc0 : 0 < ‖c.2.1‖ := lt_trans (by norm_num) hc.1
    have htor : (fun i => torusOf (c.1 i)) = torusMk (χ c).1.2 := funext fun i => (hc.2.2 i).symm
    rw [hf ‖c.2.1‖ hc.1.le ⟨V c.2.1, mem_closedBall_zero_iff.2 (hVle _)⟩ c
      (hdec _ hc0 hc.2.1), htor]
    exact hcg (hVle _)
  have hsm : ContDiffAt ℝ ∞ (levelFun H) p :=
    ((hχ₀.symm ▸ hgs : ContDiffAt ℝ ∞ g (χ p)).comp p hχs).congr_of_eventuallyEq heq
  refine ⟨hsm, ?_⟩
  set ι : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K → LevelAmbient K k n :=
    fun z => (fun i => (‖p.1 i‖ : ℂ) * circleOf (z.1.2 i : AddCircle (1 : ℝ)),
      ‖b‖ • hemiBall s z.1.1, z.2) with hι
  have hιd : Differentiable ℝ ι := by
    refine (differentiable_pi.2 fun i => ?_).prodMk
      ((((contDiff_hemiBall s).differentiable (by simp)).comp
        (differentiable_fst.comp differentiable_fst)).const_smul ‖b‖ |>.prodMk differentiable_snd)
    have h : Differentiable ℝ
        fun z : (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K => z.1.2 i :=
      differentiable_pi.1 (differentiable_snd.comp differentiable_fst) i
    exact (differentiable_const _).mul ((contDiff_circleOf.differentiable (by simp)).comp h)
  have hι₀ : ι z₀ = p := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ rfl)
    · change (‖p.1 i‖ : ℂ) * circleOf (t i : AddCircle (1 : ℝ)) = p.1 i
      rw [ht, norm_mul_circleOf_torusOf]
    · exact (hdec b h0 hz).symm
  refine surjective_fderiv_of_comp hι₀ (hsm.differentiableAt (by simp)) (hιd z₀) hgd ?_
  have hnear : ∀ᶠ z in 𝓝 z₀, ‖z.1.1‖ < 1 :=
    (continuous_fst.comp continuous_fst).norm.continuousAt.eventually_lt_const hVb
  filter_upwards [hnear, hg] with z hz₁ hz₂
  refine levelFun_of_eq H ?_
  have htor : (fun i => torusOf ((ι z).1 i)) = torusMk z.1.2 := funext fun i => by
    change torusOf ((‖p.1 i‖ : ℂ) * circleOf (z.1.2 i : AddCircle (1 : ℝ))) = _
    rw [torusOf_real_mul (norm_pos_iff.2 (hp.1 i)), torusOf_circleOf]
    rfl
  rw [hf ‖b‖ hr.le ⟨z.1.1, mem_closedBall_zero_iff.2 hz₁.le⟩ (ι z) rfl, htor]
  exact hz₂ hz₁.le

theorem levelFun_contDiffAt {p : LevelAmbient K k n} (hp : p ∈ levelDom H)
    (hr : 1 / 4 < ‖p.2.1‖) :
    ContDiffAt ℝ ∞ (levelFun H) p ∧ Surjective (fderiv ℝ (levelFun H) p) := by
  by_cases hz : |p.2.1 (Fin.last k)| < sin (π / 8) * ‖p.2.1‖
  · exact levelFun_contDiffAt_of_band H hr hz
  have h0 : 0 < ‖p.2.1‖ := lt_trans (by norm_num) hr
  have hs : 0 < sin (π / 8) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hne : p.2.1 (Fin.last k) ≠ 0 := by
    intro h
    rw [h, abs_zero] at hz
    exact hz (mul_pos hs h0)
  rcases hne.lt_or_gt with h | h
  · exact levelFun_contDiffAt_of_face H e neg_one_sq (fun r hr v q => levelValue_lower H hr v q)
      hp hr (by linarith)
  · exact levelFun_contDiffAt_of_face H e' (one_pow 2)
      (fun r hr v q => levelValue_upper H hr v q) hp hr (by linarith)

end Fill

end Novikov.WallSurgery.Tori
