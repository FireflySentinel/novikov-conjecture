module

public import Novikov.HomotopySphere.Framed.Additive.SumManifold

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

open Framed (clampUnit clampUnit_mem continuous_clampUnit)

variable {n : ℕ}

def neckBlend (r : ℝ) : ℝ := clampUnit (20 * (|r - 1 / 2| - 3 / 20))

def neckRadius (s r : ℝ) : ℝ := r + s * (1 / 2 + (r - 1 / 2) * neckBlend r - r)

def neckTurn (s r : ℝ) : ℝ := s * (Real.pi / 2 * clampUnit (20 * (1 / 4 - |r - 1 / 2|)))

def neckScale (s r : ℝ) : ℝ := 1 + (neckRadius s r * Real.cos (neckTurn s r) - r) / max r (1 / 10)

def neckDepth (s r : ℝ) : ℝ := neckRadius s r * Real.sin (neckTurn s r)

theorem continuous_neckRadius : Continuous fun q : ℝ × ℝ => neckRadius q.1 q.2 := by
  have := continuous_clampUnit
  unfold neckRadius neckBlend
  fun_prop

theorem continuous_neckTurn : Continuous fun q : ℝ × ℝ => neckTurn q.1 q.2 := by
  have := continuous_clampUnit
  unfold neckTurn
  fun_prop

theorem continuous_neckScale : Continuous fun q : ℝ × ℝ => neckScale q.1 q.2 := by
  unfold neckScale
  refine continuous_const.add (((continuous_neckRadius.mul
    (Real.continuous_cos.comp continuous_neckTurn)).sub continuous_snd).div
    (continuous_snd.max continuous_const) fun q => ?_)
  exact ((show (0 : ℝ) < 1 / 10 by norm_num).trans_le (le_max_right _ _)).ne'

theorem continuous_neckDepth : Continuous fun q : ℝ × ℝ => neckDepth q.1 q.2 :=
  continuous_neckRadius.mul (Real.continuous_sin.comp continuous_neckTurn)

theorem clampUnit_of_nonpos {t : ℝ} (h : t ≤ 0) : clampUnit t = 0 := by
  unfold clampUnit
  exact max_eq_left ((min_le_right _ _).trans h)

theorem clampUnit_of_one_le {t : ℝ} (h : 1 ≤ t) : clampUnit t = 1 := by
  unfold clampUnit
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem neckTurn_eq_zero {s r : ℝ} (h : 1 / 4 ≤ |r - 1 / 2|) : neckTurn s r = 0 := by
  rw [neckTurn, clampUnit_of_nonpos (by linarith), mul_zero, mul_zero]

theorem neckRadius_eq_self {s r : ℝ} (h : 1 / 5 ≤ |r - 1 / 2|) : neckRadius s r = r := by
  rw [neckRadius, neckBlend, clampUnit_of_one_le (by linarith)]
  ring

theorem neckScale_eq_one {s r : ℝ} (h : 3 / 4 ≤ r) : neckScale s r = 1 := by
  have h1 : 1 / 4 ≤ |r - 1 / 2| := le_trans (by linarith) (le_abs_self _)
  rw [neckScale, neckTurn_eq_zero h1, neckRadius_eq_self (le_trans (by norm_num) h1),
    Real.cos_zero, mul_one, sub_self, zero_div, add_zero]

theorem neckDepth_eq_zero {s r : ℝ} (h : 3 / 4 ≤ r) : neckDepth s r = 0 := by
  have h1 : 1 / 4 ≤ |r - 1 / 2| := le_trans (by linarith) (le_abs_self _)
  rw [neckDepth, neckTurn_eq_zero h1, Real.sin_zero, mul_zero]

theorem neckScale_zero (r : ℝ) : neckScale 0 r = 1 := by
  simp [neckScale, neckRadius, neckTurn]

theorem neckDepth_zero (r : ℝ) : neckDepth 0 r = 0 := by
  simp [neckDepth, neckTurn]

theorem neckRadius_mem {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hr1 : r < 1) :
    0 < neckRadius s r ∧ neckRadius s r < 1 := by
  have hb := clampUnit_mem (20 * (|r - 1 / 2| - 3 / 20))
  change neckBlend r ∈ Icc (0 : ℝ) 1 at hb
  set c := 1 / 2 + (r - 1 / 2) * neckBlend r with hc
  have h1 : 0 < c ∧ c < 1 := by
    rcases le_total r (1 / 2) with h | h
    · have h2 := mul_le_mul_of_nonpos_left hb.2 (show r - 1 / 2 ≤ 0 by linarith)
      have h3 := mul_nonpos_of_nonpos_of_nonneg (show r - 1 / 2 ≤ 0 by linarith) hb.1
      constructor <;> linarith
    · have h2 := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ r - 1 / 2 by linarith)
      have h3 := mul_nonneg (show 0 ≤ r - 1 / 2 by linarith) hb.1
      constructor <;> linarith
  have e : neckRadius s r = (1 - s) * r + s * c := by
    rw [neckRadius, hc]
    ring
  rw [e]
  have h := convex_Ioo (0 : ℝ) 1 (x := r) ⟨hr, hr1⟩ (y := c) h1 (a := 1 - s) (b := s)
    (by linarith [hs.2]) hs.1 (by ring)
  exact h

theorem neckTurn_mem {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    neckTurn s r ∈ Icc (0 : ℝ) (Real.pi / 2) := by
  have h := clampUnit_mem (20 * (1 / 4 - |r - 1 / 2|))
  have hp : 0 ≤ Real.pi / 2 := by positivity
  refine ⟨mul_nonneg hs.1 (mul_nonneg hp h.1), ?_⟩
  exact (mul_le_of_le_one_left (mul_nonneg hp h.1) hs.2).trans (mul_le_of_le_one_right hp h.2)

theorem neckScale_mul (s r : ℝ) :
    neckScale s r * r = neckRadius s r * Real.cos (neckTurn s r) := by
  rcases le_or_gt (1 / 10) r with h | h
  · rw [neckScale, max_eq_left h]
    have : r ≠ 0 := (lt_of_lt_of_le (by norm_num) h).ne'
    field_simp
    ring
  · have h1 : 1 / 4 ≤ |r - 1 / 2| := le_trans (by linarith) (neg_le_abs _)
    have e1 := neckTurn_eq_zero (s := s) h1
    have e2 := neckRadius_eq_self (s := s) (le_trans (by norm_num) h1)
    rw [neckScale, e1, e2, Real.cos_zero, mul_one, sub_self, zero_div, add_zero, one_mul]

theorem neckCos_nonneg {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.cos (neckTurn s r) := by
  have h := neckTurn_mem (r := r) hs
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.1, Real.pi_pos]) h.2

theorem neckSin_nonneg {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (neckTurn s r) := by
  have h := neckTurn_mem (r := r) hs
  exact Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, Real.pi_pos])

theorem neckScale_mul_mem {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ neckScale s r * r ∧ neckScale s r * r < 1 := by
  rcases hr.eq_or_lt with rfl | h0
  · rw [mul_zero]
    exact ⟨le_rfl, one_pos⟩
  have h := neckRadius_mem hs h0 hr1
  rw [neckScale_mul]
  refine ⟨mul_nonneg h.1.le (neckCos_nonneg hs), ?_⟩
  exact (mul_le_of_le_one_right h.1.le (Real.cos_le_one _)).trans_lt h.2

theorem neckDepth_mem {s r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hr1 : r < 1) :
    neckDepth s r ∈ Icc (0 : ℝ) 1 := by
  rcases hr.eq_or_lt with rfl | h0
  · have e : neckTurn s 0 = 0 := neckTurn_eq_zero (by norm_num)
    rw [neckDepth, e, Real.sin_zero, mul_zero]
    exact ⟨le_rfl, zero_le_one⟩
  have h := neckRadius_mem hs h0 hr1
  refine ⟨mul_nonneg h.1.le (neckSin_nonneg hs), ?_⟩
  exact (mul_le_of_le_one_right h.1.le (Real.sin_le_one _)).trans h.2.le

theorem neckBlend_symm (r : ℝ) : neckBlend (1 - r) = neckBlend r := by
  rw [neckBlend, neckBlend, show (1 - r - 1 / 2 : ℝ) = -(r - 1 / 2) by ring, abs_neg]

theorem neckRadius_symm (s r : ℝ) : neckRadius s (1 - r) = 1 - neckRadius s r := by
  rw [neckRadius, neckRadius, neckBlend_symm]
  ring

theorem neckTurn_symm (s r : ℝ) : neckTurn s (1 - r) = neckTurn s r := by
  rw [neckTurn, neckTurn, show (1 - r - 1 / 2 : ℝ) = -(r - 1 / 2) by ring, abs_neg]

theorem neck_core {r : ℝ} (h1 : 7 / 20 ≤ r) (h2 : r ≤ 13 / 20) :
    neckScale 1 r = 0 ∧ neckDepth 1 r = 1 / 2 := by
  have h : |r - 1 / 2| ≤ 3 / 20 := abs_le.2 ⟨by linarith, by linarith⟩
  have e1 : neckRadius 1 r = 1 / 2 := by
    rw [neckRadius, neckBlend, clampUnit_of_nonpos (by linarith)]
    ring
  have e2 : neckTurn 1 r = Real.pi / 2 := by
    rw [neckTurn, clampUnit_of_one_le (by linarith), one_mul, mul_one]
  constructor
  · rw [neckScale, e1, e2, Real.cos_pi_div_two, mul_zero, zero_sub,
      max_eq_left (show (1 / 10 : ℝ) ≤ r by linarith),
      neg_div, div_self (show r ≠ 0 by linarith), add_neg_cancel]
  · rw [neckDepth, e1, e2, Real.sin_pi_div_two, mul_one]

section Warp

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X)

open Classical in
def warp (m τ : ℝ → ℝ) (x : X) : X × I :=
  if x ∈ d.target then
    (d (m ‖d.symm x‖ • d.symm x), projIcc 0 1 zero_le_one (1 - τ ‖d.symm x‖ / 2))
  else (x, 1)

omit [T2Space X] in
theorem warp_apply (m τ : ℝ → ℝ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ d.source) :
    warp d m τ (d z) = (d (m ‖z‖ • z), projIcc 0 1 zero_le_one (1 - τ ‖z‖ / 2)) := by
  rw [warp, ite_eq_left (d.map_source hz), d.left_inv hz]

omit [T2Space X] in
theorem warp_of_notMem (m τ : ℝ → ℝ) {x : X} (hx : x ∉ d.target) : warp d m τ x = (x, 1) :=
  ite_eq_right hx

theorem continuous_warp {P : Type*} [TopologicalSpace P] (hd : d.source = ball 0 1)
    (m τ : P → ℝ → ℝ) (hm : Continuous fun q : P × ℝ => m q.1 q.2)
    (hτ : Continuous fun q : P × ℝ => τ q.1 q.2) (h1 : ∀ p r, 3 / 4 ≤ r → m p r = 1)
    (h2 : ∀ p r, 3 / 4 ≤ r → τ p r = 0)
    (h3 : ∀ p r, 0 ≤ r → r < 1 → |m p r| * r < 1) :
    Continuous fun q : P × X => warp d (m q.1) (τ q.1) q.2 := by
  set K : Set X := d '' closedBall 0 (3 / 4) with hK
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (3 / 4) ⊆ d.source := by
    rw [hd]
    exact closedBall_subset_ball (by norm_num)
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image_of_continuousOn (d.continuousOn.mono hsub)).isClosed
  have hU : ContinuousOn (fun q : P × X => warp d (m q.1) (τ q.1) q.2) (univ ×ˢ d.target) := by
    have hy : ContinuousOn (fun q : P × X => d.symm q.2) (univ ×ˢ d.target) :=
      d.continuousOn_symm.comp continuousOn_snd fun q hq => hq.2
    have hmc : ContinuousOn (fun q : P × X => m q.1 ‖d.symm q.2‖) (univ ×ˢ d.target) :=
      hm.comp_continuousOn (continuous_fst.continuousOn.prodMk hy.norm)
    have hτc : ContinuousOn (fun q : P × X => τ q.1 ‖d.symm q.2‖) (univ ×ˢ d.target) :=
      hτ.comp_continuousOn (continuous_fst.continuousOn.prodMk hy.norm)
    have hin : MapsTo (fun q : P × X => m q.1 ‖d.symm q.2‖ • d.symm q.2) (univ ×ˢ d.target)
        d.source := fun q hq => by
      rw [hd, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have h := d.map_target hq.2
      rw [hd, mem_ball_zero_iff] at h
      exact h3 _ _ (norm_nonneg _) h
    have hf : ContinuousOn (fun q : P × X => (d (m q.1 ‖d.symm q.2‖ • d.symm q.2),
        projIcc (0 : ℝ) 1 zero_le_one (1 - τ q.1 ‖d.symm q.2‖ / 2))) (univ ×ˢ d.target) :=
      (d.continuousOn.comp (hmc.smul hy) hin).prodMk
        (continuous_projIcc.comp_continuousOn (continuousOn_const.sub (hτc.div_const _)))
    exact hf.congr fun q hq => ite_eq_left hq.2
  have hV : ContinuousOn (fun q : P × X => warp d (m q.1) (τ q.1) q.2) (univ ×ˢ Kᶜ) := by
    have e : ∀ q ∈ (univ ×ˢ Kᶜ : Set (P × X)), warp d (m q.1) (τ q.1) q.2 = (q.2, 1) := by
      intro q hq
      by_cases h : q.2 ∈ d.target
      · have hz := d.map_target h
        have h34 : 3 / 4 ≤ ‖d.symm q.2‖ := le_of_not_gt fun c => hq.2
          ⟨d.symm q.2, mem_closedBall_zero_iff.2 c.le, d.right_inv h⟩
        rw [warp, ite_eq_left h, h1 _ _ h34, h2 _ _ h34, one_smul, d.right_inv h, zero_div,
          sub_zero, projIcc_right]
        rfl
      · exact warp_of_notMem d _ _ h
    exact (continuous_snd.prodMk continuous_const).continuousOn.congr e
  have hc : univ ×ˢ d.target ∪ univ ×ˢ Kᶜ = (univ : Set (P × X)) := by
    refine eq_univ_of_forall fun q => ?_
    by_cases h : q.2 ∈ d.target
    · exact Or.inl ⟨mem_univ _, h⟩
    refine Or.inr ⟨mem_univ _, ?_⟩
    rintro ⟨z, hz, e⟩
    exact h (e ▸ d.map_source (hsub hz))
  have h := hU.union_of_isOpen hV (isOpen_univ.prod d.open_target)
    (isOpen_univ.prod hKc.isOpen_compl)
  rwa [hc, continuousOn_univ] at h

end Warp

section Side

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (d : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) X)

def neckMap (s : ℝ) (x : X) : X × I := warp d (neckScale s) (neckDepth s) x

def coreScale (r : ℝ) : ℝ := neckScale 1 (max r (1 / 2))

def coreMap (x : X) : X × I := warp d coreScale (fun r => neckDepth 1 (max r (1 / 2))) x

theorem continuous_neckMap (hd : d.source = ball 0 1) :
    Continuous fun q : I × X => neckMap d q.1 q.2 := by
  have h : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun q : I × ℝ => f ((q.1 : ℝ), q.2) :=
    fun hf => hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine continuous_warp d hd (fun s : I => neckScale s) (fun s : I => neckDepth s)
    (h continuous_neckScale) (h continuous_neckDepth) (fun _ _ hr => neckScale_eq_one hr)
    (fun _ _ hr => neckDepth_eq_zero hr) fun s r hr hr1 => ?_
  have h := neckScale_mul_mem s.2 hr hr1
  rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr, abs_of_nonneg h.1]
  exact h.2

theorem continuous_coreScale : Continuous coreScale :=
  continuous_neckScale.comp (continuous_const.prodMk (continuous_id.max continuous_const))

theorem coreScale_eq_one {r : ℝ} (h : 3 / 4 ≤ r) : coreScale r = 1 :=
  neckScale_eq_one (h.trans (le_max_left _ _))

theorem coreScale_eq_zero {r : ℝ} (h : r ≤ 13 / 20) : coreScale r = 0 :=
  (neck_core (le_trans (by norm_num) (le_max_right _ _)) (max_le h (by norm_num))).1

theorem coreScale_mul_mem {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    0 ≤ coreScale r * r ∧ coreScale r * r < 1 := by
  rcases le_total r (1 / 2) with h | h
  · rw [coreScale_eq_zero (h.trans (by norm_num)), zero_mul]
    exact ⟨le_rfl, one_pos⟩
  · rw [coreScale, max_eq_left h]
    exact neckScale_mul_mem ⟨zero_le_one, le_rfl⟩ hr hr1

def straightScale (l : I) (r : ℝ) : ℝ := (1 - l) * coreScale r + l

theorem continuous_straight (hd : d.source = ball 0 1) :
    Continuous fun q : I × X => (warp d (straightScale q.1) (fun _ => 0) q.2).1 := by
  refine continuous_fst.comp (continuous_warp d hd straightScale (fun _ _ => 0) ?_
    continuous_const (fun l r hr => ?_) (fun _ _ _ => rfl) fun l r hr hr1 => ?_)
  · have h : Continuous fun q : I × ℝ => (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h).mul (continuous_coreScale.comp continuous_snd)).add h
  · rw [straightScale, coreScale_eq_one hr]
    ring
  · have hc := coreScale_mul_mem hr hr1
    have hl0 := l.2.1
    have hl1 : 0 ≤ 1 - (l : ℝ) := sub_nonneg.2 l.2.2
    have e : straightScale l r * r = (1 - l) * (coreScale r * r) + l * r := by
      rw [straightScale]
      ring
    have h0 : 0 ≤ straightScale l r * r := by
      rw [e]
      exact add_nonneg (mul_nonneg hl1 hc.1) (mul_nonneg hl0 hr)
    rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr, abs_of_nonneg h0, e]
    have h := convex_Iio (1 : ℝ) (x := coreScale r * r) hc.2 (y := r) hr1 (a := 1 - (l : ℝ))
      (b := (l : ℝ)) hl1 hl0 (by ring)
    exact h

omit [T2Space X] in
theorem straight_zero (x : X) :
    (warp d (straightScale 0) (fun _ => 0) x).1 = (coreMap d x).1 := by
  have e : straightScale 0 = coreScale := funext fun r => by
    change (1 - (0 : ℝ)) * coreScale r + 0 = _
    ring
  rw [e, coreMap]
  unfold warp
  split_ifs <;> rfl

omit [T2Space X] in
theorem straight_one (x : X) : (warp d (straightScale 1) (fun _ => 0) x).1 = x := by
  have e : ∀ r, straightScale 1 r = 1 := fun r => by
    change (1 - (1 : ℝ)) * coreScale r + 1 = _
    ring
  unfold warp
  split_ifs with h
  · change d (straightScale 1 ‖d.symm x‖ • d.symm x) = x
    rw [e, one_smul, d.right_inv h]
  · rfl

theorem continuous_coreMap (hd : d.source = ball 0 1) : Continuous (coreMap d) := by
  have h : Continuous fun q : Unit × X => warp d coreScale
      (fun r => neckDepth 1 (max r (1 / 2))) q.2 := by
    refine continuous_warp d hd (fun _ => coreScale) (fun _ r => neckDepth 1 (max r (1 / 2)))
      (continuous_coreScale.comp continuous_snd)
      (continuous_neckDepth.comp (continuous_const.prodMk
        (continuous_snd.max continuous_const)))
      (fun _ _ hr => coreScale_eq_one hr)
      (fun _ _ hr => neckDepth_eq_zero (hr.trans (le_max_left _ _))) fun _ r hr hr1 => ?_
    have h := coreScale_mul_mem hr hr1
    rw [← abs_of_nonneg hr, ← abs_mul, abs_of_nonneg hr, abs_of_nonneg h.1]
    exact h.2
  exact h.comp (continuous_const.prodMk continuous_id : Continuous fun x : X => ((), x))

omit [T2Space X] in
theorem neckMap_zero (x : X) : neckMap d 0 x = (x, 1) := by
  unfold neckMap warp
  split_ifs with h
  · rw [neckScale_zero, neckDepth_zero, one_smul, d.right_inv h, zero_div, sub_zero,
      projIcc_right]
    rfl
  · rfl

omit [T2Space X] in
theorem coreMap_of_le (hd : d.source = ball 0 1) {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ ≤ 13 / 20) : coreMap d (d z) = (d 0, projIcc 0 1 zero_le_one (3 / 4)) := by
  have hzs : z ∈ d.source := by
    rw [hd, mem_ball_zero_iff]
    exact hz.trans_lt (by norm_num)
  have h := neck_core (r := max ‖z‖ (1 / 2)) (le_trans (by norm_num) (le_max_right _ _))
    (max_le hz (by norm_num))
  rw [coreMap, warp_apply d _ _ hzs, coreScale_eq_zero hz, zero_smul, h.2]
  norm_num

omit [T2Space X] in
theorem neckMap_one_eq_coreMap {x : X} (hx : ∀ z ∈ d.source, ‖z‖ < 7 / 20 → d z ≠ x) :
    neckMap d 1 x = coreMap d x := by
  by_cases h : x ∈ d.target
  · have h35 : 7 / 20 ≤ ‖d.symm x‖ := le_of_not_gt fun c =>
      hx _ (d.map_target h) c (d.right_inv h)
    unfold neckMap coreMap
    rw [warp, warp, ite_eq_left h, ite_eq_left h]
    rcases le_total (1 / 2) ‖d.symm x‖ with c | c
    · rw [coreScale, max_eq_left c]
    · have a := neck_core h35 (c.trans (by norm_num))
      have b := neck_core (r := 1 / 2) (by norm_num) (by norm_num)
      rw [coreScale, max_eq_right c, a.1, b.1, a.2, b.2]
  · unfold neckMap coreMap
    rw [warp_of_notMem d _ _ h, warp_of_notMem d _ _ h]

omit [T2Space X] in
theorem warp_ne_center (hd : d.source = ball 0 1) {m τ : ℝ → ℝ} {x : X}
    (hτ : ∀ r, 0 ≤ r → r < 1 → 0 ≤ τ r) (hx : x = d 0 → τ 0 ≠ 0)
    (hm : ∀ r, 0 < r → r < 1 → τ r = 0 → m r ≠ 0 ∧ |m r| * r < 1) :
    warp d m τ x ≠ (d 0, 1) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ d.source := by
    rw [hd]
    exact mem_ball_self one_pos
  intro e
  by_cases h : x ∈ d.target
  · have hz := d.map_target h
    have hz1 : ‖d.symm x‖ < 1 := by rwa [hd, mem_ball_zero_iff] at hz
    rw [warp, ite_eq_left h] at e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have ht : τ ‖d.symm x‖ = 0 := by
      have h1 := hτ _ (norm_nonneg _) hz1
      by_contra c
      have h2 : 1 - τ ‖d.symm x‖ / 2 < 1 := by
        have := lt_of_le_of_ne h1 (Ne.symm c)
        linarith
      have h3 := congrArg Subtype.val e2
      rw [coe_projIcc] at h3
      exact (max_lt one_pos (min_lt_of_right_lt h2)).ne h3
    rcases (norm_nonneg (d.symm x)).eq_or_lt with c | c
    · have hxc : x = d 0 := by
        rw [← d.right_inv h, norm_eq_zero.1 c.symm]
      apply hx hxc
      rwa [← c] at ht
    · obtain ⟨hm0, hm1⟩ := hm _ c hz1 ht
      have hin : m ‖d.symm x‖ • d.symm x ∈ d.source := by
        rw [hd, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        exact hm1
      have h4 := d.injOn hin h0 e1
      rcases smul_eq_zero.1 h4 with h5 | h5
      · exact hm0 h5
      · rw [h5, norm_zero] at c
        exact lt_irrefl _ c
  · rw [warp_of_notMem d _ _ h] at e
    have e1 : x = d 0 := congrArg Prod.fst e
    exact h (e1.symm ▸ d.map_source h0)

theorem neck_regular {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : neckDepth s r = 0) : neckScale s r ≠ 0 ∧ |neckScale s r| * r < 1 := by
  have hρ := neckRadius_mem hs hr hr1
  have hsin : Real.sin (neckTurn s r) = 0 := (mul_eq_zero.1 h).resolve_left hρ.1.ne'
  have hθ := neckTurn_mem (r := r) hs
  have h0 : neckTurn s r = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])).1 hsin
  have hm := neckScale_mul s r
  rw [h0, Real.cos_zero, mul_one] at hm
  have hb := neckScale_mul_mem hs hr.le hr1
  refine ⟨fun c => ?_, ?_⟩
  · rw [c, zero_mul] at hm
    exact hρ.1.ne hm
  · rw [← abs_of_nonneg hr.le, ← abs_mul, abs_of_nonneg hr.le, abs_of_nonneg hb.1]
    exact hb.2

omit [T2Space X] in
theorem neckMap_ne_center (hd : d.source = ball 0 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : X}
    (hx : x ≠ d 0) : neckMap d s x ≠ (d 0, 1) :=
  warp_ne_center d hd (fun _ hr hr1 => (neckDepth_mem hs hr hr1).1) (fun e => absurd e hx)
    fun _ hr hr1 h => neck_regular hs hr hr1 h

omit [T2Space X] in
theorem coreMap_ne_center (hd : d.source = ball 0 1) (x : X) : coreMap d x ≠ (d 0, 1) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmax : ∀ r : ℝ, r < 1 → 0 < max r (1 / 2) ∧ max r (1 / 2) < 1 := fun r hr =>
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hr (by norm_num)⟩
  refine warp_ne_center d hd (fun r _ hr1 => ?_) (fun _ => ?_) fun r hr hr1 h => ?_
  · exact (neckDepth_mem h1 (hmax r hr1).1.le (hmax r hr1).2).1
  · have h := (neck_core (r := max (0 : ℝ) (1 / 2)) (by norm_num) (by norm_num)).2
    rw [h]
    norm_num
  · rcases le_total r (1 / 2) with c | c
    · rw [max_eq_right c, (neck_core (by norm_num) (by norm_num)).2] at h
      norm_num at h
    · rw [max_eq_left c] at h
      rw [coreScale, max_eq_left c]
      exact neck_regular h1 hr hr1 h

end Side

end Novikov.HomotopySphere
