module

public import Novikov.Fibering.ChapterII.PontryaginThom
public import Novikov.LefschetzDuality.Connelly
public import Novikov.LefschetzDuality.Interior
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter unitInterval
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.Fibering

universe u

variable {k : ℕ}

structure LevelBox (G : (Fin (k + 1) → ℝ) → ℝ) (c : Fin (k + 1) → ℝ) where
  axis : Fin (k + 1)
  sign : ℝ
  sign_sq : sign * sign = 1
  size : ℝ
  size_pos : 0 < size
  tangential : axis.val ≠ 0 ∨ size < c axis
  side : ℝ
  side_pos : 0 < side
  side_le : side ≤ size
  level : ℝ
  level_pos : 0 < level
  continuousOn : ContinuousOn G {w | (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) ∧
    ∀ i, |w i - c i| ≤ size}
  strictMono : ∀ w : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) →
    (∀ i, i ≠ axis → |w i - c i| ≤ size) →
    StrictMonoOn (fun a => sign * G (update w axis a)) (Icc (c axis - size) (c axis + size))
  low : ∀ w : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) →
    (∀ i, i ≠ axis → |w i - c i| ≤ side) →
    sign * G (update w axis (c axis - size)) < -level
  high : ∀ w : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) →
    (∀ i, i ≠ axis → |w i - c i| ≤ side) →
    level < sign * G (update w axis (c axis + size))

lemma exists_levelBox {G : (Fin (k + 1) → ℝ) → ℝ} {c : Fin (k + 1) → ℝ}
    (hc : ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ c i) (hG0 : G c = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ContDiffOn ℝ 1 G {w | (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) ∧
      ∀ i, |w i - c i| ≤ ρ})
    (j : Fin (k + 1)) (hj : j.val ≠ 0 ∨ ρ < c j)
    (hd : fderivWithin ℝ G {w | (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) ∧
      ∀ i, |w i - c i| ≤ ρ} c (Pi.single j 1) ≠ 0) :
    ∃ b : LevelBox G c, b.size ≤ ρ ∧ b.axis = j := by
  set D : Set (Fin (k + 1) → ℝ) := {w | (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) ∧
    ∀ i, |w i - c i| ≤ ρ} with hD
  have hcD : c ∈ D := ⟨hc, fun i => by rw [sub_self, abs_zero]; exact hρ.le⟩
  have hconv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i hi => add_nonneg (mul_nonneg ha (hx.1 i hi)) (mul_nonneg hb (hy.1 i hi)),
      fun i => ?_⟩
    have e : (a • x + b • y) i - c i = a * (x i - c i) + b * (y i - c i) := by
      change a * x i + b * y i - c i = _
      linear_combination (c i) * hab
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc a * |x i - c i| + b * |y i - c i| ≤ a * ρ + b * ρ :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
            (mul_le_mul_of_nonneg_left (hy.2 i) hb)
      _ = ρ := by rw [← add_mul, hab, one_mul]
  have hint : (interior D).Nonempty := by
    let p : Fin (k + 1) → ℝ := fun i => c i + ρ / 2
    refine ⟨p, mem_interior.mpr ⟨univ.pi fun i => Ioo (c i) (c i + ρ), fun w hw => ?_,
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, fun i _ => ⟨?_, ?_⟩⟩⟩
    · refine ⟨fun i hi => (hc i hi).trans (hw i (mem_univ i)).1.le, fun i => ?_⟩
      have h := hw i (mem_univ i)
      rw [abs_of_nonneg (sub_nonneg.mpr h.1.le)]
      linarith [h.2]
    · exact lt_add_of_pos_right _ (by positivity)
    · exact add_lt_add_right (by linarith) _
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_convex hconv hint
  have hder : ContinuousOn (fun w => fderivWithin ℝ G D w (Pi.single j 1)) D :=
    (hG.continuousOn_fderivWithin hu le_rfl).clm_apply continuousOn_const
  obtain ⟨κ, hκ, hpos⟩ : ∃ κ : ℝ, κ * κ = 1 ∧
      0 < κ * fderivWithin ℝ G D c (Pi.single j 1) := by
    rcases lt_or_gt_of_ne hd with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, one_mul 1, by linarith⟩
  have hev : ∀ᶠ w in 𝓝[D] c, 0 < κ * fderivWithin ℝ G D w (Pi.single j 1) :=
    ((hder c hcD).const_mul κ).eventually_const_lt hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set ε := min (δ / 2) ρ with hε
  have hε0 : 0 < ε := lt_min (by positivity) hρ
  set Q : Set (Fin (k + 1) → ℝ) := {w | (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) ∧
    ∀ i, |w i - c i| ≤ ε} with hQ
  have hQD : Q ⊆ D := fun w hw => ⟨hw.1, fun i => (hw.2 i).trans (min_le_right _ _)⟩
  have hQpos : ∀ w ∈ Q, 0 < κ * fderivWithin ℝ G D w (Pi.single j 1) := by
    intro w hw
    refine hball ⟨?_, hQD hw⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq]
    exact ((hw.2 i).trans (min_le_left _ _)).trans_lt (by linarith)
  have hupdate : ∀ w : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) →
      (∀ i, i ≠ j → |w i - c i| ≤ ε) → ∀ a ∈ Icc (c j - ε) (c j + ε), update w j a ∈ Q := by
    intro w hw hwc a ha
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · by_cases hij : i = j
      · subst hij
        rw [update_self]
        have h := hj.resolve_left (not_not_intro hi)
        linarith [ha.1, min_le_right (δ / 2) ρ]
      · rw [update_of_ne hij]
        exact hw i hi
    · by_cases hij : i = j
      · subst hij
        rw [update_self, abs_le]
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      · rw [update_of_ne hij]
        exact hwc i hij
  have hmono : ∀ w : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) →
      (∀ i, i ≠ j → |w i - c i| ≤ ε) →
      StrictMonoOn (fun a => κ * G (update w j a)) (Icc (c j - ε) (c j + ε)) := by
    intro w hw hwc
    have hmap : MapsTo (fun a => update w j a) (Icc (c j - ε) (c j + ε)) D :=
      fun a ha => hQD (hupdate w hw hwc a ha)
    have hcont : ContinuousOn (fun a => κ * G (update w j a)) (Icc (c j - ε) (c j + ε)) :=
      (hG.continuousOn.comp (continuous_const.update j continuous_id).continuousOn
        hmap).const_mul κ
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun a ha => ?_
    rw [interior_Icc] at ha
    have haI : a ∈ Icc (c j - ε) (c j + ε) := Ioo_subset_Icc_self ha
    have h1 : HasFDerivWithinAt G (fderivWithin ℝ G D (update w j a)) D (update w j a) :=
      (hG.differentiableOn one_ne_zero _ (hmap haI)).hasFDerivWithinAt
    have h2 := (h1.comp_hasDerivWithinAt a (hasDerivAt_update w j a).hasDerivWithinAt
      hmap).hasDerivAt (Icc_mem_nhds ha.1 ha.2)
    have h3 : HasDerivAt (fun a => κ * G (update w j a))
        (κ * fderivWithin ℝ G D (update w j a) (Pi.single j 1)) a := h2.const_mul κ
    rw [h3.deriv]
    exact hQpos _ (hupdate w hw hwc a haI)
  have hcj : ∀ a ∈ Icc (c j - ε) (c j + ε), update c j a ∈ Q := fun a ha =>
    hupdate c hc (fun i _ => by rw [sub_self, abs_zero]; exact hε0.le) a ha
  have hm := hmono c hc (fun i _ => by rw [sub_self, abs_zero]; exact hε0.le)
  have hmid : c j ∈ Icc (c j - ε) (c j + ε) := ⟨by linarith, by linarith⟩
  have hlow : κ * G (update c j (c j - ε)) < 0 := by
    have h := hm (left_mem_Icc.mpr (by linarith)) hmid (by linarith)
    simp only [update_eq_self, hG0, mul_zero] at h
    exact h
  have hhigh : 0 < κ * G (update c j (c j + ε)) := by
    have h := hm hmid (right_mem_Icc.mpr (by linarith)) (by linarith)
    simp only [update_eq_self, hG0, mul_zero] at h
    exact h
  set r := min (-(κ * G (update c j (c j - ε)))) (κ * G (update c j (c j + ε))) / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < min (-(κ * G (update c j (c j - ε)))) (κ * G (update c j (c j + ε))) :=
      lt_min (by linarith) hhigh
    positivity
  have hnear : ∀ a ∈ Icc (c j - ε) (c j + ε), ∀ᶠ w in 𝓝[{w : Fin (k + 1) → ℝ |
      ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i}] c,
      (∀ i, i ≠ j → |w i - c i| ≤ ε) →
        |κ * G (update w j a) - κ * G (update c j a)| < r := by
    intro a ha
    have h1 := (hG.continuousOn _ (hQD (hcj a ha)))
    have h2 := Metric.continuousWithinAt_iff.mp h1 r hr0
    obtain ⟨η, hη, h⟩ := h2
    refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη, fun w hw hwc => ?_⟩
    have hwQ := hupdate w hw.2 hwc a ha
    have hdist : dist (update w j a) (update c j a) < η := by
      refine (dist_pi_lt_iff hη).mpr fun i => ?_
      by_cases hij : i = j
      · subst hij
        rw [update_self, update_self, dist_self]
        exact hη
      · rw [update_of_ne hij, update_of_ne hij]
        exact ((dist_le_pi_dist w c i).trans_lt hw.1)
    have h3 := h (hQD hwQ) hdist
    rw [Real.dist_eq] at h3
    rw [← mul_sub, abs_mul]
    have hκ1 : |κ| = 1 := by
      have h4 : |κ| * |κ| = 1 := by rw [← abs_mul, hκ, abs_one]
      nlinarith [abs_nonneg κ]
    rwa [hκ1, one_mul]
  have h1 := hnear (c j - ε) (left_mem_Icc.mpr (by linarith))
  have h2 := hnear (c j + ε) (right_mem_Icc.mpr (by linarith))
  obtain ⟨η, hη, h⟩ := Metric.mem_nhdsWithin_iff.mp (h1.and h2)
  set ε' := min (η / 2) ε with hε'
  have hε'0 : 0 < ε' := lt_min (by positivity) hε0
  have hside : ∀ w : Fin (k + 1) → ℝ, (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) →
      (∀ i, i ≠ j → |w i - c i| ≤ ε') →
      |κ * G (update w j (c j - ε)) - κ * G (update c j (c j - ε))| < r ∧
        |κ * G (update w j (c j + ε)) - κ * G (update c j (c j + ε))| < r := by
    intro w hw hwc
    have hwc' : ∀ i, i ≠ j → |w i - c i| ≤ ε := fun i hi => (hwc i hi).trans (min_le_right _ _)
    set w' := update w j (c j) with hw'
    have hw'0 : ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w' i := fun i hi => by
      by_cases hij : i = j
      · subst hij
        rw [hw', update_self]
        exact hc i hi
      · rw [hw', update_of_ne hij]
        exact hw i hi
    have hw'd : dist w' c < η := by
      refine (dist_pi_lt_iff hη).mpr fun i => ?_
      by_cases hij : i = j
      · subst hij
        rw [hw', update_self, dist_self]
        exact hη
      · rw [hw', update_of_ne hij, Real.dist_eq]
        exact ((hwc i hij).trans (min_le_left _ _)).trans_lt (by linarith)
    have h3 := h ⟨hw'd, hw'0⟩
    have hw'c : ∀ i, i ≠ j → |w' i - c i| ≤ ε := fun i hi => by
      rw [hw', update_of_ne hi]
      exact hwc' i hi
    have h4 := h3.1 hw'c
    have h5 := h3.2 hw'c
    rw [hw', update_idem] at h4 h5
    exact ⟨h4, h5⟩
  have hr1 : r ≤ -(κ * G (update c j (c j - ε))) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hr2 : r ≤ κ * G (update c j (c j + ε)) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have htan : j.val ≠ 0 ∨ ε < c j := hj.imp id fun h => (min_le_right _ _).trans_lt h
  refine ⟨⟨j, κ, hκ, ε, hε0, htan, ε', hε'0, min_le_right _ _, r, hr0,
    (hG.continuousOn.mono hQD), hmono, fun w hw hwc => ?_, fun w hw hwc => ?_⟩,
    min_le_right _ _, rfl⟩
  · have h6 := (abs_lt.mp (hside w hw hwc).1).2
    change κ * G (update w j (c j - ε)) < -r
    linarith
  · have h6 := (abs_lt.mp (hside w hw hwc).2).1
    change r < κ * G (update w j (c j + ε))
    linarith

namespace LevelBox

variable {G : (Fin (k + 1) → ℝ) → ℝ} {c : Fin (k + 1) → ℝ} (b : LevelBox G c)

def box : Set (Fin (k + 1) → ℝ) :=
  {w | (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) ∧ (∀ i, |w i - c i| ≤ b.size) ∧
    ∀ i, i ≠ b.axis → |w i - c i| ≤ b.side}

def flatten (w : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ := update w b.axis (c b.axis)

def radius (w : Fin (k + 1) → ℝ) : ℝ := dist (b.flatten w) c

lemma continuous_flatten : Continuous b.flatten := continuous_id.update b.axis continuous_const

lemma continuous_radius : Continuous b.radius := b.continuous_flatten.dist continuous_const

lemma radius_flatten (w : Fin (k + 1) → ℝ) : b.radius (b.flatten w) = b.radius w := by
  rw [radius, radius, flatten, flatten, update_idem]

lemma abs_le_radius (w : Fin (k + 1) → ℝ) {i : Fin (k + 1)} (hi : i ≠ b.axis) :
    |w i - c i| ≤ b.radius w := by
  have h := dist_le_pi_dist (b.flatten w) c i
  rwa [flatten, update_of_ne hi, Real.dist_eq] at h

lemma isClosed_box : IsClosed b.box := by
  have h1 : IsClosed {w : Fin (k + 1) → ℝ | ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {w : Fin (k + 1) → ℝ | ∀ i, |w i - c i| ≤ b.size} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const
  have h3 : IsClosed {w : Fin (k + 1) → ℝ | ∀ i, i ≠ b.axis → |w i - c i| ≤ b.side} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).sub continuous_const).abs continuous_const
  exact h1.inter (h2.inter h3)

lemma isCompact_box : IsCompact b.box := by
  refine (isCompact_closedBall c b.size).of_isClosed_subset b.isClosed_box fun w hw => ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff b.size_pos.le]
  exact fun i => (Real.dist_eq _ _).trans_le (hw.2.1 i)

lemma box_subset : b.box ⊆ {w | (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) ∧
    ∀ i, |w i - c i| ≤ b.size} := fun _ hw => ⟨hw.1, hw.2.1⟩

lemma axis_mem (w : Fin (k + 1) → ℝ) (hw : w ∈ b.box) :
    w b.axis ∈ Icc (c b.axis - b.size) (c b.axis + b.size) := by
  have h := abs_le.mp (hw.2.1 b.axis)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma injOn_pair : InjOn (fun w => (b.flatten w, G w)) b.box := by
  intro w hw w' hw' h
  have h1 := congrArg Prod.fst h
  have h2 : G w = G w' := congrArg Prod.snd h
  change b.flatten w = b.flatten w' at h1
  have e : w' = update w b.axis (w' b.axis) := by
    funext i
    by_cases hi : i = b.axis
    · subst hi
      rw [update_self]
    · rw [update_of_ne hi]
      have := congrFun h1 i
      rw [flatten, flatten, update_of_ne hi, update_of_ne hi] at this
      exact this.symm
  have hm := b.strictMono w hw.1 fun i _ => hw.2.1 i
  have h3 : w b.axis = w' b.axis := by
    refine hm.injOn (b.axis_mem w hw) (b.axis_mem w' hw') ?_
    rw [update_eq_self, ← e, h2]
  rw [e, ← h3, update_eq_self]

lemma continuousOn_pair : ContinuousOn (fun w => (b.flatten w, G w)) b.box :=
  b.continuous_flatten.continuousOn.prodMk (b.continuousOn.mono b.box_subset)

lemma exists_root (w : Fin (k + 1) → ℝ) (hw : ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i)
    (hr : b.radius w ≤ b.side) (t : ℝ) (ht : |t| ≤ b.level) :
    ∃ w' ∈ b.box, b.flatten w' = b.flatten w ∧ G w' = t := by
  have hside : ∀ i, i ≠ b.axis → |w i - c i| ≤ b.side := fun i hi =>
    (b.abs_le_radius w hi).trans hr
  have hbox : ∀ a ∈ Icc (c b.axis - b.size) (c b.axis + b.size), update w b.axis a ∈ b.box := by
    intro a ha
    refine ⟨fun i hi => ?_, fun i => ?_, fun i hi => ?_⟩
    · by_cases h : i = b.axis
      · subst h
        rw [update_self]
        have h' := b.tangential.resolve_left (not_not_intro hi)
        linarith [ha.1]
      · rw [update_of_ne h]
        exact hw i hi
    · by_cases h : i = b.axis
      · subst h
        rw [update_self, abs_le]
        exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
      · rw [update_of_ne h]
        exact (hside i h).trans b.side_le
    · rw [update_of_ne hi]
      exact hside i hi
  have hcont : ContinuousOn (fun a => b.sign * G (update w b.axis a))
      (Icc (c b.axis - b.size) (c b.axis + b.size)) :=
    ((b.continuousOn.mono b.box_subset).comp
      (continuous_const.update b.axis continuous_id).continuousOn hbox).const_mul _
  have hab : c b.axis - b.size ≤ c b.axis + b.size := by linarith [b.size_pos]
  have h1 : |b.sign| = 1 := by
    have h2 : |b.sign| * |b.sign| = 1 := by rw [← abs_mul, b.sign_sq, abs_one]
    nlinarith [abs_nonneg b.sign]
  have htb : -b.level ≤ b.sign * t ∧ b.sign * t ≤ b.level := by
    refine abs_le.mp ?_
    rwa [abs_mul, h1, one_mul]
  obtain ⟨a, ha, h⟩ := intermediate_value_Icc hab hcont
    ⟨(b.low w hw hside).le.trans htb.1, htb.2.trans (b.high w hw hside).le⟩
  change b.sign * G (update w b.axis a) = b.sign * t at h
  refine ⟨update w b.axis a, hbox a ha, ?_, ?_⟩
  · rw [flatten, flatten, update_idem]
  · have h0 : b.sign ≠ 0 := fun e => by
      have h1 := b.sign_sq
      rw [e, mul_zero] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ h0 h

lemma axis_interior {w : Fin (k + 1) → ℝ} (hw : w ∈ b.box) (hG : |G w| < b.level) :
    |w b.axis - c b.axis| < b.size := by
  have hside : ∀ i, i ≠ b.axis → |w i - c i| ≤ b.side := hw.2.2
  have h1 : |b.sign| = 1 := by
    have h2 : |b.sign| * |b.sign| = 1 := by rw [← abs_mul, b.sign_sq, abs_one]
    nlinarith [abs_nonneg b.sign]
  have h2 : |b.sign * G w| < b.level := by rwa [abs_mul, h1, one_mul]
  have h3 := abs_lt.mp h2
  refine lt_of_le_of_ne (hw.2.1 b.axis) fun h => ?_
  rcases (abs_eq b.size_pos.le).mp h with h4 | h4
  · have e : update w b.axis (c b.axis + b.size) = w := by
      have e1 : w b.axis = c b.axis + b.size := by linarith
      rw [← e1, update_eq_self]
    have := b.high w hw.1 hside
    rw [e] at this
    linarith [h3.2]
  · have e : update w b.axis (c b.axis - b.size) = w := by
      have e1 : w b.axis = c b.axis - b.size := by linarith
      rw [← e1, update_eq_self]
    have := b.low w hw.1 hside
    rw [e] at this
    linarith [h3.1]

def base : Set ((Fin (k + 1) → ℝ) × ℝ) :=
  (fun w => (b.flatten w, G w)) '' b.box

lemma exists_solve : ∃ solve : C(b.base, Fin (k + 1) → ℝ), ∀ z, solve z ∈ b.box ∧
    (b.flatten (solve z), G (solve z)) = z.1 := by
  have : CompactSpace b.box := isCompact_iff_compactSpace.mp b.isCompact_box
  let f : b.box → b.base := fun w => ⟨(b.flatten w.1, G w.1), w.1, w.2, rfl⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp b.continuousOn_pair).subtype_mk _
  have hbij : Bijective f := by
    refine ⟨fun x y h => Subtype.ext (b.injOn_pair x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  let e : b.box ≃ₜ b.base := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f hbij) hf
  refine ⟨⟨fun z => (e.symm z).1, continuous_subtype_val.comp e.symm.continuous⟩, fun z => ?_⟩
  exact ⟨(e.symm z).2, congrArg Subtype.val (e.apply_symm_apply z)⟩

end LevelBox

lemma mfderiv_angle_ne_zero {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → Circle} (hg : ContMDiff J (𝓡 1) ∞ g) {x : N}
    (h : Surjective (mfderiv J (𝓡 1) g x)) :
    mfderiv J 𝓘(ℝ) (ChapterII.angle g (g x)) x ≠ 0 := by
  intro h0
  have hD : ChapterII.angleDomain g (g x) ∈ 𝓝 x :=
    (ChapterII.isOpen_angleDomain hg.continuous _).mem_nhds (ChapterII.mem_angleDomain g x)
  have ha : MDifferentiableAt J 𝓘(ℝ) (ChapterII.angle g (g x)) x :=
    ((ChapterII.contMDiffOn_angle hg (g x)).contMDiffAt hD).mdifferentiableAt (by simp)
  have he : g = (fun t : ℝ => g x * Circle.exp t) ∘ ChapterII.angle g (g x) :=
    funext fun y => ChapterII.eq_mul_exp_angle g (g x) y
  have hm : MDifferentiable 𝓘(ℝ) (𝓡 1) fun t : ℝ => g x * Circle.exp t :=
    ((contMDiff_const (c := g x)).mul contMDiff_circleExp).mdifferentiable (n := ∞) (by simp)
  have hc := mfderiv_comp x (hm _) ha
  rw [← he, h0, ContinuousLinearMap.comp_zero] at hc
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 1), v ≠ 0 :=
    exists_ne 0
  obtain ⟨u, hu⟩ := h v
  rw [hc] at hu
  exact hv hu.symm

lemma exists_partial_ne_zero {m : ℕ} {L : (Fin m → ℝ) →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ j, L (Pi.single j 1) ≠ 0 := by
  by_contra h
  push Not at h
  refine hL (ContinuousLinearMap.ext fun v => ?_)
  have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hv, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, h j, smul_zero]

section Deformation

variable {M : CompactManifold.{0} (manifoldModel (k + 1))}

lemma range_manifoldModel (m : ℕ) : range (manifoldModel m) =
    {v : Fin m → ℝ | ∀ i : Fin m, i.val = 0 → 0 ≤ v i} := by
  ext v
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨v, h⟩, rfl⟩⟩

lemma exists_fibreBox {B : CompactManifold.{0} (closedModel k)} (β : BoundaryParametrization B M)
    (g : C(M, Circle)) (hg : ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g)
    (hreg : ∀ x, g x = 1 → Surjective (mfderiv (manifoldModel (k + 1)) (𝓡 1) g x))
    (hbreg : ∀ b, g (β b) = 1 → Surjective (mfderiv (closedModel k) (𝓡 1) (g ∘ β) b))
    (x : M) (hx : g x = 1) :
    ∃ b : LevelBox (ChapterII.angle g 1 ∘ (extChartAt (manifoldModel (k + 1)) x).symm)
        (extChartAt (manifoldModel (k + 1)) x x),
      b.box ⊆ (extChartAt (manifoldModel (k + 1)) x).target ∧
        b.box ⊆ (extChartAt (manifoldModel (k + 1)) x).symm ⁻¹' ChapterII.angleDomain g 1 := by
  set J := manifoldModel (k + 1) with hI
  set φ := extChartAt J x with hφ
  set c := φ x with hc
  set G := ChapterII.angle g 1 ∘ φ.symm with hG
  have hrange : range J = {v | ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ v i} :=
    range_manifoldModel (k + 1)
  have hcsrc : x ∈ φ.source := mem_extChartAt_source x
  have hcr : c ∈ range J := mem_range_self _
  have hc0 : ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ c i := by
    rw [hrange] at hcr
    exact hcr
  have hxD : x ∈ ChapterII.angleDomain g 1 := hx ▸ ChapterII.mem_angleDomain g x
  have hGc : G c = 0 := by
    change ChapterII.angle g 1 (φ.symm (φ x)) = 0
    rw [φ.left_inv hcsrc, ChapterII.angle, hx, inv_one, one_mul, Circle.coe_one, Complex.arg_one]
  have hO : φ.target ∩ φ.symm ⁻¹' ChapterII.angleDomain g 1 ∈ 𝓝[range J] c := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin x) ?_
    have h1 : ContinuousWithinAt φ.symm (range J) c :=
      (continuousAt_extChartAt_symm x).continuousWithinAt
    exact h1.preimage_mem_nhdsWithin (by
      rw [hc, φ.left_inv hcsrc]
      exact (ChapterII.isOpen_angleDomain g.continuous 1).mem_nhds hxD)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.mp hO
  obtain ⟨ρ, hρ, hρη, hρc⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < η ∧
      ∀ i : Fin (k + 1), i.val = 0 → 0 < c i → ρ < c i := by
    by_cases h : 0 < c 0
    · refine ⟨min (η / 2) (c 0 / 2), lt_min (by positivity) (by positivity),
        (min_le_left _ _).trans_lt (by linarith), fun i hi hci => ?_⟩
      have e : i = 0 := Fin.ext hi
      rw [e]
      exact (min_le_right _ _).trans_lt (by linarith)
    · refine ⟨η / 2, by positivity, by linarith, fun i hi hci => ?_⟩
      have e : i = 0 := Fin.ext hi
      exact absurd (e ▸ hci) h
  set D : Set (Fin (k + 1) → ℝ) := {w | (∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i) ∧
    ∀ i, |w i - c i| ≤ ρ} with hD
  have hDsub : D ⊆ φ.target ∩ φ.symm ⁻¹' ChapterII.angleDomain g 1 := by
    intro w hw
    refine hball ⟨?_, by rw [hrange]; exact hw.1⟩
    rw [Metric.mem_ball]
    refine lt_of_le_of_lt ((dist_pi_le_iff hρ.le).mpr fun i => ?_) hρη
    exact (Real.dist_eq _ _).trans_le (hw.2 i)
  have hGD : ContDiffOn ℝ 1 G D := by
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) 𝓘(ℝ) ∞ G D :=
      (ChapterII.contMDiffOn_angle hg 1).comp ((contMDiffOn_extChartAt_symm x).mono
        fun w hw => (hDsub hw).1) fun w hw => (hDsub hw).2
    exact (contMDiffOn_iff_contDiffOn.mp h1).of_le (by exact_mod_cast le_top)
  have hcD : c ∈ D := ⟨hc0, fun i => by rw [sub_self, abs_zero]; exact hρ.le⟩
  have hDrange : D ⊆ range J := fun w hw => by
    rw [hrange]
    exact hw.1
  have hDnhds : D ∈ 𝓝[range J] c := by
    refine Metric.mem_nhdsWithin_iff.mpr ⟨ρ, hρ, fun w hw => ⟨?_, fun i => ?_⟩⟩
    · rw [hrange] at hw
      exact hw.2
    · rw [← Real.dist_eq]
      exact (dist_le_pi_dist w c i).trans (le_of_lt hw.1)
  have huniq : UniqueDiffWithinAt ℝ D c := by
    have h1 : UniqueDiffWithinAt ℝ (range J) c := J.uniqueDiffOn c hcr
    have h2 : 𝓝[D] c = 𝓝[range J] c :=
      le_antisymm (nhdsWithin_mono c hDrange) (le_inf inf_le_left (le_principal_iff.mpr hDnhds))
    rw [uniqueDiffWithinAt_iff] at h1 ⊢
    refine ⟨?_, subset_closure hcD⟩
    rw [tangentConeAt_congr h2]
    exact h1.1
  have hsur : Surjective (mfderiv J (𝓡 1) g x) := hreg x hx
  have hne := mfderiv_angle_ne_zero hg hsur
  rw [hx] at hne
  have hxa : MDifferentiableAt J 𝓘(ℝ) (ChapterII.angle g 1) x :=
    ((ChapterII.contMDiffOn_angle hg 1).contMDiffAt
      ((ChapterII.isOpen_angleDomain g.continuous 1).mem_nhds hxD)).mdifferentiableAt (by simp)
  have hGdiff : DifferentiableWithinAt ℝ G (range J) c := hxa.differentiableWithinAt_writtenInExtChartAt
  have hfd : fderivWithin ℝ G D c = fderivWithin ℝ G (range J) c :=
    fderivWithin_subset hDrange huniq hGdiff
  have hG0 : fderivWithin ℝ G D c ≠ 0 := by
    intro h0
    refine hne ?_
    rw [hxa.mfderiv]
    have h1 : fderivWithin ℝ (writtenInExtChartAt J 𝓘(ℝ) x (ChapterII.angle g 1)) (range J)
        (extChartAt J x x) = 0 := hfd.symm.trans h0
    rw [h1, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  obtain ⟨j, hj, hd⟩ : ∃ j : Fin (k + 1), (j.val ≠ 0 ∨ ρ < c j) ∧
      fderivWithin ℝ G D c (Pi.single j 1) ≠ 0 := by
    by_cases hint : 0 < c 0
    · obtain ⟨j, hj⟩ := exists_partial_ne_zero hG0
      refine ⟨j, ?_, hj⟩
      by_cases h : j.val = 0
      · have e : j = 0 := Fin.ext h
        exact .inr (hρc j h (e ▸ hint))
      · exact .inl h
    · have hc00 : c 0 = 0 := le_antisymm (not_lt.mp hint) (hc0 0 rfl)
      have hxb : J.IsBoundaryPoint x := by
        rw [J.isBoundaryPoint_iff, ← hφ, ← hc, hrange]
        refine ⟨subset_closure (hc ▸ hrange ▸ hcr), fun h => ?_⟩
        obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp isOpen_interior c h
        have h1 : update c 0 (-(ε / 2)) ∈ Metric.ball c ε := by
          rw [Metric.mem_ball, dist_pi_lt_iff hε]
          intro i
          by_cases hi : i = 0
          · subst hi
            rw [update_self, hc00, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
            linarith
          · rw [update_of_ne hi, dist_self]
            exact hε
        have h2 := interior_subset (h h1) 0 rfl
        rw [update_self] at h2
        linarith
      have hxβ : x ∈ range β.toFun := by
        rw [β.range_eq]
        exact hxb
      obtain ⟨b, rfl⟩ := hxβ
      have hex : ∃ j : Fin (k + 1), j.val ≠ 0 ∧ fderivWithin ℝ G D c (Pi.single j 1) ≠ 0 := by
        by_contra hall
        push Not at hall
        have hβs : ContMDiff (closedModel k) J ∞ β.toFun := β.isSmoothEmbedding.contMDiff
        have hbsur : Surjective (mfderiv (closedModel k) (𝓡 1) (g ∘ β) b) := hbreg b hx
        have hne' := mfderiv_angle_ne_zero (hg.comp hβs) hbsur
        rw [show (g ∘ β.toFun) b = 1 from hx] at hne'
        set ψ := extChartAt (closedModel k) b with hψ
        set γ : (Fin k → ℝ) → (Fin (k + 1) → ℝ) := fun u => φ (β (ψ.symm u)) with hγ
        have hγb : β (ψ.symm (ψ b)) = β b := by rw [ψ.left_inv (mem_extChartAt_source b)]
        have hγc : γ (ψ b) = c := by
          change φ (β (ψ.symm (ψ b))) = φ (β b)
          rw [hγb]
        have hψc : ContinuousAt ψ.symm (ψ b) :=
          continuousAt_extChartAt_symm b
        have hsrc : ∀ᶠ u in 𝓝 (ψ b), β (ψ.symm u) ∈ φ.source := by
          have h1 : ContinuousAt (fun u => β.toFun (ψ.symm u)) (ψ b) :=
            hβs.continuous.continuousAt.comp hψc
          exact h1.preimage_mem_nhds (by
            rw [hγb]
            exact (isOpen_extChartAt_source (β b)).mem_nhds hcsrc)
        have hγd : DifferentiableAt ℝ γ (ψ b) := by
          have h1 : ContMDiffAt (closedModel k) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
              (fun y => φ (β y)) b :=
            (contMDiffAt_extChartAt (x := β b)).comp b hβs.contMDiffAt
          have h2 := (h1.mdifferentiableAt (by simp)).differentiableWithinAt_writtenInExtChartAt
          exact h2.differentiableAt (by simp)
        have hγ0 : ∀ᶠ u in 𝓝 (ψ b), γ u 0 = 0 := by
          filter_upwards [hsrc] with u hu
          have h1 : J.IsBoundaryPoint (β (ψ.symm u)) := by
            have h2 : β (ψ.symm u) ∈ range β.toFun := mem_range_self _
            rwa [β.range_eq] at h2
          have hs : β (ψ.symm u) ∈ (chartAt (ManifoldHalfSpace (k + 1)) (β b)).source := by
            rwa [hφ, extChartAt_source] at hu
          have h3 := (J.isBoundaryPoint_iff_of_mem_atlas (n := ∞) (by simp)
            (chart_mem_atlas _ (β b)) hs).mp h1
          change (φ (β (ψ.symm u))) 0 = 0
          have h4 : φ (β (ψ.symm u)) ∈ φ.target := φ.map_source hu
          have h5 : φ (β (ψ.symm u)) ∈ frontier φ.target := h3
          have h6 : φ (β (ψ.symm u)) ∈ range J := extChartAt_target_subset_range (β b) h4
          rw [hrange] at h6
          refine le_antisymm (not_lt.mp fun hpos => h5.2 ?_) (h6 0 rfl)
          rw [mem_interior_iff_mem_nhds]
          have h7 : φ.target ∈ 𝓝[range J] (φ (β (ψ.symm u))) :=
            extChartAt_target_mem_nhdsWithin_of_mem h4
          have h8 : range J ∈ 𝓝 (φ (β (ψ.symm u))) := by
            rw [hrange]
            have hO : IsOpen {v : Fin (k + 1) → ℝ | 0 < v 0} :=
              isOpen_lt continuous_const (continuous_apply 0)
            refine mem_of_superset (hO.mem_nhds hpos) fun v hv i hi => ?_
            have e : i = 0 := Fin.ext hi
            rw [e]
            exact le_of_lt hv
          rwa [nhdsWithin_eq_nhds.mpr h8] at h7
        have hγ' : ∀ v, fderiv ℝ γ (ψ b) v 0 = 0 := by
          intro v
          have h1 : HasFDerivAt (fun u => γ u 0)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) 0).comp
                (fderiv ℝ γ (ψ b))) (ψ b) :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ)
              0).hasFDerivAt.comp _ hγd.hasFDerivAt
          have h2 : HasFDerivAt (fun u => γ u 0) (0 : (Fin k → ℝ) →L[ℝ] ℝ) (ψ b) :=
            (hasFDerivAt_const (0 : ℝ) (ψ b)).congr_of_eventuallyEq hγ0
          exact DFunLike.congr_fun (h1.unique h2) v
        have hγD : ∀ᶠ u in 𝓝 (ψ b), γ u ∈ D := by
          have h1 : Tendsto γ (𝓝 (ψ b)) (𝓝[range J] c) := by
            refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun u => mem_range_self _⟩
            rw [← hγc]
            exact hγd.continuousAt
          exact h1 hDnhds
        have hcomp : HasFDerivAt (G ∘ γ) ((fderivWithin ℝ G D c).comp (fderiv ℝ γ (ψ b)))
            (ψ b) := by
          have h1 : HasFDerivWithinAt G (fderivWithin ℝ G D c) D (γ (ψ b)) := by
            rw [hγc]
            exact (hGD.differentiableOn one_ne_zero c hcD).hasFDerivWithinAt
          have h2 := h1.comp (ψ b) (s := γ ⁻¹' D) hγd.hasFDerivAt.hasFDerivWithinAt
            (mapsTo_preimage _ _)
          exact h2.hasFDerivAt hγD
        have hzero : (fderivWithin ℝ G D c).comp (fderiv ℝ γ (ψ b)) = 0 := by
          refine ContinuousLinearMap.ext fun v => ?_
          set w := fderiv ℝ γ (ψ b) v with hw
          have hw0 : w 0 = 0 := hγ' v
          have e : w = ∑ j, w j • Pi.single j (1 : ℝ) := by
            conv_lhs => rw [← Finset.univ_sum_single w]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Pi.single_smul', smul_eq_mul, mul_one]
          change fderivWithin ℝ G D c w = 0
          rw [e, map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [map_smul]
          by_cases hj : j.val = 0
          · have e0 : j = 0 := Fin.ext hj
            rw [e0, hw0, zero_smul]
          · rw [hall j hj, smul_zero]
        have hang : ∀ᶠ u in 𝓝 (ψ b),
            ChapterII.angle (g ∘ β.toFun) 1 (ψ.symm u) = (G ∘ γ) u := by
          filter_upwards [hsrc] with u hu
          change ChapterII.angle g 1 (β (ψ.symm u)) =
            ChapterII.angle g 1 (φ.symm (φ (β (ψ.symm u))))
          rw [φ.left_inv hu]
        have hb' : MDifferentiableAt (closedModel k) 𝓘(ℝ)
            (ChapterII.angle (g ∘ β.toFun) 1) b :=
          ((ChapterII.contMDiffOn_angle (hg.comp hβs) 1).contMDiffAt
            ((ChapterII.isOpen_angleDomain (hg.comp hβs).continuous 1).mem_nhds
              (show b ∈ ChapterII.angleDomain (g ∘ β.toFun) 1 from hxD))).mdifferentiableAt
                (by simp)
        refine hne' ?_
        rw [hb'.mfderiv]
        have h1 : fderivWithin ℝ (writtenInExtChartAt (closedModel k) 𝓘(ℝ) b
            (ChapterII.angle (g ∘ β.toFun) 1)) (range (closedModel k))
              (extChartAt (closedModel k) b b) = 0 := by
          rw [show range (closedModel k) = univ from (closedModel k).range_eq_univ,
            fderivWithin_univ, ← hψ]
          exact (Filter.EventuallyEq.fderiv_eq (f := G ∘ γ) hang).trans
            (hcomp.fderiv.trans hzero)
        rw [h1, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
      obtain ⟨j, hj, hd⟩ := hex
      exact ⟨j, .inl hj, hd⟩
  obtain ⟨b, hb, -⟩ := exists_levelBox hc0 hGc hρ hGD j hj hd
  have hsub : b.box ⊆ D := fun w hw => ⟨hw.1, fun i => (hw.2.1 i).trans hb⟩
  exact ⟨b, fun w hw => (hDsub (hsub hw)).1, fun w hw => (hDsub (hsub hw)).2⟩

lemma angle_of_eq_exp {g : C(M, Circle)} {y : M} {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1)
    (h : g y = Circle.exp θ) :
    y ∈ ChapterII.angleDomain g 1 ∧ ChapterII.angle g 1 y = θ := by
  have hπ := Real.two_le_pi
  have h1 : -Real.pi < θ := by linarith [hθ.1]
  have h2 : θ < Real.pi := by linarith [hθ.2]
  refine ⟨?_, ?_⟩
  · change (((1 : Circle)⁻¹ * g y : Circle) : ℂ) ∈ Complex.slitPlane
    rw [inv_one, one_mul, h]
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, (Circle.coe_ne_zero _)⟩
    rw [show Complex.arg (Circle.exp θ : ℂ) = θ from Circle.arg_exp h1 h2.le]
    exact h2.ne
  · change Complex.arg (((1 : Circle)⁻¹ * g y : Circle) : ℂ) = θ
    rw [inv_one, one_mul, h]
    exact Circle.arg_exp h1 h2.le

lemma exists_push (g : C(M, Circle)) (x : M) (hx : g x = 1)
    (φ : PartialEquiv M (Fin (k + 1) → ℝ)) (hxφ : x ∈ φ.source) (hφopen : IsOpen φ.source)
    (hφc : ContinuousOn φ φ.source) (hφsymm : ContinuousOn φ.symm φ.target)
    (hφrange : ∀ w ∈ φ.target, ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ w i)
    (b : LevelBox (ChapterII.angle g 1 ∘ φ.symm) (φ x))
    (htarget : b.box ⊆ φ.target)
    (hdomain : b.box ⊆ φ.symm ⁻¹' ChapterII.angleDomain g 1)
    (δ₀ : ℝ) (hδ₀ : 0 ≤ δ₀) (hlevel : 2 * δ₀ < b.level) (hsmall : δ₀ ≤ 1) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∃ (Ψ : C(Icc (0 : ℝ) δ₀ × unitInterval × M, M))
        (d : C(Icc (0 : ℝ) δ₀ × unitInterval × M, ℝ)),
        (∀ p, g (Ψ p) = g p.2.2 * Circle.exp (-d p)) ∧ (∀ p, 0 ≤ d p) ∧
        (∀ p, (p.2.1 : ℝ) = 0 → Ψ p = p.2.2 ∧ d p = 0) ∧
        (∀ p, (p.1 : ℝ) = 0 → Ψ p = p.2.2 ∧ d p = 0) ∧
        (∀ p θ, θ ∈ Icc 0 δ₀ → g p.2.2 = Circle.exp θ → d p ≤ θ) ∧
        ∀ p θ, p.2.2 ∈ O → θ ∈ Icc 0 (p.1 : ℝ) → g p.2.2 = Circle.exp θ → (p.2.1 : ℝ) = 1 →
          d p = θ := by
  have hangle : ContinuousOn (ChapterII.angle g 1) (ChapterII.angleDomain g 1) := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    have h : Continuous fun z => (((1 : Circle)⁻¹ * g z : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_const.mul g.continuous)
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hy) h.continuousAt
  set U : Set M := {y | y ∈ φ.source ∧ y ∈ ChapterII.angleDomain g 1 ∧
    b.radius (φ y) < b.side ∧ |φ y b.axis - (φ x) b.axis| < b.size ∧
      |ChapterII.angle g 1 y| < b.level} with hU
  have hUopen : IsOpen U := by
    have h1 : IsOpen (φ.source ∩ φ ⁻¹' {w | b.radius w < b.side ∧
        |w b.axis - (φ x) b.axis| < b.size}) :=
      hφc.isOpen_inter_preimage hφopen
        ((isOpen_lt b.continuous_radius continuous_const).inter
          (isOpen_lt ((continuous_apply _).sub continuous_const).abs continuous_const))
    have h2 : IsOpen (ChapterII.angleDomain g 1 ∩ ChapterII.angle g 1 ⁻¹' {t | |t| < b.level}) :=
      hangle.isOpen_inter_preimage (ChapterII.isOpen_angleDomain g.continuous 1)
        (isOpen_lt continuous_abs continuous_const)
    have e : U = (φ.source ∩ φ ⁻¹' {w | b.radius w < b.side ∧
        |w b.axis - (φ x) b.axis| < b.size}) ∩
          (ChapterII.angleDomain g 1 ∩ ChapterII.angle g 1 ⁻¹' {t | |t| < b.level}) :=
      Set.ext fun y => ⟨fun h => ⟨⟨h.1, h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩,
        fun h => ⟨h.1.1, h.2.1, h.1.2.1, h.1.2.2, h.2.2⟩⟩
    rw [e]
    exact h1.inter h2
  have hbox : ∀ y ∈ U, φ y ∈ b.box := by
    intro y hy
    have hr := hφrange _ (φ.map_source hy.1)
    have hside : ∀ i, i ≠ b.axis → |φ y i - (φ x) i| ≤ b.side := fun i hi =>
      (b.abs_le_radius _ hi).trans hy.2.2.1.le
    refine ⟨hr, fun i => ?_, hside⟩
    by_cases hi : i = b.axis
    · rw [hi]
      exact hy.2.2.2.1.le
    · exact (hside i hi).trans b.side_le
  have hGU : ∀ y ∈ U, (ChapterII.angle g 1 ∘ φ.symm) (φ y) = ChapterII.angle g 1 y := by
    intro y hy
    change ChapterII.angle g 1 (φ.symm (φ y)) = _
    rw [φ.left_inv hy.1]
  set bump : (Fin (k + 1) → ℝ) → ℝ :=
    fun w => max 0 (min 1 (3 - 4 * b.radius w / b.side)) with hbump
  set ψ : ℝ → ℝ → ℝ := fun δ t => max 0 (min t (2 * δ - t)) with hψ
  have hbump0 : ∀ w, 0 ≤ bump w := fun w => le_max_left _ _
  have hbump1 : ∀ w, bump w ≤ 1 := fun w => max_le zero_le_one (min_le_left _ _)
  have hψ0 : ∀ δ t, 0 ≤ ψ δ t := fun δ t => le_max_left _ _
  have hψt : ∀ δ t, ψ δ t ≤ max 0 t := fun δ t => max_le_max le_rfl (min_le_left _ _)
  have hbumpc : Continuous bump := continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul b.continuous_radius).div_const _)))
  set step : ℝ → ℝ → M → ℝ := fun δ s y => s * bump (φ y) * ψ δ (ChapterII.angle g 1 y)
    with hstep
  have hstep0 : ∀ δ s y, 0 ≤ s → 0 ≤ step δ s y := fun δ s y hs =>
    mul_nonneg (mul_nonneg hs (hbump0 _)) (hψ0 _ _)
  have hstepψ : ∀ δ s y, 0 ≤ s → s ≤ 1 → step δ s y ≤ ψ δ (ChapterII.angle g 1 y) := by
    intro δ s y _ hs1
    have h1 : s * bump (φ y) ≤ 1 :=
      (mul_le_mul hs1 (hbump1 _) (hbump0 _) zero_le_one).trans (one_mul 1).le
    exact (mul_le_mul_of_nonneg_right h1 (hψ0 _ _)).trans (one_mul _).le
  have hbase : ∀ δ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ y ∈ U,
      (b.flatten (φ y), ChapterII.angle g 1 y - step δ s y) ∈ b.base := by
    intro δ s hs0 hs1 y hy
    have h1 := hstep0 δ s y hs0
    have h2 := (hstepψ δ s y hs0 hs1).trans (hψt δ _)
    have h3 := abs_lt.mp hy.2.2.2.2
    have ht : |ChapterII.angle g 1 y - step δ s y| ≤ b.level := by
      rw [abs_le]
      refine ⟨?_, by linarith [h3.2]⟩
      rcases le_total 0 (ChapterII.angle g 1 y) with h | h
      · rw [max_eq_right h] at h2
        linarith [b.level_pos]
      · rw [max_eq_left h] at h2
        linarith [h3.1]
    have hr : ∀ i : Fin (k + 1), i.val = 0 → 0 ≤ φ y i := (hbox y hy).1
    obtain ⟨w, hw, he, hG⟩ := b.exists_root (φ y) hr hy.2.2.1.le _ ht
    exact ⟨w, hw, Prod.ext he hG⟩
  obtain ⟨solve, hsolve⟩ := b.exists_solve
  have hsolve_self : ∀ y ∈ U, ∀ h : (b.flatten (φ y), ChapterII.angle g 1 y) ∈ b.base,
      solve ⟨_, h⟩ = φ y := by
    intro y hy h
    have h1 := hsolve ⟨_, h⟩
    refine b.injOn_pair h1.1 (hbox y hy) (h1.2.trans ?_)
    change (b.flatten (φ y), ChapterII.angle g 1 y) =
      (b.flatten (φ y), (ChapterII.angle g 1 ∘ φ.symm) (φ y))
    rw [hGU y hy]
  set P := Icc (0 : ℝ) δ₀ × unitInterval × M
  open Classical in
  set Ψ : P → M := fun p =>
    if h : p.2.2 ∈ U then
      φ.symm (solve ⟨_, hbase p.1.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2 h⟩)
    else p.2.2 with hΨ
  open Classical in
  set d : P → ℝ := fun p => if p.2.2 ∈ U then step p.1.1 p.2.1.1 p.2.2 else 0 with hd
  have hΨU : ∀ p : P, ∀ h : p.2.2 ∈ U,
      Ψ p = φ.symm (solve ⟨_, hbase p.1.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2 h⟩) := fun p h =>
    dite_eq_left h
  have hΨN : ∀ p : P, p.2.2 ∉ U → Ψ p = p.2.2 := fun p h => dite_eq_right h
  have hdU : ∀ p : P, p.2.2 ∈ U → d p = step p.1.1 p.2.1.1 p.2.2 := fun p h => ite_eq_left h
  have hdN : ∀ p : P, p.2.2 ∉ U → d p = 0 := fun p h => ite_eq_right h
  have hΨstill : ∀ p : P, d p = 0 → Ψ p = p.2.2 := by
    intro p h0
    by_cases h : p.2.2 ∈ U
    · rw [hdU p h] at h0
      rw [hΨU p h]
      have e : (b.flatten (φ p.2.2), ChapterII.angle g 1 p.2.2) ∈ b.base := by
        have := hbase p.1.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2 h
        rwa [h0, sub_zero] at this
      have e1 : (⟨_, hbase p.1.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2 h⟩ : b.base) = ⟨_, e⟩ :=
        Subtype.ext (by
          change (b.flatten (φ p.2.2), ChapterII.angle g 1 p.2.2 -
            step p.1.1 p.2.1.1 p.2.2) = _
          rw [h0, sub_zero])
      rw [e1, hsolve_self _ h e, φ.left_inv h.1]
    · exact hΨN p h
  set C : Set M := φ.symm '' (b.box ∩ {w | b.radius w ≤ 3 * b.side / 4 ∧
    (ChapterII.angle g 1 ∘ φ.symm) w ∈ Icc 0 (2 * δ₀)}) with hC
  have hCclosed : IsClosed C := by
    have h1 : IsCompact (b.box ∩ {w | b.radius w ≤ 3 * b.side / 4}) :=
      b.isCompact_box.inter_right (isClosed_le b.continuous_radius continuous_const)
    have h2 : IsClosed (b.box ∩ {w | b.radius w ≤ 3 * b.side / 4} ∩
        (ChapterII.angle g 1 ∘ φ.symm) ⁻¹' Icc 0 (2 * δ₀)) :=
      (b.continuousOn.mono (inter_subset_left.trans b.box_subset)).preimage_isClosed_of_isClosed
        h1.isClosed isClosed_Icc
    have h3 := h1.of_isClosed_subset h2 inter_subset_left
    have e : b.box ∩ {w | b.radius w ≤ 3 * b.side / 4 ∧
        (ChapterII.angle g 1 ∘ φ.symm) w ∈ Icc 0 (2 * δ₀)} =
        b.box ∩ {w | b.radius w ≤ 3 * b.side / 4} ∩
          (ChapterII.angle g 1 ∘ φ.symm) ⁻¹' Icc 0 (2 * δ₀) :=
      Set.ext fun w => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [hC, e]
    exact (h3.image_of_continuousOn (hφsymm.mono
      fun w hw => htarget hw.1.1)).isClosed
  have hCU : C ⊆ U := by
    rintro y ⟨w, ⟨hw, hr, hG⟩, rfl⟩
    have hwt := htarget hw
    have e : φ (φ.symm w) = w := φ.right_inv hwt
    have hside := b.side_pos
    have hGw : |(ChapterII.angle g 1 ∘ φ.symm) w| < b.level := by
      rw [abs_of_nonneg hG.1]
      exact hG.2.trans_lt hlevel
    refine ⟨φ.map_target hwt, hdomain hw, ?_, ?_, hGw⟩
    · rw [e]
      linarith
    · rw [e]
      exact b.axis_interior hw hGw
  have hoff : ∀ p : P, p.2.2 ∉ C → d p = 0 := by
    intro p hp
    by_cases h : p.2.2 ∈ U
    · rw [hdU p h]
      by_cases hr : b.radius (φ p.2.2) ≤ 3 * b.side / 4
      · have hG : ChapterII.angle g 1 p.2.2 ∉ Icc 0 (2 * δ₀) := fun hG =>
          hp ⟨φ p.2.2, ⟨hbox _ h, hr, by rwa [hGU _ h]⟩, φ.left_inv h.1⟩
        have h0 : ψ p.1.1 (ChapterII.angle g 1 p.2.2) = 0 := by
          refine max_eq_left ?_
          rcases not_and_or.mp hG with h1 | h1
          · exact (min_le_left _ _).trans (not_le.mp h1).le
          · refine (min_le_right _ _).trans ?_
            have := p.1.2.2
            linarith [not_le.mp h1]
        change _ * ψ p.1.1 _ = 0
        rw [h0, mul_zero]
      · have h0 : bump (φ p.2.2) = 0 := by
          refine max_eq_left ((min_le_right _ _).trans ?_)
          have hside := b.side_pos
          rw [sub_nonpos, le_div_iff₀ hside]
          linarith [not_le.mp hr]
        change _ * bump (φ p.2.2) * _ = 0
        rw [h0, mul_zero, zero_mul]
    · exact hdN p h
  have hcont : ∀ (Y : Type) [TopologicalSpace Y] (f₁ : P → Y) (f₂ : P → Y),
      Continuous f₂ → (∀ p : P, p.2.2 ∉ C → f₁ p = f₂ p) →
        ContinuousOn f₁ {p : P | p.2.2 ∈ U} → Continuous f₁ := by
    intro Y _ f₁ f₂ h2 he h1
    have hsnd : Continuous fun p : P => p.2.2 := continuous_snd.comp continuous_snd
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases h : p.2.2 ∈ U
    · exact h1.continuousAt ((hUopen.preimage hsnd).mem_nhds h)
    · have hp : p.2.2 ∉ C := fun hc => h (hCU hc)
      refine h2.continuousAt.congr ?_
      filter_upwards [(hCclosed.isOpen_compl.preimage hsnd).mem_nhds hp] with q hq
      exact (he q hq).symm
  have hstepc : ContinuousOn (fun p : P => step p.1.1 p.2.1.1 p.2.2) {p : P | p.2.2 ∈ U} := by
    have hsnd : Continuous fun p : P => p.2.2 := continuous_snd.comp continuous_snd
    have h1 : ContinuousOn (fun p : P => φ p.2.2) {p : P | p.2.2 ∈ U} :=
      hφc.comp hsnd.continuousOn fun p hp => hp.1
    have h2 : ContinuousOn (fun p : P => ChapterII.angle g 1 p.2.2) {p : P | p.2.2 ∈ U} :=
      hangle.comp hsnd.continuousOn fun p hp => hp.2.1
    have h3 : Continuous fun p : P => (p.2.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have h4 : Continuous fun p : P => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have h6 : Continuous fun z : ℝ × ℝ => max 0 (min z.2 (2 * z.1 - z.2)) := by fun_prop
    have h5 : ContinuousOn (fun p : P => ψ p.1.1 (ChapterII.angle g 1 p.2.2))
        {p : P | p.2.2 ∈ U} := h6.comp_continuousOn (h4.continuousOn.prodMk h2)
    exact (h3.continuousOn.mul (hbumpc.comp_continuousOn h1)).mul h5
  have hdc : Continuous d :=
    hcont ℝ d (fun _ => 0) continuous_const (fun p hp => hoff p hp)
      (hstepc.congr fun p hp => hdU p hp)
  have hΨc : Continuous Ψ := by
    refine hcont M Ψ (fun p => p.2.2) (continuous_snd.comp continuous_snd)
      (fun p hp => hΨstill p (hoff p hp)) ?_
    rw [continuousOn_iff_continuous_domRestrict]
    set V : Set P := {p : P | p.2.2 ∈ U} with hV
    have hz : Continuous fun p : V => (⟨_, hbase p.1.1.1 p.1.2.1.1 p.1.2.1.2.1 p.1.2.1.2.2
        p.1.2.2 p.2⟩ : b.base) := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · exact b.continuous_flatten.comp (hφc.comp_continuous
          ((continuous_snd.comp continuous_snd).comp continuous_subtype_val) fun p => p.2.1)
      · refine Continuous.sub (hangle.comp_continuous
          ((continuous_snd.comp continuous_snd).comp continuous_subtype_val) fun p => p.2.2.1) ?_
        exact continuousOn_iff_continuous_domRestrict.mp hstepc
    have e : V.domRestrict Ψ = fun p : V => φ.symm (solve ⟨_, hbase p.1.1.1 p.1.2.1.1
        p.1.2.1.2.1 p.1.2.1.2.2 p.1.2.2 p.2⟩) := funext fun p => hΨU p.1 p.2
    rw [e]
    exact hφsymm.comp_continuous (solve.continuous.comp hz)
      fun p => htarget (hsolve _).1
  have hangleΨ : ∀ p : P, g (Ψ p) = g p.2.2 * Circle.exp (-d p) := by
    intro p
    by_cases h : p.2.2 ∈ U
    · have h1 := hsolve ⟨_, hbase p.1.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2 h⟩
      set w := solve ⟨_, hbase p.1.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2 h⟩ with hw
      have h2 : ChapterII.angle g 1 (φ.symm w) =
          ChapterII.angle g 1 p.2.2 - step p.1.1 p.2.1.1 p.2.2 := congrArg Prod.snd h1.2
      have h3 := ChapterII.eq_mul_exp_angle g 1 (φ.symm w)
      have h4 := ChapterII.eq_mul_exp_angle g 1 p.2.2
      rw [one_mul] at h3 h4
      rw [hΨU p h, ← hw, hdU p h, h3, h2, h4, sub_eq_add_neg, Circle.exp_add]
    · rw [hΨN p h, hdN p h, neg_zero, Circle.exp_zero, mul_one]
  have hd0 : ∀ p : P, 0 ≤ d p := by
    intro p
    by_cases h : p.2.2 ∈ U
    · rw [hdU p h]
      exact hstep0 _ _ _ p.2.1.2.1
    · rw [hdN p h]
  set O : Set M := U ∩ φ ⁻¹' {w | b.radius w < b.side / 2} with hO
  have hOopen : IsOpen O := by
    have h1 : IsOpen (φ.source ∩ φ ⁻¹' {w | b.radius w < b.side / 2}) :=
      hφc.isOpen_inter_preimage hφopen
        (isOpen_lt b.continuous_radius continuous_const)
    have e : O = U ∩ (φ.source ∩ φ ⁻¹' {w | b.radius w < b.side / 2}) :=
      Set.ext fun y => ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [e]
    exact hUopen.inter h1
  have hxO : x ∈ O := by
    have hr : b.radius (φ x) = 0 := by
      rw [LevelBox.radius, LevelBox.flatten, update_eq_self, dist_self]
    have ha : ChapterII.angle g 1 x = 0 := by
      rw [ChapterII.angle, hx, inv_one, one_mul, Circle.coe_one, Complex.arg_one]
    have hxD : x ∈ ChapterII.angleDomain g 1 := hx ▸ ChapterII.mem_angleDomain g x
    refine ⟨⟨hxφ, hxD, ?_, ?_, ?_⟩, ?_⟩
    · rw [hr]
      exact b.side_pos
    · rw [sub_self, abs_zero]
      exact b.size_pos
    · rw [ha, abs_zero]
      exact b.level_pos
    · change b.radius (φ x) < b.side / 2
      rw [hr]
      exact half_pos b.side_pos
  refine ⟨O, hOopen, hxO, ⟨Ψ, hΨc⟩, ⟨d, hdc⟩, hangleΨ, hd0, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h0 : d p = 0 := by
      by_cases h : p.2.2 ∈ U
      · rw [hdU p h]
        change (p.2.1 : ℝ) * _ * _ = 0
        rw [hp, zero_mul, zero_mul]
      · exact hdN p h
    exact ⟨hΨstill p h0, h0⟩
  · intro p hp
    have h0 : d p = 0 := by
      by_cases h : p.2.2 ∈ U
      · rw [hdU p h]
        have h1 : ψ p.1.1 (ChapterII.angle g 1 p.2.2) = 0 := by
          refine max_eq_left ?_
          rw [show (p.1.1 : ℝ) = 0 from hp, mul_zero, zero_sub]
          rcases le_total 0 (ChapterII.angle g 1 p.2.2) with h2 | h2
          · exact (min_le_right _ _).trans (neg_nonpos.mpr h2)
          · exact (min_le_left _ _).trans h2
        change _ * ψ p.1.1 _ = 0
        rw [h1, mul_zero]
      · exact hdN p h
    exact ⟨hΨstill p h0, h0⟩
  · intro p θ hθ hg
    change d p ≤ θ
    have h1 : θ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2.trans hsmall⟩
    have ha := (angle_of_eq_exp h1 hg).2
    by_cases h : p.2.2 ∈ U
    · rw [hdU p h]
      have h2 := (hstepψ p.1.1 p.2.1.1 p.2.2 p.2.1.2.1 p.2.1.2.2).trans (hψt _ _)
      rwa [ha, max_eq_right hθ.1] at h2
    · rw [hdN p h]
      exact hθ.1
  · intro p θ hyO hθ hg hs
    change d p = θ
    have h1 : θ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hθ.1], (hθ.2.trans p.1.2.2).trans hsmall⟩
    have ha := (angle_of_eq_exp h1 hg).2
    have hb1 : bump (φ p.2.2) = 1 := by
      have hr : b.radius (φ p.2.2) < b.side / 2 := hyO.2
      have h2 : 1 ≤ 3 - 4 * b.radius (φ p.2.2) / b.side := by
        have h3 : 4 * b.radius (φ p.2.2) / b.side ≤ 2 := by
          rw [div_le_iff₀ b.side_pos]
          linarith
        linarith
      change max 0 (min 1 (3 - 4 * b.radius (φ p.2.2) / b.side)) = 1
      rw [min_eq_left h2, max_eq_right zero_le_one]
    have hψθ : ψ p.1.1 θ = θ := by
      change max 0 (min θ (2 * p.1.1 - θ)) = θ
      rw [min_eq_left (by linarith [hθ.2]), max_eq_right hθ.1]
    rw [hdU p hyO.1]
    change (p.2.1 : ℝ) * bump (φ p.2.2) * ψ p.1.1 (ChapterII.angle g 1 p.2.2) = θ
    rw [hs, hb1, ha, hψθ, one_mul, one_mul]

theorem exists_level_deformation {B : CompactManifold.{0} (closedModel k)}
    (β : BoundaryParametrization B M) (g : C(M, Circle))
    (hg : ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g)
    (hreg : ∀ x, g x = 1 → Surjective (mfderiv (manifoldModel (k + 1)) (𝓡 1) g x))
    (hbreg : ∀ b, g (β b) = 1 → Surjective (mfderiv (closedModel k) (𝓡 1) (g ∘ β) b)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ (K : C(unitInterval × M, M)) (a : C(unitInterval × M, ℝ)),
      (∀ y, K (0, y) = y) ∧ (∀ y, a (0, y) = 0) ∧ (∀ p, 0 ≤ a p) ∧
      (∀ p, g (K p) = g p.2 * Circle.exp (-a p)) ∧
      ∀ y θ, θ ∈ Icc 0 δ → g y = Circle.exp θ → a (1, y) = θ := by
  classical
  set F : Set M := {y | g y = 1} with hF
  have hFc : IsCompact F := (isClosed_eq g.continuous continuous_const).isCompact
  choose b htarget hdomain using fun x : F => exists_fibreBox β g hg hreg hbreg x.1 x.2
  set δ₀ : F → ℝ := fun x => min ((b x).level / 3) 1 with hδ₀
  have hδ₀pos : ∀ x, 0 < δ₀ x := fun x => lt_min (by linarith [(b x).level_pos]) one_pos
  choose O hOopen hxO Ψ d hang hd0 hs0 hz0 hle hcore using fun x : F =>
    exists_push g x.1 x.2 (extChartAt (manifoldModel (k + 1)) x.1) (mem_extChartAt_source x.1)
      (isOpen_extChartAt_source x.1) (continuousOn_extChartAt x.1)
      (continuousOn_extChartAt_symm x.1) (fun w hw => by
        have h := extChartAt_target_subset_range x.1 hw
        rw [range_manifoldModel] at h
        exact h) (b x) (htarget x) (hdomain x) (δ₀ x) (hδ₀pos x).le
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
        (by linarith [(b x).level_pos])) (min_le_right _ _)
  choose Q hQnhds hQO hQc using fun x : F =>
    local_compact_nhds ((hOopen x).mem_nhds (hxO x))
  obtain ⟨t, ht⟩ := hFc.elim_finite_subcover (fun x : F => interior (Q x))
    (fun _ => isOpen_interior) fun y hy =>
      mem_iUnion.mpr ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.mpr (hQnhds ⟨y, hy⟩)⟩
  obtain ⟨Δ, hΔ0, hΔ1, hΔ⟩ : ∃ Δ : ℝ, 0 < Δ ∧ Δ ≤ 1 ∧ ∀ x ∈ t, Δ ≤ δ₀ x := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, le_rfl, fun x hx => by
        rw [h] at hx
        exact absurd hx (Finset.notMem_empty x)⟩
    · obtain ⟨x₀, -, hmin⟩ := t.exists_min_image δ₀ h
      exact ⟨min (δ₀ x₀) 1, lt_min (hδ₀pos _) one_pos, min_le_right _ _,
        fun x hx => (min_le_left _ _).trans (hmin x hx)⟩
  let clamp (x : F) : C(Icc (0 : ℝ) Δ, Icc (0 : ℝ) (δ₀ x)) :=
    ⟨fun δ => ⟨min δ.1 (δ₀ x), le_min δ.2.1 (hδ₀pos x).le, min_le_right _ _⟩,
      (continuous_subtype_val.min continuous_const).subtype_mk _⟩
  have hclamp : ∀ x ∈ t, ∀ δ : Icc (0 : ℝ) Δ, (clamp x δ : ℝ) = δ := fun x hx δ =>
    min_eq_left (δ.2.2.trans (hΔ x hx))
  set P := Icc (0 : ℝ) Δ × unitInterval × M
  let inner (x : F) (q : P) : Icc (0 : ℝ) (δ₀ x) × unitInterval × M :=
    (clamp x q.1, q.2.1, q.2.2)
  have hinner : ∀ x, Continuous (inner x) := fun x =>
    ((clamp x).continuous.comp continuous_fst).prodMk continuous_snd
  let next (x : F) (K : C(P, M)) : C(P, Icc (0 : ℝ) (δ₀ x) × unitInterval × M) :=
    ⟨fun q => (clamp x q.1, q.2.1, K q), ((clamp x).continuous.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_snd).prodMk K.continuous)⟩
  let advance (x : F) (Ka : C(P, M) × C(P, ℝ)) : C(P, M) × C(P, ℝ) :=
    ((Ψ x).comp (next x Ka.1), Ka.2 + (d x).comp (next x Ka.1))
  let start : C(P, M) × C(P, ℝ) :=
    (⟨fun q => q.2.2, continuous_snd.comp continuous_snd⟩, ⟨fun _ => 0, continuous_const⟩)
  let run (L : List F) : C(P, M) × C(P, ℝ) := L.foldr advance start
  have hrun_fst : ∀ (x : F) (L : List F) (q : P),
      (run (x :: L)).1 q = Ψ x (next x (run L).1 q) := fun _ _ _ => rfl
  have hrun_snd : ∀ (x : F) (L : List F) (q : P),
      (run (x :: L)).2 q = (run L).2 q + d x (next x (run L).1 q) := fun _ _ _ => rfl
  have hrun : ∀ L : List F,
      (∀ q : P, (q.2.1 : ℝ) = 0 → (run L).1 q = q.2.2 ∧ (run L).2 q = 0) ∧
      (∀ q : P, (q.1 : ℝ) = 0 → (run L).1 q = q.2.2 ∧ (run L).2 q = 0) ∧
      (∀ q, 0 ≤ (run L).2 q) ∧
      ∀ q, g ((run L).1 q) = g q.2.2 * Circle.exp (-(run L).2 q) := by
    intro L
    induction L with
    | nil =>
      refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ => le_rfl, fun q => ?_⟩
      change g q.2.2 = g q.2.2 * Circle.exp (-0)
      rw [neg_zero, Circle.exp_zero, mul_one]
    | cons x L ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q => ?_, fun q => ?_⟩
      · have h := hs0 x (next x (run L).1 q) hq
        rw [hrun_fst, hrun_snd, h.1, h.2, (h0 q hq).2, add_zero]
        exact ⟨(h0 q hq).1, rfl⟩
      · have h := hz0 x (next x (run L).1 q) (show min (q.1 : ℝ) (δ₀ x) = 0 by
          rw [hq]
          exact min_eq_left (hδ₀pos x).le)
        rw [hrun_fst, hrun_snd, h.1, h.2, (h1 q hq).2, add_zero]
        exact ⟨(h1 q hq).1, rfl⟩
      · rw [hrun_snd]
        exact add_nonneg (h2 q) (hd0 x _)
      · rw [hrun_fst, hrun_snd, hang x, neg_add, Circle.exp_add, ← mul_assoc]
        exact congrArg (· * _) (h3 q)
  have htube : ∀ x ∈ t, ∀ L : List F, ∀ᶠ δ in 𝓝 (⟨0, le_rfl, hΔ0.le⟩ : Icc (0 : ℝ) Δ),
      ∀ s : unitInterval, ∀ y ∈ Q x, (run L).1 (δ, s, y) ∈ O x := by
    intro x _ L
    have h0 : ∀ z ∈ (univ : Set unitInterval) ×ˢ Q x,
        ∀ᶠ w : Icc (0 : ℝ) Δ × unitInterval × M in
          𝓝 (⟨0, le_rfl, hΔ0.le⟩, z), (run L).1 (w.1, w.2) ∈ O x := by
      rintro ⟨s, y⟩ ⟨-, hy⟩
      refine (run L).1.continuous.continuousAt.preimage_mem_nhds ((hOopen x).mem_nhds ?_)
      rw [((hrun L).2.1 (⟨0, le_rfl, hΔ0.le⟩, s, y) rfl).1]
      exact hQO x hy
    have h1 := (isCompact_univ.prod (hQc x)).eventually_forall_of_forall_eventually
      (P := fun (δ : Icc (0 : ℝ) Δ) (u : unitInterval × M) => (run L).1 (δ, u) ∈ O x) h0
    filter_upwards [h1] with δ hδ s y hy
    exact hδ (s, y) ⟨mem_univ _, hy⟩
  have hsmall : ∀ᶠ δ in 𝓝 (⟨0, le_rfl, hΔ0.le⟩ : Icc (0 : ℝ) Δ),
      ∀ x ∈ t, ∀ L ∈ t.toList.tails, ∀ s : unitInterval, ∀ y ∈ Q x,
        (run L).1 (δ, s, y) ∈ O x := by
    refine (Finset.eventually_all t).mpr fun x hx => ?_
    exact (t.toList.tails.finite_toSet.eventually_all).mpr fun L _ => htube x hx L
  set W : Set M := ⋃ x ∈ t, interior (Q x) with hW
  have hWo : IsOpen W := isOpen_biUnion fun _ _ => isOpen_interior
  have hnear : ∀ᶠ θ : ℝ in 𝓝 0, ∀ y ∈ Wᶜ, g y ≠ Circle.exp θ := by
    have h0 : ∀ y ∈ Wᶜ, ∀ᶠ w : ℝ × M in 𝓝 (0, y), g w.2 ≠ Circle.exp w.1 := by
      intro y hy
      have hne : g y ≠ Circle.exp 0 := by
        rw [Circle.exp_zero]
        exact fun h => hy (ht h)
      exact ((isOpen_ne_fun (g.continuous.comp continuous_snd)
        (Circle.exp.continuous.comp continuous_fst)).mem_nhds
          (show g y ≠ Circle.exp 0 from hne))
    exact (hWo.isClosed_compl.isCompact).eventually_forall_of_forall_eventually h0
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.eventually_nhds_iff.mp hsmall
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.eventually_nhds_iff.mp hnear
  set δ := min (min (δ₁ / 2) (δ₂ / 2)) Δ with hδ
  have hδpos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) hΔ0
  have hδΔ : δ ≤ Δ := min_le_right _ _
  let δ' : Icc (0 : ℝ) Δ := ⟨δ, hδpos.le, hδΔ⟩
  have hδ'1 : ∀ x ∈ t, ∀ L ∈ t.toList.tails, ∀ s : unitInterval, ∀ y ∈ Q x,
      (run L).1 (δ', s, y) ∈ O x := by
    refine hδ₁' ?_
    change dist δ (0 : ℝ) < δ₁
    rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  let ins : C(unitInterval × M, P) :=
    ⟨fun w => (δ', w.1, w.2), continuous_const.prodMk continuous_id⟩
  refine ⟨δ, hδpos, hδΔ.trans hΔ1, (run t.toList).1.comp ins, (run t.toList).2.comp ins,
    fun y => ((hrun _).1 (δ', 0, y) rfl).1, fun y => ((hrun _).1 (δ', 0, y) rfl).2,
    fun w => (hrun _).2.2.1 _, fun w => (hrun _).2.2.2 _, fun y θ hθ hg => ?_⟩
  change (run t.toList).2 (δ', 1, y) = θ
  have hθ1 : θ ≤ 1 := hθ.2.trans (hδΔ.trans hΔ1)
  have hyW : y ∈ W := by
    by_contra h
    refine hδ₂' (y := θ) ?_ y h hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
    exact (hθ.2.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (by linarith)
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hyW
  have hθx : ∀ z : F, z ∈ t → θ ∈ Icc 0 (δ₀ z) := fun z hz =>
    ⟨hθ.1, hθ.2.trans (hδΔ.trans (hΔ z hz))⟩
  have hbound : ∀ L : List F, (∀ z ∈ L, z ∈ t) → (run L).2 (δ', 1, y) ≤ θ := by
    intro L
    induction L with
    | nil => exact fun _ => hθ.1
    | cons z L ih =>
      intro hL
      have h1 := ih fun w hw => hL w (List.mem_cons_of_mem _ hw)
      have h2 := (hrun L).2.2.1 (δ', 1, y)
      have h3 := hle z (next z (run L).1 (δ', 1, y)) (θ - (run L).2 (δ', 1, y))
        ⟨by linarith, by linarith [(hθx z (hL z List.mem_cons_self)).2]⟩ (by
          change g ((run L).1 (δ', 1, y)) = _
          rw [(hrun L).2.2.2, hg, ← Circle.exp_add, sub_eq_add_neg])
      rw [hrun_snd]
      linarith
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (Finset.mem_toList.mpr hx)
  have hpost : ∀ z ∈ post, z ∈ t := fun z hz => Finset.mem_toList.mp (by
    rw [hsplit]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
  have hpostmem : post ∈ t.toList.tails := by
    rw [List.mem_tails]
    refine ⟨pre ++ [x], ?_⟩
    rw [hsplit, List.append_assoc]
    rfl
  have hangle : ∀ L : List F, (run L).2 (δ', 1, y) = θ → g ((run L).1 (δ', 1, y)) =
      Circle.exp 0 := by
    intro L h
    rw [(hrun L).2.2.2, hg, h, ← Circle.exp_add]
    exact congrArg Circle.exp (add_neg_cancel θ)
  have hcons : (run (x :: post)).2 (δ', 1, y) = θ := by
    have h1 := hbound post hpost
    have h2 := (hrun post).2.2.1 (δ', 1, y)
    have h3 := hcore x (next x (run post).1 (δ', 1, y)) (θ - (run post).2 (δ', 1, y))
      (hδ'1 x hx post hpostmem 1 y (interior_subset hyx))
      ⟨by linarith, by
        change _ ≤ (clamp x δ' : ℝ)
        rw [hclamp x hx]
        change _ ≤ δ
        linarith [hθ.2]⟩ (by
        change g ((run post).1 (δ', 1, y)) = _
        rw [(hrun post).2.2.2, hg, ← Circle.exp_add, sub_eq_add_neg]) rfl
    rw [hrun_snd, h3]
    ring
  have hafter : ∀ L : List F, (∀ z ∈ L, z ∈ t) → (run (L ++ x :: post)).2 (δ', 1, y) = θ := by
    intro L
    induction L with
    | nil => exact fun _ => hcons
    | cons z L ih =>
      intro hL
      have h1 := ih fun w hw => hL w (List.mem_cons_of_mem _ hw)
      have h2 := hle z (next z (run (L ++ x :: post)).1 (δ', 1, y)) 0
        ⟨le_rfl, (hδ₀pos z).le⟩ (hangle _ h1)
      have h3 := hd0 z (next z (run (L ++ x :: post)).1 (δ', 1, y))
      rw [List.cons_append, hrun_snd, h1]
      linarith
  rw [hsplit]
  exact hafter pre fun z hz => Finset.mem_toList.mp (by
    rw [hsplit]
    exact List.mem_append_left _ hz)

theorem exists_levelCollar {B : CompactManifold.{0} (closedModel k)}
    (β : BoundaryParametrization B M) (g : C(M, Circle))
    (hg : ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g)
    (hreg : ∀ x, g x = 1 → Surjective (mfderiv (manifoldModel (k + 1)) (𝓡 1) g x))
    (hbreg : ∀ b, g (β b) = 1 → Surjective (mfderiv (closedModel k) (𝓡 1) (g ∘ β) b)) :
    ∃ C : LefschetzDuality.Collar
        ((↑) ⁻¹' {y : M | g y = 1} : Set {y : M | g y ∈ Circle.exp '' Icc (0 : ℝ) 1}),
      ∀ z, g (C.map z).1 ∈ Circle.exp '' Icc (0 : ℝ) (1 / 2) := by
  set X : Set M := {y : M | g y ∈ Circle.exp '' Icc (0 : ℝ) 1} with hX
  have hXc : IsCompact X :=
    ((isCompact_Icc.image Circle.exp.continuous).isClosed.preimage g.continuous).isCompact
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXc
  set A : Set X := (↑) ⁻¹' {y : M | g y = 1} with hA
  have hAc : IsClosed A :=
    (isClosed_eq g.continuous continuous_const).preimage continuous_subtype_val
  set R : Set X := {y : X | g y.1 ∈ Circle.exp '' Icc (0 : ℝ) (1 / 2)} with hR
  suffices h : ∃ C : LefschetzDuality.Collar A, range C.map ⊆ R by
    obtain ⟨C, hC⟩ := h
    exact ⟨C, fun z => hC (mem_range_self z)⟩
  refine LefschetzDuality.exists_collar_of_locally hAc R fun a => ?_
  have hx : g a.1.1 = 1 := a.2
  obtain ⟨b, htarget, hdomain⟩ := exists_fibreBox β g hg hreg hbreg a.1.1 hx
  let φ := extChartAt (manifoldModel (k + 1)) a.1.1
  let c := φ a.1.1
  set ℓ : ℝ := min (b.level / 2) (1 / 2) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (half_pos b.level_pos) one_half_pos
  have hℓ1 : ℓ ≤ 1 / 2 := min_le_right _ _
  have hℓb : ℓ < b.level := (min_le_left _ _).trans_lt (half_lt_self b.level_pos)
  have hangle : ContinuousOn (ChapterII.angle g 1) (ChapterII.angleDomain g 1) := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    have h : Continuous fun z => (((1 : Circle)⁻¹ * g z : Circle) : ℂ) :=
      continuous_subtype_val.comp (continuous_const.mul g.continuous)
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hy) h.continuousAt
  have hφc : ContinuousOn φ φ.source := continuousOn_extChartAt a.1.1
  have hφsymm : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm a.1.1
  set K : Set A := {y | y.1.1 ∈ φ.symm '' (b.box ∩ {w | b.radius w ≤ b.side / 2})} with hK
  set U : Set A := {y | y.1.1 ∈ φ.source ∧ b.radius (φ y.1.1) < b.side / 2 ∧
    |φ y.1.1 b.axis - c b.axis| < b.size} with hU
  have hval : Continuous fun y : A => y.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hUo : IsOpen U := by
    have h1 : IsOpen (φ.source ∩ φ ⁻¹' {w | b.radius w < b.side / 2 ∧
        |w b.axis - c b.axis| < b.size}) :=
      hφc.isOpen_inter_preimage (isOpen_extChartAt_source a.1.1)
        ((isOpen_lt b.continuous_radius continuous_const).inter
          (isOpen_lt ((continuous_apply _).sub continuous_const).abs continuous_const))
    exact h1.preimage hval
  have haU : a ∈ U := by
    have hr : b.radius c = 0 := by
      rw [LevelBox.radius, LevelBox.flatten, update_eq_self, dist_self]
    refine ⟨mem_extChartAt_source a.1.1, ?_, ?_⟩
    · change b.radius c < b.side / 2
      rw [hr]
      exact half_pos b.side_pos
    · rw [sub_self, abs_zero]
      exact b.size_pos
  have hzeroA : ∀ y : A, y.1.1 ∈ φ.source → φ y.1.1 ∈ b.box →
      (ChapterII.angle g 1 ∘ φ.symm) (φ y.1.1) = 0 := by
    intro y hy _
    change ChapterII.angle g 1 (φ.symm (φ y.1.1)) = 0
    have h1 : g y.1.1 = 1 := y.2
    rw [φ.left_inv hy, ChapterII.angle, h1, inv_one, one_mul, Circle.coe_one, Complex.arg_one]
  have hbox : ∀ y ∈ U, y.1.1 ∈ φ.source ∧ φ y.1.1 ∈ b.box := by
    intro y hy
    refine ⟨hy.1, ?_, fun i => ?_, fun i hi => ?_⟩
    · have h := extChartAt_target_subset_range a.1.1 (φ.map_source hy.1)
      rwa [range_manifoldModel] at h
    · by_cases hi : i = b.axis
      · rw [hi]
        exact hy.2.2.le
      · exact (b.abs_le_radius _ hi).trans (hy.2.1.le.trans
          ((half_le_self b.side_pos.le).trans b.side_le))
    · exact (b.abs_le_radius _ hi).trans (hy.2.1.le.trans (half_le_self b.side_pos.le))
  have hUK : U ⊆ K := fun y hy => ⟨φ y.1.1, ⟨(hbox y hy).2, hy.2.1.le⟩, φ.left_inv hy.1⟩
  have hKmem : ∀ y ∈ K, y.1.1 ∈ φ.source ∧ φ y.1.1 ∈ b.box ∧
      b.radius (φ y.1.1) ≤ b.side / 2 := by
    rintro y ⟨w, ⟨hw, hr⟩, e⟩
    have hwt := htarget hw
    have h1 : y.1.1 ∈ φ.source := e ▸ φ.map_target hwt
    have h2 : φ y.1.1 = w := by rw [← e, φ.right_inv hwt]
    exact ⟨h1, h2.symm ▸ hw, h2.symm ▸ hr⟩
  have hKc : IsCompact K := by
    have h1 : IsCompact (φ.symm '' (b.box ∩ {w | b.radius w ≤ b.side / 2})) :=
      (b.isCompact_box.inter_right (isClosed_le b.continuous_radius continuous_const)
        ).image_of_continuousOn (hφsymm.mono fun w hw => htarget hw.1)
    have h2 : IsClosedEmbedding fun y : A => y.1.1 :=
      hXc.isClosed.isClosedEmbedding_subtypeVal.comp hAc.isClosedEmbedding_subtypeVal
    exact h2.isCompact_preimage h1
  have hbase : ∀ y : K, ∀ s : unitInterval,
      (b.flatten (φ y.1.1.1), (s : ℝ) * ℓ) ∈ b.base := by
    intro y s
    obtain ⟨hs, hw, hr⟩ := hKmem y.1 y.2
    have ht : |(s : ℝ) * ℓ| ≤ b.level := by
      rw [abs_of_nonneg (mul_nonneg s.2.1 hℓ0.le)]
      exact (mul_le_of_le_one_left hℓ0.le s.2.2).trans hℓb.le
    obtain ⟨w, hw', he, hG⟩ := b.exists_root (φ y.1.1.1) hw.1
      (hr.trans (half_le_self b.side_pos.le)) _ ht
    exact ⟨w, hw', Prod.ext he hG⟩
  obtain ⟨solve, hsolve⟩ := b.exists_solve
  set w : K × unitInterval → (Fin (k + 1) → ℝ) := fun z => solve ⟨_, hbase z.1 z.2⟩ with hw
  have hwbox : ∀ z, w z ∈ b.box := fun z => (hsolve _).1
  have hwflat : ∀ z, b.flatten (w z) = b.flatten (φ z.1.1.1.1) := fun z =>
    congrArg Prod.fst (hsolve _).2
  have hwG : ∀ z, (ChapterII.angle g 1 ∘ φ.symm) (w z) = (z.2 : ℝ) * ℓ := fun z =>
    congrArg Prod.snd (hsolve ⟨_, hbase z.1 z.2⟩).2
  have hsℓ : ∀ s : unitInterval, (s : ℝ) * ℓ ∈ Icc (0 : ℝ) (1 / 2) := fun s =>
    ⟨mul_nonneg s.2.1 hℓ0.le, (mul_le_of_le_one_left hℓ0.le s.2.2).trans hℓ1⟩
  have hgw : ∀ z, g (φ.symm (w z)) = Circle.exp ((z.2 : ℝ) * ℓ) := by
    intro z
    have h := ChapterII.eq_mul_exp_angle g 1 (φ.symm (w z))
    rw [one_mul] at h
    rw [h]
    exact congrArg Circle.exp (hwG z)
  have hmemX : ∀ z, φ.symm (w z) ∈ X := fun z =>
    ⟨_, ⟨(hsℓ z.2).1, (hsℓ z.2).2.trans (by norm_num)⟩, (hgw z).symm⟩
  set κ : K × unitInterval → X := fun z => ⟨φ.symm (w z), hmemX z⟩ with hκ
  have hwc : Continuous w := by
    refine solve.continuous.comp (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · refine b.continuous_flatten.comp (hφc.comp_continuous (hval.comp
        (continuous_subtype_val.comp continuous_fst)) fun z => (hKmem z.1.1 z.1.2).1)
    · exact (continuous_subtype_val.comp continuous_snd).mul continuous_const
  have hκc : Continuous κ :=
    (hφsymm.comp_continuous hwc fun z => htarget (hwbox z)).subtype_mk _
  have hφκ : ∀ z, φ (κ z).1 = w z := fun z => φ.right_inv (htarget (hwbox z))
  have hzero : ∀ y : K, κ (y, 0) = y.1.1 := by
    intro y
    obtain ⟨hs, hbx, _⟩ := hKmem y.1 y.2
    have h1 : w (y, 0) = φ y.1.1.1 := by
      refine b.injOn_pair (hwbox _) hbx (Prod.ext (hwflat _) ?_)
      change (ChapterII.angle g 1 ∘ φ.symm) (w (y, 0)) =
        (ChapterII.angle g 1 ∘ φ.symm) (φ y.1.1.1)
      rw [hwG, hzeroA y.1 hs hbx]
      exact zero_mul _
    refine Subtype.ext ?_
    change φ.symm (w (y, 0)) = y.1.1.1
    rw [h1, φ.left_inv hs]
  refine ⟨U, K, hUo, haU, hUK, hKc, ⟨κ, hκc⟩, ?_, hzero, ?_, ?_, ?_⟩
  · rintro ⟨y, s⟩ ⟨y', s'⟩ he
    have h1 : w (y, s) = w (y', s') := by
      rw [← hφκ, ← hφκ]
      exact congrArg (fun q : X => φ q.1) he
    have h2 : (s : ℝ) * ℓ = (s' : ℝ) * ℓ := by
      rw [← hwG (y, s), ← hwG (y', s'), h1]
    have h3 : s = s' := Subtype.ext (mul_right_cancel₀ hℓ0.ne' h2)
    obtain ⟨hs, hbx, _⟩ := hKmem y.1 y.2
    obtain ⟨hs', hbx', _⟩ := hKmem y'.1 y'.2
    have h4 : b.flatten (φ y.1.1.1) = b.flatten (φ y'.1.1.1) := by
      rw [← hwflat (y, s), ← hwflat (y', s'), h1]
    have h5 : φ y.1.1.1 = φ y'.1.1.1 := by
      refine b.injOn_pair hbx hbx' (Prod.ext h4 ?_)
      change (ChapterII.angle g 1 ∘ φ.symm) (φ y.1.1.1) =
        (ChapterII.angle g 1 ∘ φ.symm) (φ y'.1.1.1)
      rw [hzeroA y.1 hs hbx, hzeroA y'.1 hs' hbx']
    have h6 : y.1.1.1 = y'.1.1.1 := φ.injOn hs hs' h5
    exact Prod.ext (Subtype.ext (Subtype.ext (Subtype.ext h6))) h3
  · rintro ⟨y, s⟩
    change g (φ.symm (w (y, s))) = 1 ↔ s = 0
    rw [hgw]
    constructor
    · intro h
      have h1 := (angle_of_eq_exp (g := g) (y := φ.symm (w (y, s))) (θ := (s : ℝ) * ℓ)
        ⟨by linarith [(hsℓ s).1], (hsℓ s).2.trans (by norm_num)⟩ (hgw (y, s))).2
      have h2 : ChapterII.angle g 1 (φ.symm (w (y, s))) = 0 := by
        have h3 : g (φ.symm (w (y, s))) = 1 := (hgw (y, s)).trans h
        rw [ChapterII.angle, h3, inv_one, one_mul, Circle.coe_one, Complex.arg_one]
      rw [h2] at h1
      exact Subtype.ext ((mul_eq_zero.mp h1.symm).resolve_right hℓ0.ne')
    · rintro rfl
      change Circle.exp (0 * ℓ) = 1
      rw [zero_mul, Circle.exp_zero]
  · set O : Set M := φ.source ∩ φ ⁻¹' {v | b.radius v < b.side / 2 ∧
      |v b.axis - c b.axis| < b.size} ∩ {y | g y ∈ Circle.exp '' Ioo (-1 : ℝ) ℓ} with hO
    have hOo : IsOpen O := by
      have h1 : IsOpen (φ.source ∩ φ ⁻¹' {v | b.radius v < b.side / 2 ∧
          |v b.axis - c b.axis| < b.size}) :=
        hφc.isOpen_inter_preimage (isOpen_extChartAt_source a.1.1)
          ((isOpen_lt b.continuous_radius continuous_const).inter
            (isOpen_lt ((continuous_apply _).sub continuous_const).abs continuous_const))
      have h2 : IsOpen (Circle.exp '' Ioo (-1 : ℝ) ℓ) :=
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo
      exact h1.inter (h2.preimage g.continuous)
    have e : (⟨κ, hκc⟩ : C(K × unitInterval, X)) '' {z | z.1.1 ∈ U ∧ (z.2 : ℝ) < 1} =
        (↑) ⁻¹' O := by
      ext y
      constructor
      · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
        change φ.symm (w (q, s)) ∈ O
        have hwt := htarget (hwbox (q, s))
        have hr : b.radius (w (q, s)) = b.radius (φ q.1.1.1) := by
          rw [← b.radius_flatten, hwflat, b.radius_flatten]
        have hG : |(ChapterII.angle g 1 ∘ φ.symm) (w (q, s))| < b.level := by
          rw [hwG, abs_of_nonneg (mul_nonneg s.2.1 hℓ0.le)]
          exact (mul_le_of_le_one_left hℓ0.le s.2.2).trans_lt hℓb
        refine ⟨⟨φ.map_target hwt, ?_⟩, (s : ℝ) * ℓ,
          ⟨lt_of_lt_of_le (by norm_num) (hsℓ s).1, mul_lt_of_lt_one_left hℓ0 hs⟩,
          (hgw (q, s)).symm⟩
        change b.radius (φ (φ.symm (w (q, s)))) < b.side / 2 ∧ _
        rw [φ.right_inv hwt]
        exact ⟨hr ▸ hq.2.1, b.axis_interior (hwbox _) hG⟩
      · rintro ⟨⟨hs, hv⟩, θ, hθ, he⟩
        obtain ⟨θ', hθ', he'⟩ := y.2
        have h1 := (angle_of_eq_exp (g := g) (y := y.1) (θ := θ)
          ⟨hθ.1.le, hθ.2.le.trans (hℓ1.trans (by norm_num))⟩ he.symm).2
        have h2 := (angle_of_eq_exp (g := g) (y := y.1) (θ := θ')
          ⟨le_trans (by norm_num) hθ'.1, hθ'.2⟩ he'.symm).2
        have hθ0 : 0 ≤ θ := by
          rw [← h1, h2]
          exact hθ'.1
        have hvbox : φ y.1 ∈ b.box := by
          refine ⟨?_, fun i => ?_, fun i hi => ?_⟩
          · have h := extChartAt_target_subset_range a.1.1 (φ.map_source hs)
            rwa [range_manifoldModel] at h
          · by_cases hi : i = b.axis
            · rw [hi]
              exact hv.2.le
            · exact (b.abs_le_radius _ hi).trans (hv.1.le.trans
                ((half_le_self b.side_pos.le).trans b.side_le))
          · exact (b.abs_le_radius _ hi).trans (hv.1.le.trans (half_le_self b.side_pos.le))
        have h0 : |(0 : ℝ)| ≤ b.level := by
          rw [abs_zero]
          exact b.level_pos.le
        obtain ⟨v, hv', hfl, hGv⟩ := b.exists_root (φ y.1) hvbox.1
          (hv.1.le.trans (half_le_self b.side_pos.le)) 0 h0
        have hvt := htarget hv'
        have hgv : g (φ.symm v) = 1 := by
          have h := ChapterII.eq_mul_exp_angle g 1 (φ.symm v)
          rw [one_mul] at h
          rw [h, show ChapterII.angle g 1 (φ.symm v) = 0 from hGv, Circle.exp_zero]
        have hvX : φ.symm v ∈ X :=
          ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [Circle.exp_zero, hgv]⟩
        set q₀ : A := ⟨⟨φ.symm v, hvX⟩, hgv⟩ with hq₀
        have hφq : φ q₀.1.1 = v := φ.right_inv hvt
        have hrv : b.radius v = b.radius (φ y.1) := by
          rw [← b.radius_flatten, hfl, b.radius_flatten]
        have hGv' : |(ChapterII.angle g 1 ∘ φ.symm) v| < b.level := by
          rw [hGv, abs_zero]
          exact b.level_pos
        have hqU : q₀ ∈ U := by
          refine ⟨φ.map_target hvt, ?_, ?_⟩
          · rw [hφq, hrv]
            exact hv.1
          · rw [hφq]
            exact b.axis_interior hv' hGv'
        have hsmem : θ / ℓ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hθ0 hℓ0.le, (div_le_one hℓ0).mpr hθ.2.le⟩
        refine ⟨(⟨q₀, hUK hqU⟩, ⟨θ / ℓ, hsmem⟩), ⟨hqU, (div_lt_one hℓ0).mpr hθ.2⟩,
          Subtype.ext ?_⟩
        change φ.symm (w (⟨q₀, hUK hqU⟩, ⟨θ / ℓ, hsmem⟩)) = y.1
        have h3 : w (⟨q₀, hUK hqU⟩, ⟨θ / ℓ, hsmem⟩) = φ y.1 := by
          refine b.injOn_pair (hwbox _) hvbox (Prod.ext ?_ ?_)
          · refine (hwflat _).trans ?_
            change b.flatten (φ q₀.1.1) = b.flatten (φ y.1)
            rw [hφq, hfl]
          · change (ChapterII.angle g 1 ∘ φ.symm) _ = (ChapterII.angle g 1 ∘ φ.symm) (φ y.1)
            rw [hwG]
            change θ / ℓ * ℓ = ChapterII.angle g 1 (φ.symm (φ y.1))
            rw [div_mul_cancel₀ _ hℓ0.ne', φ.left_inv hs, h1]
        rw [h3, φ.left_inv hs]
    rw [e]
    exact hOo.preimage continuous_subtype_val
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, hsℓ z.2, (hgw z).symm⟩

end Deformation

theorem Splitting.exists_fibreCollar_height {M : CompactManifold.{0} (manifoldModel (k + 1))}
    {f : C(M, Circle)} {B : CompactManifold.{0} (closedModel k)}
    {β : BoundaryParametrization B M} {C : CircleCover f} (S : Splitting β C) :
    ∃ c : LefschetzDuality.Collar (Subtype.val ⁻¹' S.fibre : Set S.above),
      ∀ z, S.height (c.map z).1 ∈ Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨κ, hκ⟩ := exists_levelCollar β S.map S.smooth S.regular S.regular_boundary
  let X : Set M := {y : M | S.map y ∈ Circle.exp '' Icc (0 : ℝ) 1}
  have hXc : IsClosed X :=
    (isCompact_Icc.image Circle.exp.continuous).isClosed.preimage S.map.continuous
  let Y : Set C.total := C.proj ⁻¹' X
  have hYc : IsClosed Y := hXc.preimage C.proj.continuous
  let p : C(Y, X) := ⟨fun y => ⟨C.proj y.1, y.2⟩,
    (C.proj.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hp : IsCoveringMap p := C.isQuotientCoveringMap.isCoveringMap.restrictPreimage X
  let κ' := κ.lift hp
  have hexp : ∀ x : C.total, Circle.exp (S.height x) = S.map (C.proj x) := S.exp_height
  have hF : ∀ x : S.above, x.1 ∈ S.fibre → x.1 ∈ Y := by
    intro x hx
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [← hexp, show S.height x.1 = 0 from hx]
  let F : Set S.above := Subtype.val ⁻¹' S.fibre
  have hbase : ∀ x : F, (⟨x.1.1, hF x.1 x.2⟩ : Y) ∈
      p ⁻¹' ((↑) ⁻¹' {y : M | S.map y = 1} : Set X) := by
    intro x
    change S.map (C.proj x.1.1) = 1
    rw [← hexp, show S.height x.1.1 = 0 from x.2, Circle.exp_zero]
  let ι : F → p ⁻¹' ((↑) ⁻¹' {y : M | S.map y = 1} : Set X) :=
    fun x => ⟨⟨x.1.1, hF x.1 x.2⟩, hbase x⟩
  have hFc : IsClosed F := (isClosed_eq S.height.continuous continuous_const).preimage
    continuous_subtype_val
  have hlift : ∀ (q : p ⁻¹' ((↑) ⁻¹' {y : M | S.map y = 1} : Set X)) (s : unitInterval),
      ∃ θ ∈ Icc (0 : ℝ) (1 / 2), S.height (κ'.map (q, s)).1 = S.height q.1.1 + θ := by
    intro q
    have hq1 : S.map (C.proj q.1.1) = 1 := q.2
    have hθ : ∀ s : unitInterval, ∃ θ ∈ Icc (0 : ℝ) (1 / 2),
        Circle.exp θ = S.map (C.proj (κ'.map (q, s)).1) := by
      intro s
      have h1 := κ.proj_lift hp q s
      have h2 := hκ (⟨p q.1, q.2⟩, s)
      have h3 : C.proj (κ'.map (q, s)).1 = (κ.map (⟨p q.1, q.2⟩, s)).1 :=
        congrArg Subtype.val h1
      rw [h3]
      exact h2
    choose θ hθI hθ using hθ
    have hsmall : ∀ s, θ s ∈ Icc (-1 : ℝ) 1 := fun s =>
      ⟨le_trans (by norm_num) (hθI s).1, (hθI s).2.trans (by norm_num)⟩
    have hangle : ∀ s : unitInterval, ChapterII.angle S.map 1 (C.proj (κ'.map (q, s)).1) =
        θ s := fun s => (angle_of_eq_exp (g := S.map) (y := C.proj (κ'.map (q, s)).1)
      (θ := θ s) (hsmall s) (hθ s).symm).2
    have hdom : ∀ s : unitInterval,
        C.proj (κ'.map (q, s)).1 ∈ ChapterII.angleDomain S.map 1 := fun s =>
      (angle_of_eq_exp (g := S.map) (y := C.proj (κ'.map (q, s)).1) (θ := θ s)
        (hsmall s) (hθ s).symm).1
    have hc : Continuous fun s : unitInterval => (κ'.map (q, s)).1 :=
      continuous_subtype_val.comp (κ'.closedEmbedding.continuous.comp
        (continuous_const.prodMk continuous_id))
    have hθc : Continuous θ := by
      have h : Continuous fun s : unitInterval =>
          (((1 : Circle)⁻¹ * S.map (C.proj (κ'.map (q, s)).1) : Circle) : ℂ) :=
        continuous_subtype_val.comp (continuous_const.mul
          (S.map.continuous.comp (C.proj.continuous.comp hc)))
      have h' : Continuous fun s : unitInterval =>
          ChapterII.angle S.map 1 (C.proj (κ'.map (q, s)).1) :=
        continuous_iff_continuousAt.mpr fun s =>
          ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hdom s)) h.continuousAt
      exact h'.congr hangle
    have hq : Circle.exp (S.height q.1.1) = 1 := (hexp _).trans hq1
    have heq : (fun s : unitInterval => S.height (κ'.map (q, s)).1) =
        fun s => S.height q.1.1 + θ s := by
      refine Circle.isCoveringMap_exp.eq_of_comp_eq (S.height.continuous.comp hc)
        (continuous_const.add hθc) (funext fun s => ?_) 0 ?_
      · change Circle.exp (S.height (κ'.map (q, s)).1) = Circle.exp (S.height q.1.1 + θ s)
        rw [Circle.exp_add, hq, one_mul, hθ, hexp]
      · have h1 := hangle 0
        rw [κ'.zero] at h1
        rw [κ'.zero, ← h1, ChapterII.angle, hq1, inv_one, one_mul, Circle.coe_one,
          Complex.arg_one, add_zero]
    exact fun s => ⟨θ s, hθI s, congrFun heq s⟩
  have hheight : ∀ (x : F) (s : unitInterval),
      S.height (κ'.map (ι x, s)).1 ∈ Icc (0 : ℝ) (1 / 2) := by
    intro x s
    obtain ⟨θ, hθ, he⟩ := hlift (ι x) s
    have h0 : S.height (ι x).1.1 = 0 := x.2
    rwa [he, h0, zero_add]
  have habove : ∀ (x : F) (s : unitInterval), (κ'.map (ι x, s)).1 ∈ S.above := fun x s =>
    (hheight x s).1
  let c : F × unitInterval → S.above := fun z => ⟨(κ'.map (ι z.1, z.2)).1, habove z.1 z.2⟩
  have hιc : IsClosedEmbedding ι := by
    refine ⟨?_, ?_⟩
    · have h1 : IsEmbedding fun x : F => x.1.1 :=
        IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
      exact (h1.codRestrict Y fun x => hF x.1 x.2).codRestrict _ hbase
    · have h : Set.range ι = (fun y => y.1.1) ⁻¹' {x : C.total | S.height x = 0} := by
        ext y
        constructor
        · rintro ⟨x, rfl⟩
          exact x.2
        · intro hy
          exact ⟨⟨⟨y.1.1, hy.symm.le⟩, hy⟩, rfl⟩
      rw [h]
      exact (isClosed_eq S.height.continuous continuous_const).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
  have hcc : IsClosedEmbedding c := by
    have h1 : IsClosedEmbedding fun z : F × unitInterval => (κ'.map (ι z.1, z.2)).1 :=
      hYc.isClosedEmbedding_subtypeVal.comp
        (κ'.closedEmbedding.comp (hιc.prodMap IsClosedEmbedding.id))
    exact ⟨h1.isEmbedding.codRestrict _ _, by
      have h2 : Set.range c = Subtype.val ⁻¹'
          Set.range fun z : F × unitInterval => (κ'.map (ι z.1, z.2)).1 := by
        ext y
        exact ⟨fun ⟨z, e⟩ => ⟨z, congrArg Subtype.val e⟩,
          fun ⟨z, e⟩ => ⟨z, Subtype.ext e⟩⟩
      rw [h2]
      exact h1.isClosed_range.preimage continuous_subtype_val⟩
  refine ⟨⟨c, hcc, fun x => Subtype.ext (congrArg (fun y : Y => y.1) (κ'.zero (ι x))), ?_⟩,
    fun z => hheight z.1 z.2⟩
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp κ'.open_initial
  have h : c '' {z | (z.2 : ℝ) < 1} = {y : S.above | y.1 ∈ O ∧ S.height y.1 < 1} := by
    ext y
    constructor
    · rintro ⟨⟨x, s⟩, hs, rfl⟩
      have h1 : κ'.map (ι x, s) ∈ κ'.map '' {z | (z.2 : ℝ) < 1} := ⟨_, hs, rfl⟩
      rw [← hOeq] at h1
      exact ⟨h1, (hheight x s).2.trans_lt (by norm_num)⟩
    · rintro ⟨hyO, hy1⟩
      have hyY : y.1 ∈ Y := by
        refine ⟨S.height y.1, ⟨y.2, hy1.le⟩, ?_⟩
        exact hexp y.1
      have h1 : (⟨y.1, hyY⟩ : Y) ∈ κ'.map '' {z | (z.2 : ℝ) < 1} := by
        rw [← hOeq]
        exact hyO
      obtain ⟨⟨q, s⟩, hs, he⟩ := h1
      have he' : (κ'.map (q, s)).1 = y.1 := congrArg Subtype.val he
      obtain ⟨θ, hθ, hh⟩ := hlift q s
      rw [he'] at hh
      have hq : Circle.exp (S.height q.1.1) = 1 := (hexp _).trans q.2
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hq
      have hy0 : (0 : ℝ) ≤ S.height y.1 := y.2
      have hn0 : n = 0 := by
        have h2 : (n : ℝ) * (2 * Real.pi) < 1 := by linarith [hθ.1]
        have h3 : -1 < (n : ℝ) * (2 * Real.pi) := by linarith [hθ.2]
        have hπ := Real.two_le_pi
        have h4 : (n : ℝ) < 1 := by
          by_contra h5
          have h6 : (1 : ℝ) ≤ n := not_lt.mp h5
          nlinarith
        have h5 : -1 < (n : ℝ) := by
          by_contra h6
          have h7 : (n : ℝ) ≤ -1 := not_lt.mp h6
          nlinarith
        have h6 : n < 1 := by exact_mod_cast h4
        have h7 : -1 < n := by exact_mod_cast h5
        omega
      have hq0 : S.height q.1.1 = 0 := by rw [hn, hn0, Int.cast_zero, zero_mul]
      have hqF : (⟨q.1.1, hq0.symm.le⟩ : S.above) ∈ F := hq0
      refine ⟨(⟨_, hqF⟩, s), hs, Subtype.ext ?_⟩
      exact he'
  rw [h]
  exact (hO.preimage continuous_subtype_val).inter
    (isOpen_lt (S.height.continuous.comp continuous_subtype_val) continuous_const)

theorem Splitting.nonempty_fibreCollar {M : CompactManifold.{0} (manifoldModel (k + 1))}
    {f : C(M, Circle)} {B : CompactManifold.{0} (closedModel k)}
    {β : BoundaryParametrization B M} {C : CircleCover f} (S : Splitting β C) :
    Nonempty (LefschetzDuality.Collar (Subtype.val ⁻¹' S.fibre : Set S.above)) :=
  let ⟨c, _⟩ := S.exists_fibreCollar_height
  ⟨c⟩

end Novikov.Fibering
