module

public import Novikov.WallSurgery.Odd.HandleSqueezeModel
public import Novikov.HomotopySphere.EvenSurgery.Spheres

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

def bendBump (δ₀ δ₁ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - δ₀ / 2) / (δ₀ / 2)) *
    Real.smoothTransition ((2 - δ₁ / 2 - t) / (δ₁ / 2))

theorem bendBump_of_le {δ₀ δ₁ t : ℝ} (h₀ : 0 < δ₀) (ht : t ≤ δ₀ / 2) : bendBump δ₀ δ₁ t = 0 := by
  rw [bendBump, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

theorem bendBump_of_ge {δ₀ δ₁ t : ℝ} (h₁ : 0 < δ₁) (ht : 2 - δ₁ / 2 ≤ t) :
    bendBump δ₀ δ₁ t = 0 := by
  rw [bendBump, mul_comm, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

theorem bendBump_of_mem {δ₀ δ₁ t : ℝ} (h₀ : 0 < δ₀) (h₁ : 0 < δ₁) (ht₀ : δ₀ ≤ t)
    (ht₁ : t ≤ 2 - δ₁) : bendBump δ₀ δ₁ t = 1 := by
  rw [bendBump, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
    one_mul]
  · rw [one_le_div (by positivity)]
    linarith
  · rw [one_le_div (by positivity)]
    linarith

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))

def bendCut (δ₀ δ₁ : ℝ) (p : F₁ × F₂) : ℝ :=
  bendBump δ₀ δ₁ (p.1 0) *
    Real.smoothTransition (2 - (‖(splitHead k p.1).2‖ ^ 2 + ‖p.2‖ ^ 2))

def bend (δ₀ δ₁ : ℝ) (v p : F₁ × F₂) : F₁ × F₂ := p + bendCut k δ₀ δ₁ p • v

theorem contDiff_bendCut (δ₀ δ₁ : ℝ) : ContDiff ℝ ∞ (bendCut k δ₀ δ₁) := by
  have h₀ : ContDiff ℝ ∞ fun p : F₁ × F₂ => p.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : F₁ × F₂ => (splitHead k p.1).2 :=
    contDiff_snd.comp ((splitHead k).contDiff.comp contDiff_fst)
  unfold bendCut bendBump
  exact ((Real.smoothTransition.contDiff.comp ((h₀.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub h₀).div_const _))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((ht.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ))))

theorem contDiff_bend (δ₀ δ₁ : ℝ) (v : F₁ × F₂) : ContDiff ℝ ∞ (bend k δ₀ δ₁ v) :=
  contDiff_id.add ((contDiff_bendCut k δ₀ δ₁).smul contDiff_const)

theorem hasCompactSupport_bendCut {δ₀ δ₁ : ℝ} (h₀ : 0 < δ₀) (h₁ : 0 < δ₁) :
    HasCompactSupport (bendCut k δ₀ δ₁) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : F₁ × F₂) 3)
    fun p hp => ?_
  have hb : bendBump δ₀ δ₁ (p.1 0) ≠ 0 := left_ne_zero_of_mul hp
  have hc : Real.smoothTransition (2 - (‖(splitHead k p.1).2‖ ^ 2 + ‖p.2‖ ^ 2)) ≠ 0 :=
    right_ne_zero_of_mul hp
  have hx₀ : δ₀ / 2 < p.1 0 := not_le.1 fun h => hb (bendBump_of_le h₀ h)
  have hx₁ : p.1 0 < 2 - δ₁ / 2 := not_le.1 fun h => hb (bendBump_of_ge h₁ h)
  have hq : ‖(splitHead k p.1).2‖ ^ 2 + ‖p.2‖ ^ 2 < 2 := by
    by_contra h
    exact hc (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 h]))
  have hx : ‖p.1‖ ≤ 3 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [norm_sq_splitHead]
    nlinarith [sq_nonneg ‖p.2‖]
  have hy : ‖p.2‖ ≤ 3 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    nlinarith [sq_nonneg ‖(splitHead k p.1).2‖]
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le hx hy

theorem exists_bend_bound {δ₀ δ₁ : ℝ} (h₀ : 0 < δ₀) (h₁ : 0 < δ₁) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : F₁ × F₂, ‖v‖ < ε →
      Injective (bend k δ₀ δ₁ v) ∧ ∀ p, Injective (fderiv ℝ (bend k δ₀ δ₁ v) p) := by
  obtain ⟨L, hL⟩ := (contDiff_bendCut k δ₀ δ₁).lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_bendCut k h₀ h₁) (by simp)
  have hL0 : (0 : ℝ) < L + 1 := add_pos_of_nonneg_of_pos L.coe_nonneg one_pos
  refine ⟨1 / (L + 1), by positivity, fun v hv => ?_⟩
  have hv' : (L : ℝ) * ‖v‖ < 1 := by
    rw [lt_div_iff₀ hL0] at hv
    nlinarith [norm_nonneg v]
  constructor
  · intro p q h
    have e : p - q = (bendCut k δ₀ δ₁ q - bendCut k δ₀ δ₁ p) • v := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.2 (h.trans (add_comm _ _))
    have hn : ‖p - q‖ ≤ (L : ℝ) * ‖v‖ * ‖p - q‖ := by
      conv_lhs => rw [e, norm_smul]
      have h := hL.dist_le_mul q p
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev q p] at h
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans_eq (by ring)
    have h0 : ‖p - q‖ = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (norm_nonneg (p - q)) (Ne.symm hne)
      exact absurd hn (not_le.2 (by simpa using mul_lt_mul_of_pos_right hv' hpos))
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  · intro p
    have hd : HasFDerivAt (bendCut k δ₀ δ₁) (fderiv ℝ (bendCut k δ₀ δ₁) p) p :=
      ((contDiff_bendCut k δ₀ δ₁).differentiable (by simp) p).hasFDerivAt
    have hb : HasFDerivAt (bend k δ₀ δ₁ v)
        (ContinuousLinearMap.id ℝ (F₁ × F₂) + (fderiv ℝ (bendCut k δ₀ δ₁) p).smulRight v) p :=
      (hasFDerivAt_id p).add (hd.smul_const v)
    rw [hb.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    set D := fderiv ℝ (bendCut k δ₀ δ₁) p with hD
    have hx' : x + D x • v = 0 := hx
    have e : x = -(D x • v) := eq_neg_of_add_eq_zero_left hx'
    have hn : ‖x‖ ≤ (L : ℝ) * ‖v‖ * ‖x‖ := by
      conv_lhs => rw [e, norm_neg, norm_smul]
      have h : ‖D x‖ ≤ (L : ℝ) * ‖x‖ :=
        (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right
          (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg x))
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans_eq (by ring)
    by_contra hne
    exact absurd hn (not_le.2 (by simpa using mul_lt_mul_of_pos_right hv' (norm_pos_iff.2 hne)))

theorem bend_of_cut_eq_zero {δ₀ δ₁ : ℝ} {v p : F₁ × F₂} (h : bendCut k δ₀ δ₁ p = 0) :
    bend k δ₀ δ₁ v p = p := by
  rw [bend, h, zero_smul, add_zero]

theorem bend_of_le {δ₀ δ₁ : ℝ} (h₀ : 0 < δ₀) {v p : F₁ × F₂} (hp : p.1 0 ≤ δ₀ / 2) :
    bend k δ₀ δ₁ v p = p :=
  bend_of_cut_eq_zero k (by rw [bendCut, bendBump_of_le h₀ hp, zero_mul])

theorem bend_of_ge {δ₀ δ₁ : ℝ} (h₁ : 0 < δ₁) {v p : F₁ × F₂} (hp : 2 - δ₁ / 2 ≤ p.1 0) :
    bend k δ₀ δ₁ v p = p :=
  bend_of_cut_eq_zero k (by rw [bendCut, bendBump_of_ge h₁ hp, zero_mul])

theorem bendCut_axis (δ₀ δ₁ t : ℝ) : bendCut k δ₀ δ₁ (t • e₀, 0) = bendBump δ₀ δ₁ t := by
  have h₀ : (t • e₀ : F₁) 0 = t := by
    rw [PiLp.smul_apply, PiLp.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  have h₁ : (splitHead k (t • e₀)).2 = 0 := by
    rw [← splitHead_symm_single, splitHead_symm_tail]
  change bendBump δ₀ δ₁ ((t • e₀ : F₁) 0) *
    Real.smoothTransition (2 - (‖(splitHead k (t • e₀)).2‖ ^ 2 + ‖(0 : F₂)‖ ^ 2)) = _
  rw [h₀, h₁, norm_zero, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]

theorem bend_fst_ne {δ₀ δ₁ : ℝ} (h₁ : 0 < δ₁) {v p : F₁ × F₂}
    (hi : Injective (bend k δ₀ δ₁ v)) (hp : p.1 ≠ handleCenter k) :
    (bend k δ₀ δ₁ v p).1 ≠ handleCenter k := by
  intro h
  have hc : bend k δ₀ δ₁ v (handleCenter k, (bend k δ₀ δ₁ v p).2) =
      (handleCenter k, (bend k δ₀ δ₁ v p).2) := by
    refine bend_of_ge k h₁ ?_
    change 2 - δ₁ / 2 ≤ (handleCenter k) 0
    rw [handleCenter, PiLp.single_apply, ite_eq_left rfl]
    linarith
  have e := hi (hc.trans (Prod.ext h.symm rfl))
  exact hp (congrArg Prod.fst e).symm

def pinch (δ₀ δ₁ : ℝ) (v : F₁ × F₂) (q : S × F₁) : S × F₁ :=
  if -1 < q.2 0 then polarMap k (bend k δ₀ δ₁ v (polarInv k q)) else q

theorem pinch_of_le {δ₀ δ₁ : ℝ} (h₁ : 0 < δ₁) {v : F₁ × F₂} {q : S × F₁}
    (hq : q.2 0 ≤ δ₁ / 2) : pinch k δ₀ δ₁ v q = q := by
  unfold pinch
  split_ifs with h
  · have hx : 2 - δ₁ / 2 ≤ (polarInv k q).1 0 := by
      have ha : |(q.1 : F₁) 0| ≤ 1 := by
        have h := PiLp.norm_apply_le (q.1 : F₁) 0
        rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 q.1.2] at h
      change 2 - δ₁ / 2 ≤ (handleCenter k) 0 + (1 + q.2 0) * (q.1 : F₁) 0
      rw [handleCenter, PiLp.single_apply, ite_eq_left rfl]
      have h' := mul_le_mul_of_nonneg_left (abs_le.1 ha).1 (by linarith : 0 ≤ 1 + q.2 0)
      linarith
    rw [bend_of_ge k h₁ hx, polarMap_polarInv k h]
  · rfl

theorem pinch_polarMap {δ₀ δ₁ : ℝ} {v p : F₁ × F₂} (hp : p.1 ≠ handleCenter k) :
    pinch k δ₀ δ₁ v (polarMap k p) = polarMap k (bend k δ₀ δ₁ v p) := by
  have h : -1 < (polarMap k p).2 0 := by
    rw [polarMap_snd_zero]
    linarith [norm_pos_iff.2 (sub_ne_zero.2 hp)]
  rw [pinch, ite_eq_left h, polarInv_polarMap k hp]

theorem injective_pinch {δ₀ δ₁ : ℝ} (h₁ : 0 < δ₁) {v : F₁ × F₂}
    (hi : Injective (bend k δ₀ δ₁ v)) : Injective (pinch k δ₀ δ₁ v) := by
  have key : ∀ q : S × F₁, -1 < q.2 0 → -1 < (pinch k δ₀ δ₁ v q).2 0 := by
    intro q hq
    rw [pinch, ite_eq_left hq, polarMap_snd_zero]
    have h := bend_fst_ne k h₁ hi (polarInv_fst_ne k hq)
    linarith [norm_pos_iff.2 (sub_ne_zero.2 h)]
  have out : ∀ q : S × F₁, ¬-1 < q.2 0 → pinch k δ₀ δ₁ v q = q := fun q hq => ite_eq_right hq
  intro p q h
  by_cases hp : -1 < p.2 0 <;> by_cases hq : -1 < q.2 0
  · have h' := h
    rw [pinch, pinch, ite_eq_left hp, ite_eq_left hq] at h'
    have e := congrArg (polarInv k) h'
    rw [polarInv_polarMap k (bend_fst_ne k h₁ hi (polarInv_fst_ne k hp)),
      polarInv_polarMap k (bend_fst_ne k h₁ hi (polarInv_fst_ne k hq))] at e
    have e' := congrArg (polarMap k) (hi e)
    rwa [polarMap_polarInv k hp, polarMap_polarInv k hq] at e'
  · exact absurd (by rw [← out q hq, ← h]; exact key p hp) hq
  · exact absurd (by rw [← out p hp, h]; exact key q hq) hp
  · rwa [out p hp, out q hq] at h

theorem isLocalDiffeomorph_pinch {δ₀ δ₁ : ℝ} (h₁ : 0 < δ₁) {v : F₁ × F₂}
    (hi : Injective (bend k δ₀ δ₁ v)) (hd : ∀ p, Injective (fderiv ℝ (bend k δ₀ δ₁ v) p)) :
    IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (pinch k δ₀ δ₁ v) := by
  intro q
  have hc : Continuous fun p : S × F₁ => p.2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_snd
  by_cases hq : q.2 0 < δ₁ / 2
  · refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr
      ((Diffeomorph.refl (tubeModel (k + 1) k) (S × F₁) ∞).isLocalDiffeomorph q) ?_
    filter_upwards [hc.continuousAt.eventually_lt_const hq] with p hp
    exact (pinch_of_le k h₁ hp.le).symm
  have hq' : -1 < q.2 0 := by linarith [not_lt.1 hq]
  have ha := isLocalDiffeomorphAt_polarInv k hq'
  have hb : IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) 𝓘(ℝ, F₁ × F₂) ∞ (bend k δ₀ δ₁ v)
      (polarInv k q) :=
    Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
      (contDiff_bend k δ₀ δ₁ v).contDiffOn (mem_univ _) (hd _)
  have hp := isLocalDiffeomorphAt_polarMap k
    (bend_fst_ne k h₁ hi (polarInv_fst_ne k hq'))
  have h := IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := ha) (hg := hb))
    (hg := hp)
  refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr h ?_
  filter_upwards [hc.continuousAt.eventually_const_lt hq'] with p hp
  rw [pinch, ite_eq_left hp]
  rfl

end Novikov.WallSurgery.Odd
