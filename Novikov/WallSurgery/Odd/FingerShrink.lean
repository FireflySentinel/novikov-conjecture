module

public import Novikov.WallSurgery.Odd.FingerChoose

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open Novikov.SmoothCobordism (HandleSphere closedModel)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

universe u v

section Model

variable {k : ℕ}

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem squash_nonneg' {t : ℝ} (ht : 0 ≤ t) : 0 ≤ squash t :=
  div_nonneg ht (Real.sqrt_nonneg _)

theorem squash_lt_one' (t : ℝ) : squash t < 1 := (le_abs_self _).trans_lt (abs_squash_lt_one _)

theorem eventually_continuous_lt {g : ℝ → ℝ} (hg : Continuous g) {b : ℝ} (h : g 0 < b) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), g δ < b :=
  hg.continuousAt.tendsto.eventually_lt_const h

theorem eventually_chart_bounds {σ : ℝ} (hσ : 0 < σ) (x1 z1 : F₂) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ (X : F₂) (T : ℝ) (Z : F₂), ‖X - x1‖ < σ * squash 2 → |T| ≤ δ →
      ‖Z‖ ≤ δ → (X, T, Z) ∈ chartOmega σ x1 z1 ∧
        |(chartShiftInv σ x1 z1 (X, T, Z)).2.1| ≤ 1 / 4 ∧
        ‖(chartShiftInv σ x1 z1 (X, T, Z)).2.2‖ ≤ 1 / 4 ∧
        (σ * squash (3 / 2) ≤ ‖X - x1‖ → 1 ≤ ‖(chartShiftInv σ x1 z1 (X, T, Z)).1‖) := by
  have h1 : ∀ᶠ T in 𝓝 (0 : ℝ), |fingerTimeInv T| < 1 / 4 := by
    have hc : ContinuousAt fingerTimeInv 0 :=
      (contDiffAt_fingerTimeInv (by norm_num) (by norm_num)).continuousAt
    have h0 : fingerTimeInv 0 = 0 := by
      have h := fingerTimeInv_fingerTime 0
      rwa [fingerTime_zero] at h
    refine hc.abs.tendsto.eventually_lt_const ?_
    rw [h0, abs_zero]
    norm_num
  have h2 : ∀ᶠ w in 𝓝 (0 : F₂), ‖ballStretch w‖ < 1 / 4 := by
    have hc : ContinuousAt (ballStretch : F₂ → F₂) 0 :=
      (contDiffAt_ballStretch (by rw [norm_zero]; norm_num)).continuousAt
    refine hc.norm.tendsto.eventually_lt_const ?_
    rw [show ballStretch (0 : F₂) = 0 from smul_zero _, norm_zero]
    norm_num
  obtain ⟨ε1, hε1, b1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨ε2, hε2, b2⟩ := Metric.eventually_nhds_iff.1 h2
  have s2 : squash 2 < 1 := squash_lt_one' 2
  have s32 : squash (3 / 2) < squash 2 := strictMono_squash (by norm_num)
  have s1 : squash 1 < squash (3 / 2) := strictMono_squash (by norm_num)
  have d1 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < min ε1 1 :=
    eventually_continuous_lt continuous_id (lt_min hε1 one_pos)
  have d2 : ∀ᶠ δ in 𝓝 (0 : ℝ), σ⁻¹ * (δ + δ / 3 * ‖z1‖) < ε2 := by
    refine eventually_continuous_lt (by fun_prop) ?_
    rw [zero_div, zero_mul, add_zero, mul_zero]
    exact hε2
  have d3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ / 3 * ‖x1‖ < σ * (1 - squash 2) := by
    refine eventually_continuous_lt (by fun_prop) ?_
    rw [zero_div, zero_mul]
    exact mul_pos hσ (sub_pos.2 s2)
  have d4 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ + δ / 3 * ‖z1‖ < σ := by
    refine eventually_continuous_lt (by fun_prop) ?_
    rw [zero_div, zero_mul, add_zero]
    exact hσ
  have d5 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ / 3 * ‖x1‖ < σ * (squash (3 / 2) - squash 1) := by
    refine eventually_continuous_lt (by fun_prop) ?_
    rw [zero_div, zero_mul]
    exact mul_pos hσ (sub_pos.2 s1)
  filter_upwards [d1, d2, d3, d4, d5] with δ e1 e2 e3 e4 e5 X T Z hX hT hZ
  have hT1 : |T| < 1 := hT.trans_lt (e1.trans_le (min_le_right _ _))
  have hT3 : ‖T / 3‖ = |T| / 3 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hx : |T| / 3 * ‖x1‖ ≤ δ / 3 * ‖x1‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT (by norm_num)) (norm_nonneg _)
  have hz : |T| / 3 * ‖z1‖ ≤ δ / 3 * ‖z1‖ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT (by norm_num)) (norm_nonneg _)
  have hXe : X - (1 - T / 3) • x1 = (X - x1) + (T / 3) • x1 := by module
  have hXn : ‖X - (1 - T / 3) • x1‖ < σ := by
    rw [hXe]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, hT3]
    have h := hx.trans_lt e3
    rw [mul_sub, mul_one] at h
    linarith
  have hZn' : ‖Z - (T / 3) • z1‖ ≤ δ + δ / 3 * ‖z1‖ := by
    refine (norm_sub_le _ _).trans (add_le_add hZ ?_)
    rw [norm_smul, hT3]
    exact hz
  have hZn : ‖Z - (T / 3) • z1‖ < σ := hZn'.trans_lt e4
  have hΩ : (X, T, Z) ∈ chartOmega σ x1 z1 :=
    ⟨(abs_lt.1 hT1).1, (abs_lt.1 hT1).2.trans (by norm_num), hXn, hZn⟩
  refine ⟨hΩ, ?_, ?_, fun hf => ?_⟩
  · refine (b1 ?_).le
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hT.trans_lt (e1.trans_le (min_le_left _ _))
  · refine (b2 ?_).le
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hσ.le]
    exact (mul_le_mul_of_nonneg_left hZn' (inv_nonneg.2 hσ.le)).trans_lt e2
  · set y : F₂ := σ⁻¹ • (X - (1 - T / 3) • x1) with hy
    have hy1 : ‖y‖ < 1 := norm_inv_smul_lt_one hσ hXn
    have hyl : squash 1 ≤ ‖y‖ := by
      rw [hy, norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, le_inv_mul_iff₀ hσ, hXe]
      have h3 : ‖X - x1‖ - ‖(T / 3) • x1‖ ≤ ‖X - x1 + (T / 3) • x1‖ := by
        have h4 := norm_sub_le (X - x1 + (T / 3) • x1) ((T / 3) • x1)
        rw [add_sub_cancel_right] at h4
        linarith
      rw [norm_smul, hT3] at h3
      have h := hx.trans_lt e5
      rw [mul_sub] at h
      linarith
    change 1 ≤ ‖ballStretch y‖
    have h5 : squash ‖ballStretch y‖ = ‖y‖ := by
      rw [← norm_ballSquash, ballSquash_ballStretch hy1]
    exact strictMono_squash.le_iff_le.1 (h5 ▸ hyl)

end Model

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

local notation "𝕀" => tubeModel (k + 1) k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r : ℝ}

theorem exists_fingerParameters_of_offset [Finite ι] (hk : 2 ≤ k) (hf : P.IsTubeSystem f)
    (hH : P.IsTubeSystem H) (hs : IsStraightened f H i j a ℓ m r)
    {x1 z1 : EuclideanSpace ℝ (Fin k)} {σ : ℝ} (ho : IsFingerOffset f H i j ℓ r x1 z1 σ) :
    ∃ κ, IsFingerParameters f H i j ℓ m r x1 z1 σ κ := by
  have hσ := ho.σpos
  have hx1 := ho.x1lt
  have hz1 := ho.z1lt
  set Θ : V → P.manifold := chartBase (f i) ℓ σ x1 z1 with hΘ
  have hΘc : Continuous Θ :=
    (continuous_baseChart hf i).comp (contDiff_chartShift σ x1 z1).continuous
  set N : Set V := {v | ‖v.1‖ ≤ 1 ∧ |v.2.1 - fingerHeight v.1| ≤ 1 / 4 ∧ ‖v.2.2‖ ≤ 1 / 4} with hN
  have hbox : ∀ a b c : ℝ, IsCompact (closedBall (0 : F₂) a ×ˢ Icc (-b) b ×ˢ
      closedBall (0 : F₂) c) := fun a b c =>
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hNc : IsCompact N := by
    refine (hbox 1 5 1).of_isClosed_subset ?_ fun v hv => ?_
    · have h1 : Continuous fun v : V => ‖v.1‖ := continuous_fst.norm
      have h2 : Continuous fun v : V => |v.2.1 - fingerHeight v.1| :=
        ((continuous_fst.comp continuous_snd).sub
          (contDiff_fingerHeight.continuous.comp continuous_fst)).abs
      have h3 : Continuous fun v : V => ‖v.2.2‖ := (continuous_snd.comp continuous_snd).norm
      exact (isClosed_le h1 continuous_const).inter
        ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const))
    · obtain ⟨a1, a2, a3⟩ := hv
      have h4 := isFingerHeight.le_four (k := k) v.1
      have h5 := isFingerHeight.nonneg (k := k) v.1
      have h6 := abs_le.1 a2
      exact ⟨mem_closedBall_zero_iff.2 a1, ⟨by linarith [h6.1], by linarith [h6.2]⟩,
        mem_closedBall_zero_iff.2 (a3.trans (by norm_num))⟩
  have hBc : IsCompact (fingerBox k) := by
    refine (hbox 10 10 10).of_isClosed_subset ?_ fun v hv => ?_
    · have h1 : Continuous fun v : V => ‖v.1‖ := continuous_fst.norm
      have h2 : Continuous fun v : V => |v.2.1| := (continuous_fst.comp continuous_snd).abs
      have h3 : Continuous fun v : V => ‖v.2.2‖ := (continuous_snd.comp continuous_snd).norm
      exact (isClosed_le h1 continuous_const).inter
        ((isClosed_le h2 continuous_const).inter (isClosed_le h3 continuous_const))
    · exact ⟨mem_closedBall_zero_iff.2 hv.1, abs_le.1 hv.2.1, mem_closedBall_zero_iff.2 hv.2.2⟩
  have hNK : IsClosed (Θ '' N) := (hNc.image hΘc).isClosed
  have hBK : IsClosed (Θ '' fingerBox k) := (hBc.image hΘc).isClosed
  have hnear : fingerNear σ x1 z1 (f i) ℓ = Θ '' N := rfl
  have hZN : ∀ v ∈ N, v ∉ planeZ k := by
    rintro v ⟨-, a2, -⟩ ⟨h1, h2⟩
    rw [h2, h1, fingerHeight_eq_four (by rw [norm_zero]; norm_num)] at a2
    norm_num at a2
  have hQ : ∀ (y : F₂) (R : ℝ), ‖y‖ ≤ R → ‖σ • ballSquash y‖ ≤ σ * squash R := by
    intro y R hy
    rw [norm_smul, Real.norm_of_nonneg hσ.le, norm_ballSquash]
    exact mul_le_mul_of_nonneg_left (strictMono_squash.monotone hy) hσ.le
  have hgerm : ∀ (b : Bool) (c y : F₂) (ρ : ℝ), ‖y - c‖ < ρ →
      capSphere' b y ∈ germBall (k := k) b c ρ := by
    intro b c y ρ h
    refine ⟨capSphere_mem_capDomain b y 0, ?_⟩
    rwa [capCoord_fst_capSphere]
  have hcont : ∀ l, Continuous fun p : S × F₁ => (H l p).1.1 := fun l =>
    (contMDiff_base hH l).continuous
  have ev1 : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ l, l ≠ j → ∀ s v, ‖v‖ ≤ κ → (H l (s, v)).1.1 ∉ Θ '' N := by
    refine eventually_all.2 fun l => ?_
    by_cases hl : l = j
    · exact Eventually.of_forall fun _ h => absurd hl h
    have h := eventually_notMem_tube (fun p : S × F₁ => (H l p).1.1) (hcont l) (A := univ)
      isCompact_univ hNK (fun s _ ⟨v, hv, h⟩ => by
        rcases core_eq_chartBase hf hs ho h.symm with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
        · exact hl h2
        · exact hZN v hv h1)
    filter_upwards [h] with κ hκ _ s v hv
    exact hκ s (mem_univ _) v hv
  have ev2 : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ s v, ‖v‖ ≤ κ →
      s ∉ germBall (k := k) true x1 (σ * squash (3 / 2)) → (H j (s, v)).1.1 ∉ Θ '' N := by
    have h := eventually_notMem_tube (fun p : S × F₁ => (H j p).1.1) (hcont j)
      (A := (germBall (k := k) true x1 (σ * squash (3 / 2)))ᶜ)
      (isOpen_germBall _ _ _).isClosed_compl.isCompact hNK (fun s hsA ⟨v, hv, h⟩ => by
        rcases core_eq_chartBase hf hs ho h.symm with ⟨-, -, h3⟩ | ⟨h1, -, -⟩
        · refine hsA (h3 ▸ hgerm true x1 _ _ ?_)
          rw [add_sub_cancel_right]
          exact (hQ v.1 1 hv.1).trans_lt
            (mul_lt_mul_of_pos_left (strictMono_squash (by norm_num)) hσ)
        · exact hZN v hv h1)
    filter_upwards [h] with κ hκ s v hv hsA
    exact hκ s hsA v hv
  have ev3 : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ l v, ‖v‖ ≤ κ →
      (H l (basePoint k, v)).1.1 ∉ Θ '' fingerBox k := by
    refine eventually_all.2 fun l => ?_
    have h := eventually_notMem_tube (fun p : S × F₁ => (H l p).1.1) (hcont l)
      (A := {basePoint k}) isCompact_singleton hBK (fun s hsA ⟨v, _, h⟩ => by
        rw [mem_singleton_iff] at hsA
        subst hsA
        rcases core_eq_chartBase hf hs ho h.symm with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
        · obtain ⟨e, he, heq⟩ := exists_norm_one_capSphere (k := k) hk true
          have h4 := capSphere_injective true (heq.trans h3)
          have h5 := norm_smul_ballSquash_add_le hσ.le v.1 x1
          rw [← h4, he] at h5
          linarith
        · obtain ⟨e, he, heq⟩ := exists_norm_one_capSphere (k := k) hk false
          have h4 := capSphere_injective false (heq.trans h3)
          have h5 := norm_smul_ballSquash_add_le hσ.le v.2.2 z1
          rw [← h4, he] at h5
          linarith)
    filter_upwards [h] with κ hκ v hv
    exact hκ _ rfl v hv
  have ev4 : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ l s v, ‖v‖ ≤ κ →
      (l = j → s ∉ germBall (k := k) true x1 (σ * squash 11)) →
      (l = i → s ∉ germBall (k := k) false z1 (σ * squash 11)) →
      (H l (s, v)).1.1 ∉ Θ '' fingerBox k := by
    refine eventually_all.2 fun l => ?_
    set B : Set S := {s | (l = j → s ∉ germBall (k := k) true x1 (σ * squash 11)) ∧
      (l = i → s ∉ germBall (k := k) false z1 (σ * squash 11))} with hB
    have hBc' : IsCompact B := by
      refine IsClosed.isCompact (IsClosed.inter ?_ ?_)
      · by_cases h : l = j
        · simp only [h, forall_const]
          exact (isOpen_germBall _ _ _).isClosed_compl
        · have h' : {s : S | l = j → s ∉ germBall (k := k) true x1 (σ * squash 11)} = univ :=
            eq_univ_of_forall fun _ e => absurd e h
          exact (congrArg IsClosed h').mpr isClosed_univ
      · by_cases h : l = i
        · simp only [h, forall_const]
          exact (isOpen_germBall _ _ _).isClosed_compl
        · have h' : {s : S | l = i → s ∉ germBall (k := k) false z1 (σ * squash 11)} = univ :=
            eq_univ_of_forall fun _ e => absurd e h
          exact (congrArg IsClosed h').mpr isClosed_univ
    have h11 : squash 10 < squash 11 := strictMono_squash (by norm_num)
    have h := eventually_notMem_tube (fun p : S × F₁ => (H l p).1.1) (hcont l) (A := B) hBc' hBK
      (fun s hsB ⟨v, hv, h⟩ => by
        rcases core_eq_chartBase hf hs ho h.symm with ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩
        · refine hsB.1 h2 (h3 ▸ hgerm true x1 _ _ ?_)
          rw [add_sub_cancel_right]
          exact (hQ v.1 10 hv.1).trans_lt (mul_lt_mul_of_pos_left h11 hσ)
        · refine hsB.2 h2 (h3 ▸ hgerm false z1 _ _ ?_)
          rw [add_sub_cancel_right]
          exact (hQ v.2.2 10 hv.2.2).trans_lt (mul_lt_mul_of_pos_left h11 hσ))
    filter_upwards [h] with κ hκ s v hv h1 h2
    exact hκ s ⟨h1, h2⟩ v hv
  set M : ℝ := ‖(m : F₁ →L[ℝ] ℝ × F₂)‖ with hM
  have ev5 : ∀ᶠ κ in 𝓝 (0 : ℝ), ∀ (X : F₂) (T : ℝ) (Z : F₂), ‖X - x1‖ < σ * squash 2 →
      |T| ≤ M * κ → ‖Z‖ ≤ M * κ → (X, T, Z) ∈ chartOmega σ x1 z1 ∧
        |(chartShiftInv σ x1 z1 (X, T, Z)).2.1| ≤ 1 / 4 ∧
        ‖(chartShiftInv σ x1 z1 (X, T, Z)).2.2‖ ≤ 1 / 4 ∧
        (σ * squash (3 / 2) ≤ ‖X - x1‖ → 1 ≤ ‖(chartShiftInv σ x1 z1 (X, T, Z)).1‖) := by
    have h : Tendsto (fun κ : ℝ => M * κ) (𝓝 0) (𝓝 0) := by
      have := (continuous_const_mul M).tendsto 0
      rwa [mul_zero] at this
    exact h.eventually (eventually_chart_bounds hσ x1 z1)
  have ev6 : ∀ᶠ κ in 𝓝 (0 : ℝ), κ < r := Iio_mem_nhds hs.pos
  have ev7 : ∀ᶠ κ in 𝓝 (0 : ℝ), κ < σ / 2 := Iio_mem_nhds (half_pos hσ)
  have ev : ∀ᶠ κ in 𝓝[>] (0 : ℝ), 0 < κ ∧ IsFingerParameters f H i j ℓ m r x1 z1 σ κ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ev1, nhdsWithin_le_nhds ev2,
      nhdsWithin_le_nhds ev3, nhdsWithin_le_nhds ev4, nhdsWithin_le_nhds ev5,
      nhdsWithin_le_nhds ev6, nhdsWithin_le_nhds ev7] with κ h0 e1 e2 e3 e4 e5 e6 e7
    have hκ : 0 < κ := h0
    have hb : ∀ p : S × F₁, ‖(capCoord true p).1 - x1‖ < σ * squash 2 →
        germParam m κ p ∈ chartOmega σ x1 z1 ∧
        |(chartShiftInv σ x1 z1 (germParam m κ p)).2.1| ≤ 1 / 4 ∧
        ‖(chartShiftInv σ x1 z1 (germParam m κ p)).2.2‖ ≤ 1 / 4 ∧
        (σ * squash (3 / 2) ≤ ‖(capCoord true p).1 - x1‖ →
          1 ≤ ‖(chartShiftInv σ x1 z1 (germParam m κ p)).1‖) := by
      intro p hp
      have hy : ‖m (capRadial κ 1 p.2)‖ ≤ M * κ := by
        refine ((m : F₁ →L[ℝ] ℝ × F₂).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [capRadial_one_eq, norm_smul, Real.norm_of_nonneg hκ.le]
        exact mul_le_of_le_one_right hκ.le (norm_ballSquash_lt_one _).le
      exact e5 _ _ _ hp ((norm_fst_le (m (capRadial κ 1 p.2))).trans hy)
        ((norm_snd_le (m (capRadial κ 1 p.2))).trans hy)
    refine ⟨hκ, ⟨hσ, by linarith [norm_nonneg x1], hx1, hz1, ho.x1r, hκ, e6, e7, fun v => ?_,
      fun p _ h => (hb p h).1, fun p _ h => ⟨(hb p h).2.1, (hb p h).2.2.1⟩,
      fun p _ h1 h2 => (hb p h2).2.2.2 h1, e1, e2, e3, e4⟩⟩
    constructor
    · rintro ⟨l, s, h⟩
      rcases core_eq_chartBase hf hs ho h with ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      exacts [Or.inl h1, Or.inr h1]
    · rintro (h | h)
      exacts [⟨j, _, core_planeX hs ho h⟩, ⟨i, _, core_planeZ hs ho h⟩]
  obtain ⟨κ, -, hκ⟩ := ev.exists
  exact ⟨κ, hκ⟩

theorem exists_fingerParameters [Finite ι] (hk : 2 ≤ k) (hf : P.IsTubeSystem f)
    (hH : P.IsTubeSystem H) (hs : IsStraightened f H i j a ℓ m r) :
    ∃ x1 z1 σ κ, IsFingerOffset f H i j ℓ r x1 z1 σ ∧
      IsFingerParameters f H i j ℓ m r x1 z1 σ κ := by
  obtain ⟨x1, z1, σ, ho⟩ := exists_fingerOffset hk hf hH hs
  obtain ⟨κ, hκ⟩ := exists_fingerParameters_of_offset hk hf hH hs ho
  exact ⟨x1, z1, σ, κ, ho, hκ⟩

end Setting

end Novikov.WallSurgery.Odd
