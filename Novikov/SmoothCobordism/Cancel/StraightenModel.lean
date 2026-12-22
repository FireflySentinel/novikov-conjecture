module

public import Novikov.SmoothCobordism.Cancel.StraightenData
public import Novikov.SmoothCobordism.Whitney.GlobalFlow
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff

namespace Novikov.SmoothCobordism.Cancel

namespace ModelData

variable (D : ModelData) {l m : ℕ}

theorem contDiff_κ : ContDiff ℝ ∞ D.κ :=
  (Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).mul contDiff_const).sub contDiff_const)).mul
  (Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub contDiff_id).mul contDiff_const).sub contDiff_const))

theorem κ_nonneg (t : ℝ) : 0 ≤ D.κ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem κ_eq_one : ∀ t ∈ Icc (D.c₁ - D.e0) (D.c₂ + D.e0), D.κ t = 1 := by
  intro t ht
  have hρsq : 0 < D.ρ ^ 2 := pow_pos D.ρ_pos 2
  have h1 : D.fp + D.ρ ^ 2 - D.ρ ^ 2 / 2 ≤ t := ht.1
  have h2 : t ≤ D.fq - D.ρ ^ 2 + D.ρ ^ 2 / 2 := ht.2
  have a1 : 1 ≤ (t - D.fp) * (4 / D.ρ ^ 2) - 1 := by
    have : 2 ≤ (t - D.fp) * (4 / D.ρ ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ hρsq]
      linarith
    linarith
  have a2 : 1 ≤ (D.fq - t) * (4 / D.ρ ^ 2) - 1 := by
    have : 2 ≤ (D.fq - t) * (4 / D.ρ ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ hρsq]
      linarith
    linarith
  change Real.smoothTransition _ * Real.smoothTransition _ = 1
  rw [Real.smoothTransition.one_of_one_le a1, Real.smoothTransition.one_of_one_le a2, mul_one]

theorem κ_eq_zero :
    ∀ t, t ≤ D.fp + D.ρ ^ 2 / 4 ∨ D.fq - D.ρ ^ 2 / 4 ≤ t → D.κ t = 0 := by
  have hρsq : 0 < D.ρ ^ 2 := pow_pos D.ρ_pos 2
  rintro t (h | h)
  · have : (t - D.fp) * (4 / D.ρ ^ 2) - 1 ≤ 0 := by
      have : (t - D.fp) * (4 / D.ρ ^ 2) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ hρsq]
        linarith
      linarith
    change Real.smoothTransition _ * _ = 0
    rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
  · have : (D.fq - t) * (4 / D.ρ ^ 2) - 1 ≤ 0 := by
      have : (D.fq - t) * (4 / D.ρ ^ 2) ≤ 1 := by
        rw [mul_div_assoc', div_le_iff₀ hρsq]
        linarith
      linarith
    change _ * Real.smoothTransition _ = 0
    rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]

theorem mem_Ioo_of_κ_ne_zero : ∀ t, D.κ t ≠ 0 → D.fp < t ∧ t < D.fq := by
  intro t ht
  have hρsq : 0 < D.ρ ^ 2 := pow_pos D.ρ_pos 2
  constructor
  · by_contra h
    exact ht (D.κ_eq_zero t (Or.inl (by linarith [not_lt.mp h])))
  · by_contra h
    exact ht (D.κ_eq_zero t (Or.inr (by linarith [not_lt.mp h])))

theorem eq_add_of_hasDerivAt_κ (φ : ℝ → ℝ) (s0 lo hi : ℝ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (h1 : D.c₁ - D.e0 ≤ s0 + lo) (h2 : s0 + hi ≤ D.c₂ + D.e0)
    (hd : ∀ t ∈ Icc lo hi, HasDerivAt φ (D.κ (φ t)) t) (h0 : φ 0 = s0) :
    ∀ t ∈ Icc lo hi, φ t = s0 + t := by
  obtain ⟨Kκ, hKκ⟩ : ∃ K, LipschitzWith K D.κ := by
    have hsupp : HasCompactSupport D.κ := by
      refine HasCompactSupport.intro (isCompact_Icc (a := D.fp) (b := D.fq)) fun t ht => ?_
      by_contra hne
      exact ht ⟨(D.mem_Ioo_of_κ_ne_zero t hne).1.le,
        (D.mem_Ioo_of_κ_ne_zero t hne).2.le⟩
    exact D.contDiff_κ.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  have hid : ∀ t ∈ Icc lo hi, HasDerivAt (fun t => s0 + t) (D.κ (s0 + t)) t := by
    intro t ht
    rw [D.κ_eq_one _
      ⟨h1.trans (by linarith [ht.1]), le_trans (by linarith [ht.2]) h2⟩]
    exact (hasDerivAt_id t).const_add s0
  have h00 : (0 : ℝ) ∈ Icc lo hi := ⟨hlo, hhi⟩
  rcases hlo.lt_or_eq with hlo' | hlo' <;> rcases hhi.lt_or_eq with hhi' | hhi'
  · exact ODE_solution_unique_of_mem_Icc (v := fun _ => D.κ) (s := fun _ => univ)
      (K := Kκ) (t₀ := 0) (fun _ _ => hKκ.lipschitzOnWith) ⟨hlo', hhi'⟩
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Ioo_subset_Icc_self ht)) (fun _ _ => mem_univ _)
      (fun t ht => (hid t ht).continuousAt.continuousWithinAt)
      (fun t ht => hid t (Ioo_subset_Icc_self ht)) (fun _ _ => mem_univ _)
      (by rw [h0, add_zero])
  · subst hhi'
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => D.κ)
      (s := fun _ => univ) (K := Kκ) (fun _ _ => hKκ.lipschitzOnWith)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun t ht => (hid t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hid t (Ioc_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (by rw [h0, add_zero])
  · subst hlo'
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => D.κ)
      (s := fun _ => univ) (K := Kκ) (fun _ _ => hKκ.lipschitzOnWith)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun t ht => (hid t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hid t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (by rw [h0, add_zero])
  · intro t ht
    have : t = 0 := le_antisymm (hhi' ▸ ht.2) (hlo' ▸ ht.1)
    rw [this, h0, add_zero]

theorem ρ_mem_Ioo : D.ρ ∈ Ioo (0 : ℝ) 1 :=
  ⟨D.ρ_pos, by linarith [D.ρ_lt, D.d_lt]⟩

theorem one_sub_ρ_mem_Ioo : 1 - D.ρ ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [D.ρ_lt, D.d_lt], by linarith [D.ρ_pos]⟩

theorem e0_pos : 0 < D.e0 := half_pos (pow_pos D.ρ_pos 2)

theorem four_mul_ρ_sq_lt : 4 * D.ρ ^ 2 < D.fq - D.fp := by
  have h1 := D.four_d_sq
  have h2 : D.ρ ^ 2 ≤ D.d ^ 2 := pow_le_pow_left₀ D.ρ_pos.le D.ρ_lt.le 2
  have := D.fp_lt_fq
  linarith

theorem τ_pos : 0 < D.τ := by
  have h1 := D.four_mul_ρ_sq_lt
  have h2 := sq_nonneg D.ρ
  change 0 < D.fq - D.ρ ^ 2 - (D.fp + D.ρ ^ 2)
  linarith

theorem c₁_add_τ : D.c₁ + D.τ = D.c₂ := by
  rw [τ]
  ring

theorem c₁_mem_band : D.c₁ ∈ Icc (D.c₁ - D.e0) (D.c₂ + D.e0) := by
  have := D.τ_pos
  have := D.e0_pos
  have := D.c₁_add_τ
  exact ⟨by linarith, by linarith⟩

theorem c₂_mem_band : D.c₂ ∈ Icc (D.c₁ - D.e0) (D.c₂ + D.e0) := by
  have := D.τ_pos
  have := D.e0_pos
  have := D.c₁_add_τ
  exact ⟨by linarith, by linarith⟩

theorem v_neg : ∀ s, s < 0 ∨ 1 < s → D.v s < 0 := by
  rintro s (h | h)
  · rw [D.v_low s (by linarith [D.d_pos])]
    exact h
  · rw [D.v_high s (by linarith [D.d_pos])]
    linarith

theorem Iv_low : ∀ s, s ≤ D.d → ∫ t in (0 : ℝ)..s, D.v t = s ^ 2 / 2 := by
  intro s hs
  have e : ∫ t in (0 : ℝ)..s, D.v t = ∫ t in (0 : ℝ)..s, t :=
    intervalIntegral.integral_congr fun t ht => by
      refine D.v_low t ?_
      rcases le_total 0 s with h | h
      · rw [uIcc_of_le h] at ht
        exact ht.2.trans hs
      · rw [uIcc_of_ge h] at ht
        exact ht.2.trans D.d_pos.le
  rw [e]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (f := fun t => t ^ 2 / 2) (f' := fun t => t) (fun t _ => by
      exact ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num))
    (continuous_id.intervalIntegrable _ _)
  rw [h]
  ring

theorem Iv_high : ∀ s, 1 - D.d ≤ s →
    ∫ t in (0 : ℝ)..s, D.v t = (D.fq - D.fp) / 2 - (1 - s) ^ 2 / 2 := by
  intro s hs
  have vc : Continuous D.v := D.v_smooth.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (vc.intervalIntegrable _ _)
    (vc.intervalIntegrable _ _), D.v_integral]
  have e : ∫ t in (1 : ℝ)..s, D.v t = ∫ t in (1 : ℝ)..s, (1 - t) :=
    intervalIntegral.integral_congr fun t ht => by
      refine D.v_high t ?_
      rcases le_total 1 s with h | h
      · rw [uIcc_of_le h] at ht
        linarith [ht.1, D.d_pos]
      · rw [uIcc_of_ge h] at ht
        exact hs.trans ht.1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := s)
    (f := fun t => -((1 - t) ^ 2 / 2)) (f' := fun t => 1 - t) (fun t _ => by
      have := ((((hasDerivAt_id t).const_sub 1).pow 2).div_const 2).neg
      exact this.congr_deriv (by
        simp only [id_eq]
        ring))
    ((continuous_const.sub continuous_id).intervalIntegrable _ _)
  rw [e, h]
  ring

theorem hasDerivAt_Iv (s : ℝ) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, D.v t) (D.v s) s :=
  (D.v_smooth.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

theorem contDiff_F : ContDiff ℝ ∞ (D.F (l := l) (m := m)) := by
  have Ivs : ContDiff ℝ ∞ fun s => ∫ t in (0 : ℝ)..s, D.v t := by
    refine contDiff_infty_iff_deriv.mpr
      ⟨fun s => (D.hasDerivAt_Iv s).differentiableAt, ?_⟩
    rw [show deriv (fun s => ∫ t in (0 : ℝ)..s, D.v t) = D.v from
      funext fun s => (D.hasDerivAt_Iv s).deriv]
    exact D.v_smooth
  exact (((contDiff_const.add (contDiff_const.mul (Ivs.comp contDiff_fst))).sub
    ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)).add
    ((contDiff_snd.comp contDiff_snd).norm_sq ℝ))

theorem fderiv_F_modelField (u : Model l m) :
    fderiv ℝ D.F u (modelField D.v u) = D.Dm u := by
  have h1 : HasFDerivAt (fun u : Model l m => ∫ t in (0 : ℝ)..u.1, D.v t)
      (D.v u.1 • ContinuousLinearMap.fst ℝ ℝ _) u :=
    (D.hasDerivAt_Iv u.1).comp_hasFDerivAt u hasFDerivAt_fst
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := u.2)).comp u (hasFDerivAt_snd (𝕜 := ℝ) (p := u))
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := u.2)).comp u (hasFDerivAt_snd (𝕜 := ℝ) (p := u))
  have h : HasFDerivAt D.F _ u :=
    ((((h1.const_mul 2).const_add D.fp).sub h2.norm_sq).add h3.norm_sq)
  rw [h.fderiv]
  change 2 * (D.v u.1 * D.v u.1) - 2 • inner ℝ u.2.1 (-u.2.1) + 2 • inner ℝ u.2.2 u.2.2 = _
  rw [inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  change _ = 2 * D.v u.1 ^ 2 + 2 * ‖u.2.1‖ ^ 2 + 2 * ‖u.2.2‖ ^ 2
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem F_axis (s : ℝ) :
    D.F ((s, 0) : Model l m) = D.fp + 2 * ∫ t in (0 : ℝ)..s, D.v t := by
  change D.fp + 2 * (∫ t in (0 : ℝ)..s, D.v t) - ‖(0 : EuclideanSpace ℝ (Fin l))‖ ^ 2 +
    ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2 = _
  rw [norm_zero, norm_zero]
  ring

theorem F_zero_zero : D.F ((0, 0) : Model l m) = D.fp := by
  rw [F_axis, intervalIntegral.integral_same, mul_zero, add_zero]

theorem F_one_zero : D.F ((1, 0) : Model l m) = D.fq := by
  rw [F_axis, D.v_integral]
  ring

theorem strictMonoOn_Iv : StrictMonoOn (fun s => ∫ t in (0 : ℝ)..s, D.v t) (Icc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (fun s _ => (D.hasDerivAt_Iv s).continuousAt.continuousWithinAt)
    (f' := D.v) (fun s _ => (D.hasDerivAt_Iv s).hasDerivWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  exact D.v_pos s hs

theorem Dm_pos (u : Model l m) (hu : D.F u ∈ Ioo D.fp D.fq) : 0 < D.Dm u := by
  refine lt_of_le_of_ne (by
    change 0 ≤ 2 * D.v u.1 ^ 2 + 2 * ‖u.2.1‖ ^ 2 + 2 * ‖u.2.2‖ ^ 2
    positivity) fun h0 => ?_
  have h0' : 2 * D.v u.1 ^ 2 + 2 * ‖u.2.1‖ ^ 2 + 2 * ‖u.2.2‖ ^ 2 = 0 := h0.symm
  have b1 := sq_nonneg (D.v u.1)
  have b2 := sq_nonneg ‖u.2.1‖
  have b3 := sq_nonneg ‖u.2.2‖
  have a1 : D.v u.1 ^ 2 = 0 := by linarith only [h0', b1, b2, b3]
  have a2 : ‖u.2.1‖ ^ 2 = 0 := by linarith only [h0', b1, b2, b3]
  have a3 : ‖u.2.2‖ ^ 2 = 0 := by linarith only [h0', b1, b2, b3]
  have e : u = (u.1, 0) := Prod.ext rfl
    (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp a2)) (norm_eq_zero.mp (sq_eq_zero_iff.mp a3)))
  have hv0' : D.v u.1 = 0 := sq_eq_zero_iff.mp a1
  have h01' : u.1 = 0 ∨ u.1 = 1 := by
    rcases lt_trichotomy u.1 0 with h | h | h
    · exact absurd hv0' (D.v_neg _ (Or.inl h)).ne
    · exact Or.inl h
    rcases lt_trichotomy u.1 1 with h' | h' | h'
    · exact absurd hv0' (D.v_pos _ ⟨h, h'⟩).ne'
    · exact Or.inr h'
    · exact absurd hv0' (D.v_neg _ (Or.inr h')).ne
  rw [e] at hu
  rcases h01' with h | h <;> rw [h] at hu
  · rw [F_zero_zero] at hu
    exact absurd hu.1 (lt_irrefl _)
  · rw [F_one_zero] at hu
    exact absurd hu.2 (lt_irrefl _)

theorem contDiff_Dm : ContDiff ℝ ∞ (D.Dm (l := l) (m := m)) :=
  ((contDiff_const.mul ((D.v_smooth.comp contDiff_fst).pow 2)).add
    (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).norm_sq ℝ))).add
    (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).norm_sq ℝ))

theorem contDiff_hm : ContDiff ℝ ∞
    fun u : Model l m => D.κ (D.F u) / D.Dm u := by
  have hρ0 := D.ρ_pos
  have hρsq : 0 < D.ρ ^ 2 := pow_pos hρ0 2
  refine contDiff_iff_contDiffAt.mpr fun u => ?_
  by_cases hu : D.F u ∈ Ioo D.fp D.fq
  · exact (D.contDiff_κ.comp D.contDiff_F).contDiffAt.div D.contDiff_Dm.contDiffAt
      (D.Dm_pos u hu).ne'
  · have he : (fun u : Model l m => D.κ (D.F u) / D.Dm u) =ᶠ[𝓝 u]
        fun _ => 0 := by
      have hn : ∀ᶠ z : Model l m in 𝓝 u,
          D.F z < D.fp + D.ρ ^ 2 / 4 ∨ D.fq - D.ρ ^ 2 / 4 < D.F z := by
        rcases not_and_or.mp hu with h1 | h1
        · have : D.F u < D.fp + D.ρ ^ 2 / 4 := lt_of_le_of_lt (not_lt.mp h1) (by linarith)
          exact (D.contDiff_F.continuous.continuousAt.eventually_lt_const this).mono
            fun _ => Or.inl
        · have : D.fq - D.ρ ^ 2 / 4 < D.F u := lt_of_lt_of_le (by linarith) (not_lt.mp h1)
          exact (D.contDiff_F.continuous.continuousAt.eventually_const_lt this).mono
            fun _ => Or.inr
      filter_upwards [hn] with z hz
      rw [D.κ_eq_zero (D.F z) (hz.imp le_of_lt le_of_lt), zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem cf_mul_Dm (u : Model l m) (hu : ‖u‖ ≤ 10) :
    D.cf u * D.Dm u = D.κ (D.F u) := by
  have h1 : cancelBump l m u = 1 :=
    (cancelBump l m).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hu)
  change cancelBump l m u * (D.κ (D.F u) / D.Dm u) * D.Dm u = D.κ (D.F u)
  rw [h1, one_mul]
  by_cases h0 : D.κ (D.F u) = 0
  · rw [h0, zero_div, zero_mul]
  · exact div_mul_cancel₀ _
      (D.Dm_pos u (D.mem_Ioo_of_κ_ne_zero _ h0)).ne'

theorem contDiff_cf : ContDiff ℝ ∞ (D.cf (l := l) (m := m)) :=
  (cancelBump l m).contDiff.mul D.contDiff_hm

theorem contDiff_modelField :
    ContDiff ℝ ∞ (modelField D.v : Model l m → Model l m) :=
  (D.v_smooth.comp contDiff_fst).prodMk
    ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd))

theorem contDiff_Yh : ContDiff ℝ ∞ (D.Yh (l := l) (m := m)) :=
  D.contDiff_cf.smul D.contDiff_modelField

theorem hasCompactSupport_Yh : HasCompactSupport (D.Yh (l := l) (m := m)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Model l m) 20) fun u hu => ?_
  have : cancelBump l m u = 0 := (cancelBump l m).zero_of_le_dist (le_of_lt (not_le.mp hu))
  change (cancelBump l m u * (D.κ (D.F u) / D.Dm u)) • modelField D.v u = 0
  rw [this, zero_mul, zero_smul]

def flow : Model l m → ℝ → Model l m :=
  Classical.choose (Whitney.exists_global_flow (D.contDiff_Yh (l := l) (m := m))
    D.hasCompactSupport_Yh)

theorem contDiff_flow : ContDiff ℝ ∞ (uncurry (D.flow (l := l) (m := m))) :=
  (Classical.choose_spec (Whitney.exists_global_flow (D.contDiff_Yh (l := l) (m := m))
    D.hasCompactSupport_Yh)).1

theorem flow_zero (u : Model l m) : D.flow u 0 = u :=
  (Classical.choose_spec (Whitney.exists_global_flow (D.contDiff_Yh (l := l) (m := m))
    D.hasCompactSupport_Yh)).2.1 u

theorem hasDerivAt_flow (u : Model l m) (t : ℝ) :
    HasDerivAt (D.flow u) (D.Yh (D.flow u t)) t :=
  (Classical.choose_spec (Whitney.exists_global_flow (D.contDiff_Yh (l := l) (m := m))
    D.hasCompactSupport_Yh)).2.2 u t

theorem continuous_flow : Continuous (uncurry (D.flow (l := l) (m := m))) :=
  D.contDiff_flow.continuous

theorem continuous_flow_time (u : Model l m) : Continuous fun t => D.flow u t :=
  D.continuous_flow.comp (continuous_const.prodMk continuous_id)

theorem flow_unique (α β : ℝ → Model l m) (t₀ : ℝ) (hα : ∀ t, HasDerivAt α (D.Yh (α t)) t)
    (hβ : ∀ t, HasDerivAt β (D.Yh (β t)) t) (h : α t₀ = β t₀) : α = β := by
  obtain ⟨KY, hKY⟩ := (D.contDiff_Yh (l := l) (m := m)).lipschitzWith_of_hasCompactSupport
    D.hasCompactSupport_Yh (by simp)
  exact ODE_solution_unique_univ (v := fun _ => D.Yh) (s := fun _ => univ) (K := KY)
    (fun _ => hKY.lipschitzOnWith) (fun t => ⟨hα t, mem_univ _⟩) (fun t => ⟨hβ t, mem_univ _⟩) h

theorem flow_flow (u : Model l m) (s t : ℝ) : D.flow (D.flow u s) t = D.flow u (s + t) := by
  have hsh : ∀ r, HasDerivAt (fun r => D.flow u (s + r)) (D.Yh (D.flow u (s + r))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => s + r) 1 r := (hasDerivAt_id r).const_add s
    have := (D.hasDerivAt_flow u (s + r)).scomp r h1
    rwa [one_smul] at this
  exact congrFun (D.flow_unique _ _ 0 (D.hasDerivAt_flow (D.flow u s)) hsh
    (by rw [flow_zero, add_zero])) t

theorem hasDerivAt_F_flow (u : Model l m) (t : ℝ) (hn : ‖D.flow u t‖ ≤ 10) :
    HasDerivAt (fun t => D.F (D.flow u t))
      (D.κ (D.F (D.flow u t))) t := by
  have h := ((D.contDiff_F.differentiable (by simp) (D.flow u t)).hasFDerivAt).comp_hasDerivAt
    t (D.hasDerivAt_flow u t)
  refine h.congr_deriv ?_
  change fderiv ℝ D.F (D.flow u t) (D.cf (D.flow u t) • modelField D.v (D.flow u t)) = _
  rw [map_smul, fderiv_F_modelField, smul_eq_mul, D.cf_mul_Dm _ hn]

theorem F_flow (u : Model l m) (t : ℝ) (hu : D.F u ∈ Icc (D.c₁ - D.e0) (D.c₂ + D.e0))
    (ht : D.F u + t ∈ Icc (D.c₁ - D.e0) (D.c₂ + D.e0))
    (hn : ∀ s ∈ uIcc 0 t, ‖D.flow u s‖ ≤ 10) : D.F (D.flow u t) = D.F u + t := by
  have h0 : uIcc (0 : ℝ) t = Icc (min t 0) (max t 0) := by
    rw [uIcc_comm]
    rfl
  refine D.eq_add_of_hasDerivAt_κ
    (fun t => D.F (D.flow u t)) (D.F u) (min t 0) (max t 0) (min_le_right _ _)
    (le_max_right _ _) (by
      rcases le_total t 0 with h | h
      · rw [min_eq_left h]
        exact ht.1
      · rw [min_eq_right h, add_zero]
        exact hu.1) (by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, add_zero]
        exact hu.2
      · rw [max_eq_left h]
        exact ht.2) (fun s hs => ?_) (by rw [flow_zero]) t ⟨min_le_left _ _, le_max_left _ _⟩
  exact D.hasDerivAt_F_flow u s (hn s (h0 ▸ hs))

theorem flow_snd (u : Model l m) (t : ℝ) :
    (D.flow u t).2.1 = Real.exp (-∫ s in (0 : ℝ)..t, D.cf (D.flow u s)) • u.2.1 ∧
      (D.flow u t).2.2 = Real.exp (∫ s in (0 : ℝ)..t, D.cf (D.flow u s)) • u.2.2 := by
  have cc : Continuous fun s => D.cf (D.flow u s) :=
    D.contDiff_cf.continuous.comp (D.continuous_flow_time u)
  set C : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, D.cf (D.flow u s)
  have Cd : ∀ s, HasDerivAt C (D.cf (D.flow u s)) s := fun s =>
    (cc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have C0 : C 0 = 0 := intervalIntegral.integral_same
  have const : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : ℝ → G),
      (∀ s, HasDerivAt g 0 s) → g t = g 0 := by
    intro G _ _ g hg
    exact is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have dy : ∀ s, HasDerivAt (fun s => (D.flow u s).2.1)
      (-(D.cf (D.flow u s)) • (D.flow u s).2.1) s := by
    intro s
    have h := ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ
      (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))).hasFDerivAt.comp_hasDerivAt s
      (D.hasDerivAt_flow u s)
    refine h.congr_deriv ?_
    change D.cf (D.flow u s) • -(D.flow u s).2.1 =
      -(D.cf (D.flow u s)) • (D.flow u s).2.1
    rw [smul_neg, neg_smul]
  have dz : ∀ s, HasDerivAt (fun s => (D.flow u s).2.2)
      (D.cf (D.flow u s) • (D.flow u s).2.2) s := by
    intro s
    have h := ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ
      (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)))).hasFDerivAt.comp_hasDerivAt s
      (D.hasDerivAt_flow u s)
    exact h
  have ey : Real.exp (C t) • (D.flow u t).2.1 = u.2.1 := by
    have := const (fun s => Real.exp (C s) • (D.flow u s).2.1) fun s => by
      refine ((Cd s).exp.smul (dy s)).congr_deriv ?_
      module
    rw [this, C0, Real.exp_zero, one_smul, flow_zero]
  have ez : Real.exp (-C t) • (D.flow u t).2.2 = u.2.2 := by
    have := const (fun s => Real.exp (-C s) • (D.flow u s).2.2) fun s => by
      refine ((Cd s).neg.exp.smul (dz s)).congr_deriv ?_
      simp only [Pi.neg_apply]
      module
    rw [this, C0, neg_zero, Real.exp_zero, one_smul, flow_zero]
  constructor
  · change _ = Real.exp (-C t) • u.2.1
    rw [← ey, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  · change _ = Real.exp (C t) • u.2.2
    rw [← ez, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem flow_fixed (e : Model l m) (he : e = (0, 0) ∨ e = (1, 0)) (t : ℝ) : D.flow e t = e := by
  have hρsq : 0 < D.ρ ^ 2 := pow_pos D.ρ_pos 2
  have h0 : D.Yh e = 0 := by
    have : D.κ (D.F e) = 0 := by
      rcases he with rfl | rfl
      · rw [F_zero_zero]
        exact D.κ_eq_zero _ (Or.inl (by linarith))
      · rw [F_one_zero]
        exact D.κ_eq_zero _ (Or.inr (by linarith))
    change (cancelBump l m e * (D.κ (D.F e) / D.Dm e)) • modelField D.v e = 0
    rw [this, zero_div, mul_zero, zero_smul]
  exact congrFun (D.flow_unique _ _ 0 (D.hasDerivAt_flow e) (fun r => by
    rw [h0]
    exact hasDerivAt_const r e) (D.flow_zero e)) t

theorem flow_axis : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ,
    (D.flow ((s, 0) : Model l m) t).2 = 0 ∧ (D.flow ((s, 0) : Model l m) t).1 ∈ Ioo (0 : ℝ) 1 := by
  intro s hs t
  have h2 : ∀ t, (D.flow ((s, 0) : Model l m) t).2 = 0 := by
    intro t
    obtain ⟨h1, h2⟩ := D.flow_snd ((s, 0) : Model l m) t
    refine Prod.ext ?_ ?_
    · rw [h1]
      exact smul_zero _
    · rw [h2]
      exact smul_zero _
  refine ⟨h2 t, ?_⟩
  have never : ∀ a : ℝ, (a = 0 ∨ a = 1) → ∀ t, (D.flow ((s, 0) : Model l m) t).1 ≠ a := by
    intro a ha t h
    have e : D.flow ((s, 0) : Model l m) t = (a, 0) := Prod.ext h (h2 t)
    have he : ((a, 0) : Model l m) = (0, 0) ∨ ((a, 0) : Model l m) = (1, 0) := by
      rcases ha with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    have := D.flow_flow ((s, 0) : Model l m) t (-t)
    rw [e, D.flow_fixed _ he, add_neg_cancel, flow_zero] at this
    have hsa : a = s := congrArg Prod.fst this
    rcases ha with h | h <;> rw [h] at hsa
    · exact hs.1.ne hsa
    · exact hs.2.ne' hsa
  have hc : Continuous fun t => (D.flow ((s, 0) : Model l m) t).1 :=
    continuous_fst.comp (D.continuous_flow_time _)
  have h0 : (D.flow ((s, 0) : Model l m) 0).1 = s := by rw [flow_zero]
  constructor
  · by_contra h
    obtain ⟨r, hr⟩ : ∃ r, (D.flow ((s, 0) : Model l m) r).1 = 0 :=
      mem_range_of_exists_le_of_exists_ge hc ⟨t, not_lt.mp h⟩ ⟨0, h0.symm ▸ hs.1.le⟩
    exact never 0 (Or.inl rfl) r hr
  · by_contra h
    obtain ⟨r, hr⟩ : ∃ r, (D.flow ((s, 0) : Model l m) r).1 = 1 :=
      mem_range_of_exists_le_of_exists_ge hc ⟨0, h0.symm ▸ hs.2.le⟩ ⟨t, not_lt.mp h⟩
    exact never 1 (Or.inr rfl) r hr

theorem norm_flow_axis_lt : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ, ‖D.flow ((s, 0) : Model l m) t‖ < 5 := by
  intro s hs t
  obtain ⟨h1, h2⟩ := D.flow_axis (l := l) (m := m) s hs t
  rw [Prod.norm_def, h1, norm_zero, Real.norm_eq_abs, abs_of_pos h2.1]
  exact max_lt (by linarith [h2.2]) (by norm_num)

theorem F_axis_injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    D.F ((s, 0) : Model l m) = D.F ((s', 0) : Model l m) → s = s' := by
  intro s hs s' hs' h
  rw [F_axis, F_axis] at h
  exact D.strictMonoOn_Iv.injOn hs hs' (by linarith)

theorem F_start : D.F ((D.ρ, 0) : Model l m) = D.c₁ := by
  rw [F_axis, D.Iv_low D.ρ D.ρ_lt.le, c₁]
  ring

theorem F_end : D.F ((1 - D.ρ, 0) : Model l m) = D.c₂ := by
  rw [F_axis, D.Iv_high (1 - D.ρ) (by linarith [D.ρ_lt]), c₂]
  ring

theorem F_flow_axis : ∀ s ∈ Ioo (0 : ℝ) 1,
    D.F ((s, 0) : Model l m) ∈ Icc (D.c₁ - D.e0) (D.c₂ + D.e0) → ∀ t,
    D.F ((s, 0) : Model l m) + t ∈ Icc (D.c₁ - D.e0) (D.c₂ + D.e0) →
    D.F (D.flow ((s, 0) : Model l m) t) = D.F ((s, 0) : Model l m) + t := by
  intro s hs h1 t h2
  exact D.F_flow _ _ h1 h2 fun r _ => (D.norm_flow_axis_lt s hs r).le.trans (by norm_num)

theorem flow_start_τ : D.flow ((D.ρ, 0) : Model l m) D.τ = (1 - D.ρ, 0) := by
  have h := D.flow_axis (l := l) (m := m) D.ρ D.ρ_mem_Ioo D.τ
  have hF := D.F_flow_axis (l := l) (m := m) D.ρ D.ρ_mem_Ioo
    (D.F_start ▸ D.c₁_mem_band) D.τ (by rw [F_start, c₁_add_τ]; exact D.c₂_mem_band)
  rw [F_start, c₁_add_τ] at hF
  have e : D.flow ((D.ρ, 0) : Model l m) D.τ = ((D.flow ((D.ρ, 0) : Model l m) D.τ).1, 0) :=
    Prod.ext rfl h.1
  rw [e] at hF ⊢
  rw [D.F_axis_injective _ (Ioo_subset_Icc_self h.2) _
    (Ioo_subset_Icc_self D.one_sub_ρ_mem_Ioo) (hF.trans D.F_end.symm)]

theorem continuous_P : Continuous (D.P (l := l) (m := m)) := by
  refine Continuous.prodMk ?_ continuous_id
  exact ((continuous_const.add (continuous_fst.norm.pow 2)).sub (continuous_snd.norm.pow 2)).sqrt

theorem continuous_Q : Continuous (D.Q (l := l) (m := m)) := by
  refine Continuous.prodMk ?_ continuous_id
  exact continuous_const.sub
    (((continuous_const.sub (continuous_fst.norm.pow 2)).add (continuous_snd.norm.pow 2)).sqrt)

theorem P_zero : D.P (l := l) (m := m) 0 = (D.ρ, 0) := by
  refine Prod.ext ?_ rfl
  change Real.sqrt (D.ρ ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin l))‖ ^ 2 -
    ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2) = D.ρ
  rw [norm_zero, norm_zero, zero_pow two_ne_zero, add_zero, sub_zero, Real.sqrt_sq D.ρ_pos.le]

theorem Q_zero : D.Q (l := l) (m := m) 0 = (1 - D.ρ, 0) := by
  refine Prod.ext ?_ rfl
  change 1 - Real.sqrt (D.ρ ^ 2 - ‖(0 : EuclideanSpace ℝ (Fin l))‖ ^ 2 +
    ‖(0 : EuclideanSpace ℝ (Fin m))‖ ^ 2) = 1 - D.ρ
  rw [norm_zero, norm_zero, zero_pow two_ne_zero, sub_zero, add_zero, Real.sqrt_sq D.ρ_pos.le]

theorem sq_norm_le_of_norm_lt (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))
    (hw : ‖w‖ < D.ρ / 2) : ‖w.1‖ ^ 2 ≤ D.ρ ^ 2 / 4 ∧ ‖w.2‖ ^ 2 ≤ D.ρ ^ 2 / 4 := by
  have h1 := (norm_fst_le w).trans hw.le
  have h2 := (norm_snd_le w).trans hw.le
  constructor
  · have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (D.ρ / 2) ^ 2 = D.ρ ^ 2 / 4 by ring]
  · have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith [show (D.ρ / 2) ^ 2 = D.ρ ^ 2 / 4 by ring]

theorem P_facts (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))
    (hw : ‖w‖ < D.ρ / 2) :
    (D.P w).1 < D.d ∧ D.F (D.P w) = D.c₁ ∧ ContDiffAt ℝ ∞ D.P w ∧
      ‖w.1‖ ^ 2 ≤ D.d ^ 2 ∧ (D.P w).1 ^ 2 + ‖w.2‖ ^ 2 ≤ D.d ^ 2 := by
  obtain ⟨h1, h2⟩ := D.sq_norm_le_of_norm_lt w hw
  have hρsq : 0 < D.ρ ^ 2 := pow_pos D.ρ_pos 2
  have hd2 : D.d ^ 2 = 4 * D.ρ ^ 2 := by
    rw [ρ]
    ring
  set r := D.ρ ^ 2 + ‖w.1‖ ^ 2 - ‖w.2‖ ^ 2 with hr
  have hr0 : 0 < r := by
    have := sq_nonneg ‖w.1‖
    rw [hr]
    linarith
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have hsd : Real.sqrt r < D.d := by
    rw [Real.sqrt_lt' D.d_pos, hd2, hr]
    have := sq_nonneg ‖w.2‖
    linarith
  refine ⟨hsd, ?_, ?_, ?_, ?_⟩
  · change D.fp + 2 * (∫ s in (0 : ℝ)..Real.sqrt r, D.v s) - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = D.c₁
    rw [D.Iv_low _ hsd.le, hsq, c₁, hr]
    ring
  · refine ContDiffAt.prodMk ?_ contDiffAt_id
    exact (((contDiffAt_const.add (contDiffAt_fst.norm_sq ℝ)).sub
      (contDiffAt_snd.norm_sq ℝ))).sqrt hr0.ne'
  · rw [hd2]
    linarith
  · change Real.sqrt r ^ 2 + ‖w.2‖ ^ 2 ≤ _
    rw [hsq, hd2, hr]
    linarith

theorem Q_facts (w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))
    (hw : ‖w‖ < D.ρ / 2) :
    1 - D.d < (D.Q w).1 ∧ D.F (D.Q w) = D.c₂ ∧
      ContDiffAt ℝ ∞ D.Q w ∧
      ((D.Q w).1 - 1) ^ 2 + ‖w.1‖ ^ 2 ≤ D.d ^ 2 ∧ ‖w.2‖ ^ 2 ≤ D.d ^ 2 := by
  obtain ⟨h1, h2⟩ := D.sq_norm_le_of_norm_lt w hw
  have hρsq : 0 < D.ρ ^ 2 := pow_pos D.ρ_pos 2
  have hd2 : D.d ^ 2 = 4 * D.ρ ^ 2 := by
    rw [ρ]
    ring
  set r := D.ρ ^ 2 - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 with hr
  have hr0 : 0 < r := by
    have := sq_nonneg ‖w.2‖
    rw [hr]
    linarith
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  have hsd : Real.sqrt r < D.d := by
    rw [Real.sqrt_lt' D.d_pos, hd2, hr]
    have := sq_nonneg ‖w.1‖
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 1 - D.d < 1 - Real.sqrt r
    linarith
  · change D.fp + 2 * (∫ s in (0 : ℝ)..(1 - Real.sqrt r), D.v s) - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = D.c₂
    rw [D.Iv_high _ (by linarith), sub_sub_cancel, hsq, c₂, hr]
    ring
  · refine ContDiffAt.prodMk (contDiffAt_const.sub ?_) contDiffAt_id
    exact (((contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ)).add
      (contDiffAt_snd.norm_sq ℝ))).sqrt hr0.ne'
  · change (1 - Real.sqrt r - 1) ^ 2 + ‖w.1‖ ^ 2 ≤ _
    rw [show (1 - Real.sqrt r - 1) ^ 2 = Real.sqrt r ^ 2 by ring, hsq, hd2, hr]
    linarith
  · rw [hd2]
    linarith

theorem eq_P (u : Model l m) (hF : D.F u = D.c₁) (h0 : 0 < u.1) (hd' : u.1 ≤ D.d) :
    u = D.P u.2 := by
  refine Prod.ext ?_ rfl
  change u.1 = Real.sqrt (D.ρ ^ 2 + ‖u.2.1‖ ^ 2 - ‖u.2.2‖ ^ 2)
  have e : D.ρ ^ 2 + ‖u.2.1‖ ^ 2 - ‖u.2.2‖ ^ 2 = u.1 ^ 2 := by
    have h : D.fp + 2 * (∫ s in (0 : ℝ)..u.1, D.v s) - ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2 = D.c₁ := hF
    rw [D.Iv_low _ hd', c₁] at h
    linarith
  rw [e, Real.sqrt_sq h0.le]

theorem eq_Q (u : Model l m) (hF : D.F u = D.c₂) (h1 : u.1 < 1) (hd' : 1 - D.d ≤ u.1) :
    u = D.Q u.2 := by
  refine Prod.ext ?_ rfl
  change u.1 = 1 - Real.sqrt (D.ρ ^ 2 - ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2)
  have e : D.ρ ^ 2 - ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2 = (1 - u.1) ^ 2 := by
    have h : D.fp + 2 * (∫ s in (0 : ℝ)..u.1, D.v s) - ‖u.2.1‖ ^ 2 + ‖u.2.2‖ ^ 2 = D.c₂ := hF
    rw [D.Iv_high _ hd', c₂] at h
    linarith
  rw [e, Real.sqrt_sq (by linarith)]
  ring

theorem exists_box : ∃ r > (0 : ℝ), ∀ w ∈ ball
    (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) r, ‖w‖ < D.ρ / 2 ∧
    (∀ t ∈ Icc (-(D.τ + D.e0)) (D.τ + D.e0), ‖D.flow (D.P w) t‖ < 10) ∧
    (D.flow (D.P w) D.τ).1 < 1 ∧ 1 - D.d < (D.flow (D.P w) D.τ).1 ∧
    ‖(D.flow (D.P w) D.τ).2‖ < D.ρ / 2 := by
  have hρ0 := D.ρ_pos
  have hρd := D.ρ_lt
  have h1 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      ‖w‖ < D.ρ / 2 := by
    filter_upwards [Metric.ball_mem_nhds _ (half_pos hρ0)] with w hw
    exact mem_ball_zero_iff.mp hw
  have h2 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      ∀ t ∈ Icc (-(D.τ + D.e0)) (D.τ + D.e0), ‖D.flow (D.P w) t‖ < 10 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : Continuous fun z : (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) × ℝ =>
        ‖D.flow (D.P z.1) z.2‖ :=
      (D.continuous_flow.comp
        ((D.continuous_P.comp continuous_fst).prodMk continuous_snd)).norm
    refine hc.continuousAt.eventually_lt_const ?_
    change ‖D.flow (D.P 0) t‖ < 10
    rw [P_zero]
    exact (D.norm_flow_axis_lt D.ρ D.ρ_mem_Ioo t).trans (by norm_num)
  have hcτ : Continuous fun w : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m) =>
      D.flow (D.P w) D.τ :=
    D.continuous_flow.comp (D.continuous_P.prodMk continuous_const)
  have e0τ : D.flow (D.P (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) D.τ =
      (1 - D.ρ, 0) := by rw [P_zero, flow_start_τ]
  have h3 : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)),
      (D.flow (D.P w) D.τ).1 < 1 ∧ 1 - D.d < (D.flow (D.P w) D.τ).1 ∧
        ‖(D.flow (D.P w) D.τ).2‖ < D.ρ / 2 := by
    refine hcτ.continuousAt.preimage_mem_nhds (t := {u : Model l m |
      u.1 < 1 ∧ 1 - D.d < u.1 ∧ ‖u.2‖ < D.ρ / 2}) (IsOpen.mem_nhds ?_ ?_)
    · exact (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_snd.norm continuous_const))
    · rw [e0τ]
      exact ⟨show 1 - D.ρ < 1 by linarith, show 1 - D.d < 1 - D.ρ by linarith,
        show ‖(0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))‖ < D.ρ / 2 by
          rw [norm_zero]; linarith⟩
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  exact ⟨r, hr, fun w hw => h hw⟩

end ModelData

end Novikov.SmoothCobordism.Cancel
