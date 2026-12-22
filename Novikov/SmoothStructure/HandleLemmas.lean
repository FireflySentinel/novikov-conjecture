module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff InnerProductSpace unitInterval

namespace Novikov

private theorem exists_diffeomorph_of_injective_fderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} (hf : ContDiff ℝ ∞ f)
    (hb : Bijective f) (hd : ∀ a, Injective (fderiv ℝ f a)) :
    ∃ α : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ⇑α = f := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let e := Equiv.ofBijective f hb
  have inv : ContDiff ℝ ∞ e.symm := by
    refine contDiff_iff_contDiffAt.2 fun b => ?_
    let a := e.symm b
    have ab : f a = b := e.apply_symm_apply b
    let L : E ≃L[ℝ] E :=
      (LinearEquiv.ofInjectiveEndo (fderiv ℝ f a : E →ₗ[ℝ] E) (hd a)).toContinuousLinearEquiv
    have hL : HasFDerivAt f (L : E →L[ℝ] E) a := by
      have : (L : E →L[ℝ] E) = fderiv ℝ f a := by
        ext x
        rfl
      rw [this]
      exact (hf.differentiable (by simp) a).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let h := hf.contDiffAt.toOpenPartialHomeomorph f hL hn
    have ha : a ∈ h.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hL hn
    have hbt : b ∈ h.target := ab ▸ h.map_source ha
    have smooth : ContDiffAt ℝ ∞ h.symm b :=
      ab ▸ hf.contDiffAt.to_localInverse hL hn
    refine smooth.congr_of_eventuallyEq (eventuallyEq_of_mem (h.open_target.mem_nhds hbt)
      fun y hy => ?_)
    refine e.symm_apply_eq.2 ?_
    exact (h.right_inv hy).symm
  exact ⟨⟨e, hf.contMDiff, inv.contMDiff⟩, rfl⟩

private theorem exists_radial_profile {a μ M : ℝ} (ha : a < μ) (hM : 0 ≤ M) :
    ∃ (β : ℝ → ℝ) (b : ℝ), ContDiff ℝ ∞ β ∧ (∀ r ≤ a, β r = 0) ∧ (∀ r, b ≤ r → β r = 0) ∧
      (∀ r, 0 ≤ β r) ∧ β μ = M ∧ ∀ r, -1 < deriv β r := by
  let s := Real.smoothTransition
  have sd : Differentiable ℝ s :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  have dc : Continuous (deriv s) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, deriv s x ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      dc.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    by_cases h : x ∈ Icc (0 : ℝ) 1
    · exact (le_abs_self _).trans ((hC x h).trans (le_max_left _ _))
    · have : deriv s x = 0 := by
        rcases not_and_or.1 h with h | h
        · have : s =ᶠ[𝓝 x] fun _ => 0 :=
            eventuallyEq_of_mem (Iio_mem_nhds (not_le.1 h)) fun y hy =>
              Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
          rw [this.deriv_eq, deriv_const]
        · have : s =ᶠ[𝓝 x] fun _ => 1 :=
            eventuallyEq_of_mem (Ioi_mem_nhds (not_le.1 h)) fun y hy =>
              Real.smoothTransition.one_of_one_le (le_of_lt hy)
          rw [this.deriv_eq, deriv_const]
      exact this ▸ le_max_right _ _
  have C0 : 0 ≤ C := (Real.smoothTransition.monotone.deriv_nonneg).trans (hC 0)
  let Λ := M * C + 1
  have Λ0 : 0 < Λ := by
    have := mul_nonneg hM C0
    simp only [Λ]
    linarith
  let p : ℝ → ℝ := fun r => s ((r - a) / (μ - a))
  let q : ℝ → ℝ := fun r => 1 - s ((r - μ) / Λ)
  have pd : ∀ r, HasDerivAt p (deriv s ((r - a) / (μ - a)) * (1 / (μ - a))) r := fun r =>
    (sd _).hasDerivAt.comp r (((hasDerivAt_id r).sub_const a).div_const _)
  have qd : ∀ r, HasDerivAt q (-(deriv s ((r - μ) / Λ) * (1 / Λ))) r := fun r =>
    ((sd _).hasDerivAt.comp r (((hasDerivAt_id r).sub_const μ).div_const _)).const_sub 1
  refine ⟨fun r => M * (p r * q r), μ + Λ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ p :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
    have h2 : ContDiff ℝ ∞ q := contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
    exact contDiff_const.mul (h1.mul h2)
  · intro r hr
    have : p r = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    simp [this]
  · intro r hr
    have : q r = 0 := by
      have : s ((r - μ) / Λ) = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div Λ0).2 (by linarith))
      simp [q, this]
    simp [this]
  · intro r
    exact mul_nonneg hM (mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)))
  · have p1 : p μ = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 ha)).2 le_rfl)
    have q1 : q μ = 1 := by
      have : s ((μ - μ) / Λ) = 0 := by
        rw [sub_self, zero_div]
        exact Real.smoothTransition.zero_of_nonpos le_rfl
      simp only [q, this, sub_zero]
    simp [p1, q1]
  · intro r
    rw [(((pd r).fun_mul (qd r)).const_mul M).deriv]
    have h1 : 0 ≤ deriv s ((r - a) / (μ - a)) * (1 / (μ - a)) * q r :=
      mul_nonneg (mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
        (div_nonneg zero_le_one (sub_pos.2 ha).le))
        (sub_nonneg.2 (Real.smoothTransition.le_one _))
    have h2 : M * (p r * (deriv s ((r - μ) / Λ) * (1 / Λ))) < 1 := by
      have d0 : 0 ≤ deriv s ((r - μ) / Λ) := Real.smoothTransition.monotone.deriv_nonneg
      have : p r * (deriv s ((r - μ) / Λ) * (1 / Λ)) ≤ C * (1 / Λ) := by
        have := mul_le_mul (Real.smoothTransition.le_one ((r - a) / (μ - a)))
          (mul_le_mul_of_nonneg_right (hC ((r - μ) / Λ)) (div_nonneg zero_le_one Λ0.le))
          (mul_nonneg d0 (div_nonneg zero_le_one Λ0.le)) zero_le_one
        simpa [p, s] using this
      refine (mul_le_mul_of_nonneg_left this hM).trans_lt ?_
      rw [mul_one_div, mul_div_assoc', div_lt_one Λ0]
      simp [Λ]
    have := mul_nonneg hM h1
    nlinarith

theorem exists_diffeomorph_engulf_of_handle {k n : ℕ} {l : ℝ} (hl : 1 < l)
    (A : Set (ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)))
    (hA : A ⊆ Icc 0 1 ×ˢ closedBall 0 1 ×ˢ {y | 1 < ‖y‖})
    (hc : IsCompact (A \ {p | ‖p.2.2‖ < l}))
    (hd : Disjoint (A \ {p | ‖p.2.2‖ < l}) {p | ‖p.2.1‖ = 1 ∨ p.1 = 1}) :
    ∃ α : (ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        ≃ₘ⟮𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
          𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))⟯
        (ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)),
      (∀ p, (α p).1 = p.1 ∧ (α p).2.1 = p.2.1) ∧
      (∃ K, IsCompact K ∧ K ⊆ Icc 0 1 ×ˢ closedBall 0 1 ×ˢ {y | 1 < ‖y‖} ∧
        Disjoint K {p | ‖p.2.1‖ = 1 ∨ p.1 = 1} ∧
        ∀ p ∈ Icc 0 1 ×ˢ closedBall 0 1 ×ˢ {y : EuclideanSpace ℝ (Fin n) | 1 < ‖y‖},
          p ∉ K → α p = p) ∧
      A ⊆ α '' (Icc 0 1 ×ˢ closedBall 0 1 ×ˢ {y | 1 < ‖y‖ ∧ ‖y‖ < l}) ∧
      (∀ p, ∃ c : ℝ, 0 ≤ c ∧ (α p).2.2 = (1 + c) • p.2.2) ∧
      (∀ p, ‖p.2.2‖ ≤ 1 → α p = p) ∧
      ∃ L : Set (ℝ × EuclideanSpace ℝ (Fin k)), IsCompact L ∧ L ⊆ Iio 1 ×ˢ ball 0 1 ∧
        ∀ p, (p.1, p.2.1) ∉ L → α p = p := by
  set A' := A \ {p | ‖p.2.2‖ < l} with hA'
  let μ := (1 + l) / 2
  let a := (1 + μ) / 2
  have μ1 : 1 < μ := by simp only [μ]; linarith
  have μl : μ < l := by simp only [μ]; linarith
  have a1 : 1 < a := by simp only [a]; linarith
  have aμ : a < μ := by simp only [a]; linarith
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn
    (continuous_snd.comp continuous_snd).continuousOn
  let M := max R 0 + 1
  have M0 : 0 ≤ M := by positivity
  obtain ⟨β, b, βs, β0, βb, βn, βμ, βd⟩ := exists_radial_profile aμ M0
  let K0 := (fun p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) =>
    (p.1, p.2.1)) '' A'
  have K0c : IsCompact K0 := hc.image (by fun_prop)
  have K0O : K0 ⊆ Iio 1 ×ˢ ball 0 1 := by
    rintro _ ⟨p, hp, rfl⟩
    have h := hA hp.1
    have n1 := disjoint_left.1 hd hp
    refine ⟨lt_of_le_of_ne h.1.2 fun e => n1 (Or.inr e), mem_ball_zero_iff.2 ?_⟩
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 h.2.1) fun e => n1 (Or.inl e)
  obtain ⟨L, Lc, K0L, LO⟩ := exists_compact_between K0c (isOpen_Iio.prod isOpen_ball) K0O
  obtain ⟨χ, χs, χr, χsupp, χ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior K0c.isClosed K0L
  have χ01 : ∀ u, χ u ∈ Icc (0 : ℝ) 1 := fun u => χr (mem_range_self u)
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => β ‖y‖ / ‖y‖
  have ψ0 : ∀ y, ‖y‖ ≤ a → ψ y = 0 := fun y h => by simp [ψ, β0 _ h]
  have ψs : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases h : ‖y‖ < a
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds h)
          fun z hz => ψ0 z (le_of_lt hz))
    · have y0 : y ≠ 0 := fun e => h (by rw [e, norm_zero]; linarith)
      have nd : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖) y :=
        contDiffAt_norm ℝ y0
      exact (βs.contDiffAt.comp y nd).div nd (norm_ne_zero_iff.2 y0)
  have ψn : ∀ y, 0 ≤ ψ y := fun y => div_nonneg (βn _) (norm_nonneg _)
  let F : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) →
      ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
    fun p => (p.1, p.2.1, p.2.2 + (χ (p.1, p.2.1) * ψ p.2.2) • p.2.2)
  have Fs : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) => χ (p.1, p.2.1) :=
      χs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    have h2 : ContDiff ℝ ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) => p.2.2 :=
      contDiff_snd.comp contDiff_snd
    exact contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (h2.add ((h1.mul (ψs.comp h2)).smul h2)))
  have hmono : ∀ c ∈ Icc (0 : ℝ) 1, StrictMono fun r => r + c * β r := by
    intro c hc01
    refine strictMono_of_deriv_pos fun r => ?_
    have bd : DifferentiableAt ℝ β r := βs.differentiable (by simp) r
    rw [((hasDerivAt_id' r).fun_add (bd.hasDerivAt.const_mul c)).deriv]
    have := βd r
    rcases eq_or_lt_of_le hc01.1 with h | h
    · simp [← h]
    · nlinarith [mul_lt_mul_of_pos_left this h, hc01.2]
  have radius : ∀ c ∈ Icc (0 : ℝ) 1, ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y + (c * ψ y) • y‖ = ‖y‖ + c * β ‖y‖ := by
    intro c hc01 y
    have s0 : 0 ≤ c * ψ y := mul_nonneg hc01.1 (ψn y)
    have : y + (c * ψ y) • y = (1 + c * ψ y) • y := by rw [add_smul, one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    rcases eq_or_ne y 0 with h | h
    · simp [h, β0 0 (by linarith)]
    · have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h
      simp only [ψ]
      field_simp
  have Fb : Bijective F := by
    constructor
    · rintro ⟨t, x, y⟩ ⟨t', x', y'⟩ e
      simp only [F, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      set c := χ (t, x) with hc'
      have hc01 : c ∈ Icc (0 : ℝ) 1 := χ01 _
      have r : ‖y‖ = ‖y'‖ := by
        have := congrArg norm e
        rw [radius c hc01, radius c hc01] at this
        exact (hmono c hc01).injective this
      have ψe : ψ y = ψ y' := by simp [ψ, r]
      rw [ψe] at e
      have s0 : 0 < 1 + c * ψ y' := by
        have := mul_nonneg hc01.1 (ψn y')
        linarith
      have : (1 + c * ψ y') • y = (1 + c * ψ y') • y' := by
        rw [add_smul, one_smul, add_smul, one_smul]
        exact e
      rw [smul_right_injective _ s0.ne' this]
    · rintro ⟨t, x, z⟩
      set c := χ (t, x) with hc'
      have hc01 : c ∈ Icc (0 : ℝ) 1 := χ01 _
      have cont : Continuous fun r => r + c * β r :=
        continuous_id.add (continuous_const.mul βs.continuous)
      obtain ⟨r, hr, er⟩ : ∃ r ∈ Icc 0 ‖z‖, r + c * β r = ‖z‖ := by
        refine intermediate_value_Icc (norm_nonneg z) cont.continuousOn ⟨?_, ?_⟩
        · simp [β0 0 (by linarith)]
        · have := mul_nonneg hc01.1 (βn ‖z‖)
          linarith
      rcases eq_or_ne z 0 with h | h
      · refine ⟨(t, x, 0), ?_⟩
        simp [F, h]
      have zn : 0 < ‖z‖ := norm_pos_iff.2 h
      have r0 : 0 < r := by
        refine lt_of_le_of_ne hr.1 fun e => ?_
        rw [← e, β0 0 (by linarith)] at er
        simp at er
        exact zn.ne' (by simp [← er])
      let y := (r / ‖z‖) • z
      have yr : ‖y‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg r0.le zn.le), div_mul_cancel₀ _ zn.ne']
      refine ⟨(t, x, y), ?_⟩
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change y + (c * ψ y) • y = z
      have : y + (c * ψ y) • y = ((1 + c * ψ y) * (r / ‖z‖)) • z := by
        rw [mul_smul (1 + c * ψ y)]
        change y + (c * ψ y) • y = (1 + c * ψ y) • y
        rw [add_smul, one_smul]
      rw [this]
      have : (1 + c * ψ y) * (r / ‖z‖) = 1 := by
        simp only [ψ, yr]
        field_simp
        linarith
      rw [this, one_smul]
  have Fd : ∀ p, Injective (fderiv ℝ F p) := by
    intro p
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have dF := (Fs.differentiable (by simp) p).hasFDerivAt
    have h1 : (fderiv ℝ F p v).1 = v.1 := by
      have d1 : HasFDerivAt (fun q => (F q).1)
          ((ContinuousLinearMap.fst ℝ _ _).comp (fderiv ℝ F p)) p := dF.fst
      have d2 : HasFDerivAt (fun q => (F q).1) (ContinuousLinearMap.fst ℝ _ _) p :=
        hasFDerivAt_fst
      exact congrArg (fun T => T v) (d1.unique d2)
    have h2 : (fderiv ℝ F p v).2.1 = v.2.1 := by
      have d1 : HasFDerivAt (fun q => (F q).2.1) ((ContinuousLinearMap.fst ℝ _ _).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ F p))) p := dF.snd.fst
      have d2 : HasFDerivAt
          (fun q : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) => q.2.1)
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) p :=
        hasFDerivAt_snd.fst
      exact congrArg (fun T => T v) (d1.unique d2)
    have v1 : v.1 = 0 := by rw [← h1, hv]; rfl
    have v2 : v.2.1 = 0 := by rw [← h2, hv]; rfl
    set y := p.2.2 with hy
    set w := v.2.2 with hw
    set c := χ (p.1, p.2.1) with hc'
    have hc01 : c ∈ Icc (0 : ℝ) 1 := χ01 _
    let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => z + (c * ψ z) • z
    let ι : EuclideanSpace ℝ (Fin n) →
        ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) := fun z => (p.1, p.2.1, z)
    have ιd : HasFDerivAt ι ((0 : _ →L[ℝ] ℝ).prod ((0 : _ →L[ℝ] EuclideanSpace ℝ (Fin k)).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have ψd := (ψs.differentiable (by simp) y).hasFDerivAt
    have Gd : HasFDerivAt G (ContinuousLinearMap.id ℝ _ + ((c * ψ y) • ContinuousLinearMap.id ℝ _
        + (c • fderiv ℝ ψ y).smulRight y)) y :=
      (hasFDerivAt_id y).add ((ψd.const_mul c).smul (hasFDerivAt_id y))
    have comp : HasFDerivAt G (((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)).comp ((fderiv ℝ F p).comp ((0 : _ →L[ℝ] ℝ).prod
          ((0 : _ →L[ℝ] EuclideanSpace ℝ (Fin k)).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))))) y := by
      have pe : ι y = p := rfl
      exact ((hasFDerivAt_snd.comp _ hasFDerivAt_snd).comp y ((pe ▸ dF).comp y ιd) :)
    have zero : w + ((c * ψ y) • w + (c * fderiv ℝ ψ y w) • y) = 0 := by
      have := congrArg (fun T => T w) (Gd.unique comp)
      have e : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin k)), w) = v := by
        rw [← v1, ← v2]
      simp only [add_apply, ContinuousLinearMap.coe_id', id_eq, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.prod_apply, zero_apply] at this
      rw [e, hv] at this
      simpa using this
    rcases lt_or_ge ‖y‖ a with h | h
    · have e : ψ =ᶠ[𝓝 y] fun _ => 0 :=
        eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds h)
          fun z hz => ψ0 z (le_of_lt hz)
      have dz : fderiv ℝ ψ y = 0 := by rw [e.fderiv_eq]; simp
      rw [ψ0 y h.le, dz] at zero
      simp at zero
      exact Prod.ext v1 (Prod.ext v2 (by rw [← hw]; exact zero))
    have y0 : y ≠ 0 := fun e => by
      rw [e, norm_zero] at h
      linarith
    have r0 : 0 < ‖y‖ := norm_pos_iff.2 y0
    have bd : DifferentiableAt ℝ β ‖y‖ := βs.differentiable (by simp) _
    have gd : HasDerivAt (fun r => β r / r) ((deriv β ‖y‖ * ‖y‖ - β ‖y‖ * 1) / ‖y‖ ^ 2) ‖y‖ :=
      HasDerivAt.fun_div bd.hasDerivAt (hasDerivAt_id' _) r0.ne'
    have nd : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖) y :=
      (contDiffAt_norm ℝ y0 (n := 1)).differentiableAt one_ne_zero
    have radial : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖) y y = ‖y‖ :=
      nd.fderiv_norm_self
    have chain : fderiv ℝ ψ y = ((deriv β ‖y‖ * ‖y‖ - β ‖y‖ * 1) / ‖y‖ ^ 2) •
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖) y :=
      (gd.comp_hasFDerivAt y nd.hasFDerivAt).fderiv
    have inner : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖) y w = ⟪y, w⟫_ℝ / ‖y‖ := by
      have sq := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      have sq' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2)
          ((2 * ‖y‖) • fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖) y) y := by
        have := nd.hasFDerivAt.pow 2
        simpa using this
      have := congrArg (fun T => T w) (sq.unique sq')
      simp at this
      rw [eq_div_iff r0.ne']
      linarith
    have ip := congrArg (fun z => ⟪y, z⟫_ℝ) zero
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at ip
    rw [chain] at ip
    simp only [smul_apply, smul_eq_mul, inner] at ip
    have key : ⟪y, w⟫_ℝ * (1 + c * deriv β ‖y‖) = 0 := by
      have : ⟪y, w⟫_ℝ + (c * ψ y * ⟪y, w⟫_ℝ +
          c * ((deriv β ‖y‖ * ‖y‖ - β ‖y‖ * 1) / ‖y‖ ^ 2 * (⟪y, w⟫_ℝ / ‖y‖)) * ‖y‖ ^ 2)
          = ⟪y, w⟫_ℝ * (1 + c * deriv β ‖y‖) := by
        simp only [ψ]
        field_simp
        ring
      rw [← this]
      exact ip
    have pos : 0 < 1 + c * deriv β ‖y‖ := by
      have := βd ‖y‖
      rcases eq_or_lt_of_le hc01.1 with h | h
      · simp [← h]
      · nlinarith [mul_lt_mul_of_pos_left this h, hc01.2]
    have yw : ⟪y, w⟫_ℝ = 0 := (mul_eq_zero.1 key).resolve_right pos.ne'
    have dψ : fderiv ℝ ψ y w = 0 := by
      rw [chain]
      simp [inner, yw]
    rw [dψ, mul_zero, zero_smul, add_zero] at zero
    have s0 : 0 < 1 + c * ψ y := by
      have := mul_nonneg hc01.1 (ψn y)
      linarith
    have : (1 + c * ψ y) • w = 0 := by
      rw [add_smul, one_smul]
      exact zero
    have w0 : w = 0 := (smul_eq_zero.1 this).resolve_left s0.ne'
    exact Prod.ext v1 (Prod.ext v2 (by rw [← hw]; exact w0))
  obtain ⟨α, hα⟩ := exists_diffeomorph_of_injective_fderiv Fs Fb Fd
  have first : ∀ p, (α p).1 = p.1 ∧ (α p).2.1 = p.2.1 := fun p => by
    rw [hα]
    exact ⟨rfl, rfl⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) :=
    (fun q : (ℝ × EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin n) => (q.1.1, q.1.2, q.2)) ''
      ((L ∩ Ici 0 ×ˢ univ) ×ˢ (closedBall 0 (max b a) ∩ {y | a ≤ ‖y‖}))
  have Kc : IsCompact K := by
    refine ((Lc.inter_right (isClosed_Ici.prod isClosed_univ)).prod
      ((isCompact_closedBall _ _).inter_right
        (isClosed_le continuous_const continuous_norm))).image (by fun_prop)
  have KS : K ⊆ Icc 0 1 ×ˢ closedBall 0 1 ×ˢ {y | 1 < ‖y‖} ∧
      Disjoint K {p | ‖p.2.1‖ = 1 ∨ p.1 = 1} := by
    have sub : ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 < 1 ∧ ‖p.2.1‖ < 1 ∧ 1 < ‖p.2.2‖ := by
      rintro _ ⟨q, ⟨⟨qL, q0, -⟩, -, qa⟩, rfl⟩
      have h := LO qL
      exact ⟨q0, h.1, mem_ball_zero_iff.1 h.2, a1.trans_le qa⟩
    refine ⟨fun p hp => ?_, disjoint_left.2 fun p hp h => ?_⟩
    · have h := sub p hp
      exact ⟨⟨h.1, h.2.1.le⟩, mem_closedBall_zero_iff.2 h.2.2.1.le, h.2.2.2⟩
    · rcases h with h | h
      · exact (sub p hp).2.2.1.ne h
      · exact (sub p hp).2.1.ne h
  have radial : ∀ p, ∃ c : ℝ, 0 ≤ c ∧ (α p).2.2 = (1 + c) • p.2.2 := by
    intro p
    refine ⟨χ (p.1, p.2.1) * ψ p.2.2, mul_nonneg (χ01 _).1 (ψn _), ?_⟩
    rw [hα, add_smul, one_smul]
  have small : ∀ p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
      ‖p.2.2‖ ≤ 1 → α p = p := by
    intro p hp
    rw [hα]
    have z : ψ p.2.2 = 0 := ψ0 _ (hp.trans a1.le)
    simp [F, z]
  have far : ∀ p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n),
      (p.1, p.2.1) ∉ L → α p = p := by
    intro p hp
    rw [hα]
    have z : χ (p.1, p.2.1) = 0 := by
      by_contra ne
      exact hp (interior_subset (χsupp ▸ (show (p.1, p.2.1) ∈ support χ from ne)))
    simp [F, z]
  refine ⟨α, first, ⟨K, Kc, KS.1, KS.2, fun p hp hpK => ?_⟩, fun p hp => ?_, radial, small, L, Lc,
    LO, far⟩
  · have z : χ (p.1, p.2.1) * ψ p.2.2 = 0 := by
      by_contra ne
      obtain ⟨hχ, hψ⟩ := mul_ne_zero_iff.1 ne
      have inL : (p.1, p.2.1) ∈ L := interior_subset (χsupp ▸ (show (p.1, p.2.1) ∈ support χ
        from hχ))
      have ha' : a ≤ ‖p.2.2‖ := not_lt.1 fun h => hψ (ψ0 _ h.le)
      have hb' : ‖p.2.2‖ ≤ b := not_lt.1 fun h => hψ (by simp [ψ, βb _ h.le])
      exact hpK ⟨((p.1, p.2.1), p.2.2), ⟨⟨inL, hp.1.1, mem_univ _⟩,
        mem_closedBall_zero_iff.2 (hb'.trans (le_max_left _ _)), ha'⟩, rfl⟩
    rw [hα]
    simp [F, z]
  · set q := α.symm p with hq
    have qp : α q = p := α.apply_symm_apply p
    have e1 : q.1 = p.1 := by rw [← qp, (first q).1]
    have e2 : q.2.1 = p.2.1 := by rw [← qp, (first q).2]
    set c := χ (q.1, q.2.1) with hc'
    have hc01 : c ∈ Icc (0 : ℝ) 1 := χ01 _
    have rad : ‖p.2.2‖ = ‖q.2.2‖ + c * β ‖q.2.2‖ := by
      rw [← radius c hc01]
      have : p.2.2 = q.2.2 + (c * ψ q.2.2) • q.2.2 := by
        rw [← qp, hα]
      rw [this]
    have h := hA hp
    have low : 1 < ‖q.2.2‖ := by
      by_contra le
      have : β ‖q.2.2‖ = 0 := β0 _ (by linarith [not_lt.1 le])
      rw [this, mul_zero, add_zero] at rad
      exact le (rad ▸ h.2.2)
    have high : ‖q.2.2‖ < l := by
      by_cases hpl : ‖p.2.2‖ < l
      · have := mul_nonneg hc01.1 (βn ‖q.2.2‖)
        linarith
      have pA' : p ∈ A' := ⟨hp, hpl⟩
      have c1 : c = 1 := by
        refine (χ1 _).1 ?_
        rw [e1, e2]
        exact ⟨p, pA', rfl⟩
      refine lt_trans ((hmono c hc01).lt_iff_lt.1 ?_) μl
      change ‖q.2.2‖ + c * β ‖q.2.2‖ < μ + c * β μ
      rw [← rad, c1, one_mul, βμ]
      have := hR p pA'
      simp only [comp_apply] at this
      have : ‖p.2.2‖ ≤ max R 0 := this.trans (le_max_left _ _)
      simp only [M]
      linarith
    refine ⟨q, ⟨e1 ▸ h.1, e2 ▸ h.2.1, low, high⟩, qp⟩

end Novikov
