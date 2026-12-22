module

public import Novikov.StableHomeomorphism.End.Cut.Handle
public import Novikov.SmoothCobordism.Whitney.NormalTube
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Topology Metric Filter Module
open Novikov.SmoothCobordism Novikov.SmoothCobordism.Whitney
open scoped Manifold ContDiff

namespace Novikov.EndCollar

universe u

theorem isLocalDiffeomorphAt_of_injective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hr : finrank ℝ E = finrank ℝ F) {f : E → F} {O : Set E}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {x : E} (hx : x ∈ O)
    (hd : Injective (fderiv ℝ f x)) : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := by
  have hb : Bijective (fderiv ℝ f x : E →ₗ[ℝ] F) :=
    ⟨hd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hd⟩
  set A : E ≃L[ℝ] F := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv with hA
  refine isLocalDiffeomorphAt_of_hasMFDerivAt hO hf.contMDiffOn hx A ?_
  have h : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  exact h.hasMFDerivAt

theorem exists_partialDiffeomorph_near_compact {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (hr : finrank ℝ E = finrank ℝ F) {f : E → F} {O K : Set E}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hd : ∀ x ∈ K, Injective (fderiv ℝ f x)) (hinj : InjOn f K) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞,
      K ⊆ Ψ.source ∧ Ψ.source ⊆ O ∧ EqOn f Ψ Ψ.source := by
  have hl : ∀ x ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := fun x hx =>
    isLocalDiffeomorphAt_of_injective_fderiv hr hO hf (hKO hx) (hd x hx)
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hK
    (fun x hx => (hl x hx).contMDiffAt.continuousAt)
    (fun x hx => by
      obtain ⟨Ψ, hx', hΨ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hl x hx)
      refine ⟨Ψ.source, Ψ.open_source.mem_nhds hx', fun p hp q hq h => ?_⟩
      exact Ψ.toPartialEquiv.injOn hp hq ((hΨ hp).symm.trans (h.trans (hΨ hq))))
  set N : Set E := O ∩ interior t ∩ {x | Injective (fderiv ℝ f x)} with hN
  have hNo : IsOpen N := by
    have hopen : IsOpen (O ∩ fderiv ℝ f ⁻¹' {L : E →L[ℝ] F | Injective L}) :=
      (hf.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
        ContinuousLinearMap.isOpen_injective
    have h : N = (O ∩ fderiv ℝ f ⁻¹' {L : E →L[ℝ] F | Injective L}) ∩ interior t := by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
    rw [h]
    exact hopen.inter isOpen_interior
  have hNO : N ⊆ O := fun x hx => hx.1.1
  have hNl : ∀ x ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x := fun x hx =>
    isLocalDiffeomorphAt_of_injective_fderiv hr hO hf hx.1.1 hx.2
  have hNinj : InjOn f N := htinj.mono fun x hx => interior_subset hx.1.2
  have himage : IsOpen (f '' N) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Ψ, hx', hΨ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hNl x hx)
    have hopen : IsOpen (Ψ.target ∩ Ψ.toPartialEquiv.symm ⁻¹' N) :=
      Ψ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Ψ.open_target hNo
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨?_, ?_⟩) ?_
    · rw [hΨ hx']
      exact Ψ.toPartialEquiv.map_source hx'
    · change Ψ.toPartialEquiv.symm (f x) ∈ N
      rw [hΨ hx']
      exact (Ψ.toPartialEquiv.left_inv hx').symm ▸ hx
    · rintro q ⟨hq, hq'⟩
      exact ⟨_, hq', (hΨ (Ψ.toPartialEquiv.map_target hq)).trans (Ψ.toPartialEquiv.right_inv hq)⟩
  set G : F → E := invFunOn f N with hG
  have hGl : ∀ x ∈ N, G (f x) = x := fun x hx => hNinj.leftInvOn_invFunOn hx
  have hGs : ∀ q ∈ f '' N, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ G q := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Ψ, hx', hΨ⟩ := exists_partialDiffeomorph_of_isLocalDiffeomorphAt (hNl x hx)
    have hq : f x ∈ Ψ.target := by
      rw [hΨ hx']
      exact Ψ.toPartialEquiv.map_source hx'
    have hback : Ψ.toPartialEquiv.symm (f x) = x := by
      rw [hΨ hx']
      exact Ψ.toPartialEquiv.left_inv hx'
    have hsmooth := Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hq)
    refine hsmooth.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ q in 𝓝 (f x), Ψ.toPartialEquiv.symm q ∈ N :=
      hsmooth.continuousAt.eventually
        (hNo.mem_nhds (show Ψ.toPartialEquiv.symm (f x) ∈ N from hback.symm ▸ hx))
    filter_upwards [h1, Ψ.open_target.mem_nhds hq] with q hq1 hq2
    have h2 : f (Ψ.toPartialEquiv.symm q) = q :=
      (hΨ (Ψ.toPartialEquiv.map_target hq2)).trans (Ψ.toPartialEquiv.right_inv hq2)
    change G q = Ψ.toPartialEquiv.symm q
    rw [← hGl _ hq1, h2]
  refine ⟨{ toFun := f
            invFun := G
            source := N
            target := f '' N
            map_source' := fun x hx => mem_image_of_mem f hx
            map_target' := fun q hq => invFunOn_mem hq
            left_inv' := hGl
            right_inv' := fun q hq => invFunOn_eq hq
            open_source := hNo
            open_target := himage
            contMDiffOn_toFun := hf.contMDiffOn.mono hNO
            contMDiffOn_invFun := fun q hq => (hGs q hq).contMDiffWithinAt },
    fun x hx => ?_, hNO, fun _ _ => rfl⟩
  have h1 : Injective (fderiv ℝ f x) := hd x hx
  exact ⟨⟨hKO hx, mem_interior_iff_mem_nhds.2 (nhds_le_nhdsSet hx ht)⟩, h1⟩

def radialStep (s : ℝ) : ℝ := (s - 1) * expNegInvGlue (s - 1)

def radialFactor (s : ℝ) : ℝ := Real.sqrt ((1 + radialStep s / s) / (1 + radialStep s))

def radialSquare (s : ℝ) : ℝ := (s + radialStep s) / (1 + radialStep s)

theorem radialStep_of_le {s : ℝ} (h : s ≤ 1) : radialStep s = 0 := by
  rw [radialStep, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h), mul_zero]

theorem radialStep_nonneg (s : ℝ) : 0 ≤ radialStep s := by
  rcases le_or_gt s 1 with h | h
  · rw [radialStep_of_le h]
  · exact mul_nonneg (sub_nonneg.2 h.le) (expNegInvGlue.nonneg _)

theorem contDiff_radialStep : ContDiff ℝ ∞ radialStep :=
  (contDiff_id.sub contDiff_const).mul
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))

theorem contDiff_radialStep_div : ContDiff ℝ ∞ fun s => radialStep s / s := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases lt_or_ge s 1 with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [radialStep_of_le (le_of_lt ht), zero_div]
  · exact contDiff_radialStep.contDiffAt.div contDiffAt_id (one_pos.trans_le h).ne'

theorem radialFactor_base_pos (s : ℝ) :
    0 < (1 + radialStep s / s) / (1 + radialStep s) := by
  have h1 : 0 < 1 + radialStep s := by linarith [radialStep_nonneg s]
  refine div_pos ?_ h1
  rcases le_or_gt s 1 with h | h
  · rw [radialStep_of_le h, zero_div, add_zero]
    exact one_pos
  · have := div_nonneg (radialStep_nonneg s) (one_pos.trans h).le
    linarith

theorem contDiff_radialFactor : ContDiff ℝ ∞ radialFactor := by
  refine ContDiff.sqrt ?_ fun s => (radialFactor_base_pos s).ne'
  exact (contDiff_const.add contDiff_radialStep_div).div
    (contDiff_const.add contDiff_radialStep) fun s => by
      linarith [radialStep_nonneg s]

theorem radialFactor_pos (s : ℝ) : 0 < radialFactor s := Real.sqrt_pos.2 (radialFactor_base_pos s)

theorem radialFactor_of_le {s : ℝ} (h : s ≤ 1) : radialFactor s = 1 := by
  rw [radialFactor, radialStep_of_le h, zero_div, add_zero, div_one, Real.sqrt_one]

theorem mul_radialFactor_sq {s : ℝ} (hs : 0 ≤ s) : s * radialFactor s ^ 2 = radialSquare s := by
  rw [radialFactor, Real.sq_sqrt (radialFactor_base_pos s).le, radialSquare]
  rcases hs.lt_or_eq with h | h
  · rw [mul_div_assoc', mul_add, mul_one, mul_div_cancel₀ _ h.ne']
  · rw [← h, zero_mul, radialStep_of_le zero_le_one, add_zero, zero_div]

theorem hasDerivAt_radialSquare (s : ℝ) :
    HasDerivAt radialSquare ((1 - expNegInvGlue (s - 1)) / (1 + radialStep s) ^ 2) s := by
  have h1 : 0 < 1 + radialStep s := by linarith [radialStep_nonneg s]
  have hE : ∀ u : ℝ, HasDerivAt expNegInvGlue (deriv expNegInvGlue u) u := fun u =>
    ((expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero u).hasDerivAt
  have hkey : (s - 1) ^ 2 * deriv expNegInvGlue (s - 1) = expNegInvGlue (s - 1) := by
    rcases le_or_gt (s - 1) 0 with h | h
    · rw [expNegInvGlue.zero_of_nonpos h]
      have hmin : IsLocalMin expNegInvGlue (s - 1) :=
        Eventually.of_forall fun y => by
          rw [expNegInvGlue.zero_of_nonpos h]
          exact expNegInvGlue.nonneg y
      rw [hmin.deriv_eq_zero, mul_zero]
    · have h2 : HasDerivAt expNegInvGlue (Real.exp (-(s - 1)⁻¹) * ((s - 1) ^ 2)⁻¹) (s - 1) := by
        have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x⁻¹))
            (Real.exp (-(s - 1)⁻¹) * ((s - 1) ^ 2)⁻¹) (s - 1) := by
          have h4 := ((hasDerivAt_inv h.ne').neg).exp
          exact h4.congr_deriv (by rw [neg_neg]; rfl)
        refine h3.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h] with x (hx : 0 < x)
        rw [expNegInvGlue, ite_eq_right hx.not_ge]
      rw [h2.deriv, expNegInvGlue, ite_eq_right h.not_ge]
      have : (s - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h.ne'
      field_simp
  have hd : HasDerivAt radialStep
      (expNegInvGlue (s - 1) + (s - 1) * deriv expNegInvGlue (s - 1)) s := by
    have h2 : HasDerivAt (fun t : ℝ => t - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h3 := (hE (s - 1)).comp s h2
    exact (h2.mul h3).congr_deriv (by simp)
  have h := ((hasDerivAt_id s).add hd).div (hd.const_add 1) h1.ne'
  refine h.congr_deriv ?_
  change ((1 + (expNegInvGlue (s - 1) + (s - 1) * deriv expNegInvGlue (s - 1))) *
      (1 + radialStep s) - (s + radialStep s) *
      (expNegInvGlue (s - 1) + (s - 1) * deriv expNegInvGlue (s - 1))) /
      (1 + radialStep s) ^ 2 = _
  congr 1
  rw [radialStep]
  linear_combination -hkey

theorem radialSquare_deriv_pos (s : ℝ) :
    0 < (1 - expNegInvGlue (s - 1)) / (1 + radialStep s) ^ 2 := by
  have h1 : 0 < 1 + radialStep s := by linarith [radialStep_nonneg s]
  refine div_pos (sub_pos.2 ?_) (pow_pos h1 2)
  unfold expNegInvGlue
  split
  · exact one_pos
  · rename_i h
    exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (inv_pos.2 (not_le.1 h)))

theorem strictMono_radialSquare : StrictMono radialSquare :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_radialSquare s).deriv]
    exact radialSquare_deriv_pos s

theorem radialSquare_one : radialSquare 1 = 1 := by
  rw [radialSquare, radialStep_of_le le_rfl, add_zero, div_one]

theorem radialSquare_lt_two (s : ℝ) : radialSquare s < 2 := by
  have h1 : 0 < 1 + radialStep s := by linarith [radialStep_nonneg s]
  rw [radialSquare, div_lt_iff₀ h1]
  rcases le_or_gt s 1 with h | h
  · rw [radialStep_of_le h]
    linarith
  · have hu : 0 < s - 1 := sub_pos.2 h
    have h2 : -(s - 1)⁻¹ + 1 < Real.exp (-(s - 1)⁻¹) :=
      Real.add_one_lt_exp (neg_ne_zero.2 (inv_ne_zero hu.ne'))
    have h3 : radialStep s = (s - 1) * Real.exp (-(s - 1)⁻¹) := by
      rw [radialStep, expNegInvGlue, ite_eq_right hu.not_ge]
    have h4 := mul_lt_mul_of_pos_left h2 hu
    rw [mul_add, mul_neg, mul_inv_cancel₀ hu.ne', mul_one, ← h3] at h4
    linarith

def radialMap {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  radialFactor (‖x‖ ^ 2) • x

theorem contDiff_radialMap {k : ℕ} : ContDiff ℝ ∞ (radialMap (k := k)) :=
  (contDiff_radialFactor.comp (contDiff_norm_sq ℝ)).smul contDiff_id

theorem norm_radialMap_sq {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖radialMap x‖ ^ 2 = radialSquare (‖x‖ ^ 2) := by
  rw [radialMap, norm_smul, Real.norm_of_nonneg (radialFactor_pos _).le, mul_pow, mul_comm,
    mul_radialFactor_sq (sq_nonneg _)]

theorem radialMap_of_norm_le {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} (h : ‖x‖ ≤ 1) :
    radialMap x = x := by
  rw [radialMap, radialFactor_of_le (pow_le_one₀ (norm_nonneg _) h), one_smul]

theorem norm_radialMap_le_one {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    ‖radialMap x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    ← pow_le_one_iff_of_nonneg (norm_nonneg x) two_ne_zero, norm_radialMap_sq]
  conv_lhs => rw [← radialSquare_one]
  exact strictMono_radialSquare.le_iff_le

theorem norm_radialMap_lt {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ‖radialMap x‖ < 3 / 2 := by
  have h := radialSquare_lt_two (‖x‖ ^ 2)
  rw [← norm_radialMap_sq] at h
  nlinarith [norm_nonneg (radialMap x)]

theorem injective_radialMap {k : ℕ} : Injective (radialMap (k := k)) := by
  intro x y h
  have h1 : radialSquare (‖x‖ ^ 2) = radialSquare (‖y‖ ^ 2) := by
    rw [← norm_radialMap_sq, ← norm_radialMap_sq, h]
  have h2 := strictMono_radialSquare.injective h1
  unfold radialMap at h
  rw [h2] at h
  exact smul_right_injective _ (radialFactor_pos _).ne' h

theorem injective_fderiv_radialMap {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) :
    Injective (fderiv ℝ radialMap x) := by
  set s := ‖x‖ ^ 2 with hs
  have hf : HasDerivAt radialFactor (deriv radialFactor s) s :=
    ((contDiff_radialFactor.differentiable (by simp)) s).hasDerivAt
  have hD : HasFDerivAt radialMap
      (radialFactor s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) +
        (deriv radialFactor s • ((2 : ℝ) • innerSL ℝ x)).smulRight x) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x)
        x := by
      have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      exact h.congr_fderiv (by
        ext v
        simp [two_mul])
    exact (hf.comp_hasFDerivAt x h1).smul (hasFDerivAt_id x)
  have hprod : radialFactor s + 2 * s * deriv radialFactor s ≠ 0 := by
    have h1 : HasDerivAt (fun t => t * radialFactor t ^ 2)
        (1 * radialFactor s ^ 2 + s * (2 * radialFactor s ^ 1 * deriv radialFactor s)) s :=
      (hasDerivAt_id s).mul (hf.pow 2)
    have h2 : HasDerivAt (fun t => t * radialFactor t ^ 2)
        ((1 - expNegInvGlue (s - 1)) / (1 + radialStep s) ^ 2) s := by
      rcases (sq_nonneg ‖x‖).lt_or_eq with h | h
      · refine (hasDerivAt_radialSquare s).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (show 0 < s from h)] with t ht
        exact mul_radialFactor_sq (le_of_lt ht)
      · refine (hasDerivAt_radialSquare s).congr_of_eventuallyEq ?_
        have h0 : s < 1 := by
          rw [hs, ← h]
          exact one_pos
        filter_upwards [Iio_mem_nhds h0] with t ht
        rw [radialFactor_of_le (le_of_lt ht), one_pow, mul_one, radialSquare,
          radialStep_of_le (le_of_lt ht), add_zero, add_zero, div_one]
    have h3 := h1.unique h2
    intro h0
    have h4 : radialFactor s * (radialFactor s + 2 * s * deriv radialFactor s) =
        (1 - expNegInvGlue (s - 1)) / (1 + radialStep s) ^ 2 := by
      rw [← h3]
      ring
    rw [h0, mul_zero] at h4
    exact (radialSquare_deriv_pos s).ne h4
  rw [hD.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  change radialFactor s • v + (deriv radialFactor s * (2 * inner ℝ x v)) • x = 0 at hv
  have h1 := congrArg (fun w => inner ℝ x w) hv
  simp only [inner_add_right, inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq] at h1
  rw [← hs] at h1
  have h2 : inner ℝ x v = (0 : ℝ) := by
    have h3 : (radialFactor s + 2 * s * deriv radialFactor s) * inner ℝ x v = 0 := by
      rw [← h1]
      ring
    exact (mul_eq_zero.1 h3).resolve_left hprod
  rw [h2, mul_zero, mul_zero, zero_smul, add_zero] at hv
  exact (smul_eq_zero.1 hv).resolve_left (radialFactor_pos s).ne'

theorem exists_tube_subset {X : Type*} [TopologicalSpace X] {l : ℕ} {K : Set X} (hK : IsCompact K)
    {O : Set (X × EuclideanSpace ℝ (Fin l))} (hO : IsOpen O) (h : ∀ x ∈ K, (x, 0) ∈ O) :
    ∃ ε > (0 : ℝ), ∀ x ∈ K, ∀ y : EuclideanSpace ℝ (Fin l), ‖y‖ < ε → (x, y) ∈ O := by
  have hsub : K ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin l))) ⊆ O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h0 : y = 0 := hy
    subst h0
    exact h x hx
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma hK isCompact_singleton hO hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  exact ⟨ε, hε, fun x hx y hy => huv ⟨hu hx, hball (mem_ball_zero_iff.2 hy)⟩⟩

theorem radial_derivative_neg {k : ℕ} {a : EuclideanSpace ℝ (Fin k) → ℝ}
    {D : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ} {x : EuclideanSpace ℝ (Fin k)}
    (hD : HasFDerivAt a D x) (hx : ‖x‖ = 1) (h0 : ∀ y, ‖y‖ = 1 → a y = 0)
    (hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), a (x + t • x) < 0) (hd : D ≠ 0) : D x < 0 := by
  refine lt_of_le_of_ne ?_ fun hx0 => hd ?_
  · refine le_of_tendsto (hD.hasLineDerivAt x).tendsto_slope_zero_right ?_
    filter_upwards [hn, eventually_mem_nhdsWithin] with t h1 (ht : 0 < t)
    rw [h0 x hx, sub_zero, smul_eq_mul]
    exact (mul_neg_of_pos_of_neg (inv_pos.2 ht) h1).le
  · have tangent : ∀ w : EuclideanSpace ℝ (Fin k), inner ℝ x w = (0 : ℝ) → D w = 0 := by
      intro w hw
      set N : ℝ → ℝ := fun h => (Real.sqrt (1 + h ^ 2 * ‖w‖ ^ 2))⁻¹ with hN
      set γ : ℝ → EuclideanSpace ℝ (Fin k) := fun h => N h • (x + h • w) with hγ
      have hnorm : ∀ h : ℝ, ‖x + h • w‖ = Real.sqrt (1 + h ^ 2 * ‖w‖ ^ 2) := fun h => by
        rw [← Real.sqrt_sq (norm_nonneg (x + h • w)), norm_add_sq_real, inner_smul_right, hw,
          hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring_nf
      have hpos : ∀ h : ℝ, 0 < Real.sqrt (1 + h ^ 2 * ‖w‖ ^ 2) := fun h =>
        Real.sqrt_pos.2 (by positivity)
      have hzero : ∀ h, a (γ h) = 0 := fun h => by
        refine h0 _ ?_
        change ‖N h • (x + h • w)‖ = 1
        rw [norm_smul, hnorm, Real.norm_of_nonneg (inv_nonneg.2 (hpos h).le),
          inv_mul_cancel₀ (hpos h).ne']
      have hN0 : HasDerivAt N 0 0 := by
        have h1 : HasDerivAt (fun h : ℝ => 1 + h ^ 2 * ‖w‖ ^ 2) 0 0 := by
          have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)).const_add 1
          exact h2.congr_deriv (by simp)
        have h3 := (h1.sqrt (by simp)).inv (hpos 0).ne'
        exact h3.congr_deriv (by simp)
      have hlin : HasDerivAt (fun h : ℝ => x + h • w) w 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
        simpa using this
      have hγ0 : γ 0 = x := by
        simp [hγ, hN]
      have hγd : HasDerivAt γ w 0 := by
        have h := hN0.smul hlin
        refine h.congr_deriv ?_
        simp [hN]
      have h1 : HasDerivAt (a ∘ γ) (D w) 0 := by
        rw [← hγ0] at hD
        exact hD.comp_hasDerivAt 0 hγd
      have h2 : HasDerivAt (a ∘ γ) 0 0 := by
        rw [show a ∘ γ = fun _ => 0 from funext hzero]
        exact hasDerivAt_const 0 0
      exact h1.unique h2
    refine ContinuousLinearMap.ext fun v => ?_
    set c : ℝ := inner ℝ x v with hc
    have horth : inner ℝ x (v - c • x) = (0 : ℝ) := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx, ← hc]
      ring
    have h1 := tangent _ horth
    rw [map_sub, map_smul, hx0, smul_zero, sub_zero] at h1
    exact h1

theorem injective_fderiv_univBall {l : ℕ} {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin l)) :
    Injective (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin l)) r) y) := by
  set σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin l)) :=
    OpenPartialHomeomorph.univBall 0 r with hσ
  have hσs : σ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hσt : σ.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have hσc : ContDiff ℝ ∞ σ := OpenPartialHomeomorph.contDiff_univBall
  have h1 : HasFDerivAt σ (fderiv ℝ σ y) y := ((hσc.differentiable (by simp)) y).hasFDerivAt
  have h2 : σ y ∈ ball (0 : EuclideanSpace ℝ (Fin l)) r :=
    hσt ▸ σ.map_source (hσs.symm ▸ mem_univ y)
  have h3 : ContDiffOn ℝ ∞ σ.symm (ball 0 r) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have h4 : HasFDerivAt σ.symm (fderiv ℝ σ.symm (σ y)) (σ y) :=
    ((h3.contDiffAt (isOpen_ball.mem_nhds h2)).differentiableAt (by simp)).hasFDerivAt
  have h5 := h4.comp y h1
  have h6 : (σ.symm ∘ σ) = id := funext fun z => σ.left_inv (hσs.symm ▸ mem_univ z)
  rw [h6] at h5
  have h7 := h5.unique (hasFDerivAt_id y)
  exact LeftInverse.injective (g := fderiv ℝ σ.symm (σ y)) fun v => DFunLike.congr_fun h7 v

theorem exists_straightening {k l : ℕ} {U : Set (HandleSpace k l)} (hU : IsOpen U)
    (hUK : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 2 → (x, 0) ∈ U) {g : HandleSpace k l → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (hpos : ∀ x, ‖x‖ < 1 → 0 < g (x, 0))
    (hzero : ∀ x, ‖x‖ = 1 → g (x, 0) = 0) (hneg : ∀ x, 1 < ‖x‖ → ‖x‖ ≤ 2 → g (x, 0) < 0)
    (hd : ∀ x, ‖x‖ = 1 → fderiv ℝ (fun x => g (x, 0)) x ≠ 0) :
    ∃ Θ : HandleSpace k l → HandleSpace k l, (∀ p, Θ p ∈ U) ∧ Injective Θ ∧
      (∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, HandleSpace k l) 𝓘(ℝ, HandleSpace k l) ∞ Θ p) ∧
      (∀ x, ‖x‖ ≤ 1 → Θ (x, 0) = (x, 0)) ∧ ∀ p, 0 ≤ g (Θ p) ↔ ‖p.1‖ ≤ 1 := by
  classical
  set a : EuclideanSpace ℝ (Fin k) → ℝ := fun x => g (x, 0) with ha
  set Ao : Set (EuclideanSpace ℝ (Fin k)) := {x | (x, 0) ∈ U} with hAo
  have hAoo : IsOpen Ao := hU.preimage (continuous_id.prodMk continuous_const)
  have hi : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin k) =>
      ((x, 0) : HandleSpace k l) := contDiff_id.prodMk contDiff_const
  have has : ContDiffOn ℝ ∞ a Ao := hg.comp hi.contDiffOn fun x hx => hx
  have haD : ∀ x ∈ Ao, HasFDerivAt a (fderiv ℝ a x) x := fun x hx =>
    ((has.contDiffAt (hAoo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hsign : ∀ x, ‖x‖ ≤ 2 → (0 ≤ a x ↔ ‖x‖ ≤ 1) := fun x hx => by
    rcases lt_trichotomy ‖x‖ 1 with h | h | h
    · exact iff_of_true (hpos x h).le h.le
    · exact iff_of_true (hzero x h).ge h.le
    · exact iff_of_false (hneg x h hx).not_ge h.not_ge
  set R : EuclideanSpace ℝ (Fin k) → ℝ := fun x => fderiv ℝ a x x with hR
  have hRc : ContinuousOn R Ao :=
    (has.continuousOn_fderiv_of_isOpen hAoo (by simp)).clm_apply continuousOn_id
  have hRs : ∀ x, ‖x‖ = 1 → R x < 0 := by
    intro x hx
    have hxA : x ∈ Ao := hUK x (by linarith)
    refine radial_derivative_neg (haD x hxA) hx hzero ?_ (hd x hx)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h1 : ‖x + t • x‖ = 1 + t := by
      rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul], norm_smul, hx, mul_one,
        Real.norm_of_nonneg (by linarith [ht.1])]
    exact hneg _ (by rw [h1]; linarith [ht.1]) (by rw [h1]; linarith [ht.2])
  obtain ⟨δ, hδ0, hδ1, hδR⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin k), |‖x‖ ^ 2 - 1| ≤ δ → R x < 0 := by
    set V : Set (EuclideanSpace ℝ (Fin k)) := Ao ∩ R ⁻¹' Iio 0 with hV
    have hVo : IsOpen V := hRc.isOpen_inter_preimage hAoo isOpen_Iio
    have hC : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin k)) 2 \ V) :=
      (isCompact_closedBall _ _).diff hVo
    obtain ⟨c, hc0, hc⟩ := hC.exists_forall_le' (a := (0 : ℝ))
      (f := fun x : EuclideanSpace ℝ (Fin k) => |‖x‖ ^ 2 - 1|)
      (by fun_prop) fun x hx => by
        refine abs_pos.2 fun h => hx.2 ?_
        have h1 : ‖x‖ = 1 :=
          (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 h)
        exact ⟨hUK x (by linarith), hRs x h1⟩
    refine ⟨min (c / 2) (1 / 2), lt_min (half_pos hc0) (by norm_num), min_le_right _ _,
      fun x hx => ?_⟩
    have h1 := abs_le.1 (hx.trans (min_le_right _ _))
    have h2 : ‖x‖ ≤ 2 := by nlinarith [norm_nonneg x]
    by_contra hn
    have h3 := hc x ⟨mem_closedBall_zero_iff.2 h2, fun h => hn h.2⟩
    have h4 := hx.trans (min_le_left _ _)
    linarith
  set K : Set (EuclideanSpace ℝ (Fin k)) := {x | |‖x‖ ^ 2 - 1| ≤ δ} with hK
  have hK2 : ∀ x ∈ K, ‖x‖ ≤ 2 := fun x hx => by
    have h1 := abs_le.1 (show |‖x‖ ^ 2 - 1| ≤ δ from hx)
    nlinarith [norm_nonneg x]
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 2).of_isClosed_subset ?_
      fun x hx => mem_closedBall_zero_iff.2 (hK2 x hx)
    exact isClosed_le ((continuous_norm.pow 2).sub continuous_const).abs continuous_const
  set b : ContDiffBump (1 : ℝ) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩ with hb
  set β : EuclideanSpace ℝ (Fin k) → ℝ := fun x => b (‖x‖ ^ 2) with hβ
  have hβ1 : ∀ x : EuclideanSpace ℝ (Fin k), |‖x‖ ^ 2 - 1| ≤ δ / 4 → β x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by rwa [mem_closedBall, Real.dist_eq])
  have hβ0 : ∀ x : EuclideanSpace ℝ (Fin k), δ / 2 ≤ |‖x‖ ^ 2 - 1| → β x = 0 := fun x hx =>
    b.zero_of_le_dist (by rwa [Real.dist_eq])
  have hβs : ContDiff ℝ ∞ β := (b.contDiff (n := ⊤)).comp (contDiff_norm_sq ℝ)
  set H : HandleSpace k l × ℝ → HandleSpace k l × ℝ := fun z =>
    (z.1, a ((1 + z.2) • z.1.1) - a z.1.1 - β z.1.1 * (g z.1 - a z.1.1)) with hH
  set V : Set (HandleSpace k l × ℝ) :=
    {z | z.1 ∈ U ∧ z.1.1 ∈ Ao ∧ (1 + z.2) • z.1.1 ∈ Ao} with hV
  have hVo : IsOpen V := (hU.preimage continuous_fst).inter
    ((hAoo.preimage (continuous_fst.comp continuous_fst)).inter
      (hAoo.preimage ((continuous_const.add continuous_snd).smul
        (continuous_fst.comp continuous_fst))))
  have hHs : ContDiffOn ℝ ∞ H V := by
    have h1 : ContDiff ℝ ∞ fun z : HandleSpace k l × ℝ => (1 + z.2) • z.1.1 :=
      (contDiff_const.add contDiff_snd).smul (contDiff_fst.comp contDiff_fst)
    have h2 : ContDiffOn ℝ ∞ (fun z : HandleSpace k l × ℝ => a ((1 + z.2) • z.1.1)) V :=
      has.comp h1.contDiffOn fun z hz => hz.2.2
    have h3 : ContDiffOn ℝ ∞ (fun z : HandleSpace k l × ℝ => a z.1.1) V :=
      has.comp (contDiff_fst.comp contDiff_fst).contDiffOn fun z hz => hz.2.1
    have h4 : ContDiffOn ℝ ∞ (fun z : HandleSpace k l × ℝ => g z.1) V :=
      hg.comp contDiff_fst.contDiffOn fun z hz => hz.1
    exact contDiff_fst.contDiffOn.prodMk ((h2.sub h3).sub
      (((hβs.comp (contDiff_fst.comp contDiff_fst)).contDiffOn).mul (h4.sub h3)))
  set Z : EuclideanSpace ℝ (Fin k) → HandleSpace k l × ℝ := fun x => ((x, 0), 0) with hZ
  have hHZ : ∀ x, H (Z x) = Z x := fun x => by
    change (((x, 0), a ((1 + (0 : ℝ)) • x) - a x - β x * (a x - a x)) :
      HandleSpace k l × ℝ) = ((x, 0), 0)
    rw [add_zero, one_smul, sub_self, mul_zero, sub_zero]
  have hZV : Z '' K ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    have hxA : x ∈ Ao := hUK x (hK2 x hx)
    refine ⟨hUK x (hK2 x hx), hxA, ?_⟩
    change (1 + (0 : ℝ)) • x ∈ Ao
    rwa [add_zero, one_smul]
  have hZc : Continuous Z := (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hHd : ∀ z ∈ Z '' K, Injective (fderiv ℝ H z) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxV : Z x ∈ V := hZV (mem_image_of_mem Z hx)
    have hD : HasFDerivAt H (fderiv ℝ H (Z x)) (Z x) :=
      ((hHs.contDiffAt (hVo.mem_nhds hxV)).differentiableAt (by simp)).hasFDerivAt
    set D := fderiv ℝ H (Z x) with hDd
    have hfst : ∀ v, (D v).1 = v.1 := fun v => by
      have h1 := hD.fst
      have h2 : HasFDerivAt (fun z : HandleSpace k l × ℝ => (H z).1)
          (ContinuousLinearMap.fst ℝ (HandleSpace k l) ℝ) (Z x) := hasFDerivAt_fst
      exact DFunLike.congr_fun (h1.unique h2) v
    have hvert : D (0, 1) = (0, R x) := by
      have hγ : HasDerivAt (fun t : ℝ => (((x, 0), t) : HandleSpace k l × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) ((x, 0) : HandleSpace k l)).prodMk (hasDerivAt_id 0)
      have h1 : HasDerivAt (fun t : ℝ => H ((x, 0), t)) (D (0, 1)) 0 :=
        hD.comp_hasDerivAt (0 : ℝ) hγ
      have h2 : HasDerivAt (fun t : ℝ => H ((x, 0), t)) (0, R x) 0 := by
        have h3 : HasDerivAt (fun t : ℝ => (1 + t) • x) x 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const x
          simpa using this
        have h4 : HasDerivAt (fun t : ℝ => a ((1 + t) • x)) (R x) 0 := by
          have h5 : HasFDerivAt a (fderiv ℝ a x) ((fun t : ℝ => (1 + t) • x) 0) := by
            simpa using haD x (hUK x (hK2 x hx))
          exact h5.comp_hasDerivAt 0 h3
        have h6 : HasDerivAt (fun t : ℝ => a ((1 + t) • x) - a x - β x * (a x - a x)) (R x) 0 :=
          (h4.sub_const (a x)).sub_const _
        exact (hasDerivAt_const (0 : ℝ) ((x, 0) : HandleSpace k l)).prodMk h6
      exact h1.unique h2
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : v.1 = 0 := by
      rw [← hfst v, hv]
      rfl
    have h2 : v = v.2 • ((0, 1) : HandleSpace k l × ℝ) := by
      refine Prod.ext ?_ ?_
      · change v.1 = v.2 • (0 : HandleSpace k l)
        rw [h1, smul_zero]
      · change v.2 = v.2 * 1
        rw [mul_one]
    rw [h2, map_smul, hvert] at hv
    have h3 : v.2 * R x = 0 := congrArg Prod.snd hv
    have h4 : v.2 = 0 := (mul_eq_zero.1 h3).resolve_right (hδR x hx).ne
    rw [h2, h4, zero_smul]
  have hHinj : InjOn H (Z '' K) := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h
    rwa [hHZ, hHZ] at h
  obtain ⟨Ψ, hΨK, -, hΨ⟩ := exists_partialDiffeomorph_near_compact rfl hVo hHs
    (hKc.image hZc) hZV hHd hHinj
  set incl : HandleSpace k l → HandleSpace k l × ℝ := fun p => (p, 0) with hincl
  have hinclc : Continuous incl := continuous_id.prodMk continuous_const
  have hZT : ∀ x ∈ K, Z x ∈ Ψ.target ∧ Ψ.toPartialEquiv.symm (Z x) = Z x := fun x hx => by
    have h1 := hΨK (mem_image_of_mem Z hx)
    have h2 : Ψ (Z x) = Z x := (hΨ h1).symm.trans (hHZ x)
    have h3 : Ψ.toPartialEquiv (Z x) = Z x := h2
    refine ⟨?_, ?_⟩
    · have := Ψ.toPartialEquiv.map_source h1
      rwa [h3] at this
    · have := Ψ.toPartialEquiv.left_inv h1
      rwa [h3] at this
  set Q : Set (HandleSpace k l) := incl ⁻¹' Ψ.target with hQ
  have hQo : IsOpen Q := Ψ.open_target.preimage hinclc
  set τ : HandleSpace k l → ℝ := fun p => (Ψ.toPartialEquiv.symm (p, 0)).2 with hτ
  have hsol : ∀ p ∈ Q, H (p, τ p) = (p, 0) := fun p hp => by
    set z := Ψ.toPartialEquiv.symm (p, 0) with hz
    have h1 : z ∈ Ψ.source := Ψ.toPartialEquiv.map_target hp
    have h2 : H z = (p, 0) := (hΨ h1).trans (Ψ.toPartialEquiv.right_inv hp)
    have h3 : z.1 = p := (congrArg Prod.fst h2 : _)
    rwa [show ((p, τ p) : HandleSpace k l × ℝ) = z from Prod.ext h3.symm rfl]
  have hτs : ContDiffOn ℝ ∞ τ Q := by
    have h1 : ContDiffOn ℝ ∞ Ψ.toPartialEquiv.symm Ψ.target :=
      Ψ.contMDiffOn_invFun.contDiffOn
    have h2 : ContDiff ℝ ∞ incl := contDiff_id.prodMk contDiff_const
    exact contDiff_snd.comp_contDiffOn (h1.comp h2.contDiffOn fun p hp => hp)
  have hτ0 : ∀ x ∈ K, τ (x, 0) = 0 := fun x hx => congrArg Prod.snd (hZT x hx).2
  have hτflat : ∀ p ∈ Q, incl p ∈ Ψ.source → β p.1 = 0 → τ p = 0 := fun p _ hps hβp => by
    have h1 : Ψ.toPartialEquiv (p, 0) = (p, 0) := by
      refine (hΨ hps).symm.trans ?_
      change ((p, a ((1 + (0 : ℝ)) • p.1) - a p.1 - β p.1 * (g p - a p.1)) :
        HandleSpace k l × ℝ) = (p, 0)
      rw [add_zero, one_smul, hβp, sub_self, zero_mul, sub_zero]
    have h2 := Ψ.toPartialEquiv.left_inv hps
    rw [h1] at h2
    exact congrArg Prod.snd h2
  obtain ⟨ε₁, hε₁, htube₁⟩ := exists_tube_subset (l := l) hKc
    (O := Q ∩ incl ⁻¹' Ψ.source ∩ U ∩ τ ⁻¹' Ioo (-(δ / 20)) (δ / 20))
    (by
      have h1 : IsOpen (Q ∩ τ ⁻¹' Ioo (-(δ / 20)) (δ / 20)) :=
        hτs.continuousOn.isOpen_inter_preimage hQo isOpen_Ioo
      have h2 := (h1.inter (Ψ.open_source.preimage hinclc)).inter hU
      convert h2 using 1
      ext p
      exact ⟨fun hp => ⟨⟨⟨hp.1.1.1, hp.2⟩, hp.1.1.2⟩, hp.1.2⟩,
        fun hp => ⟨⟨⟨hp.1.1.1, hp.1.2⟩, hp.2⟩, hp.1.1.2⟩⟩)
    (fun x hx => by
      refine ⟨⟨⟨(hZT x hx).1, hΨK (mem_image_of_mem Z hx)⟩, hUK x (hK2 x hx)⟩, ?_⟩
      change τ (x, 0) ∈ Ioo (-(δ / 20)) (δ / 20)
      rw [hτ0 x hx]
      exact ⟨by linarith, by linarith⟩)
  set C : Set (EuclideanSpace ℝ (Fin k)) := {x | ‖x‖ ≤ 2 ∧ δ / 4 ≤ |‖x‖ ^ 2 - 1|} with hC
  have hCc : IsCompact C := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 2).of_isClosed_subset ?_
      fun x hx => mem_closedBall_zero_iff.2 hx.1
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const ((continuous_norm.pow 2).sub continuous_const).abs)
  set P : Set (HandleSpace k l) := U ∩ Prod.fst ⁻¹' Ao with hP
  have hPo : IsOpen P := hU.inter (hAoo.preimage continuous_fst)
  have hga : ContinuousOn (fun p : HandleSpace k l => g p * a p.1) P :=
    (hg.continuousOn.mono inter_subset_left).mul
      (has.continuousOn.comp continuous_fst.continuousOn fun p hp => hp.2)
  obtain ⟨ε₂, hε₂, htube₂⟩ := exists_tube_subset (l := l) hCc
    (O := P ∩ (fun p => g p * a p.1) ⁻¹' Ioi 0) (hga.isOpen_inter_preimage hPo isOpen_Ioi)
    fun x hx => by
      have hxU := hUK x hx.1
      refine ⟨⟨hxU, hxU⟩, mul_self_pos.2 fun h0 => ?_⟩
      have h1 : ‖x‖ = 1 := by
        rcases lt_trichotomy ‖x‖ 1 with h | h | h
        · exact absurd h0 (hpos x h).ne'
        · exact h
        · exact absurd h0 (hneg x h hx.1).ne
      have h2 := hx.2
      rw [h1, one_pow, sub_self, abs_zero] at h2
      linarith
  set ε : ℝ := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  have hgood : ∀ p : HandleSpace k l, p.1 ∈ K → ‖p.2‖ < ε →
      p ∈ Q ∧ incl p ∈ Ψ.source ∧ p ∈ U ∧ |τ p| < δ / 20 := fun p hp1 hp2 => by
    have h := htube₁ p.1 hp1 p.2 (hp2.trans_le (min_le_left _ _))
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, abs_lt.2 h.2⟩
  set Λ : HandleSpace k l → HandleSpace k l := fun p =>
    if p.1 ∈ K then ((1 + τ p) • p.1, p.2) else p with hΛ
  set Ω : Set (HandleSpace k l) := U ∩ {p | ‖p.2‖ < ε} with hΩ
  have hΩo : IsOpen Ω := hU.inter (isOpen_lt continuous_snd.norm continuous_const)
  have hflat : ∀ p ∈ Ω, δ / 2 < |‖p.1‖ ^ 2 - 1| → Λ =ᶠ[𝓝 p] id := fun p hp hfar => by
    have h1 : IsOpen {q : HandleSpace k l | δ / 2 < |‖q.1‖ ^ 2 - 1| ∧ ‖q.2‖ < ε} :=
      (isOpen_lt continuous_const ((continuous_fst.norm.pow 2).sub continuous_const).abs).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    filter_upwards [h1.mem_nhds ⟨hfar, hp.2⟩] with q hq
    change ite _ _ _ = q
    split
    · rename_i hqK
      obtain ⟨hq1, hq2, -⟩ := hgood q hqK hq.2
      rw [hτflat q hq1 hq2 (hβ0 q.1 hq.1.le), add_zero, one_smul]
    · rfl
  have hnear : ∀ p ∈ Ω, |‖p.1‖ ^ 2 - 1| < δ →
      Λ =ᶠ[𝓝 p] (fun p => ((1 + τ p) • p.1, p.2)) := fun p hp hin => by
    have h1 : IsOpen {q : HandleSpace k l | |‖q.1‖ ^ 2 - 1| < δ} :=
      isOpen_lt ((continuous_fst.norm.pow 2).sub continuous_const).abs continuous_const
    filter_upwards [h1.mem_nhds hin] with q hq
    exact ite_eq_left (show q.1 ∈ K from le_of_lt hq)
  have hΛs : ContDiffOn ℝ ∞ Λ Ω := fun p hp => by
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases h : |‖p.1‖ ^ 2 - 1| < δ
    · have hpK : p.1 ∈ K := h.le
      have hpQ := (hgood p hpK hp.2).1
      have h1 : ContDiffAt ℝ ∞ (fun p : HandleSpace k l => ((1 + τ p) • p.1, p.2)) p :=
        ((contDiffAt_const.add (hτs.contDiffAt (hQo.mem_nhds hpQ))).smul contDiffAt_fst).prodMk
          contDiffAt_snd
      exact h1.congr_of_eventuallyEq (hnear p hp h)
    · have h1 : δ / 2 < |‖p.1‖ ^ 2 - 1| := by linarith [not_lt.1 h]
      exact contDiffAt_id.congr_of_eventuallyEq (hflat p hp h1)
  have hΛ0 : ∀ x : EuclideanSpace ℝ (Fin k), Λ (x, 0) = (x, 0) := fun x => by
    change ite _ _ _ = _
    split
    · rename_i hx
      rw [hτ0 x hx, add_zero, one_smul]
    · rfl
  set K' : Set (HandleSpace k l) :=
    (fun x => (x, 0)) '' closedBall (0 : EuclideanSpace ℝ (Fin k)) (3 / 2) with hK'
  have hK'c : IsCompact K' :=
    (isCompact_closedBall _ _).image (continuous_id.prodMk continuous_const)
  have hK'Ω : K' ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨hUK x (by linarith), ?_⟩
    change ‖(0 : EuclideanSpace ℝ (Fin l))‖ < ε
    rwa [norm_zero]
  have hΛd : ∀ p ∈ K', Injective (fderiv ℝ Λ p) := by
    rintro p hp
    have hpΩ := hK'Ω hp
    obtain ⟨x, hx, rfl⟩ := hp
    by_cases h : |‖x‖ ^ 2 - 1| < δ
    · have hxK : x ∈ K := h.le
      have hpQ : ((x, 0) : HandleSpace k l) ∈ Q := (hZT x hxK).1
      have hτD : HasFDerivAt τ (fderiv ℝ τ (x, 0)) (x, 0) :=
        ((hτs.contDiffAt (hQo.mem_nhds hpQ)).differentiableAt (by simp)).hasFDerivAt
      set dτ := fderiv ℝ τ (x, 0) with hdτ
      have hdτ0 : ∀ v : EuclideanSpace ℝ (Fin k), dτ (v, 0) = 0 := fun v => by
        have hin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => ((y, 0) : HandleSpace k l))
            (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))) x :=
          (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin l)) x)
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin k) => τ (y, 0))
            (dτ.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin k))
              (EuclideanSpace ℝ (Fin l)))) x :=
          HasFDerivAt.comp (g := τ)
            (f := fun y : EuclideanSpace ℝ (Fin k) => ((y, 0) : HandleSpace k l)) x hτD hin
        have h2 : (fun y : EuclideanSpace ℝ (Fin k) => τ (y, 0)) =ᶠ[𝓝 x] fun _ => 0 := by
          have h3 : IsOpen {y : EuclideanSpace ℝ (Fin k) | |‖y‖ ^ 2 - 1| < δ} :=
            isOpen_lt ((continuous_norm.pow 2).sub continuous_const).abs continuous_const
          filter_upwards [h3.mem_nhds h] with y hy
          exact hτ0 y (le_of_lt hy)
        have h4 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const (0 : ℝ) x)
        exact DFunLike.congr_fun h4 v
      have hD := (((hτD.const_add 1).smul (hasFDerivAt_fst (p := ((x, 0) :
        HandleSpace k l)))).prodMk (hasFDerivAt_snd (p := ((x, 0) : HandleSpace k l))))
      have hD' : HasFDerivAt (fun p : HandleSpace k l => ((1 + τ p) • p.1, p.2))
          (((1 + τ (x, 0)) • ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
            (EuclideanSpace ℝ (Fin l)) + dτ.smulRight x).prod
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))))
          (x, 0) := hD
      rw [(hnear _ hpΩ h).fderiv_eq, hD'.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : v.2 = 0 := congrArg Prod.snd hv
      have h2 : (1 + τ (x, 0)) • v.1 + dτ v • x = 0 := congrArg Prod.fst hv
      have h3 : dτ v = 0 := by
        rw [show v = (v.1, 0) from Prod.ext rfl h1]
        exact hdτ0 v.1
      rw [hτ0 x hxK, add_zero, one_smul, h3, zero_smul, add_zero] at h2
      exact Prod.ext h2 h1
    · have h1 : δ / 2 < |‖x‖ ^ 2 - 1| := by linarith [not_lt.1 h]
      rw [(hflat _ hpΩ h1).fderiv_eq, fderiv_id]
      exact injective_id
  have hΛinj : InjOn Λ K' := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h
    rwa [hΛ0, hΛ0] at h
  obtain ⟨Φ, hΦK, hΦΩ, hΦ⟩ := exists_partialDiffeomorph_near_compact rfl hΩo hΛs hK'c hK'Ω
    hΛd hΛinj
  have hΦ0 : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 3 / 2 →
      ((x, 0) : HandleSpace k l) ∈ Φ.target ∧ Φ.toPartialEquiv.symm (x, 0) = (x, 0) :=
    fun x hx => by
      have h1 : ((x, 0) : HandleSpace k l) ∈ Φ.source :=
        hΦK ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩
      have h3 : Φ.toPartialEquiv (x, 0) = (x, 0) := (hΦ h1).symm.trans (hΛ0 x)
      refine ⟨?_, ?_⟩
      · have := Φ.toPartialEquiv.map_source h1
        rwa [h3] at this
      · have := Φ.toPartialEquiv.left_inv h1
        rwa [h3] at this
  obtain ⟨ε₃, hε₃, htube₃⟩ := exists_tube_subset (l := l)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) (3 / 2)) Φ.open_target
    fun x hx => (hΦ0 x (mem_closedBall_zero_iff.1 hx)).1
  set r : ℝ := min ε₃ ε with hr
  have hr0 : 0 < r := lt_min hε₃ hε0
  have hkey : ∀ p : HandleSpace k l, ‖p.1‖ ≤ 3 / 2 → ‖p.2‖ < r →
      p ∈ Φ.target ∧ Φ.toPartialEquiv.symm p ∈ U ∧
        (0 ≤ g (Φ.toPartialEquiv.symm p) ↔ ‖p.1‖ ≤ 1) := by
    intro p hp1 hp2
    have hpT : p ∈ Φ.target := htube₃ p.1 (mem_closedBall_zero_iff.2 hp1) p.2
      (hp2.trans_le (min_le_left _ _))
    set q := Φ.toPartialEquiv.symm p with hq
    have hqs : q ∈ Φ.source := Φ.toPartialEquiv.map_target hpT
    have hqΩ : q ∈ Ω := hΦΩ hqs
    have hΛq : Λ q = p := (hΦ hqs).trans (Φ.toPartialEquiv.right_inv hpT)
    refine ⟨hpT, hqΩ.1, ?_⟩
    have hq2 : q.2 = p.2 := by
      rw [← hΛq]
      change q.2 = (ite _ _ _ : HandleSpace k l).2
      split <;> rfl
    obtain ⟨t, ht, hpt, htK⟩ : ∃ t : ℝ, |t| < δ / 20 ∧ p.1 = (1 + t) • q.1 ∧
        (q.1 ∈ K → t = τ q) := by
      by_cases hqK : q.1 ∈ K
      · refine ⟨τ q, (hgood q hqK hqΩ.2).2.2.2, ?_, fun _ => rfl⟩
        rw [← hΛq]
        change (ite _ _ _ : HandleSpace k l).1 = _
        rw [ite_eq_left hqK]
      · refine ⟨0, by rw [abs_zero]; linarith, ?_, fun h => absurd h hqK⟩
        rw [← hΛq, add_zero, one_smul]
        change (ite _ _ _ : HandleSpace k l).1 = _
        rw [ite_eq_right hqK]
    have ht' := abs_lt.1 ht
    have hnorm : ‖p.1‖ = (1 + t) * ‖q.1‖ := by
      rw [hpt, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hq1 : ‖q.1‖ ≤ 2 := by nlinarith [norm_nonneg q.1]
    by_cases hmid : |‖q.1‖ ^ 2 - 1| ≤ δ / 4
    · have hqK : q.1 ∈ K := le_trans hmid (by linarith)
      have h1 := hsol q (hgood q hqK hqΩ.2).1
      have h2 : a ((1 + τ q) • q.1) - a q.1 - β q.1 * (g q - a q.1) = 0 := congrArg Prod.snd h1
      rw [hβ1 _ hmid, one_mul, ← htK hqK, ← hpt] at h2
      have h3 : g q = a p.1 := by linarith
      rw [h3]
      exact hsign p.1 (by linarith)
    · have hqC : q.1 ∈ C := ⟨hq1, (not_le.1 hmid).le⟩
      have h1 := htube₂ q.1 hqC q.2 (hqΩ.2.trans_le (min_le_right _ _))
      have h2 : 0 < g q * a q.1 := h1.2
      have h3 : 0 ≤ g q ↔ 0 ≤ a q.1 := by
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos h2 with h | h
        · exact iff_of_true h.1.le h.2.le
        · exact iff_of_false h.1.not_ge h.2.not_ge
      rw [h3, hsign q.1 hq1]
      have h4 : ‖p.1‖ ^ 2 = (1 + t) ^ 2 * ‖q.1‖ ^ 2 := by
        rw [hnorm, mul_pow]
      rw [← pow_le_one_iff_of_nonneg (norm_nonneg q.1) two_ne_zero,
        ← pow_le_one_iff_of_nonneg (norm_nonneg p.1) two_ne_zero, h4]
      rcases lt_abs.1 (not_le.1 hmid) with h | h
      · refine iff_of_false (by linarith) (not_le.2 ?_)
        have h5 : 1 - δ / 10 ≤ (1 + t) ^ 2 := by nlinarith
        have h6 : 1 < (1 - δ / 10) * (1 + δ / 4) := by nlinarith
        exact h6.trans_le (mul_le_mul h5 (by linarith) (by linarith) (sq_nonneg _))
      · refine iff_of_true (by linarith) ?_
        have h5 : (1 + t) ^ 2 ≤ 1 + δ / 8 := by nlinarith
        have h6 : (1 + δ / 8) * (1 - δ / 4) ≤ 1 := by nlinarith
        exact (mul_le_mul h5 (by linarith : ‖q.1‖ ^ 2 ≤ 1 - δ / 4) (sq_nonneg _)
          (by linarith)).trans h6
  set σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin l)) :=
    OpenPartialHomeomorph.univBall 0 r with hσ
  have hσs : σ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hσt : σ.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr0
  have hσ0 : σ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hσn : ∀ y, ‖σ y‖ < r := fun y => by
    have h := σ.map_source (show y ∈ σ.source by rw [hσs]; exact mem_univ y)
    rwa [hσt, mem_ball_zero_iff] at h
  set S : HandleSpace k l → HandleSpace k l := fun p => (radialMap p.1, σ p.2) with hS
  have hSn : ∀ p : HandleSpace k l, ‖(S p).1‖ ≤ 3 / 2 ∧ ‖(S p).2‖ < r := fun p =>
    ⟨(norm_radialMap_lt _).le, hσn _⟩
  have hSinj : Injective S := fun p q h => by
    refine Prod.ext (injective_radialMap (congrArg Prod.fst h)) ?_
    exact σ.injOn (by rw [hσs]; exact mem_univ _) (by rw [hσs]; exact mem_univ _)
      (congrArg Prod.snd h)
  have hSl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, HandleSpace k l) 𝓘(ℝ, HandleSpace k l) ∞ S p := by
    intro p
    have hσc : ContDiff ℝ ∞ σ := OpenPartialHomeomorph.contDiff_univBall
    have hSs : ContDiff ℝ ∞ S := (contDiff_radialMap.comp contDiff_fst).prodMk
      (hσc.comp contDiff_snd)
    refine isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ hSs.contDiffOn (mem_univ p) ?_
    have h1 : HasFDerivAt radialMap (fderiv ℝ radialMap p.1) p.1 :=
      ((contDiff_radialMap.differentiable (by simp)) p.1).hasFDerivAt
    have h2 : HasFDerivAt σ (fderiv ℝ σ p.2) p.2 :=
      ((hσc.differentiable (by simp)) p.2).hasFDerivAt
    have h3 : Injective (fderiv ℝ σ p.2) := injective_fderiv_univBall hr0 p.2
    have h9 := (h1.comp p (hasFDerivAt_fst (p := p))).prodMk
      (h2.comp p (hasFDerivAt_snd (p := p)))
    have h10 : HasFDerivAt (fun q : HandleSpace k l => (radialMap q.1, σ q.2))
        (((fderiv ℝ radialMap p.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
          (EuclideanSpace ℝ (Fin l)))).prod ((fderiv ℝ σ p.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))))) p :=
      h9
    change Injective (fderiv ℝ (fun q : HandleSpace k l => (radialMap q.1, σ q.2)) p)
    rw [h10.fderiv]
    intro v w h
    exact Prod.ext (injective_fderiv_radialMap p.1 (congrArg Prod.fst h))
      (h3 (congrArg Prod.snd h))
  refine ⟨fun p => Φ.toPartialEquiv.symm (S p), fun p => (hkey _ (hSn p).1 (hSn p).2).2.1,
    fun p q h => ?_, fun p => ?_, fun x hx => ?_, fun p => ?_⟩
  · refine hSinj ?_
    exact Φ.toPartialEquiv.symm.injOn (hkey _ (hSn p).1 (hSn p).2).1
      (hkey _ (hSn q).1 (hSn q).2).1 h
  · have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, HandleSpace k l) 𝓘(ℝ, HandleSpace k l) ∞
        Φ.toPartialEquiv.symm (S p) :=
      Φ.symm.isLocalDiffeomorphAt _ _ _ (hkey _ (hSn p).1 (hSn p).2).1
    exact (hSl p).comp _ _ h1
  · have h1 : S (x, 0) = (x, 0) := Prod.ext (radialMap_of_norm_le hx) hσ0
    change Φ.toPartialEquiv.symm (S (x, 0)) = (x, 0)
    rw [h1]
    exact (hΦ0 x (by linarith)).2
  · exact (hkey _ (hSn p).1 (hSn p).2).2.2.trans (norm_radialMap_le_one p.1)

variable {m k l : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  [IsManifold (closedModel (m + 2)) ∞ W]

omit [IsManifold (closedModel (m + 2)) ∞ W] in
theorem exists_handle_in {A O : Set W} (hO : IsOpen O) {φ : HandleSpace k l → W}
    (hφ : IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ)
    (h : φ ⁻¹' A = closedBall 0 1 ×ˢ univ)
    (hcore : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → φ (x, 0) ∈ O) :
    ∃ ψ : HandleSpace k l → W,
      IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) ψ ∧
        ψ ⁻¹' A = closedBall 0 1 ×ˢ univ ∧ (∀ x, ψ (x, 0) = φ (x, 0)) ∧
        ψ '' (closedBall 0 1 ×ˢ closedBall 0 1) ⊆ O := by
  obtain ⟨ε, hε, htube⟩ := exists_tube_subset (l := l)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
    (hO.preimage hφ.isOpenEmbedding.continuous)
    fun x hx => hcore x (mem_closedBall_zero_iff.1 hx)
  set σ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin l)) :=
    OpenPartialHomeomorph.univBall 0 ε with hσ
  have hσs : σ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hσt : σ.target = ball 0 ε := OpenPartialHomeomorph.univBall_target _ hε
  have hσ0 : σ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hσc : ContDiff ℝ ∞ σ := OpenPartialHomeomorph.contDiff_univBall
  set S : HandleSpace k l → HandleSpace k l := fun p => (p.1, σ p.2) with hS
  have hSinj : Injective S := fun p q h => by
    refine Prod.ext (congrArg Prod.fst h : _) ?_
    exact σ.injOn (by rw [hσs]; exact mem_univ _) (by rw [hσs]; exact mem_univ _)
      (congrArg Prod.snd h)
  have hSl : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, HandleSpace k l) 𝓘(ℝ, HandleSpace k l) ∞ S p := by
    intro p
    have hSs : ContDiff ℝ ∞ S := contDiff_fst.prodMk (hσc.comp contDiff_snd)
    refine isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ hSs.contDiffOn (mem_univ p) ?_
    have h1 : HasFDerivAt σ (fderiv ℝ σ p.2) p.2 :=
      ((hσc.differentiable (by simp)) p.2).hasFDerivAt
    have h2 : HasFDerivAt S ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k))
        (EuclideanSpace ℝ (Fin l))).prod ((fderiv ℝ σ p.2).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))))) p :=
      (hasFDerivAt_fst (p := p)).prodMk (h1.comp p (hasFDerivAt_snd (p := p)))
    rw [h2.fderiv]
    intro v w h
    exact Prod.ext (congrArg Prod.fst h : _)
      (injective_fderiv_univBall hε p.2 (congrArg Prod.snd h))
  have hl : IsLocalDiffeomorph 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) ∞ (φ ∘ S) :=
    fun p => (hSl p).comp _ _ (hφ.isLocalDiffeomorph _)
  refine ⟨φ ∘ S, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (hφ.isOpenEmbedding.injective.comp hSinj) hl.isLocalHomeomorph.isOpenMap, hl⟩, ?_,
    fun x => ?_, ?_⟩
  · ext p
    have h1 := Set.ext_iff.1 h (S p)
    exact h1.trans (and_congr_right fun _ => Iff.rfl)
  · change φ (x, σ 0) = φ (x, 0)
    rw [hσ0]
  · rintro _ ⟨p, hp, rfl⟩
    have h1 : σ p.2 ∈ ball (0 : EuclideanSpace ℝ (Fin l)) ε :=
      hσt ▸ σ.map_source (hσs.symm ▸ mem_univ p.2)
    exact htube p.1 hp.1 (σ p.2) (mem_ball_zero_iff.1 h1)

theorem exists_disc_tube [T2Space W] [SecondCountableTopology W] (hkl : k + l = m + 2)
    (j : EuclideanSpace ℝ (Fin k) → W)
    (hj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) ∞ j)
    (hinj : Injective j)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) j x)) :
    ∃ (U : Set (HandleSpace k l)) (ν : HandleSpace k l → W), IsOpen U ∧
      (∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 2 → (x, 0) ∈ U) ∧
      (∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) ∞ ν p) ∧
      InjOn ν U ∧ ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 2 → ν (x, 0) = j x := by
  have : Nonempty W := ⟨j 0⟩
  obtain ⟨A⟩ := nonempty_ambient (EV := Fin (m + 2) → ℝ) (V := W)
  have hB : A.IsForm (fun _ => A.innerForm) :=
    { contMDiff := contMDiff_const
      symm := fun _ a _ b _ => real_inner_comm b a
      pos := fun _ a _ ha => real_inner_self_pos.2 ha }
  have himm' : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin k))), Injective (A.tangentMap j z) := by
    intro z _
    have h := hasMFDerivAt_iff_hasFDerivAt.1
      ((A.contMDiff.mdifferentiableAt (x := j z) (by simp)).hasMFDerivAt.comp z
        (hj.mdifferentiableAt (x := z) (by simp)).hasMFDerivAt)
    set P : EuclideanSpace ℝ (Fin k) →L[ℝ] (Fin (m + 2) → ℝ) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) j z with hP
    set Q : (Fin (m + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
      mfderiv 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (j z) with hQ
    have h' : HasFDerivAt (𝕜 := ℝ) (A.e ∘ j) (Q.comp P) z := h
    have h'' : fderiv ℝ (A.e ∘ j) z = Q.comp P := HasFDerivAt.fderiv h'
    change Injective (fderiv ℝ (A.e ∘ j) z)
    rw [h'']
    exact (A.injective_mfderiv (j z)).comp (himm z)
  have hs : finrank ℝ (Fin (m + 2) → ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin k)) + l := by
    rw [finrank_fin_fun, finrank_euclideanSpace_fin, hkl]
  obtain ⟨n, hn, hnO⟩ := A.exists_normalFrame hB (κ := j) (U := univ) isOpen_univ hj.contMDiffOn
    himm' (c := id) contDiff_id (fun _ => mem_univ _) (O := univ) isOpen_univ
    (convex_univ.starConvex (mem_univ 0)) (fun _ _ => rfl) hs
  obtain ⟨U, G, ν, hν, hKU, -, -, -, hν0⟩ := A.exists_tube hB (κ := j) (U := univ) isOpen_univ
    hj.contMDiffOn himm' hs hn (O := univ) isOpen_univ Subset.rfl
    (fun z hz => ⟨(hnO z hz).1, (hnO z hz).2.1, (hnO z hz).2.2.1⟩)
    (K := closedBall (0 : EuclideanSpace ℝ (Fin k)) 2) (isCompact_closedBall _ _)
    (subset_univ _) hinj.injOn
  have hmem : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 2 → (x, 0) ∈ U := fun x hx =>
    hKU ⟨mem_closedBall_zero_iff.2 hx, rfl⟩
  let Ψ : PartialDiffeomorph 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) (HandleSpace k l) W ∞ :=
    { toFun := ν
      invFun := G
      source := U
      target := ν '' U
      map_source' := fun p hp => mem_image_of_mem ν hp
      map_target' := by
        rintro _ ⟨p, hp, rfl⟩
        rwa [hν.left_inv p hp]
      left_inv' := hν.left_inv
      right_inv' := fun q hq => (hν.right_inv hq).1
      open_source := hν.isOpen
      open_target := hν.isOpen_image
      contMDiffOn_toFun := hν.contMDiffOn
      contMDiffOn_invFun := hν.contMDiffOn_inv }
  exact ⟨U, ν, hν.isOpen, hmem, fun p hp => Ψ.isLocalDiffeomorphAt _ _ _ hp, hν.injOn,
    fun x hx => hν0 x 0 (hmem x hx)⟩

theorem exists_handle_of_disc_function [T2Space W] [SecondCountableTopology W]
    (hkl : k + l = m + 2) {f : W → ℝ} (hf : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f)
    (j : EuclideanSpace ℝ (Fin k) → W)
    (hj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) ∞ j)
    (hinj : Injective j)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) j x))
    (hside : j ⁻¹' {x | 0 ≤ f x} = closedBall 0 1) (hint : ∀ x, ‖x‖ < 1 → f (j x) ≠ 0)
    (htrans : ∀ x, ‖x‖ = 1 → mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ) (f ∘ j) x ≠ 0) :
    ∃ φ : HandleSpace k l → W,
      IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ ∧
        φ ⁻¹' {x | 0 ≤ f x} = closedBall 0 1 ×ˢ univ ∧ ∀ x ∈ closedBall 0 1, φ (x, 0) = j x := by
  obtain ⟨U, ν, hUo, hUK, hνl, hνinj, hν0⟩ := exists_disc_tube hkl j hj hinj himm
  set g : HandleSpace k l → ℝ := fun p => f (ν p) with hg
  have hgs : ContDiffOn ℝ ∞ g U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact fun p hp => (hf.contMDiffAt.comp p (hνl p hp).contMDiffAt).contMDiffWithinAt
  have hg0 : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 2 → g (x, 0) = f (j x) := fun x hx =>
    congrArg f (hν0 x hx)
  have hjs : ∀ x : EuclideanSpace ℝ (Fin k), 0 ≤ f (j x) ↔ ‖x‖ ≤ 1 := fun x => by
    have h := Set.ext_iff.1 hside x
    rw [mem_closedBall_zero_iff] at h
    exact h
  have hsphere : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → f (j x) = 0 := by
    intro x hx
    refine le_antisymm (le_of_not_gt fun h => ?_) ((hjs x).2 hx.le)
    have h1 : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
      simpa using this.tendsto 1
    obtain ⟨t, ht, ht1⟩ := ((h1.eventually
      ((isOpen_lt continuous_const (hf.continuous.comp hj.continuous)).mem_nhds h)).and
      eventually_mem_nhdsWithin).exists
    change 1 < t at ht1
    have h2 := (hjs _).1 (le_of_lt ht)
    rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (one_pos.trans ht1).le] at h2
    exact not_le.2 ht1 h2
  have hd : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 →
      fderiv ℝ (fun x => g (x, 0)) x ≠ 0 := by
    intro x hx h0
    have he : (fun x => g (x, 0)) =ᶠ[𝓝 x] f ∘ j := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖x‖ < 2 by rw [hx]; norm_num)] with y hy
      exact hg0 y (le_of_lt hy)
    refine htrans x hx ?_
    rw [mfderiv_eq_fderiv, ← he.fderiv_eq, h0]
    rfl
  obtain ⟨Θ, hΘU, hΘinj, hΘl, hΘ0, hΘs⟩ := exists_straightening hUo hUK hgs
    (fun x hx => by
      have hx2 : ‖x‖ ≤ 2 := by linarith
      rw [hg0 x hx2]
      exact lt_of_le_of_ne ((hjs x).2 hx.le) (hint x hx).symm)
    (fun x hx => by
      rw [hg0 x (by linarith)]
      exact hsphere x hx)
    (fun x hx hx2 => by
      rw [hg0 x hx2]
      exact lt_of_not_ge fun h => not_le.2 hx ((hjs x).1 h))
    hd
  set φ : HandleSpace k l → W := ν ∘ Θ with hφ
  have hφl : IsLocalDiffeomorph 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) ∞ φ := fun p =>
    (hΘl p).comp _ _ (hνl _ (hΘU p))
  have hφinj : Injective φ := fun p q h => hΘinj (hνinj (hΘU p) (hΘU q) h)
  refine ⟨φ, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hφl.contMDiff.continuous hφinj
    hφl.isLocalHomeomorph.isOpenMap, hφl⟩, ?_, fun x hx => ?_⟩
  · ext p
    change 0 ≤ f (φ p) ↔ p.1 ∈ closedBall 0 1 ∧ p.2 ∈ univ
    rw [mem_closedBall_zero_iff]
    exact (hΘs p).trans (and_iff_left (mem_univ _)).symm
  · rw [mem_closedBall_zero_iff] at hx
    change ν (Θ (x, 0)) = j x
    rw [hΘ0 x hx]
    exact hν0 x (by linarith)

theorem exists_handle_of_disc [T2Space W] [SecondCountableTopology W] (c : Cut m W)
    (hkl : k + l = m + 2) {f : W → ℝ} (hf : ContMDiff (closedModel (m + 2)) 𝓘(ℝ) ∞ f)
    (hfs : c.side = {x | 0 ≤ f x})
    (hreg : ∀ x, f x = 0 → mfderiv (closedModel (m + 2)) 𝓘(ℝ) f x ≠ 0)
    (j : EuclideanSpace ℝ (Fin k) → W)
    (hj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) ∞ j)
    (hinj : Injective j)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (closedModel (m + 2)) j x))
    (hside : j ⁻¹' c.side = closedBall 0 1) (hint : ∀ x, ‖x‖ < 1 → j x ∉ c.level)
    (htrans : ∀ x, ‖x‖ = 1 → mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ) (f ∘ j) x ≠ 0) :
    ∃ φ : HandleSpace k l → W,
      IsSmoothOpenEmbedding 𝓘(ℝ, HandleSpace k l) (closedModel (m + 2)) φ ∧
        φ ⁻¹' c.side = closedBall 0 1 ×ˢ univ ∧ ∀ x ∈ closedBall 0 1, φ (x, 0) = j x := by
  have hlevel : f ⁻¹' {0} = c.level := by
    rw [← frontier_nonneg_of_regular hf hreg, ← hfs, c.frontier_side]
    rfl
  rw [hfs] at hside ⊢
  exact exists_handle_of_disc_function hkl hf j hj hinj himm hside
    (fun x hx h => hint x hx (hlevel ▸ h)) htrans

end Novikov.EndCollar
