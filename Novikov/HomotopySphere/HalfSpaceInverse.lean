module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped ContDiff

namespace Novikov.HomotopySphere

variable {n : ℕ}

def closedHalfSpace (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {y | 0 ≤ y 0}

theorem convex_closedHalfSpace : Convex ℝ (closedHalfSpace n) :=
  convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).isLinear 0

theorem uniqueDiffOn_closedHalfSpace_inter {s : Set (Fin (n + 1) → ℝ)} (hs : IsOpen s) :
    UniqueDiffOn ℝ (closedHalfSpace n ∩ s) := by
  refine UniqueDiffOn.inter (uniqueDiffOn_convex convex_closedHalfSpace ⟨fun _ => 1, ?_⟩) hs
  refine mem_interior.2 ⟨{y | 0 < y 0}, fun y (hy : 0 < y 0) => hy.le,
    isOpen_lt continuous_const (continuous_apply 0), zero_lt_one' ℝ⟩

def boundaryProjection (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  update y 0 0

def boundaryReflection (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  update y 0 (-y 0)

theorem dist_boundaryProjection_le (a b : Fin (n + 1) → ℝ) :
    dist (boundaryProjection a) (boundaryProjection b) ≤ dist a b := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases h : i = 0
  · subst h
    simp [boundaryProjection]
  · simpa [boundaryProjection, h] using dist_le_pi_dist a b i

theorem dist_boundaryReflection_le (a b : Fin (n + 1) → ℝ) :
    dist (boundaryReflection a) (boundaryReflection b) ≤ dist a b := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases h : i = 0
  · subst h
    simpa [boundaryReflection, dist_neg_neg] using dist_le_pi_dist a b 0
  · simpa [boundaryReflection, h] using dist_le_pi_dist a b i

theorem boundaryProjection_eq_self {y : Fin (n + 1) → ℝ} (h : y 0 = 0) :
    boundaryProjection y = y := by
  rw [boundaryProjection, ← h, update_eq_self]

theorem boundaryReflection_eq_self {y : Fin (n + 1) → ℝ} (h : y 0 = 0) :
    boundaryReflection y = y := by
  rw [boundaryReflection, h, neg_zero, ← h, update_eq_self]

def reflectionExtension (g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ))
    (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  if 0 ≤ y 0 then g y else (2 : ℝ) • g (boundaryProjection y) - g (boundaryReflection y)

theorem hasStrictFDerivAt_reflectionExtension
    {g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} {s : Set (Fin (n + 1) → ℝ)} (hs : IsOpen s)
    {p : Fin (n + 1) → ℝ} (hp : p ∈ s) (hp0 : p 0 = 0)
    (hg : ContDiffOn ℝ ∞ g (closedHalfSpace n ∩ s))
    {L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    (hL : fderivWithin ℝ g (closedHalfSpace n ∩ s) p = L) :
    HasStrictFDerivAt (reflectionExtension g) L p := by
  refine HasStrictFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun c hc => ?_)
  have hu := uniqueDiffOn_closedHalfSpace_inter hs
  have hpH : p ∈ closedHalfSpace n ∩ s := ⟨hp0.ge, hp⟩
  have hcont := (hg.continuousOn_fderivWithin hu (by simp)) p hpH
  have hev : ∀ᶠ y in 𝓝[closedHalfSpace n ∩ s] p,
      ‖fderivWithin ℝ g (closedHalfSpace n ∩ s) y - L‖ < c / 4 := by
    have h := hcont.tendsto.eventually (ball_mem_nhds
      (fderivWithin ℝ g (closedHalfSpace n ∩ s) p) (by positivity : 0 < c / 4))
    refine h.mono fun y hy => ?_
    rw [← hL]
    exact mem_ball_iff_norm.1 hy
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsWithin_iff.1 hev
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hs p hp
  set r := min δ ε with hr
  have hr0 : 0 < r := lt_min hδ hε
  have hrs : ball p r ⊆ s := (ball_subset_ball (min_le_right _ _)).trans hεs
  set h := fun y => g y - L y with hh
  set K := closedHalfSpace n ∩ ball p r with hK
  have hKs : K ⊆ closedHalfSpace n ∩ s := inter_subset_inter_right _ hrs
  have hlip : ∀ a ∈ K, ∀ b ∈ K, ‖h a - h b‖ ≤ c / 4 * ‖a - b‖ := fun a ha b hb => by
    refine (convex_closedHalfSpace.inter (convex_ball p r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun y => fderivWithin ℝ g (closedHalfSpace n ∩ s) y - L) (fun y hy => ?_)
      (fun y hy => ?_) hb ha
    · exact (((hg.differentiableOn (by simp)) y (hKs hy)).hasFDerivWithinAt.mono hKs).sub
        L.hasFDerivWithinAt
    · exact (hsub ⟨ball_subset_ball (min_le_left _ _) hy.2, hKs hy⟩).le
  have hπ : ∀ a ∈ ball p r, boundaryProjection a ∈ K := fun a ha => by
    refine ⟨by simp [boundaryProjection, closedHalfSpace], mem_ball.2 ?_⟩
    have h' := dist_boundaryProjection_le a p
    rw [boundaryProjection_eq_self hp0] at h'
    exact h'.trans_lt ha
  have hσ : ∀ a ∈ ball p r, a 0 ≤ 0 → boundaryReflection a ∈ K := fun a ha ha0 => by
    refine ⟨by simpa [boundaryReflection, closedHalfSpace] using ha0, mem_ball.2 ?_⟩
    have h' := dist_boundaryReflection_le a p
    rw [boundaryReflection_eq_self hp0] at h'
    exact h'.trans_lt ha
  set F := fun y => reflectionExtension g y - L y with hF
  have hupper : ∀ y, 0 ≤ y 0 → F y = h y := fun y hy => by
    simp [hF, hh, reflectionExtension, hy]
  have hlower : ∀ y : Fin (n + 1) → ℝ, y 0 ≤ 0 →
      F y = (2 : ℝ) • h (boundaryProjection y) - h (boundaryReflection y) := fun y hy => by
    obtain hy' | hy' := hy.lt_or_eq
    · have e : (2 : ℝ) • boundaryProjection y - boundaryReflection y = y := by
        ext i
        by_cases hi : i = 0
        · subst hi
          simp [boundaryProjection, boundaryReflection]
        · simp [boundaryProjection, boundaryReflection, hi]
          ring
      have e' := congrArg L e
      rw [map_sub, map_smul] at e'
      simp only [hF, hh, reflectionExtension, ite_eq_right hy'.not_ge, smul_sub]
      rw [← e']
      abel
    · rw [hupper y hy'.ge, boundaryProjection_eq_self hy', boundaryReflection_eq_self hy',
        two_smul, add_sub_cancel_right]
  have hup : ∀ a ∈ ball p r, ∀ b ∈ ball p r, 0 ≤ a 0 → 0 ≤ b 0 →
      ‖F a - F b‖ ≤ c / 4 * ‖a - b‖ := fun a ha b hb ha0 hb0 => by
    rw [hupper a ha0, hupper b hb0]
    exact hlip a ⟨ha0, ha⟩ b ⟨hb0, hb⟩
  have hlo : ∀ a ∈ ball p r, ∀ b ∈ ball p r, a 0 ≤ 0 → b 0 ≤ 0 →
      ‖F a - F b‖ ≤ 3 * (c / 4) * ‖a - b‖ := fun a ha b hb ha0 hb0 => by
    have h₁ : ‖h (boundaryProjection a) - h (boundaryProjection b)‖ ≤ c / 4 * ‖a - b‖ := by
      refine (hlip _ (hπ a ha) _ (hπ b hb)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa [dist_eq_norm] using dist_boundaryProjection_le a b
    have h₂ : ‖h (boundaryReflection a) - h (boundaryReflection b)‖ ≤ c / 4 * ‖a - b‖ := by
      refine (hlip _ (hσ a ha ha0) _ (hσ b hb hb0)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa [dist_eq_norm] using dist_boundaryReflection_le a b
    rw [hlower a ha0, hlower b hb0, sub_sub_sub_comm, ← smul_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
    linarith
  have hmix : ∀ a ∈ ball p r, ∀ b ∈ ball p r, 0 ≤ a 0 → b 0 < 0 →
      ‖F a - F b‖ ≤ c * ‖a - b‖ := fun a ha b hb ha0 hb0 => by
    have hd : 0 < a 0 - b 0 := by linarith
    set t := a 0 / (a 0 - b 0) with ht
    have ht0 : 0 ≤ t := div_nonneg ha0 hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    set m := a + t • (b - a) with hm
    have hm0 : m 0 = 0 := by
      simp only [hm, ht, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    have hmb : m ∈ ball p r := (convex_ball p r).add_smul_sub_mem ha hb ⟨ht0, ht1⟩
    have h₁ : ‖a - m‖ = t * ‖a - b‖ := by
      rw [hm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
    have h₂ : ‖m - b‖ = (1 - t) * ‖a - b‖ := by
      have e : m - b = (1 - t) • (a - b) := by
        rw [hm]
        module
      rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1)]
    have h₃ := hup a ha m hmb ha0 hm0.ge
    have h₄ := hlo m hmb b hb hm0.le hb0.le
    rw [h₁] at h₃
    rw [h₂] at h₄
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F m) _).trans ((add_le_add h₃ h₄).trans ?_)
    have h₅ : 0 ≤ c * ‖a - b‖ := by positivity
    nlinarith [mul_nonneg h₅ ht0, mul_nonneg h₅ (sub_nonneg.2 ht1)]
  have hall : ∀ a ∈ ball p r, ∀ b ∈ ball p r, ‖F a - F b‖ ≤ c * ‖a - b‖ := fun a ha b hb => by
    have h0 : 0 ≤ c * ‖a - b‖ := by positivity
    rcases le_or_gt 0 (a 0) with ha0 | ha0 <;> rcases le_or_gt 0 (b 0) with hb0 | hb0
    · exact (hup a ha b hb ha0 hb0).trans (by linarith)
    · exact hmix a ha b hb ha0 hb0
    · rw [norm_sub_rev, norm_sub_rev a]
      exact hmix b hb a ha hb0 ha0
    · exact (hlo a ha b hb ha0.le hb0.le).trans (by linarith)
  filter_upwards [prod_mem_nhds (ball_mem_nhds p hr0) (ball_mem_nhds p hr0)] with z hz
  have e : reflectionExtension g z.1 - reflectionExtension g z.2 - L (z.1 - z.2) =
      F z.1 - F z.2 := by
    simp only [hF, map_sub]
    abel
  rw [e]
  exact hall _ hz.1 _ hz.2

theorem normal_fderivWithin_pos
    {g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} {s : Set (Fin (n + 1) → ℝ)} (hs : IsOpen s)
    {p : Fin (n + 1) → ℝ} (hp : p ∈ s) (hp0 : p 0 = 0)
    (hg : ContDiffOn ℝ ∞ g (closedHalfSpace n ∩ s))
    (h0 : ∀ y ∈ s, y 0 = 0 → g y 0 = 0) (hH : MapsTo g (closedHalfSpace n ∩ s) (closedHalfSpace n))
    (hsurj : Surjective (fderivWithin ℝ g (closedHalfSpace n ∩ s) p)) :
    0 < fderivWithin ℝ g (closedHalfSpace n ∩ s) p (Pi.single 0 1) 0 := by
  have hpH : p ∈ closedHalfSpace n ∩ s := ⟨hp0.ge, hp⟩
  set D := fderivWithin ℝ g (closedHalfSpace n ∩ s) with hD
  set L := D p with hL
  have hcoord : ∀ y ∈ closedHalfSpace n ∩ s, HasFDerivWithinAt (fun z => g z 0)
      ((ContinuousLinearMap.proj 0).comp (D y)) (closedHalfSpace n ∩ s) y := fun y hy =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
      0).hasFDerivAt.comp_hasFDerivWithinAt y
        ((hg.differentiableOn (by simp)) y hy).hasFDerivWithinAt
  have htan : ∀ v : Fin (n + 1) → ℝ, v 0 = 0 → L v 0 = 0 := fun v hv => by
    have h₁ : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ closedHalfSpace n ∩ s := by
      have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ s :=
        h₁.continuousAt.preimage_mem_nhds (by simpa using hs.mem_nhds hp)
      filter_upwards [h₂] with t ht
      exact ⟨by simp [closedHalfSpace, hp0, hv], ht⟩
    have h₃ : HasDerivAt (fun t : ℝ => g (p + t • v) 0) (D p v 0) 0 := by
      have h₅ : HasDerivWithinAt (fun t : ℝ => g (p + t • v) 0) (D p v 0)
          {t : ℝ | p + t • v ∈ closedHalfSpace n ∩ s} 0 := by
        exact (hcoord p hpH).comp_hasDerivWithinAt_of_eq (0 : ℝ)
          (s := {t : ℝ | p + t • v ∈ closedHalfSpace n ∩ s}) h₁.hasDerivWithinAt
          (fun t ht => ht) (by simp)
      exact h₅.hasDerivAt hmem
    have h₆ : (fun t : ℝ => g (p + t • v) 0) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hmem] with t ht
      exact h0 _ ht.2 (by simp [hp0, hv])
    have h₇ := h₃.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h₆)
    exact h₇
  set e₀ : Fin (n + 1) → ℝ := Pi.single 0 1 with he₀
  have hnonzero : L e₀ 0 ≠ 0 := fun h => by
    have hzero : ∀ v : Fin (n + 1) → ℝ, L v 0 = 0 := fun v => by
      have e : v = v 0 • e₀ + boundaryProjection v := by
        ext i
        by_cases hi : i = 0
        · subst hi
          simp [he₀, boundaryProjection]
        · simp [he₀, boundaryProjection, hi]
      rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, h, smul_zero, zero_add]
      exact htan _ (by simp [boundaryProjection])
    obtain ⟨w, hw⟩ := hsurj fun _ => 1
    have h₁ := hzero w
    rw [hw] at h₁
    exact one_ne_zero h₁
  have hnonneg : 0 ≤ L e₀ 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => p + t • e₀) e₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add p
    set T := {t : ℝ | p + t • e₀ ∈ closedHalfSpace n ∩ s} with hT
    have h₂ : HasDerivWithinAt (fun t : ℝ => g (p + t • e₀) 0) (D p e₀ 0) T 0 := by
      exact (hcoord p hpH).comp_hasDerivWithinAt_of_eq (0 : ℝ) (s := T) h₁.hasDerivWithinAt
        (fun t ht => ht) (by simp)
    have h₃ : T ∈ 𝓝[Ici (0 : ℝ)] 0 := by
      have h₄ : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • e₀ ∈ s :=
        h₁.continuousAt.preimage_mem_nhds (by simpa using hs.mem_nhds hp)
      filter_upwards [nhdsWithin_le_nhds h₄, self_mem_nhdsWithin] with t ht (ht0 : 0 ≤ t)
      exact ⟨by simpa [closedHalfSpace, he₀, hp0] using ht0, ht⟩
    have h₅ := (h₂.mono_of_mem_nhdsWithin h₃).Ioi_of_Ici
    rw [hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)] at h₅
    refine ge_of_tendsto h₅ ?_
    filter_upwards [nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self h₃, self_mem_nhdsWithin]
      with t ht (ht0 : 0 < t)
    have h₆ : g p 0 = 0 := h0 p hp hp0
    have h₇ : 0 ≤ g (p + t • e₀) 0 := hH ht
    rw [slope_def_field]
    simp only [zero_smul, add_zero, h₆, sub_zero]
    exact div_nonneg h₇ ht0.le
  exact lt_of_le_of_ne hnonneg hnonzero.symm

theorem exists_halfSpace_localInverse
    {g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} {s : Set (Fin (n + 1) → ℝ)} (hs : IsOpen s)
    {p : Fin (n + 1) → ℝ} (hp : p ∈ s) (hp0 : p 0 = 0)
    (hg : ContDiffOn ℝ ∞ g (closedHalfSpace n ∩ s))
    (h0 : ∀ y ∈ s, y 0 = 0 → g y 0 = 0) (hH : MapsTo g (closedHalfSpace n ∩ s) (closedHalfSpace n))
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (hL : fderivWithin ℝ g (closedHalfSpace n ∩ s) p = L) :
    ∃ e : OpenPartialHomeomorph (Fin (n + 1) → ℝ) (Fin (n + 1) → ℝ),
      p ∈ e.source ∧ e.source ⊆ s ∧ (∀ y ∈ e.source, 0 ≤ y 0 → e y = g y) ∧
        (∀ y ∈ e.source, 0 ≤ e y 0 ↔ 0 ≤ y 0) ∧
          ContDiffOn ℝ ∞ e.symm (e.target ∩ closedHalfSpace n) := by
  have hu := uniqueDiffOn_closedHalfSpace_inter hs
  have hpH : p ∈ closedHalfSpace n ∩ s := ⟨hp0.ge, hp⟩
  set D := fderivWithin ℝ g (closedHalfSpace n ∩ s) with hD
  have hder : ∀ y ∈ closedHalfSpace n ∩ s, HasFDerivWithinAt g (D y) (closedHalfSpace n ∩ s) y :=
    fun y hy => ((hg.differentiableOn (by simp)) y hy).hasFDerivWithinAt
  have hcoord : ∀ y ∈ closedHalfSpace n ∩ s, HasFDerivWithinAt (fun z => g z 0)
      ((ContinuousLinearMap.proj 0).comp (D y)) (closedHalfSpace n ∩ s) y := fun y hy =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
      0).hasFDerivAt.comp_hasFDerivWithinAt y (hder y hy)
  set e₀ : Fin (n + 1) → ℝ := Pi.single 0 1 with he₀
  have hpos : 0 < L e₀ 0 := by
    have h₁ : Surjective (D p) := by
      rw [hL]
      exact L.surjective
    have h : 0 < D p e₀ 0 := normal_fderivWithin_pos hs hp hp0 hg h0 hH h₁
    rwa [hL] at h
  have hDc : ContinuousOn D (closedHalfSpace n ∩ s) :=
    (hg.fderivWithin hu (m := 0) (by simp)).continuousOn
  have hopen : IsOpen (range ((↑) : ((Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) →
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))) := ContinuousLinearEquiv.isOpen
  have hev : ∀ᶠ y in 𝓝[closedHalfSpace n ∩ s] p, 0 < D y e₀ 0 ∧
      D y ∈ range ((↑) : ((Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) →
        (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) := by
    have h₁ : ContinuousWithinAt D (closedHalfSpace n ∩ s) p := hDc p hpH
    have h₂ : ContinuousWithinAt (fun y => D y e₀ 0) (closedHalfSpace n ∩ s) p :=
      (continuous_apply 0).continuousAt.comp_continuousWithinAt
        (h₁.clm_apply continuousWithinAt_const)
    refine (h₂.tendsto.eventually_const_lt (by rw [hL]; exact hpos)).and
      (h₁.tendsto.eventually (hopen.mem_nhds ⟨L, ?_⟩))
    exact hL.symm
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsWithin_iff.1 hev
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hs p hp
  set r := min δ ε with hr
  have hr0 : 0 < r := lt_min hδ hε
  have hrs : ball p r ⊆ s := (ball_subset_ball (min_le_right _ _)).trans hεs
  have hgood : ∀ y ∈ closedHalfSpace n ∩ ball p r, 0 < D y e₀ 0 ∧
      D y ∈ range ((↑) : ((Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) →
        (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) := fun y hy =>
    hsub ⟨ball_subset_ball (min_le_left _ _) hy.2, hy.1, hrs hy.2⟩
  have hstrict : HasStrictFDerivAt (reflectionExtension g)
      (L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) p :=
    hasStrictFDerivAt_reflectionExtension hs hp hp0 hg hL
  set e₁ := hstrict.toOpenPartialHomeomorph (reflectionExtension g) with he₁
  set e := e₁.restrOpen (ball p r) isOpen_ball with he
  have hecoe : ∀ y, e y = reflectionExtension g y := fun y => rfl
  have hsource : e.source = e₁.source ∩ ball p r := rfl
  have hval : ∀ y ∈ e.source, 0 ≤ y 0 → e y = g y := fun y _ hy => by
    rw [hecoe, reflectionExtension, ite_eq_left hy]
  have hstrictpos : ∀ z ∈ ball p r, 0 < z 0 → 0 < g z 0 := fun z hz hz0 => by
    have hπz : boundaryProjection z ∈ ball p r := by
      have h' := dist_boundaryProjection_le z p
      rw [boundaryProjection_eq_self hp0] at h'
      exact h'.trans_lt hz
    have hzeq : boundaryProjection z + z 0 • e₀ = z := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [he₀, boundaryProjection]
      · simp [he₀, boundaryProjection, hi]
    set c := fun t : ℝ => boundaryProjection z + t • e₀ with hc
    have hcmem : ∀ t ∈ Icc (0 : ℝ) (z 0), c t ∈ closedHalfSpace n ∩ ball p r := fun t ht => by
      refine ⟨by simpa [hc, closedHalfSpace, he₀, boundaryProjection] using ht.1, ?_⟩
      have hmem := (convex_ball p r).add_smul_sub_mem hπz hz
        (t := t / z 0) ⟨div_nonneg ht.1 hz0.le, (div_le_one hz0).2 ht.2⟩
      have e' : boundaryProjection z + (t / z 0) • (z - boundaryProjection z) = c t := by
        have e'' : z - boundaryProjection z = z 0 • e₀ := by
          rw [sub_eq_iff_eq_add']
          exact hzeq.symm
        rw [e'', smul_smul, div_mul_cancel₀ t hz0.ne']
      rwa [e'] at hmem
    have hcs : ∀ t ∈ Icc (0 : ℝ) (z 0), c t ∈ closedHalfSpace n ∩ s := fun t ht =>
      ⟨(hcmem t ht).1, hrs (hcmem t ht).2⟩
    have hcd : ∀ t : ℝ, HasDerivAt c e₀ t := fun t => by
      simpa [hc] using ((hasDerivAt_id t).smul_const e₀).const_add (boundaryProjection z)
    have hmono : StrictMonoOn (fun t => g (c t) 0) (Icc (0 : ℝ) (z 0)) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => D (c t) e₀ 0) (convex_Icc _ _)
        (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
      · exact (hcoord _ (hcs t ht)).continuousWithinAt.comp
          (hcd t).continuousAt.continuousWithinAt hcs
      · have h := (hcoord _ (hcs t (interior_subset ht))).comp_hasDerivWithinAt_of_eq t
          (s := interior (Icc (0 : ℝ) (z 0))) (hcd t).hasDerivWithinAt
          (fun u hu => hcs u (interior_subset hu)) rfl
        exact h
      · exact (hgood _ (hcmem t (interior_subset ht))).1
    have h := hmono (left_mem_Icc.2 hz0.le) (right_mem_Icc.2 hz0.le) hz0
    have h₁ : g (c 0) 0 = 0 := h0 _ (hcs 0 (left_mem_Icc.2 hz0.le)).2
      (by simp [hc, boundaryProjection])
    change g (c 0) 0 < g (c (z 0)) 0 at h
    rw [h₁, show c (z 0) = z from hzeq] at h
    exact h
  have hside : ∀ y ∈ e.source, 0 ≤ e y 0 ↔ 0 ≤ y 0 := fun y hy => by
    refine ⟨fun h => le_of_not_gt fun hy0 => ?_, fun hy0 => ?_⟩
    · have hyb : y ∈ ball p r := (hsource ▸ hy).2
      have hσy : boundaryReflection y ∈ ball p r := by
        have h' := dist_boundaryReflection_le y p
        rw [boundaryReflection_eq_self hp0] at h'
        exact h'.trans_lt hyb
      have h₁ := hstrictpos _ hσy (by simpa [boundaryReflection] using hy0)
      have hπy : boundaryProjection y ∈ s := by
        refine hrs ?_
        have h' := dist_boundaryProjection_le y p
        rw [boundaryProjection_eq_self hp0] at h'
        exact h'.trans_lt hyb
      have h₂ : g (boundaryProjection y) 0 = 0 := h0 _ hπy (by simp [boundaryProjection])
      rw [hecoe, reflectionExtension, ite_eq_right hy0.not_ge, Pi.sub_apply, Pi.smul_apply, h₂,
        smul_zero, zero_sub] at h
      linarith
    · rw [hval y hy hy0]
      exact hH ⟨hy0, hrs (hsource ▸ hy).2⟩
  refine ⟨e, ⟨hstrict.mem_toOpenPartialHomeomorph_source, mem_ball_self hr0⟩,
    fun y hy => hrs (hsource ▸ hy).2, hval, hside, ?_⟩
  set V := e.target ∩ closedHalfSpace n with hV
  have hVu : UniqueDiffOn ℝ V := by
    rw [hV, inter_comm]
    exact uniqueDiffOn_closedHalfSpace_inter e.open_target
  have hback : ∀ z ∈ V, e.symm z ∈ closedHalfSpace n ∩ ball p r := fun z hz => by
    have hy := e.map_target hz.1
    refine ⟨(hside _ hy).1 ?_, (hsource ▸ hy).2⟩
    rw [e.right_inv hz.1]
    exact hz.2
  have hmaps : MapsTo e.symm V (closedHalfSpace n ∩ s) := fun z hz =>
    ⟨(hback z hz).1, hrs (hback z hz).2⟩
  have hinv : ∀ z ∈ V, HasFDerivWithinAt e.symm (D (e.symm z)).inverse V z ∧
      (D (e.symm z)).IsInvertible := fun z hz => by
    obtain ⟨A, hA⟩ := (hgood _ (hback z hz)).2
    have hgz : ∀ w ∈ V, g (e.symm w) = w := fun w hw => by
      rw [← hval _ (e.map_target hw.1) (hback w hw).1, e.right_inv hw.1]
    have h := HasFDerivWithinAt.of_local_left_inverse (g := e.symm) (f := g) (f' := A)
      (s := V) (t := closedHalfSpace n ∩ s) (a := z)
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((e.continuousAt_symm hz.1).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono hmaps))
      (by
        rw [hA]
        exact hder _ (hmaps hz)) hz (eventually_mem_nhdsWithin.mono hgz)
    refine ⟨?_, ⟨A, hA⟩⟩
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    exact h
  have hsmooth : ∀ m : ℕ, ContDiffOn ℝ m e.symm V := fun m => by
    induction m with
    | zero =>
      exact contDiffOn_zero.2 fun z hz => (hinv z hz).1.continuousWithinAt
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_fderivWithin hVu]
      refine ⟨fun z hz => (hinv z hz).1.differentiableWithinAt, by simp, ?_⟩
      have h₁ : ContDiffOn ℝ m (fun z => (D (e.symm z)).inverse) V := fun z hz => by
        have h₂ : ContDiffOn ℝ m D (closedHalfSpace n ∩ s) :=
          hg.fderivWithin hu (by exact_mod_cast le_top)
        exact ((hinv z hz).2.contDiffAt_map_inverse).comp_contDiffWithinAt z
          ((h₂.comp ih hmaps) z hz)
      exact h₁.congr fun z hz => (hinv z hz).1.fderivWithin (hVu z hz)
  exact contDiffOn_infty.2 hsmooth

end Novikov.HomotopySphere
