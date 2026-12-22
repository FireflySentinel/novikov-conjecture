module

public import Novikov.WallSurgery.Odd.HandleKappa
public import Novikov.WallSurgery.Normal.Basic

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  HandleSphere SurgeryTube Surgery openUnitBall handleCollar rimPoint handlePoint
  norm_rimPoint_le IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Normal

open Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
  (hasMFDerivAt_opens_val)

universe u

theorem contMDiffAt_and_injective_of_comp_localDiffeomorph {E H E' H' E'' H'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
    {f : M → N} {G : N → P} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x)
    (hs : ContMDiffAt I K ∞ (G ∘ f) x) (hd : Injective (mfderiv I K (G ∘ f) x)) :
    ContMDiffAt J K ∞ G (f x) ∧ Injective (mfderiv J K G (f x)) := by
  have hG : ContMDiffAt J K ∞ G (f x) :=
    Novikov.SmoothCobordism.contMDiffAt_of_comp_isLocalDiffeomorphAt hf hs
  refine ⟨hG, ?_⟩
  have hc := mfderiv_comp (I' := J) x (hG.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have hsurj : Surjective (mfderiv I J f x) :=
    (hf.mfderivToContinuousLinearEquiv (by simp)).surjective
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨v, rfl⟩ := hsurj w
  have h : mfderiv I K (G ∘ f) x v = 0 := (DFunLike.congr_fun hc v).trans hw
  have hv : v = 0 := hd (h.trans (map_zero _).symm)
  rw [hv, map_zero]

theorem injective_mfderiv_of_leftInverse_on {E H E' H' E'' H'' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
    {f : M → N} {G : N → P} {ι : M → P} {x : M} (hf : MDifferentiableAt I J f x)
    (hG : MDifferentiableAt J K G (f x)) (h : G ∘ f =ᶠ[𝓝 x] ι)
    (hι : Injective (mfderiv I K ι x)) : Injective (mfderiv I J f x) := by
  have hc := (hG.hasMFDerivAt.comp x hf.hasMFDerivAt).congr_of_eventuallyEq h.symm
  have e := hc.mfderiv
  intro u v huv
  refine hι ?_
  have hu := DFunLike.congr_fun e u
  have hv := DFunLike.congr_fun e v
  exact hu.trans ((congrArg _ huv).trans hv.symm)

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}
  {g : c.MorseFunction} {η : g.GradientLikeField} {a b : ℝ}
  {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

theorem shape_mem (D : SlabData g η a b) (q : HandleSpace k × HandleSpace k)
    (h₁ : ‖q.1‖ < 1) (h₂ : ‖q.2‖ ≤ 1) :
    shapeMap q ∈ handleBox k ∧ shapeLevel q ∈ Icc (-1 : ℝ) 1 ∧
      g (D.H (shapeMap q)) = g D.p + D.d * shapeLevel q ∧
      D.H (shapeMap q) ∈ slabWindow D := by
  have hB := shapeB_pos q
  have hBsq := shapeB_sq q
  have hz : ‖q.2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.2]
  have hx : ‖q.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q.1]
  have hfrac : 4 * ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h : (1 : ℝ) ≤ (1 + ‖q.2‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖q.2‖]
    nlinarith
  have hroot : Real.sqrt (1 + 4 * ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) ^ 2) ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hB2 : shapeB q ^ 2 < 2 := by
    rw [hBsq]
    linarith
  have hlv : shapeLevel q ∈ Icc (-1 : ℝ) 1 := by
    rw [shapeLevel_eq]
    have h₃ := mul_nonneg (show 0 ≤ 1 - ‖q.2‖ ^ 2 by linarith) (sq_nonneg (shapeB q))
    have h₄ : (1 - ‖q.2‖ ^ 2) * shapeB q ^ 2 ≤ 1 * 2 :=
      mul_le_mul (by linarith [sq_nonneg ‖q.2‖]) hB2.le (sq_nonneg _) zero_le_one
    constructor <;> linarith
  have hm : shapeMap q ∈ handleBox k := by
    have h₅ := shapeB_eq_sqrt q
    have h₆ := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖(shapeMap q).1‖ ^ 2 by positivity)
    rw [← h₅] at h₆
    have hn2 : ‖(shapeMap q).2‖ = shapeB q * ‖q.2‖ := by
      change ‖shapeB q • q.2‖ = _
      rw [norm_smul, Real.norm_of_nonneg hB.le]
    have h₇ : shapeB q < 2 := by nlinarith
    refine ⟨mem_ball_zero_iff.2 (by nlinarith [norm_nonneg (shapeMap q).1]),
      mem_ball_zero_iff.2 ?_⟩
    rw [hn2]
    have := mul_le_of_le_one_right hB.le h₂
    linarith
  have hv : g (D.H (shapeMap q)) = g D.p + D.d * shapeLevel q := D.value_H _ hm
  refine ⟨hm, hlv, hv, ?_⟩
  change g (D.H (shapeMap q)) ∈ Icc (g D.p - D.d) (g D.p + D.d)
  rw [hv]
  have h₈ := mul_le_mul_of_nonneg_left hlv.1 D.d_pos.le
  have h₉ := mul_le_mul_of_nonneg_left hlv.2 D.d_pos.le
  constructor <;> linarith

theorem flow_tube_eq_shape (D : SlabData g η a b) (s : HandleSphere (k + 1))
    (q : HandleSpace k × HandleSpace k) (h₀ : q.1 ≠ 0) (h₁ : ‖q.1‖ < 1) (h₂ : ‖q.2‖ ≤ 1)
    (hs : q.1 = ‖q.1‖ • s.1) :
    D.Ψ (D.Ψ (D.H (tubePoint s (shapePoint q).1), a), g D.p + D.d * shapeLevel q) =
      D.H (shapeMap q) := by
  have hdp := D.d_pos
  have hgap := gap D
  have haI := (low_mem_Icc D).1
  have hlI := (low_mem_Icc D).2
  have hap : a < g D.p := by linarith
  have hpb : g D.p < b := by linarith
  obtain ⟨hm, hlv, hv, -⟩ := shape_mem D q h₁ h₂
  set w := (shapePoint q).1 with hw
  have hD₀ : (0 : ℝ) < 1 + ‖q.2‖ ^ 2 := by positivity
  have hn := norm_pos_iff.2 h₀
  have hwe : w = (2 * ‖q.1‖ / (1 + ‖q.2‖ ^ 2)) • q.2 := rfl
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwe, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_one hD₀]
    have h : 2 * ‖q.1‖ * ‖q.2‖ ≤ 2 * 1 * ‖q.2‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    nlinarith [sq_nonneg (‖q.2‖ - 1)]
  have hsq : tubeSqueeze w = w := tubeSqueeze_of_norm_le hw1
  obtain ⟨hP₁, hP₂, hPv⟩ := tubePoint_mem_level D s w
  set P := tubePoint s w with hP
  have hr := one_le_tubeRadius w
  set r := tubeRadius w with hrd
  have hr0 : 0 < r := by linarith
  have hA := shapeA_pos q
  have hB := shapeB_pos q
  have hAB : shapeA q * shapeB q = 1 / (1 + ‖q.2‖ ^ 2) := by
    change 1 / ((1 + ‖q.2‖ ^ 2) * shapeB q) * shapeB q = 1 / (1 + ‖q.2‖ ^ 2)
    field_simp
  set α := shapeA q * ‖q.1‖ with hα
  have hα0 : 0 < α := mul_pos hA hn
  have hαr : 0 < r / α := div_pos hr0 hα0
  have hX : (shapeMap q).1 = α • s.1 := by
    change shapeA q • q.1 = α • s.1
    conv_lhs => arg 2; rw [hs]
    rw [smul_smul]
  have hY : (shapeMap q).2 = shapeB q • q.2 := rfl
  have horbit : shapeMap q =
      (Real.exp (-Real.log (r / α)) • P.1, Real.exp (Real.log (r / α)) • P.2) := by
    rw [Real.exp_neg, Real.exp_log hαr, inv_div]
    refine Prod.ext ?_ ?_
    · change (shapeMap q).1 = (α / r) • (r • s.1)
      rw [hX, smul_smul, div_mul_cancel₀ α hr0.ne']
    · change (shapeMap q).2 = (r / α) • ((2 * r)⁻¹ • tubeSqueeze w)
      rw [hY, hsq, hwe, smul_smul, smul_smul]
      have h : α * shapeB q = ‖q.1‖ / (1 + ‖q.2‖ ^ 2) := by
        rw [hα, mul_right_comm, hAB]
        ring
      have e : r / α * (2 * r)⁻¹ * (2 * ‖q.1‖ / (1 + ‖q.2‖ ^ 2)) = shapeB q := by
        have h' : 2 * ‖q.1‖ / (1 + ‖q.2‖ ^ 2) = 2 * (α * shapeB q) := by
          rw [h]
          ring
        have hα' : α ≠ 0 := hα0.ne'
        have hr' : r ≠ 0 := hr0.ne'
        rw [h']
        field_simp
      rw [e]
  have horb := D.orbit P (shapeMap q) (Real.log (r / α)) (tubePoint_mem s w) hm horbit
    (tubePoint_ne_zero s w)
  rw [hv] at horb
  have hsI : g D.p + D.d * shapeLevel q ∈ Icc a b := by
    have h₈ := mul_le_mul_of_nonneg_left hlv.1 hdp.le
    have h₉ := mul_le_mul_of_nonneg_left hlv.2 hdp.le
    constructor <;> linarith
  have hDs : (D.H P, g D.p + D.d * shapeLevel q) ∈ levelFlowDomain g η a b D.p := by
    have hgP : g (D.H P) ∈ Icc a b := hPv.symm ▸ hlI
    refine ⟨hgP, hsI, hP₁.2.2.1, fun hL => ?_, fun hR => ?_⟩
    · by_cases hz : q.2 = 0
      · have hlt : shapeLevel q < 0 := by
          rw [shapeLevel_eq, hz, norm_zero]
          have hB1 : 1 < shapeB q ^ 2 := by
            rw [shapeB_sq]
            have h : 1 < Real.sqrt (1 + 4 * ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) ^ 2) := by
              rw [Real.lt_sqrt zero_le_one, one_pow, lt_add_iff_pos_right]
              positivity
            linarith
          linarith
        have := mul_neg_of_pos_of_neg hdp hlt
        change g D.p + D.d * shapeLevel q < g D.p
        linarith
      · refine (D.not_left P (tubePoint_mem s w) (fun h => ?_) hL).elim
        have h' : (2 * r)⁻¹ • tubeSqueeze w = 0 := h
        rw [hsq] at h'
        have hw0 := (smul_eq_zero.1 h').resolve_left (inv_ne_zero (by positivity))
        rw [hwe] at hw0
        exact hz ((smul_eq_zero.1 hw0).resolve_left (by positivity))
    · have h := Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet' η hR
      change g D.p ≤ g (D.H P) at h
      rw [hPv] at h
      linarith
  rw [D.Ψ_Ψ _ hP₁ _ hDs]
  exact horb

theorem exists_isSlabMap (D : SlabData g η a b) (j : V → c.total) (j' : W → c.total)
    (hj : Manifold.IsSmoothEmbedding (manifoldModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ j)
    (hr : range j = g ⁻¹' {a}) (hr' : range j' = g ⁻¹' {b}) (S : SlabSurgery D j j')
    {B' : CompactManifold.{u} (closedModel (2 * k))} (c' : RelativeCobordism V W B')
    (τ : SurgeryTrace S.T S.s c') : ∃ κ, IsSlabMap g a b j j' c' κ := by
  classical
  set I := cobordismModel (2 * k + 1) with hI
  have hdp := D.d_pos
  have hgap := gap D
  have haI := (low_mem_Icc D).1
  have hlI := (low_mem_Icc D).2
  have hbI := (high_mem_Icc D).1
  have huI := (high_mem_Icc D).2
  have hlt : g D.p - D.d < g D.p := by linarith
  have hgt : g D.p < g D.p + D.d := by linarith
  have hap : a < g D.p := by linarith
  have hpb : g D.p < b := by linarith
  have hlev : ∀ v, g (j v) = a := fun v => by
    have h : j v ∈ g ⁻¹' {a} := hr ▸ mem_range_self v
    exact h
  have hlev' : ∀ w, g (j' w) = b := fun w => by
    have h : j' w ∈ g ⁻¹' {b} := hr' ▸ mem_range_self w
    exact h
  obtain ⟨L, hLs, hL0, hL1, hLneg, hLI, hLd, hLm⟩ := exists_cylinderHeight D j j' S
  obtain ⟨F, hFs, hFI, hFlow, hFhigh, hFside, hFd⟩ := exists_levelStretch D
  have hcyl : ∀ z : V × unitInterval, (show (cylinder V).carrier from z) ∈ τ.tube.complement →
      z.1 ∈ S.T.core → z.2 < 1 := by
    rintro ⟨v, t⟩ hz ⟨s, hs⟩
    refine lt_of_le_of_ne t.2.2 fun h => hz ⟨s, ?_⟩
    change τ.tube.toFun (s, SmoothCobordism.halfSpaceOrigin (k + 1 + 1)) =
      ((v, t) : V × unitInterval)
    rw [τ.tube_apply]
    have ht : t = 1 := h
    refine Prod.ext hs ?_
    rw [ht]
    exact collarTime_of_eq_zero _ le_rfl rfl
  set κold : V × unitInterval → c.total := fun z => D.Ψ (j z.1, g D.p + D.d * L z) with hκold
  have hlevel : ∀ z : V × unitInterval, (z.1 ∈ S.T.core → z.2 < 1) →
      g D.p + D.d * L z ∈ Icc (g D.p - D.d) (g D.p + D.d) := by
    intro z hz
    have h := hLI z hz
    have h₁ := mul_le_mul_of_nonneg_left h.1 hdp.le
    have h₂ := mul_le_mul_of_nonneg_left h.2 hdp.le
    constructor <;> linarith
  have hsub : Icc (g D.p - D.d) (g D.p + D.d) ⊆ Icc a b := fun x hx =>
    ⟨le_trans (by linarith) hx.1, hx.2.trans (by linarith)⟩
  have hDold : ∀ z : V × unitInterval, (z.1 ∈ S.T.core → z.2 < 1) →
      (j z.1, g D.p + D.d * L z) ∈ levelFlowDomain g η a b D.p := by
    intro z hz
    have hI' := hsub (hlevel z hz)
    refine ⟨(hlev z.1).symm ▸ haI, hI', fun e => ?_, fun hmem => ?_, fun hmem => ?_⟩
    · have h := hlev z.1
      rw [show j z.1 = D.p from e] at h
      exact hap.ne' h
    · by_cases hcore : z.1 ∈ S.T.core
      · have := mul_neg_of_pos_of_neg hdp (hLneg z.1 hcore z.2 (hz hcore))
        change g D.p + D.d * L (z.1, z.2) < g D.p
        linarith
      · have h := (S.mem_upper ⟨z.1, hcore⟩).2.2.2.1 hmem
        exact absurd h (not_lt.2 hpb.le)
    · have h := Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet' η hmem
      change g D.p ≤ g (j z.1) at h
      rw [hlev] at h
      exact absurd h (not_le.2 hap)
  set κh : HandleSpace k × HandleSpace k → c.total := fun q => D.H (shapeMap q) with hκh
  have hrimn : ∀ p : handleCollar (k + 1), ‖rimPoint p‖ ≤ 1 := norm_rimPoint_le
  have hkey : ∀ (z : (cylinder V).carrier) (_ : z ∈ τ.tube.complement)
      (x w : HandleSpace k) (hw : ‖w‖ ≤ 1) (s : HandleSphere (k + 1)), x ≠ 0 → ‖x‖ < 1 →
      x = ‖x‖ • s.1 → z = τ.tube.toFun (s, handlePoint ‖x‖ (norm_nonneg _) w hw) →
      κold z = κh (x, w) := by
    intro z hz x w hw s hx0 hx1 hxs hze
    rw [τ.tube_apply] at hze
    have htail : WithLp.toLp 2 (Fin.tail (handlePoint ‖x‖ (norm_nonneg _) w hw).1) =
        (shapePoint (x, w)).1 := by
      refine PiLp.ext fun i => ?_
      change ‖x‖ * (2 * w i / (1 + ‖w‖ ^ 2)) = (2 * ‖x‖ / (1 + ‖w‖ ^ 2)) * w i
      ring
    have htime : ((collarTime ((handlePoint ‖x‖ (norm_nonneg _) w hw).1 0)
        ((handlePoint ‖x‖ (norm_nonneg _) w hw).2 0 rfl) : unitInterval) : ℝ) =
        (shapePoint (x, w)).2 := by
      change 1 - ‖x‖ * ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) /
        (2 * (1 + ‖x‖ * ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)))) =
        1 - ‖x‖ * (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) /
          (2 * (1 + ‖x‖ * (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)))
      rw [mul_div_assoc ‖x‖ (1 - ‖w‖ ^ 2) (1 + ‖w‖ ^ 2)]
    rw [htail] at hze
    set t := collarTime ((handlePoint ‖x‖ (norm_nonneg _) w hw).1 0)
      ((handlePoint ‖x‖ (norm_nonneg _) w hw).2 0 rfl) with ht
    have hz1 : (show V × unitInterval from z) = (S.T.toFun (s, (shapePoint (x, w)).1), t) := hze
    have hLv : L (S.T.toFun (s, (shapePoint (x, w)).1), t) = shapeLevel (x, w) :=
      hLm s (x, w) hx0 hx1 hw t htime
    change κold (show V × unitInterval from z) = _
    rw [hz1]
    change D.Ψ (j (S.T.toFun (s, (shapePoint (x, w)).1)), g D.p + D.d *
      L (S.T.toFun (s, (shapePoint (x, w)).1), t)) = D.H (shapeMap (x, w))
    rw [hLv, S.j_T]
    exact flow_tube_eq_shape D s (x, w) hx0 hx1 hw hxs
  set h := τ.handle with hh
  have hold := h.old_isSmoothOpenEmbedding
  have hdisc := h.disc_isSmoothOpenEmbedding
  have hrim := h.rim_isSmoothOpenEmbedding
  have holdinj : Injective h.old := hold.isOpenEmbedding.injective
  have hdiscinj : Injective h.disc := hdisc.isOpenEmbedding.injective
  have hriminj : Injective h.rim := hrim.isOpenEmbedding.injective
  set κ₀ : c'.total → c.total := fun x =>
    if h₁ : x ∈ range h.old then κold (h₁.choose).1
    else if h₂ : x ∈ range h.disc then κh ((h₂.choose).1.1, (h₂.choose).2.1)
    else if h₃ : x ∈ range h.rim then κh ((h₃.choose).1.1, rimPoint (h₃.choose).2)
    else D.p with hκ₀
  have hκo : ∀ z, κ₀ (h.old z) = κold z.1 := by
    intro z
    have h₁ : h.old z ∈ range h.old := mem_range_self z
    have e : κ₀ (h.old z) = κold (h₁.choose).1 := dite_eq_left h₁
    rw [e, holdinj h₁.choose_spec]
  have holdcase : ∀ (z : τ.tube.complement) (x w : HandleSpace k) (hw : ‖w‖ ≤ 1), x ≠ 0 →
      ‖x‖ < 1 → (∃ s : HandleSphere (k + 1), x = ‖x‖ • s.1 ∧
        z.1 = τ.tube.toFun (s, handlePoint ‖x‖ (norm_nonneg _) w hw)) →
      κold z.1 = κh (x, w) := by
    rintro z x w hw hx0 hx1 ⟨s, hxs, hze⟩
    exact hkey z.1 z.2 x w hw s hx0 hx1 hxs hze
  have hball : ∀ x : openUnitBall (k + 1), ‖x.1‖ < 1 := fun x => mem_ball_zero_iff.1 x.2
  have hκd : ∀ d, κ₀ (h.disc d) = κh (d.1.1, d.2.1) := by
    intro d
    by_cases h₁ : h.disc d ∈ range h.old
    · obtain ⟨z, hz⟩ := h₁
      obtain ⟨hx0, hex⟩ := (h.old_eq_disc z d.1 d.2).1 hz
      rw [← hz, hκo]
      exact holdcase z d.1.1 d.2.1 (hball d.2).le hx0 (hball d.1) hex
    · have h₂ : h.disc d ∈ range h.disc := mem_range_self d
      have e : κ₀ (h.disc d) = κh ((h₂.choose).1.1, (h₂.choose).2.1) := by
        change (if h₁ : h.disc d ∈ range h.old then κold (h₁.choose).1
          else if h₂ : h.disc d ∈ range h.disc then κh ((h₂.choose).1.1, (h₂.choose).2.1)
          else _) = _
        rw [dite_eq_right h₁, dite_eq_left h₂]
      rw [e, hdiscinj h₂.choose_spec]
  have hκr : ∀ r, κ₀ (h.rim r) = κh (r.1.1, rimPoint r.2) := by
    intro r
    by_cases h₁ : h.rim r ∈ range h.old
    · obtain ⟨z, hz⟩ := h₁
      obtain ⟨hx0, hex⟩ := (h.old_eq_rim z r.1 r.2).1 hz
      rw [← hz, hκo]
      exact holdcase z r.1.1 (rimPoint r.2) (hrimn r.2) hx0 (hball r.1) hex
    by_cases h₂ : h.rim r ∈ range h.disc
    · obtain ⟨d, hd⟩ := h₂
      obtain ⟨hx, hz⟩ := (h.disc_eq_rim d.1 r.1 d.2 r.2).1 hd
      rw [← hd, hκd]
      rw [hx, hz]
    · have h₃ : h.rim r ∈ range h.rim := mem_range_self r
      have e : κ₀ (h.rim r) = κh ((h₃.choose).1.1, rimPoint (h₃.choose).2) := by
        change (if h₁ : h.rim r ∈ range h.old then κold (h₁.choose).1
          else if h₂ : h.rim r ∈ range h.disc then κh ((h₂.choose).1.1, (h₂.choose).2.1)
          else if h₃ : h.rim r ∈ range h.rim then κh ((h₃.choose).1.1, rimPoint (h₃.choose).2)
          else D.p) = _
        rw [dite_eq_right h₁, dite_eq_right h₂, dite_eq_left h₃]
      rw [e, hriminj h₃.choose_spec]
  set U : Set (V × unitInterval) :=
    {z | (show (cylinder V).carrier from z) ∈ τ.tube.complement} with hU
  have hUo : IsOpen U := τ.tube.complement.isOpen
  have hUL : U ⊆ {z | z.1 ∈ S.T.core → z.2 < 1} := fun z hz => hcyl z hz
  have hκolds : ContMDiffOn I I ∞ κold U := by
    refine contMDiff_flow_level D (hj.contMDiff.comp contMDiff_fst).contMDiffOn ?_
      fun z hz => hDold z (hUL hz)
    have h₁ : ContDiff ℝ ∞ fun x : ℝ => g D.p + D.d * x :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact h₁.contMDiff.comp_contMDiffOn (hLs.mono hUL)
  have hga : ∀ z ∈ U, g (κold z) = g D.p + D.d * L z := fun z hz =>
    D.value_Ψ _ (hDold z (hUL hz))
  have hback : ∀ z ∈ U, (κold z, a) ∈ levelFlowDomain g η a b D.p ∧
      D.Ψ (κold z, a) = j z.1 := by
    intro z hz
    have h₁ := hDold z (hUL hz)
    have h₂ := mem_level_low D (η := η) (hlev z.1) haI hap
    refine ⟨(D.mem_Ψ _ h₁ a).2 h₂, ?_⟩
    change D.Ψ (D.Ψ (j z.1, g D.p + D.d * L z), a) = j z.1
    rw [D.Ψ_Ψ _ h₁ _ h₂]
    exact (congrArg (fun t => D.Ψ (j z.1, t)) (hlev z.1).symm).trans (D.Ψ_self _ h₂)
  have hκoldd : ∀ z ∈ U, Injective (mfderiv I I κold z) := by
    intro z hz
    refine (injective_iff_map_eq_zero _).2 fun ζ hζ => ?_
    have hUn : U ∈ 𝓝 z := hUo.mem_nhds hz
    have hκm : MDifferentiableAt I I κold z := (hκolds.contMDiffAt hUn).mdifferentiableAt
      (by simp)
    have hjm : MDifferentiableAt (manifoldModel (2 * k + 1)) I j z.1 :=
      hj.contMDiff.mdifferentiableAt (by simp)
    set t : Set c.total := {y | (y, a) ∈ levelFlowDomain g η a b D.p} with ht
    have hGon : ContMDiffOn I I ∞ (fun y => D.Ψ (y, a)) t :=
      contMDiff_flow_level D contMDiffOn_id contMDiffOn_const fun y hy => hy
    have hGw : MDifferentiableWithinAt I I (fun y => D.Ψ (y, a)) t (κold z) :=
      (hGon _ (hback z hz).1).mdifferentiableWithinAt (by simp)
    have hc := HasMFDerivWithinAt.comp z (s := U) (u := t) (f := κold)
      (g := fun y => D.Ψ (y, a)) hGw.hasMFDerivWithinAt
      hκm.hasMFDerivAt.hasMFDerivWithinAt fun y hy => (hback y hy).1
    have heq : (fun y => D.Ψ (y, a)) ∘ κold =ᶠ[𝓝 z] j ∘ Prod.fst := by
      filter_upwards [hUn] with y hy
      exact (hback y hy).2
    have h₁ := ((hc.hasMFDerivAt hUn).congr_of_eventuallyEq heq.symm).mfderiv
    have h₂ := mfderiv_comp (I' := manifoldModel (2 * k + 1)) z hjm
      (mdifferentiableAt_fst : MDifferentiableAt I (manifoldModel (2 * k + 1)) Prod.fst z)
    rw [mfderiv_fst] at h₂
    have h₃ : mfderiv (manifoldModel (2 * k + 1)) I j z.1 ζ.1 = 0 := by
      refine (DFunLike.congr_fun h₂ ζ).symm.trans ((DFunLike.congr_fun h₁ ζ).trans ?_)
      change mfderivWithin I I (fun y => D.Ψ (y, a)) t (κold z) (mfderiv I I κold z ζ) = _
      rw [hζ]
      exact map_zero _
    have hζ1 : ζ.1 = 0 := by
      have hinj := hj.isImmersion.mfderiv_injective (by simp) z.1
      exact hinj (h₃.trans (map_zero _).symm)
    have hLm' : MDifferentiableAt I 𝓘(ℝ) L z :=
      ((hLs.mono hUL).contMDiffAt hUn).mdifferentiableAt (by simp)
    have h₄ : mfderiv I 𝓘(ℝ) L z ζ = (0 : ℝ) := by
      have hf : HasDerivAt (fun x : ℝ => g D.p + D.d * x) (D.d * 1) (L z) :=
        ((hasDerivAt_id' (L z)).const_mul D.d).const_add (g D.p)
      have c₁ := HasMFDerivAt.comp z (g := fun x : ℝ => g D.p + D.d * x) (f := L)
        hf.hasFDerivAt.hasMFDerivAt hLm'.hasMFDerivAt
      have e : g.toFun ∘ κold =ᶠ[𝓝 z] (fun x : ℝ => g D.p + D.d * x) ∘ L := by
        filter_upwards [hUn] with y hy
        exact hga y hy
      have hgs : ContMDiff I 𝓘(ℝ) ∞ g.toFun := g.contMDiff
      have c₂ := (HasMFDerivAt.comp z (g := g.toFun) (f := κold)
        (hgs.mdifferentiableAt (x := κold z) (by simp)).hasMFDerivAt
        hκm.hasMFDerivAt).congr_of_eventuallyEq e.symm
      have h := DFunLike.congr_fun (c₁.mfderiv.symm.trans c₂.mfderiv) ζ
      change (show ℝ from mfderiv I 𝓘(ℝ) L z ζ) * (D.d * 1) =
        mfderiv I 𝓘(ℝ) g.toFun (κold z) (mfderiv I I κold z ζ) at h
      rw [hζ, map_zero, mul_one] at h
      exact (mul_eq_zero.1 h).resolve_right hdp.ne'
    have h₅ : mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s => L (z.1, s)) z.2 ζ.2 = (0 : ℝ) := by
      have h := mfderiv_prod_eq_add_apply (I := manifoldModel (2 * k + 1)) (I' := 𝓡∂ 1)
        (I'' := 𝓘(ℝ)) (f := L) (p := z) (v := ζ) hLm'
      have h0 := map_zero (mfderiv (manifoldModel (2 * k + 1)) 𝓘(ℝ) (fun y : V => L (y, z.2)) z.1)
      rw [h₄, hζ1] at h
      exact (h.trans ((congrArg (· + mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s => L (z.1, s)) z.2 ζ.2)
        h0).trans (zero_add _))).symm
    have hζ2 := hLd z (hUL hz) ζ.2 h₅
    exact Prod.ext hζ1 hζ2
  have hcoldo : ∀ z : τ.tube.complement, ContMDiffAt I I ∞ κ₀ (h.old z) ∧
      Injective (mfderiv I I κ₀ (h.old z)) := by
    intro z
    set v : τ.tube.complement → (cylinder V).carrier := Subtype.val with hv
    have e : κ₀ ∘ h.old = κold ∘ v := funext hκo
    have hUn : U ∈ 𝓝 z.1 := hUo.mem_nhds z.2
    have hvs : ContMDiffAt I I ∞ v z := contMDiff_subtype_val.contMDiffAt
    have hs : ContMDiffAt I I ∞ (κold ∘ v) z :=
      ContMDiffAt.comp z (g := κold) (f := v) (hκolds.contMDiffAt hUn) hvs
    have hd : Injective (mfderiv I I (κold ∘ v) z) := by
      have h₁ := mfderiv_comp (I' := I) z (g := κold) (f := v)
        ((hκolds.contMDiffAt hUn).mdifferentiableAt (by simp))
        (hvs.mdifferentiableAt (by simp))
      have h₂ : mfderiv I I v z = ContinuousLinearMap.id ℝ
          ((Fin (2 * k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :=
        Novikov.WallSurgery.Normal.mfderiv_opens_val (I := I) τ.tube.complement z
      intro u₁ u₂ huv
      have hu := DFunLike.congr_fun h₁ u₁
      have hv' := DFunLike.congr_fun h₁ u₂
      have h' := hκoldd z.1 z.2 (hu.symm.trans (huv.trans hv'))
      exact (DFunLike.congr_fun h₂ u₁).symm.trans (h'.trans (DFunLike.congr_fun h₂ u₂))
    rw [← e] at hs hd
    exact contMDiffAt_and_injective_of_comp_localDiffeomorph
      (hold.isLocalDiffeomorph z) hs hd
  have hshapeL : ∀ q : HandleSpace k × HandleSpace k, ‖q.1‖ < 1 → ‖q.2‖ ≤ 1 →
      ContMDiffAt 𝓘(ℝ, HandleSpace k × HandleSpace k) I ∞ κh q ∧
        ∃ Λ' : c.total → HandleSpace k × HandleSpace k,
          MDifferentiableAt I 𝓘(ℝ, HandleSpace k × HandleSpace k) Λ' (κh q) ∧
          ∀ᶠ y in 𝓝 q, Λ' (κh y) = y := by
    intro q h₁ h₂
    have hm := (shape_mem D q h₁ h₂).1
    have hboxo : IsOpen (handleBox k) := isOpen_ball.prod isOpen_ball
    have hsm : ContMDiff 𝓘(ℝ, HandleSpace k × HandleSpace k)
        𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ (shapeMap (E := HandleSpace k)) :=
      (contDiff_shapeMap (E := HandleSpace k)).contMDiff
    have hsi : ContMDiff 𝓘(ℝ, HandleSpace k × HandleSpace k)
        𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ (shapeInv (E := HandleSpace k)) :=
      (contDiff_shapeInv (E := HandleSpace k)).contMDiff
    have hH : ContMDiffAt 𝓘(ℝ, HandleSpace k × HandleSpace k) I ∞ D.H (shapeMap q) :=
      D.smooth_H.contMDiffAt (hboxo.mem_nhds hm)
    have hK : ContMDiffAt I 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ D.K (D.H (shapeMap q)) :=
      D.smooth_K.contMDiffAt (D.isOpen_O.mem_nhds (D.map_H hm))
    refine ⟨hH.comp q (hsm q), shapeInv ∘ D.K, ?_, ?_⟩
    · exact (hsi.mdifferentiableAt (by simp)).comp _ (hK.mdifferentiableAt (by simp))
    · have h : ∀ᶠ y in 𝓝 q, shapeMap y ∈ handleBox k :=
        hsm.continuous.continuousAt.eventually (hboxo.mem_nhds hm)
      filter_upwards [h] with y hy
      change shapeInv (D.K (D.H (shapeMap y))) = y
      rw [D.K_H _ hy, shapeInv_shapeMap]
  have : Fact (Module.finrank ℝ (HandleSpace k) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcdisc : ∀ d, ContMDiffAt I I ∞ κ₀ (h.disc d) ∧
      Injective (mfderiv I I κ₀ (h.disc d)) := by
    intro d
    set ι : openUnitBall (k + 1) × openUnitBall (k + 1) → HandleSpace k × HandleSpace k :=
      fun d => (d.1.1, d.2.1) with hι
    have h₁ : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1))) 𝓘(ℝ, HandleSpace k) ∞
        fun d : openUnitBall (k + 1) × openUnitBall (k + 1) => d.1.1 :=
      contMDiff_subtype_val.comp contMDiff_fst
    have h₂ : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1))) 𝓘(ℝ, HandleSpace k) ∞
        fun d : openUnitBall (k + 1) × openUnitBall (k + 1) => d.2.1 :=
      contMDiff_subtype_val.comp contMDiff_snd
    have hιs : ContMDiff ((𝓡 (k + 1)).prod (𝓡 (k + 1)))
        𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ ι := h₁.prodMk_space h₂
    obtain ⟨hs, Λ', hΛ', hev⟩ := hshapeL (ι d) (hball d.1) (hball d.2).le
    have hcs : ContMDiffAt ((𝓡 (k + 1)).prod (𝓡 (k + 1))) I ∞ (κh ∘ ι) d :=
      hs.comp d (hιs d)
    have hιd : Injective (mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1)))
        𝓘(ℝ, HandleSpace k × HandleSpace k) ι d) := by
      intro u v huv
      have hb : ∀ x : openUnitBall (k + 1), MDifferentiableAt (𝓡 (k + 1))
          𝓘(ℝ, HandleSpace k) (Subtype.val : openUnitBall (k + 1) → HandleSpace k) x :=
        fun x => (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
      have hbi : ∀ x : openUnitBall (k + 1), Injective (mfderiv (𝓡 (k + 1))
          𝓘(ℝ, HandleSpace k) (Subtype.val : openUnitBall (k + 1) → HandleSpace k) x) := by
        intro x
        have e :=
            hasMFDerivAt_opens_val
          (openUnitBall (k + 1)) x
        rw [e.mfderiv]
        exact injective_id
      have key : ∀ (P : HandleSpace k × HandleSpace k →L[ℝ] HandleSpace k)
          (f : openUnitBall (k + 1) × openUnitBall (k + 1) → HandleSpace k),
          (fun y => P (ι y)) = f →
          mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1))) 𝓘(ℝ, HandleSpace k) f d u =
            mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1))) 𝓘(ℝ, HandleSpace k) f d v := by
        intro P f hf
        have h₃ := mfderiv_comp (I' := 𝓘(ℝ, HandleSpace k × HandleSpace k)) d
          (g := P) (f := ι) P.differentiableAt.mdifferentiableAt
          ((hιs d).mdifferentiableAt (by simp))
        have e : P ∘ ι = f := hf
        rw [e] at h₃
        exact (DFunLike.congr_fun h₃ u).trans ((congrArg _ huv).trans
          (DFunLike.congr_fun h₃ v).symm)
      have k₁ := key (ContinuousLinearMap.fst ℝ _ _) (Subtype.val ∘ Prod.fst) rfl
      have k₂ := key (ContinuousLinearMap.snd ℝ _ _) (Subtype.val ∘ Prod.snd) rfl
      have d₁ := mfderiv_comp (I' := 𝓡 (k + 1)) d (hb d.1)
        (mdifferentiableAt_fst : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 (k + 1)))
          (𝓡 (k + 1)) Prod.fst d)
      have d₂ := mfderiv_comp (I' := 𝓡 (k + 1)) d (hb d.2)
        (mdifferentiableAt_snd : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 (k + 1)))
          (𝓡 (k + 1)) Prod.snd d)
      rw [mfderiv_fst] at d₁
      rw [mfderiv_snd] at d₂
      have e₁ := (DFunLike.congr_fun d₁ u).symm.trans (k₁.trans (DFunLike.congr_fun d₁ v))
      have e₂ := (DFunLike.congr_fun d₂ u).symm.trans (k₂.trans (DFunLike.congr_fun d₂ v))
      exact Prod.ext (hbi d.1 e₁) (hbi d.2 e₂)
    have hcd : Injective (mfderiv ((𝓡 (k + 1)).prod (𝓡 (k + 1))) I (κh ∘ ι) d) := by
      refine injective_mfderiv_of_leftInverse_on (hcs.mdifferentiableAt (by simp)) hΛ' ?_ hιd
      filter_upwards [hιs.continuous.continuousAt.eventually hev] with y hy
      exact hy
    have e : κ₀ ∘ h.disc = κh ∘ ι := funext hκd
    rw [← e] at hcs hcd
    exact contMDiffAt_and_injective_of_comp_localDiffeomorph
      (hdisc.isLocalDiffeomorph d) hcs hcd
  have hcrim : ∀ r, ContMDiffAt I I ∞ κ₀ (h.rim r) ∧ Injective (mfderiv I I κ₀ (h.rim r)) := by
    intro r
    set J := (𝓡 (k + 1)).prod ((𝓡 k).prod (𝓡∂ 1)) with hJ
    have hx : ContMDiff J 𝓘(ℝ, HandleSpace k) ∞
        fun r : openUnitBall (k + 1) × handleCollar (k + 1) => r.1.1 :=
      contMDiff_subtype_val.comp contMDiff_fst
    have hp : ContMDiff J ((𝓡 k).prod (𝓡∂ 1)) ∞
        fun r : openUnitBall (k + 1) × handleCollar (k + 1) => r.2.1 :=
      contMDiff_subtype_val.comp contMDiff_snd
    have hsph : ContMDiff J 𝓘(ℝ, HandleSpace k) ∞
        fun r : openUnitBall (k + 1) × handleCollar (k + 1) => r.2.1.1.1 :=
      (contMDiff_coe_sphere (n := k) (E := HandleSpace k) (m := ∞)).comp
        (contMDiff_fst.comp hp)
    have htm : ContMDiff J 𝓘(ℝ) ∞
        fun r : openUnitBall (k + 1) × handleCollar (k + 1) => (r.2.1.2 : ℝ) :=
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp (contMDiff_snd.comp hp)
    set ι : openUnitBall (k + 1) × handleCollar (k + 1) → HandleSpace k × HandleSpace k :=
      fun r => (r.1.1, rimPoint r.2) with hι
    have hrp : ContMDiff J 𝓘(ℝ, HandleSpace k) ∞
        fun r : openUnitBall (k + 1) × handleCollar (k + 1) => rimPoint r.2 := by
      have h₁ : ContMDiff J 𝓘(ℝ) ∞
          fun r : openUnitBall (k + 1) × handleCollar (k + 1) => 1 - (r.2.1.2 : ℝ) := by
        have h₂ : ContDiff ℝ ∞ fun x : ℝ => 1 - x := contDiff_const.sub contDiff_id
        exact h₂.contMDiff.comp htm
      exact h₁.smul hsph
    have hιs : ContMDiff J 𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ ι := hx.prodMk_space hrp
    obtain ⟨hs, Λ', hΛ', hev⟩ := hshapeL (ι r) (hball r.1) (hrimn r.2)
    have hcs : ContMDiffAt J I ∞ (κh ∘ ι) r := hs.comp r (hιs r)
    have ht : ∀ r : openUnitBall (k + 1) × handleCollar (k + 1), 0 < 1 - (r.2.1.2 : ℝ) := by
      intro r
      have h : (r.2.1.2 : ℝ) < 1 / 2 := r.2.2
      linarith
    have hιd : Injective (mfderiv J 𝓘(ℝ, HandleSpace k × HandleSpace k) ι r) := by
      intro u v huv
      have hxm := (hx r).mdifferentiableAt (by simp)
      have hrm := (hrp r).mdifferentiableAt (by simp)
      have key : ∀ (f : openUnitBall (k + 1) × handleCollar (k + 1) → HandleSpace k)
          (P : HandleSpace k × HandleSpace k → HandleSpace k),
          MDifferentiableAt 𝓘(ℝ, HandleSpace k × HandleSpace k) 𝓘(ℝ, HandleSpace k) P (ι r) →
          P ∘ ι = f → mfderiv J 𝓘(ℝ, HandleSpace k) f r u =
            mfderiv J 𝓘(ℝ, HandleSpace k) f r v := by
        intro f P hP e
        have h₃ := mfderiv_comp (I' := 𝓘(ℝ, HandleSpace k × HandleSpace k)) r
          (g := P) (f := ι) hP ((hιs r).mdifferentiableAt (by simp))
        rw [e] at h₃
        exact (DFunLike.congr_fun h₃ u).trans ((congrArg _ huv).trans
          (DFunLike.congr_fun h₃ v).symm)
      have hne : (ι r).2 ≠ 0 := by
        have h₁ : ‖r.2.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 r.2.1.1.2
        refine smul_ne_zero (ht r).ne' (norm_ne_zero_iff.1 ?_)
        rw [h₁]
        exact one_ne_zero
      have hn : ContDiffAt ℝ ∞ (fun q : HandleSpace k × HandleSpace k => ‖q.2‖) (ι r) :=
        contDiffAt_snd.norm ℝ hne
      have hsd : ContDiffAt ℝ ∞ (fun q : HandleSpace k × HandleSpace k => ‖q.2‖⁻¹ • q.2)
          (ι r) := (hn.inv (norm_ne_zero_iff.2 hne)).smul contDiffAt_snd
      have hnorm : ∀ y : openUnitBall (k + 1) × handleCollar (k + 1),
          ‖(ι y).2‖ = 1 - (y.2.1.2 : ℝ) := by
        intro y
        have h₁ : ‖y.2.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2.1.1.2
        change ‖(1 - (y.2.1.2 : ℝ)) • y.2.1.1.1‖ = _
        rw [norm_smul, Real.norm_of_nonneg (ht y).le, h₁, mul_one]
      have k₁ := key (Subtype.val ∘ Prod.fst) Prod.fst
        differentiableAt_fst.mdifferentiableAt rfl
      have k₂ := key (fun y => y.2.1.1.1) (fun q => ‖q.2‖⁻¹ • q.2)
        (hsd.differentiableAt (by simp)).mdifferentiableAt (by
          funext y
          change ‖(ι y).2‖⁻¹ • (ι y).2 = _
          rw [hnorm]
          change (1 - (y.2.1.2 : ℝ))⁻¹ • ((1 - (y.2.1.2 : ℝ)) • y.2.1.1.1) = _
          rw [smul_smul, inv_mul_cancel₀ (ht y).ne', one_smul])
      have k₃ : mfderiv J 𝓘(ℝ) (fun y => (y.2.1.2 : ℝ)) r u =
          mfderiv J 𝓘(ℝ) (fun y => (y.2.1.2 : ℝ)) r v := by
        have hP : ContDiffAt ℝ ∞ (fun q : HandleSpace k × HandleSpace k => 1 - ‖q.2‖)
            (ι r) := contDiffAt_const.sub hn
        have h₃ := mfderiv_comp (I' := 𝓘(ℝ, HandleSpace k × HandleSpace k)) r
          (g := fun q : HandleSpace k × HandleSpace k => 1 - ‖q.2‖) (f := ι)
          (hP.differentiableAt (by simp)).mdifferentiableAt
          ((hιs r).mdifferentiableAt (by simp))
        have e : (fun q : HandleSpace k × HandleSpace k => 1 - ‖q.2‖) ∘ ι =
            fun y => (y.2.1.2 : ℝ) := by
          funext y
          change 1 - ‖(ι y).2‖ = _
          rw [hnorm]
          ring
        rw [e] at h₃
        exact (DFunLike.congr_fun h₃ u).trans ((congrArg _ huv).trans
          (DFunLike.congr_fun h₃ v).symm)
      have hb : MDifferentiableAt (𝓡 (k + 1)) 𝓘(ℝ, HandleSpace k)
          (Subtype.val : openUnitBall (k + 1) → HandleSpace k) r.1 :=
        (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
      have d₁ := mfderiv_comp (I' := 𝓡 (k + 1)) r hb
        (mdifferentiableAt_fst : MDifferentiableAt J (𝓡 (k + 1)) Prod.fst r)
      rw [mfderiv_fst] at d₁
      have e₁ := (DFunLike.congr_fun d₁ u).symm.trans (k₁.trans (DFunLike.congr_fun d₁ v))
      have hu1 : u.1 = v.1 := by
        have ev :=
            hasMFDerivAt_opens_val
          (openUnitBall (k + 1)) r.1
        rw [ev.mfderiv] at e₁
        exact e₁
      have hpv : MDifferentiableAt J ((𝓡 k).prod (𝓡∂ 1))
          (fun r : openUnitBall (k + 1) × handleCollar (k + 1) => r.2.1) r :=
        (hp r).mdifferentiableAt (by simp)
      have hpd : mfderiv J ((𝓡 k).prod (𝓡∂ 1))
          (fun r : openUnitBall (k + 1) × handleCollar (k + 1) => r.2.1) r =
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1)))
            (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1)) := by
        have h₁ := mfderiv_comp (I' := (𝓡 k).prod (𝓡∂ 1)) r
          (g := (Subtype.val : handleCollar (k + 1) → HandleSphere (k + 1) × unitInterval))
          (f := Prod.snd)
          ((contMDiff_subtype_val (I := (𝓡 k).prod (𝓡∂ 1)) (U := handleCollar (k + 1))
            (n := ∞)).mdifferentiableAt (x := r.2) (by simp))
          (mdifferentiableAt_snd : MDifferentiableAt J ((𝓡 k).prod (𝓡∂ 1)) Prod.snd r)
        rw [mfderiv_snd, Novikov.WallSurgery.Normal.mfderiv_opens_val] at h₁
        exact h₁
      have hs1 : MDifferentiableAt (𝓡 k) 𝓘(ℝ, HandleSpace k)
          (Subtype.val : HandleSphere (k + 1) → HandleSpace k) r.2.1.1 :=
        (contMDiff_coe_sphere (n := k) (E := HandleSpace k) (m := ∞)).mdifferentiableAt
          (by simp)
      have htm1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) r.2.1.2 :=
        (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt (by simp)
      have hf1 : MDifferentiableAt J (𝓡 k)
          (fun r : openUnitBall (k + 1) × handleCollar (k + 1) => r.2.1.1) r :=
        mdifferentiableAt_fst.comp r hpv
      have hf2 : MDifferentiableAt J (𝓡∂ 1)
          (fun r : openUnitBall (k + 1) × handleCollar (k + 1) => r.2.1.2) r :=
        mdifferentiableAt_snd.comp r hpv
      have q₁ := mfderiv_comp (I' := (𝓡 k).prod (𝓡∂ 1)) r
        (mdifferentiableAt_fst : MDifferentiableAt ((𝓡 k).prod (𝓡∂ 1)) (𝓡 k) Prod.fst r.2.1)
        hpv
      have q₂ := mfderiv_comp (I' := (𝓡 k).prod (𝓡∂ 1)) r
        (mdifferentiableAt_snd : MDifferentiableAt ((𝓡 k).prod (𝓡∂ 1)) (𝓡∂ 1) Prod.snd r.2.1)
        hpv
      rw [mfderiv_fst, hpd] at q₁
      rw [mfderiv_snd, hpd] at q₂
      have s₁ := mfderiv_comp (I' := 𝓡 k) r hs1 hf1
      have s₂ := mfderiv_comp (I' := 𝓡∂ 1) r htm1 hf2
      have m₁ := (DFunLike.congr_fun s₁ u).symm.trans (k₂.trans (DFunLike.congr_fun s₁ v))
      have m₂ := (DFunLike.congr_fun s₂ u).symm.trans (k₃.trans (DFunLike.congr_fun s₂ v))
      have n₁ := injective_mvfderiv_subtypeVal_sphere r.2.1.1 m₁
      have n₂ := (dtau_bijective r.2.1.2).1 m₂
      have o₁ : u.2.1 = v.2.1 :=
        (DFunLike.congr_fun q₁ u).symm.trans (n₁.trans (DFunLike.congr_fun q₁ v))
      have o₂ : u.2.2 = v.2.2 :=
        (DFunLike.congr_fun q₂ u).symm.trans (n₂.trans (DFunLike.congr_fun q₂ v))
      exact Prod.ext hu1 (Prod.ext o₁ o₂)
    have hcd : Injective (mfderiv J I (κh ∘ ι) r) := by
      refine injective_mfderiv_of_leftInverse_on (hcs.mdifferentiableAt (by simp)) hΛ' ?_ hιd
      filter_upwards [hιs.continuous.continuousAt.eventually hev] with y hy
      exact hy
    have e : κ₀ ∘ h.rim = κh ∘ ι := funext hκr
    rw [← e] at hcs hcd
    exact contMDiffAt_and_injective_of_comp_localDiffeomorph
      (hrim.isLocalDiffeomorph r) hcs hcd
  have hall : ∀ x, ContMDiffAt I I ∞ κ₀ x ∧ Injective (mfderiv I I κ₀ x) ∧
      κ₀ x ∈ slabWindow D := by
    intro x
    have hx : x ∈ range h.old ∪ range h.disc ∪ range h.rim := h.covers ▸ mem_univ x
    rcases hx with (⟨z, rfl⟩ | ⟨d, rfl⟩) | ⟨r, rfl⟩
    · refine ⟨(hcoldo z).1, (hcoldo z).2, ?_⟩
      rw [hκo]
      change g (κold z.1) ∈ Icc (g D.p - D.d) (g D.p + D.d)
      rw [hga z.1 z.2]
      exact hlevel z.1 (hUL z.2)
    · refine ⟨(hcdisc d).1, (hcdisc d).2, ?_⟩
      rw [hκd]
      exact (shape_mem D (d.1.1, d.2.1) (hball d.1) (hball d.2).le).2.2.2
    · refine ⟨(hcrim r).1, (hcrim r).2, ?_⟩
      rw [hκr]
      exact (shape_mem D (r.1.1, rimPoint r.2) (hball r.1) (hrimn r.2)).2.2.2
  have hκs : ContMDiff I I ∞ κ₀ := fun x => (hall x).1
  have hκw : ∀ x, κ₀ x ∈ slabWindow D := fun x => (hall x).2.2
  have hcylm : ∀ (v : V) (t : unitInterval), t < 1 →
      (show (cylinder V).carrier from (v, t)) ∈ τ.tube.complement := fun v t ht =>
    τ.mem_complement v t ht
  have hbd : ∀ (β : B'.carrier) (t : unitInterval),
      (show (cylinder V).carrier from (c'.boundary₀ β, t)) ∈ τ.tube.complement := by
    intro β t
    have hn : c'.boundary₀ β ∉ range S.T.toFun := fun ⟨p, e⟩ =>
      boundary_ne_tube c'.boundary₀ β p e.symm
    rintro ⟨s, e⟩
    change τ.tube.toFun (s, SmoothCobordism.halfSpaceOrigin (k + 1 + 1)) = _ at e
    rw [τ.tube_apply] at e
    exact hn ⟨_, congrArg Prod.fst e⟩
  have hlow : ∀ v, F (κ₀ (c'.lower v)) = j v := by
    intro v
    have hm := hcylm v 0 (by norm_num)
    have e : c'.lower v = h.old ⟨(v, 0), hm⟩ := τ.lower_eq v hm
    have hD := hDold (v, 0) (hcyl _ hm)
    have h0 : L (v, 0) = -1 := hL0 v
    have hlv : g D.p + D.d * L (v, 0) = g D.p - D.d := by
      rw [h0]
      ring
    rw [e, hκo]
    change F (D.Ψ (j v, g D.p + D.d * L (v, 0))) = j v
    rw [hlv] at hD ⊢
    rw [hFlow _ (D.value_Ψ _ hD)]
    have h₂ := mem_level_low D (η := η) (hlev v) haI hap
    rw [D.Ψ_Ψ _ hD _ h₂]
    exact (congrArg (fun t => D.Ψ (j v, t)) (hlev v).symm).trans (D.Ψ_self _ h₂)
  have hup : ∀ w, F (κ₀ (c'.upper w)) = j' w := by
    intro w
    have hw : w ∈ range S.s.old ∪ range S.s.new := S.s.covers ▸ mem_univ w
    rcases hw with ⟨v, rfl⟩ | ⟨⟨x, y⟩, rfl⟩
    · have hm : (show (cylinder V).carrier from (v.1, (1 : unitInterval))) ∈
          τ.tube.complement := by
        rintro ⟨s, e⟩
        change τ.tube.toFun (s, SmoothCobordism.halfSpaceOrigin (k + 1 + 1)) = _ at e
        rw [τ.tube_apply] at e
        exact v.2 ⟨s, congrArg Prod.fst e⟩
      have e : c'.upper (S.s.old v) = h.old ⟨(v.1, 1), hm⟩ := τ.upper_old v hm
      have hD := hDold (v.1, 1) (hcyl _ hm)
      have h1 : L (v.1, 1) = 1 := hL1 v.1 v.2
      have hlv : g D.p + D.d * L (v.1, 1) = g D.p + D.d := by
        rw [h1]
        ring
      rw [e, hκo]
      change F (D.Ψ (j v.1, g D.p + D.d * L (v.1, 1))) = j' (S.s.old v)
      rw [hlv] at hD ⊢
      rw [hFhigh _ (D.value_Ψ _ hD), S.j'_old]
      exact D.Ψ_Ψ _ hD _ (S.mem_upper v)
    · have e := τ.upper_new x y
      set r : openUnitBall (k + 1) × handleCollar (k + 1) :=
        (x, ⟨(y, 0), show (0 : ℝ) < 1 / 2 by norm_num⟩) with hr0
      have hrp : rimPoint r.2 = y.1 := by
        change (1 - (0 : ℝ)) • y.1 = y.1
        rw [sub_zero, one_smul]
      have hy : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
      have hsm := shape_mem D (x.1, y.1) (hball x) hy.le
      have hl1 : shapeLevel (x.1, y.1) = 1 := by
        rw [shapeLevel_eq]
        change 1 - (1 - ‖y.1‖ ^ 2) * shapeB (x.1, y.1) ^ 2 = 1
        rw [hy]
        ring
      have hv : g (D.H (shapeMap (x.1, y.1))) = g D.p + D.d := by
        rw [hsm.2.2.1, hl1, mul_one]
      rw [e, hκr]
      change F (D.H (shapeMap (r.1.1, rimPoint r.2))) = _
      rw [hrp]
      change F (D.H (shapeMap (x.1, y.1))) = _
      rw [hFhigh _ hv, S.j'_new]
  refine ⟨F ∘ κ₀, hFs.comp_contMDiff hκs hκw,
    hFd c'.total κ₀ hκs hκw (fun x => (hall x).2.1), fun x => hFI _ (hκw x), hlow, hup,
    fun β t => ?_⟩
  have hbv : (manifoldModel (2 * k + 1)).IsBoundaryPoint (c'.boundary₀ β) := by
    change c'.boundary₀ β ∈ (manifoldModel (2 * k + 1)).boundary V
    rw [← c'.boundary₀.range_eq]
    exact mem_range_self β
  obtain ⟨γ, s₀, hjs⟩ := exists_side_of_boundary D j hj hr hbv
  have hside : ∀ t : unitInterval, ∃ s, F (κ₀ (c'.side (β, t))) = c.side (γ, s) := by
    intro t
    have hm := hbd β t
    have e : c'.side (β, t) = h.old ⟨(c'.boundary₀ β, t), hm⟩ := τ.side_eq β t hm
    have hD := hDold (c'.boundary₀ β, t) (hcyl _ hm)
    have hw : D.Ψ (j (c'.boundary₀ β), g D.p + D.d * L (c'.boundary₀ β, t)) ∈ slabWindow D := by
      have h := hκw (c'.side (β, t))
      rw [e, hκo] at h
      exact h
    rw [hjs] at hD hw
    obtain ⟨s₁, hs₁⟩ := D.Ψ_side γ s₀ _ hD
    rw [hs₁] at hw
    obtain ⟨s₂, hs₂⟩ := hFside γ s₁ hw
    refine ⟨s₂, ?_⟩
    rw [e, hκo]
    change F (D.Ψ (j (c'.boundary₀ β), g D.p + D.d * L (c'.boundary₀ β, t))) = _
    rw [hjs, hs₁, hs₂]
  obtain ⟨s, hs⟩ := hside t
  obtain ⟨s', hs'⟩ := hside 0
  exact ⟨γ, s, s', hs, hs'⟩

end Novikov.WallSurgery.Odd
