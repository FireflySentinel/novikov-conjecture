module

public import Novikov.WallSurgery.Odd.HandleSlabMap
public import Novikov.WallSurgery.Normal.Complete

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  HandleSphere SurgeryTube Surgery)
open Novikov.WallSurgery.Normal

universe u

theorem shapeHeight_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : E}
    (he : e ≠ 0) {Λ : E × ℝ → ℝ}
    (hs : ContDiffOn ℝ ∞ Λ {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1 ≠ 0 ∨ q.2 < 1)})
    (h0 : ∀ w, Λ (w, 0) = -1) (h1 : ∀ w, w ≠ 0 → Λ (w, 1) = 1)
    (hd : ∀ w t, t ∈ Icc (0 : ℝ) 1 → (w ≠ 0 ∨ t < 1) →
      0 < derivWithin (fun s => Λ (w, s)) (Icc 0 1) t)
    (q : E × ℝ) (hq : q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1 ≠ 0 ∨ q.2 < 1)) : Λ q ∈ Icc (-1 : ℝ) 1 := by
  have key : ∀ w : E, w ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, Λ (w, t) ∈ Icc (-1 : ℝ) 1 := by
    intro w hw t ht
    have hc : ContinuousOn (fun s => Λ (w, s)) (Icc 0 1) :=
      hs.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs' => ⟨hs', Or.inl hw⟩
    have hm : StrictMonoOn (fun s => Λ (w, s)) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc fun s hs' => ?_
      rw [interior_Icc] at hs'
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs'.1 hs'.2)]
      exact hd w s (Ioo_subset_Icc_self hs') (Or.inl hw)
    have h₀ := hm.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
    have h₁ := hm.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
    change Λ (w, 0) ≤ Λ (w, t) at h₀
    change Λ (w, t) ≤ Λ (w, 1) at h₁
    rw [h0] at h₀
    rw [h1 w hw] at h₁
    exact ⟨h₀, h₁⟩
  obtain ⟨w, t⟩ := q
  by_cases hw : w = 0
  · subst hw
    have ht : t < 1 := hq.2.resolve_left fun h => h rfl
    have hlim : Tendsto (fun r : ℝ => (r • e, t)) (𝓝[≠] 0)
        (𝓝[{q : E × ℝ | q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1 ≠ 0 ∨ q.2 < 1)}] (0, t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => ⟨hq.1, Or.inr ht⟩⟩
      have h : Continuous fun r : ℝ => (r • e, t) :=
        (continuous_id.smul continuous_const).prodMk continuous_const
      have h' := h.tendsto 0
      rw [zero_smul] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    have h := (hs.continuousOn (0, t) hq).tendsto.comp hlim
    refine isClosed_Icc.mem_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact key (r • e) (smul_ne_zero hr he) t hq.1
  · exact key w hw t hq.1

theorem injective_mfderiv_of_derivWithin {h : ℝ → ℝ} (t : unitInterval)
    (hh : DifferentiableWithinAt ℝ h (Icc 0 1) (t : ℝ))
    (hd : derivWithin h (Icc 0 1) (t : ℝ) ≠ 0) (v : TangentSpace (𝓡∂ 1) t)
    (hv : mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s : unitInterval => h s) t v = (0 : ℝ)) : v = 0 := by
  have h₁ := hh.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have h₂ : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t
      (mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t) :=
    ((contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h₃ := h₁.comp t h₂.hasMFDerivWithinAt (s := univ) fun s _ => s.2
  have h₄ := (hasMFDerivWithinAt_univ.1 h₃).mfderiv
  have h₅ := (DFunLike.congr_fun h₄ v).symm.trans hv
  change (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t v) *
    derivWithin h (Icc 0 1) (t : ℝ) = 0 at h₅
  have h₆ := (mul_eq_zero.1 h₅).resolve_right hd
  have e : (show EuclideanSpace ℝ (Fin 1) from v) = 0 :=
    (dtau_bijective t).1 (h₆.trans (map_zero (dtau t)).symm)
  exact e

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}
  {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

theorem exists_cylinderHeight {g : c.MorseFunction} {η : g.GradientLikeField} {a b : ℝ}
    (D : SlabData g η a b) (j : V → c.total) (j' : W → c.total) (S : SlabSurgery D j j') :
    ∃ L : V × unitInterval → ℝ,
      ContMDiffOn (cobordismModel (2 * k + 1)) 𝓘(ℝ) ∞ L {z | z.1 ∈ S.T.core → z.2 < 1} ∧
      (∀ v, L (v, 0) = -1) ∧ (∀ v, v ∉ S.T.core → L (v, 1) = 1) ∧
      (∀ v ∈ S.T.core, ∀ t : unitInterval, t < 1 → L (v, t) < 0) ∧
      (∀ z : V × unitInterval, (z.1 ∈ S.T.core → z.2 < 1) → L z ∈ Icc (-1 : ℝ) 1) ∧
      (∀ z : V × unitInterval, (z.1 ∈ S.T.core → z.2 < 1) →
        ∀ ζ : TangentSpace (𝓡∂ 1) z.2,
          mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s => L (z.1, s)) z.2 ζ = (0 : ℝ) → ζ = 0) ∧
      ∀ (s : HandleSphere (k + 1)) (q : HandleSpace k × HandleSpace k), q.1 ≠ 0 → ‖q.1‖ < 1 →
        ‖q.2‖ ≤ 1 → ∀ t : unitInterval, (t : ℝ) = (shapePoint q).2 →
          L (S.T.toFun (s, (shapePoint q).1), t) = shapeLevel q := by
  classical
  obtain ⟨Λ, hΛs, hΛ0, hΛ1, hΛfar, hΛd, hΛm⟩ := exists_shapeHeight (E := HandleSpace k)
  have he : (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) : HandleSpace k) ≠ 0 := by
    intro h
    have h' := congrArg norm h
    rw [PiLp.norm_single, norm_one, norm_zero] at h'
    exact one_ne_zero h'
  have hsq0 : tubeSqueeze (0 : HandleSpace k) = 0 := tubeSqueeze_of_norm_le (by simp)
  set L : V × unitInterval → ℝ := fun z =>
    if z.1 ∈ range S.T.toFun then Λ ((S.coord z.1).2, z.2) else 2 * (z.2 : ℝ) - 1 with hL
  have hin : ∀ (s : HandleSphere (k + 1)) (w : HandleSpace k) (t : unitInterval),
      L (S.T.toFun (s, w), t) = Λ (tubeSqueeze w, t) := by
    intro s w t
    have h : L (S.T.toFun (s, w), t) = Λ ((S.coord (S.T.toFun (s, w))).2, t) :=
      ite_eq_left (mem_range_self _)
    rw [h, S.coord_T]
  have hout : ∀ (v : V), v ∉ range S.T.toFun → ∀ t : unitInterval, L (v, t) = 2 * (t : ℝ) - 1 :=
    fun v hv t => ite_eq_right hv
  have hsqz : ∀ w : HandleSpace k, tubeSqueeze w = 0 → w = 0 := fun w h =>
    injective_tubeSqueeze (h.trans hsq0.symm)
  have hcore : ∀ (s : HandleSphere (k + 1)) (w : HandleSpace k) (t : unitInterval),
      (S.T.toFun (s, w) ∈ S.T.core → t < 1) → tubeSqueeze w ≠ 0 ∨ (t : ℝ) < 1 := by
    intro s w t h
    by_cases hw : tubeSqueeze w = 0
    · refine Or.inr (h ?_)
      rw [hsqz w hw]
      exact mem_range_self s
    · exact Or.inl hw
  have hncore : ∀ (s : HandleSphere (k + 1)) (w : HandleSpace k),
      S.T.toFun (s, w) ∉ S.T.core → tubeSqueeze w ≠ 0 := by
    intro s w h hw
    refine h ?_
    rw [hsqz w hw]
    exact mem_range_self s
  set K : Set V := S.T.toFun '' (univ ×ˢ closedBall (0 : HandleSpace k) 3) with hK
  have hKc : IsClosed K :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      S.T.isSmoothOpenEmbedding.isOpenEmbedding.continuous).isClosed
  have hfar : ∀ v ∉ K, ∀ t : unitInterval, L (v, t) = 2 * (t : ℝ) - 1 := by
    intro v hv t
    by_cases hr : v ∈ range S.T.toFun
    · obtain ⟨⟨s, w⟩, rfl⟩ := hr
      rw [hin]
      refine hΛfar _ _ (two_le_norm_tubeSqueeze ?_) t.2
      by_contra h
      exact hv ⟨(s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_le.1 h).le⟩, rfl⟩
    · exact hout v hr t
  have hco : ContMDiff (cobordismModel (2 * k + 1)) 𝓘(ℝ) ∞
      fun z : V × unitInterval => (z.2 : ℝ) :=
    (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp contMDiff_snd
  have hlin : ContMDiff (cobordismModel (2 * k + 1)) 𝓘(ℝ) ∞
      fun z : V × unitInterval => 2 * (z.2 : ℝ) - 1 := by
    have h : ContDiff ℝ ∞ fun x : ℝ => 2 * x - 1 :=
      (contDiff_const.mul contDiff_id).sub contDiff_const
    exact h.contMDiff.comp hco
  have hRo : IsOpen (range S.T.toFun) := S.T.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have hLs : ContMDiffOn (cobordismModel (2 * k + 1)) 𝓘(ℝ) ∞ L
      {z | z.1 ∈ S.T.core → z.2 < 1} := by
    intro z hz
    by_cases hr : z.1 ∈ range S.T.toFun
    · set O : Set (V × unitInterval) := {z | z.1 ∈ S.T.core → z.2 < 1} ∩
        Prod.fst ⁻¹' range S.T.toFun with hO
      have hpair : ContMDiffOn (cobordismModel (2 * k + 1)) 𝓘(ℝ, HandleSpace k × ℝ) ∞
          (fun z : V × unitInterval => ((S.coord z.1).2, (z.2 : ℝ))) O := by
        refine ContMDiffOn.prodMk_space ?_ hco.contMDiffOn
        have h₁ : ContMDiffOn (cobordismModel (2 * k + 1))
            𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ (fun z : V × unitInterval => S.coord z.1) O :=
          S.contMDiffOn_coord.comp contMDiff_fst.contMDiffOn fun z hz => hz.2
        have h₂ : ContMDiff 𝓘(ℝ, HandleSpace k × HandleSpace k) 𝓘(ℝ, HandleSpace k) ∞
            (Prod.snd : HandleSpace k × HandleSpace k → HandleSpace k) :=
          contDiff_snd.contMDiff
        exact h₂.comp_contMDiffOn h₁
      have hmaps : MapsTo (fun z : V × unitInterval => ((S.coord z.1).2, (z.2 : ℝ))) O
          {q | q.2 ∈ Icc (0 : ℝ) 1 ∧ (q.1 ≠ 0 ∨ q.2 < 1)} := by
        rintro ⟨v, t⟩ ⟨h₁, ⟨⟨s, w⟩, rfl⟩⟩
        refine ⟨t.2, ?_⟩
        change (S.coord (S.T.toFun (s, w))).2 ≠ 0 ∨ (t : ℝ) < 1
        rw [S.coord_T]
        exact hcore s w t h₁
      have h : ContMDiffOn (cobordismModel (2 * k + 1)) 𝓘(ℝ) ∞ L O := by
        refine ((ContDiffOn.contMDiffOn hΛs).comp hpair hmaps).congr fun z hz => ?_
        exact ite_eq_left hz.2
      refine (h z ⟨hz, hr⟩).mono_of_mem_nhdsWithin ?_
      exact inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((hRo.preimage continuous_fst).mem_nhds hr))
    · have hzK : z.1 ∉ K := fun ⟨x, _, hx⟩ => hr ⟨x, hx⟩
      refine (hlin.contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(hKc.isOpen_compl.preimage continuous_fst).mem_nhds hzK] with y hy
      exact hfar y.1 hy y.2
  have hneg : ∀ v ∈ S.T.core, ∀ t : unitInterval, t < 1 → L (v, t) < 0 := by
    rintro v ⟨s, rfl⟩ t ht
    have ht1 : (t : ℝ) < 1 := ht
    have ht0 := t.2.1
    set r := min (1 / 2) (1 - (t : ℝ)) with hr
    have hr0 : 0 < r := lt_min (by norm_num) (sub_pos.2 ht1)
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set x : HandleSpace k := r • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ) with hx
    have hxn : ‖x‖ = r := by
      rw [hx, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hr0.le]
    have hx0 : x ≠ 0 := norm_pos_iff.1 (hxn.symm ▸ hr0)
    set q : HandleSpace k × HandleSpace k := (x, 0) with hq
    have h1 : (shapePoint q).1 = 0 := by
      change _ • (0 : HandleSpace k) = 0
      exact smul_zero _
    have h2 : (shapePoint q).2 = 1 - r / (2 * (1 + r)) := by
      change 1 - ‖x‖ * (1 - ‖(0 : HandleSpace k)‖ ^ 2) / (1 + ‖(0 : HandleSpace k)‖ ^ 2) /
        (2 * (1 + ‖x‖ * (1 - ‖(0 : HandleSpace k)‖ ^ 2) / (1 + ‖(0 : HandleSpace k)‖ ^ 2))) = _
      rw [norm_zero, hxn]
      norm_num
    have hfr : r / (2 * (1 + r)) < 1 - (t : ℝ) := by
      have h₁ : r / (2 * (1 + r)) < r := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      exact h₁.trans_le (min_le_right _ _)
    have hfr0 : 0 < r / (2 * (1 + r)) := by positivity
    set t' : unitInterval := ⟨1 - r / (2 * (1 + r)), by linarith, by linarith⟩ with ht'
    have hm := hΛm q hx0 (hxn.symm ▸ hr1) (by simp [hq])
    have hlv : shapeLevel q < 0 := by
      rw [shapeLevel_eq]
      have hB : 1 < shapeB q ^ 2 := by
        rw [shapeB_sq]
        have h : 1 < Real.sqrt (1 + 4 * ‖q.1‖ ^ 2 / (1 + ‖q.2‖ ^ 2) ^ 2) := by
          rw [Real.lt_sqrt zero_le_one, one_pow, lt_add_iff_pos_right]
          have : 0 < ‖q.1‖ := by
            change 0 < ‖x‖
            rw [hxn]
            exact hr0
          positivity
        linarith
      change 1 - (1 - ‖(0 : HandleSpace k)‖ ^ 2) * shapeB q ^ 2 < 0
      rw [norm_zero]
      linarith
    have hm' : Λ (0, (t' : ℝ)) = shapeLevel q := by
      rw [← hm]
      exact congrArg Λ (Prod.ext h1.symm h2.symm)
    have hmono : StrictMonoOn (fun y => Λ (0, y)) (Icc 0 (t' : ℝ)) := by
      have ht'1 : (t' : ℝ) < 1 := by
        change 1 - r / (2 * (1 + r)) < 1
        linarith
      have hc : ContinuousOn (fun y => Λ ((0 : HandleSpace k), y)) (Icc 0 (t' : ℝ)) :=
        hΛs.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy => ⟨⟨hy.1, hy.2.trans ht'1.le⟩, Or.inr (hy.2.trans_lt ht'1)⟩
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 _) hc fun y hy => ?_
      rw [interior_Icc] at hy
      have hy1 : y < 1 := hy.2.trans ht'1
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy1)]
      exact hΛd 0 y ⟨hy.1.le, hy1.le⟩ (Or.inr hy1)
    have htt : (t : ℝ) ≤ t' := by
      change (t : ℝ) ≤ 1 - r / (2 * (1 + r))
      linarith
    have h := hmono.monotoneOn ⟨ht0, htt⟩ (right_mem_Icc.2 (ht0.trans htt)) htt
    change Λ (0, (t : ℝ)) ≤ Λ (0, (t' : ℝ)) at h
    rw [hin, hsq0]
    exact lt_of_le_of_lt h (hm'.symm ▸ hlv)
  refine ⟨L, hLs, fun v => ?_, fun v hv => ?_, hneg, fun z hz => ?_, fun z hz ζ hζ => ?_,
    fun s q hq0 hq1 hq2 t ht => ?_⟩
  · by_cases hr : v ∈ range S.T.toFun
    · obtain ⟨⟨s, w⟩, rfl⟩ := hr
      rw [hin]
      exact hΛ0 _
    · rw [hout v hr]
      norm_num
  · by_cases hr : v ∈ range S.T.toFun
    · obtain ⟨⟨s, w⟩, rfl⟩ := hr
      rw [hin]
      exact hΛ1 _ (hncore s w hv)
    · rw [hout v hr]
      norm_num
  · obtain ⟨v, t⟩ := z
    by_cases hr : v ∈ range S.T.toFun
    · obtain ⟨⟨s, w⟩, rfl⟩ := hr
      rw [hin]
      exact shapeHeight_bounds he hΛs hΛ0 hΛ1 hΛd (tubeSqueeze w, (t : ℝ)) ⟨t.2, hcore s w t hz⟩
    · rw [hout v hr]
      have := t.2.1
      have := t.2.2
      constructor <;> linarith
  · obtain ⟨v, t⟩ := z
    by_cases hr : v ∈ range S.T.toFun
    · obtain ⟨⟨s, w⟩, rfl⟩ := hr
      have e : (fun s' => L (S.T.toFun (s, w), s')) =
          fun s' : unitInterval => Λ (tubeSqueeze w, (s' : ℝ)) := funext fun s' => hin s w s'
      change mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s' => L (S.T.toFun (s, w), s')) t ζ = (0 : ℝ) at hζ
      rw [e] at hζ
      have hc := hcore s w t hz
      have hpos := hΛd (tubeSqueeze w) t t.2 hc
      refine injective_mfderiv_of_derivWithin (h := fun x => Λ (tubeSqueeze w, x)) t ?_ hpos.ne' ζ
          hζ
      exact differentiableWithinAt_of_derivWithin_ne_zero hpos.ne'
    · have e : (fun s' => L (v, s')) = fun s' : unitInterval => 2 * (s' : ℝ) - 1 :=
        funext fun s' => hout v hr s'
      change mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s' => L (v, s')) t ζ = (0 : ℝ) at hζ
      rw [e] at hζ
      have d : HasDerivAt (fun x : ℝ => 2 * x - 1) (2 * 1) (t : ℝ) :=
        ((hasDerivAt_id' (t : ℝ)).const_mul 2).sub_const 1
      have hdw := d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one (t : ℝ) t.2)
      exact injective_mfderiv_of_derivWithin (h := fun x => 2 * x - 1) t
        d.differentiableAt.differentiableWithinAt (by rw [hdw]; norm_num) ζ hζ
  · have hr : ‖(shapePoint q).1‖ ≤ 1 := by
      change ‖(2 * ‖q.1‖ / (1 + ‖q.2‖ ^ 2)) • q.2‖ ≤ 1
      have hD : (0 : ℝ) < 1 + ‖q.2‖ ^ 2 := by positivity
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hD]
      have h₁ : 2 * ‖q.1‖ * ‖q.2‖ ≤ 2 * 1 * ‖q.2‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      nlinarith [sq_nonneg (‖q.2‖ - 1)]
    rw [hin, tubeSqueeze_of_norm_le hr, ht]
    exact hΛm q hq0 hq1 hq2

end Novikov.WallSurgery.Odd
