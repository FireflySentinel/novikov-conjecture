module

public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.SmoothCobordism.Slide.InverseBasic
public import Novikov.SmoothCobordism.Slide.FlowLevel
public import Novikov.SmoothCobordism.Slide.Orbit
public import Novikov.SmoothCobordism.Slide.Remove
public import Novikov.SmoothCobordism.Rearrange.Order

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering HandleHomology Whitney Inverse RelativeCobordism
  RelativeCobordism.MorseFunction RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_coreDisc_of_sphere {n : ℕ} {p : c.total} (hp : p ∈ f.criticalPoints) {v : ℝ}
    (hv0 : 0 < v) (hfp : v < f p) (S : HandleSphere n → c.total) (hSc : Continuous S)
    (hSi : Injective S) (hSv : ∀ y, f (S y) = v) (hSl : ∀ y, S y ∈ ξ.leftHandSet p)
    (hSr : ∀ y, f y = v → y ∈ ξ.leftHandSet p → y ∈ range S) (y₀ : HandleSphere n) :
    ∃ G : C(Disc n, c.total),
      (∀ y, G (sphereIncl _ y) = S y) ∧
      (∀ z, G z ∈ ξ.leftHandSet p ∧ v ≤ f (G z)) ∧ Injective G ∧
      ((∀ z ∈ f.criticalPoints, Rearrange.Link ξ z p → f z < v) →
        ∀ y ∈ ξ.leftHandSet p, v ≤ f y → y ∈ range G) := by
  classical
  have hfpI := Rearrange.mem_Ioo_of_mem_criticalPoints hp
  have hSI : ∀ y, f (S y) ∈ Ioo (0 : ℝ) 1 := fun y => by
    rw [hSv]
    exact ⟨hv0, hfp.trans hfpI.2⟩
  have hSn : ∀ y, S y ∉ f.criticalPoints := fun y h => by
    have e := eq_of_mem_leftHandSet_of_mem_criticalPoints hp h (hSl y)
    exact hfp.ne (by rw [← e, hSv])
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ^ 2 < f p - v ∧
      ∀ z ∈ f.criticalPoints, f z ≠ f p - (e / 2) ^ 2 := by
    refine Eventually.and ?_ ((ξ.finite_criticalPoints.eventually_all).2 fun z _ => ?_)
    · have h : Tendsto (fun e : ℝ => e ^ 2) (𝓝[>] 0) (𝓝 (0 ^ 2)) :=
        ((continuous_pow 2).tendsto _).mono_left nhdsWithin_le_nhds
      rw [zero_pow two_ne_zero] at h
      exact h.eventually (gt_mem_nhds (sub_pos.2 hfp))
    · have h : Tendsto (fun e : ℝ => f p - (e / 2) ^ 2) (𝓝[>] 0) (𝓝 (f p - (0 / 2) ^ 2)) :=
        ((continuous_const.sub ((continuous_id.div_const 2).pow 2)).tendsto _).mono_left
          nhdsWithin_le_nhds
      rw [zero_div, zero_pow two_ne_zero, sub_zero] at h
      rcases lt_or_ge (f z) (f p) with hz | hz
      · exact (h.eventually (lt_mem_nhds hz)).mono fun e he => he.ne
      · filter_upwards [self_mem_nhdsWithin] with e he
        have : 0 < (e / 2) ^ 2 := pow_pos (half_pos he) 2
        exact (lt_of_lt_of_le (by linarith : f p - (e / 2) ^ 2 < f p) hz).ne'
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨b, hbδ⟩ := Rearrange.exists_box (ξ := ξ) hp (show (0 : ℝ) < δ from hδ)
  set r := b.radius with hr
  have hr0 : 0 < r := b.radius_pos
  have hrp := hsub ⟨hr0, hbδ⟩
  set a := f p - (r / 2) ^ 2 with ha
  have hrv : r ^ 2 < f p - v := hrp.1
  have hreg : ∀ z ∈ f.criticalPoints, f z ≠ a := hrp.2
  have hr2 : (r / 2) ^ 2 < r ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  have hva : v < a := by linarith
  have hmem : ∀ w : b.Stable, ‖w‖ ≤ r → ((w, 0) : b.Stable × b.Unstable) ∈ b.chart.domain :=
    fun w hw => b.mem (w, 0) hw (by rw [norm_zero]; exact hr0.le)
  have hval : ∀ w : b.Stable, ‖w‖ ≤ r → f (b.point (w, 0)) = f p - ‖w‖ ^ 2 := by
    intro w hw
    rw [b.value_point (hmem w hw)]
    change f p - ‖w‖ ^ 2 + ‖(0 : b.Unstable)‖ ^ 2 = _
    rw [norm_zero, zero_pow two_ne_zero, add_zero]
  have hleft : ∀ w : b.Stable, ‖w‖ ≤ r / 2 → b.point (w, 0) ∈ ξ.leftHandSet p := by
    intro w hw
    have hwr : ‖w‖ ≤ r := hw.trans (by linarith)
    rw [b.point_of_mem (hmem w hwr)]
    refine chart_mem_leftHandSet b.chart (ε := r ^ 2 / 2) (fun z hz => ?_) ⟨(w, 0), hmem w hwr⟩
      rfl ?_
    · have hz' : ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 < r ^ 2 := by
        change ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2 < 2 * (r ^ 2 / 2) at hz
        linarith
      have h1 := sq_nonneg ‖z.1‖
      have h2 := sq_nonneg ‖z.2‖
      refine b.mem z ?_ ?_
      · exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0.le two_ne_zero).1 (by linarith)
      · exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0.le two_ne_zero).1 (by linarith)
    · change ‖w‖ ^ 2 + 2 * ‖(0 : b.Unstable)‖ ^ 2 < 2 * (r ^ 2 / 2)
      rw [norm_zero]
      have := pow_le_pow_left₀ (norm_nonneg _) hw 2
      nlinarith
  have hsph : ∀ y, ∃ w : Metric.sphere (0 : b.Stable) (r / 2), ∃ t,
      S y = flow ξ t (b.point ((w : b.Stable), 0)) := by
    intro y
    obtain ⟨w, hw, t, ht⟩ := b.exists_sphere_of_tendsto hp (hSn y)
      ((Rearrange.mem_leftHandSet_iff ξ (hSI y) hp).1 (hSl y))
    exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, t, ht⟩
  set ψ : Metric.sphere (0 : b.Stable) (r / 2) → c.total := fun w => b.point ((w : b.Stable), 0) with hψ
  have hwr : ∀ w : Metric.sphere (0 : b.Stable) (r / 2), ‖(w : b.Stable)‖ ≤ r := fun w => by
    rw [mem_sphere_zero_iff_norm.1 w.2]
    linarith
  have hψa : ∀ w, f (ψ w) = a := fun w => by
    rw [hψ, hval _ (hwr w), mem_sphere_zero_iff_norm.1 w.2]
  have hψc : Continuous ψ := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    exact ContinuousAt.comp (g := b.point)
      (f := fun w : Metric.sphere (0 : b.Stable) (r / 2) => ((w : b.Stable), (0 : b.Unstable)))
      (b.continuousAt_point (hmem _ (hwr w)))
      (continuous_subtype_val.prodMk continuous_const).continuousAt
  have hψi : Injective ψ := by
    intro w w' h
    change b.point ((w : b.Stable), 0) = b.point ((w' : b.Stable), 0) at h
    rw [b.point_of_mem (hmem _ (hwr w)), b.point_of_mem (hmem _ (hwr w'))] at h
    have e := b.chart.isSmoothOpenEmbedding.isOpenEmbedding.injective h
    exact Subtype.ext (congrArg (fun z => z.1.1) e)
  have hcs : CompactSpace (Metric.sphere (0 : b.Stable) (r / 2)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  set e := (hψc.isClosedEmbedding hψi).isEmbedding.toHomeomorph with he
  set T : HandleSphere (n) → ℝ := fun y => levelTime ξ a (S y) with hT
  have hpush : ∀ y, S y ∈ levelDomain ξ a ∧ levelPush ξ a (S y) ∈ range ψ := by
    intro y
    obtain ⟨w, t, ht⟩ := hsph y
    have h1 : flow ξ (-t) (S y) = ψ w := by
      rw [ht, flow_flow, neg_add_cancel, flow_zero]
    have h2 : f (flow ξ (-t) (S y)) = a := by rw [h1, hψa]
    refine ⟨⟨hSI y, -t, h2⟩, w, ?_⟩
    rw [levelPush, levelTime_eq hreg (hSI y) h2, h1]
  set φ : HandleSphere (n) → Metric.sphere (0 : b.Stable) (r / 2) := fun y =>
    e.symm ⟨levelPush ξ a (S y), (hpush y).2⟩ with hφ
  have hψφ : ∀ y, ψ (φ y) = flow ξ (T y) (S y) := fun y =>
    congrArg Subtype.val (e.apply_symm_apply ⟨levelPush ξ a (S y), (hpush y).2⟩)
  have hTc : Continuous T :=
    (continuousOn_levelTime hreg).comp_continuous hSc fun y => (hpush y).1
  have hφc : Continuous φ :=
    e.symm.continuous.comp (((continuousOn_levelPush hreg).comp_continuous hSc fun y =>
      (hpush y).1).subtype_mk _)
  have hT0 : ∀ y, 0 < T y := by
    intro y
    by_contra h
    have h1 := monotone_value_flow ξ (S y) (not_lt.1 h)
    have h2 : f (flow ξ (T y) (S y)) = a := by rw [← hψφ, hψa]
    simp only [flow_zero, h2, hSv] at h1
    exact absurd h1 (not_le.2 hva)
  have hdirmem : ∀ z : EuclideanSpace ℝ (Fin (n)), z ≠ 0 →
      ‖z‖⁻¹ • z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n))) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  set dir : Disc (n) → HandleSphere (n) := fun z =>
    if h : z.1 = 0 then y₀ else ⟨‖z.1‖⁻¹ • z.1, hdirmem _ h⟩ with hdir
  have hdirc : ContinuousOn dir {z | z.1 ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun z : {z : Disc (n) | z.1 ≠ 0} => (z.1.1 : EuclideanSpace ℝ _) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h2 : Continuous fun z : {z : Disc (n) | z.1 ≠ 0} =>
        (⟨‖z.1.1‖⁻¹ • z.1.1, hdirmem _ z.2⟩ : HandleSphere (n)) :=
      (((h1.norm.inv₀ fun z => norm_ne_zero_iff.2 z.2).smul h1)).subtype_mk _
    refine h2.congr fun z => ?_
    simp only [Set.domRestrict_apply, hdir]
    split_ifs with h
    · exact absurd h z.2
    · rfl
  have hzn : ∀ z : Disc (n), ‖z.1‖ ≤ 1 := fun z => mem_closedBall_zero_iff.1 z.2
  set w : Disc (n) → b.Stable := fun z => (2 * ‖z.1‖) • (φ (dir z) : b.Stable) with hw
  have hwn : ∀ z, ‖w z‖ = r * ‖z.1‖ := by
    intro z
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.1 (φ _).2]
    ring
  have hwle : ∀ z, ‖w z‖ ≤ r := fun z => by
    rw [hwn]
    exact mul_le_of_le_one_right hr0.le (hzn z)
  have hwc : Continuous w := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.1 = 0
    · have h0 : w z = 0 := norm_eq_zero.1 (by rw [hwn, hz, norm_zero, mul_zero])
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (fun z' => (hwn z').le) ?_
      have h : Continuous fun z' : Disc (n) => r * ‖z'.1‖ :=
        continuous_const.mul continuous_subtype_val.norm
      have h' := h.tendsto z
      rwa [hz, norm_zero, mul_zero] at h'
    · have ho : IsOpen {z : Disc (n) | z.1 ≠ 0} :=
        isOpen_ne_fun continuous_subtype_val continuous_const
      refine ((continuous_const.mul continuous_subtype_val.norm).continuousAt).smul
        (continuous_subtype_val.continuousAt.comp (hφc.continuousAt.comp
          (hdirc.continuousAt (ho.mem_nhds hz))))
  set inner : Disc (n) → c.total := fun z => b.point (w z, 0) with hinner
  set outer : Disc (n) → c.total := fun z =>
    flow ξ ((2 - 2 * ‖z.1‖) * T (dir z)) (S (dir z)) with houter
  have hic : Continuous inner := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    exact ContinuousAt.comp (g := b.point)
      (f := fun z : Disc (n) => (w z, (0 : b.Unstable)))
      (b.continuousAt_point (hmem _ (hwle z))) (hwc.prodMk continuous_const).continuousAt
  have hoc : ContinuousOn outer {z | (1 : ℝ) / 2 ≤ ‖z.1‖} := by
    have hd : ContinuousOn dir {z | (1 : ℝ) / 2 ≤ ‖z.1‖} := hdirc.mono fun z hz h => by
      change (1 : ℝ) / 2 ≤ ‖z.1‖ at hz
      rw [h, norm_zero] at hz
      norm_num at hz
    exact (continuous_flow ξ).comp_continuousOn
      (((continuousOn_const.sub (continuousOn_const.mul
        continuous_subtype_val.norm.continuousOn)).mul (hTc.comp_continuousOn hd)).prodMk
        (hSc.comp_continuousOn hd))
  have hmeet : ∀ z : Disc (n), ‖z.1‖ = 1 / 2 → inner z = outer z := by
    intro z hz
    have h1 : w z = (φ (dir z) : b.Stable) := by
      change (2 * ‖z.1‖) • (φ (dir z) : b.Stable) = _
      rw [hz, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    change b.point (w z, 0) = flow ξ ((2 - 2 * ‖z.1‖) * T (dir z)) (S (dir z))
    rw [h1, hz, show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num, one_mul]
    exact hψφ (dir z)
  set G : Disc (n) → c.total := fun z => if ‖z.1‖ ≤ 1 / 2 then inner z else outer z with hG
  have hGc : Continuous G := continuous_if_le continuous_subtype_val.norm continuous_const
    hic.continuousOn (hoc.mono fun z hz => hz) hmeet
  have hGi : ∀ z, ‖z.1‖ ≤ 1 / 2 → G z = inner z := fun z hz => ite_eq_left hz
  have hGo : ∀ z, 1 / 2 ≤ ‖z.1‖ → G z = outer z := by
    intro z hz
    by_cases h : ‖z.1‖ ≤ 1 / 2
    · rw [hGi z h, hmeet z (le_antisymm h hz)]
    · exact ite_eq_right h
  have hdirS : ∀ (y : HandleSphere (n)) (t : ℝ) (ht : 0 < t) (z : Disc (n)),
      z.1 = t • (y : EuclideanSpace ℝ (Fin (n))) → ‖z.1‖ = t ∧ dir z = y := by
    intro y t ht z hz
    have hn : ‖z.1‖ = t := by
      rw [hz, norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.1 y.2, mul_one]
    have h0 : z.1 ≠ 0 := norm_ne_zero_iff.1 (hn ▸ ht.ne')
    refine ⟨hn, ?_⟩
    change (if h : z.1 = 0 then y₀ else (⟨‖z.1‖⁻¹ • z.1, hdirmem _ h⟩ : HandleSphere (n))) = y
    rw [dite_eq_right h0]
    refine Subtype.ext ?_
    change ‖z.1‖⁻¹ • z.1 = (y : EuclideanSpace ℝ (Fin (n)))
    rw [hn, hz, inv_smul_smul₀ ht.ne']
  have hbdy : ∀ y, G (sphereIncl _ y) = S y := by
    intro y
    obtain ⟨hn, hd⟩ := hdirS y 1 one_pos (sphereIncl _ y) (one_smul ℝ _).symm
    rw [hGo _ (by rw [hn]; norm_num)]
    change flow ξ ((2 - 2 * ‖(sphereIncl (n) y).1‖) * T (dir (sphereIncl _ y)))
      (S (dir (sphereIncl _ y))) = S y
    rw [hn, hd, mul_one, sub_self, zero_mul, flow_zero]
  have hin : ∀ z : Disc (n), ‖z.1‖ ≤ 1 / 2 → ‖w z‖ ≤ r / 2 := fun z hz => by
    rw [hwn]
    have := mul_le_mul_of_nonneg_left hz hr0.le
    linarith
  have htime : ∀ z : Disc (n), 0 ≤ (2 - 2 * ‖z.1‖) * T (dir z) := fun z =>
    mul_nonneg (by linarith [hzn z]) (hT0 _).le
  have hGl : ∀ z, G z ∈ ξ.leftHandSet p ∧ v ≤ f (G z) := by
    intro z
    by_cases h : ‖z.1‖ ≤ 1 / 2
    · rw [hGi z h]
      refine ⟨hleft _ (hin z h), ?_⟩
      change v ≤ f (b.point (w z, 0))
      rw [hval _ (hwle z)]
      have := pow_le_pow_left₀ (norm_nonneg _) (hin z h) 2
      linarith
    · rw [hGo z (not_le.1 h).le]
      refine ⟨(flow_mem_leftHandSet_iff (ξ := ξ) (hSI _) hp _).2 (hSl _), ?_⟩
      have h1 := monotone_value_flow ξ (S (dir z)) (htime z)
      simp only [flow_zero, hSv] at h1
      exact h1
  have horbit : ∀ z : Disc (n), z.1 ≠ 0 → ∃ t, G z = flow ξ t (S (dir z)) := by
    intro z hz
    by_cases h : ‖z.1‖ ≤ 1 / 2
    · have h2 : 0 < 2 * ‖z.1‖ := mul_pos two_pos (norm_pos_iff.2 hz)
      set L := -Real.log (2 * ‖z.1‖) with hL
      have hL0 : 0 ≤ L := neg_nonneg.2 (Real.log_nonpos h2.le (by linarith))
      have heL : Real.exp (-L) = 2 * ‖z.1‖ := by rw [hL, neg_neg, Real.exp_log h2]
      obtain ⟨t, -, ht, -⟩ := b.exists_flow_eq (x := (φ (dir z) : b.Stable)) (y := 0) (S := L)
        (hwr _) hL0 (by rw [norm_zero, mul_zero]; exact hr0.le)
      refine ⟨t + T (dir z), ?_⟩
      rw [hGi z h, ← flow_flow, ← hψφ]
      change b.point (w z, 0) = flow ξ t (b.point ((φ (dir z) : b.Stable), 0))
      rw [ht, heL, smul_zero]
    · exact ⟨_, hGo z (not_le.1 h).le⟩
  have hG0 : ∀ z : Disc (n), z.1 = 0 → G z = p := by
    intro z hz
    rw [hGi z (by rw [hz, norm_zero]; norm_num)]
    change b.point (w z, 0) = p
    have h0 : w z = 0 := norm_eq_zero.1 (by rw [hwn, hz, norm_zero, mul_zero])
    rw [h0]
    exact b.point_zero
  have hGn : ∀ z : Disc (n), z.1 ≠ 0 → G z ∉ f.criticalPoints := by
    intro z hz
    obtain ⟨t, ht⟩ := horbit z hz
    rw [ht]
    exact flow_notMem_criticalPoints ξ (hSn _) t
  have hsame : ∀ (y y' : HandleSphere (n)) (t t' : ℝ), flow ξ t (S y) = flow ξ t' (S y') →
      y = y' := by
    intro y y' t t' h
    have h1 : S y' = flow ξ (-t' + t) (S y) := by
      rw [← flow_flow, h, flow_flow, neg_add_cancel, flow_zero]
    have h2 : -t' + t = 0 := by
      refine (strictMono_value_flow ξ (hSI y) (hSn y)).injective ?_
      rw [← h1, flow_zero, hSv, hSv]
    rw [h2, flow_zero] at h1
    exact (hSi h1).symm
  set height : HandleSphere (n) → ℝ → ℝ := fun y t =>
    if t ≤ 1 / 2 then f p - (r * t) ^ 2 else f (flow ξ ((2 - 2 * t) * T y) (S y)) with hheight
  have hGf : ∀ z : Disc (n), f (G z) = height (dir z) ‖z.1‖ := by
    intro z
    by_cases h : ‖z.1‖ ≤ 1 / 2
    · rw [hGi z h]
      change f (b.point (w z, 0)) = _
      rw [hval _ (hwle z), hwn]
      exact (ite_eq_left h).symm
    · rw [hGo z (not_le.1 h).le]
      exact (ite_eq_right h).symm
  have hanti : ∀ y, StrictAntiOn (height y) (Ici 0) := by
    intro y t ht t' ht' htt
    have hmono := strictMono_value_flow ξ (hSI y) (hSn y)
    have hhalf : f (flow ξ (T y) (S y)) = a := by rw [← hψφ, hψa]
    have hlow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → a ≤ f p - (r * t) ^ 2 := by
      intro t ht h
      have := pow_le_pow_left₀ (mul_nonneg hr0.le ht) (mul_le_mul_of_nonneg_left h hr0.le) 2
      have e : (r * (1 / 2)) = r / 2 := by ring
      rw [e] at this
      linarith
    have hhigh : ∀ t : ℝ, 1 / 2 < t → f (flow ξ ((2 - 2 * t) * T y) (S y)) < a := by
      intro t h
      rw [← hhalf]
      refine hmono ?_
      have := mul_lt_mul_of_pos_right (show 2 - 2 * t < 1 by linarith) (hT0 y)
      linarith
    change (if t' ≤ 1 / 2 then _ else _) < if t ≤ 1 / 2 then _ else _
    by_cases h' : t' ≤ 1 / 2
    · rw [ite_eq_left h', ite_eq_left (htt.le.trans h')]
      have := pow_lt_pow_left₀ (mul_lt_mul_of_pos_left htt hr0) (mul_nonneg hr0.le ht)
        two_ne_zero
      linarith
    rw [ite_eq_right h']
    by_cases h : t ≤ 1 / 2
    · rw [ite_eq_left h]
      exact (hhigh t' (not_le.1 h')).trans_le (hlow t ht h)
    · rw [ite_eq_right h]
      exact hmono (mul_lt_mul_of_pos_right (by linarith) (hT0 y))
  refine ⟨⟨G, hGc⟩, hbdy, hGl, ?_, ?_⟩
  · intro z z' h
    change G z = G z' at h
    by_cases hz : z.1 = 0
    · by_cases hz' : z'.1 = 0
      · exact Subtype.ext (hz.trans hz'.symm)
      · exact absurd (h ▸ (hG0 z hz ▸ hp : G z ∈ f.criticalPoints)) (hGn z' hz')
    by_cases hz' : z'.1 = 0
    · exact absurd (h.symm ▸ (hG0 z' hz' ▸ hp : G z' ∈ f.criticalPoints)) (hGn z hz)
    obtain ⟨t, ht⟩ := horbit z hz
    obtain ⟨t', ht'⟩ := horbit z' hz'
    have hd : dir z = dir z' := hsame _ _ t t' (ht.symm.trans (h.trans ht'))
    have hn : ‖z.1‖ = ‖z'.1‖ := by
      refine (hanti (dir z)).injOn (norm_nonneg _) (norm_nonneg _) ?_
      rw [← hGf, h, hGf, hd]
    have key : ∀ z : Disc (n), z.1 ≠ 0 → z.1 = ‖z.1‖ • (dir z : EuclideanSpace ℝ _) := by
      intro z hz
      have e : (dir z : EuclideanSpace ℝ (Fin (n))) = ‖z.1‖⁻¹ • z.1 := by
        change ((if h : z.1 = 0 then y₀ else
          (⟨‖z.1‖⁻¹ • z.1, hdirmem _ h⟩ : HandleSphere (n)) : HandleSphere (n)) :
            EuclideanSpace ℝ (Fin (n))) = _
        rw [dite_eq_right hz]
      rw [e, smul_inv_smul₀ (norm_ne_zero_iff.2 hz)]
    refine Subtype.ext ?_
    rw [key z hz, key z' hz', hn, hd]
  · intro hbelow y hy hvy
    rcases eq_or_ne y p with rfl | hne
    · exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, hG0 _ rfl⟩
    have hyn : y ∉ f.criticalPoints := fun h =>
      hne (eq_of_mem_leftHandSet_of_mem_criticalPoints hp h hy)
    have hyle : f y ≤ f p := apply_le_of_mem_leftHandSet' ξ hy
    have hyI : f y ∈ Ioo (0 : ℝ) 1 := ⟨hv0.trans_le hvy, hyle.trans_lt hfpI.2⟩
    have htop := (Rearrange.mem_leftHandSet_iff ξ hyI hp).1 hy
    have hylt : f y < f p := Rearrange.value_lt_of_tendsto_atTop hyI hyn htop
    have hback : ∃ t ≤ (0 : ℝ), f (flow ξ t y) ≤ v := by
      rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero ξ hyI with ⟨z, hz, ht⟩ | ht
      · have hzy : f z < f y := Rearrange.value_lt_of_tendsto_atBot hyI hyn ht
        have hzp : z ≠ p := fun h => by
          rw [h] at hzy
          exact absurd hzy (not_lt.2 hyle)
        have hzv : f z < v := hbelow z hz ⟨hz, hp, hzp, y, hyI, ht, htop⟩
        have h1 := (f.contMDiff.continuous.tendsto z).comp ht
        obtain ⟨t, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hzv)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨t, h3, le_of_lt h2⟩
      · obtain ⟨t, h2, h3⟩ := ((ht.eventually (gt_mem_nhds hv0)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨t, h3, le_of_lt h2⟩
    obtain ⟨t, ht0, htv⟩ := hback
    obtain ⟨s1, hs1, hs1v⟩ := intermediate_value_Icc ht0
      (f.contMDiff.continuous.comp (continuous_flow_time ξ y)).continuousOn
      (show v ∈ Icc (f (flow ξ t y)) (f (flow ξ 0 y)) from ⟨htv, by rw [flow_zero]; exact hvy⟩)
    change f (flow ξ s1 y) = v at hs1v
    obtain ⟨y1, hy1⟩ := hSr _ hs1v ((flow_mem_leftHandSet_iff (ξ := ξ) hyI hp _).2 hy)
    have hyS : y = flow ξ (-s1) (S y1) := by
      rw [hy1, flow_flow, neg_add_cancel, flow_zero]
    have hs10 : 0 ≤ -s1 := neg_nonneg.2 hs1.2
    by_cases hτ : -s1 ≤ T y1
    · set t := 1 - (-s1) / (2 * T y1) with htdef
      have h2T : 0 < 2 * T y1 := mul_pos two_pos (hT0 y1)
      have hq1 : (-s1) / (2 * T y1) ≤ 1 / 2 := by
        rw [div_le_iff₀ h2T]
        linarith
      have hq0 : 0 ≤ (-s1) / (2 * T y1) := div_nonneg hs10 h2T.le
      have ht2 : 1 / 2 ≤ t := by linarith
      have ht1 : t ≤ 1 := by linarith
      have htpos : 0 < t := by linarith
      have hzm : t • (y1 : EuclideanSpace ℝ (Fin (n))) ∈ closedBall
          (0 : EuclideanSpace ℝ (Fin (n))) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg htpos.le,
          mem_sphere_zero_iff_norm.1 y1.2, mul_one]
        exact ht1
      obtain ⟨hn, hd⟩ := hdirS y1 t htpos ⟨_, hzm⟩ rfl
      refine ⟨⟨_, hzm⟩, ?_⟩
      change G ⟨_, hzm⟩ = y
      rw [hGo _ (by rw [hn]; exact ht2), hyS]
      change flow ξ ((2 - 2 * ‖_‖) * T (dir ⟨_, hzm⟩)) (S (dir ⟨_, hzm⟩)) = _
      rw [hn, hd]
      congr 2
      rw [htdef]
      field_simp [(hT0 y1).ne']
      ring
    · have hya : a < f y := by
        have h1 := strictMono_value_flow ξ (hSI y1) (hSn y1) (not_le.1 hτ)
        have h2 : f (flow ξ (T y1) (S y1)) = a := by rw [← hψφ, hψa]
        simp only [h2] at h1
        rwa [← hyS] at h1
      set ρ := √(f p - f y) with hρ
      have hρ0 : 0 < ρ := Real.sqrt_pos.2 (sub_pos.2 hylt)
      have hρ2 : ρ ^ 2 = f p - f y := Real.sq_sqrt (sub_pos.2 hylt).le
      have hρr : ρ ≤ r / 2 := by
        refine (pow_le_pow_iff_left₀ hρ0.le (by positivity) two_ne_zero).1 ?_
        rw [hρ2]
        linarith
      set t := ρ / r with htdef
      have htpos : 0 < t := div_pos hρ0 hr0
      have ht2 : t ≤ 1 / 2 := by
        rw [htdef, div_le_iff₀ hr0]
        linarith
      have hzm : t • (y1 : EuclideanSpace ℝ (Fin (n))) ∈ closedBall
          (0 : EuclideanSpace ℝ (Fin (n))) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg htpos.le,
          mem_sphere_zero_iff_norm.1 y1.2, mul_one]
        linarith
      obtain ⟨hn, hd⟩ := hdirS y1 t htpos ⟨_, hzm⟩ rfl
      have hz0 : (⟨_, hzm⟩ : Disc (n)).1 ≠ 0 := by
        rw [← norm_ne_zero_iff, hn]
        exact htpos.ne'
      obtain ⟨t', ht'⟩ := horbit ⟨_, hzm⟩ hz0
      rw [hd] at ht'
      have hGy : f (G ⟨_, hzm⟩) = f y := by
        rw [hGf, hn, hd]
        change (if t ≤ 1 / 2 then f p - (r * t) ^ 2 else _) = f y
        have e : r * t = ρ := by
          rw [htdef]
          exact mul_div_cancel₀ _ hr0.ne'
        rw [ite_eq_left ht2, e, hρ2]
        ring
      refine ⟨⟨_, hzm⟩, ?_⟩
      change G ⟨_, hzm⟩ = y
      have e : t' = -s1 := by
        refine (strictMono_value_flow ξ (hSI y1) (hSn y1)).injective ?_
        rw [← ht', ← hyS, hGy]
      rw [ht', e, ← hyS]

theorem Marking.exists_coreDisc (m : Marking ξ q s α β x) (i : Fin α) :
    ∃ G : C(Disc (q + 3), c.total),
      (∀ y, G (sphereIncl _ y) = m.level.incl (m.sphere i y)) ∧
      (∀ z, G z ∈ ξ.leftHandSet (m.high i) ∧ m.value ≤ f (G z)) ∧ Injective G ∧
      ((∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high i) → f z < m.value) →
        ∀ y ∈ ξ.leftHandSet (m.high i), m.value ≤ f y → y ∈ range G) := by
  refine exists_coreDisc_of_sphere (m.range_high ▸ mem_range_self i :
      m.high i ∈ ξ.criticalOfIndex (q + 3)).1 m.value_pos (m.lt_apply_high i)
    (fun y => m.level.incl (m.sphere i y)) (m.continuous_incl_sphere i)
    (m.level.isSmoothEmbedding.isEmbedding.injective.comp
      (m.isSmoothEmbedding_sphere i).isEmbedding.injective) (fun y => ?_) (fun y => ?_)
    (fun y hy hl => ?_) m.spherePoint
  · have h : m.level.incl (m.sphere i y) ∈ f.toFun ⁻¹' {m.value} :=
      m.level.range_eq ▸ mem_range_self _
    exact h
  · exact (m.range_sphere i ▸ mem_range_self y :
      m.sphere i y ∈ m.level.incl ⁻¹' ξ.leftHandSet (m.high i))
  · obtain ⟨o, rfl⟩ : y ∈ range m.level.incl := by
      rw [m.level.range_eq]
      exact hy
    obtain ⟨y1, rfl⟩ : o ∈ range (m.sphere i) := by
      rw [m.range_sphere]
      exact hl
    exact ⟨y1, rfl⟩

end Novikov.SmoothCobordism.Slide
