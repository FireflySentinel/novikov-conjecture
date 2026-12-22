module

public import Novikov.WallSurgery.Odd.HandleData
public import Novikov.WallSurgery.Odd.HandleSqueeze
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Normal.Basic
public import Novikov.SmoothCobordism.Flow

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  HandleSphere SurgeryTube Surgery openUnitBall)
open Novikov.WallSurgery.Normal

universe u

section Tube

variable {k : ℕ} {V₀ V₁ : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B₀ : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V₀ V₁ B₀}
  {g : c.MorseFunction} {η : g.GradientLikeField} {a b : ℝ}
  {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

def tubeRadius (w : HandleSpace k) : ℝ :=
  Real.sqrt ((1 + Real.sqrt (1 + ‖tubeSqueeze w‖ ^ 2)) / 2)

def tubePoint (s : HandleSphere (k + 1)) (w : HandleSpace k) : HandleSpace k × HandleSpace k :=
  (tubeRadius w • s.1, (2 * tubeRadius w)⁻¹ • tubeSqueeze w)

theorem one_le_tubeRadius (w : HandleSpace k) : 1 ≤ tubeRadius w := by
  have h : 1 ≤ Real.sqrt (1 + ‖tubeSqueeze w‖ ^ 2) := by
    rw [Real.one_le_sqrt]
    exact le_add_of_nonneg_right (sq_nonneg _)
  unfold tubeRadius
  rw [Real.one_le_sqrt]
  linarith

theorem tubeRadius_sq (w : HandleSpace k) :
    tubeRadius w ^ 2 = (1 + Real.sqrt (1 + ‖tubeSqueeze w‖ ^ 2)) / 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_tubePoint_fst (s : HandleSphere (k + 1)) (w : HandleSpace k) :
    ‖(tubePoint s w).1‖ = tubeRadius w := by
  have h := one_le_tubeRadius w
  change ‖tubeRadius w • s.1‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.1 s.2, mul_one]

theorem norm_tubePoint_snd (s : HandleSphere (k + 1)) (w : HandleSpace k) :
    ‖(tubePoint s w).2‖ = ‖tubeSqueeze w‖ / (2 * tubeRadius w) := by
  have h := one_le_tubeRadius w
  change ‖(2 * tubeRadius w)⁻¹ • tubeSqueeze w‖ = _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), inv_mul_eq_div]

theorem tubePoint_mem (s : HandleSphere (k + 1)) (w : HandleSpace k) :
    tubePoint s w ∈ handleBox k := by
  have h1 := one_le_tubeRadius w
  have h4 := norm_tubeSqueeze_lt w
  have hsq : Real.sqrt (1 + ‖tubeSqueeze w‖ ^ 2) ≤ 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [norm_nonneg (tubeSqueeze w)]
  have hr : tubeRadius w < 4 := by
    have h := tubeRadius_sq w
    nlinarith
  refine ⟨mem_ball_zero_iff.2 (norm_tubePoint_fst s w ▸ hr), mem_ball_zero_iff.2 ?_⟩
  rw [norm_tubePoint_snd, div_lt_iff₀ (by linarith)]
  linarith

theorem level_tubePoint (s : HandleSphere (k + 1)) (w : HandleSpace k) :
    ‖(tubePoint s w).2‖ ^ 2 - ‖(tubePoint s w).1‖ ^ 2 = -1 := by
  have h1 := one_le_tubeRadius w
  rw [norm_tubePoint_fst, norm_tubePoint_snd]
  have h2 := tubeRadius_sq w
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖tubeSqueeze w‖ ^ 2 by positivity)
  have h4 : ‖tubeSqueeze w‖ ^ 2 = 4 * tubeRadius w ^ 2 * (tubeRadius w ^ 2 - 1) := by
    rw [h2]
    linear_combination -h3
  have hr : tubeRadius w ≠ 0 := by linarith
  rw [div_pow, h4]
  field_simp
  ring

theorem tubePoint_ne_zero (s : HandleSphere (k + 1)) (w : HandleSpace k) :
    tubePoint s w ≠ 0 := by
  intro h
  have h1 := one_le_tubeRadius w
  have h2 := norm_tubePoint_fst s w
  rw [h] at h2
  change ‖(0 : HandleSpace k)‖ = _ at h2
  rw [norm_zero] at h2
  linarith

theorem contMDiff_tubePoint : ContMDiff ((𝓡 k).prod (𝓡 (k + 1)))
    𝓘(ℝ, HandleSpace k × HandleSpace k) ∞
    fun z : HandleSphere (k + 1) × HandleSpace k => tubePoint z.1 z.2 := by
  have h₁ : ContDiff ℝ ∞ fun w : HandleSpace k => Real.sqrt (1 + ‖tubeSqueeze w‖ ^ 2) :=
    (contDiff_const.add (contDiff_tubeSqueeze.norm_sq ℝ)).sqrt fun w => by positivity
  have hr : ContDiff ℝ ∞ (tubeRadius (k := k)) :=
    ((contDiff_const.add h₁).div_const 2).sqrt fun w => by positivity
  have hr2 : ContDiff ℝ ∞ fun w : HandleSpace k => (2 * tubeRadius w)⁻¹ • tubeSqueeze w :=
    ((contDiff_const.mul hr).inv fun w => by
      have := one_le_tubeRadius w
      positivity).smul contDiff_tubeSqueeze
  have hs : ContMDiff ((𝓡 k).prod (𝓡 (k + 1))) 𝓘(ℝ, HandleSpace k) ∞
      fun z : HandleSphere (k + 1) × HandleSpace k => z.1.1 :=
    have : Fact (Module.finrank ℝ (HandleSpace k) = k + 1) := ⟨finrank_euclideanSpace_fin⟩
    (contMDiff_coe_sphere (n := k) (E := HandleSpace k) (m := ∞)).comp contMDiff_fst
  have h := ((hr.contMDiff.comp contMDiff_snd).smul hs).prodMk_space
    (hr2.contMDiff.comp (contMDiff_snd :
      ContMDiff ((𝓡 k).prod (𝓡 (k + 1))) (𝓡 (k + 1)) ∞ Prod.snd))
  exact h

def tubeDecode (q : HandleSpace k × HandleSpace k) : HandleSpace k × HandleSpace k :=
  (‖q.1‖⁻¹ • q.1, (2 * ‖q.1‖) • q.2)

theorem tubeDecode_tubePoint (s : HandleSphere (k + 1)) (w : HandleSpace k) :
    tubeDecode (tubePoint s w) = (s.1, tubeSqueeze w) := by
  have h1 := one_le_tubeRadius w
  unfold tubeDecode
  rw [norm_tubePoint_fst]
  refine Prod.ext ?_ ?_
  · change (tubeRadius w)⁻¹ • (tubeRadius w • s.1) = s.1
    rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  · change (2 * tubeRadius w) • ((2 * tubeRadius w)⁻¹ • tubeSqueeze w) = tubeSqueeze w
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem contDiffOn_tubeDecode :
    ContDiffOn ℝ ∞ (tubeDecode (k := k)) {q | q.1 ≠ 0} := by
  intro q hq
  have hn : ContDiffAt ℝ ∞ (fun q : HandleSpace k × HandleSpace k => ‖q.1‖) q :=
    contDiffAt_fst.norm ℝ hq
  exact (((hn.inv (norm_ne_zero_iff.2 hq)).smul contDiffAt_fst).prodMk
    ((contDiffAt_const.mul hn).smul contDiffAt_snd)).contDiffWithinAt

theorem gap (D : SlabData g η a b) : a < g D.p - D.d ∧ g D.p + D.d < b := by
  have := D.low
  have := D.high
  have := D.d_pos
  constructor <;> linarith

theorem mem_low (D : SlabData g η a b) {y : c.total} (hy : g y ∈ Icc a b) (hyp : y ≠ D.p)
    (hyR : y ∈ η.rightHandSet D.p → False) {t : ℝ} (ht : t ∈ Icc a b) (htp : t < g D.p) :
    (y, t) ∈ levelFlowDomain g η a b D.p :=
  ⟨hy, ht, hyp, fun _ => htp, fun h => (hyR h).elim⟩

theorem mem_high (D : SlabData g η a b) {y : c.total} (hy : g y ∈ Icc a b) (hyp : y ≠ D.p)
    (hyL : y ∈ η.leftHandSet D.p → False) {t : ℝ} (ht : t ∈ Icc a b) (htp : g D.p < t) :
    (y, t) ∈ levelFlowDomain g η a b D.p :=
  ⟨hy, ht, hyp, fun h => (hyL h).elim, fun _ => htp⟩

theorem low_mem_Icc (D : SlabData g η a b) : a ∈ Icc a b ∧ g D.p - D.d ∈ Icc a b := by
  have h := gap D
  have := D.d_pos
  exact ⟨left_mem_Icc.2 (by linarith), h.1.le, by linarith⟩

theorem high_mem_Icc (D : SlabData g η a b) : b ∈ Icc a b ∧ g D.p + D.d ∈ Icc a b := by
  have h := gap D
  have := D.d_pos
  exact ⟨right_mem_Icc.2 (by linarith), by linarith, h.2.le⟩

theorem mem_level_low (D : SlabData g η a b) {y : c.total} (hy : g y = a) {t : ℝ}
    (ht : t ∈ Icc a b) (htp : t < g D.p) : (y, t) ∈ levelFlowDomain g η a b D.p := by
  have h := gap D
  have := D.d_pos
  have hya : a < g D.p := by linarith
  refine mem_low D (hy.symm ▸ (low_mem_Icc D).1) (fun e => ?_) (fun hr => ?_) ht htp
  · rw [e] at hy
    exact hya.ne' hy
  · have h' := Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet' η hr
    exact hya.not_ge (hy ▸ h')

theorem mem_level_high (D : SlabData g η a b) {y : c.total} (hy : g y = b) {t : ℝ}
    (ht : t ∈ Icc a b) (htp : g D.p < t) : (y, t) ∈ levelFlowDomain g η a b D.p := by
  have h := gap D
  have := D.d_pos
  have hyb : g D.p < b := by linarith
  refine mem_high D (hy.symm ▸ (high_mem_Icc D).1) (fun e => ?_) (fun hl => ?_) ht htp
  · rw [e] at hy
    exact hyb.ne hy
  · have h' := Novikov.SmoothCobordism.Slide.apply_le_of_mem_leftHandSet' η hl
    exact hyb.not_ge (hy ▸ h')

theorem contMDiff_flow_level (D : SlabData g η a b) {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → c.total} {t : M → ℝ} {s : Set M}
    (hf : ContMDiffOn I (cobordismModel (2 * k + 1)) ∞ f s) (ht : ContMDiffOn I 𝓘(ℝ) ∞ t s)
    (h : ∀ x ∈ s, (f x, t x) ∈ levelFlowDomain g η a b D.p) :
    ContMDiffOn I (cobordismModel (2 * k + 1)) ∞ (fun x => D.Ψ (f x, t x)) s :=
  D.smooth_Ψ.comp (hf.prodMk ht) h

theorem isInteriorPoint_of_surjective {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] {f : N → V} {x : N} (hx : I.IsInteriorPoint x)
    (hf : MDifferentiableAt I (manifoldModel (2 * k + 1)) f x)
    (hs : Surjective (mfderiv I (manifoldModel (2 * k + 1)) f x)) :
    (manifoldModel (2 * k + 1)).IsInteriorPoint (f x) := by
  by_contra hb
  have hbd : (manifoldModel (2 * k + 1)).IsBoundaryPoint (f x) :=
    ((manifoldModel (2 * k + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).2 hb
  set e := extChartAt (manifoldModel (2 * k + 1)) (f x) with he
  have h0 : e (f x) 0 = 0 := by
    have h := hbd
    change e (f x) ∈ frontier (range (manifoldModel (2 * k + 1))) at h
    rw [Novikov.SmoothCobordism.MorseExistence.range_manifoldModel] at h
    have h' : e (f x) ∈ frontier {u : Fin (2 * k + 1) → ℝ | 0 ≤ u 0} := h
    exact (frontier_le_subset_eq continuous_const (continuous_apply 0) h').symm
  have hed : MDifferentiableAt (manifoldModel (2 * k + 1)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) e (f x) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ (f x))
  set m : N → ℝ := fun y => e (f y) 0 with hm
  have hmin : IsLocalMin m x := by
    refine Eventually.of_forall fun y => ?_
    change e (f x) 0 ≤ e (f y) 0
    rw [h0]
    have h : e (f y) ∈ range (manifoldModel (2 * k + 1)) := by
      rw [he, extChartAt_coe]
      exact mem_range_self _
    rw [Novikov.SmoothCobordism.MorseExistence.range_manifoldModel] at h
    exact h
  have hcomp := (hed.hasMFDerivAt.comp x hf.hasMFDerivAt)
  set L : (Fin (2 * k + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 with hL
  have hm' := L.hasMFDerivAt.comp x hcomp
  have hbij : Surjective (mfderiv (manifoldModel (2 * k + 1))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) e (f x)) := by
    have hinv := isInvertible_mfderiv_extChartAt (I := manifoldModel (2 * k + 1))
      (mem_extChartAt_source (I := manifoldModel (2 * k + 1)) (f x))
    obtain ⟨A, hA⟩ := hinv
    rw [← he] at hA
    rw [← hA]
    exact A.surjective
  have hz : mfderiv I 𝓘(ℝ) m x = 0 := by
    have hmin' : IsLocalMin (m ∘ (extChartAt I x).symm) (extChartAt I x x) := by
      refine IsMinFilter.comp_of_tendsto (l := 𝓝 x) ?_ ?_
      · rw [extChartAt_to_inv]
        exact hmin
      · exact (continuousAt_extChartAt_symm x).tendsto.trans
          (by rw [extChartAt_to_inv])
    have hmd : MDifferentiableAt I 𝓘(ℝ) m x := hm'.mdifferentiableAt
    have h := hmd.hasMFDerivAt.2
    exact hmin'.hasFDerivAt_eq_zero (h.hasFDerivAt (mem_interior_iff_mem_nhds.1 hx))
  have hone : Surjective (mfderiv I 𝓘(ℝ) m x) := by
    have e₁ : mfderiv I 𝓘(ℝ) m x = _ := hm'.mfderiv
    rw [e₁]
    intro r
    obtain ⟨v, hv⟩ := hbij (Pi.single 0 r)
    obtain ⟨w, hw⟩ := hs v
    refine ⟨w, ?_⟩
    change L (mfderiv (manifoldModel (2 * k + 1)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) e (f x)
      (mfderiv I (manifoldModel (2 * k + 1)) f x w)) = r
    rw [hw, hv]
    exact Pi.single_eq_same (M := fun _ => ℝ) 0 r
  obtain ⟨w, hw⟩ := hone (1 : ℝ)
  rw [hz] at hw
  exact zero_ne_one (α := ℝ) hw

theorem contMDiffAt_codRestrict_opens {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {x : M} (hf : ContMDiffAt I J ∞ f x) (U : TopologicalSpace.Opens N)
    (h : ∀ y, f y ∈ U) : ContMDiffAt I J ∞ (fun y => (⟨f y, h y⟩ : U)) x := by
  rw [contMDiffAt_iff] at hf ⊢
  exact ⟨hf.1.codRestrict h, hf.2⟩

structure SlabSurgery (D : SlabData g η a b) (j : V → c.total) (j' : W → c.total) where
  T : SurgeryTube V (k + 1) k
  s : Surgery T W
  coord : V → HandleSpace k × HandleSpace k
  j_T : ∀ x w, j (T.toFun (x, w)) = D.Ψ (D.H (tubePoint x w), a)
  j'_old : ∀ v : T.complement, j' (s.old v) = D.Ψ (j v.1, b)
  j'_new : ∀ x y, j' (s.new (x, y)) = D.Ψ (D.H (shapeMap (x.1, y.1)), b)
  coord_T : ∀ x w, coord (T.toFun (x, w)) = (x.1, tubeSqueeze w)
  mem_upper : ∀ v : T.complement, (j v.1, b) ∈ levelFlowDomain g η a b D.p
  contMDiffOn_coord : ContMDiffOn (manifoldModel (2 * k + 1))
    𝓘(ℝ, HandleSpace k × HandleSpace k) ∞ coord (range T.toFun)

theorem tubePoint_mem_level (D : SlabData g η a b) (x : HandleSphere (k + 1))
    (w : HandleSpace k) :
    (D.H (tubePoint x w), a) ∈ levelFlowDomain g η a b D.p ∧
      (D.H (tubePoint x w), g D.p - D.d) ∈ levelFlowDomain g η a b D.p ∧
      g (D.H (tubePoint x w)) = g D.p - D.d := by
  classical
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
  have hm := tubePoint_mem x w
  have hv : g (D.H (tubePoint x w)) = g D.p - D.d := by
    rw [D.value_H _ hm, level_tubePoint]
    ring
  have hne : D.H (tubePoint x w) ≠ D.p := by
    intro e
    rw [e] at hv
    exact hlt.ne' hv
  have hR : D.H (tubePoint x w) ∈ η.rightHandSet D.p → False := fun h => by
    have := Novikov.SmoothCobordism.Slide.le_apply_of_mem_rightHandSet' η h
    rw [hv] at this
    exact hlt.not_ge this
  have hI' : g (D.H (tubePoint x w)) ∈ Icc a b := hv.symm ▸ hlI
  exact ⟨mem_low D hI' hne hR haI hap, mem_low D hI' hne hR hlI hlt, hv⟩

end Tube

end Novikov.WallSurgery.Odd
