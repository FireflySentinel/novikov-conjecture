module

public import Novikov.SmoothStructure.Handle.Inverse
public import Novikov.HomotopySphere.Collar
public import Novikov.HomotopySphere.ProductModel
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace Novikov.Collaring

open Novikov.HomotopySphere

abbrev Time := EuclideanHalfSpace 1

def time (v : Time) : ℝ := v.1 0

def atTime (r : ℝ) : Time := halfLine (max r 0) (le_max_right _ _)

theorem time_nonneg (v : Time) : 0 ≤ time v := v.2

theorem time_atTime (r : ℝ) : time (atTime r) = max r 0 := by
  change timeCoordinate (max r 0) 0 = max r 0
  rfl

theorem time_atTime_of_nonneg {r : ℝ} (h : 0 ≤ r) : time (atTime r) = r := by
  rw [time_atTime, max_eq_left h]

theorem atTime_time (v : Time) : atTime (time v) = v := by
  unfold atTime time
  have h : max (v.1 0) 0 = v.1 0 := max_eq_left v.2
  simp only [h]
  exact halfLine_coordinate v

theorem contMDiff_time : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ time := contMDiff_halfLineCoordinate

theorem continuous_time : Continuous time := contMDiff_time.continuous

theorem contMDiffOn_atTime : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ atTime (Ici 0) := by
  refine contMDiff_halfLine (F := atTime) ?_
  refine contMDiff_timeCoordinate.contMDiffOn.congr fun r hr => ?_
  change timeCoordinate (max r 0) = timeCoordinate r
  rw [max_eq_left hr]

theorem continuous_atTime : Continuous atTime := by
  refine Continuous.subtype_mk ?_ _
  exact contMDiff_timeCoordinate.continuous.comp (continuous_id.max continuous_const)

theorem injective_mfderiv_time (v : Time) : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time v) := by
  have c2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) time v (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time v) :=
    (contMDiff_time.mdifferentiableAt (by simp)).hasMFDerivAt
  have c1 := ((contMDiffOn_atTime (time v) (time_nonneg v)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt
  have c3 := hasMFDerivWithinAt_univ.1
    (c1.comp v c2.hasMFDerivWithinAt (s := univ) (fun w _ => time_nonneg w))
  rw [show atTime ∘ time = id from funext atTime_time] at c3
  have c4 := c3.mfderiv
  rw [mfderiv_id] at c4
  intro a b hab
  have ha := DFunLike.congr_fun c4 a
  have hb := DFunLike.congr_fun c4 b
  change a = mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) atTime (Ici 0) (time v)
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time v a) at ha
  change b = mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) atTime (Ici 0) (time v)
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time v b) at hb
  rw [ha, hb, hab]

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace p) M]
  [IsManifold (manifoldModel p) ∞ M]

abbrev collarModel (p : ℕ) := (manifoldModel p).prod (𝓡∂ 1)

theorem surjective_of_injective_endomorphism {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (h : Injective A) : Surjective A :=
  LinearMap.surjective_of_injective (f := (A : E →ₗ[ℝ] E)) h

def timeDeriv (F : M × Time → ℝ) (z : M × Time) : ℝ :=
  derivWithin (fun r => F (z.1, atTime r)) (Ici 0) (time z.2)

omit [IsManifold (manifoldModel p) ∞ M] in
theorem contDiffOn_curve {F : M × Time → ℝ} (hF : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ F) (x : M) :
    ContDiffOn ℝ ∞ (fun r => F (x, atTime r)) (Ici 0) := by
  refine contMDiffOn_iff_contDiffOn.1 (hF.comp_contMDiffOn ?_)
  exact contMDiffOn_const.prodMk contMDiffOn_atTime

omit [IsManifold (manifoldModel p) ∞ M] in
theorem hasDerivWithinAt_curve {F : M × Time → ℝ} (hF : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ F)
    (x : M) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivWithinAt (fun r => F (x, atTime r)) (timeDeriv F (x, atTime r)) (Ici 0) r := by
  have h := ((contDiffOn_curve hF x r hr).differentiableWithinAt (by simp)).hasDerivWithinAt
  unfold timeDeriv
  rwa [time_atTime_of_nonneg hr]

theorem continuous_timeDeriv {F : M × Time → ℝ} (hF : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ F) :
    Continuous (timeDeriv F) := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  set e := extChartAt (manifoldModel p) z₀.1 with he
  set S := e.target ×ˢ Ici (0 : ℝ) with hS
  set G : (Fin p → ℝ) × ℝ → ℝ := fun w => F (e.symm w.1, atTime w.2) with hG
  have hSu : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_extChartAt_target z₀.1).prod (uniqueDiffOn_Ici 0)
  have hGs : ContDiffOn ℝ ∞ G S := by
    have h : ContMDiffOn (𝓘(ℝ, Fin p → ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G S := by
      refine hF.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
      · exact (contMDiffOn_extChartAt_symm z₀.1).comp contMDiffOn_fst fun w hw => hw.1
      · exact contMDiffOn_atTime.comp contMDiffOn_snd fun w hw => hw.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.1 h
  have key : ∀ z : M × Time, z.1 ∈ e.source →
      timeDeriv F z = fderivWithin ℝ G S (e z.1, time z.2) (0, 1) := by
    intro z hz
    have hw : (e z.1, time z.2) ∈ S := ⟨e.map_source hz, time_nonneg _⟩
    have h1 : HasDerivWithinAt (fun r : ℝ => ((e z.1 : Fin p → ℝ), r)) (0, 1) (Ici 0) (time z.2) :=
      (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
    have h2 := ((hGs _ hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h3 := h2.comp_hasDerivWithinAt (time z.2) h1 fun r hr => ⟨e.map_source hz, hr⟩
    have h4 : (G ∘ fun r : ℝ => ((e z.1 : Fin p → ℝ), r)) = fun r => F (z.1, atTime r) := by
      funext r
      simp only [hG, comp_apply, e.left_inv hz]
    rw [h4] at h3
    exact h3.derivWithin (uniqueDiffOn_Ici 0 _ (time_nonneg _))
  have hd : ContinuousOn (fun w => fderivWithin ℝ G S w (0, 1)) S :=
    (hGs.continuousOn_fderivWithin hSu (by simp)).clm_apply continuousOn_const
  have hsrc : (Prod.fst ⁻¹' e.source : Set (M × Time)) ∈ 𝓝 z₀ :=
    continuous_fst.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds z₀.1)
  have hc : ContinuousOn (fun z : M × Time => (e z.1, time z.2)) (Prod.fst ⁻¹' e.source) :=
    ((continuousOn_extChartAt z₀.1).comp continuousOn_fst fun z hz => hz).prodMk
      (continuous_time.comp continuous_snd).continuousOn
  have := hd.comp hc fun z hz => ⟨e.map_source hz, time_nonneg _⟩
  exact (this.congr fun z hz => key z hz).continuousAt hsrc

structure FibreChange (p : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace p) M] where
  toFun : M × Time → ℝ
  smooth : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ toFun
  zero : ∀ x, toFun (x, atTime 0) = 0
  pos : ∀ z, 0 < timeDeriv toFun z
  bound : M → ℝ
  continuous_bound : Continuous bound
  eq_time : ∀ z : M × Time, bound z.1 ≤ time z.2 → toFun z = time z.2

namespace FibreChange

variable (Y : FibreChange p M)

omit [IsManifold (manifoldModel p) ∞ M] in
theorem strictMonoOn (x : M) : StrictMonoOn (fun r => Y.toFun (x, atTime r)) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (contDiffOn_curve Y.smooth x).continuousOn (f' := fun r => timeDeriv Y.toFun (x, atTime r))
    (fun r hr => ?_) fun r hr => Y.pos _
  exact (hasDerivWithinAt_curve Y.smooth x (interior_subset hr)).mono interior_subset

omit [IsManifold (manifoldModel p) ∞ M] in
theorem nonneg (z : M × Time) : 0 ≤ Y.toFun z := by
  have h := (Y.strictMonoOn z.1).monotoneOn self_mem_Ici (time_nonneg z.2) (time_nonneg z.2)
  simpa only [atTime_time, Y.zero] using h

omit [IsManifold (manifoldModel p) ∞ M] in
theorem lt_iff {x : M} {v w : Time} : Y.toFun (x, v) < Y.toFun (x, w) ↔ time v < time w := by
  have h := (Y.strictMonoOn x).lt_iff_lt (time_nonneg v) (time_nonneg w)
  simpa only [atTime_time] using h

omit [IsManifold (manifoldModel p) ∞ M] in
theorem exists_eq (x : M) {s : ℝ} (hs : 0 ≤ s) : ∃ v, Y.toFun (x, v) = s := by
  set b := max (max (Y.bound x) s) 0 with hb
  have hb0 : (0 : ℝ) ≤ b := le_max_right _ _
  have hYb : Y.toFun (x, atTime b) = b := by
    rw [Y.eq_time (x, atTime b)]
    · exact time_atTime_of_nonneg hb0
    · rw [time_atTime_of_nonneg hb0]
      exact (le_max_left _ _).trans (le_max_left _ _)
  have h := intermediate_value_Icc hb0
    ((contDiffOn_curve Y.smooth x).continuousOn.mono Icc_subset_Ici_self)
  have hm : s ∈ Icc (Y.toFun (x, atTime 0)) (Y.toFun (x, atTime b)) := by
    rw [Y.zero, hYb]
    exact ⟨hs, (le_max_right _ _).trans (le_max_left _ _)⟩
  obtain ⟨r, _, hr⟩ := h hm
  exact ⟨atTime r, hr⟩

def apply (z : M × Time) : M × Time := (z.1, atTime (Y.toFun z))

def inverse (z : M × Time) : M × Time :=
  (z.1, (Y.exists_eq z.1 (time_nonneg z.2)).choose)

omit [IsManifold (manifoldModel p) ∞ M] in
theorem toFun_inverse (z : M × Time) : Y.toFun (Y.inverse z) = time z.2 :=
  (Y.exists_eq z.1 (time_nonneg z.2)).choose_spec

omit [IsManifold (manifoldModel p) ∞ M] in
theorem apply_inverse (z : M × Time) : Y.apply (Y.inverse z) = z := by
  refine Prod.ext rfl ?_
  change atTime (Y.toFun (Y.inverse z)) = z.2
  rw [Y.toFun_inverse, atTime_time]

omit [IsManifold (manifoldModel p) ∞ M] in
theorem injective_apply : Injective Y.apply := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := (Prod.ext_iff.1 h).1
  have h2 : atTime (Y.toFun (x, v)) = atTime (Y.toFun (x, w)) := (Prod.ext_iff.1 h).2
  have h3 : Y.toFun (x, v) = Y.toFun (x, w) := by
    have := congrArg time h2
    rwa [time_atTime_of_nonneg (Y.nonneg _), time_atTime_of_nonneg (Y.nonneg _)] at this
  have h4 : time v = time w :=
    (Y.strictMonoOn x).injOn (time_nonneg v) (time_nonneg w)
      (by simpa only [atTime_time] using h3)
  rw [← atTime_time v, ← atTime_time w, h4]

omit [IsManifold (manifoldModel p) ∞ M] in
theorem inverse_apply (z : M × Time) : Y.inverse (Y.apply z) = z :=
  Y.injective_apply (Y.apply_inverse _)

omit [IsManifold (manifoldModel p) ∞ M] in
theorem contMDiff_apply : ContMDiff (collarModel p) (collarModel p) ∞ Y.apply := by
  refine contMDiff_fst.prodMk (contMDiffOn_univ.1 (contMDiffOn_atTime.comp Y.smooth.contMDiffOn
    fun z _ => Y.nonneg z))

omit [IsManifold (manifoldModel p) ∞ M] in
theorem continuous_inverse : Continuous Y.inverse := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  refine continuousAt_fst.prodMk ?_
  set v₀ := (Y.inverse z₀).2 with hv₀
  have key : Tendsto (fun z => time (Y.inverse z).2) (𝓝 z₀) (𝓝 (time v₀)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rcases lt_or_ge a 0 with h | h
      · exact Eventually.of_forall fun z => h.trans_le (time_nonneg _)
      have h1 : Y.toFun (z₀.1, atTime a) < time z₀.2 := by
        have h2 : Y.toFun (z₀.1, atTime a) < Y.toFun (z₀.1, v₀) :=
          Y.lt_iff.2 (by rwa [time_atTime_of_nonneg h])
        rwa [show Y.toFun (z₀.1, v₀) = time z₀.2 from Y.toFun_inverse z₀] at h2
      have c : ContinuousAt (fun z : M × Time => time z.2 - Y.toFun (z.1, atTime a)) z₀ :=
        ((continuous_time.comp continuous_snd).sub
          (Y.smooth.continuous.comp (continuous_fst.prodMk continuous_const))).continuousAt
      filter_upwards [c.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.2 h1))] with z hz
      have h3 : Y.toFun (z.1, atTime a) < Y.toFun (z.1, (Y.inverse z).2) := by
        rw [show Y.toFun (z.1, (Y.inverse z).2) = time z.2 from Y.toFun_inverse z]
        exact sub_pos.1 hz
      have h4 := Y.lt_iff.1 h3
      rwa [time_atTime_of_nonneg h] at h4
    · have h : 0 ≤ b := (time_nonneg v₀).trans hb.le
      have h1 : time z₀.2 < Y.toFun (z₀.1, atTime b) := by
        have h2 : Y.toFun (z₀.1, v₀) < Y.toFun (z₀.1, atTime b) :=
          Y.lt_iff.2 (by rwa [time_atTime_of_nonneg h])
        rwa [show Y.toFun (z₀.1, v₀) = time z₀.2 from Y.toFun_inverse z₀] at h2
      have c : ContinuousAt (fun z : M × Time => Y.toFun (z.1, atTime b) - time z.2) z₀ :=
        ((Y.smooth.continuous.comp (continuous_fst.prodMk continuous_const)).sub
          (continuous_time.comp continuous_snd)).continuousAt
      filter_upwards [c.preimage_mem_nhds (Ioi_mem_nhds (sub_pos.2 h1))] with z hz
      have h3 : Y.toFun (z.1, (Y.inverse z).2) < Y.toFun (z.1, atTime b) := by
        rw [show Y.toFun (z.1, (Y.inverse z).2) = time z.2 from Y.toFun_inverse z]
        exact sub_pos.1 hz
      have h4 := Y.lt_iff.1 h3
      rwa [time_atTime_of_nonneg h] at h4
  have := (continuous_atTime.tendsto (time v₀)).comp key
  simp only [comp_def, atTime_time] at this
  exact this

omit [IsManifold (manifoldModel p) ∞ M] in
theorem injective_mfderiv_apply (z : M × Time) :
    Injective (mfderiv (collarModel p) (collarModel p) Y.apply z) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have hY : MDifferentiableAt (collarModel p) 𝓘(ℝ, ℝ) Y.toFun z :=
    Y.smooth.mdifferentiableAt (by simp)
  have happ : MDifferentiableAt (collarModel p) (collarModel p) Y.apply z :=
    Y.contMDiff_apply.mdifferentiableAt (by simp)
  have h1 : a.1 = 0 := by
    have e : (Prod.fst ∘ Y.apply : M × Time → M) = Prod.fst := rfl
    have c := mfderiv_comp z (mdifferentiableAt_fst (I := manifoldModel p) (I' := 𝓡∂ 1)) happ
    rw [e] at c
    have k := DFunLike.congr_fun c a
    rw [mfderiv_fst] at k
    change a.1 = (mfderiv (collarModel p) (manifoldModel p) Prod.fst (Y.apply z))
      ((mfderiv (collarModel p) (collarModel p) Y.apply z) a) at k
    rw [ha, map_zero] at k
    exact k
  have h2 : mfderiv (collarModel p) 𝓘(ℝ, ℝ) Y.toFun z a = 0 := by
    have e : (time ∘ Prod.snd ∘ Y.apply : M × Time → ℝ) = Y.toFun :=
      funext fun w => time_atTime_of_nonneg (Y.nonneg w)
    have m : MDifferentiableAt (collarModel p) 𝓘(ℝ, ℝ) (time ∘ Prod.snd : M × Time → ℝ)
        (Y.apply z) :=
      (contMDiff_time.comp contMDiff_snd).mdifferentiableAt (by simp)
    have c := mfderiv_comp z m happ
    rw [show (time ∘ Prod.snd : M × Time → ℝ) ∘ Y.apply = Y.toFun from e] at c
    rw [c]
    change (mfderiv (collarModel p) 𝓘(ℝ, ℝ) (time ∘ Prod.snd) (Y.apply z))
      ((mfderiv (collarModel p) (collarModel p) Y.apply z) a) = 0
    rw [ha, map_zero]
  have h3 : mfderiv (collarModel p) 𝓘(ℝ, ℝ) Y.toFun z a
      = (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time z.2 a.2) • (show TangentSpace 𝓘(ℝ, ℝ) (Y.toFun z) from
          timeDeriv Y.toFun z) := by
    have split := mfderiv_prod_eq_add_apply (v := a) hY
    have e : (fun w : Time => Y.toFun (z.1, w)) = (fun r => Y.toFun (z.1, atTime r)) ∘ time :=
      funext fun w => by simp only [comp_apply, atTime_time]
    have c1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => Y.toFun (z.1, atTime r)) (Ici 0)
        (time z.2) (ContinuousLinearMap.toSpanSingleton ℝ (timeDeriv Y.toFun z)) := by
      have := hasDerivWithinAt_curve Y.smooth z.1 (time_nonneg z.2)
      rw [atTime_time] at this
      exact this.hasFDerivWithinAt.hasMFDerivWithinAt
    have c2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) time z.2 (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time z.2) :=
      (contMDiff_time.mdifferentiableAt (by simp)).hasMFDerivAt
    have c3 := hasMFDerivWithinAt_univ.1
      (c1.comp z.2 c2.hasMFDerivWithinAt (s := univ) (fun w _ => time_nonneg w))
    rw [← e] at c3
    have c4 := c3.mfderiv
    rw [split, h1]
    erw [map_zero, zero_add, c4]
    rfl
  have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time z.2 a.2 = 0 := by
    rw [h3] at h2
    exact (smul_eq_zero.1 h2).resolve_right (Y.pos z).ne'
  have h5 : a.2 = 0 := by
    have := injective_mfderiv_time z.2
    exact this (h4.trans (map_zero _).symm)
  exact Prod.ext h1 h5

theorem contMDiff_inverse : ContMDiff (collarModel p) (collarModel p) ∞ Y.inverse := by
  have hinj : ∀ z, Injective (mfderiv (collarModel p) (collarModel p) Y.apply z) :=
    Y.injective_mfderiv_apply
  have hsur : ∀ z, Surjective (mfderiv (collarModel p) (collarModel p) Y.apply z) := fun z =>
    surjective_of_injective_endomorphism (E := (Fin p → ℝ) × EuclideanSpace ℝ (Fin 1))
      (mfderiv (collarModel p) (collarModel p) Y.apply z) (hinj z)
  refine contMDiffOn_univ.1 (contMDiffOn_of_rightInverse isOpen_univ isOpen_univ
    Y.contMDiff_apply.contMDiffOn Y.continuous_inverse.continuousOn (mapsTo_univ _ _)
    (fun z _ => Y.apply_inverse z) (fun z _ => hinj _) fun z _ => hsur _)

def symm : FibreChange p M where
  toFun z := time (Y.inverse z).2
  smooth := contMDiff_time.comp (contMDiff_snd.comp Y.contMDiff_inverse)
  zero x := by
    have h : Y.inverse (x, atTime 0) = (x, atTime 0) := by
      conv_rhs => rw [← Y.inverse_apply (x, atTime 0)]
      refine congrArg _ (Prod.ext rfl ?_)
      change atTime 0 = atTime (Y.toFun (x, atTime 0))
      rw [Y.zero]
    rw [h]
    exact time_atTime_of_nonneg le_rfl
  pos z := by
    set F : M × Time → ℝ := fun w => time (Y.inverse w).2 with hF
    have hFs : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ F :=
      contMDiff_time.comp (contMDiff_snd.comp Y.contMDiff_inverse)
    have h1 := hasDerivWithinAt_curve hFs z.1 (time_nonneg z.2)
    rw [atTime_time] at h1
    have h2 := hasDerivWithinAt_curve Y.smooth z.1 (time_nonneg (Y.inverse z).2)
    rw [atTime_time] at h2
    have e0 : F (z.1, atTime (time z.2)) = time (Y.inverse z).2 := by rw [atTime_time]
    have h2' : HasDerivWithinAt (fun r => Y.toFun (z.1, atTime r))
        (timeDeriv Y.toFun (z.1, (Y.inverse z).2)) (Ici 0) (F (z.1, atTime (time z.2))) := by
      rw [e0]
      exact h2
    have h3 := h2'.comp (time z.2) h1 fun r _ => time_nonneg _
    have h4 : HasDerivWithinAt (fun r => r) (timeDeriv Y.toFun (z.1, (Y.inverse z).2)
        * timeDeriv F z) (Ici 0) (time z.2) := by
      refine h3.congr (fun r hr => ?_) ?_
      · have := Y.toFun_inverse (z.1, atTime r)
        rw [time_atTime_of_nonneg hr] at this
        change r = Y.toFun (z.1, atTime (time (Y.inverse (z.1, atTime r)).2))
        rw [atTime_time]
        exact this.symm
      · have := Y.toFun_inverse z
        change time z.2 = Y.toFun (z.1, atTime (time (Y.inverse (z.1, atTime (time z.2))).2))
        rw [atTime_time, atTime_time]
        exact this.symm
    have h5 := (uniqueDiffOn_Ici (0 : ℝ) _ (time_nonneg z.2)).eq_deriv _ h4
      (hasDerivWithinAt_id _ _)
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Y.pos (z.1, (Y.inverse z).2)).le (not_lt.1 h)
    linarith
  bound x := max (Y.bound x) 0
  continuous_bound := Y.continuous_bound.max continuous_const
  eq_time z hz := by
    have h : Y.apply z = z := by
      refine Prod.ext rfl ?_
      change atTime (Y.toFun z) = z.2
      rw [Y.eq_time z ((le_max_left _ _).trans hz), atTime_time]
    have h' : Y.inverse z = z := by
      conv_lhs => rw [← h]
      exact Y.inverse_apply z
    rw [h']

def comp (Z : FibreChange p M) : FibreChange p M where
  toFun z := Y.toFun (Z.apply z)
  smooth := Y.smooth.comp Z.contMDiff_apply
  zero x := by
    change Y.toFun (x, atTime (Z.toFun (x, atTime 0))) = 0
    rw [Z.zero, Y.zero]
  pos z := by
    have hFs : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun w => Y.toFun (Z.apply w) :=
      Y.smooth.comp Z.contMDiff_apply
    have h1 := hasDerivWithinAt_curve hFs z.1 (time_nonneg z.2)
    rw [atTime_time] at h1
    have h2 := hasDerivWithinAt_curve Z.smooth z.1 (time_nonneg z.2)
    rw [atTime_time] at h2
    have h3 := hasDerivWithinAt_curve Y.smooth z.1 (Z.nonneg z)
    have h3' : HasDerivWithinAt (fun r => Y.toFun (z.1, atTime r))
        (timeDeriv Y.toFun (z.1, atTime (Z.toFun z))) (Ici 0)
        (Z.toFun (z.1, atTime (time z.2))) := by
      rw [atTime_time]
      exact h3
    have h4 := h3'.comp (time z.2) h2 fun r _ => Z.nonneg _
    have h5 := (uniqueDiffOn_Ici (0 : ℝ) _ (time_nonneg z.2)).eq_deriv _ h1 h4
    rw [h5]
    exact mul_pos (Y.pos _) (Z.pos _)
  bound x := max (Y.bound x) (max (Z.bound x) 0)
  continuous_bound := Y.continuous_bound.max (Z.continuous_bound.max continuous_const)
  eq_time z hz := by
    have h : Z.apply z = z := by
      refine Prod.ext rfl ?_
      change atTime (Z.toFun z) = z.2
      rw [Z.eq_time z (((le_max_left _ _).trans (le_max_right _ _)).trans hz), atTime_time]
    change Y.toFun (Z.apply z) = time z.2
    rw [h, Y.eq_time z ((le_max_left _ _).trans hz)]

def diffeomorph : (M × Time) ≃ₘ^∞⟮collarModel p, collarModel p⟯ (M × Time) where
  toFun := Y.apply
  invFun := Y.inverse
  left_inv := Y.inverse_apply
  right_inv := Y.apply_inverse
  contMDiff_toFun := Y.contMDiff_apply
  contMDiff_invFun := Y.contMDiff_inverse

end FibreChange

end Novikov.Collaring
