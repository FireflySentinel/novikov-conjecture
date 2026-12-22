module

public import Novikov.SmoothStructure.Handle.Fibre
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.Collaring

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace p) M]
  [IsManifold (manifoldModel p) ∞ M]

structure CollarEmbedding (p : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace p) M] extends
    PartialDiffeomorph (collarModel p) (collarModel p) (M × Time) (M × Time) ∞ where
  zero_mem : ∀ x, (x, atTime 0) ∈ source
  map_zero : ∀ x, toFun (x, atTime 0) = (x, atTime 0)

def step (u : ℝ) : ℝ := Real.smoothTransition (3 * u - 1)

theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem step_of_le {u : ℝ} (h : u ≤ 1 / 3) : step u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem step_of_ge {u : ℝ} (h : 2 / 3 ≤ u) : step u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem step_nonneg (u : ℝ) : 0 ≤ step u := Real.smoothTransition.nonneg _

theorem step_le_one (u : ℝ) : step u ≤ 1 := Real.smoothTransition.le_one _

theorem monotone_step : Monotone step := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem hasDerivAt_step (u : ℝ) : HasDerivAt step (deriv step u) u :=
  ((contDiff_step.differentiable (by simp)) u).hasDerivAt

theorem deriv_step_nonneg (u : ℝ) : 0 ≤ deriv step u := monotone_step.deriv_nonneg

theorem deriv_step_of_ge {u : ℝ} (h : 2 / 3 ≤ u) : deriv step u = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun v => ?_)
  rw [step_of_ge h]
  exact step_le_one v

theorem exists_deriv_step_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ u, deriv step u ≤ D := by
  have c : Continuous (deriv step) := contDiff_step.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun u => ?_⟩
  by_cases h : u ∈ Icc (0 : ℝ) 1
  · exact ((le_abs_self _).trans (hD u h)).trans (le_max_left _ _)
  have : deriv step u = 0 := by
    rcases not_and_or.1 h with h | h
    · have e : step =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds (show u < 1 / 3 by linarith)] with v hv
        exact step_of_le hv.le
      rw [e.deriv_eq, deriv_const]
    · exact deriv_step_of_ge (by linarith)
  rw [this]
  exact le_max_right _ _

theorem hasDerivAt_step_div (b r : ℝ) :
    HasDerivAt (fun s => step (s / b)) (deriv step (r / b) * (1 / b)) r :=
  (hasDerivAt_step _).comp r ((hasDerivAt_id r).div_const b)

omit [IsManifold (manifoldModel p) ∞ M] in
omit [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace p) M] in
theorem timeDeriv_eq_of_hasDerivWithinAt {F : M × Time → ℝ} {x : M} {r d : ℝ} (hr : 0 ≤ r)
    (h : HasDerivWithinAt (fun s => F (x, atTime s)) d (Ici 0) r) :
    timeDeriv F (x, atTime r) = d := by
  unfold timeDeriv
  rw [time_atTime_of_nonneg hr]
  exact h.derivWithin (uniqueDiffOn_Ici 0 r hr)

omit [IsManifold (manifoldModel p) ∞ M] in
theorem mfderiv_eq_add_timeDeriv {F : M × Time → ℝ}
    (hF : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ F) (z : M × Time)
    (a : TangentSpace (collarModel p) z) :
    mfderiv (collarModel p) 𝓘(ℝ, ℝ) F z a
      = mfderiv (manifoldModel p) 𝓘(ℝ, ℝ) (fun y => F (y, z.2)) z.1 a.1
        + (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time z.2 a.2) •
          (show TangentSpace 𝓘(ℝ, ℝ) (F z) from timeDeriv F z) := by
  have hF' : MDifferentiableAt (collarModel p) 𝓘(ℝ, ℝ) F z := hF.mdifferentiableAt (by simp)
  have split := mfderiv_prod_eq_add_apply (v := a) hF'
  have e : (fun w : Time => F (z.1, w)) = (fun r => F (z.1, atTime r)) ∘ time :=
    funext fun w => by simp only [comp_apply, atTime_time]
  have c1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => F (z.1, atTime r)) (Ici 0)
      (time z.2) (ContinuousLinearMap.toSpanSingleton ℝ (timeDeriv F z)) := by
    have := hasDerivWithinAt_curve hF z.1 (time_nonneg z.2)
    rw [atTime_time] at this
    exact this.hasFDerivWithinAt.hasMFDerivWithinAt
  have c2 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) time z.2 (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time z.2) :=
    (contMDiff_time.mdifferentiableAt (by simp)).hasMFDerivAt
  have c3 := hasMFDerivWithinAt_univ.1
    (c1.comp z.2 c2.hasMFDerivWithinAt (s := univ) (fun w _ => time_nonneg w))
  rw [← e] at c3
  have c4 := c3.mfderiv
  rw [split]
  erw [c4]
  rfl

section Cutoff

variable [T2Space M] [SigmaCompactSpace M]

theorem exists_smooth_time (k : CollarEmbedding p M) :
    ∃ (W : Set (M × Time)) (T : M × Time → ℝ), IsOpen W ∧ (∀ x, (x, atTime 0) ∈ W) ∧
      W ⊆ k.source ∧ ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ T ∧
      ∀ z ∈ W, T z = time (k.toFun z).2 := by
  have : LocallyCompactSpace (ManifoldHalfSpace p) := (manifoldModel p).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace p) M
  have : SecondCountableTopology (ManifoldHalfSpace p) := (manifoldModel p).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace p) M
  have : T2Space Time :=
    inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin 1) // 0 ≤ v 0})
  have : SecondCountableTopology Time :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 1) // 0 ≤ v 0})
  have : LocallyCompactSpace Time := (𝓡∂ 1).locallyCompactSpace
  have : MetrizableSpace (M × Time) := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  set A : Set (M × Time) := range fun x : M => (x, atTime 0) with hA
  have hAc : IsClosed A := by
    have : A = Prod.snd ⁻¹' {atTime 0} := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · intro h
        exact ⟨z.1, Prod.ext rfl h.symm⟩
    rw [this]
    exact isClosed_singleton.preimage continuous_snd
  have hAs : A ⊆ k.source := by
    rintro _ ⟨x, rfl⟩
    exact k.zero_mem x
  obtain ⟨W₁, hW₁, hAW₁, hW₁s⟩ := normal_exists_closure_subset hAc k.open_source hAs
  obtain ⟨W, hW, hAW, hWs⟩ := normal_exists_closure_subset hAc hW₁ hAW₁
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (collarModel p)
    hW₁.isClosed_compl (isClosed_closure (s := W))
    (disjoint_compl_left_iff_subset.2 hWs)
  set T : M × Time → ℝ := fun z => ρ z * time (k.toFun z).2 with hT
  refine ⟨W, T, hW, fun x => hAW ⟨x, rfl⟩,
    (subset_closure.trans hWs).trans (subset_closure.trans hW₁s), ?_, fun z hz => ?_⟩
  · refine contMDiff_of_tsupport fun z hz => ?_
    have h1 : z ∈ closure W₁ := by
      refine closure_mono (fun w hw => ?_) hz
      by_contra h
      have : ρ w = 0 := hρ0 h
      exact hw (by simp [hT, this])
    have h2 : z ∈ k.source := hW₁s h1
    have h3 : ContMDiffAt (collarModel p) (collarModel p) ∞ k.toFun z :=
      k.contMDiffOn_toFun.contMDiffAt (k.open_source.mem_nhds h2)
    exact ρ.contMDiff.contMDiffAt.mul (contMDiff_time.contMDiffAt.comp z h3.snd)
  · have : ρ z = 1 := hρ1 (subset_closure hz)
    simp [hT, this]

omit [IsManifold (manifoldModel p) ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem surjective_mfderiv_collar (k : CollarEmbedding p M) {z : M × Time} (hz : z ∈ k.source) :
    Surjective (mfderiv (collarModel p) (collarModel p) k.toFun z) := by
  have hy : k.toFun z ∈ k.target := k.map_source hz
  have h1 : MDifferentiableAt (collarModel p) (collarModel p) k.toFun z :=
    (k.contMDiffOn_toFun.contMDiffAt (k.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (collarModel p) (collarModel p) k.invFun (k.toFun z) :=
    (k.contMDiffOn_invFun.contMDiffAt (k.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have hl : k.invFun (k.toFun z) = z := k.left_inv hz
  have e : k.toFun ∘ k.invFun =ᶠ[𝓝 (k.toFun z)] id :=
    Filter.eventuallyEq_of_mem (k.open_target.mem_nhds hy) fun w hw => k.right_inv hw
  have h3 : MDifferentiableAt (collarModel p) (collarModel p) k.toFun (k.invFun (k.toFun z)) := by
    rw [hl]
    exact h1
  have c := mfderiv_comp (k.toFun z) h3 h2
  rw [e.mfderiv_eq, mfderiv_id] at c
  intro v
  have := DFunLike.congr_fun c v
  rw [hl] at this
  exact ⟨_, this.symm⟩

omit [IsManifold (manifoldModel p) ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem timeDeriv_pos_zero (k : CollarEmbedding p M) {W : Set (M × Time)} {T : M × Time → ℝ}
    (hW : IsOpen W) (hW0 : ∀ x, (x, atTime 0) ∈ W) (hWs : W ⊆ k.source)
    (hT : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ T) (hTk : ∀ z ∈ W, T z = time (k.toFun z).2)
    (x : M) : 0 < timeDeriv T (x, atTime 0) := by
  set z : M × Time := (x, atTime 0) with hz
  have hzs : z ∈ k.source := hWs (hW0 x)
  have hkz : k.toFun z = z := k.map_zero x
  have hz2 : z.2 = atTime 0 := rfl
  have hT0 : ∀ y, T (y, atTime 0) = 0 := fun y => by
    rw [hTk _ (hW0 y), k.map_zero]
    exact time_atTime_of_nonneg le_rfl
  have hnonneg : 0 ≤ timeDeriv T z := by
    have h := hasDerivWithinAt_curve hT x (le_refl (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at h
    refine ge_of_tendsto h ?_
    have c : Continuous fun r : ℝ => ((x, atTime r) : M × Time) :=
      continuous_const.prodMk continuous_atTime
    have hm' : ∀ᶠ r in 𝓝 (0 : ℝ), (x, atTime r) ∈ W :=
      c.continuousAt.eventually_mem (hW.mem_nhds (hW0 x))
    have hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), (x, atTime r) ∈ W := hm'.filter_mono nhdsWithin_le_nhds
    filter_upwards [hm, self_mem_nhdsWithin] with r hr hr0
    rw [slope_def_field, hT0, sub_zero, sub_zero]
    refine div_nonneg ?_ (le_of_lt hr0)
    rw [hTk _ hr]
    exact time_nonneg _
  refine lt_of_le_of_ne hnonneg fun h0 => ?_
  have e : T =ᶠ[𝓝 z] (time ∘ Prod.snd) ∘ k.toFun :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds (hW0 x)) hTk
  have m : MDifferentiableAt (collarModel p) 𝓘(ℝ, ℝ) (time ∘ Prod.snd : M × Time → ℝ)
      (k.toFun z) := (contMDiff_time.comp contMDiff_snd).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt (collarModel p) (collarModel p) k.toFun z :=
    (k.contMDiffOn_toFun.contMDiffAt (k.open_source.mem_nhds hzs)).mdifferentiableAt (by simp)
  have c := ((HasMFDerivAt.comp z m.hasMFDerivAt hk.hasMFDerivAt).congr_of_eventuallyEq e).mfderiv
  have zero : ∀ a, mfderiv (collarModel p) 𝓘(ℝ, ℝ) T z a = 0 := fun a => by
    rw [mfderiv_eq_add_timeDeriv hT]
    have : (fun y => T (y, z.2)) = fun _ => (0 : ℝ) := funext fun y => by rw [hz2, hT0]
    rw [this, mfderiv_const, ← h0]
    change (0 : ℝ) + (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time z.2 a.2) * 0 = 0
    rw [mul_zero, add_zero]
  have htime : ∃ b, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time (atTime 0) b ≠ 0 := by
    have inj := injective_mfderiv_time (atTime 0)
    have h1 : (Pi.single 0 1 : Fin 1 → ℝ) ≠ 0 := fun h => by
      simpa using congrFun h 0
    refine ⟨show TangentSpace (𝓡∂ 1) (atTime 0) from WithLp.toLp 2 (Pi.single 0 1), fun h => h1 ?_⟩
    have := inj (h.trans (map_zero (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) time (atTime 0))).symm)
    exact congrArg WithLp.ofLp this
  obtain ⟨b, hb⟩ := htime
  obtain ⟨a, ha⟩ := surjective_mfderiv_collar k hzs
    (show TangentSpace (collarModel p) (k.toFun z) from
      (show (Fin p → ℝ) × EuclideanSpace ℝ (Fin 1) from (0, b)))
  have d := DFunLike.congr_fun c a
  rw [zero] at d
  change 0 = mfderiv (collarModel p) 𝓘(ℝ, ℝ) (time ∘ Prod.snd) (k.toFun z)
    (mfderiv (collarModel p) (collarModel p) k.toFun z a) at d
  rw [ha] at d
  have s := mfderiv_comp (I' := 𝓡∂ 1) (k.toFun z)
    (contMDiff_time.mdifferentiableAt (by simp))
    (mdifferentiableAt_snd (I := manifoldModel p) (I' := 𝓡∂ 1))
  rw [s, mfderiv_snd] at d
  apply hb
  have : (k.toFun z).2 = atTime 0 := by rw [hkz]
  rw [← this]
  exact d.symm

theorem exists_fibreChange_time (k : CollarEmbedding p M) {δ : M → ℝ} (hδ : Continuous δ)
    (hδ0 : ∀ x, 0 < δ x) {C : Set M} (hC : IsClosed C) {O : Set (M × Time)} (hO : IsOpen O)
    (hCO : ∀ x ∈ C, (x, atTime 0) ∈ O) (hkO : ∀ z ∈ O, z ∈ k.source → k.toFun z = z)
    {B : Set M} (hkB : ∀ x ∈ B, ∀ v, (x, v) ∈ k.source ∧ k.toFun (x, v) = (x, v)) :
    ∃ (β : M → ℝ) (Q : FibreChange p M) (W : Set (M × Time)), Continuous β ∧
      (∀ x, 0 < β x ∧ β x ≤ δ x) ∧ (∀ z, time z.2 ≤ β z.1 → z ∈ k.source) ∧
      (∀ z, β z.1 ≤ time z.2 → Q.toFun z = time z.2) ∧ IsOpen W ∧ (∀ x, (x, atTime 0) ∈ W) ∧
      (∀ z ∈ W, time z.2 ≤ β z.1 ∧ time (Q.apply z).2 ≤ β z.1 ∧
        time (k.toFun (Q.apply z)).2 = time z.2) ∧
      (∀ x ∈ C, ∀ᶠ y in 𝓝 x, ∀ v, Q.toFun (y, v) = time v) ∧
      ∀ x ∈ B, ∀ v, Q.toFun (x, v) = time v := by
  have : LocallyCompactSpace (ManifoldHalfSpace p) := (manifoldModel p).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace p) M
  have : SecondCountableTopology (ManifoldHalfSpace p) := (manifoldModel p).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace p) M
  have : MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  obtain ⟨W₀, T, hW₀, hW0, hW₀s, hT, hTk⟩ := exists_smooth_time k
  have c0 : Continuous fun x : M => ((x, atTime 0) : M × Time) :=
    continuous_id.prodMk continuous_const
  set O' : Set M := (fun x => (x, atTime 0)) ⁻¹' O with hO'
  have hO'o : IsOpen O' := hO.preimage c0
  obtain ⟨O₁, hO₁, hCO₁, hO₁O⟩ := normal_exists_closure_subset hC hO'o (show C ⊆ O' from hCO)
  obtain ⟨O₂, hO₂, hCO₂, hO₂O⟩ := normal_exists_closure_subset hC hO₁ hCO₁
  have tube : ∀ (x₀ : M) (U : Set (M × Time)), IsOpen U → (x₀, atTime 0) ∈ U →
      ∃ b > (0 : ℝ), ∀ᶠ y in 𝓝 x₀, ∀ r ∈ Icc (0 : ℝ) b, (y, atTime r) ∈ U := by
    intro x₀ U hU hx
    have c : Continuous fun q : M × ℝ => ((q.1, atTime q.2) : M × Time) :=
      continuous_fst.prodMk (continuous_atTime.comp continuous_snd)
    have := (hU.preimage c).mem_nhds (show (x₀, (0 : ℝ)) ∈ (fun q : M × ℝ =>
      ((q.1, atTime q.2) : M × Time)) ⁻¹' U from hx)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 this
    obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 hv
    refine ⟨ε / 2, half_pos hε, eventually_of_mem hu fun y hy r hr => ?_⟩
    have hr' : r ∈ v := by
      refine hεv ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt (half_lt_self hε)
    have hm : (y, r) ∈ u ×ˢ v := ⟨hy, hr'⟩
    exact huv hm
  obtain ⟨D, hD0, hD⟩ := exists_deriv_step_le
  obtain ⟨η₀, η₀0, η₀4, η₀D⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ D * (2 * η) < 1 / 2 := by
    have h4 : (0 : ℝ) < 4 * D + 4 := by linarith
    refine ⟨1 / (4 * D + 4), one_div_pos.2 h4,
      one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
    rw [show D * (2 * (1 / (4 * D + 4))) = 2 * D / (4 * D + 4) by ring, div_lt_iff₀ h4]
    linarith
  have cdT : Continuous (timeDeriv T) := continuous_timeDeriv hT
  have cκ : Continuous fun x : M => timeDeriv T (x, atTime 0) := cdT.comp c0
  have κ0 : ∀ x, 0 < timeDeriv T (x, atTime 0) := fun x =>
    timeDeriv_pos_zero k hW₀ hW0 hW₀s hT hTk x
  let tβ : M → Set ℝ := fun x => {b | 0 < b ∧ b ≤ δ x ∧ (∀ r ∈ Icc (0 : ℝ) b, (x, atTime r) ∈ W₀) ∧
    (x ∈ closure O₁ → ∀ r ∈ Icc (0 : ℝ) b, (x, atTime r) ∈ O) ∧
    ∀ r ∈ Icc (0 : ℝ) b, |timeDeriv T (x, atTime r) - timeDeriv T (x, atTime 0)|
      ≤ η₀ * timeDeriv T (x, atTime 0)}
  have tβc : ∀ x, Convex ℝ (tβ x) := by
    intro x
    refine Set.OrdConnected.convex ⟨fun a ha b hb c hc => ?_⟩
    have sub : Icc (0 : ℝ) c ⊆ Icc 0 b := Icc_subset_Icc_right hc.2
    exact ⟨ha.1.trans_le hc.1, hc.2.trans hb.2.1, fun r hr => hb.2.2.1 r (sub hr),
      fun h r hr => hb.2.2.2.1 h r (sub hr), fun r hr => hb.2.2.2.2 r (sub hr)⟩
  have tβl : ∀ x₀, ∃ c : ℝ, ∀ᶠ y in 𝓝 x₀, c ∈ tβ y := by
    intro x₀
    obtain ⟨b₁, hb₁, h₁⟩ := tube x₀ W₀ hW₀ (hW0 x₀)
    have hδ2 : ∀ᶠ y in 𝓝 x₀, δ x₀ / 2 ≤ δ y :=
      hδ.continuousAt.eventually_const_le (half_lt_self (hδ0 x₀))
    have h₂ : ∃ b₂ > (0 : ℝ), ∀ᶠ y in 𝓝 x₀,
        y ∈ closure O₁ → ∀ r ∈ Icc (0 : ℝ) b₂, (y, atTime r) ∈ O := by
      by_cases h : x₀ ∈ closure O₁
      · obtain ⟨b, hb, hb'⟩ := tube x₀ O hO (hO₁O h)
        exact ⟨b, hb, hb'.mono fun y hy _ => hy⟩
      · exact ⟨1, one_pos, (isClosed_closure.isOpen_compl.eventually_mem h).mono
          fun y hy h' => (hy h').elim⟩
    obtain ⟨b₂, hb₂, h₂⟩ := h₂
    obtain ⟨b₃, hb₃, h₃⟩ := tube x₀ {z | |timeDeriv T z - timeDeriv T (z.1, atTime 0)|
        < η₀ * timeDeriv T (z.1, atTime 0)}
      (isOpen_lt ((cdT.sub (cκ.comp continuous_fst)).abs)
        (continuous_const.mul (cκ.comp continuous_fst)))
      (show |timeDeriv T (x₀, atTime 0) - timeDeriv T (x₀, atTime 0)|
          < η₀ * timeDeriv T (x₀, atTime 0) by
        rw [sub_self, abs_zero]
        exact mul_pos η₀0 (κ0 x₀))
    refine ⟨min (min (min b₁ b₂) (δ x₀ / 2)) b₃, ?_⟩
    filter_upwards [h₁, h₂, h₃, hδ2] with y h1 h2 h4 h3
    refine ⟨lt_min (lt_min (lt_min hb₁ hb₂) (half_pos (hδ0 x₀))) hb₃,
      (min_le_left _ _).trans ((min_le_right _ _).trans h3),
      fun r hr => h1 r ⟨hr.1, hr.2.trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _)))⟩,
      fun h r hr => h2 h r ⟨hr.1, hr.2.trans ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _)))⟩,
      fun r hr => (h4 r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).le⟩
  obtain ⟨β, hβ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    (manifoldModel p) tβc tβl
  have hβ0 : ∀ x, 0 < β x := fun x => (hβ x).1
  have dT_id : ∀ x ∈ closure O₁, ∀ r ∈ Icc (0 : ℝ) (β x), timeDeriv T (x, atTime r) = 1 := by
    intro x hx r hr
    refine timeDeriv_eq_of_hasDerivWithinAt hr.1 ?_
    have hmem : (x, atTime r) ∈ O ∩ W₀ := ⟨(hβ x).2.2.2.1 hx r hr, (hβ x).2.2.1 r hr⟩
    have c : Continuous fun s : ℝ => ((x, atTime s) : M × Time) :=
      continuous_const.prodMk continuous_atTime
    have ev' : ∀ᶠ s in 𝓝 r, (x, atTime s) ∈ O ∩ W₀ :=
      c.continuousAt.eventually_mem ((hO.inter hW₀).mem_nhds hmem)
    have ev : ∀ᶠ s in 𝓝[Ici 0] r, (x, atTime s) ∈ O ∩ W₀ := ev'.filter_mono nhdsWithin_le_nhds
    have eq : ∀ s, 0 ≤ s → (x, atTime s) ∈ O ∩ W₀ → T (x, atTime s) = s := by
      intro s hs h
      rw [hTk _ h.2, hkO _ h.1 (hW₀s h.2)]
      exact time_atTime_of_nonneg hs
    refine (hasDerivWithinAt_id r (Ici 0)).congr_of_eventuallyEq ?_ (eq r hr.1 hmem)
    filter_upwards [ev, self_mem_nhdsWithin] with s hs hs0 using eq s hs0 hs
  have T_B : ∀ x ∈ B, ∀ r, 0 ≤ r → (x, atTime r) ∈ W₀ → T (x, atTime r) = r := by
    intro x hx r hr h
    rw [hTk _ h, (hkB x hx _).2]
    exact time_atTime_of_nonneg hr
  have κB : ∀ x ∈ closure B, timeDeriv T (x, atTime 0) = 1 := by
    refine fun x hx => closure_minimal (s := B) (t := {x | timeDeriv T (x, atTime 0) = 1})
      (fun y hy => ?_) (isClosed_eq cκ continuous_const) hx
    refine timeDeriv_eq_of_hasDerivWithinAt le_rfl ?_
    have c : Continuous fun s : ℝ => ((y, atTime s) : M × Time) :=
      continuous_const.prodMk continuous_atTime
    have ev : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, (y, atTime s) ∈ W₀ :=
      (c.continuousAt.eventually_mem (hW₀.mem_nhds (hW0 y))).filter_mono nhdsWithin_le_nhds
    refine (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).congr_of_eventuallyEq ?_
      (T_B y hy 0 le_rfl (hW0 y))
    filter_upwards [ev, self_mem_nhdsWithin] with s hs hs0 using T_B y hy s hs0 hs
  let te : M → Set ℝ := fun x => {e | 0 < e ∧ e ≤ 1 ∧ e * timeDeriv T (x, atTime 0) ≤ 1 + η₀ ∧
    (x ∈ closure O₂ → e = 1) ∧ (x ∈ B → e = 1)}
  have tec : ∀ x, Convex ℝ (te x) := by
    intro x
    by_cases h : x ∈ closure O₂
    · have : (te x).Subsingleton := fun a ha b hb => (ha.2.2.2.1 h).trans (hb.2.2.2.1 h).symm
      exact this.convex
    by_cases h' : x ∈ B
    · have : (te x).Subsingleton := fun a ha b hb => (ha.2.2.2.2 h').trans (hb.2.2.2.2 h').symm
      exact this.convex
    refine Set.OrdConnected.convex ⟨fun a ha b hb c hc => ?_⟩
    exact ⟨ha.1.trans_le hc.1, hc.2.trans hb.2.1,
      (mul_le_mul_of_nonneg_right hc.2 (κ0 x).le).trans hb.2.2.1,
      fun h'' => (h h'').elim, fun h'' => (h' h'').elim⟩
  have tel : ∀ x₀, ∃ c : ℝ, ∀ᶠ y in 𝓝 x₀, c ∈ te y := by
    intro x₀
    by_cases h : x₀ ∈ closure O₂ ∨ x₀ ∈ closure B
    · have κ1 : timeDeriv T (x₀, atTime 0) = 1 := by
        rcases h with h | h
        · exact dT_id x₀ (subset_closure (hO₂O h)) 0 ⟨le_rfl, (hβ0 x₀).le⟩
        · exact κB x₀ h
      have ev : ∀ᶠ y in 𝓝 x₀, timeDeriv T (y, atTime 0) ≤ 1 + η₀ :=
        cκ.continuousAt.eventually_le_const (by
          change timeDeriv T (x₀, atTime 0) < 1 + η₀
          rw [κ1]
          linarith)
      refine ⟨1, ?_⟩
      filter_upwards [ev] with y hy
      exact ⟨one_pos, le_rfl, by rwa [one_mul], fun _ => rfl, fun _ => rfl⟩
    · rw [not_or] at h
      set K := timeDeriv T (x₀, atTime 0) + 1 with hK
      have K0 : 0 < K := by
        have := κ0 x₀
        linarith
      have ev : ∀ᶠ y in 𝓝 x₀, timeDeriv T (y, atTime 0) ≤ K :=
        cκ.continuousAt.eventually_le_const (lt_add_one _)
      refine ⟨min 1 (1 / K), ?_⟩
      filter_upwards [ev, isClosed_closure.isOpen_compl.eventually_mem h.1,
        isClosed_closure.isOpen_compl.eventually_mem h.2] with y h1 h2 h3
      have e0 : (0 : ℝ) < min 1 (1 / K) := lt_min one_pos (one_div_pos.2 K0)
      refine ⟨e0, min_le_left _ _, ?_, fun h' => (h2 h').elim,
        fun h' => (h3 (subset_closure h')).elim⟩
      calc min 1 (1 / K) * timeDeriv T (y, atTime 0) ≤ 1 / K * K :=
            mul_le_mul (min_le_right _ _) h1 (κ0 y).le (one_div_pos.2 K0).le
        _ = 1 := by rw [one_div, inv_mul_cancel₀ K0.ne']
        _ ≤ 1 + η₀ := by linarith
  obtain ⟨ε, hε⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤)
    (manifoldModel p) tec tel
  have hε0 : ∀ x, 0 < ε x := fun x => (hε x).1
  have hε1 : ∀ x, ε x ≤ 1 := fun x => (hε x).2.1
  have sb : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => β z.1 :=
    β.contMDiff.comp contMDiff_fst
  have se : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => ε z.1 :=
    ε.contMDiff.comp contMDiff_fst
  have st : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => time z.2 :=
    contMDiff_time.comp contMDiff_snd
  have sq : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => time z.2 / β z.1 :=
    st.div₀ sb fun z => (hβ0 _).ne'
  let y : M × Time → ℝ := fun z =>
    (1 - step (time z.2 / β z.1)) * (ε z.1 * time z.2) + step (time z.2 / β z.1) * time z.2
  have sy : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ y := by
    have ss : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time =>
        step (time z.2 / β z.1) := contDiff_step.contMDiff.comp sq
    exact ((contMDiff_const.sub ss).mul (se.mul st)).add (ss.mul st)
  have y_at : ∀ x r, 0 ≤ r → y (x, atTime r)
      = (1 - step (r / β x)) * (ε x * r) + step (r / β x) * r := by
    intro x r hr
    simp only [y, time_atTime_of_nonneg hr]
  have dy : ∀ x r, 0 ≤ r → HasDerivWithinAt (fun s => y (x, atTime s))
      ((1 - step (r / β x)) * ε x + step (r / β x)
        + deriv step (r / β x) * (1 / β x) * (r * (1 - ε x))) (Ici 0) r := by
    intro x r hr
    have s := hasDerivAt_step_div (β x) r
    have h := ((s.const_sub 1).mul ((hasDerivAt_id r).const_mul (ε x))).add
      (s.mul (hasDerivAt_id r))
    have h' : HasDerivAt (fun r => (1 - step (r / β x)) * (ε x * r) + step (r / β x) * r)
        ((1 - step (r / β x)) * ε x + step (r / β x)
          + deriv step (r / β x) * (1 / β x) * (r * (1 - ε x))) r := by
      refine h.congr_deriv ?_
      simp only [id_eq]
      ring
    exact h'.hasDerivWithinAt.congr (fun s hs => y_at x s hs) (y_at x r hr)
  let Y : FibreChange p M :=
    { toFun := y
      smooth := sy
      zero := fun x => by rw [y_at x 0 le_rfl]; simp
      pos := fun z => by
        have h := timeDeriv_eq_of_hasDerivWithinAt (time_nonneg z.2) (dy z.1 _ (time_nonneg z.2))
        rw [atTime_time] at h
        rw [h]
        set s := step (time z.2 / β z.1) with hs
        have h1 : 0 < (1 - s) * ε z.1 + s := by
          have a := step_nonneg (time z.2 / β z.1)
          have b := step_le_one (time z.2 / β z.1)
          have c := hε0 z.1
          have d := hε1 z.1
          nlinarith
        have h2 : 0 ≤ deriv step (time z.2 / β z.1) * (1 / β z.1) * (time z.2 * (1 - ε z.1)) :=
          mul_nonneg (mul_nonneg (deriv_step_nonneg _) (one_div_pos.2 (hβ0 _)).le)
            (mul_nonneg (time_nonneg _) (sub_nonneg.2 (hε1 _)))
        linarith
      bound := β
      continuous_bound := β.contMDiff.continuous
      eq_time := fun z hz => by
        have : step (time z.2 / β z.1) = 1 :=
          step_of_ge (le_trans (by norm_num) ((one_le_div (hβ0 _)).2 hz))
        simp only [y, this]
        ring }
  let T₁ : M × Time → ℝ := fun z => T (Y.apply z)
  have sT₁ : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ T₁ := hT.comp Y.contMDiff_apply
  have y_small : ∀ x r, 0 ≤ r → r ≤ β x / 3 → y (x, atTime r) = ε x * r := by
    intro x r hr h
    have : step (r / β x) = 0 := step_of_le (by
      rw [div_le_iff₀ (hβ0 x)]
      linarith)
    rw [y_at x r hr, this]
    ring
  have mem_small : ∀ x r, 0 ≤ r → r ≤ β x → ε x * r ∈ Icc (0 : ℝ) (β x) := by
    intro x r hr h
    exact ⟨mul_nonneg (hε0 x).le hr, (mul_le_of_le_one_left hr (hε1 x)).trans h⟩
  have T₁_eq : ∀ x r, 0 ≤ r → r ≤ β x / 3 → T₁ (x, atTime r) = T (x, atTime (ε x * r)) := by
    intro x r hr h
    change T (x, atTime (y (x, atTime r))) = _
    rw [y_small x r hr h]
  have dT₁ : ∀ x r, 0 ≤ r → r < β x / 3 →
      timeDeriv T₁ (x, atTime r) = ε x * timeDeriv T (x, atTime (ε x * r)) := by
    intro x r hr h
    refine timeDeriv_eq_of_hasDerivWithinAt hr ?_
    have h0 : 0 ≤ ε x * r := mul_nonneg (hε0 x).le hr
    have h1 := hasDerivWithinAt_curve hT x h0
    have h2 : HasDerivWithinAt (fun s => ε x * s) (ε x) (Ici 0) r := by
      simpa using ((hasDerivAt_id r).const_mul (ε x)).hasDerivWithinAt
    have h3 := h1.comp r h2 fun s hs => mul_nonneg (hε0 x).le hs
    rw [mul_comm] at h3
    refine h3.congr_of_eventuallyEq ?_ (T₁_eq x r hr h.le)
    have l : ∀ᶠ s in 𝓝[Ici 0] r, s < β x / 3 :=
      (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds
    have m : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] r, s ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
    filter_upwards [m, l] with s hs hs'
    exact T₁_eq x s hs hs'.le
  set a : M → ℝ := fun x => ε x * timeDeriv T (x, atTime 0) with ha
  have a0 : ∀ x, 0 < a x := fun x => mul_pos (hε0 x) (κ0 x)
  have a1 : ∀ x, a x ≤ 1 + η₀ := fun x => (hε x).2.2.1
  have dT₁_bounds : ∀ x r, 0 ≤ r → r < β x / 3 →
      a x * (1 - η₀) ≤ timeDeriv T₁ (x, atTime r) ∧
        timeDeriv T₁ (x, atTime r) ≤ a x * (1 + η₀) := by
    intro x r hr h
    rw [dT₁ x r hr h]
    have hm := mem_small x r hr (by linarith [hβ0 x])
    have := abs_le.1 ((hβ x).2.2.2.2 _ hm)
    have e := (hε0 x).le
    constructor
    · change ε x * timeDeriv T (x, atTime 0) * (1 - η₀) ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [this.1]) e
    · change _ ≤ ε x * timeDeriv T (x, atTime 0) * (1 + η₀)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [this.2]) e
  have dpos : ∀ x r, 0 ≤ r → r < β x / 3 → 0 < timeDeriv T₁ (x, atTime r) := fun x r hr h =>
    (mul_pos (a0 x) (by linarith)).trans_le (dT₁_bounds x r hr h).1
  have T0 : ∀ x, T (x, atTime 0) = 0 := fun x => by
    rw [hTk _ (hW0 x), k.map_zero]
    exact time_atTime_of_nonneg le_rfl
  have T₁0 : ∀ x, T₁ (x, atTime 0) = 0 := fun x => by
    have h : 0 ≤ β x / 3 := by linarith [hβ0 x]
    rw [T₁_eq x 0 le_rfl h, mul_zero, T0]
  have T₁_le : ∀ x r, 0 ≤ r → r ≤ β x / 3 → T₁ (x, atTime r) ≤ a x * (1 + η₀) * r := by
    intro x r hr h
    have d : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => T₁ (x, atTime s))
        (timeDeriv T₁ (x, atTime s)) (Ici 0) s := fun s hs => hasDerivWithinAt_curve sT₁ x hs
    have := (convex_Icc (0 : ℝ) r).image_sub_le_mul_sub_of_deriv_le
      (f := fun s => T₁ (x, atTime s)) (C := a x * (1 + η₀))
      (fun s hs => (d s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => by
        rw [interior_Icc] at hs
        exact ((d s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [((d s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).deriv]
        exact (dT₁_bounds x s hs.1.le (hs.2.trans_le h)).2)
      0 (left_mem_Icc.2 hr) r (right_mem_Icc.2 hr) hr
    simpa [T₁0] using this
  let f : M × Time → ℝ := fun z =>
    step (2 * time z.2 / β z.1) * time z.2 + (1 - step (2 * time z.2 / β z.1)) * T₁ z
  have sf : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ f := by
    have sq2 : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time => 2 * time z.2 / β z.1 :=
      (contMDiff_const.mul st).div₀ sb fun z => (hβ0 _).ne'
    have ss : ContMDiff (collarModel p) 𝓘(ℝ, ℝ) ∞ fun z : M × Time =>
        step (2 * time z.2 / β z.1) := contDiff_step.contMDiff.comp sq2
    exact (ss.mul st).add ((contMDiff_const.sub ss).mul sT₁)
  have f_at : ∀ x r, 0 ≤ r → f (x, atTime r)
      = step (r / (β x / 2)) * r + (1 - step (r / (β x / 2))) * T₁ (x, atTime r) := by
    intro x r hr
    have e : 2 * r / β x = r / (β x / 2) := by
      have := (hβ0 x).ne'
      field_simp
    simp only [f, time_atTime_of_nonneg hr, e]
  have df : ∀ x r, 0 ≤ r → HasDerivWithinAt (fun s => f (x, atTime s))
      (deriv step (r / (β x / 2)) * (1 / (β x / 2)) * (r - T₁ (x, atTime r))
        + step (r / (β x / 2))
        + (1 - step (r / (β x / 2))) * timeDeriv T₁ (x, atTime r)) (Ici 0) r := by
    intro x r hr
    have s := hasDerivAt_step_div (β x / 2) r
    have h := (s.hasDerivWithinAt.mul (hasDerivWithinAt_id r (Ici 0))).add
      ((s.const_sub 1).hasDerivWithinAt.mul (hasDerivWithinAt_curve sT₁ x hr))
    refine (h.congr_deriv ?_).congr (fun s hs => f_at x s hs) (f_at x r hr)
    simp only [id_eq]
    ring
  have half : ∀ x r, r < β x / 3 ↔ r / (β x / 2) < 2 / 3 := by
    intro x r
    rw [div_lt_iff₀ (half_pos (hβ0 x))]
    constructor <;> intro h <;> linarith
  let Φ : FibreChange p M :=
    { toFun := f
      smooth := sf
      zero := fun x => by
        rw [f_at x 0 le_rfl, T₁0]
        ring
      pos := fun z => by
        have h := timeDeriv_eq_of_hasDerivWithinAt (time_nonneg z.2) (df z.1 _ (time_nonneg z.2))
        conv at h => lhs; rw [atTime_time]
        rw [h]
        set x := z.1 with hx
        set r := time z.2 with hr
        have r0 : 0 ≤ r := time_nonneg _
        by_cases hlt : r < β x / 3
        · have d := dT₁_bounds x r r0 hlt
          have d0 := dpos x r r0 hlt
          have le := T₁_le x r r0 hlt.le
          have h1 := step_nonneg (r / (β x / 2))
          have h2 := step_le_one (r / (β x / 2))
          have h3 := deriv_step_nonneg (r / (β x / 2))
          have h4 : 0 ≤ 1 / (β x / 2) := (one_div_pos.2 (half_pos (hβ0 x))).le
          by_cases hs : a x * (1 + η₀) ≤ 1
          · have le' : T₁ (x, atTime r) ≤ r := le.trans (mul_le_of_le_one_left r0 hs)
            have c : 0 ≤ deriv step (r / (β x / 2)) * (1 / (β x / 2))
                * (r - T₁ (x, atTime r)) := mul_nonneg (mul_nonneg h3 h4) (sub_nonneg.2 le')
            have : 0 < step (r / (β x / 2))
                + (1 - step (r / (β x / 2))) * timeDeriv T₁ (x, atTime r) := by
              rcases h2.lt_or_eq with h | h
              · exact add_pos_of_nonneg_of_pos h1 (mul_pos (sub_pos.2 h) d0)
              · rw [h, sub_self, zero_mul, add_zero]
                exact one_pos
            linarith
          · have low : 1 / 2 ≤ timeDeriv T₁ (x, atTime r) := by
              refine le_trans ?_ d.1
              have e1 : 1 ≤ a x * (1 + η₀) := (not_le.1 hs).le
              have e2 : 1 - η₀ ≥ (1 + η₀) / 2 := by linarith
              have e3 := mul_le_mul_of_nonneg_left e2 (a0 x).le
              linarith
            have pos : 1 / 2 ≤ step (r / (β x / 2))
                + (1 - step (r / (β x / 2))) * timeDeriv T₁ (x, atTime r) := by
              have := mul_le_mul_of_nonneg_left low (sub_nonneg.2 h2)
              linarith
            have gap : -(r * (3 * η₀)) ≤ r - T₁ (x, atTime r) := by
              have e1 : a x * (1 + η₀) ≤ (1 + η₀) * (1 + η₀) :=
                mul_le_mul_of_nonneg_right (a1 x) (by linarith)
              have e2 : (1 + η₀) * (1 + η₀) ≤ 1 + 3 * η₀ := by
                have := mul_le_mul_of_nonneg_left (show η₀ ≤ 1 by linarith) η₀0.le
                nlinarith
              have := mul_le_mul_of_nonneg_right (e1.trans e2) r0
              linarith
            have rβ : 1 / (β x / 2) * r ≤ 2 / 3 := by
              rw [one_div_mul_eq_div, div_le_iff₀ (half_pos (hβ0 x))]
              linarith
            have neg : -(D * (2 * η₀)) ≤ deriv step (r / (β x / 2)) * (1 / (β x / 2))
                * (r - T₁ (x, atTime r)) := by
              have e1 := mul_le_mul_of_nonneg_left gap (mul_nonneg h3 h4)
              refine le_trans ?_ e1
              have e2 : deriv step (r / (β x / 2)) * (1 / (β x / 2) * r) ≤ D * (2 / 3) :=
                mul_le_mul (hD _) rβ (mul_nonneg h4 r0) hD0
              have e3 := mul_le_mul_of_nonneg_right e2 (show (0 : ℝ) ≤ 3 * η₀ by linarith)
              linarith
            linarith
        · have h2 : 2 / 3 ≤ r / (β x / 2) := not_lt.1 fun h => hlt ((half x r).2 h)
          rw [step_of_ge h2, deriv_step_of_ge h2]
          norm_num
      bound := β
      continuous_bound := β.contMDiff.continuous
      eq_time := fun z hz => by
        have : step (2 * time z.2 / β z.1) = 1 := by
          refine step_of_ge ?_
          rw [le_div_iff₀ (hβ0 _)]
          linarith [hβ0 z.1]
        simp only [f, this]
        ring }
  let Q := Y.comp Φ.symm
  have Φsymm : ∀ z, Φ.symm.apply z = Φ.inverse z := fun z => by
    refine Prod.ext rfl ?_
    exact atTime_time _
  have Qfun : ∀ z, Q.toFun z = y (Φ.inverse z) := fun z => by
    change y (Φ.symm.apply z) = _
    rw [Φsymm]
  have fix : ∀ z, Φ.toFun z = time z.2 → Φ.inverse z = z := by
    intro z h
    have : Φ.apply z = z := by
      refine Prod.ext rfl ?_
      change atTime (Φ.toFun z) = z.2
      rw [h, atTime_time]
    conv_lhs => rw [← this]
    exact Φ.inverse_apply z
  have c₀ : Continuous fun z => time (Φ.inverse z).2 :=
    continuous_time.comp (continuous_snd.comp Φ.continuous_inverse)
  refine ⟨β, Q, {z | time (Φ.inverse z).2 < β z.1 / 6}, β.contMDiff.continuous,
    fun x => ⟨hβ0 x, (hβ x).2.1⟩, fun z hz => ?_, fun z hz => ?_,
    isOpen_lt c₀ ((β.contMDiff.continuous.comp continuous_fst).div_const 6), fun x => ?_,
    fun z hz => ?_, fun x hx => ?_, fun x hx v => ?_⟩
  · have := (hβ z.1).2.2.1 (time z.2) ⟨time_nonneg _, hz⟩
    rw [atTime_time] at this
    exact hW₀s this
  · have h : Φ.inverse z = z := fix z (Φ.eq_time z hz)
    rw [Qfun, h]
    exact Y.eq_time z hz
  · have h : Φ.inverse (x, atTime 0) = (x, atTime 0) := by
      refine fix _ ?_
      change f (x, atTime 0) = time (atTime 0)
      rw [f_at x 0 le_rfl, T₁0, time_atTime_of_nonneg le_rfl]
      ring
    change time (Φ.inverse (x, atTime 0)).2 < β x / 6
    rw [h, time_atTime_of_nonneg le_rfl]
    linarith [hβ0 x]
  · set w := Φ.inverse z with hw
    set x := z.1 with hx
    set r := time w.2 with hr
    have r0 : 0 ≤ r := time_nonneg _
    have rb : r < β x / 6 := hz
    have r3 : r ≤ β x / 3 := by linarith [hβ0 x]
    have wx : w = (x, atTime r) := Prod.ext rfl (atTime_time _).symm
    have fw : f (x, atTime r) = time z.2 := by
      rw [← wx]
      exact Φ.toFun_inverse z
    have s0 : step (r / (β x / 2)) = 0 := step_of_le (by
      rw [div_le_iff₀ (half_pos (hβ0 x))]
      linarith)
    have fT : T₁ (x, atTime r) = time z.2 := by
      rw [← fw, f_at x r r0, s0]
      ring
    have hQ : Q.apply z = (x, atTime (ε x * r)) := by
      refine Prod.ext rfl (congrArg atTime ?_)
      rw [Qfun, ← hw, wx]
      exact y_small x r r0 r3
    have mem := mem_small x r r0 (by linarith [hβ0 x])
    refine ⟨?_, ?_, ?_⟩
    · have h1 := T₁_le x r r0 r3
      have h2 : a x * (1 + η₀) ≤ 2 := by
        have := mul_le_mul_of_nonneg_right (a1 x) (show (0 : ℝ) ≤ 1 + η₀ by linarith)
        have := mul_le_mul_of_nonneg_left (show η₀ ≤ 1 / 4 from η₀4) η₀0.le
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 r0
      linarith [hβ0 x]
    · rw [hQ]
      change time (atTime (ε x * r)) ≤ β x
      rw [time_atTime_of_nonneg mem.1]
      exact mem.2
    · rw [hQ, ← hTk _ ((hβ x).2.2.1 _ mem), ← T₁_eq x r r0 r3, fT]
  · filter_upwards [hO₂.mem_nhds (hCO₂ hx)] with x' hx' v
    have h2 : x' ∈ closure O₂ := subset_closure hx'
    have h1 : x' ∈ closure O₁ := subset_closure (hO₂O h2)
    have e1 : ε x' = 1 := (hε x').2.2.2.1 h2
    have yid : ∀ w : Time, y (x', w) = time w := fun w => by
      simp only [y, e1]
      ring
    have Yid : ∀ w : Time, Y.apply (x', w) = (x', w) := fun w => by
      refine Prod.ext rfl ?_
      change atTime (y (x', w)) = w
      rw [yid, atTime_time]
    have fid : Φ.toFun (x', v) = time v := by
      change f (x', v) = time v
      rcases le_or_gt (β x') (time v) with h | h
      · exact Φ.eq_time (x', v) h
      · have mv : (x', v) ∈ O ∩ W₀ := by
          have a := (hβ x').2.2.2.1 h1 (time v) ⟨time_nonneg _, h.le⟩
          have b := (hβ x').2.2.1 (time v) ⟨time_nonneg _, h.le⟩
          rw [atTime_time] at a b
          exact ⟨a, b⟩
        have : T₁ (x', v) = time v := by
          change T (Y.apply (x', v)) = time v
          rw [Yid, hTk _ mv.2, hkO _ mv.1 (hW₀s mv.2)]
        simp only [f, this]
        ring
    rw [Qfun, fix (x', v) fid, yid]
  · have e1 : ε x = 1 := (hε x).2.2.2.2 hx
    have yid : ∀ w : Time, y (x, w) = time w := fun w => by
      simp only [y, e1]
      ring
    have Yid : ∀ w : Time, Y.apply (x, w) = (x, w) := fun w => by
      refine Prod.ext rfl ?_
      change atTime (y (x, w)) = w
      rw [yid, atTime_time]
    have fid : Φ.toFun (x, v) = time v := by
      change f (x, v) = time v
      rcases le_or_gt (β x) (time v) with h | h
      · exact Φ.eq_time (x, v) h
      · have mv : (x, v) ∈ W₀ := by
          have := (hβ x).2.2.1 (time v) ⟨time_nonneg _, h.le⟩
          rwa [atTime_time] at this
        have : T₁ (x, v) = time v := by
          change T (Y.apply (x, v)) = time v
          rw [Yid, hTk _ mv, (hkB x hx v).2]
        simp only [f, this]
        ring
    rw [Qfun, fix (x, v) fid, yid]

end Cutoff

end Novikov.Collaring
