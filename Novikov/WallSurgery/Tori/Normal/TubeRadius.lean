module

public import Novikov.WallSurgery.Tori.Normal.TubeChart
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K)
  {τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K} {γ : Twist k K}

def nrm (x : y.manifold) : ℝ := ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖

theorem continuous_nrm : Continuous (nrm (y := y)) :=
  continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp y.map.continuous))

theorem norm_disc_of_le {x : y.manifold} (hx : 5 / 8 ≤ nrm x) : ‖d.disc x‖ = nrm x :=
  congrArg norm (d.near x hx).1

theorem norm_disc_lt_of_lt {x : y.manifold} (hx : nrm x < 5 / 8) : ‖d.disc x‖ < 5 / 8 :=
  d.far x hx

theorem norm_disc_le_of_le {x : y.manifold} {a : ℝ} (ha : 5 / 8 ≤ a) (hx : nrm x ≤ a) :
    ‖d.disc x‖ ≤ a := by
  rcases le_or_gt (5 / 8) (nrm x) with h | h
  · rw [d.norm_disc_of_le h]
    exact hx
  · exact (d.norm_disc_lt_of_lt h).le.trans ha

def lam (x : y.manifold) : ℝ := Real.smoothTransition ((9 / 16 - ‖d.disc x‖ ^ 2) * (256 / 23))

theorem lam_nonneg (x : y.manifold) : 0 ≤ d.lam x := Real.smoothTransition.nonneg _

theorem lam_eq_one {x : y.manifold} (hx : ‖d.disc x‖ ≤ 11 / 16) : d.lam x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : ‖d.disc x‖ ^ 2 ≤ (11 / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  linarith

theorem lam_eq_zero {x : y.manifold} (hx : 3 / 4 ≤ ‖d.disc x‖) : d.lam x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : (3 / 4 : ℝ) ^ 2 ≤ ‖d.disc x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  linarith

theorem contMDiff_disc : ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
    d.disc :=
  ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (Fin n → ℂ)).comp
    (ContinuousLinearMap.fst ℝ _ (Fibre K))).contMDiff.comp d.smooth

theorem contMDiff_lam : ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, ℝ) ∞ d.lam := by
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin k) =>
      Real.smoothTransition ((9 / 16 - ‖v‖ ^ 2) * (256 / 23)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const)
  exact h.contMDiff.comp d.contMDiff_disc

def radius (ε : ℝ) (q : y.manifold × Fibre K) : Fibre K := shrinkRad (d.lam q.1 / ε ^ 2) q.2

theorem lam_div_nonneg (ε : ℝ) (x : y.manifold) : 0 ≤ d.lam x / ε ^ 2 :=
  div_nonneg (d.lam_nonneg x) (sq_nonneg ε)

theorem contMDiff_radius (ε : ℝ) : ContMDiff ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
    𝓘(ℝ, Fibre K) ∞ (d.radius ε) := by
  intro q
  have h₁ : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, ℝ × Fibre K) ∞
      (fun q : y.manifold × Fibre K => (d.lam q.1 / ε ^ 2, q.2)) q := by
    have h₂ : ContMDiffAt ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K)) 𝓘(ℝ, ℝ) ∞
        (fun q : y.manifold × Fibre K => d.lam q.1 / ε ^ 2) q :=
      (((contDiff_id.div_const (ε ^ 2)).contMDiff.comp d.contMDiff_lam) q.1).comp q
        contMDiffAt_fst
    exact h₂.prodMk_space contMDiffAt_snd
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × Fibre K => shrinkRad p.1 p.2)
      (d.lam q.1 / ε ^ 2, q.2) := contDiffAt_shrinkRad (d.lam_div_nonneg ε q.1)
  exact ContMDiffAt.comp (g := fun p : ℝ × Fibre K => shrinkRad p.1 p.2) q h.contMDiffAt h₁

theorem continuous_radius (ε : ℝ) : Continuous (d.radius ε) := (d.contMDiff_radius ε).continuous

theorem norm_radius_lt {ε : ℝ} (hε : 0 < ε) {q : y.manifold × Fibre K} (hq : d.lam q.1 = 1) :
    ‖d.radius ε q‖ < ε := by
  have h := mul_norm_shrinkRad_lt (d.lam_div_nonneg ε q.1) q.2
  rw [hq, one_div, inv_mul_lt_iff₀ (by positivity), mul_one] at h
  have h' : ‖d.radius ε q‖ ^ 2 < ε ^ 2 := by
    change ‖shrinkRad (d.lam q.1 / ε ^ 2) q.2‖ ^ 2 < ε ^ 2
    rw [hq, one_div]
    exact h
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h'

theorem continuous_circleAngle_comp (i : Fin n) :
    Continuous fun x => circleAngle (d.circ x i) (d.norm_circ x i) := by
  have h : Continuous fun x => d.circ x i := by
    have h' : Continuous fun x => ((d.disc x, d.circ x), d.fib x) := d.smooth.continuous
    exact (continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp h'))
  exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
    (Continuous.subtype_mk h _)

theorem continuous_push (hτ : Continuous τ) : Continuous (d.push τ) := by
  have h' : Continuous fun x => ((d.disc x, d.circ x), d.fib x) := d.smooth.continuous
  have hdisc : Continuous d.disc := continuous_fst.comp (continuous_fst.comp h')
  have hfib : Continuous d.fib := continuous_snd.comp h'
  have ha : Continuous fun q : y.manifold × Fibre K => τ q.1 q.2 :=
    (hτ.comp continuous_fst).clm_apply continuous_snd
  have h₁ : Continuous fun q : y.manifold × Fibre K => d.disc q.1 + (τ q.1 q.2).1.1 :=
    (hdisc.comp continuous_fst).add (continuous_fst.comp (continuous_fst.comp ha))
  have h₂ : Continuous fun q : y.manifold × Fibre K =>
      (fun i => circleAngle (d.circ q.1 i) (d.norm_circ q.1 i) : Torus n) :=
    continuous_pi fun i => (d.continuous_circleAngle_comp i).comp continuous_fst
  have h₃ : Continuous fun q : y.manifold × Fibre K => torusMk (τ q.1 q.2).1.2 :=
    (continuous_torusMk n).comp (continuous_snd.comp (continuous_fst.comp ha))
  have h₄ : Continuous fun q : y.manifold × Fibre K => d.fib q.1 + (τ q.1 q.2).2 :=
    (hfib.comp continuous_fst).add (continuous_snd.comp ha)
  exact (h₁.prodMk (h₂.add h₃)).prodMk h₄

theorem push_zero (x : y.manifold) : d.push τ (x, 0) =
    ((d.disc x, fun i => circleAngle (d.circ x i) (d.norm_circ x i)), d.fib x) := by
  have h : torusMk (0 : Fin n → ℝ) = 0 := funext fun _ => AddCircle.coe_zero 1
  change ((d.disc x + (τ x 0).1.1, _ + torusMk (τ x 0).1.2), d.fib x + (τ x 0).2) = _
  rw [map_zero, Prod.fst_zero, Prod.fst_zero, Prod.snd_zero, Prod.snd_zero, add_zero, add_zero, h,
    add_zero]

theorem injective_push_zero : Injective fun x => d.push τ (x, 0) := by
  intro a b h
  simp only [push_zero] at h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₁, h₃⟩ := Prod.ext_iff.1 h₁
  refine d.inj (Prod.ext (Prod.ext h₁ (funext fun i => ?_)) h₂)
  have h₄ := congrArg (fun t => (AddCircle.toCircle t : ℂ)) (congrFun h₃ i)
  simpa only [toCircle_circleAngle] using h₄

theorem isInteriorPoint_of_norm_disc {x : y.manifold} (hx : ‖d.disc x‖ ≤ 11 / 16) :
    (manifoldModel (k + n)).IsInteriorPoint x := by
  refine ((manifoldModel (k + n)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => ?_
  have h₁ : nrm x = 1 := y.norm_map x h
  rw [d.norm_disc_of_le (h₁ ▸ by norm_num), h₁] at hx
  norm_num at hx

theorem exists_radius (hτ : ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, Fibre K →L[ℝ] TubeLift k n K) ∞
      τ) (hb : ∀ x, Injective ((d.deriv x).coprod (τ x))) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ x (w : Fibre K), ‖w‖ < ε → ‖(τ x w).1.1‖ < 1 / 16) ∧
      InjOn (d.push τ) ({x | ‖d.disc x‖ ≤ 11 / 16} ×ˢ ball 0 ε) ∧
      ∀ p ∈ {x | ‖d.disc x‖ ≤ 11 / 16} ×ˢ ball (0 : Fibre K) ε,
        (∃ e : OpenPartialHomeomorph (y.manifold × Fibre K)
            ((EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K),
          p ∈ e.source ∧ EqOn (d.push τ) e e.source) ∧
        ∃ x₀ θ₀, p.1 ∈ d.localDomain x₀ ∧
          Injective (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
            𝓘(ℝ, TubeLift k n K) (d.localLift τ x₀ θ₀) p) := by
  set C := {x | ‖d.disc x‖ ≤ 11 / 16} with hC
  have hCc : IsCompact C :=
    (isClosed_le d.contMDiff_disc.continuous.norm continuous_const).isCompact
  have key : ∀ x ∈ C, ∃ V : Set (y.manifold × Fibre K), IsOpen V ∧ (x, 0) ∈ V ∧ ∀ p ∈ V,
      (∃ e : OpenPartialHomeomorph (y.manifold × Fibre K)
          ((EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K),
        p ∈ e.source ∧ EqOn (d.push τ) e e.source) ∧
      ∃ x₀ θ₀, p.1 ∈ d.localDomain x₀ ∧
        Injective (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, TubeLift k n K) (d.localLift τ x₀ θ₀) p) := by
    intro x hx
    obtain ⟨θ₀, hθ⟩ := d.exists_angle x
    obtain ⟨V, hVo, hxV, hV⟩ := d.exists_core_chart hτ (d.isInteriorPoint_of_norm_disc hx)
      (hb x) hθ
    exact ⟨V, hVo, hxV, fun p hp => ⟨(hV p hp).1, x, θ₀, (hV p hp).2⟩⟩
  choose! V hVo hxV hV using key
  set U := ⋃ x ∈ C, V x with hU
  have hUo : IsOpen U := isOpen_biUnion hVo
  have hUP : ∀ p ∈ U, (∃ e : OpenPartialHomeomorph (y.manifold × Fibre K)
        ((EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K),
      p ∈ e.source ∧ EqOn (d.push τ) e e.source) ∧
      ∃ x₀ θ₀, p.1 ∈ d.localDomain x₀ ∧
        Injective (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
          𝓘(ℝ, TubeLift k n K) (d.localLift τ x₀ θ₀) p) := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    exact hV x hx p hpx
  have hZ : C ×ˢ {(0 : Fibre K)} ⊆ U := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    rw [mem_singleton_iff] at hw
    subst hw
    exact mem_iUnion₂.2 ⟨x, hx, hxV x hx⟩
  have hZc : IsCompact (C ×ˢ {(0 : Fibre K)}) := hCc.prod isCompact_singleton
  have hZi : InjOn (d.push τ) (C ×ˢ {(0 : Fibre K)}) := by
    rintro ⟨a, w⟩ ⟨-, hw⟩ ⟨b, w'⟩ ⟨-, hw'⟩ h
    rw [mem_singleton_iff] at hw hw'
    subst hw hw'
    exact congrArg (fun x => (x, (0 : Fibre K))) (d.injective_push_zero h)
  obtain ⟨t, ht, htinj⟩ := hZi.exists_mem_nhdsSet hZc
    (fun p _ => (d.continuous_push hτ.continuous).continuousAt)
    (fun p hp => by
      obtain ⟨e, hpe, he⟩ := (hUP p (hZ hp)).1
      refine ⟨e.source, e.open_source.mem_nhds hpe, fun a ha b hb h => e.injOn ha hb ?_⟩
      rw [← he ha, ← he hb, h])
  have hWo : C ×ˢ {(0 : Fibre K)} ⊆ U ∩ interior t :=
    subset_inter hZ (subset_interior_iff_mem_nhdsSet.2 ht)
  obtain ⟨u, v, -, hvo, hCu, h0v, huv⟩ := generalized_tube_lemma hCc
    (isCompact_singleton (x := (0 : Fibre K))) (hUo.inter isOpen_interior) hWo
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.1 hvo 0 (h0v rfl)
  obtain ⟨M, hM⟩ := (isCompact_range hτ.continuous).isBounded.exists_norm_le
  set M' := max M 0 + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  set ε := min r (16 * M')⁻¹ with hε
  have hε0 : 0 < ε := lt_min hr (by positivity)
  have hsub : C ×ˢ ball (0 : Fibre K) ε ⊆ U ∩ interior t := fun p hp =>
    huv ⟨hCu hp.1, hrv (ball_subset_ball (min_le_left _ _) hp.2)⟩
  refine ⟨ε, hε0, fun x w hw => ?_, htinj.mono fun p hp => interior_subset (hsub hp).2,
    fun p hp => hUP p (hsub hp).1⟩
  have h₁ : ‖τ x‖ ≤ max M 0 := (hM _ (mem_range_self x)).trans (le_max_left _ _)
  have h₂ : ‖(τ x w).1.1‖ ≤ max M 0 * ‖w‖ :=
    ((norm_fst_le _).trans (norm_fst_le _)).trans
      (((τ x).le_opNorm w).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)))
  have h₃ : M' * ‖w‖ < 1 / 16 := by
    have h₄ : ‖w‖ < (16 * M')⁻¹ := hw.trans_le (min_le_right _ _)
    refine (mul_lt_mul_of_pos_left h₄ hM'0).trans_eq ?_
    field_simp
  refine h₂.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) h₃)
  rw [hM']
  linarith

end TubeData

end Novikov.WallSurgery.Tori
