module

public import Novikov.WallSurgery.Immersion.Hirsch
public import Novikov.WallSurgery.Immersion.Smale.Families
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

noncomputable section

open Set Function Filter Metric Module Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C : Type*} [TopologicalSpace C] [CompactSpace C] {r : ℕ∞} {F G : C → E → V} {Ω : Set E}

structure PinchedNear (r : ℕ∞) (F G : C → E → V) (Ω W S : Set E) (H : I → C → E → V) : Prop where
  family : ImmersionFamily r (fun q : I × C => H q.1 q.2) Ω
  zero : ∀ c, H 0 c = G c
  outside : ∀ t c, ∀ x ∈ Ω \ W, H t c x = G c x ∧ fderiv ℝ (H t c) x = fderiv ℝ (G c) x
  near : ∃ O, IsOpen O ∧ S ⊆ O ∧ O ⊆ W ∧ O ⊆ Ω ∧ ∀ c, EqOn (H 1 c) (F c) O
  agree : ∀ t c, ∀ x ∈ Ω, G c x = F c x → fderiv ℝ (G c) x = fderiv ℝ (F c) x →
    H t c x = G c x ∧ fderiv ℝ (H t c) x = fderiv ℝ (G c) x
  coefficient : ∀ x, ∃ φ : I → E → ℝ, Smale.SmoothFamily φ univ ∧ φ 0 = 0 ∧
    ∀ᶠ z in 𝓝 x, ∀ t c, H t c z = G c z + φ t z • (F c z - G c z)

omit [ProperSpace E] [CompactSpace C] in
theorem PinchedNear.smoothFamily {W S : Set E} {H : I → C → E → V}
    (h : PinchedNear r F G Ω W S H) (hF : Smale.SmoothFamily F Ω) (hG : Smale.SmoothFamily G Ω) :
    Smale.SmoothFamily (fun q : I × C => H q.1 q.2) Ω := by
  have key : ∀ x ∈ Ω, ∀ q : I × C, ∃ Q : I × C → E → V, Smale.SmoothFamily Q Ω ∧
      ∀ᶠ z in 𝓝 x, ∀ p : I × C, H p.1 p.2 z = Q p z := by
    intro x _ _
    obtain ⟨φ, hφ, -, he⟩ := h.coefficient x
    have hφ' : Smale.SmoothFamily (fun p : I × C => φ p.1) Ω :=
      (hφ.mono (subset_univ Ω)).reindex continuous_fst
    refine ⟨fun p z => G p.2 z + φ p.1 z • (F p.2 z - G p.2 z), ?_,
      he.mono fun z hz p => hz p.1 p.2⟩
    exact (hG.reindex continuous_snd).add
      (hφ'.smul ((hF.reindex continuous_snd).sub (hG.reindex continuous_snd)))
  refine ⟨fun q x hx => ?_, fun m w hw => ?_⟩
  · obtain ⟨Q, hQ, he⟩ := key x hx q
    exact (hQ.contDiffAt q x hx).congr_of_eventuallyEq (he.mono fun z hz => hz q)
  · obtain ⟨Q, hQ, he⟩ := key w.2 hw.2 w.1
    have hev : (fun p : (I × C) × E => iteratedFDeriv ℝ m (H p.1.1 p.1.2) p.2) =ᶠ[𝓝[univ ×ˢ Ω] w]
        fun p => iteratedFDeriv ℝ m (Q p.1) p.2 := by
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      refine (continuous_snd.continuousAt.eventually he.eventually_nhds).mono fun p hp => ?_
      have : H p.1.1 p.1.2 =ᶠ[𝓝 p.2] Q p.1 := hp.mono fun z hz => hz p.1
      exact (this.iteratedFDeriv ℝ m).eq_of_nhds
    exact (hQ.continuousOn m w hw).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hw)

theorem exists_pinch (hF : ImmersionFamily r F Ω) (hG : ImmersionFamily r G Ω)
    (hr : 1 ≤ r) (hΩ : IsOpen Ω) {ν : E → E} (hν : ContDiff ℝ ∞ ν) {Cν δZ : ℝ} (hCν : 0 < Cν)
    (hδZ : 0 < δZ) {Z K W U : Set E} (hK : IsCompact K) (hKa : ∀ y ∈ K, ν y = 0)
    (hZ : ∀ x, x - ν x ∈ K → ‖ν x‖ < δZ → ∀ᶠ z in 𝓝 x, z - ν z ∈ Z)
    (hDν : ∀ x, x - ν x ∈ K → ‖ν x‖ < δZ → ‖fderiv ℝ ν x‖ ≤ Cν)
    (hKΩ : K ⊆ Ω) (hW : IsOpen W) (hKW : K ⊆ W) (hU : IsOpen U) (heq : ∀ c, EqOn (F c) (G c) U)
    (hbd : ∀ y ∈ K, y ∈ closure (Z \ K) → y ∈ U)
    (hv : ∀ c, ∀ y ∈ K, F c y = G c y)
    (hd : ∀ c, ∀ y ∈ K, fderiv ℝ (F c) y = fderiv ℝ (G c) y) :
    ∃ H : I → C → E → V, PinchedNear r F G Ω W K H := by
  classical
  obtain ⟨Kμ, hKμ, hKμb⟩ := exists_norm_fderiv_radialCutoff_le (E := E)
  have hlow0 : ∃ α : ℝ, 0 < α ∧ ∀ y ∈ K, ∀ c, ∀ X ∈ sphere (0 : E) 1,
      α < ‖fderiv ℝ (G c) y X‖ := by
    have hS : IsCompact (K ×ˢ ((univ : Set C) ×ˢ sphere (0 : E) 1)) :=
      hK.prod (isCompact_univ.prod (isCompact_sphere _ _))
    have hcont : ContinuousOn (fun q : E × C × E => ‖fderiv ℝ (G q.2.1) q.1 q.2.2‖)
        (K ×ˢ ((univ : Set C) ×ˢ sphere (0 : E) 1)) := by
      refine fun q hq => ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun q : E × C × E => fderiv ℝ (G q.2.1) q.1) q :=
        (hG.continuousAt_fderiv hΩ q.2.1 (hKΩ hq.1)).comp_of_eq
          (f := fun q : E × C × E => (q.2.1, q.1)) (by fun_prop) rfl
      exact (h1.clm_apply (continuous_snd.comp continuous_snd).continuousAt).norm
    have hpos : ∀ q ∈ K ×ˢ ((univ : Set C) ×ˢ sphere (0 : E) 1),
        0 < ‖fderiv ℝ (G q.2.1) q.1 q.2.2‖ := by
      rintro ⟨y, c, X⟩ ⟨hy, -, hX⟩
      have hX0 : X ≠ 0 := by
        rintro rfl
        simp at hX
      exact norm_pos_iff.2 ((map_ne_zero_iff _ (hG.injective_fderiv c y (hKΩ hy))).2 hX0)
    obtain ⟨α, hα, hle⟩ := hS.exists_forall_le' hcont hpos
    exact ⟨α / 2, half_pos hα, fun y hy c X hX =>
      (half_lt_self hα).trans_le (hle (y, c, X) ⟨hy, mem_univ _, hX⟩)⟩
  obtain ⟨α, hα, hlowK⟩ := hlow0
  set ε : ℝ := min (α / 4) (α / (2 * (Kμ * Cν))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  set good : Set E := {x | x ∈ Ω ∧ x ∈ W ∧ (∀ c, ∀ X ∈ sphere (0 : E) 1,
      α < ‖fderiv ℝ (G c) x X‖) ∧ ∀ c, ‖fderiv ℝ (F c) x - fderiv ℝ (G c) x‖ < ε} with hgood
  have hgoodK : K ⊆ interior good := by
    intro y hy
    rw [mem_interior_iff_mem_nhds]
    have hlow : ∀ᶠ x in 𝓝 y, ∀ q ∈ (univ : Set C) ×ˢ sphere (0 : E) 1,
        α < ‖fderiv ℝ (G q.1) x q.2‖ := by
      refine (isCompact_univ.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually
        fun q hq => ?_
      have h1 : ContinuousAt (fun z : E × C × E => fderiv ℝ (G z.2.1) z.1) (y, q) :=
        (hG.continuousAt_fderiv hΩ q.1 (hKΩ hy)).comp_of_eq
          (f := fun z : E × C × E => (z.2.1, z.1)) (by fun_prop) rfl
      have h2 : ContinuousAt (fun z : E × C × E => ‖fderiv ℝ (G z.2.1) z.1 z.2.2‖) (y, q) :=
        (h1.clm_apply (continuous_snd.comp continuous_snd).continuousAt).norm
      exact h2.eventually_const_lt (hlowK y hy q.1 q.2 hq.2)
    have hder := eventually_norm_fderiv_sub_lt hF hG hΩ (hKΩ hy) (fun c => hd c y hy) hε0
    filter_upwards [hΩ.mem_nhds (hKΩ hy), hW.mem_nhds (hKW hy), hlow, hder] with x h1 h2 h3 h4
    exact ⟨h1, h2, fun c X hX => h3 (c, X) ⟨mem_univ _, hX⟩, h4⟩
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := hK.exists_cthickening_subset_open isOpen_interior hgoodK
  set B : Set E := K ∩ closure (Z \ K) with hB
  have hBc : IsCompact B := hK.inter_right isClosed_closure
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := hBc.exists_cthickening_subset_open hU fun y hy => hbd y hy.1 hy.2
  set δ : ℝ := min (min δ₁ δ₂) (δZ / 2) with hδdef
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos hδZ)
  have hδ1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδZ' : δ < δZ := (min_le_right _ _).trans_lt (half_lt_self hδZ)
  set π : E → E := fun x => x - ν x with hπ
  have hπc : Continuous π := continuous_id.sub hν.continuous
  have hπdist : ∀ x, dist x (π x) = ‖ν x‖ := fun x => by
    rw [dist_eq_norm, hπ, sub_sub_cancel]
  set μ : E → ℝ := fun x => radialCutoff 0 δ (ν x) with hμdef
  have hνr : ContDiff ℝ (r : ℕ∞ω) ν := hν.of_le (mod_cast le_top)
  have hν1 : ContDiff ℝ 1 ν := hν.of_le (mod_cast le_top)
  have hμ : ContDiff ℝ (r : ℕ∞ω) μ := (contDiff_radialCutoff (p := (0 : E)) hδ).comp hνr
  have hμ1 : ContDiff ℝ 1 μ := (contDiff_radialCutoff (p := (0 : E)) hδ (n := 1)).comp hν1
  have hμd : ∀ x, DifferentiableAt ℝ μ x := fun x => (hμ1.differentiable one_ne_zero) x
  have hμc : Continuous (fderiv ℝ μ) := hμ1.continuous_fderiv one_ne_zero
  have hμ01 : ∀ x, μ x ∈ Icc (0 : ℝ) 1 := fun x => radialStep_mem_Icc _
  have hμb : ∀ x Y, ‖fderiv ℝ ν x‖ ≤ Cν → ‖fderiv ℝ μ x Y‖ ≤ Kμ * Cν / δ * ‖Y‖ := by
    intro x Y hx
    have h2 : HasFDerivAt μ
        ((fderiv ℝ (radialCutoff (0 : E) δ) (ν x)).comp (fderiv ℝ ν x)) x :=
      (((contDiff_radialCutoff (p := (0 : E)) hδ (n := 1)).differentiable
        one_ne_zero) _).hasFDerivAt.comp x ((hν1.differentiable one_ne_zero) x).hasFDerivAt
    rw [h2.fderiv, ContinuousLinearMap.comp_apply, show Kμ * Cν / δ * ‖Y‖ =
      Kμ / δ * (Cν * ‖Y‖) by ring]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (hKμb 0 δ hδ _) _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hx Y) (by positivity))
  set H : I → C → E → V := fun t c x =>
    G c x + (if π x ∈ K then (t : ℝ) * (1 - μ x) else 0) • (F c x - G c x) with hH
  set Q : I → C → E → V := fun t c x => G c x + ((t : ℝ) * (1 - μ x)) • (F c x - G c x) with hQ
  have htube : ∀ x, ‖ν x‖ ≤ δ → π x ∈ K → closedBall (π x) δ ⊆ good ∧ x ∈ closedBall (π x) δ :=
    by
    intro x hx hxK
    refine ⟨fun z hz => interior_subset (hsub₁ ?_), ?_⟩
    · exact mem_cthickening_of_dist_le z (π x) δ₁ K hxK
        ((mem_closedBall.1 hz).trans hδ1)
    · rw [mem_closedBall, hπdist]
      exact hx
  have hfar : ∀ x, δ < ‖ν x‖ → ∀ᶠ z in 𝓝 x, μ z = 1 := by
    intro x hx
    have hopen : IsOpen {z : E | δ < ‖ν z‖} := isOpen_lt continuous_const hν.continuous.norm
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact radialCutoff_eq_one hδ (by rw [sub_zero]; exact le_of_lt hz)
  have hdich : ∀ x, (∀ᶠ z in 𝓝 x, ∀ t c, H t c z = G c z) ∨
      (‖ν x‖ ≤ δ ∧ π x ∈ K ∧ ∀ᶠ z in 𝓝 x, ∀ t c, H t c z = Q t c z) := by
    intro x
    by_cases hx : δ < ‖ν x‖
    · refine Or.inl ((hfar x hx).mono fun z hz t c => ?_)
      simp [hH, hz]
    by_cases hxK : π x ∈ K
    swap
    · refine Or.inl ?_
      filter_upwards [hπc.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK)]
        with z hz t c
      have hz' : π z ∉ K := hz
      simp [hH, hz']
    by_cases hxB : π x ∈ closure (Z \ K)
    · have hxU : x ∈ U := by
        refine hsub₂ (mem_cthickening_of_dist_le x (π x) δ₂ B ⟨hxK, hxB⟩ ?_)
        rw [hπdist]
        exact (not_lt.1 hx).trans hδ2
      refine Or.inl ?_
      filter_upwards [hU.mem_nhds hxU] with z hz t c
      simp [hH, heq c hz]
    · refine Or.inr ⟨not_lt.1 hx, hxK, ?_⟩
      have hN : (closure (Z \ K))ᶜ ∈ 𝓝 (π x) := isClosed_closure.isOpen_compl.mem_nhds hxB
      filter_upwards [hπc.continuousAt.preimage_mem_nhds hN,
        hZ x hxK ((not_lt.1 hx).trans_lt hδZ')] with z hz hzZ t c
      have hz' : π z ∈ K := by_contra fun h => hz (subset_closure ⟨hzZ, h⟩)
      simp [hH, hQ, hz']
  have hQd : ∀ t c, ∀ x ∈ Ω, HasFDerivAt (Q t c) (fderiv ℝ (G c) x +
      (((t : ℝ) * (1 - μ x)) • (fderiv ℝ (F c) x - fderiv ℝ (G c) x) +
        ((t : ℝ) • -fderiv ℝ μ x).smulRight (F c x - G c x))) x := by
    intro t c x hx
    have hFx := (hF.differentiableAt hr hΩ c hx).hasFDerivAt
    have hGx := (hG.differentiableAt hr hΩ c hx).hasFDerivAt
    have hcoef : HasFDerivAt (fun y => (t : ℝ) * (1 - μ y)) ((t : ℝ) • -fderiv ℝ μ x) x :=
      ((hμd x).hasFDerivAt.const_sub 1).const_mul (t : ℝ)
    exact hGx.add (hcoef.smul (hFx.sub hGx))
  have hinjQ : ∀ (t : I) c x, ‖ν x‖ ≤ δ → π x ∈ K → x ∈ Ω →
      Injective (fderiv ℝ (Q t c) x) := by
    intro t c x hx hxK hxΩ
    have hconv : fderiv ℝ (Q t c) x =
        (1 - (t : ℝ)) • fderiv ℝ (G c) x + (t : ℝ) • fderiv ℝ (Q 1 c) x := by
      rw [(hQd t c x hxΩ).fderiv, (hQd 1 c x hxΩ).fderiv]
      ext X
      simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
        neg_apply, Set.Icc.coe_one, one_mul, one_smul, smul_eq_mul]
      module
    rw [hconv]
    refine injective_convex_of_norm_sub_lt (fun X hX => ?_) t.2
    obtain ⟨hball, hxball⟩ := htube x hx hxK
    have hxg := hball hxball
    set Y : E := ‖X‖⁻¹ • X with hY
    have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX
    have hYn : ‖Y‖ = 1 := by
      rw [hY, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hXn.ne']
    have hYs : Y ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.2 hYn
    have hXY : X = ‖X‖ • Y := by rw [hY, smul_inv_smul₀ hXn.ne']
    have hunit : ‖fderiv ℝ (Q 1 c) x Y - fderiv ℝ (G c) x Y‖ < ‖fderiv ℝ (G c) x Y‖ := by
      refine lt_of_le_of_lt ?_ (hxg.2.2.1 c Y hYs)
      have hval : ‖F c x - G c x‖ ≤ α / (2 * (Kμ * Cν)) * δ := by
        have hmv := (convex_closedBall (π x) δ).norm_image_sub_le_of_norm_fderiv_le
          (f := F c - G c) (C := α / (2 * (Kμ * Cν)))
          (fun z hz => (hF.differentiableAt hr hΩ c (hball hz).1).sub
            (hG.differentiableAt hr hΩ c (hball hz).1))
          (fun z hz => by
            rw [fderiv_sub (hF.differentiableAt hr hΩ c (hball hz).1)
              (hG.differentiableAt hr hΩ c (hball hz).1)]
            exact ((hball hz).2.2.2 c).le.trans (min_le_right _ _))
          (mem_closedBall_self hδ.le) hxball
        simp only [Pi.sub_apply, hv c _ hxK, sub_self, sub_zero] at hmv
        refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← dist_eq_norm, hπdist]
        exact hx
      have h1 : ‖(1 - μ x) • (fderiv ℝ (F c) x Y - fderiv ℝ (G c) x Y)‖ ≤ α / 4 := by
        have hμx : ‖1 - μ x‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (sub_nonneg.2 (hμ01 x).2)]
          exact sub_le_self _ (hμ01 x).1
        have hop : ‖fderiv ℝ (F c) x Y - fderiv ℝ (G c) x Y‖ ≤ α / 4 := by
          have := (fderiv ℝ (F c) x - fderiv ℝ (G c) x).le_opNorm Y
          rw [hYn, mul_one, sub_apply] at this
          exact this.trans ((hxg.2.2.2 c).le.trans (min_le_left _ _))
        rw [norm_smul]
        exact (mul_le_mul hμx hop (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have h2 : ‖(-fderiv ℝ μ x Y) • (F c x - G c x)‖ ≤ α / 2 := by
        have hμY : ‖-fderiv ℝ μ x Y‖ ≤ Kμ * Cν / δ := by
          rw [norm_neg]
          simpa [hYn] using hμb x Y (hDν x hxK (hx.trans_lt hδZ'))
        rw [norm_smul]
        refine (mul_le_mul hμY hval (norm_nonneg _) (by positivity)).trans_eq ?_
        field_simp
      have heq' : fderiv ℝ (Q 1 c) x Y - fderiv ℝ (G c) x Y =
          (1 - μ x) • (fderiv ℝ (F c) x Y - fderiv ℝ (G c) x Y) +
            (-fderiv ℝ μ x Y) • (F c x - G c x) := by
        rw [(hQd 1 c x hxΩ).fderiv]
        simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
          neg_apply, Set.Icc.coe_one, one_mul, one_smul, add_sub_cancel_left]
      rw [heq']
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by linarith))
    have hscale : ∀ L : E →L[ℝ] V, L X = ‖X‖ • L Y := fun L => by
      rw [← map_smul, ← hXY]
    rw [hscale (fderiv ℝ (Q 1 c) x), hscale (fderiv ℝ (G c) x), ← smul_sub, norm_smul,
      norm_smul]
    exact mul_lt_mul_of_pos_left hunit (by rwa [norm_norm])
  have hΩx : ∀ x, ‖ν x‖ ≤ δ → π x ∈ K → x ∈ Ω := fun x hx hxK =>
    ((htube x hx hxK).1 (htube x hx hxK).2).1
  have hev : ∀ t c x, (∀ᶠ z in 𝓝 x, ∀ t c, H t c z = G c z) → H t c =ᶠ[𝓝 x] G c :=
    fun t c x h => h.mono fun z hz => hz t c
  have hev' : ∀ t c x, (∀ᶠ z in 𝓝 x, ∀ t c, H t c z = Q t c z) → H t c =ᶠ[𝓝 x] Q t c :=
    fun t c x h => h.mono fun z hz => hz t c
  have hproj : Continuous (fun q : (I × C) × E => (q.1.2, q.2)) := by fun_prop
  have hmaps : MapsTo (fun q : (I × C) × E => (q.1.2, q.2)) (univ ×ˢ Ω) (univ ×ˢ Ω) :=
    fun q hq => ⟨mem_univ _, hq.2⟩
  have hFv := hF.continuousOn.comp hproj.continuousOn hmaps
  have hGv := hG.continuousOn.comp hproj.continuousOn hmaps
  have hFdv := hF.continuousOn_fderiv.comp hproj.continuousOn hmaps
  have hGdv := hG.continuousOn_fderiv.comp hproj.continuousOn hmaps
  have ht : Continuous (fun q : (I × C) × E => (q.1.1 : ℝ)) := by fun_prop
  have hcoef : Continuous (fun q : (I × C) × E => (q.1.1 : ℝ) * (1 - μ q.2)) :=
    ht.mul (continuous_const.sub (hμ.continuous.comp continuous_snd))
  have hQv : ContinuousOn (fun q : (I × C) × E => Q q.1.1 q.1.2 q.2) (univ ×ˢ Ω) :=
    hGv.add (hcoef.continuousOn.smul (hFv.sub hGv))
  have hQdv : ContinuousOn (fun q : (I × C) × E => fderiv ℝ (Q q.1.1 q.1.2) q.2)
      (univ ×ˢ Ω) := by
    have hcov : Continuous (fun q : (I × C) × E => (q.1.1 : ℝ) • -fderiv ℝ μ q.2) :=
      ht.smul (hμc.comp continuous_snd).neg
    have hsum := hGdv.add ((hcoef.continuousOn.smul (hFdv.sub hGdv)).add
      (((ContinuousLinearMap.smulRightL ℝ E V).continuous.comp hcov).continuousOn.clm_apply
        (hFv.sub hGv)))
    exact hsum.congr fun q hq => (hQd q.1.1 q.1.2 q.2 hq.2).fderiv
  have hopen : IsOpen ((univ : Set (I × C)) ×ˢ Ω) := isOpen_univ.prod hΩ
  have hfam : ImmersionFamily r (fun q : I × C => H q.1 q.2) Ω := by
    refine ⟨fun q x hx => ?_, fun q x hx => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · refine ContDiffAt.contDiffWithinAt ?_
      rcases hdich x with h | ⟨-, -, h⟩
      · exact ((hG.contDiffOn q.2).contDiffAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq
          (hev q.1 q.2 x h)
      · have hQs : ContDiffOn ℝ r (Q q.1 q.2) Ω :=
          (hG.contDiffOn q.2).add ((contDiffOn_const.mul (contDiffOn_const.sub hμ.contDiffOn)).smul
            ((hF.contDiffOn q.2).sub (hG.contDiffOn q.2)))
        exact (hQs.contDiffAt (hΩ.mem_nhds hx)).congr_of_eventuallyEq (hev' q.1 q.2 x h)
    · rcases hdich x with h | ⟨h1, h2, h⟩
      · rw [(hev q.1 q.2 x h).fderiv_eq]
        exact hG.injective_fderiv q.2 x hx
      · rw [(hev' q.1 q.2 x h).fderiv_eq]
        exact hinjQ q.1 q.2 x h1 h2 hx
    · have hw' : univ ×ˢ Ω ∈ 𝓝 w := hopen.mem_nhds hw
      refine ContinuousAt.continuousWithinAt ?_
      rcases hdich w.2 with h | ⟨-, -, h⟩
      · refine (hGv.continuousAt hw').congr ?_
        filter_upwards [continuous_snd.continuousAt.eventually h] with z hz
        exact (hz z.1.1 z.1.2).symm
      · refine (hQv.continuousAt hw').congr ?_
        filter_upwards [continuous_snd.continuousAt.eventually h] with z hz
        exact (hz z.1.1 z.1.2).symm
    · have hw' : univ ×ˢ Ω ∈ 𝓝 w := hopen.mem_nhds hw
      refine ContinuousAt.continuousWithinAt ?_
      rcases hdich w.2 with h | ⟨-, -, h⟩
      · refine (hGdv.continuousAt hw').congr ?_
        filter_upwards [continuous_snd.continuousAt.eventually h.eventually_nhds] with z hz
        exact (hev z.1.1 z.1.2 z.2 hz).fderiv_eq.symm
      · refine (hQdv.continuousAt hw').congr ?_
        filter_upwards [continuous_snd.continuousAt.eventually h.eventually_nhds] with z hz
        exact (hev' z.1.1 z.1.2 z.2 hz).fderiv_eq.symm
  have hcoefficient : ∀ x, ∃ φ : I → E → ℝ, Smale.SmoothFamily φ univ ∧ φ 0 = 0 ∧
      ∀ᶠ z in 𝓝 x, ∀ t c, H t c z = G c z + φ t z • (F c z - G c z) := by
    intro x
    rcases hdich x with h | ⟨-, -, h⟩
    · refine ⟨0, Smale.SmoothFamily.of_contDiff contDiff_const, rfl, h.mono fun z hz t c => ?_⟩
      simp [hz t c]
    · have hμs : ContDiff ℝ ∞ μ := (contDiff_radialCutoff (p := (0 : E)) hδ (n := ⊤)).comp hν
      refine ⟨fun t z => (t : ℝ) * (1 - μ z), ?_, ?_, h⟩
      · exact (Smale.SmoothFamily.param (continuous_subtype_val : Continuous fun t : I => (t : ℝ))).mul
          (Smale.SmoothFamily.of_contDiff (contDiff_const.sub hμs))
      · funext z
        simp
  refine ⟨H, hfam, fun c => ?_, fun t c x hx => ?_, ?_, fun t c x hx hvx hdx => ?_,
    hcoefficient⟩
  · funext x
    simp [hH]
  · have hxW : x ∉ W := hx.2
    have h : ∀ᶠ z in 𝓝 x, ∀ t c, H t c z = G c z := by
      rcases hdich x with h | ⟨h1, h2, -⟩
      · exact h
      · exact absurd ((htube x h1 h2).1 (htube x h1 h2).2).2.1 hxW
    exact ⟨(hev t c x h).eq_of_nhds, (hev t c x h).fderiv_eq⟩
  · set O : Set E := {x | ‖ν x‖ < δ / 3 ∧ π x ∈ K} with hO
    have hOK : K ⊆ interior (O ∪ {x | x ∈ U ∧ ‖ν x‖ < δ / 3}) ∩ (W ∩ Ω) := by
      intro y hy
      refine ⟨mem_interior_iff_mem_nhds.2 ?_, hKW hy, hKΩ hy⟩
      have hπy : π y = y := by
        change y - ν y = y
        rw [hKa y hy, sub_zero]
      have hsmall : ∀ᶠ x in 𝓝 y, ‖ν x‖ < δ / 3 := by
        refine hν.continuous.norm.continuousAt.eventually_lt_const ?_
        change ‖ν y‖ < δ / 3
        rw [hKa y hy, norm_zero]
        positivity
      by_cases hyB : y ∈ closure (Z \ K)
      · filter_upwards [hsmall, hU.mem_nhds (hbd y hy hyB)] with x h1 h2
        exact Or.inr ⟨h2, h1⟩
      · have hN : (closure (Z \ K))ᶜ ∈ 𝓝 (π y) :=
          isClosed_closure.isOpen_compl.mem_nhds (by rwa [hπy])
        have hyZ := hZ y (by
          change π y ∈ K
          rwa [hπy]) (by rw [hKa y hy, norm_zero]; exact hδZ)
        filter_upwards [hsmall, hπc.continuousAt.preimage_mem_nhds hN, hyZ] with x h1 h2 h3
        exact Or.inl ⟨h1, by_contra fun h => h2 (subset_closure ⟨h3, h⟩)⟩
    refine ⟨interior (O ∪ {x | x ∈ U ∧ ‖ν x‖ < δ / 3}) ∩ (W ∩ Ω),
      isOpen_interior.inter (hW.inter hΩ), hOK, fun x hx => hx.2.1, fun x hx => hx.2.2,
      fun c x hx => ?_⟩
    have hH1 : ‖ν x‖ < δ / 3 → π x ∈ K → H 1 c x = F c x := by
      intro h1 h2
      have hμ0 : μ x = 0 := radialCutoff_eq_zero hδ (by rw [sub_zero]; exact h1.le)
      simp [hH, h2, hμ0]
    rcases interior_subset hx.1 with h | h
    · exact hH1 h.1 h.2
    · simp [hH, heq c h.1]
  · rcases hdich x with h | ⟨-, -, h⟩
    · exact ⟨(hev t c x h).eq_of_nhds, (hev t c x h).fderiv_eq⟩
    · rw [(hev' t c x h).eq_of_nhds, (hev' t c x h).fderiv_eq, (hQd t c x hx).fderiv, ← hvx,
        ← hdx]
      refine ⟨by simp [hQ, ← hvx], ?_⟩
      simp

theorem exists_pinch_face (hF : ImmersionFamily r F Ω) (hG : ImmersionFamily r G Ω)
    (hr : 1 ≤ r) (hΩ : IsOpen Ω) (P : E →L[ℝ] E) (hPP : ∀ z, P (P z) = P z)
    (hP1 : ∀ z, ‖P z‖ ≤ ‖z‖) (a : E) {K W U : Set E} (hK : IsCompact K)
    (hKa : ∀ y ∈ K, P (y - a) = 0) (hKΩ : K ⊆ Ω) (hW : IsOpen W) (hKW : K ⊆ W)
    (hU : IsOpen U) (heq : ∀ c, EqOn (F c) (G c) U)
    (hbd : ∀ y ∈ K, y ∈ closure {z | P (z - a) = 0 ∧ z ∉ K} → y ∈ U)
    (hv : ∀ c, ∀ y ∈ K, F c y = G c y)
    (hd : ∀ c, ∀ y ∈ K, fderiv ℝ (F c) y = fderiv ℝ (G c) y) :
    ∃ H : I → C → E → V, PinchedNear r F G Ω W K H := by
  have hplane : ∀ x, P (x - P (x - a) - a) = 0 := fun x => by
    have : x - P (x - a) - a = (x - a) - P (x - a) := by abel
    rw [this, map_sub, hPP, sub_self]
  have hνd : ∀ x, HasFDerivAt (fun z => P (z - a)) P x := fun x =>
    P.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  exact exists_pinch hF hG hr hΩ (ν := fun z => P (z - a))
    (P.contDiff.comp (contDiff_id.sub contDiff_const)) (Cν := 1) (δZ := 1) one_pos one_pos
    (Z := {z | P (z - a) = 0}) hK hKa
    (fun x _ _ => Filter.Eventually.of_forall fun z => hplane z)
    (fun x _ _ => by
      rw [(hνd x).fderiv]
      exact P.opNorm_le_bound zero_le_one fun z => (hP1 z).trans_eq (one_mul _).symm)
    hKΩ hW hKW hU heq (fun y hy h => hbd y hy h) hv hd

def concatFamily (H K : I → C → E → V) : I → C → E → V := fun t c =>
  if (t : ℝ) ≤ 1 / 2 then H (projIcc 0 1 zero_le_one (2 * t)) c
  else K (projIcc 0 1 zero_le_one (2 * t - 1)) c

omit [ProperSpace E] [CompactSpace C] in
theorem ImmersionFamily.concat {H K : I → C → E → V}
    (hH : ImmersionFamily r (fun q : I × C => H q.1 q.2) Ω)
    (hK : ImmersionFamily r (fun q : I × C => K q.1 q.2) Ω) (hΩ : IsOpen Ω)
    (hjoin : ∀ c, EqOn (H 1 c) (K 0 c) Ω) :
    ImmersionFamily r (fun q : I × C => concatFamily H K q.1 q.2) Ω := by
  have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have e0 : projIcc (0 : ℝ) 1 zero_le_one (1 - 1) = 0 := by rw [sub_self]; exact projIcc_left _
  have hjoind : ∀ c, ∀ x ∈ Ω, fderiv ℝ (H 1 c) x = fderiv ℝ (K 0 c) x := fun c x hx =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (hjoin c))
  set s : Set ((I × C) × E) := univ ×ˢ Ω with hs
  set p : (I × C) × E → Prop := fun w => (w.1.1 : ℝ) ≤ 1 / 2 with hp
  have hpc : Continuous fun w : (I × C) × E => (w.1.1 : ℝ) := by fun_prop
  set α : (I × C) × E → (I × C) × E := fun w =>
    ((projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ)), w.1.2), w.2) with hα
  set β : (I × C) × E → (I × C) × E := fun w =>
    ((projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ) - 1), w.1.2), w.2) with hβ
  have hαc : Continuous α :=
    ((continuous_projIcc.comp (continuous_const.mul hpc)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  have hβc : Continuous β :=
    ((continuous_projIcc.comp ((continuous_const.mul hpc).sub continuous_const)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  have hαm : MapsTo α s s := fun w hw => ⟨mem_univ _, hw.2⟩
  have hβm : MapsTo β s s := fun w hw => ⟨mem_univ _, hw.2⟩
  have hfr : ∀ w ∈ s ∩ frontier {w | p w}, (w.1.1 : ℝ) = 1 / 2 := fun w hw =>
    frontier_le_subset_eq hpc continuous_const hw.2
  refine ⟨fun q => ?_, fun q x hx => ?_, ?_, ?_⟩
  · by_cases hq : (q.1 : ℝ) ≤ 1 / 2
    · simp only [concatFamily, ite_eq_left hq]
      exact hH.contDiffOn (projIcc 0 1 zero_le_one (2 * q.1), q.2)
    · simp only [concatFamily, ite_eq_right hq]
      exact hK.contDiffOn (projIcc 0 1 zero_le_one (2 * q.1 - 1), q.2)
  · by_cases hq : (q.1 : ℝ) ≤ 1 / 2
    · simp only [concatFamily, ite_eq_left hq]
      exact hH.injective_fderiv (projIcc 0 1 zero_le_one (2 * q.1), q.2) x hx
    · simp only [concatFamily, ite_eq_right hq]
      exact hK.injective_fderiv (projIcc 0 1 zero_le_one (2 * q.1 - 1), q.2) x hx
  · have h : ContinuousOn (fun w => if p w then H (α w).1.1 (α w).1.2 (α w).2
        else K (β w).1.1 (β w).1.2 (β w).2) s := by
      refine ContinuousOn.if (fun w hw => ?_)
        ((hH.continuousOn.comp hαc.continuousOn hαm).mono inter_subset_left)
        ((hK.continuousOn.comp hβc.continuousOn hβm).mono inter_subset_left)
      have he := hfr w hw
      simp only [hα, hβ, he, h2, e1, e0]
      exact hjoin w.1.2 hw.1.2
    refine h.congr fun w _ => ?_
    by_cases hq : (w.1.1 : ℝ) ≤ 1 / 2
    · simp only [concatFamily, hp, hα, ite_eq_left hq]
    · simp only [concatFamily, hp, hβ, ite_eq_right hq]
  · have h : ContinuousOn (fun w => if p w then fderiv ℝ (H (α w).1.1 (α w).1.2) (α w).2
        else fderiv ℝ (K (β w).1.1 (β w).1.2) (β w).2) s := by
      refine ContinuousOn.if (fun w hw => ?_)
        ((hH.continuousOn_fderiv.comp hαc.continuousOn hαm).mono inter_subset_left)
        ((hK.continuousOn_fderiv.comp hβc.continuousOn hβm).mono inter_subset_left)
      have he := hfr w hw
      simp only [hα, hβ, he, h2, e1, e0]
      exact hjoind w.1.2 w.2 hw.1.2
    refine h.congr fun w _ => ?_
    by_cases hq : (w.1.1 : ℝ) ≤ 1 / 2
    · simp only [concatFamily, hp, hα, ite_eq_left hq]
    · simp only [concatFamily, hp, hβ, ite_eq_right hq]

omit [NormedSpace ℝ V] [ProperSpace E] in
theorem smoothFamily_ite {Z X W : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] {F G : Z → X → W} {s : Set X}
    (hF : Smale.SmoothFamily F s) (hG : Smale.SmoothFamily G s) {τ : Z → ℝ} {c : ℝ}
    (hτ : Continuous τ) (h : ∀ z, τ z = c → F z = G z) :
    Smale.SmoothFamily (fun z x => if τ z ≤ c then F z x else G z x) s := by
  refine ⟨fun z x hx => ?_, fun m => ?_⟩
  · by_cases hz : τ z ≤ c
    · simp only [ite_eq_left hz]
      exact hF.contDiffAt z x hx
    · simp only [ite_eq_right hz]
      exact hG.contDiffAt z x hx
  · have hc : ContinuousOn (fun q : Z × X => if τ q.1 ≤ c then iteratedFDeriv ℝ m (F q.1) q.2
        else iteratedFDeriv ℝ m (G q.1) q.2) (univ ×ˢ s) := by
      refine ContinuousOn.if (fun q hq => ?_) ((hF.continuousOn m).mono inter_subset_left)
        ((hG.continuousOn m).mono inter_subset_left)
      rw [h q.1 (frontier_le_subset_eq (hτ.comp continuous_fst) continuous_const hq.2)]
    refine hc.congr fun q _ => ?_
    by_cases hz : τ q.1 ≤ c
    · simp only [ite_eq_left hz]
    · simp only [ite_eq_right hz]

omit [ProperSpace E] [CompactSpace C] in
theorem PinchedNear.trans {W S₁ S₂ : Set E} {H K : I → C → E → V} (hΩ : IsOpen Ω)
    (hH : PinchedNear r F G Ω W S₁ H) (hK : PinchedNear r F (H 1) Ω W S₂ K) :
    PinchedNear r F G Ω W (S₁ ∪ S₂) (concatFamily H K) := by
  have hjoin : ∀ c, H 1 c = K 0 c := fun c => (hK.zero c).symm
  have h1 : concatFamily H K 1 = K 1 := by
    funext c
    have : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_right this, show (2 : ℝ) * ((1 : I) : ℝ) - 1 = 1 by norm_num]
    exact congrArg (fun t => K t c) (projIcc_right _)
  have h0 : ∀ c, concatFamily H K 0 c = H 0 c := fun c => by
    have : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [ite_eq_left this, show (2 : ℝ) * ((0 : I) : ℝ) = 0 by norm_num]
    exact congrArg (fun t => H t c) (projIcc_left _)
  have hpiece : ∀ (t : I) (c : C), (∃ u, concatFamily H K t c = H u c) ∨
      ∃ u, concatFamily H K t c = K u c := fun t c => by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact Or.inl ⟨_, ite_eq_left ht⟩
    · exact Or.inr ⟨_, ite_eq_right ht⟩
  have hcoefficient : ∀ x, ∃ φ : I → E → ℝ, Smale.SmoothFamily φ univ ∧ φ 0 = 0 ∧
      ∀ᶠ z in 𝓝 x, ∀ t c, concatFamily H K t c z = G c z + φ t z • (F c z - G c z) := by
    intro x
    obtain ⟨φ, hφ, hφ0, heφ⟩ := hH.coefficient x
    obtain ⟨ψ, hψ, hψ0, heψ⟩ := hK.coefficient x
    set α : I → E → ℝ := fun t z => φ (projIcc 0 1 zero_le_one (2 * t)) z with hα
    set β : I → E → ℝ := fun t z =>
      φ 1 z + ψ (projIcc 0 1 zero_le_one (2 * t - 1)) z * (1 - φ 1 z) with hβ
    refine ⟨fun t z => if (t : ℝ) ≤ 1 / 2 then α t z else β t z, ?_, ?_, ?_⟩
    · have hαs : Smale.SmoothFamily α univ :=
        hφ.reindex (continuous_projIcc.comp (continuous_const.mul continuous_subtype_val))
      have hφ1 : Smale.SmoothFamily (fun _ : I => φ 1) univ :=
        hφ.reindex (φ := fun _ : I => (1 : I)) continuous_const
      have hβs : Smale.SmoothFamily β univ :=
        hφ1.add ((hψ.reindex (continuous_projIcc.comp
          ((continuous_const.mul continuous_subtype_val).sub continuous_const))).mul
          ((Smale.SmoothFamily.of_contDiff contDiff_const).sub hφ1))
      refine smoothFamily_ite hαs hβs (continuous_subtype_val) fun t ht => ?_
      funext z
      have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * t) = 1 := by
        rw [ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
        exact projIcc_right _
      have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1) = 0 := by
        rw [ht, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
        exact projIcc_left _
      simp [hα, hβ, h1, h2, hψ0]
    · funext z
      have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by
        rw [show (2 : ℝ) * ((0 : I) : ℝ) = 0 by norm_num]
        exact projIcc_left _
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then α 0 z else β 0 z) = 0
      rw [ite_eq_left h0]
      change φ (projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ))) z = 0
      rw [h1, hφ0]
      rfl
    · filter_upwards [heφ, heψ] with z h1 h2 t c
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · simp only [concatFamily, ite_eq_left ht, hα]
        exact h1 _ c
      · simp only [concatFamily, ite_eq_right ht, hβ]
        rw [h2, h1]
        module
  refine ⟨hH.family.concat hK.family hΩ fun c x _ => congrFun (hjoin c) x,
    fun c => (h0 c).trans (hH.zero c), fun t c x hx => ?_, ?_, fun t c x hx hv hd => ?_,
    hcoefficient⟩
  · have hHx := hH.outside 1 c x hx
    rcases hpiece t c with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rw [hu]
    · exact hH.outside u c x hx
    · have hKx := hK.outside u c x hx
      exact ⟨hKx.1.trans hHx.1, hKx.2.trans hHx.2⟩
  · obtain ⟨O₁, hO₁, hS₁, hW₁, hΩ₁, he₁⟩ := hH.near
    obtain ⟨O₂, hO₂, hS₂, hW₂, hΩ₂, he₂⟩ := hK.near
    refine ⟨O₁ ∪ O₂, hO₁.union hO₂, union_subset_union hS₁ hS₂, union_subset hW₁ hW₂,
      union_subset hΩ₁ hΩ₂, fun c x hx => ?_⟩
    rw [h1]
    rcases hx with hx | hx
    · have hd : fderiv ℝ (H 1 c) x = fderiv ℝ (F c) x :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hO₁.mem_nhds hx) (he₁ c))
      exact ((hK.agree 1 c x (hΩ₁ hx) (he₁ c hx) hd).1).trans (he₁ c hx)
    · exact he₂ c hx
  · have hu : ∀ u : I, H u c x = G c x ∧ fderiv ℝ (H u c) x = fderiv ℝ (G c) x := fun u =>
      hH.agree u c x hx hv hd
    rcases hpiece t c with ⟨u, he⟩ | ⟨u, he⟩ <;> rw [he]
    · exact hu u
    · have hKx := hK.agree u c x hx ((hu 1).1.trans hv) ((hu 1).2.trans hd)
      exact ⟨hKx.1.trans (hu 1).1, hKx.2.trans (hu 1).2⟩

structure PinchFace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  proj : E →L[ℝ] E
  base : E
  carrier : Set E
  proj_proj : ∀ z, proj (proj z) = proj z
  norm_proj_le : ∀ z, ‖proj z‖ ≤ ‖z‖
  isCompact_carrier : IsCompact carrier
  proj_sub_base : ∀ y ∈ carrier, proj (y - base) = 0

def PinchFace.frontier (face : PinchFace E) : Set E :=
  face.carrier ∩ closure {z | face.proj (z - face.base) = 0 ∧ z ∉ face.carrier}

theorem exists_pinch_complex (hF : ImmersionFamily r F Ω) (hG : ImmersionFamily r G Ω)
    (hr : 1 ≤ r) (hΩ : IsOpen Ω) {W : Set E} (hW : IsOpen W) (face : ℕ → PinchFace E) (N : ℕ)
    (hfr : ∀ j < N, (face j).frontier ⊆ ⋃ i < j, (face i).carrier)
    (hKW : ∀ j < N, (face j).carrier ⊆ W) (hKΩ : ∀ j < N, (face j).carrier ⊆ Ω)
    (hv : ∀ j < N, ∀ c, ∀ y ∈ (face j).carrier, F c y = G c y)
    (hd : ∀ j < N, ∀ c, ∀ y ∈ (face j).carrier, fderiv ℝ (F c) y = fderiv ℝ (G c) y) :
    ∃ H : I → C → E → V, PinchedNear r F G Ω W (⋃ j < N, (face j).carrier) H := by
  induction N with
  | zero =>
    have hsnd : MapsTo (fun q : (I × C) × E => (q.1.2, q.2)) (univ ×ˢ Ω) (univ ×ˢ Ω) :=
      fun q hq => ⟨mem_univ _, hq.2⟩
    have hproj : Continuous (fun q : (I × C) × E => (q.1.2, q.2)) := by fun_prop
    refine ⟨fun _ => G, ⟨fun q => hG.contDiffOn q.2, fun q => hG.injective_fderiv q.2,
      hG.continuousOn.comp hproj.continuousOn hsnd,
      hG.continuousOn_fderiv.comp hproj.continuousOn hsnd⟩, fun _ => rfl,
      fun _ _ _ _ => ⟨rfl, rfl⟩, ⟨∅, isOpen_empty, by simp, empty_subset _, empty_subset _,
        fun _ => eqOn_empty _ _⟩, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩,
      fun _ => ⟨0, Smale.SmoothFamily.of_contDiff contDiff_const, rfl,
        Filter.Eventually.of_forall fun z _ c => by simp⟩⟩
  | succ N ih =>
    obtain ⟨H, hH⟩ := ih (fun j hj => hfr j (by omega)) (fun j hj => hKW j (by omega))
      (fun j hj => hKΩ j (by omega)) (fun j hj => hv j (by omega)) (fun j hj => hd j (by omega))
    have h1 : ImmersionFamily r (H 1) Ω := by
      have hm : MapsTo (fun q : C × E => (((1 : I), q.1), q.2)) (univ ×ˢ Ω) (univ ×ˢ Ω) :=
        fun q hq => ⟨mem_univ _, hq.2⟩
      have hc : Continuous (fun q : C × E => (((1 : I), q.1), q.2)) := by fun_prop
      exact ⟨fun c => hH.family.contDiffOn (1, c), fun c => hH.family.injective_fderiv (1, c),
        hH.family.continuousOn.comp hc.continuousOn hm,
        hH.family.continuousOn_fderiv.comp hc.continuousOn hm⟩
    obtain ⟨O, hO, hSO, -, -, heq⟩ := hH.near
    have hNv : ∀ c, ∀ y ∈ (face N).carrier, H 1 c y = F c y ∧
        fderiv ℝ (H 1 c) y = fderiv ℝ (F c) y := fun c y hy => by
      have h := hH.agree 1 c y (hKΩ N (by omega) hy) (hv N (by omega) c y hy).symm
        (hd N (by omega) c y hy).symm
      exact ⟨h.1.trans (hv N (by omega) c y hy).symm, h.2.trans (hd N (by omega) c y hy).symm⟩
    obtain ⟨K, hK⟩ := exists_pinch_face hF h1 hr hΩ (face N).proj (face N).proj_proj
      (face N).norm_proj_le (face N).base (face N).isCompact_carrier (face N).proj_sub_base
      (hKΩ N (by omega)) hW (hKW N (by omega)) hO (fun c => (heq c).symm)
      (fun y hy h => hSO (hfr N (by omega) ⟨hy, h⟩))
      (fun c y hy => (hNv c y hy).1.symm) (fun c y hy => (hNv c y hy).2.symm)
    refine ⟨concatFamily H K, ?_⟩
    have hU : (⋃ j < N + 1, (face j).carrier) = (⋃ j < N, (face j).carrier) ∪ (face N).carrier := by
      exact Set.biUnion_lt_succ _ _
    rw [hU]
    exact hH.trans hΩ hK

end Novikov.WallSurgery
