module

public import Novikov.WallSurgery.Immersion.Smale.Collar
public import Novikov.WallSurgery.Immersion.Smale.Covering
public import Novikov.WallSurgery.Immersion.Smale.Stereo

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ}

theorem inner_normalProjection_range {L : 𝔼 k →L[ℝ] 𝔼 n} (hL : Injective L) (v : 𝔼 n)
    (a : 𝔼 k) : inner ℝ (normalProjection L v) (L a) = (0 : ℝ) := by
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_normalProjection hL, inner_zero_left]

theorem norm_normalProjection_le {L : 𝔼 k →L[ℝ] 𝔼 n} (hL : Injective L) (v : 𝔼 n) :
    ‖normalProjection L v‖ ≤ ‖v‖ := by
  have h0 : inner ℝ (normalProjection L v) (v - normalProjection L v) = (0 : ℝ) := by
    have h : v - normalProjection L v =
        L (Ring.inverse (ContinuousLinearMap.adjoint L ∘L L)
          (ContinuousLinearMap.adjoint L v)) := by
      change v - (v - L (Ring.inverse (ContinuousLinearMap.adjoint L ∘L L)
        (ContinuousLinearMap.adjoint L v))) = _
      rw [sub_sub_cancel]
    rw [h, ← ContinuousLinearMap.adjoint_inner_left, adjoint_normalProjection hL, inner_zero_left]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [add_sub_cancel] at h1
  nlinarith [norm_nonneg (normalProjection L v), norm_nonneg v,
    mul_self_nonneg ‖v - normalProjection L v‖]

theorem norm_normalProjection_apply_le_sub {L : 𝔼 k →L[ℝ] 𝔼 n} (hL : Injective L) (a : 𝔼 k)
    (v : 𝔼 n) : ‖normalProjection L v‖ ≤ ‖L a - v‖ := by
  have h : normalProjection L (L a) = 0 := by
    have h0 : inner ℝ (normalProjection L (L a)) (normalProjection L (L a)) = (0 : ℝ) := by
      conv_lhs =>
        arg 3
        change L a - L (Ring.inverse (ContinuousLinearMap.adjoint L ∘L L)
          (ContinuousLinearMap.adjoint L (L a)))
      rw [inner_sub_right, inner_normalProjection_range hL, inner_normalProjection_range hL,
        sub_self]
    exact inner_self_eq_zero.1 h0
  have h1 := norm_normalProjection_le hL (L a - v)
  rwa [map_sub, h, zero_sub, norm_neg] at h1

theorem normalProjection_ne_zero {L : 𝔼 k →L[ℝ] 𝔼 n} {v : 𝔼 n}
    (hv : v ∉ range L) : normalProjection L v ≠ 0 := fun h =>
  hv ⟨_, (sub_eq_zero.1 h).symm⟩

theorem exists_transport {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (θ : C(I × Z × Disk k, 𝔼 k →L[ℝ] 𝔼 n)) (hθ : ∀ q, Injective (θ q))
    (ν₀ : C(Z × Disk k, 𝔼 n)) (hν : ∀ q, ν₀ q ∉ range (θ (0, q))) :
    ∃ ν : C(I × Z × Disk k, 𝔼 n), (∀ q, ν (0, q) = ν₀ q) ∧
      (∀ t q, ν (t, q) ∉ range (θ (t, q))) ∧
      ∀ q, (∀ t, θ (t, q) = θ (0, q)) → ∀ t, ν (t, q) = ν₀ q := by
  set N : C(I × Z × Disk k, 𝔼 n →L[ℝ] 𝔼 n) :=
    ⟨fun q => normalProjection (θ q), continuous_iff_continuousAt.2 fun q =>
      (contDiffAt_normalProjection (hθ q)).continuousAt.comp θ.continuous.continuousAt⟩ with hN
  let D : C(I, C(Z × Disk k, 𝔼 n →L[ℝ] 𝔼 n)) := N.curry
  have huc : UniformContinuous D := CompactSpace.uniformContinuous_of_continuous D.continuous
  obtain ⟨δ, hδ, hclose⟩ := (Metric.uniformContinuous_iff (α := I)
    (β := C(Z × Disk k, 𝔼 n →L[ℝ] 𝔼 n)) (f := D)).1 huc (1 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM0 : (0 : ℝ) < M := lt_trans (one_div_pos.2 hδ) hM
  have hstep : (M : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hM0 hδ, ← one_div]
    exact hM
  let τ : ℕ → I → I := fun i t => projIcc 0 1 zero_le_one (min (t : ℝ) (i / M))
  have hτ : ∀ i, Continuous (τ i) := fun i =>
    continuous_projIcc.comp (continuous_subtype_val.min continuous_const)
  have hτv : ∀ i t, (τ i t : ℝ) = min (t : ℝ) (i / M) := fun i t => by
    have h : min (t : ℝ) (i / M) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min t.2.1 (by positivity), (min_le_left _ _).trans t.2.2⟩
    simp only [τ, projIcc_of_mem zero_le_one h]
  have hτd : ∀ i t, dist (τ i t) (τ (i + 1) t) < δ := by
    intro i t
    change dist (τ i t : ℝ) (τ (i + 1) t : ℝ) < δ
    rw [hτv, hτv, dist_comm, Real.dist_eq]
    refine lt_of_le_of_lt ?_ hstep
    have h1 : (i : ℝ) / M ≤ ((i + 1 : ℕ) : ℝ) / M := by
      gcongr
      exact_mod_cast Nat.le_succ i
    have h2 : ((i + 1 : ℕ) : ℝ) / M - i / M = (M : ℝ)⁻¹ := by
      push_cast
      ring
    rw [abs_of_nonneg (sub_nonneg.2 (min_le_min le_rfl h1))]
    rcases le_total (t : ℝ) (i / M) with h | h
    · rw [min_eq_left h, min_eq_left (h.trans h1), sub_self]
      exact inv_nonneg.2 hM0.le
    · rw [min_eq_right h]
      linarith [min_le_right (t : ℝ) (((i + 1 : ℕ) : ℝ) / M)]
  have hτ0 : ∀ t, τ 0 t = 0 := fun t => Subtype.ext (by
    rw [hτv, Nat.cast_zero, zero_div, min_eq_right t.2.1, Set.Icc.coe_zero])
  have hτM : ∀ t, τ M t = t := fun t => Subtype.ext (by
    rw [hτv, div_self hM0.ne', min_eq_left t.2.2])
  let T : ℕ → I × Z × Disk k → 𝔼 n := fun i =>
    Nat.rec (motive := fun _ => I × Z × Disk k → 𝔼 n) (fun q => N (0, q.2) (ν₀ q.2))
      (fun i Ti q => N (τ (i + 1) q.1, q.2) (Ti q)) i
  have hT0 : ∀ q, T 0 q = N (0, q.2) (ν₀ q.2) := fun _ => rfl
  have hTs : ∀ i q, T (i + 1) q = N (τ (i + 1) q.1, q.2) (T i q) := fun _ _ => rfl
  have hTc : ∀ i, Continuous (T i) := by
    intro i
    induction i with
    | zero =>
      exact (N.continuous.comp (continuous_const.prodMk continuous_snd)).clm_apply
        (ν₀.continuous.comp continuous_snd)
    | succ i ih =>
      exact (N.continuous.comp (((hτ _).comp continuous_fst).prodMk continuous_snd)).clm_apply ih
  have hTn : ∀ i q, ContinuousLinearMap.adjoint (θ (τ i q.1, q.2)) (T i q) = 0 ∧ T i q ≠ 0 := by
    intro i q
    induction i with
    | zero =>
      rw [hτ0, hT0]
      exact ⟨adjoint_normalProjection (hθ _) _, normalProjection_ne_zero (hν q.2)⟩
    | succ i ih =>
      refine ⟨adjoint_normalProjection (hθ _) _, fun h0 => ?_⟩
      have h1 : dist (D (τ i q.1) q.2) (D (τ (i + 1) q.1) q.2) < 1 / 2 :=
        lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := D (τ i q.1))
          (g := D (τ (i + 1) q.1)) q.2) (hclose (hτd i q.1))
      rw [dist_eq_norm] at h1
      change ‖normalProjection (θ (τ i q.1, q.2)) -
        normalProjection (θ (τ (i + 1) q.1, q.2))‖ < 1 / 2 at h1
      have h2 := (normalProjection (θ (τ i q.1, q.2)) -
        normalProjection (θ (τ (i + 1) q.1, q.2))).le_opNorm (T i q)
      have h3 : normalProjection (θ (τ i q.1, q.2)) (T i q) = T i q :=
        normalProjection_eq_self ih.1
      have h4 : normalProjection (θ (τ (i + 1) q.1, q.2)) (T i q) = 0 := h0
      rw [_root_.sub_apply, h3, h4, sub_zero] at h2
      have h5 : 0 < ‖T i q‖ := norm_pos_iff.2 ih.2
      nlinarith
  let c : Z × Disk k → 𝔼 k := fun q =>
    Ring.inverse (ContinuousLinearMap.adjoint (θ (0, q)) ∘L θ (0, q))
      (ContinuousLinearMap.adjoint (θ (0, q)) (ν₀ q))
  have hsplit : ∀ q, N (0, q) (ν₀ q) + θ (0, q) (c q) = ν₀ q := fun q => sub_add_cancel _ _
  have hc : Continuous c := by
    have h : c = fun q => (θ (0, q)).adjoint.comp (θ (0, q)) |> Ring.inverse
        |> fun A => A ((θ (0, q)).adjoint (ν₀ q)) := rfl
    have hθ0 : Continuous fun q : Z × Disk k => θ (0, q) :=
      θ.continuous.comp (Continuous.prodMk_right 0)
    have hadj : Continuous fun q : Z × Disk k => ContinuousLinearMap.adjoint (θ (0, q)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := 𝔼 k) (F := 𝔼 n)).continuous.comp hθ0
    have hinv : Continuous fun q : Z × Disk k =>
        Ring.inverse (ContinuousLinearMap.adjoint (θ (0, q)) ∘L θ (0, q)) := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      obtain ⟨w, hw⟩ := isUnit_adjoint_comp (hθ (0, q))
      have h1 : ContinuousAt Ring.inverse
          (ContinuousLinearMap.adjoint (θ (0, q)) ∘L θ (0, q)) := by
        rw [← hw]
        exact NormedRing.inverse_continuousAt w
      exact h1.comp (f := fun q : Z × Disk k =>
        ContinuousLinearMap.adjoint (θ (0, q)) ∘L θ (0, q)) (hadj.clm_comp hθ0).continuousAt
    exact hinv.clm_apply (hadj.clm_apply ν₀.continuous)
  let ν : I × Z × Disk k → 𝔼 n := fun q => T M q + θ q (c q.2)
  have hνc : Continuous ν :=
    (hTc M).add (θ.continuous.clm_apply (hc.comp continuous_snd))
  have hconst : ∀ q, (∀ t, θ (t, q) = θ (0, q)) → ∀ t i, T i (t, q) = N (0, q) (ν₀ q) := by
    intro q h t i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hTs, ih]
      change normalProjection (θ (τ (i + 1) t, q)) (normalProjection (θ (0, q)) (ν₀ q)) =
        normalProjection (θ (0, q)) (ν₀ q)
      rw [h]
      exact normalProjection_eq_self (adjoint_normalProjection (hθ _) _)
  refine ⟨⟨ν, hνc⟩, fun q => ?_, fun t q hmem => ?_, fun q h t => ?_⟩
  · change T M (0, q) + θ (0, q) (c q) = ν₀ q
    have h0 : ∀ i, T i (0, q) = N (0, q) (ν₀ q) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        have hτi : τ (i + 1) 0 = 0 := Subtype.ext (by
          rw [hτv, Set.Icc.coe_zero, min_eq_left (by positivity)])
        rw [hTs, ih, hτi]
        exact normalProjection_eq_self (adjoint_normalProjection (hθ _) _)
    rw [h0]
    exact hsplit q
  · obtain ⟨d, hd⟩ := hmem
    obtain ⟨h1, h2⟩ := hTn M (t, q)
    rw [hτM] at h1
    change θ (t, q) d = T M (t, q) + θ (t, q) (c q) at hd
    have h3 : T M (t, q) = θ (t, q) (d - c q) := by
      rw [map_sub, hd, add_sub_cancel_right]
    have h4 : inner ℝ (T M (t, q)) (T M (t, q)) = (0 : ℝ) := by
      conv_lhs => arg 3; rw [h3]
      rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_zero_left]
    exact h2 (inner_self_eq_zero.1 h4)
  · change T M (t, q) + θ (t, q) (c q) = ν₀ q
    rw [hconst q h, h t]
    exact hsplit q

def capSphere (x : 𝔼 k) : Sphere (k + 1) := ⟨cap k x, cap_mem_sphere x⟩

theorem continuous_capSphere : Continuous (capSphere : 𝔼 k → Sphere (k + 1)) :=
  contDiff_cap.continuous.subtype_mk _

def frameAt (L : 𝔼 k →L[ℝ] 𝔼 n) (ν : 𝔼 n) (q : 𝔼 (k + 1)) : 𝔼 (k + 1) →L[ℝ] 𝔼 n :=
  L ∘L fderiv ℝ (stereo k) q ∘L
      (ContinuousLinearMap.id ℝ (𝔼 (k + 1)) - (innerSL ℝ q).smulRight q) +
    (innerSL ℝ q).smulRight ν

theorem frameAt_apply (L : 𝔼 k →L[ℝ] 𝔼 n) (ν : 𝔼 n) (q w : 𝔼 (k + 1)) :
    frameAt L ν q w = L (fderiv ℝ (stereo k) q (w - inner ℝ q w • q)) + inner ℝ q w • ν :=
  rfl

theorem inner_sub_inner_smul {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (w : 𝔼 (k + 1)) :
    inner ℝ q (w - inner ℝ q w • q) = (0 : ℝ) := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq, one_pow, mul_one,
    sub_self]

theorem exists_tangent_decomposition {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (h : 1 + height k q ≠ 0)
    (w : 𝔼 (k + 1)) :
    w = fderiv ℝ (cap k) (stereo k q) (fderiv ℝ (stereo k) q (w - inner ℝ q w • q)) +
      inner ℝ q w • q := by
  rw [fderiv_cap_fderiv_stereo (mem_sphere_zero_iff_norm.2 hq) h (inner_sub_inner_smul hq w),
    sub_add_cancel]

theorem eq_frameAt {A : 𝔼 (k + 1) →L[ℝ] 𝔼 n} {L : 𝔼 k →L[ℝ] 𝔼 n} {ν : 𝔼 n} {q : 𝔼 (k + 1)}
    (hq : ‖q‖ = 1) (h : 1 + height k q ≠ 0)
    (hL : ∀ u, A (fderiv ℝ (cap k) (stereo k q) u) = L u) (hν : A q = ν) : A = frameAt L ν q := by
  ext1 w
  conv_lhs => rw [exists_tangent_decomposition hq h w]
  rw [map_add, map_smul, hL, hν, frameAt_apply]

theorem injective_frameAt {L : 𝔼 k →L[ℝ] 𝔼 n} (hL : Injective L) {ν : 𝔼 n} (hν : ν ∉ range L)
    {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (h : 1 + height k q ≠ 0) : Injective (frameAt L ν q) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [frameAt_apply] at hw
  have ht : inner ℝ q w = (0 : ℝ) := by
    by_contra ht
    refine hν ⟨-((inner ℝ q w)⁻¹ • fderiv ℝ (stereo k) q (w - inner ℝ q w • q)), ?_⟩
    rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hw, smul_neg, neg_neg, inv_smul_smul₀ ht]
  rw [ht, zero_smul, zero_smul, add_zero, sub_zero] at hw
  have h0 := hL (hw.trans (map_zero L).symm)
  have h1 := exists_tangent_decomposition hq h w
  rw [ht] at h1
  simpa [h0] using h1

variable (hK : k + 1 ≤ n)

abbrev frame₀ : 𝔼 (k + 1) →L[ℝ] 𝔼 n := (inclusion hK).toContinuousLinearMap

theorem hemisphere_eq_comp : hemispherePoint k n = frame₀ hK ∘ cap k :=
  funext fun x => (inclusion_hemispherePoint rfl hK x).symm

theorem fderiv_hemisphere (x : 𝔼 k) :
    fderiv ℝ (hemispherePoint k n) x = frame₀ hK ∘L fderiv ℝ (cap k) x := by
  rw [hemisphere_eq_comp hK, fderiv_comp x (frame₀ hK).differentiableAt
    ((contDiff_cap.differentiable (by simp)) x), (frame₀ hK).fderiv]

def hemisphereImm : DiskImm k n :=
  ⟨fun x => hemispherePoint k n x, hemispherePoint k n, contDiff_hemispherePoint,
    fun _ => rfl, fun x _ => by
      rw [fderiv_hemisphere hK, ContinuousLinearMap.coe_comp]
      refine (inclusion hK).injective.comp fun u v huv => ?_
      have h := congrArg (fderiv ℝ (stereo k) (cap k x)) huv
      rwa [fderiv_stereo_fderiv_cap, fderiv_stereo_fderiv_cap] at h⟩

theorem hemisphereImm_deriv (x : Disk k) :
    (hemisphereImm hK).deriv x = frame₀ hK ∘L fderiv ℝ (cap k) x := by
  rw [(hemisphereImm hK).deriv_eq_fderiv contDiff_hemispherePoint (fun _ => rfl),
    fderiv_hemisphere hK]

abbrev LowerData := {b : BoundaryData (k + 1) n //
  ∀ q : Sphere (k + 1), height k q ≤ 0 → b.g q = inclusion hK q ∧ b.g' q = inclusion hK q}

abbrev LowerFrame := {φ : C(Sphere (k + 1), 𝔼 (k + 1) →L[ℝ] 𝔼 n) //
  (∀ q, Injective (φ q)) ∧ ∀ q : Sphere (k + 1), height k q ≤ 0 → φ q = frame₀ hK}

theorem framing_of_lower (b : LowerData hK) (q : Sphere (k + 1)) (hq : height k q ≤ 0) :
    framing b.1 q = frame₀ hK := by
  have hq0 : (q : 𝔼 (k + 1)) ≠ 0 := Sphere.ne_zero q
  set G : 𝔼 (k + 1) → 𝔼 n := frame₀ hK ∘ retraction with hG
  have hGs : ∀ y ≠ (0 : 𝔼 (k + 1)), ContDiffAt ℝ ∞ G y := fun y hy =>
    (frame₀ hK).contDiff.contDiffAt.comp y (contDiffAt_retraction hy)
  set S : Set (𝔼 (k + 1)) := {y | y ≠ 0 ∧ height k y < 0} with hS
  have hSo : IsOpen S :=
    isOpen_compl_singleton.inter (isOpen_lt contDiff_height.continuous continuous_const)
  have heq : ∀ y ∈ S, radial b.1.g =ᶠ[𝓝 y] G := by
    intro y hy
    filter_upwards [hSo.mem_nhds hy] with z hz
    have hm : retraction z ∈ sphere (0 : 𝔼 (k + 1)) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_retraction hz.1)
    have hh : height k (retraction z) ≤ 0 := by
      change ‖z‖⁻¹ * height k z ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) hz.2.le
    rw [← radial_retraction b.1.g hz.1, radial_apply b.1.g ⟨_, hm⟩]
    exact (b.2 ⟨_, hm⟩ hh).1
  have hcl : (q : 𝔼 (k + 1)) ∈ closure S := by
    have hc : ContinuousAt (fun t : ℝ => (q : 𝔼 (k + 1)) -
        t • EuclideanSpace.single (Fin.last k) (1 : ℝ)) 0 := by fun_prop
    have ht : Filter.Tendsto (fun t : ℝ => (q : 𝔼 (k + 1)) -
        t • EuclideanSpace.single (Fin.last k) (1 : ℝ)) (𝓝[>] 0) (𝓝 q) := by
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine mem_closure_of_tendsto ht ?_
    have hne : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (q : 𝔼 (k + 1)) - t • EuclideanSpace.single (Fin.last k) (1 : ℝ) ≠ 0 :=
      ht.eventually (isOpen_compl_singleton.mem_nhds hq0)
    filter_upwards [hne, self_mem_nhdsWithin] with t ht0 htp
    refine ⟨ht0, ?_⟩
    have h : height k ((q : 𝔼 (k + 1)) - t • EuclideanSpace.single (Fin.last k) (1 : ℝ)) =
        height k q - t := by
      simp [height]
    rw [h]
    have : (0 : ℝ) < t := htp
    linarith
  have hd : fderiv ℝ (radial b.1.g) q = fderiv ℝ G q := by
    have h1 : ContinuousAt (fderiv ℝ (radial b.1.g)) q :=
      ((b.1.contDiffOn_g.contDiffAt (isOpen_compl_singleton.mem_nhds hq0)).fderiv_right
        (m := ∞) (mod_cast le_rfl)).continuousAt
    have h2 : ContinuousAt (fderiv ℝ G) q :=
      ((hGs q hq0).fderiv_right (m := ∞) (mod_cast le_rfl)).continuousAt
    have : (𝓝[S] (q : 𝔼 (k + 1))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine tendsto_nhds_unique (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := S)))
      ((h2.tendsto.mono_left (nhdsWithin_le_nhds (s := S))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (heq y hy).fderiv_eq.symm
  ext1 w
  have hg' : radial b.1.g' q = frame₀ hK q := by
    rw [radial_apply]
    exact (b.2 q hq).2
  rw [framing_apply, hd, hg', hG, fderiv_comp _ (frame₀ hK).differentiableAt
    ((contDiffAt_retraction hq0).differentiableAt (by simp)), (frame₀ hK).fderiv,
    ContinuousLinearMap.comp_apply, fderiv_retraction q.2, map_sub, map_smul, sub_add_cancel]

def framingMap : C(LowerData hK, LowerFrame hK) := by
  have h : Continuous fun q : LowerData hK × Sphere (k + 1) => framing q.1.1 q.2 := by
    have hf := (smoothFamily_framing (H := fun b : BoundaryData (k + 1) n => b)
      continuous_id).continuousOn_eval
    exact hf.comp_continuous (f := fun q : LowerData hK × Sphere (k + 1) =>
      (q.1.1, (q.2 : 𝔼 (k + 1))))
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun q => ⟨mem_univ _, q.2.2⟩
  let F : LowerData hK → C(Sphere (k + 1), 𝔼 (k + 1) →L[ℝ] 𝔼 n) := fun b =>
    ⟨fun q => framing b.1 q, h.comp (Continuous.prodMk_right b)⟩
  exact ⟨fun b => ⟨F b, fun q => injective_framing b.1 q.2,
      fun q hq => framing_of_lower hK b q hq⟩,
    (ContinuousMap.continuous_of_continuous_uncurry F h).subtype_mk _⟩

theorem framingMap_apply (b : LowerData hK) (q : Sphere (k + 1)) :
    (framingMap hK b).1 q = framing b.1 q :=
  rfl

theorem one_add_height_ne_zero {q : 𝔼 (k + 1)} (h : 0 ≤ height k q) : 1 + height k q ≠ 0 := by
  positivity

def diskPoint (q : Sphere (k + 1)) (h : 0 ≤ height k q) : Disk k :=
  ⟨stereo k q, mem_closedBall_zero_iff.2
    (norm_stereo_le_one (mem_sphere_zero_iff_norm.1 q.2) h)⟩

theorem continuous_glued {P : Type*} [TopologicalSpace P] (θ : C(P × Disk k, 𝔼 k →L[ℝ] 𝔼 n))
    (ν : C(P × Disk k, 𝔼 n))
    (hθ : ∀ p, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      θ (p, x) = frame₀ hK ∘L fderiv ℝ (cap k) x)
    (hν : ∀ p, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → ν (p, x) = frame₀ hK (cap k x)) :
    Continuous fun q : P × Sphere (k + 1) =>
      if h : 0 ≤ height k q.2 then
        frameAt (θ (q.1, diskPoint q.2 h)) (ν (q.1, diskPoint q.2 h)) q.2 else frame₀ hK := by
  have hr : Continuous fun q : P × Sphere (k + 1) => height k q.2 :=
    contDiff_height.continuous.comp (continuous_subtype_val.comp continuous_snd)
  refine continuous_dite_le (r := fun q : P × Sphere (k + 1) => height k q.2) hr
    (a := 0) (φ := fun _ : P × Sphere (k + 1) => frame₀ (k := k) hK) continuous_const
    (ψ := fun q : {q : P × Sphere (k + 1) // 0 ≤ height k q.2} =>
      frameAt (θ (q.1.1, diskPoint q.1.2 q.2)) (ν (q.1.1, diskPoint q.1.2 q.2)) q.1.2) ?_
    fun q hq h0 => ?_
  · let A := {q : P × Sphere (k + 1) // 0 ≤ height k q.2}
    have hq : Continuous fun q : A => (q.1.2 : 𝔼 (k + 1)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hne : ∀ q : A, 1 + height k (q.1.2 : 𝔼 (k + 1)) ≠ 0 := fun q =>
      one_add_height_ne_zero q.2
    have hx : Continuous fun q : A => (q.1.1, diskPoint q.1.2 q.2) := by
      refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk ?_ _)
      exact continuous_iff_continuousAt.2 fun q =>
        (contDiffAt_stereo (hne q)).continuousAt.comp_of_eq hq.continuousAt rfl
    have hDs : Continuous fun q : A => fderiv ℝ (stereo k) (q.1.2 : 𝔼 (k + 1)) :=
      continuous_iff_continuousAt.2 fun q =>
        ((contDiffAt_stereo (hne q)).fderiv_right (m := ∞)
          (mod_cast le_rfl)).continuousAt.comp_of_eq hq.continuousAt rfl
    have hi : Continuous fun q : A => innerSL ℝ (q.1.2 : 𝔼 (k + 1)) :=
      (innerSL ℝ).continuous.comp hq
    have hsr : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        {c : A → 𝔼 (k + 1) →L[ℝ] ℝ} {f : A → V}, Continuous c → Continuous f →
        Continuous fun q => (c q).smulRight (f q) := by
      intro V _ _ c f hc hf
      exact (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := 𝔼 (k + 1)) (F := V)).continuous.comp
        (hc.prodMk hf)
    exact ((θ.continuous.comp hx).clm_comp (hDs.clm_comp (continuous_const.sub (hsr hi hq)))).add
      (hsr hi (ν.continuous.comp hx))
  · have hq1 : ‖(q.2 : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2.2
    have hne : 1 + height k (q.2 : 𝔼 (k + 1)) ≠ 0 := one_add_height_ne_zero hq
    have hcap : cap k (stereo k q.2) = q.2 := cap_stereo hq1 hne
    have hxs : stereo k (q.2 : 𝔼 (k + 1)) ∈ sphere (0 : 𝔼 k) 1 := by
      have h := sq_norm_stereo hq1 hne
      rw [h0, sub_zero, add_zero, div_one] at h
      exact mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg (stereo k (q.2 : 𝔼 (k + 1)))])
    refine (eq_frameAt (A := frame₀ hK) hq1 hne (fun u => ?_) ?_).symm
    · rw [hθ q.1 (diskPoint q.2 hq) hxs]
      rfl
    · rw [hν q.1 (diskPoint q.2 hq) hxs]
      change frame₀ hK q.2 = frame₀ hK (cap k (stereo k q.2))
      rw [hcap]

def gluedFrame {P : Type*} [TopologicalSpace P] (θ : C(P × Disk k, 𝔼 k →L[ℝ] 𝔼 n))
    (ν : C(P × Disk k, 𝔼 n)) (hθi : ∀ q, Injective (θ q)) (hνr : ∀ q, ν q ∉ range (θ q))
    (hθ : ∀ p, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      θ (p, x) = frame₀ hK ∘L fderiv ℝ (cap k) x)
    (hν : ∀ p, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → ν (p, x) = frame₀ hK (cap k x)) :
    C(P, LowerFrame hK) := by
  have h := continuous_glued hK θ ν hθ hν
  let F : P → C(Sphere (k + 1), 𝔼 (k + 1) →L[ℝ] 𝔼 n) := fun p =>
    ⟨fun q => if h : 0 ≤ height k q then
        frameAt (θ (p, diskPoint q h)) (ν (p, diskPoint q h)) q else frame₀ hK,
      h.comp (Continuous.prodMk_right p)⟩
  refine ⟨fun p => ⟨F p, fun q => ?_, fun q hq => ?_⟩,
    (ContinuousMap.continuous_of_continuous_uncurry F h).subtype_mk _⟩
  · change Injective ⇑(if h : 0 ≤ height k q then
      frameAt (θ (p, diskPoint q h)) (ν (p, diskPoint q h)) q else frame₀ hK)
    split_ifs with h0
    · exact injective_frameAt (hθi _) (hνr _) (mem_sphere_zero_iff_norm.1 q.2)
        (one_add_height_ne_zero h0)
    · exact (inclusion hK).injective
  · change (if h : 0 ≤ height k q then
      frameAt (θ (p, diskPoint q h)) (ν (p, diskPoint q h)) q else frame₀ hK) = frame₀ hK
    split_ifs with h0
    · have h1 : height k (q : 𝔼 (k + 1)) = 0 := le_antisymm hq h0
      have hq1 : ‖(q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
      have hne : 1 + height k (q : 𝔼 (k + 1)) ≠ 0 := one_add_height_ne_zero h0
      have hcap : cap k (stereo k q) = q := cap_stereo hq1 hne
      have hxs : stereo k (q : 𝔼 (k + 1)) ∈ sphere (0 : 𝔼 k) 1 := by
        have h := sq_norm_stereo hq1 hne
        rw [h1, sub_zero, add_zero, div_one] at h
        exact mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg (stereo k (q : 𝔼 (k + 1)))])
      refine (eq_frameAt (A := frame₀ hK) hq1 hne (fun u => ?_) ?_).symm
      · rw [hθ p (diskPoint q h0) hxs]
        rfl
      · rw [hν p (diskPoint q h0) hxs]
        change frame₀ hK q = frame₀ hK (cap k (stereo k q))
        rw [hcap]
    · rfl

end Novikov.WallSurgery.Smale
