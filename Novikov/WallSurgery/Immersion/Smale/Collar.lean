module

public import Novikov.WallSurgery.Immersion.Smale.Compression
public import Novikov.WallSurgery.Immersion.Smale.Families
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ}

section ZeroOutside

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def zeroOutside (F : 𝔼 k → V) (x : 𝔼 k) : V := if ‖x‖ ≤ 1 then F x else 0

def FlatOnSphere (F : 𝔼 k → V) : Prop :=
  ∀ (m : ℕ), ∀ x ∈ sphere (0 : 𝔼 k) 1, iteratedFDeriv ℝ m F x = 0

theorem FlatOnSphere.apply {F : 𝔼 k → V} (h : FlatOnSphere F) {x : 𝔼 k}
    (hx : x ∈ sphere (0 : 𝔼 k) 1) : F x = 0 := by
  have := DFunLike.congr_fun (h 0 x hx) 0
  rwa [iteratedFDeriv_zero_apply] at this

theorem FlatOnSphere.fderiv {F : 𝔼 k → V} (h : FlatOnSphere F) :
    FlatOnSphere (_root_.fderiv ℝ F) := by
  intro m x hx
  have h1 := h (m + 1) x hx
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply] at h1
  exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h1

theorem FlatOnSphere.isometry {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : 𝔼 k → V} (h : FlatOnSphere F) (L : V ≃ₗᵢ[ℝ] W) : FlatOnSphere (L ∘ F) := by
  intro m x hx
  rw [← norm_eq_zero, L.norm_iteratedFDeriv_comp_left, h m x hx, norm_zero]

theorem FlatOnSphere.iteratedFDeriv {F : 𝔼 k → V} (h : FlatOnSphere F) (j : ℕ) :
    FlatOnSphere (_root_.iteratedFDeriv ℝ j F) := by
  induction j with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact h.isometry _
  | succ j ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact ih.fderiv.isometry _

theorem hasFDerivAt_zeroOutside {F : 𝔼 k → V} (hF : ContDiff ℝ ∞ F) (h : FlatOnSphere F)
    (x : 𝔼 k) : HasFDerivAt (zeroOutside F) (zeroOutside (_root_.fderiv ℝ F) x) x := by
  have hd := ((hF.differentiable (by simp)) x).hasFDerivAt
  rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
  · have he : zeroOutside F =ᶠ[𝓝 x] F := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact ite_eq_left (le_of_lt hy)
    rw [show zeroOutside (_root_.fderiv ℝ F) x = _root_.fderiv ℝ F x from ite_eq_left hx.le]
    exact hd.congr_of_eventuallyEq he
  · have hs : x ∈ sphere (0 : 𝔼 k) 1 := mem_sphere_zero_iff_norm.2 hx
    have h0 : _root_.fderiv ℝ F x = 0 := h.fderiv.apply hs
    rw [show zeroOutside (_root_.fderiv ℝ F) x = 0 from (ite_eq_left hx.le).trans h0]
    rw [h0] at hd
    refine HasFDerivAt.of_isLittleO ?_
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun y => ?_)
      hd.isLittleO
    have hzx : zeroOutside F x = 0 := (ite_eq_left hx.le).trans (h.apply hs)
    have h1 : ‖zeroOutside F y‖ ≤ ‖F y‖ := by
      unfold zeroOutside
      split_ifs
      exacts [le_rfl, norm_zero.trans_le (norm_nonneg _)]
    simpa [hzx, h.apply hs] using h1
  · have he : zeroOutside F =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact ite_eq_right (not_le.2 hy)
    rw [show zeroOutside (_root_.fderiv ℝ F) x = 0 from ite_eq_right (not_le.2 hx)]
    exact (hasFDerivAt_const (0 : V) x).congr_of_eventuallyEq he

theorem fderiv_zeroOutside {F : 𝔼 k → V} (hF : ContDiff ℝ ∞ F) (h : FlatOnSphere F) :
    _root_.fderiv ℝ (zeroOutside F) = zeroOutside (_root_.fderiv ℝ F) :=
  funext fun x => (hasFDerivAt_zeroOutside hF h x).fderiv

theorem contDiff_zeroOutside {F : 𝔼 k → V} (hF : ContDiff ℝ ∞ F) (h : FlatOnSphere F) :
    ContDiff ℝ ∞ (zeroOutside F) := by
  have key : ∀ (j : ℕ) {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : 𝔼 k → V),
      ContDiff ℝ ∞ F → FlatOnSphere F → ContDiff ℝ j (zeroOutside F) := by
    intro j
    induction j with
    | zero =>
      intro V _ _ F hF h
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
        (hasFDerivAt_zeroOutside hF h x).continuousAt)
    | succ j ih =>
      intro V _ _ F hF h
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hasFDerivAt_zeroOutside hF h x).differentiableAt, by simp, ?_⟩
      rw [fderiv_zeroOutside hF h]
      exact ih _ (hF.fderiv_right (mod_cast le_rfl)) h.fderiv
  exact contDiff_infty.2 fun j => key j F hF h

theorem iteratedFDeriv_zeroOutside {F : 𝔼 k → V} (hF : ContDiff ℝ ∞ F) (h : FlatOnSphere F)
    (j : ℕ) : iteratedFDeriv ℝ j (zeroOutside F) = zeroOutside (iteratedFDeriv ℝ j F) := by
  induction j with
  | zero =>
    funext x
    ext v
    rw [iteratedFDeriv_zero_apply, zeroOutside, zeroOutside]
    split_ifs
    · rw [iteratedFDeriv_zero_apply]
    · rw [_root_.zero_apply]
  | succ j ih =>
    have hs : ContDiff ℝ ∞ (iteratedFDeriv ℝ j F) :=
      hF.iteratedFDeriv_right (m := ∞) (mod_cast le_top)
    have hfl : FlatOnSphere (iteratedFDeriv ℝ j F) := h.iteratedFDeriv j
    funext x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, fderiv_zeroOutside hs hfl]
    by_cases hx : ‖x‖ ≤ 1
    · rw [zeroOutside, zeroOutside, ite_eq_left hx, ite_eq_left hx,
        iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    · rw [zeroOutside, zeroOutside, ite_eq_right hx, ite_eq_right hx]
      exact LinearIsometryEquiv.map_zero _

theorem smoothFamily_zeroOutside {Z : Type*} [TopologicalSpace Z] {F : Z → 𝔼 k → V}
    (hF : SmoothFamily F (closedBall (0 : 𝔼 k) 1)) (hs : ∀ z, ContDiff ℝ ∞ (F z))
    (h : ∀ z, FlatOnSphere (F z)) : SmoothFamily (fun z => zeroOutside (F z)) univ := by
  have h1 : SmoothFamily (fun z => zeroOutside (F z)) (closedBall (0 : 𝔼 k) 1) := by
    refine ⟨fun z x _ => (contDiff_zeroOutside (hs z) (h z)).contDiffAt, fun j => ?_⟩
    refine (hF.continuousOn j).congr fun q hq => ?_
    rw [iteratedFDeriv_zeroOutside (hs _) (h _)]
    exact ite_eq_left (mem_closedBall_zero_iff.1 hq.2)
  have h2 : SmoothFamily (fun z => zeroOutside (F z)) (ball (0 : 𝔼 k) 1)ᶜ := by
    refine ⟨fun z x _ => (contDiff_zeroOutside (hs z) (h z)).contDiffAt, fun j => ?_⟩
    refine (continuousOn_const (c := 0)).congr fun q hq => ?_
    have hq' : 1 ≤ ‖q.2‖ := by simpa using hq.2
    rw [iteratedFDeriv_zeroOutside (hs _) (h _), zeroOutside]
    split_ifs with hx
    · exact h q.1 j q.2 (mem_sphere_zero_iff_norm.2 (le_antisymm hx hq'))
    · rfl
  refine (h1.union h2 isClosed_closedBall isOpen_ball.isClosed_compl).mono fun x _ => ?_
  by_cases hx : x ∈ ball (0 : 𝔼 k) 1
  · exact Or.inl (ball_subset_closedBall hx)
  · exact Or.inr hx

theorem iteratedFDeriv_smul_eq_zero {φ : 𝔼 k → ℝ} {F : 𝔼 k → V} (hφ : ContDiff ℝ ∞ φ)
    (hF : ContDiff ℝ ∞ F) {x : 𝔼 k} (h : ∀ j, iteratedFDeriv ℝ j F x = 0) (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => φ y • F y) x = 0 := by
  have hb := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).norm_iteratedFDeriv_le_of_bilinear
    hφ hF x (n := j) (mod_cast le_top)
  have h0 : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ x‖ *
      ‖iteratedFDeriv ℝ (j - i) F x‖ = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h, norm_zero, mul_zero]
  rw [h0, mul_zero] at hb
  exact norm_le_zero_iff.1 hb

end ZeroOutside

def rimCutoff (η : ℝ) (x : 𝔼 k) : ℝ := Real.smoothTransition ((‖x‖ ^ 2 - 1) / η + 2)

theorem contDiff_rimCutoff (η : ℝ) : ContDiff ℝ ∞ (rimCutoff η : 𝔼 k → ℝ) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_norm_sq ℝ).sub contDiff_const).div_const _).add contDiff_const)

theorem rimCutoff_of_ge {η : ℝ} (hη : 0 < η) {x : 𝔼 k} (hx : 1 - η ≤ ‖x‖ ^ 2) :
    rimCutoff η x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : -1 ≤ (‖x‖ ^ 2 - 1) / η := by
    rw [le_div_iff₀ hη]
    linarith
  linarith

theorem rimCutoff_of_le {η : ℝ} (hη : 0 < η) {x : 𝔼 k} (hx : ‖x‖ ^ 2 ≤ 1 - 2 * η) :
    rimCutoff η x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : (‖x‖ ^ 2 - 1) / η ≤ -2 := by
    rw [div_le_iff₀ hη]
    linarith
  linarith

theorem exists_bound_deriv_smoothTransition :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨C, hC0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hC t ht
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  have h0 : deriv Real.smoothTransition t = 0 := by
    rcases ht with ht | ht
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [he.deriv_eq, deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [he.deriv_eq, deriv_const]
  rw [h0, abs_zero]
  exact hC0

theorem norm_fderiv_rimCutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ), 0 < η → ∀ x : 𝔼 k, ‖x‖ ≤ 1 →
      ‖fderiv ℝ (rimCutoff η) x‖ ≤ C / η := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  refine ⟨2 * C, by positivity, fun η hη x hx => ?_⟩
  have h1 : HasFDerivAt (fun y : 𝔼 k => (‖y‖ ^ 2 - 1) / η + 2)
      (η⁻¹ • (2 • innerSL ℝ x)) x :=
    ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1).const_mul η⁻¹).add_const 2)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        simp only [div_eq_inv_mul])
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((‖x‖ ^ 2 - 1) / η + 2)).hasDerivAt.comp_hasFDerivAt x h1
  have h3 : HasFDerivAt (rimCutoff η) (deriv Real.smoothTransition ((‖x‖ ^ 2 - 1) / η + 2) •
      (η⁻¹ • (2 • innerSL ℝ x))) x := h2
  rw [h3.fderiv, norm_smul, norm_smul, two_nsmul, norm_inv, Real.norm_of_nonneg hη.le,
    Real.norm_eq_abs]
  have h4 : ‖innerSL ℝ x + innerSL ℝ x‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [innerSL_apply_norm]
    linarith
  refine (mul_le_mul (hC _) (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hη.le))
    (mul_nonneg (inv_nonneg.2 hη.le) (norm_nonneg _)) hC0).trans_eq ?_
  field_simp

def FlatRel (f₀ h : DiskImm k n) : Prop := FlatOnSphere (fun x => h.ext x - f₀.ext x)

abbrev FlatImm (f₀ : DiskImm k n) := {h : DiskImm k n // FlatRel f₀ h}

theorem FlatRel.boundary {f₀ h : DiskImm k n} (hf : FlatRel f₀ h) (x : Disk k)
    (hx : (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1) : h x = f₀ x ∧ h.deriv x = f₀.deriv x := by
  refine ⟨?_, ?_⟩
  · rw [← h.ext_apply, ← f₀.ext_apply]
    exact sub_eq_zero.1 (FlatOnSphere.apply hf hx)
  · have h0 := FlatOnSphere.apply (FlatOnSphere.fderiv hf) hx
    rw [fderiv_fun_sub (h.contDiff_ext.differentiable (by simp) _)
      (f₀.contDiff_ext.differentiable (by simp) _)] at h0
    exact sub_eq_zero.1 h0

def flatToRelative (f₀ : DiskImm k n) : C(FlatImm f₀, RelativeImm f₀) :=
  ⟨fun h => ⟨h.1, fun x hx => h.2.boundary x hx⟩, continuous_subtype_val.subtype_mk _⟩

theorem compresses_flatToRelative (f₀ : DiskImm k n) : Compresses (flatToRelative f₀) := by
  refine compresses_of_collar fun m u v hv => ?_
  let F : (Fin m → I) → 𝔼 k → 𝔼 n := fun z x => f₀.ext x - (v z).1.ext x
  have hFs : ∀ z, ContDiff ℝ ∞ (F z) := fun z => f₀.contDiff_ext.sub (v z).1.contDiff_ext
  have hvc : Continuous fun z => (v z).1 := continuous_subtype_val.comp v.continuous
  have hvf : SmoothFamily (fun z => (v z).1.ext) (closedBall (0 : 𝔼 k) 1) := smoothFamily_ext hvc
  have hFf : SmoothFamily F (closedBall (0 : 𝔼 k) 1) :=
    (SmoothFamily.of_contDiff f₀.contDiff_ext).sub hvf
  have hbd : ∀ z, ∀ x ∈ sphere (0 : 𝔼 k) 1, F z x = 0 ∧ fderiv ℝ (F z) x = 0 := by
    intro z x hx
    obtain ⟨h1, h2⟩ := (v z).2 ⟨x, sphere_subset_closedBall hx⟩ hx
    rw [← (v z).1.ext_apply, ← f₀.ext_apply] at h1
    refine ⟨sub_eq_zero.2 h1.symm, ?_⟩
    change fderiv ℝ (fun x => f₀.ext x - (v z).1.ext x) x = 0
    rw [fderiv_fun_sub (f₀.contDiff_ext.differentiable (by simp) _)
      ((v z).1.contDiff_ext.differentiable (by simp) _)]
    exact sub_eq_zero.2 h2.symm
  have hcompact : IsCompact ((univ : Set (Fin m → I)) ×ˢ closedBall (0 : 𝔼 k) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hlow : ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ x ∈ closedBall (0 : 𝔼 k) 1, ∀ a,
      c * ‖a‖ ≤ ‖fderiv ℝ (v z).1.ext x a‖ := by
    set K : Set ((Fin m → I) × 𝔼 k × 𝔼 k) := univ ×ˢ closedBall (0 : 𝔼 k) 1 ×ˢ
      sphere (0 : 𝔼 k) 1
    have hK : IsCompact K :=
      isCompact_univ.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
    have hc : ContinuousOn (fun q : (Fin m → I) × 𝔼 k × 𝔼 k =>
        ‖fderiv ℝ (v q.1).1.ext q.2.1 q.2.2‖) K :=
      ((hvf.fderiv.continuousOn_eval.comp
        (f := fun q : (Fin m → I) × 𝔼 k × 𝔼 k => (q.1, q.2.1)) (by fun_prop)
        fun q hq => ⟨mem_univ _, hq.2.1⟩).clm_apply (by fun_prop)).norm
    have hpos : ∀ q ∈ K, 0 < ‖fderiv ℝ (v q.1).1.ext q.2.1 q.2.2‖ := fun q hq =>
      norm_pos_iff.2 ((map_ne_zero_iff _ ((v q.1).1.injective_fderiv_ext hq.2.1)).2
        (Sphere.ne_zero ⟨_, hq.2.2⟩))
    obtain ⟨c, hc0, hcle⟩ := hK.exists_forall_le' hc hpos
    refine ⟨c, hc0, fun z x hx a => ?_⟩
    by_cases ha : a = 0
    · simp [ha]
    have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
    have h := hcle (z, x, ‖a‖⁻¹ • a) ⟨mem_univ _, hx,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm ha)⟩
    change c ≤ ‖fderiv ℝ (v z).1.ext x (‖a‖⁻¹ • a)‖ at h
    rwa [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hn] at h
  obtain ⟨c, hc0, hc⟩ := hlow
  obtain ⟨C, hC0, hC⟩ := norm_fderiv_rimCutoff_le (k := k)
  set ε : ℝ := c / (2 * (1 + 2 * C)) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ z, ∀ x ∈ closedBall (0 : 𝔼 k) 1,
      1 - 2 * η ≤ ‖x‖ → ‖fderiv ℝ (F z) x‖ ≤ ε := by
    set S : Set ((Fin m → I) × 𝔼 k) := {q ∈ univ ×ˢ closedBall (0 : 𝔼 k) 1 |
      ε ≤ ‖fderiv ℝ (F q.1) q.2‖} with hS
    have hSc : IsCompact S := by
      refine hcompact.of_isClosed_subset ?_ (sep_subset _ _)
      exact (isClosed_univ.prod isClosed_closedBall).isClosed_le continuousOn_const
        hFf.fderiv.continuousOn_eval.norm
    have hlt : ∀ q ∈ S, ‖q.2‖ < 1 := by
      intro q hq
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.1.2) fun he => ?_
      have h := hq.2
      rw [(hbd q.1 q.2 (mem_sphere_zero_iff_norm.2 he)).2, norm_zero] at h
      linarith
    have : ∃ ρ : ℝ, ρ < 1 ∧ ∀ q ∈ S, ‖q.2‖ ≤ ρ := by
      rcases S.eq_empty_or_nonempty with h | h
      · exact ⟨0, one_pos, fun q hq => by rw [h] at hq; exact hq.elim⟩
      obtain ⟨q, hq, hmax⟩ := hSc.exists_isMaxOn h (continuous_snd.norm.continuousOn)
      exact ⟨‖q.2‖, hlt q hq, fun p hp => hmax hp⟩
    obtain ⟨ρ, hρ, hρS⟩ := this
    refine ⟨min (1 / 4) ((1 - ρ) / 4), lt_min (by norm_num) (by linarith), min_le_left _ _,
      fun z x hx h => ?_⟩
    by_contra hcon
    have h1 := hρS (z, x) ⟨⟨mem_univ _, hx⟩, (not_le.1 hcon).le⟩
    have h2 := min_le_right (1 / 4 : ℝ) ((1 - ρ) / 4)
    change ‖x‖ ≤ ρ at h1
    linarith
  obtain ⟨η, hη0, hη4, hηS⟩ := hsmall
  have hrim : ∀ x : 𝔼 k, ‖x‖ ≤ 1 → 1 - 2 * η ≤ ‖x‖ ^ 2 → 1 - 2 * η ≤ ‖x‖ := by
    intro x hx h
    have h1 : ‖x‖ ^ 2 ≤ ‖x‖ := by
      rw [sq]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    linarith
  have hFsmall : ∀ z, ∀ x : 𝔼 k, ‖x‖ ≤ 1 → 1 - 2 * η ≤ ‖x‖ → ‖F z x‖ ≤ ε * (2 * η) := by
    intro z x hx h
    have h0 : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.1 h0
    set p : 𝔼 k := ‖x‖⁻¹ • x with hp
    have hpn : ‖p‖ = 1 := norm_smul_inv_norm hx0
    have hxp : x = ‖x‖ • p := by rw [hp, smul_inv_smul₀ h0.ne']
    have hseg : ∀ y ∈ segment ℝ x p, ‖y‖ ≤ 1 ∧ 1 - 2 * η ≤ ‖y‖ := by
      intro y hy
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
      have hy : a • x + b • p = (a * ‖x‖ + b) • p := by
        have h1 : a • x = (a * ‖x‖) • p := by rw [mul_smul, ← hxp]
        rw [h1, add_smul]
      have hnn : 0 ≤ a * ‖x‖ + b := by positivity
      rw [hy, norm_smul, hpn, mul_one, Real.norm_of_nonneg hnn]
      have h1 : a * ‖x‖ ≤ a * 1 := mul_le_mul_of_nonneg_left hx ha
      have h2 : a * (1 - 2 * η) ≤ a * ‖x‖ := mul_le_mul_of_nonneg_left h ha
      have h3 : b * (1 - 2 * η) ≤ b * 1 := mul_le_mul_of_nonneg_left (by linarith) hb
      refine ⟨by linarith, ?_⟩
      have h4 : a * (1 - 2 * η) + b * (1 - 2 * η) = 1 - 2 * η := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hmv := (convex_segment x p).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ => (hFs z).differentiable (by simp) y)
      (fun y hy => hηS z y (mem_closedBall_zero_iff.2 (hseg y hy).1) (hseg y hy).2)
      (right_mem_segment ℝ x p) (left_mem_segment ℝ x p)
    rw [(hbd z p (mem_sphere_zero_iff_norm.2 hpn)).1, sub_zero] at hmv
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hε0.le)
    have hd : x - p = (‖x‖ - 1) • p := by
      rw [sub_smul, one_smul, ← hxp]
    rw [hd, norm_smul, hpn, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  let G : I × (Fin m → I) → 𝔼 k → 𝔼 n := fun q x =>
    (v q.2).1.ext x + ((q.1 : ℝ) * rimCutoff η x) • F q.2 x
  have hGs : ∀ q, ContDiff ℝ ∞ (G q) := fun q =>
    (v q.2).1.contDiff_ext.add ((contDiff_const.mul (contDiff_rimCutoff η)).smul (hFs q.2))
  have hGi : ∀ q, ∀ x ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ (G q) x) := by
    intro q x hx
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    set φ : 𝔼 k → ℝ := fun y => (q.1 : ℝ) * rimCutoff η y with hφ
    have hφd : HasFDerivAt φ ((q.1 : ℝ) • fderiv ℝ (rimCutoff η) x) x :=
      (((contDiff_rimCutoff η).differentiable (by simp) x).hasFDerivAt).const_mul _
    have hG' : HasFDerivAt (G q) (fderiv ℝ (v q.2).1.ext x +
        (φ x • fderiv ℝ (F q.2) x + ((q.1 : ℝ) • fderiv ℝ (rimCutoff η) x).smulRight (F q.2 x)))
        x :=
      (((v q.2).1.contDiff_ext.differentiable (by simp) x).hasFDerivAt).add
        (hφd.smul ((hFs q.2).differentiable (by simp) x).hasFDerivAt)
    rw [hG'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun ha0 => ?_
    have han : 0 < ‖a‖ := norm_pos_iff.2 ha0
    have hbound : ‖φ x • fderiv ℝ (F q.2) x a +
        ((q.1 : ℝ) * fderiv ℝ (rimCutoff η) x a) • F q.2 x‖ ≤ (ε * (1 + 2 * C)) * ‖a‖ := by
      by_cases hr : 1 - 2 * η ≤ ‖x‖ ^ 2
      · have hr' := hrim x hx1 hr
        have hq1 : (q.1 : ℝ) ≤ 1 := q.1.2.2
        have hφ1 : ‖φ x‖ ≤ 1 := by
          change ‖(q.1 : ℝ) * rimCutoff η x‖ ≤ 1
          unfold rimCutoff
          rw [Real.norm_of_nonneg (mul_nonneg q.1.2.1 (Real.smoothTransition.nonneg _))]
          exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) hq1).trans
            (Real.smoothTransition.le_one _)
        have h1 : ‖φ x • fderiv ℝ (F q.2) x a‖ ≤ ε * ‖a‖ := by
          rw [norm_smul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hφ1).trans
            ((fderiv ℝ (F q.2) x).le_of_opNorm_le (hηS _ x hx hr') a)
        have h2 : ‖((q.1 : ℝ) * fderiv ℝ (rimCutoff η) x a) • F q.2 x‖ ≤
            (C / η) * ‖a‖ * (ε * (2 * η)) := by
          rw [norm_smul, norm_mul, Real.norm_of_nonneg q.1.2.1]
          refine mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hq1).trans
            ((fderiv ℝ (rimCutoff η) x).le_of_opNorm_le (hC η hη0 x hx1) a))
            (hFsmall _ x hx1 hr') (norm_nonneg _) (by positivity)
        have h3 : (C / η) * ‖a‖ * (ε * (2 * η)) = ε * (2 * C) * ‖a‖ := by
          field_simp
        refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
        rw [h3]
        ring
      · have hr' : ‖x‖ ^ 2 < 1 - 2 * η := not_le.1 hr
        have he : rimCutoff η =ᶠ[𝓝 x] fun _ : 𝔼 k => (0 : ℝ) := by
          filter_upwards [(isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds hr'] with
            y hy
          exact rimCutoff_of_le hη0 (le_of_lt hy)
        have h1 : φ x = 0 := by
          simp only [hφ, rimCutoff_of_le hη0 hr'.le, mul_zero]
        rw [h1, he.fderiv_eq]
        simp only [zero_smul, zero_add, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply,
          mul_zero, norm_zero]
        positivity
    have heq : fderiv ℝ (v q.2).1.ext x a = -(φ x • fderiv ℝ (F q.2) x a +
        ((q.1 : ℝ) * fderiv ℝ (rimCutoff η) x a) • F q.2 x) :=
      eq_neg_of_add_eq_zero_left ha
    have h1 := hc q.2 x hx a
    rw [heq, norm_neg] at h1
    have h2 : ε * (1 + 2 * C) = c / 2 := by
      rw [hε]
      field_simp
    rw [h2] at hbound
    nlinarith
  let W : I × (Fin m → I) → DiskImm k n := fun q =>
    ⟨fun x => G q x, G q, hGs q, fun _ => rfl, hGi q⟩
  have hGf : SmoothFamily G (closedBall (0 : 𝔼 k) 1) := by
    have h1 := hvf.reindex (φ := fun q : I × (Fin m → I) => q.2) continuous_snd
    have h2 := hFf.reindex (φ := fun q : I × (Fin m → I) => q.2) continuous_snd
    have ht : SmoothFamily (fun (q : I × (Fin m → I)) (_ : 𝔼 k) => (q.1 : ℝ))
        (closedBall (0 : 𝔼 k) 1) := SmoothFamily.param (by fun_prop)
    exact h1.add ((ht.mul (SmoothFamily.of_contDiff (contDiff_rimCutoff η))).smul h2)
  have hW : Continuous W := continuous_diskImm hGf hGs fun _ _ => rfl
  have hrel : ∀ q, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      W q x = f₀ x ∧ (W q).deriv x = f₀.deriv x := by
    intro q x hx
    obtain ⟨h1, h2⟩ := hbd q.2 x hx
    refine ⟨?_, ?_⟩
    · change (v q.2).1.ext x + _ • F q.2 x = f₀ x
      rw [h1, smul_zero, add_zero, (v q.2).1.ext_apply]
      exact ((v q.2).2 x hx).1
    · rw [(W q).deriv_eq_fderiv (hGs q) (fun _ => rfl)]
      have h : HasFDerivAt (G q) (fderiv ℝ (v q.2).1.ext x) x := by
        have hφd : HasFDerivAt (fun y : 𝔼 k => (q.1 : ℝ) * rimCutoff η y)
            ((q.1 : ℝ) • fderiv ℝ (rimCutoff η) (x : 𝔼 k)) x :=
          (((contDiff_rimCutoff η).differentiable (by simp) _).hasFDerivAt).const_mul _
        have h := (((v q.2).1.contDiff_ext.differentiable (by simp) (x : 𝔼 k)).hasFDerivAt).add
          (hφd.smul ((hFs q.2).differentiable (by simp) (x : 𝔼 k)).hasFDerivAt)
        refine HasFDerivAt.congr_fderiv h ?_
        rw [h1, h2]
        ext1 a
        simp
      rw [h.fderiv]
      exact ((v q.2).2 x hx).2
  have hflat : ∀ q : I × (Fin m → I), (q.1 = 1 ∨ FlatOnSphere (F q.2)) →
      (FlatOnSphere (F q.2) ∨ q.1 = 1) → FlatRel f₀ (W q) := by
    intro q hq _ j x hx
    have hxb : x ∈ closedBall (0 : 𝔼 k) 1 := sphere_subset_closedBall hx
    have he : ∀ y ∈ closedBall (0 : 𝔼 k) 1, (W q).ext y - f₀.ext y = G q y - f₀.ext y :=
      fun y hy => by rw [(W q).ext_apply ⟨y, hy⟩]
    have h1 := iteratedFDeriv_eqOn_disk ((W q).contDiff_ext.sub f₀.contDiff_ext)
      ((hGs q).sub f₀.contDiff_ext) he j hxb
    change iteratedFDeriv ℝ j (fun y => (W q).ext y - f₀.ext y) x = 0
    rw [show iteratedFDeriv ℝ j (fun y => (W q).ext y - f₀.ext y) x =
      iteratedFDeriv ℝ j (fun y => G q y - f₀.ext y) x from h1]
    rcases hq with hq | hq
    · have h2 : (fun y => G q y - f₀.ext y) =ᶠ[𝓝 x] fun _ => 0 := by
        have h3 : 1 - η < ‖x‖ ^ 2 := by
          rw [mem_sphere_zero_iff_norm.1 hx]
          linarith
        filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds h3] with
          y hy
        have hr : rimCutoff η y = 1 := rimCutoff_of_ge hη0 (le_of_lt hy)
        simp only [G, F, hq, Set.Icc.coe_one, one_mul, hr, one_smul, add_sub_cancel, sub_self]
      rw [(h2.iteratedFDeriv ℝ j).eq_of_nhds]
      exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := 𝔼 k) (F := 𝔼 n) (n := j)) x
    · have h2 : (fun y => G q y - f₀.ext y) =
          fun y => ((q.1 : ℝ) * rimCutoff η y - 1) • F q.2 y := by
        funext y
        simp only [G, F]
        module
      rw [h2]
      exact iteratedFDeriv_smul_eq_zero
        ((contDiff_const.mul (contDiff_rimCutoff η)).sub contDiff_const) (hFs q.2)
        (fun i => hq i x hx) j
  have hcollar : ∀ z : Fin m → I, ¬‖centered z‖ ≤ 1 / 2 → FlatOnSphere (F z) := by
    intro z hz j x hx
    have hz' : 1 / 2 ≤ ‖centered z‖ := (not_le.1 hz).le
    have hb : stretch (1 / 2, z) ∈ Cube.boundary (Fin m) :=
      stretch_mem_boundary le_rfl (by linarith)
    have he : (v z).1 = (u ⟨_, hb⟩).1 := congrArg Subtype.val (hv z hz' hb)
    have h := (u ⟨_, hb⟩).2 j x hx
    have h2 : F z = fun y => (-1 : ℝ) • ((u ⟨_, hb⟩).1.ext y - f₀.ext y) := by
      funext y
      simp only [F, he, neg_one_smul, neg_sub]
    rw [h2]
    exact iteratedFDeriv_smul_eq_zero contDiff_const
      ((u ⟨_, hb⟩).1.contDiff_ext.sub f₀.contDiff_ext) (fun i => (u ⟨_, hb⟩).2 i x hx) j
  have hmain : ∀ z, FlatRel f₀ (W (collarWeight z, z)) := by
    intro z
    by_cases hz : ‖centered z‖ ≤ 1 / 2
    · have h1 := collarWeight_of_le hz
      exact hflat _ (Or.inl h1) (Or.inr h1)
    · have h1 := hcollar z hz
      exact hflat _ (Or.inr h1) (Or.inl h1)
  let w : C(Fin m → I, FlatImm f₀) :=
    ⟨fun z => ⟨W (collarWeight z, z), hmain z⟩,
      (hW.comp (continuous_collarWeight.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨w, fun z => ?_, ?_⟩
  · have h0 : collarWeight (z : Fin m → I) = 0 := collarWeight_of_mem z.2
    have hz : (v z).1 = (u z).1 := by
      have h1 : 1 / 2 ≤ ‖centered (z : Fin m → I)‖ := by
        rw [norm_centered_of_mem z.2]
        norm_num
      have hb : stretch (1 / 2, (z : Fin m → I)) ∈ Cube.boundary (Fin m) :=
        stretch_mem_boundary le_rfl (by linarith)
      have he : (⟨_, hb⟩ : Cube.boundary (Fin m)) = z :=
        Subtype.ext (stretch_of_mem z.2 (by norm_num))
      rw [hv z h1 hb, he]
      rfl
    refine Subtype.ext (DiskImm.eq_of_apply fun x => ?_)
    change (v z).1.ext x + ((collarWeight (z : Fin m → I) : ℝ) * rimCutoff η (x : 𝔼 k)) •
      F z x = (u z).1 x
    rw [h0, Set.Icc.coe_zero, zero_mul, zero_smul, add_zero, (v z).1.ext_apply, hz]
  let P : I × (Fin m → I) → RelativeImm f₀ := fun q =>
    ⟨W (σ q.1 * collarWeight q.2, q.2), hrel _⟩
  have hP : Continuous P := by
    refine (hW.comp (Continuous.prodMk ?_ continuous_snd)).subtype_mk _
    exact (unitInterval.continuous_symm.comp continuous_fst).mul
      (continuous_collarWeight.comp continuous_snd)
  refine ⟨⟨⟨P, hP⟩, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩
  · refine Subtype.ext ?_
    change W (σ 0 * collarWeight z, z) = W (collarWeight z, z)
    rw [unitInterval.symm_zero, one_mul]
  · refine Subtype.ext (DiskImm.eq_of_apply fun x => ?_)
    change (v z).1.ext x + ((σ 1 * collarWeight z : I) * rimCutoff η (x : 𝔼 k) : ℝ) • F z x =
      (v z).1 x
    rw [unitInterval.symm_one, zero_mul, Set.Icc.coe_zero, zero_mul, zero_smul, add_zero,
      (v z).1.ext_apply]
  · refine Subtype.ext ?_
    change W (σ t * collarWeight z, z) = W (collarWeight z, z)
    rw [collarWeight_of_mem hz, mul_zero]

theorem exists_smooth_approximation {Z V : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (δ : C(Z × Disk k, V))
    (hδ : ∀ z, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → δ (z, x) = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ om : Z → 𝔼 k → V, SmoothFamily om univ ∧ (∀ z, ContDiff ℝ ∞ (om z)) ∧
      (∀ z, FlatOnSphere (om z)) ∧ ∀ z, ∀ x : Disk k, ‖om z x - δ (z, x)‖ < ε := by
  let D : C(Disk k, C(Z, V)) := (δ.comp ContinuousMap.prodSwap).curry
  have huc : UniformContinuous D := CompactSpace.uniformContinuous_of_continuous D.continuous
  obtain ⟨ρ, hρ, hclose⟩ := (Metric.uniformContinuous_iff (α := Disk k) (β := C(Z, V))
    (f := D)).1 huc (ε / 3) (by positivity)
  have hδc : ∀ (z : Z) (x y : Disk k), dist (x : 𝔼 k) y < ρ →
      ‖δ (z, x) - δ (z, y)‖ < ε / 3 := by
    intro z x y h
    rw [← dist_eq_norm]
    exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := D x) (g := D y) z) (hclose h)
  have hnear : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ z, ∀ x : Disk k, 1 - 2 * η ≤ ‖(x : 𝔼 k)‖ ^ 2 →
      ‖δ (z, x)‖ < ε / 3 := by
    refine ⟨min (1 / 4) (ρ / 4), lt_min (by norm_num) (by positivity), min_le_left _ _,
      fun z x hx => ?_⟩
    have h1 := min_le_left (1 / 4 : ℝ) (ρ / 4)
    have h2 := min_le_right (1 / 4 : ℝ) (ρ / 4)
    have hx1 : ‖(x : 𝔼 k)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have hn : 1 - 2 * min (1 / 4) (ρ / 4) ≤ ‖(x : 𝔼 k)‖ := by
      have : ‖(x : 𝔼 k)‖ ^ 2 ≤ ‖(x : 𝔼 k)‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) hx1
      linarith
    have h0 : 0 < ‖(x : 𝔼 k)‖ := by linarith
    have hx0 : (x : 𝔼 k) ≠ 0 := norm_pos_iff.1 h0
    have hpn : ‖‖(x : 𝔼 k)‖⁻¹ • (x : 𝔼 k)‖ = 1 := norm_smul_inv_norm hx0
    let p : Disk k := ⟨‖(x : 𝔼 k)‖⁻¹ • (x : 𝔼 k), mem_closedBall_zero_iff.2 hpn.le⟩
    have hd : dist (x : 𝔼 k) p < ρ := by
      have he : (x : 𝔼 k) - p = (‖(x : 𝔼 k)‖ - 1) • (p : 𝔼 k) := by
        rw [sub_smul, one_smul, show ‖(x : 𝔼 k)‖ • (p : 𝔼 k) = x from smul_inv_smul₀ h0.ne' _]
      rw [dist_eq_norm, he, norm_smul, show ‖(p : 𝔼 k)‖ = 1 from hpn, mul_one, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      linarith
    have h := hδc z x p hd
    rwa [hδ z p (mem_sphere_zero_iff_norm.2 hpn), sub_zero] at h
  obtain ⟨η, hη0, hη4, hηδ⟩ := hnear
  obtain ⟨T, hTsub, hTf, hTc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : 𝔼 k) 1) hρ
  have : Fintype T := hTf.fintype
  let b : T → 𝔼 k → ℝ := fun i x => Real.smoothTransition (ρ ^ 2 - ‖x - i.1‖ ^ 2)
  have hbs : ∀ i, ContDiff ℝ ∞ (b i) := fun i =>
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hb0 : ∀ i x, 0 ≤ b i x := fun _ _ => Real.smoothTransition.nonneg _
  have hbpos : ∀ (i : T) (x : 𝔼 k), 0 < b i x ↔ ‖x - i.1‖ < ρ := by
    intro i x
    have h : 0 < b i x ↔ 0 < ρ ^ 2 - ‖x - i.1‖ ^ 2 := by
      constructor
      · intro h
        by_contra hc
        exact h.ne' (Real.smoothTransition.zero_of_nonpos (not_lt.1 hc))
      · exact Real.smoothTransition.pos_of_pos
    rw [h, sub_pos, pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero]
  let τ : 𝔼 k → ℝ := fun x => Real.smoothTransition (‖x‖ ^ 2 - 1)
  have hτs : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
  let S : 𝔼 k → ℝ := fun x => ∑ i, b i x + τ x
  have hSpos : ∀ x, 0 < S x := by
    intro x
    by_cases hx : ‖x‖ ≤ 1
    · have hx' := hTc (mem_closedBall_zero_iff.2 hx)
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx'
      have h1 : 0 < b ⟨i, hi⟩ x := (hbpos _ _).2 (mem_ball_iff_norm.1 hxi)
      have h2 : b ⟨i, hi⟩ x ≤ ∑ j, b j x :=
        Finset.single_le_sum (fun j _ => hb0 j x) (Finset.mem_univ _)
      exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le h1 h2) (Real.smoothTransition.nonneg _)
    · refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hb0 j x)
        (Real.smoothTransition.pos_of_pos ?_)
      have := one_lt_pow₀ (not_le.1 hx) two_ne_zero
      linarith
  have hSs : ContDiff ℝ ∞ S := (ContDiff.sum fun i _ => hbs i).add hτs
  let χ : 𝔼 k → ℝ := fun x => 1 - rimCutoff η x
  have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub (contDiff_rimCutoff η)
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  let p : T → Disk k := fun i => ⟨i.1, hTsub i.2⟩
  let om : Z → 𝔼 k → V := fun z x => ∑ i, (χ x * (b i x * (S x)⁻¹)) • δ (z, p i)
  have hcoef : ∀ i, ContDiff ℝ ∞ fun x => χ x * (b i x * (S x)⁻¹) := fun i =>
    hχs.mul ((hbs i).mul (hSs.inv fun x => (hSpos x).ne'))
  have hωs : ∀ z, ContDiff ℝ ∞ (om z) := fun z =>
    ContDiff.sum fun i _ => (hcoef i).smul contDiff_const
  have hsum : ∀ (s : Finset T), SmoothFamily (fun z x =>
      ∑ i ∈ s, (χ x * (b i x * (S x)⁻¹)) • δ (z, p i)) univ := by
    classical
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact SmoothFamily.of_contDiff contDiff_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((SmoothFamily.of_contDiff (hcoef a)).smul
        (SmoothFamily.param (δ.continuous.comp (Continuous.prodMk_left (p a))))).add ih
  have hχ0 : ∀ x : 𝔼 k, 1 - η ≤ ‖x‖ ^ 2 → χ x = 0 := fun x hx => by
    simp only [χ, rimCutoff_of_ge hη0 hx, sub_self]
  refine ⟨om, hsum Finset.univ, hωs, fun z j x hx => ?_, fun z x => ?_⟩
  · have h3 : 1 - η < ‖x‖ ^ 2 := by
      rw [mem_sphere_zero_iff_norm.1 hx]
      linarith
    have h2 : om z =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.pow 2)).mem_nhds h3] with y hy
      exact Finset.sum_eq_zero fun i _ => by rw [hχ0 y (le_of_lt hy), zero_mul, zero_smul]
    rw [(h2.iteratedFDeriv ℝ j).eq_of_nhds]
    exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := 𝔼 k) (F := V) (n := j)) x
  · have hx1 : ‖(x : 𝔼 k)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    have hτ0 : τ x = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      have := pow_le_one₀ (n := 2) (norm_nonneg (x : 𝔼 k)) hx1
      linarith
    set c : T → ℝ := fun i => b i x * (S x)⁻¹ with hc
    have hc0 : ∀ i, 0 ≤ c i := fun i => mul_nonneg (hb0 _ _) (inv_nonneg.2 (hSpos _).le)
    have hc1 : ∑ i, c i = 1 := by
      have hS : S x = ∑ i, b i x := by simp only [S, hτ0, add_zero]
      rw [hc, ← Finset.sum_mul, ← hS, mul_inv_cancel₀ (hSpos _).ne']
    have hcomb : ‖(∑ i, c i • δ (z, p i)) - δ (z, x)‖ ≤ ε / 3 := by
      have he : (∑ i, c i • δ (z, p i)) - δ (z, x) = ∑ i, c i • (δ (z, p i) - δ (z, x)) := by
        simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc1, one_smul]
      rw [he]
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ i ∈ Finset.univ, ‖c i • (δ (z, p i) - δ (z, x))‖ ≤ c i * (ε / 3) := by
        intro i _
        rw [norm_smul, Real.norm_of_nonneg (hc0 i)]
        by_cases hi : b i x = 0
        · rw [show c i = 0 by simp only [hc, hi, zero_mul], zero_mul, zero_mul]
        have h1 : ‖(x : 𝔼 k) - i.1‖ < ρ := (hbpos i x).1 (lt_of_le_of_ne (hb0 _ _) (Ne.symm hi))
        refine mul_le_mul_of_nonneg_left (hδc z (p i) x ?_).le (hc0 i)
        rwa [dist_comm, dist_eq_norm]
      refine (Finset.sum_le_sum hle).trans_eq ?_
      rw [← Finset.sum_mul, hc1, one_mul]
    have hω : om z x = χ x • ∑ i, c i • δ (z, p i) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm
    by_cases hr : 1 - 2 * η ≤ ‖(x : 𝔼 k)‖ ^ 2
    · have h1 := hηδ z x hr
      have h2 : ‖∑ i, c i • δ (z, p i)‖ < 2 * ε / 3 := by
        have := norm_le_norm_add_norm_sub' (∑ i, c i • δ (z, p i)) (δ (z, x))
        linarith
      have h3 : ‖om z x‖ < 2 * ε / 3 := by
        rw [hω, norm_smul, Real.norm_of_nonneg (hχ01 _).1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2) h2
      exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)
    · have h1 : χ x = 1 := by
        simp only [χ, rimCutoff_of_le hη0 (not_le.1 hr).le, sub_zero]
      rw [hω, h1, one_smul]
      linarith

end Novikov.WallSurgery.Smale
