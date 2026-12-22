module

public import Novikov.WallSurgery.Immersion.Smale.Restriction

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ}

theorem flatOnSphere_of_eq_zero_outside {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : 𝔼 k → V} (hG : ContDiff ℝ ∞ G) (h : ∀ x, 1 ≤ ‖x‖ → G x = 0) : FlatOnSphere G := by
  intro j x hx
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hc : Continuous (iteratedFDeriv ℝ j G) := hG.continuous_iteratedFDeriv (mod_cast le_top)
  have ho : ∀ y : 𝔼 k, 1 < ‖y‖ → iteratedFDeriv ℝ j G y = 0 := by
    intro y hy
    have he : G =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact h z (le_of_lt hz)
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := 𝔼 k) (F := V) (n := j)) y
  have ht : Filter.Tendsto (fun t : ℝ => (1 + t) • x) (𝓝[>] 0) (𝓝 x) := by
    have hc1 : Continuous fun t : ℝ => (1 + t) • x := by fun_prop
    have := (hc1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have h1 := (hc.tendsto x).comp ht
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t htp
  have htp' : (0 : ℝ) < t := htp
  refine (ho _ ?_).symm
  rw [norm_smul, hx1, mul_one, Real.norm_of_nonneg (by linarith)]
  linarith

def capGlue (α : 𝔼 k → 𝔼 n) (q : 𝔼 (k + 1)) : 𝔼 n :=
  if height k q ≤ -(1 / 2) then 0 else zeroOutside α (stereo k q)

theorem capGlue_cap (α : 𝔼 k → 𝔼 n) (x : 𝔼 k) : capGlue α (cap k x) = zeroOutside α x := by
  rw [capGlue, stereo_cap]
  split_ifs with h
  · have h1 : ¬‖x‖ ≤ 1 := fun hx => by
      have := (height_cap_nonneg_iff x).2 hx
      linarith
    rw [zeroOutside, ite_eq_right h1]
  · rfl

theorem capGlue_of_upper (α : 𝔼 k → 𝔼 n) {q : 𝔼 (k + 1)} (hq : ‖q‖ = 1) (h : 0 ≤ height k q) :
    capGlue α q = α (stereo k q) := by
  rw [capGlue, ite_eq_right (by linarith), zeroOutside, ite_eq_left (norm_stereo_le_one hq h)]

theorem capGlue_eventuallyEq_zero (α : 𝔼 k → 𝔼 n) {q : 𝔼 (k + 1)} (hq : q ≠ 0)
    (h : height k (retraction q) < 0) : capGlue α ∘ retraction =ᶠ[𝓝 q] fun _ => 0 := by
  have hc : ContinuousAt (fun y : 𝔼 (k + 1) => height k (retraction y)) q :=
    contDiff_height.continuous.continuousAt.comp (contDiffAt_retraction hq).continuousAt
  filter_upwards [hc.eventually_lt_const h, isOpen_compl_singleton.mem_nhds hq] with y hy hy0
  change capGlue α (retraction y) = 0
  rw [capGlue]
  split_ifs with h1
  · rfl
  have hn : ‖retraction y‖ = 1 := norm_retraction hy0
  have hne : 1 + height k (retraction y) ≠ 0 := by
    have := not_le.1 h1
    linarith
  have h2 : 1 < ‖stereo k (retraction y)‖ := by
    have h3 := sq_norm_stereo hn hne
    have h4 : 1 < ‖stereo k (retraction y)‖ ^ 2 := by
      have h5 : 0 < 1 + height k (retraction y) := by
        have := not_le.1 h1
        linarith
      rw [h3, one_lt_div h5]
      linarith
    exact (one_lt_pow_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
  exact ite_eq_right (not_le.2 h2)

theorem capGlue_eventuallyEq (α : 𝔼 k → 𝔼 n) {q : 𝔼 (k + 1)} (hq : q ≠ 0)
    (h : -(1 / 2) < height k (retraction q)) :
    capGlue α ∘ retraction =ᶠ[𝓝 q] zeroOutside α ∘ (stereo k ∘ retraction) := by
  have hc : ContinuousAt (fun y : 𝔼 (k + 1) => height k (retraction y)) q :=
    contDiff_height.continuous.continuousAt.comp (contDiffAt_retraction hq).continuousAt
  filter_upwards [hc.eventually_const_lt h] with y hy
  exact ite_eq_right (not_le.2 hy)

theorem contDiffAt_stereo_retraction {q : 𝔼 (k + 1)} (hq : q ≠ 0)
    (h : -(1 / 2) < height k (retraction q)) :
    ContDiffAt ℝ ∞ (stereo k ∘ retraction) q :=
  (contDiffAt_stereo (by linarith)).comp q (contDiffAt_retraction hq)

theorem contDiffOn_capGlue {α : 𝔼 k → 𝔼 n} (hα : ContDiff ℝ ∞ α) (hf : FlatOnSphere α) :
    ContDiffOn ℝ ∞ (capGlue α ∘ retraction) {0}ᶜ := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : height k (retraction q) < 0
  · exact contDiffAt_const.congr_of_eventuallyEq (capGlue_eventuallyEq_zero α hq h)
  have h' : -(1 / 2) < height k (retraction q) := by
    have := not_lt.1 h
    linarith
  exact ((contDiff_zeroOutside hα hf).contDiffAt.comp q
    (contDiffAt_stereo_retraction hq h')).congr_of_eventuallyEq (capGlue_eventuallyEq α hq h')

theorem smoothFamily_capGlue {Z : Type*} [TopologicalSpace Z] {α : Z → 𝔼 k → 𝔼 n}
    (hα : SmoothFamily α (closedBall (0 : 𝔼 k) 1)) (hs : ∀ z, ContDiff ℝ ∞ (α z))
    (hf : ∀ z, FlatOnSphere (α z)) :
    SmoothFamily (fun z => capGlue (α z) ∘ retraction) (sphere (0 : 𝔼 (k + 1)) 1) := by
  have hz := smoothFamily_zeroOutside hα hs hf
  set A : Set (𝔼 (k + 1)) := sphere 0 1 ∩ {q | height k q ≤ -(1 / 4)} with hA
  set B : Set (𝔼 (k + 1)) := sphere 0 1 ∩ {q | -(1 / 4) ≤ height k q} with hB
  have h1 : SmoothFamily (fun z => capGlue (α z) ∘ retraction) A := by
    refine (SmoothFamily.of_contDiff (contDiff_const (c := (0 : 𝔼 n)))).congr fun z q hq => ?_
    refine capGlue_eventuallyEq_zero _ (Sphere.ne_zero ⟨q, hq.1⟩) ?_
    rw [retraction_of_mem hq.1]
    have h : height k q ≤ -(1 / 4) := hq.2
    linarith
  have h2 : SmoothFamily (fun z => capGlue (α z) ∘ retraction) B := by
    have hmem : ∀ q ∈ B, q ≠ 0 ∧ -(1 / 2) < height k (retraction q) := by
      intro q hq
      refine ⟨Sphere.ne_zero ⟨q, hq.1⟩, ?_⟩
      rw [retraction_of_mem hq.1]
      have h : -(1 / 4) ≤ height k q := hq.2
      linarith
    have hi : SmoothFamily (fun (_ : Z) => stereo k ∘ retraction) B :=
      SmoothFamily.of_contDiffAt fun q hq =>
        contDiffAt_stereo_retraction (hmem q hq).1 (hmem q hq).2
    refine (hz.comp hi fun _ => mapsTo_univ _ _).congr fun z q hq => ?_
    exact capGlue_eventuallyEq _ (hmem q hq).1 (hmem q hq).2
  have hAc : IsClosed A :=
    isClosed_sphere.inter (isClosed_le contDiff_height.continuous continuous_const)
  have hBc : IsClosed B :=
    isClosed_sphere.inter (isClosed_le continuous_const contDiff_height.continuous)
  refine (h1.union h2 hAc hBc).mono fun q hq => ?_
  rcases le_total (height k q) (-(1 / 4)) with h | h
  exacts [Or.inl ⟨hq, h⟩, Or.inr ⟨hq, h⟩]

theorem fderiv_radial_apply_self {g : Sphere (k + 1) → 𝔼 n}
    (hg : ContDiffOn ℝ ∞ (radial g) {0}ᶜ) {x : 𝔼 (k + 1)}
    (hx : x ∈ sphere (0 : 𝔼 (k + 1)) 1) : fderiv ℝ (radial g) x x = 0 := by
  have hx0 : x ≠ 0 := Sphere.ne_zero ⟨x, hx⟩
  have hd : HasFDerivAt (radial g) (fderiv ℝ (radial g) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((hg.contDiffAt (isOpen_compl_singleton.mem_nhds hx0)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => radial g (r • x)) (fderiv ℝ (radial g) x x) 1 := by
    have h := hd.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
    rwa [one_smul] at h
  have h2 : (fun r : ℝ => radial g (r • x)) =ᶠ[𝓝 1] fun _ => radial g x := by
    filter_upwards [Ioi_mem_nhds one_pos] with r hr
    rw [radial_homogeneous g _ (smul_ne_zero (ne_of_gt hr) hx0), retraction_smul hx hr]
  exact h1.unique ((hasDerivAt_const (1 : ℝ) (radial g x)).congr_of_eventuallyEq h2)

def boundaryOfFraming (g g' : Sphere (k + 1) → 𝔼 n) (hg : ContDiffOn ℝ ∞ (radial g) {0}ᶜ)
    (hg' : ContDiffOn ℝ ∞ (radial g') {0}ᶜ)
    (hi : ∀ q : Sphere (k + 1), Injective (fderiv ℝ (radial g) q +
      (innerSL ℝ (q : 𝔼 (k + 1))).smulRight (radial g' q))) : BoundaryData (k + 1) n where
  g := g
  g' := g'
  contDiffOn_g := hg
  contDiffOn_g' := hg'
  immersion x v hv := by
    refine ⟨inner ℝ (x : 𝔼 (k + 1)) v, ?_⟩
    have hx : ‖(x : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    set w := v - inner ℝ (x : 𝔼 (k + 1)) v • (x : 𝔼 (k + 1)) with hw
    have h0 : (fderiv ℝ (radial g) x + (innerSL ℝ (x : 𝔼 (k + 1))).smulRight (radial g' x)) w =
        0 := by
      rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_sub_inner_smul hx, zero_smul, add_zero, hw, map_sub, map_smul,
        fderiv_radial_apply_self hg x.2, smul_zero, sub_zero, hv]
    exact sub_eq_zero.1 (hi x (h0.trans (map_zero _).symm))
  transversal x := by
    rintro ⟨v, hv⟩
    have hx : ‖(x : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hxx : inner ℝ (x : 𝔼 (k + 1)) x = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, hx, one_pow]
    set w := v - inner ℝ (x : 𝔼 (k + 1)) v • (x : 𝔼 (k + 1)) with hw
    have h0 : (fderiv ℝ (radial g) x + (innerSL ℝ (x : 𝔼 (k + 1))).smulRight (radial g' x)) w =
        (fderiv ℝ (radial g) x + (innerSL ℝ (x : 𝔼 (k + 1))).smulRight (radial g' x)) x := by
      simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [inner_sub_inner_smul hx, zero_smul, add_zero, hw, map_sub, map_smul,
        fderiv_radial_apply_self hg x.2, smul_zero, sub_zero, zero_add, hxx, one_smul,
        radial_apply, hv]
    have h1 := congrArg (inner ℝ (x : 𝔼 (k + 1))) (hi x h0)
    rw [inner_sub_inner_smul hx, hxx] at h1
    exact zero_ne_one h1

variable (hK : k + 1 ≤ n)

theorem radial_frame_add (A : 𝔼 (k + 1) → 𝔼 n) {y : 𝔼 (k + 1)} (hy : y ≠ 0) :
    radial (fun q : Sphere (k + 1) => frame₀ hK q + A q) y =
      (frame₀ hK ∘ retraction + A ∘ retraction) y := by
  have hm : retraction y ∈ sphere (0 : 𝔼 (k + 1)) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_retraction hy)
  rw [← radial_retraction _ hy, radial_apply _ ⟨_, hm⟩]
  rfl

theorem radial_frame_add_eventuallyEq (A : 𝔼 (k + 1) → 𝔼 n) {y : 𝔼 (k + 1)} (hy : y ≠ 0) :
    radial (fun q : Sphere (k + 1) => frame₀ hK q + A q) =ᶠ[𝓝 y]
      frame₀ hK ∘ retraction + A ∘ retraction := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
  exact radial_frame_add hK A hz

theorem contDiffOn_radial_frame_add {α : 𝔼 k → 𝔼 n} (hα : ContDiff ℝ ∞ α)
    (hf : FlatOnSphere α) :
    ContDiffOn ℝ ∞ (radial fun q : Sphere (k + 1) => frame₀ hK q + capGlue α q) {0}ᶜ := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_
    (radial_frame_add_eventuallyEq hK (capGlue α) hy))
  exact ((frame₀ hK).contDiff.contDiffAt.comp y (contDiffAt_retraction hy)).add
    ((contDiffOn_capGlue hα hf).contDiffAt (isOpen_compl_singleton.mem_nhds hy))

theorem smoothFamily_radial_frame_add {Z : Type*} [TopologicalSpace Z] {α : Z → 𝔼 k → 𝔼 n}
    (hα : SmoothFamily α (closedBall (0 : 𝔼 k) 1)) (hs : ∀ z, ContDiff ℝ ∞ (α z))
    (hf : ∀ z, FlatOnSphere (α z)) :
    SmoothFamily (fun z => radial fun q : Sphere (k + 1) => frame₀ hK q + capGlue (α z) q)
      (sphere (0 : 𝔼 (k + 1)) 1) := by
  have h1 : SmoothFamily (fun (_ : Z) => frame₀ hK ∘ retraction) (sphere (0 : 𝔼 (k + 1)) 1) :=
    SmoothFamily.of_contDiffAt fun q hq =>
      (frame₀ hK).contDiff.contDiffAt.comp q (contDiffAt_retraction (Sphere.ne_zero ⟨q, hq⟩))
  refine (h1.add (smoothFamily_capGlue hα hs hf)).congr fun z q hq => ?_
  exact radial_frame_add_eventuallyEq hK (capGlue (α z)) (Sphere.ne_zero ⟨q, hq⟩)

theorem framing_capGlue_upper {α β : 𝔼 k → 𝔼 n} (hα : ContDiff ℝ ∞ α) (hfα : FlatOnSphere α)
    {x : 𝔼 k} (hx : ‖x‖ ≤ 1) :
    fderiv ℝ (radial fun q : Sphere (k + 1) => frame₀ hK q + capGlue α q) (cap k x) +
      (innerSL ℝ (cap k x)).smulRight
        (radial (fun q : Sphere (k + 1) => frame₀ hK q + capGlue β q) (cap k x)) =
      frameAt (fderiv ℝ (hemispherePoint k n + α) x) (frame₀ hK (cap k x) + β x)
        (cap k x) := by
  have hm := cap_mem_sphere x
  have hn : ‖cap k x‖ = 1 := norm_cap x
  have h0 : cap k x ≠ 0 := Sphere.ne_zero ⟨_, hm⟩
  have hh : 0 ≤ height k (cap k x) := (height_cap_nonneg_iff x).2 hx
  have hne : 1 + height k (cap k x) ≠ 0 := one_add_height_ne_zero hh
  refine eq_frameAt hn hne (fun u => ?_) ?_
  · rw [stereo_cap, _root_.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_cap_fderiv_cap, zero_smul, add_zero]
    set f := radial fun q : Sphere (k + 1) => frame₀ hK q + capGlue α q with hf
    have he : f ∘ cap k = hemispherePoint k n + zeroOutside α := by
      funext y
      have hy0 : cap k y ≠ 0 := Sphere.ne_zero ⟨_, cap_mem_sphere y⟩
      change f (cap k y) = _
      rw [hf, radial_frame_add hK _ hy0]
      change frame₀ hK (retraction (cap k y)) + capGlue α (retraction (cap k y)) = _
      rw [retraction_of_mem (cap_mem_sphere y), capGlue_cap, Pi.add_apply,
        hemisphere_eq_comp hK]
      rfl
    have hfd : DifferentiableAt ℝ f (cap k x) :=
      ((contDiffOn_radial_frame_add hK hα hfα).contDiffAt
        (isOpen_compl_singleton.mem_nhds h0)).differentiableAt (by simp)
    have h1 := congrArg (fun g : 𝔼 k → 𝔼 n => fderiv ℝ g x) he
    rw [fderiv_comp x hfd ((contDiff_cap.differentiable (by simp)) x),
      fderiv_add (contDiff_hemispherePoint.differentiable (by simp) x)
        ((contDiff_zeroOutside hα hfα).differentiable (by simp) x),
      fderiv_zeroOutside hα hfα] at h1
    rw [fderiv_add (contDiff_hemispherePoint.differentiable (by simp) x)
      (hα.differentiable (by simp) x)]
    refine (DFunLike.congr_fun h1 u).trans ?_
    rw [zeroOutside, ite_eq_left hx]
  · rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      fderiv_radial_apply_self (contDiffOn_radial_frame_add hK hα hfα) hm, zero_add,
      real_inner_self_eq_norm_sq, hn, one_pow, one_smul, radial_frame_add hK _ h0]
    change frame₀ hK (retraction (cap k x)) + capGlue β (retraction (cap k x)) = _
    rw [retraction_of_mem hm, capGlue_of_upper β hn hh, stereo_cap]

theorem framing_capGlue_lower {α β : 𝔼 k → 𝔼 n} {q : 𝔼 (k + 1)}
    (hq : q ∈ sphere (0 : 𝔼 (k + 1)) 1) (hh : height k q < 0) :
    fderiv ℝ (radial fun q : Sphere (k + 1) => frame₀ hK q + capGlue α q) q +
      (innerSL ℝ q).smulRight
        (radial (fun q : Sphere (k + 1) => frame₀ hK q + capGlue β q) q) = frame₀ hK := by
  have h0 : q ≠ 0 := Sphere.ne_zero ⟨q, hq⟩
  have hn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hh' : height k (retraction q) < 0 := by rwa [retraction_of_mem hq]
  have hr : DifferentiableAt ℝ retraction q :=
    (contDiffAt_retraction h0).differentiableAt (by simp)
  have he : radial (fun q : Sphere (k + 1) => frame₀ hK q + capGlue α q) =ᶠ[𝓝 q]
      frame₀ hK ∘ retraction := by
    filter_upwards [radial_frame_add_eventuallyEq hK (capGlue α) h0,
      capGlue_eventuallyEq_zero α h0 hh'] with y h1 h2
    rw [h1, Pi.add_apply, h2, add_zero]
  have hg' : radial (fun q : Sphere (k + 1) => frame₀ hK q + capGlue β q) q = frame₀ hK q := by
    rw [radial_frame_add hK _ h0, Pi.add_apply,
      (capGlue_eventuallyEq_zero β h0 hh').self_of_nhds, add_zero, Function.comp_apply,
      retraction_of_mem hq]
  ext1 w
  rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he.fderiv_eq,
    hg', fderiv_comp q (frame₀ hK).differentiableAt hr, (frame₀ hK).fderiv,
    ContinuousLinearMap.comp_apply, fderiv_retraction hq, map_sub, map_smul, sub_add_cancel]

theorem compresses_framingMap
    (hΦ : Compresses (derivativeMap (hemisphereImm (k := k) hK))) :
    Compresses (framingMap (k := k) hK) := by
  intro m u v hv
  set f₀ := hemisphereImm (k := k) hK with hf₀
  have hf₀j : ∀ j, ∀ x ∈ sphere (0 : 𝔼 k) 1,
      iteratedFDeriv ℝ j f₀.ext x = iteratedFDeriv ℝ j (hemispherePoint k n) x := by
    intro j x hx
    exact iteratedFDeriv_eqOn_disk f₀.contDiff_ext contDiff_hemispherePoint
      (fun y hy => f₀.ext_apply ⟨y, hy⟩) j (sphere_subset_closedBall hx)
  have hcap0 : ∀ x : 𝔼 k, cap k x ≠ 0 := fun x => Sphere.ne_zero ⟨_, cap_mem_sphere x⟩
  let P : LowerData hK → 𝔼 k → 𝔼 n := fun b => radial b.1.g ∘ cap k
  have hPs : ∀ b, ContDiff ℝ ∞ (P b) := fun b => contDiff_iff_contDiffAt.2 fun x =>
    (b.1.contDiffOn_g.contDiffAt (isOpen_compl_singleton.mem_nhds (hcap0 x))).comp x
      contDiff_cap.contDiffAt
  have hPd : ∀ b x, fderiv ℝ (P b) x = framing b.1 (cap k x) ∘L fderiv ℝ (cap k) x := by
    intro b x
    rw [fderiv_comp x (differentiableAt_radial_g b.1 (hcap0 x))
      ((contDiff_cap.differentiable (by simp)) x)]
    ext1 w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, framing_apply,
      inner_cap_fderiv_cap, zero_smul, add_zero]
  have hPi : ∀ b x, Injective (fderiv ℝ (P b) x) := by
    intro b x a c h
    rw [hPd] at h
    have h1 := injective_framing b.1 (cap_mem_sphere x) h
    have h2 := congrArg (fderiv ℝ (stereo k) (cap k x)) h1
    exact (fderiv_stereo_fderiv_cap x a).symm.trans (h2.trans (fderiv_stereo_fderiv_cap x c))
  have hPout : ∀ b : LowerData hK, ∀ x : 𝔼 k, 1 ≤ ‖x‖ → P b x = hemispherePoint k n x := by
    intro b x hx
    have hh : height k (cap k x) ≤ 0 := by
      rw [height_cap]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (one_le_pow₀ hx)) (by positivity)
    change radial b.1.g (cap k x) = _
    rw [radial_apply b.1.g ⟨_, cap_mem_sphere x⟩, (b.2 ⟨_, cap_mem_sphere x⟩ hh).1,
      hemisphere_eq_comp hK]
    rfl
  let p₁ : LowerData hK → DiskImm k n := fun b =>
    ⟨fun x => P b x, P b, hPs b, fun _ => rfl, fun x _ => hPi b x⟩
  have hflat : ∀ b, FlatRel f₀ (p₁ b) := by
    intro b j x hx
    have h1 : FlatOnSphere (P b - hemispherePoint k n) :=
      flatOnSphere_of_eq_zero_outside ((hPs b).sub contDiff_hemispherePoint)
        fun y hy => sub_eq_zero.2 (hPout b y hy)
    have h2 : iteratedFDeriv ℝ j (p₁ b).ext x = iteratedFDeriv ℝ j (P b) x :=
      iteratedFDeriv_eqOn_disk (p₁ b).contDiff_ext (hPs b)
        (fun y hy => (p₁ b).ext_apply ⟨y, hy⟩) j (sphere_subset_closedBall hx)
    have h3 := h1 j x hx
    rw [iteratedFDeriv_sub_apply ((hPs b).contDiffAt.of_le (mod_cast le_top))
      (contDiff_hemispherePoint.contDiffAt.of_le (mod_cast le_top))] at h3
    change iteratedFDeriv ℝ j ((p₁ b).ext - f₀.ext) x = 0
    rw [iteratedFDeriv_sub_apply ((p₁ b).contDiff_ext.contDiffAt.of_le (mod_cast le_top))
      (f₀.contDiff_ext.contDiffAt.of_le (mod_cast le_top)), h2, hf₀j j x hx]
    exact h3
  have hPf : SmoothFamily P (closedBall (0 : 𝔼 k) 1) :=
    (smoothFamily_boundary (H := fun b : LowerData hK => b.1) continuous_subtype_val).1.comp
      (SmoothFamily.of_contDiff contDiff_cap) fun _ x _ => hcap0 x
  let p : C(LowerData hK, FlatImm f₀) :=
    ⟨fun b => ⟨p₁ b, hflat b⟩, (continuous_diskImm hPf hPs fun _ _ => rfl).subtype_mk _⟩
  have hDc : Continuous fun x : 𝔼 k => fderiv ℝ (cap k) x :=
    contDiff_cap.continuous_fderiv (by simp)
  have hqc : Continuous fun a : LowerFrame hK × Disk k =>
      a.1.1 (capSphere a.2) ∘L fderiv ℝ (cap k) a.2 := by
    have h1 : Continuous fun a : LowerFrame hK × Disk k => a.1.1 (capSphere a.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_capSphere.comp (continuous_subtype_val.comp continuous_snd)))
    exact h1.clm_comp (hDc.comp (continuous_subtype_val.comp continuous_snd))
  let qf : LowerFrame hK → C(Disk k, 𝔼 k →L[ℝ] 𝔼 n) := fun φ =>
    ⟨fun x => φ.1 (capSphere x) ∘L fderiv ℝ (cap k) x, hqc.comp (Continuous.prodMk_right φ)⟩
  have heq : ∀ x : 𝔼 k, x ∈ sphere (0 : 𝔼 k) 1 → height k (cap k x) = 0 := by
    intro x hx
    rw [height_cap, mem_sphere_zero_iff_norm.1 hx, one_pow, sub_self, zero_div]
  have hqm : ∀ φ : LowerFrame hK, (∀ x, Injective (qf φ x)) ∧
      ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → qf φ x = f₀.deriv x := by
    intro φ
    refine ⟨fun x => (φ.2.1 _).comp fun a c h => ?_, fun x hx => ?_⟩
    · have h2 := congrArg (fderiv ℝ (stereo k) (cap k x)) h
      exact (fderiv_stereo_fderiv_cap (x : 𝔼 k) a).symm.trans
        (h2.trans (fderiv_stereo_fderiv_cap (x : 𝔼 k) c))
    · change φ.1 (capSphere x) ∘L fderiv ℝ (cap k) x = f₀.deriv x
      rw [φ.2.2 (capSphere x) (heq x hx).le, hf₀, hemisphereImm_deriv]
  let q : C(LowerFrame hK, RelativeFrame f₀) :=
    ⟨fun φ => ⟨qf φ, hqm φ⟩,
      (ContinuousMap.continuous_of_continuous_uncurry qf hqc).subtype_mk _⟩
  have hcomm : ∀ b : LowerData hK,
      derivativeMap f₀ (flatToRelative f₀ (p b)) = q (framingMap hK b) := by
    intro b
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change (p₁ b).deriv x = framing b.1 (cap k x) ∘L fderiv ℝ (cap k) x
    rw [(p₁ b).deriv_eq_fderiv (hPs b) (fun _ => rfl), hPd]
  obtain ⟨w₀, hw₀, ⟨H⟩⟩ := hΦ.comp (compresses_flatToRelative f₀) m
    (ContinuousMap.comp p u) (ContinuousMap.comp q v) fun z => by
      change q (v z) = derivativeMap f₀ (flatToRelative f₀ (p (u z)))
      rw [hcomm, hv z]
  have hθc : Continuous fun a : I × (Fin m → I) × Disk k => (H.symm (a.1, a.2.1)).1 a.2.2 :=
    continuous_eval.comp ((continuous_subtype_val.comp (H.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd))
  let θ : C(I × (Fin m → I) × Disk k, 𝔼 k →L[ℝ] 𝔼 n) := ⟨_, hθc⟩
  have hθ0 : ∀ (z : Fin m → I) (x : Disk k),
      θ (0, z, x) = (v z).1 (capSphere x) ∘L fderiv ℝ (cap k) x := by
    intro z x
    change (H.symm (0, z)).1 x = _
    rw [H.symm.apply_zero]
    rfl
  have hθ1 : ∀ (z : Fin m → I) (x : Disk k), θ (1, z, x) = (w₀ z).1.deriv x := by
    intro z x
    change (H.symm (1, z)).1 x = _
    rw [H.symm.apply_one]
    rfl
  have hθi : ∀ a, Injective (θ a) := fun a => (H.symm (a.1, a.2.1)).2.1 a.2.2
  have hθb : ∀ (t : I) (z : Fin m → I) (x : Disk k), (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      θ (t, z, x) = frame₀ hK ∘L fderiv ℝ (cap k) x := fun t z x hx => by
    change (H.symm (t, z)).1 x = _
    rw [(H.symm (t, z)).2.2 x hx, hf₀, hemisphereImm_deriv]
  have hθr : ∀ (t : I) (z : Fin m → I), z ∈ Cube.boundary (Fin m) → ∀ x : Disk k,
      θ (t, z, x) = θ (0, z, x) := fun t z hz x => by
    change (H.symm (t, z)).1 x = (H.symm (0, z)).1 x
    rw [H.symm.eq_fst t hz, H.symm.eq_fst 0 hz]
  have hν₀c : Continuous fun a : (Fin m → I) × Disk k => (v a.1).1 (capSphere a.2) (cap k a.2) := by
    have h1 : Continuous fun a : (Fin m → I) × Disk k => (v a.1).1 (capSphere a.2) :=
      continuous_eval.comp ((continuous_subtype_val.comp (v.continuous.comp continuous_fst)).prodMk
        (continuous_capSphere.comp (continuous_subtype_val.comp continuous_snd)))
    exact h1.clm_apply (contDiff_cap.continuous.comp (continuous_subtype_val.comp continuous_snd))
  let ν₀ : C((Fin m → I) × Disk k, 𝔼 n) := ⟨_, hν₀c⟩
  have hν₀t : ∀ a, ν₀ a ∉ range (θ (0, a)) := by
    rintro ⟨z, x⟩ ⟨d, hd⟩
    rw [hθ0] at hd
    have h1 := (v z).2.1 (capSphere x) hd
    have h2 := congrArg (inner ℝ (cap k x)) h1
    have h3 : inner ℝ (cap k x) (cap k x) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, norm_cap, one_pow]
    exact zero_ne_one ((inner_cap_fderiv_cap (x : 𝔼 k) d).symm.trans (h2.trans h3))
  obtain ⟨ν, hν0, hνt, hνc⟩ := exists_transport θ hθi ν₀ hν₀t
  have hνb : ∀ (t : I) (z : Fin m → I) (x : Disk k), (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      ν (t, z, x) = frame₀ hK (cap k x) := by
    intro t z x hx
    rw [hνc (z, x) (fun s => (hθb s z x hx).trans (hθb 0 z x hx).symm)]
    change (v z).1 (capSphere x) (cap k x) = _
    rw [(v z).2.2 (capSphere x) (heq x hx).le]
  have hνr : ∀ (t : I) (z : Fin m → I), z ∈ Cube.boundary (Fin m) → ∀ x : Disk k,
      ν (t, z, x) = ν₀ (z, x) := fun t z hz x => hνc (z, x) (fun s => hθr s z hz x) t
  let cz : (Fin m → I) → Fin m → I := fun z => stretch (1 / 2, z)
  have hcz : Continuous cz := continuous_stretch.comp (Continuous.prodMk_right (1 / 2))
  have hczb : ∀ z, 1 / 2 ≤ ‖centered z‖ → cz z ∈ Cube.boundary (Fin m) := fun z hz =>
    stretch_mem_boundary le_rfl (by linarith)
  have hczz : ∀ z ∈ Cube.boundary (Fin m), cz z = z := fun z hz =>
    stretch_of_mem hz (by norm_num)
  have hθ1c : Continuous fun a : (Fin m → I) × Disk k => θ (1, cz a.1, a.2) :=
    θ.continuous.comp (continuous_const.prodMk ((hcz.comp continuous_fst).prodMk continuous_snd))
  have hν1c : Continuous fun a : (Fin m → I) × Disk k => ν (1, cz a.1, a.2) :=
    ν.continuous.comp (continuous_const.prodMk ((hcz.comp continuous_fst).prodMk continuous_snd))
  let θ₁ : C((Fin m → I) × Disk k, 𝔼 k →L[ℝ] 𝔼 n) := ⟨_, hθ1c⟩
  let ν₁ : C((Fin m → I) × Disk k, 𝔼 n) := ⟨_, hν1c⟩
  have hmargin : ∃ r : ℝ, 0 < r ∧ ∀ a, r ≤ ‖normalProjection (θ₁ a) (ν₁ a)‖ := by
    have hc : Continuous fun a => ‖normalProjection (θ₁ a) (ν₁ a)‖ := by
      have hN : Continuous fun a => normalProjection (θ₁ a) :=
        continuous_iff_continuousAt.2 fun a =>
          (contDiffAt_normalProjection (hθi (1, cz a.1, a.2))).continuousAt.comp_of_eq
            θ₁.continuous.continuousAt rfl
      exact (hN.clm_apply ν₁.continuous).norm
    obtain ⟨r, hr, hrle⟩ := isCompact_univ.exists_forall_le' hc.continuousOn fun a _ =>
      norm_pos_iff.2 (normalProjection_ne_zero (hνt 1 (cz a.1, a.2)))
    exact ⟨r, hr, fun a => hrle a (mem_univ _)⟩
  obtain ⟨r, hr, hrle⟩ := hmargin
  have hδc : Continuous fun a : (Fin m → I) × Disk k => ν₁ a - frame₀ hK (cap k a.2) :=
    ν₁.continuous.sub ((frame₀ hK).continuous.comp
      (contDiff_cap.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨ω₁, hωf, hωs, hωfl, hωa⟩ := exists_smooth_approximation
    (δ := ⟨_, hδc⟩) (fun z x hx => sub_eq_zero.2 (hνb 1 (cz z) x hx)) hr
  let B : Set (Fin m → I) := {z | 1 / 2 ≤ ‖centered z‖}
  let ub : B → LowerData hK := fun z => u ⟨cz z.1, hczb z.1 z.2⟩
  have hub : Continuous ub :=
    u.continuous.comp ((hcz.comp continuous_subtype_val).subtype_mk _)
  let Ex : B → 𝔼 k → 𝔼 n := fun z x => radial (ub z).1.g' (cap k x) - frame₀ hK (cap k x)
  have hExs : ∀ z, ContDiff ℝ ∞ (Ex z) := fun z =>
    (contDiff_iff_contDiffAt.2 fun x => ((ub z).1.contDiffOn_g'.contDiffAt
      (isOpen_compl_singleton.mem_nhds (hcap0 x))).comp x contDiff_cap.contDiffAt).sub
      ((frame₀ hK).contDiff.comp contDiff_cap)
  have hExout : ∀ z x, 1 ≤ ‖x‖ → Ex z x = 0 := by
    intro z x hx
    have hh : height k (cap k x) ≤ 0 := by
      rw [height_cap]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (one_le_pow₀ hx)) (by positivity)
    refine sub_eq_zero.2 ?_
    rw [radial_apply (ub z).1.g' ⟨_, cap_mem_sphere x⟩]
    exact ((ub z).2 ⟨_, cap_mem_sphere x⟩ hh).2
  have hExf : SmoothFamily Ex (closedBall (0 : 𝔼 k) 1) := by
    have h1 := (smoothFamily_boundary (H := fun z : B => (ub z).1)
      (continuous_subtype_val.comp hub)).2.comp (s := closedBall (0 : 𝔼 k) 1)
      (SmoothFamily.of_contDiff contDiff_cap) fun _ x _ => hcap0 x
    exact h1.sub (SmoothFamily.of_contDiff ((frame₀ hK).contDiff.comp contDiff_cap))
  let R : (Fin m → I) → 𝔼 k → 𝔼 n := fun z => if h : 1 / 2 ≤ ‖centered z‖ then Ex ⟨z, h⟩ else 0
  let μ : (Fin m → I) → ℝ := fun z => collarWeight z
  have hμ : Continuous μ := continuous_subtype_val.comp continuous_collarWeight
  let β : (Fin m → I) → 𝔼 k → 𝔼 n := fun z x => μ z • ω₁ z x + (1 - μ z) • R z x
  have hμ1 : ∀ z, ‖centered z‖ ≤ 1 / 2 → μ z = 1 := fun z hz => by
    simp only [μ, collarWeight_of_le hz, Set.Icc.coe_one]
  have hβin : ∀ z, ‖centered z‖ ≤ 1 / 2 → β z = ω₁ z := fun z hz => by
    funext x
    simp only [β, hμ1 z hz, one_smul, sub_self, zero_smul, add_zero]
  have hβout : ∀ z (h : 1 / 2 ≤ ‖centered z‖), β z = fun x =>
      μ z • ω₁ z x + (1 - μ z) • Ex ⟨z, h⟩ x := fun z h => by
    funext x
    simp only [β, R, dite_eq_left h]
  have hβs : ∀ z, ContDiff ℝ ∞ (β z) := by
    intro z
    by_cases h : ‖centered z‖ ≤ 1 / 2
    · rw [hβin z h]
      exact hωs z
    rw [hβout z (not_le.1 h).le]
    exact ((hωs z).const_smul _).add ((hExs _).const_smul _)
  have hβfl : ∀ z, FlatOnSphere (β z) := by
    intro z
    by_cases h : ‖centered z‖ ≤ 1 / 2
    · rw [hβin z h]
      exact hωfl z
    have h' := (not_le.1 h).le
    rw [hβout z h']
    have hEf : FlatOnSphere (Ex ⟨z, h'⟩) := flatOnSphere_of_eq_zero_outside (hExs _) (hExout _)
    intro j x hx
    have h1 := iteratedFDeriv_smul_eq_zero (φ := fun _ : 𝔼 k => μ z) contDiff_const (hωs z)
      (fun i => hωfl z i x hx) j
    have h2 := iteratedFDeriv_smul_eq_zero (φ := fun _ : 𝔼 k => 1 - μ z) contDiff_const
      (hExs ⟨z, h'⟩) (fun i => hEf i x hx) j
    rw [show (fun x => μ z • ω₁ z x + (1 - μ z) • Ex ⟨z, h'⟩ x) =
        (fun y => μ z • ω₁ z y) + fun y => (1 - μ z) • Ex ⟨z, h'⟩ y from rfl,
      iteratedFDeriv_add_apply (((hωs z).const_smul _).contDiffAt.of_le (mod_cast le_top))
        (((hExs _).const_smul _).contDiffAt.of_le (mod_cast le_top)), h1, h2, add_zero]
  have hωb : SmoothFamily ω₁ (closedBall (0 : 𝔼 k) 1) := hωf.mono (subset_univ _)
  have hβf : SmoothFamily β (closedBall (0 : 𝔼 k) 1) := by
    refine SmoothFamily.of_cover (A := {z | ‖centered z‖ ≤ 1 / 2}) (B := B)
      (isClosed_le continuous_centered.norm continuous_const)
      (isClosed_le continuous_const continuous_centered.norm)
      (fun z => le_total ‖centered z‖ (1 / 2)) ?_ ?_
      isClosed_closedBall
    · refine (hωb.reindex (φ := fun z : {z : Fin m → I | ‖centered z‖ ≤ 1 / 2} => z.1)
        continuous_subtype_val).congr fun z x _ => ?_
      rw [hβin z.1 z.2]
    · have hm : SmoothFamily (fun (z : B) (_ : 𝔼 k) => μ z.1) (closedBall (0 : 𝔼 k) 1) :=
        SmoothFamily.param (hμ.comp continuous_subtype_val)
      have h1m : SmoothFamily (fun (z : B) (_ : 𝔼 k) => 1 - μ z.1) (closedBall (0 : 𝔼 k) 1) :=
        SmoothFamily.param (continuous_const.sub (hμ.comp continuous_subtype_val))
      refine ((hm.smul (hωb.reindex (φ := fun z : B => z.1) continuous_subtype_val)).add
        (h1m.smul hExf)).congr fun z x _ => ?_
      rw [hβout z.1 z.2]
  have hβ0 : ∀ z, ∀ x : 𝔼 k, x ∈ sphere (0 : 𝔼 k) 1 → β z x = 0 := fun z x hx =>
    (hβfl z).apply hx
  let om : (Fin m → I) × Disk k → 𝔼 n := fun a => frame₀ hK (cap k a.2) + β a.1 a.2
  have hωc : Continuous om := by
    refine ((frame₀ hK).continuous.comp
      (contDiff_cap.continuous.comp (continuous_subtype_val.comp continuous_snd))).add ?_
    exact hβf.continuousOn_eval.comp_continuous (f := fun a : (Fin m → I) × Disk k =>
      (a.1, (a.2 : 𝔼 k))) (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun a => ⟨mem_univ _, a.2.2⟩
  have hδB : ∀ z (h : 1 / 2 ≤ ‖centered z‖) (x : Disk k),
      ν₁ (z, x) - frame₀ hK (cap k x) = Ex ⟨z, h⟩ x := by
    intro z h x
    change ν (1, cz z, x) - _ = radial (ub ⟨z, h⟩).1.g' (cap k x) - _
    rw [hνr 1 (cz z) (hczb z h) x]
    change (v (cz z)).1 (capSphere x) (cap k x) - _ = _
    rw [hv ⟨cz z, hczb z h⟩, framingMap_apply]
    change framing (ub ⟨z, h⟩).1 (cap k x) (cap k x) - _ = _
    exact congrArg (fun a => a - frame₀ hK (cap k x))
      (framing_apply_self (ub ⟨z, h⟩).1 (cap_mem_sphere (x : 𝔼 k)))
  have hclose : ∀ a : (Fin m → I) × Disk k, ‖om a - ν₁ a‖ < r := by
    rintro ⟨z, x⟩
    have h := hωa z x
    change ‖ω₁ z x - (ν₁ (z, x) - frame₀ hK (cap k x))‖ < r at h
    by_cases hz : ‖centered z‖ ≤ 1 / 2
    · have he : om (z, x) - ν₁ (z, x) = ω₁ z x - (ν₁ (z, x) - frame₀ hK (cap k x)) := by
        simp only [om, hβin z hz]
        abel
      rwa [he]
    have hz' := (not_le.1 hz).le
    have he : om (z, x) - ν₁ (z, x) =
        μ z • (ω₁ z x - (ν₁ (z, x) - frame₀ hK (cap k x))) := by
      simp only [om, hβout z hz']
      rw [← hδB z hz' x]
      module
    rw [he, norm_smul, Real.norm_of_nonneg (collarWeight z).2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (collarWeight z).2.2) h
  have hωb1 : ∀ a : (Fin m → I) × Disk k, (a.2 : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      om a = frame₀ hK (cap k a.2) := fun a ha => by
    simp only [om, hβ0 a.1 a.2 ha, add_zero]
  have hωr : ∀ z ∈ Cube.boundary (Fin m), ∀ x : Disk k, om (z, x) = ν₁ (z, x) := by
    intro z hz x
    have h1 : 1 / 2 ≤ ‖centered z‖ := by
      rw [norm_centered_of_mem hz]
      norm_num
    have h0 : μ z = 0 := by simp only [μ, collarWeight_of_mem hz, Set.Icc.coe_zero]
    have h2 := hδB z h1 x
    simp only [om, hβout z h1, h0, zero_smul, sub_zero, one_smul, zero_add]
    rw [← h2, add_sub_cancel]
  let α : (Fin m → I) → 𝔼 k → 𝔼 n := fun z => (w₀ (cz z)).1.ext - hemispherePoint k n
  have hαs : ∀ z, ContDiff ℝ ∞ (α z) := fun z =>
    (w₀ (cz z)).1.contDiff_ext.sub contDiff_hemispherePoint
  have hαfl : ∀ z, FlatOnSphere (α z) := by
    intro z j x hx
    have h1 := (w₀ (cz z)).2 j x hx
    change iteratedFDeriv ℝ j ((w₀ (cz z)).1.ext - f₀.ext) x = 0 at h1
    rw [iteratedFDeriv_sub_apply ((w₀ (cz z)).1.contDiff_ext.contDiffAt.of_le (mod_cast le_top))
      (f₀.contDiff_ext.contDiffAt.of_le (mod_cast le_top)), hf₀j j x hx] at h1
    change iteratedFDeriv ℝ j ((w₀ (cz z)).1.ext - hemispherePoint k n) x = 0
    rw [iteratedFDeriv_sub_apply ((w₀ (cz z)).1.contDiff_ext.contDiffAt.of_le (mod_cast le_top))
      (contDiff_hemispherePoint.contDiffAt.of_le (mod_cast le_top))]
    exact h1
  have hw₀c : Continuous fun z => (w₀ (cz z)).1 :=
    continuous_subtype_val.comp (w₀.continuous.comp hcz)
  have hαf : SmoothFamily α (closedBall (0 : 𝔼 k) 1) :=
    (smoothFamily_ext hw₀c).sub (SmoothFamily.of_contDiff contDiff_hemispherePoint)
  have hsum : ∀ z, hemispherePoint k n + α z = (w₀ (cz z)).1.ext := fun z =>
    add_sub_cancel _ _
  have hDw : ∀ z (x : Disk k), fderiv ℝ (hemispherePoint k n + α z) x = θ₁ (z, x) := by
    intro z x
    rw [hsum]
    exact (hθ1 (cz z) x).symm
  have hθ1b : ∀ z, ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      θ₁ (z, x) = frame₀ hK ∘L fderiv ℝ (cap k) x := fun z x hx => hθb 1 (cz z) x hx
  have htr : ∀ (a : (Fin m → I) × Disk k) (y : 𝔼 n), ‖y - ν₁ a‖ < r → y ∉ range (θ₁ a) := by
    rintro a y hy ⟨d, rfl⟩
    have h1 := norm_normalProjection_apply_le_sub (hθi (1, cz a.1, a.2)) d (ν₁ a)
    change ‖normalProjection (θ₁ a) (ν₁ a)‖ ≤ ‖θ₁ a d - ν₁ a‖ at h1
    exact absurd (lt_of_le_of_lt ((hrle a).trans h1) hy) (lt_irrefl _)
  let gW : (Fin m → I) → Sphere (k + 1) → 𝔼 n := fun z q => frame₀ hK q + capGlue (α z) q
  let gW' : (Fin m → I) → Sphere (k + 1) → 𝔼 n := fun z q => frame₀ hK q + capGlue (β z) q
  have hframe : ∀ z (q : Sphere (k + 1)) (h : 0 ≤ height k q),
      fderiv ℝ (radial (gW z)) q + (innerSL ℝ (q : 𝔼 (k + 1))).smulRight (radial (gW' z) q) =
        frameAt (θ₁ (z, diskPoint q h)) (om (z, diskPoint q h)) q := by
    intro z q h
    have hq1 : ‖(q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
    have hcap : cap k (stereo k q) = q := cap_stereo hq1 (one_add_height_ne_zero h)
    have hx : ‖stereo k (q : 𝔼 (k + 1))‖ ≤ 1 := norm_stereo_le_one hq1 h
    have h1 := framing_capGlue_upper hK (β := β z) (hαs z) (hαfl z) hx
    rw [hcap] at h1
    refine h1.trans ?_
    congr 1
    · exact hDw z (diskPoint q h)
    · change _ = frame₀ hK (cap k (stereo k q)) + β z (stereo k q)
      rw [hcap]
  have hlow : ∀ z (q : Sphere (k + 1)), height k q < 0 →
      fderiv ℝ (radial (gW z)) q + (innerSL ℝ (q : 𝔼 (k + 1))).smulRight (radial (gW' z) q) =
        frame₀ hK := fun z q h => framing_capGlue_lower hK q.2 h
  have hinjW : ∀ z (q : Sphere (k + 1)), Injective (fderiv ℝ (radial (gW z)) q +
      (innerSL ℝ (q : 𝔼 (k + 1))).smulRight (radial (gW' z) q)) := by
    intro z q
    by_cases h : 0 ≤ height k q
    · rw [hframe z q h]
      exact injective_frameAt (hθi _) (htr _ _ (hclose _)) (mem_sphere_zero_iff_norm.1 q.2)
        (one_add_height_ne_zero h)
    · rw [hlow z q (not_le.1 h)]
      exact (inclusion hK).injective
  let bW : (Fin m → I) → BoundaryData (k + 1) n := fun z =>
    boundaryOfFraming (gW z) (gW' z) (contDiffOn_radial_frame_add hK (hαs z) (hαfl z))
      (contDiffOn_radial_frame_add hK (hβs z) (hβfl z)) (hinjW z)
  have hglow : ∀ (γ : 𝔼 k → 𝔼 n), FlatOnSphere γ → ∀ q : Sphere (k + 1), height k q ≤ 0 →
      capGlue γ q = 0 := by
    intro γ hγ q h
    rw [capGlue]
    split_ifs with h1
    · rfl
    have hq1 : ‖(q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
    have hne : 1 + height k (q : 𝔼 (k + 1)) ≠ 0 := by
      have := not_le.1 h1
      linarith
    have h2 := one_le_norm_stereo hq1 hne h
    rw [zeroOutside]
    split_ifs with h3
    · exact hγ.apply (mem_sphere_zero_iff_norm.2 (le_antisymm h3 h2))
    · rfl
  have hbW : ∀ z, ∀ q : Sphere (k + 1), height k q ≤ 0 →
      (bW z).g q = inclusion hK q ∧ (bW z).g' q = inclusion hK q := by
    intro z q h
    refine ⟨?_, ?_⟩
    · change frame₀ hK q + capGlue (α z) q = inclusion hK q
      rw [hglow _ (hαfl z) q h, add_zero]
      rfl
    · change frame₀ hK q + capGlue (β z) q = inclusion hK q
      rw [hglow _ (hβfl z) q h, add_zero]
      rfl
  have hbWc : Continuous bW := by
    have hj : ∀ (γ : (Fin m → I) → 𝔼 k → 𝔼 n), SmoothFamily γ (closedBall (0 : 𝔼 k) 1) →
        (∀ z, ContDiff ℝ ∞ (γ z)) → (∀ z, FlatOnSphere (γ z)) → ∀ j,
        Continuous fun a : (Fin m → I) × Sphere (k + 1) => iteratedFDeriv ℝ j
          (radial fun q : Sphere (k + 1) => frame₀ hK q + capGlue (γ a.1) q) a.2 := by
      intro γ h1 h2 h3 j
      exact ((smoothFamily_radial_frame_add hK h1 h2 h3).continuousOn j).comp_continuous
        (f := fun a : (Fin m → I) × Sphere (k + 1) => (a.1, (a.2 : 𝔼 (k + 1))))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun a => ⟨mem_univ _, a.2.2⟩
    exact BoundaryData.continuous_of_jets (b := bW) (hj α hαf hαs hαfl) (hj β hβf hβs hβfl)
  let w : C(Fin m → I, LowerData hK) :=
    ⟨fun z => ⟨bW z, hbW z⟩, hbWc.subtype_mk _⟩
  refine ⟨w, fun z => ?_, ?_⟩
  · have hz := z.2
    have h1 : 1 / 2 ≤ ‖centered (z : Fin m → I)‖ := by
      rw [norm_centered_of_mem hz]
      norm_num
    have hc1 : cz z = z := hczz _ hz
    have hub1 : ub ⟨z, h1⟩ = u z := congrArg u (Subtype.ext hc1)
    have h0 : μ z = 0 := by simp only [μ, collarWeight_of_mem hz, Set.Icc.coe_zero]
    have hα1 : ∀ x : Disk k, α z x = radial (u z).1.g (cap k x) - hemispherePoint k n x := by
      intro x
      change (w₀ (cz z)).1.ext x - _ = _
      rw [hc1, hw₀ z]
      change (p (u z)).1.ext x - hemispherePoint k n x = _
      rw [(p (u z)).1.ext_apply]
      rfl
    refine Subtype.ext (BoundaryData.eq_of_eq (funext fun q => ?_) (funext fun q => ?_))
    · by_cases hq : height k q ≤ 0
      · exact ((hbW z q hq).1).trans ((u z).2 q hq).1.symm
      have hh := (not_le.1 hq).le
      have hq1 : ‖(q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
      have hcap : cap k (stereo k q) = q := cap_stereo hq1 (one_add_height_ne_zero hh)
      change frame₀ hK q + capGlue (α z) q = (u z).1.g q
      rw [capGlue_of_upper _ hq1 hh]
      have h2 := hα1 (diskPoint q hh)
      change α z (stereo k q) = radial (u z).1.g (cap k (stereo k q)) -
        hemispherePoint k n (stereo k q) at h2
      rw [h2, hemisphere_eq_comp hK, Function.comp_apply, hcap, add_sub_cancel, radial_apply]
    · by_cases hq : height k q ≤ 0
      · exact ((hbW z q hq).2).trans ((u z).2 q hq).2.symm
      have hh := (not_le.1 hq).le
      have hq1 : ‖(q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
      have hcap : cap k (stereo k q) = q := cap_stereo hq1 (one_add_height_ne_zero hh)
      change frame₀ hK q + capGlue (β z) q = (u z).1.g' q
      rw [capGlue_of_upper _ hq1 hh, hβout z h1]
      simp only [h0, zero_smul, sub_zero, one_smul, zero_add]
      change frame₀ hK q + (radial (ub ⟨z, h1⟩).1.g' (cap k (stereo k q)) -
        frame₀ hK (cap k (stereo k q))) = _
      rw [hub1, hcap, add_sub_cancel, radial_apply]
  have hΨw : ∀ z (q : Sphere (k + 1)), (framingMap hK (w z)).1 q =
      fderiv ℝ (radial (gW z)) q + (innerSL ℝ (q : 𝔼 (k + 1))).smulRight (radial (gW' z) q) :=
    fun _ _ => rfl
  let νs : C((I × (Fin m → I)) × Disk k, 𝔼 n) :=
    ⟨fun a => (1 - (a.1.1 : ℝ)) • om (a.1.2, a.2) + (a.1.1 : ℝ) • ν₁ (a.1.2, a.2), by
      have h1 : Continuous fun a : (I × (Fin m → I)) × Disk k => (a.1.2, a.2) :=
        (continuous_snd.comp continuous_fst).prodMk continuous_snd
      have ht : Continuous fun a : (I × (Fin m → I)) × Disk k => (a.1.1 : ℝ) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      exact ((continuous_const.sub ht).smul (hωc.comp h1)).add (ht.smul (ν₁.continuous.comp h1))⟩
  let θs : C((I × (Fin m → I)) × Disk k, 𝔼 k →L[ℝ] 𝔼 n) :=
    ⟨fun a => θ₁ (a.1.2, a.2), θ₁.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  have hνst : ∀ a, νs a ∉ range (θs a) := by
    intro a
    refine htr (a.1.2, a.2) _ ?_
    have he : νs a - ν₁ (a.1.2, a.2) =
        (1 - (a.1.1 : ℝ)) • (om (a.1.2, a.2) - ν₁ (a.1.2, a.2)) := by
      change (1 - (a.1.1 : ℝ)) • om (a.1.2, a.2) + (a.1.1 : ℝ) • ν₁ (a.1.2, a.2) - _ = _
      module
    rw [he, norm_smul, Real.norm_of_nonneg (by linarith [a.1.1.2.2])]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by linarith [a.1.1.2.1]))
      (hclose _)
  let G₁ := gluedFrame hK θs νs (fun a => hθi _) hνst
    (fun p x hx => hθ1b p.2 x hx) (fun p x hx => by
      change (1 - (p.1 : ℝ)) • om (p.2, x) + (p.1 : ℝ) • ν (1, cz p.2, x) = frame₀ hK (cap k x)
      rw [hωb1 (p.2, x) hx, hνb 1 (cz p.2) x hx]
      module)
  have hmc : Continuous fun a : (I × (Fin m → I)) × Disk k =>
      (unitInterval.symm a.1.1, cz a.1.2, a.2) :=
    (unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
      ((hcz.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  let G₂ := gluedFrame hK ⟨_, θ.continuous.comp hmc⟩ ⟨_, ν.continuous.comp hmc⟩
    (fun a => hθi _) (fun a => hνt _ _) (fun p x hx => hθb _ _ x hx)
    (fun p x hx => hνb _ _ x hx)
  let φ₁ : C(Fin m → I, LowerFrame hK) :=
    ⟨fun z => G₁ (1, z), G₁.continuous.comp (Continuous.prodMk_right 1)⟩
  let vc : C(Fin m → I, LowerFrame hK) := v.comp ⟨cz, hcz⟩
  have h1 : HomotopicRel ((framingMap hK).comp w) φ₁ (Cube.boundary (Fin m)) := by
    refine ⟨⟨⟨G₁, G₁.continuous⟩, fun z => ?_, fun z => rfl⟩, fun t z hz => ?_⟩
    · refine Subtype.ext (ContinuousMap.ext fun q => ?_)
      change (if h : 0 ≤ height k q then frameAt (θ₁ (z, diskPoint q h))
        (νs ((0, z), diskPoint q h)) q else frame₀ hK) = (framingMap hK (w z)).1 q
      rw [hΨw]
      split_ifs with h
      · rw [hframe z q h]
        congr 1
        change (1 - (0 : ℝ)) • om _ + (0 : ℝ) • ν₁ _ = om _
        module
      · exact (hlow z q (not_le.1 h)).symm
    · refine Subtype.ext (ContinuousMap.ext fun q => ?_)
      change (if h : 0 ≤ height k q then frameAt (θ₁ (z, diskPoint q h))
        (νs ((t, z), diskPoint q h)) q else frame₀ hK) = (framingMap hK (w z)).1 q
      rw [hΨw]
      split_ifs with h
      · rw [hframe z q h]
        congr 1
        change (1 - (t : ℝ)) • om (z, diskPoint q h) + (t : ℝ) • ν₁ (z, diskPoint q h) =
          om (z, diskPoint q h)
        rw [hωr z hz]
        module
      · exact (hlow z q (not_le.1 h)).symm
  have h2 : HomotopicRel φ₁ vc (Cube.boundary (Fin m)) := by
    refine ⟨⟨⟨G₂, G₂.continuous⟩, fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩
    · refine Subtype.ext (ContinuousMap.ext fun q => ?_)
      change (if h : 0 ≤ height k q then
          frameAt (θ (unitInterval.symm 0, cz z, diskPoint q h))
            (ν (unitInterval.symm 0, cz z, diskPoint q h)) q else frame₀ hK) =
        (if h : 0 ≤ height k q then frameAt (θ₁ (z, diskPoint q h))
          (νs ((1, z), diskPoint q h)) q else frame₀ hK)
      rw [unitInterval.symm_zero]
      split_ifs with h
      · congr 1
        change ν₁ (z, diskPoint q h) =
          (1 - (1 : ℝ)) • om (z, diskPoint q h) + (1 : ℝ) • ν₁ (z, diskPoint q h)
        module
      · rfl
    · refine Subtype.ext (ContinuousMap.ext fun q => ?_)
      change (if h : 0 ≤ height k q then
          frameAt (θ (unitInterval.symm 1, cz z, diskPoint q h))
            (ν (unitInterval.symm 1, cz z, diskPoint q h)) q else frame₀ hK) = (v (cz z)).1 q
      rw [unitInterval.symm_one]
      split_ifs with h
      · have hq1 : ‖(q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
        have hne := one_add_height_ne_zero h
        have hcap : cap k (stereo k q) = q := cap_stereo hq1 hne
        have hcs : capSphere (diskPoint q h : 𝔼 k) = q := Subtype.ext hcap
        refine (eq_frameAt (A := (v (cz z)).1 q) hq1 hne (fun a => ?_) ?_).symm
        · rw [hθ0, hcs]
          rfl
        · rw [hν0]
          change _ = (v (cz z)).1 (capSphere (diskPoint q h : 𝔼 k)) (cap k (stereo k q))
          rw [hcs, hcap]
      · exact ((v (cz z)).2.2 q (not_le.1 h).le).symm
    · refine Subtype.ext (ContinuousMap.ext fun q => ?_)
      change (if h : 0 ≤ height k q then
          frameAt (θ (unitInterval.symm t, cz z, diskPoint q h))
            (ν (unitInterval.symm t, cz z, diskPoint q h)) q else frame₀ hK) =
        (if h : 0 ≤ height k q then frameAt (θ₁ (z, diskPoint q h))
          (νs ((1, z), diskPoint q h)) q else frame₀ hK)
      split_ifs with h
      · have hb : cz z ∈ Cube.boundary (Fin m) := by rwa [hczz z hz]
        congr 1
        · change θ (unitInterval.symm t, cz z, diskPoint q h) = θ (1, cz z, diskPoint q h)
          rw [hθr _ _ hb, hθr 1 _ hb]
        · change ν (unitInterval.symm t, cz z, diskPoint q h) =
            (1 - (1 : ℝ)) • om (z, diskPoint q h) + (1 : ℝ) • ν (1, cz z, diskPoint q h)
          rw [hνr _ _ hb, hνr 1 _ hb]
          module
      · rfl
  exact h1.trans (h2.trans (homotopicRel_stretch v (by norm_num)))

end Novikov.WallSurgery.Smale
