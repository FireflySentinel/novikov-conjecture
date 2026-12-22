module

public import Novikov.WallSurgery.Immersion.Smale.Turn
public import Novikov.WallSurgery.Immersion.Smale.Normal
public import Novikov.WallSurgery.Immersion.Smale.Independence
public import Novikov.WallSurgery.Immersion.Smale.Cutoffs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ}

abbrev Cube (m : ℕ) := Fin m → I

theorem radial_apply (g : Sphere k → 𝔼 n) (x : Sphere k) : radial g x = g x := by
  change extend Subtype.val g 0 (retraction (x : 𝔼 k)) = g x
  rw [retraction_of_mem x.2]
  exact Subtype.val_injective.extend_apply g 0 x

theorem retraction_smul {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) {r : ℝ} (hr : 0 < r) :
    retraction (r • x) = x := by
  rw [retraction, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 hx, mul_one,
    inv_smul_smul₀ hr.ne']

theorem norm_smul_sphere {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) {r : ℝ} (hr : 0 < r) :
    ‖r • x‖ = r := by
  rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 hx, mul_one]

theorem sphere_ne_zero {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) : x ≠ 0 :=
  Sphere.ne_zero ⟨x, hx⟩

theorem inner_self_sphere {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) : inner ℝ x x = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx, one_pow]

theorem hasFDerivAt_norm_of_ne {y : 𝔼 k} (hy : y ≠ 0) :
    HasFDerivAt (fun z : 𝔼 k => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext w
  simp only [smul_apply, one_div, mul_inv, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem fderiv_retraction_of_inner_eq_zero {y w : 𝔼 k} (hy : y ≠ 0) (hw : inner ℝ y w = (0 : ℝ)) :
    fderiv ℝ retraction y w = ‖y‖⁻¹ • w := by
  have hn := norm_ne_zero_iff.2 hy
  have hi : HasFDerivAt (fun z : 𝔼 k => ‖z‖⁻¹)
      ((-(‖y‖ ^ 2)⁻¹) • ‖y‖⁻¹ • innerSL ℝ y) y :=
    (hasDerivAt_inv hn).comp_hasFDerivAt y (hasFDerivAt_norm_of_ne hy)
  have hr : HasFDerivAt retraction (‖y‖⁻¹ • ContinuousLinearMap.id ℝ (𝔼 k) +
      ((-(‖y‖ ^ 2)⁻¹) • ‖y‖⁻¹ • innerSL ℝ y).smulRight y) y :=
    hi.smul (hasFDerivAt_id y)
  rw [hr.fderiv]
  simp [hw]

theorem fderiv_homogeneous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : 𝔼 k → V}
    (hf : ∀ y ≠ 0, f y = f (retraction y)) {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1)
    (hd : DifferentiableAt ℝ f x) {r : ℝ} (hr : 0 < r) {w : 𝔼 k} (hw : inner ℝ x w = (0 : ℝ)) :
    fderiv ℝ f (r • x) w = r⁻¹ • fderiv ℝ f x w := by
  have hy : r • x ≠ 0 := smul_ne_zero hr.ne' (sphere_ne_zero hx)
  have he : f =ᶠ[𝓝 (r • x)] f ∘ retraction := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact hf z hz
  have hd' : DifferentiableAt ℝ f (retraction (r • x)) := by rwa [retraction_smul hx hr]
  rw [he.fderiv_eq,
    fderiv_comp _ hd' ((contDiffAt_retraction hy).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, retraction_smul hx hr,
    fderiv_retraction_of_inner_eq_zero hy (by rw [real_inner_smul_left, hw, mul_zero]),
    norm_smul_sphere hx hr, map_smul]

theorem radial_homogeneous (g : Sphere k → 𝔼 n) :
    ∀ y ≠ (0 : 𝔼 k), radial g y = radial g (retraction y) := fun _ hy =>
  (radial_retraction g hy).symm

def framing (b : BoundaryData k n) (y : 𝔼 k) : 𝔼 k →L[ℝ] 𝔼 n :=
  fderiv ℝ (radial b.g) y + (innerSL ℝ y).smulRight (radial b.g' y)

theorem differentiableAt_radial_g (b : BoundaryData k n) {y : 𝔼 k} (hy : y ≠ 0) :
    DifferentiableAt ℝ (radial b.g) y :=
  (b.contDiffOn_g.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)

theorem fderiv_radial_self (b : BoundaryData k n) {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) :
    fderiv ℝ (radial b.g) x x = 0 := by
  have hd : HasFDerivAt (radial b.g) (fderiv ℝ (radial b.g) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact (differentiableAt_radial_g b (sphere_ne_zero hx)).hasFDerivAt
  have h1 : HasDerivAt (fun r : ℝ => radial b.g (r • x)) (fderiv ℝ (radial b.g) x x) 1 := by
    have h := hd.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
    rwa [one_smul] at h
  have h2 : (fun r : ℝ => radial b.g (r • x)) =ᶠ[𝓝 1] fun _ => radial b.g x := by
    filter_upwards [Ioi_mem_nhds one_pos] with r hr
    rw [radial_homogeneous b.g _ (smul_ne_zero (ne_of_gt hr) (sphere_ne_zero hx)),
      retraction_smul hx hr]
  exact h1.unique ((hasDerivAt_const (1 : ℝ) (radial b.g x)).congr_of_eventuallyEq h2)

theorem framing_apply (b : BoundaryData k n) (x w : 𝔼 k) :
    framing b x w = fderiv ℝ (radial b.g) x w + inner ℝ x w • radial b.g' x := rfl

theorem framing_apply_self (b : BoundaryData k n) {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) :
    framing b x x = radial b.g' x := by
  rw [framing_apply, fderiv_radial_self b hx, inner_self_sphere hx, one_smul, zero_add]

theorem framing_apply_orthogonal (b : BoundaryData k n) {x w : 𝔼 k}
    (hw : inner ℝ x w = (0 : ℝ)) : framing b x w = fderiv ℝ (radial b.g) x w := by
  rw [framing_apply, hw, zero_smul, add_zero]

theorem injective_framing (b : BoundaryData k n) {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) :
    Injective (framing b x) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  set t : ℝ := inner ℝ x w with ht
  have hD : fderiv ℝ (radial b.g) x (w - t • x) = fderiv ℝ (radial b.g) x w := by
    rw [map_sub, map_smul, fderiv_radial_self b hx, smul_zero, sub_zero]
  rw [framing_apply, ← ht] at hw
  have ht0 : t = 0 := by
    by_contra h
    refine b.transversal ⟨x, hx⟩ ⟨-(t⁻¹ • w), ?_⟩
    have h1 : radial b.g' x = b.g' ⟨x, hx⟩ := radial_apply b.g' ⟨x, hx⟩
    rw [← h1]
    change fderiv ℝ (radial b.g) x (-(t⁻¹ • w)) = radial b.g' x
    rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left hw, smul_neg, neg_neg,
      inv_smul_smul₀ h]
  rw [ht0, zero_smul, add_zero] at hw
  obtain ⟨a, ha⟩ := b.immersion ⟨x, hx⟩ w hw
  change w = a • x at ha
  have : a = 0 := by
    have h := ht0
    rw [ht, ha, real_inner_smul_right, inner_self_sphere hx, mul_one] at h
    exact h
  rw [ha, this, zero_smul]

theorem smoothFamily_framing {Z : Type*} [TopologicalSpace Z] {H : Z → BoundaryData k n}
    (hH : Continuous H) : SmoothFamily (fun z => framing (H z)) (sphere (0 : 𝔼 k) 1) := by
  obtain ⟨hg, hg'⟩ := smoothFamily_boundary hH
  have hsub : sphere (0 : 𝔼 k) 1 ⊆ {0}ᶜ := fun x hx => sphere_ne_zero hx
  have h1 : SmoothFamily (fun (_ : Z) (y : 𝔼 k) => innerSL ℝ y) (sphere (0 : 𝔼 k) 1) :=
    SmoothFamily.of_contDiff (innerSL ℝ).contDiff
  exact (hg.mono hsub).fderiv.add (h1.map₂ (hg'.mono hsub)
    (φ := fun q => (q.1).smulRight q.2) isBoundedBilinearMap_smulRight.contDiff)

theorem exists_le_framing {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {H : Z → BoundaryData k n} (hH : Continuous H) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ x ∈ sphere (0 : 𝔼 k) 1, ∀ w, c * ‖w‖ ≤ ‖framing (H z) x w‖ := by
  set K : Set (Z × 𝔼 k × 𝔼 k) := univ ×ˢ sphere (0 : 𝔼 k) 1 ×ˢ sphere (0 : 𝔼 k) 1 with hKd
  have hK : IsCompact K :=
    isCompact_univ.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hc : ContinuousOn (fun q : Z × 𝔼 k × 𝔼 k => ‖framing (H q.1) q.2.1 q.2.2‖) K := by
    have h := (smoothFamily_framing hH).continuousOn_eval
    exact ((h.comp (f := fun q : Z × 𝔼 k × 𝔼 k => (q.1, q.2.1)) (by fun_prop)
      fun q hq => ⟨mem_univ _, hq.2.1⟩).clm_apply (by fun_prop)).norm
  have hpos : ∀ q ∈ K, 0 < ‖framing (H q.1) q.2.1 q.2.2‖ := fun q hq =>
    norm_pos_iff.2 ((map_ne_zero_iff _ (injective_framing (H q.1) hq.2.1)).2
      (sphere_ne_zero hq.2.2))
  obtain ⟨c, hc0, hcle⟩ := hK.exists_forall_le' hc hpos
  refine ⟨c, hc0, fun z x hx w => ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h := hcle (z, x, ‖w‖⁻¹ • w) ⟨mem_univ _, hx,
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw)⟩
  change c ≤ ‖framing (H z) x (‖w‖⁻¹ • w)‖ at h
  rwa [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hn] at h

theorem lift_radial {h : DiskImm k n} {b : BoundaryData k n} (he : boundaryMap k n h = b) :
    radial b.g = radial h.boundaryValue ∧ radial b.g' = radial h.radialDerivative := by
  subst he
  exact ⟨rfl, rfl⟩

theorem lift_value {h : DiskImm k n} {b : BoundaryData k n} (he : boundaryMap k n h = b)
    {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) : radial b.g x = h.ext x := by
  rw [(lift_radial he).1, radial_apply h.boundaryValue ⟨x, hx⟩]
  exact (h.ext_eq_boundaryValue ⟨x, hx⟩).symm

theorem lift_normal {h : DiskImm k n} {b : BoundaryData k n} (he : boundaryMap k n h = b)
    {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) : radial b.g' x = fderiv ℝ h.ext x x := by
  rw [(lift_radial he).2, radial_apply h.radialDerivative ⟨x, hx⟩]
  rfl

theorem lift_tangent {h : DiskImm k n} {b : BoundaryData k n} (he : boundaryMap k n h = b)
    {x w : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) (hw : inner ℝ x w = (0 : ℝ)) :
    fderiv ℝ (radial b.g) x w = fderiv ℝ h.ext x w := by
  have h1 := h.fderiv_radial_boundaryValue ⟨x, hx⟩ w
  change fderiv ℝ (radial h.boundaryValue) x w =
    fderiv ℝ h.ext x (w - inner ℝ x w • x) at h1
  rw [(lift_radial he).1, h1, hw, zero_smul, sub_zero]

theorem lift_framing {h : DiskImm k n} {b : BoundaryData k n} (he : boundaryMap k n h = b)
    {x : 𝔼 k} (hx : x ∈ sphere (0 : 𝔼 k) 1) : framing b x = fderiv ℝ h.ext x := by
  ext1 w
  set t : ℝ := inner ℝ x w with ht
  have h0 : inner ℝ x (w - t • x) = (0 : ℝ) := by
    rw [inner_sub_right, real_inner_smul_right, inner_self_sphere hx, mul_one, sub_self]
  have hw : w = t • x + (w - t • x) := by abel
  conv_rhs => rw [hw]
  conv_lhs => rw [hw]
  rw [map_add, map_add, map_smul, map_smul, framing_apply_self b hx,
    framing_apply_orthogonal b h0, lift_normal he hx, lift_tangent he hx h0]

theorem exists_normal_along (hkn : k < n) (H : C(Cube m × I, BoundaryData k n))
    (g : C(Cube m, DiskImm k n)) (h0 : ∀ p, boundaryMap k n (g p) = H (p, 0)) :
    ∃ u : Cube m × I → 𝔼 k → 𝔼 n, SmoothFamily u (sphere (0 : 𝔼 k) 1) ∧
      (∀ z, ∀ x ∈ sphere (0 : 𝔼 k) 1, ‖u z x‖ = 1) ∧
      ∀ z, ∀ x ∈ sphere (0 : 𝔼 k) 1, ∀ w, inner ℝ (u z x) (framing (H z) x w) = (0 : ℝ) := by
  have hsph : sphere (0 : 𝔼 k) 1 ⊆ {0}ᶜ := fun x hx => sphere_ne_zero hx
  have hF := smoothFamily_ext (g := g) g.continuous
  let τ : ℝ → I := projIcc 0 1 zero_le_one
  have hτ : Continuous τ := continuous_projIcc
  have hτ0 : ∀ s ≤ 0, τ s = 0 := fun s hs => projIcc_of_le_left _ hs
  have hτ1 : ∀ s : ℝ, 1 ≤ s → τ s = 1 := fun s hs => projIcc_of_right_le _ hs
  let shrink : ℝ × Cube m × I → Cube m := fun q i => τ (3 * q.1) * q.2.1 i
  have hshrink : Continuous shrink := continuous_pi fun i =>
    (hτ.comp (by fun_prop)).mul ((continuous_apply i).comp (by fun_prop))
  let A₁ : ℝ × Cube m × I → 𝔼 k → 𝔼 k →L[ℝ] 𝔼 n := fun q _ => fderiv ℝ (g (shrink q)).ext 0
  let A₂ : ℝ × Cube m × I → 𝔼 k → 𝔼 k →L[ℝ] 𝔼 n := fun q y =>
    fderiv ℝ (g q.2.1).ext ((τ (3 * q.1 - 1) : ℝ) • retraction y)
  let slide : ℝ × Cube m × I → Cube m × I := fun q => (q.2.1, τ (3 * q.1 - 2) * q.2.2)
  have hslide : Continuous slide :=
    (continuous_fst.comp continuous_snd).prodMk
      ((hτ.comp (by fun_prop)).mul (continuous_snd.comp continuous_snd))
  let A₃ : ℝ × Cube m × I → 𝔼 k → 𝔼 k →L[ℝ] 𝔼 n := fun q y =>
    framing (H (slide q)) (retraction y)
  have hret : SmoothFamily (fun (_ : ℝ × Cube m × I) => (retraction : 𝔼 k → 𝔼 k))
      (sphere (0 : 𝔼 k) 1) := smoothFamily_retraction.mono hsph
  have hretm : MapsTo (retraction : 𝔼 k → 𝔼 k) (sphere (0 : 𝔼 k) 1) (sphere (0 : 𝔼 k) 1) :=
    fun y hy => by rwa [retraction_of_mem hy]
  have hA₁ : SmoothFamily A₁ (sphere (0 : 𝔼 k) 1) := by
    refine SmoothFamily.param (c := fun q : ℝ × Cube m × I => fderiv ℝ (g (shrink q)).ext 0) ?_
    exact hF.fderiv.continuousOn_eval.comp_continuous (hshrink.prodMk continuous_const)
      fun _ => ⟨mem_univ _, mem_closedBall_self zero_le_one⟩
  have hA₂ : SmoothFamily A₂ (sphere (0 : 𝔼 k) 1) := by
    have hr : SmoothFamily (fun (q : ℝ × Cube m × I) (y : 𝔼 k) =>
        (τ (3 * q.1 - 1) : ℝ) • retraction y) (sphere (0 : 𝔼 k) 1) :=
      (SmoothFamily.param (by fun_prop)).smul hret
    refine (hF.fderiv.reindex (φ := fun q : ℝ × Cube m × I => q.2.1) (by fun_prop)).comp hr
      fun q y hy => ?_
    rw [mem_closedBall_zero_iff, retraction_of_mem hy, norm_smul,
      mem_sphere_zero_iff_norm.1 hy, mul_one, Real.norm_of_nonneg (τ (3 * q.1 - 1)).2.1]
    exact (τ (3 * q.1 - 1)).2.2
  have hA₃ : SmoothFamily A₃ (sphere (0 : 𝔼 k) 1) :=
    (smoothFamily_framing (H.continuous.comp hslide)).comp hret fun _ => hretm
  let B : ℝ × Cube m × I → 𝔼 k → 𝔼 k →L[ℝ] 𝔼 n := fun q =>
    if q.1 ≤ 2 / 3 then A₂ q else A₃ q
  have hB : SmoothFamily B (sphere (0 : 𝔼 k) 1) := by
    refine hA₂.ite_le hA₃ continuous_fst fun q hq y hy => ?_
    have hy0 : y ≠ 0 := sphere_ne_zero hy
    filter_upwards [isOpen_compl_singleton.mem_nhds hy0] with z hz
    have hz1 : retraction z ∈ sphere (0 : 𝔼 k) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_retraction hz)
    have h1 : τ (3 * q.1 - 1) = 1 := hτ1 _ (by rw [hq]; norm_num)
    have h2 : τ (3 * q.1 - 2) = 0 := hτ0 _ (by rw [hq]; norm_num)
    have h3 : slide q = (q.2.1, 0) := by simp only [slide, h2, zero_mul]
    simp only [A₂, A₃, h1, h3, Set.Icc.coe_one, one_smul]
    exact (lift_framing (h0 q.2.1) hz1).symm
  let L : ℝ × Cube m × I → 𝔼 k → 𝔼 k →L[ℝ] 𝔼 n := fun q =>
    if q.1 ≤ 1 / 3 then A₁ q else B q
  have hL : SmoothFamily L (sphere (0 : 𝔼 k) 1) := by
    refine hA₁.ite_le hB continuous_fst fun q hq y hy => ?_
    refine Filter.Eventually.of_forall fun z => ?_
    have h1 : τ (3 * q.1) = 1 := hτ1 _ (by rw [hq]; norm_num)
    have h2 : τ (3 * q.1 - 1) = 0 := hτ0 _ (by rw [hq]; norm_num)
    have h3 : shrink q = q.2.1 := funext fun i => by simp only [shrink, h1, one_mul]
    have h4 : q.1 ≤ 2 / 3 := by rw [hq]; norm_num
    simp only [B, ite_eq_left h4, A₁, A₂, h2, h3, Set.Icc.coe_zero, zero_smul]
  have hinj : ∀ q, ∀ y ∈ sphere (0 : 𝔼 k) 1, Injective (L q y) := by
    intro q y hy
    simp only [L, B]
    split_ifs
    · exact (g (shrink q)).injective_fderiv_ext (mem_closedBall_self zero_le_one)
    · refine (g q.2.1).injective_fderiv_ext ?_
      rw [mem_closedBall_zero_iff, retraction_of_mem hy, norm_smul,
        mem_sphere_zero_iff_norm.1 hy, mul_one, Real.norm_of_nonneg (τ (3 * q.1 - 1)).2.1]
      exact (τ (3 * q.1 - 1)).2.2
    · exact injective_framing _ (hretm hy)
  have hzero : ∀ q : Cube m × I, ∀ y ∈ sphere (0 : 𝔼 k) 1,
      L (0, q) y = fderiv ℝ (g fun _ => 0).ext 0 := by
    intro q y _
    have h1 : shrink (0, q) = fun _ => 0 := funext fun i => by
      simp only [shrink, mul_zero, hτ0 0 le_rfl, zero_mul]
    have h2 : (0 : ℝ) ≤ 1 / 3 := by norm_num
    simp only [L, ite_eq_left h2, A₁, h1]
  obtain ⟨u, hu, hu1, hu0⟩ := exists_normalField hkn (isCompact_sphere _ _) hL hinj
    ((g fun _ => 0).injective_fderiv_ext (mem_closedBall_self zero_le_one)) hzero
  refine ⟨u, hu, hu1, fun z x hx w => ?_⟩
  have h := hu0 z x hx w
  have h1 : ¬(1 : ℝ) ≤ 1 / 3 := by norm_num
  have h2 : ¬(1 : ℝ) ≤ 2 / 3 := by norm_num
  have h3 : slide (1, z) = z := by
    have : τ (3 * 1 - 2) = 1 := hτ1 _ (by norm_num)
    simp only [slide, this, one_mul]
  simpa only [L, B, ite_eq_right h1, ite_eq_right h2, A₃, h3, retraction_of_mem hx] using h

end Novikov.WallSurgery.Smale
