module

public import Novikov.WallSurgery.Immersion.Smale.Pinch
public import Novikov.WallSurgery.Immersion.Smale.Bend

@[expose] public section

noncomputable section

open Set Function Metric Topology ContinuousMap
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery.Smale

variable {k n m : ℕ} (hK : k + 1 ≤ n)

theorem smoothFamily_pinchValue {Z : Type*} [TopologicalSpace Z]
    {g : Z → Sphere (k + 1) → 𝔼 n} {τ : Z → ℝ} (a : ℝ) (hτ : Continuous τ)
    (hg : SmoothFamily (fun z => radial (g z)) ({0}ᶜ : Set (𝔼 (k + 1)))) :
    SmoothFamily (fun z => radial (pinchValue hK a (τ z) (g z))) (sphere (0 : 𝔼 (k + 1)) 1) := by
  have hsub : sphere (0 : 𝔼 (k + 1)) 1 ⊆ {0}ᶜ := fun x hx => sphere_ne_zero hx
  have hr : SmoothFamily (fun (_ : Z) => (retraction : 𝔼 (k + 1) → 𝔼 (k + 1)))
      (sphere (0 : 𝔼 (k + 1)) 1) := smoothFamily_retraction.mono hsub
  have hl : SmoothFamily (fun (_ : Z) y => pinchCutoff (k := k) a (retraction y))
      (sphere (0 : 𝔼 (k + 1)) 1) :=
    hr.map (t := univ) (fun _ _ => (contDiff_pinchCutoff a).contDiffAt) fun _ => mapsTo_univ _ _
  have hf : SmoothFamily (fun (_ : Z) y => frame₀ hK (retraction y))
      (sphere (0 : 𝔼 (k + 1)) 1) :=
    hr.map (t := univ) (fun _ _ => (frame₀ hK).contDiff.contDiffAt) fun _ => mapsTo_univ _ _
  have ht : SmoothFamily (fun z (_ : 𝔼 (k + 1)) => τ z) (sphere (0 : 𝔼 (k + 1)) 1) :=
    SmoothFamily.param hτ
  refine ((hg.mono hsub).add ((ht.mul hl).smul (hf.sub (hg.mono hsub)))).congr fun z y hy => ?_
  exact radial_pinchValue_eventuallyEq hK a (τ z) (g z) (sphere_ne_zero hy)

def stretchMap (g : 𝔼 (k + 1) →ₗᵢ[ℝ] 𝔼 n) (s : ℝ) : 𝔼 n → 𝔼 n :=
  ambient g (stretchParameter s)

theorem contDiff_stretchMap (g : 𝔼 (k + 1) →ₗᵢ[ℝ] 𝔼 n) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (stretchMap g s) :=
  contDiff_iff_contDiffAt.2 fun _ =>
    contDiffAt_ambient g (s := fun _ : 𝔼 n => s) (x := id) contDiffAt_const contDiffAt_id hs

theorem injective_fderiv_stretchMap (g : 𝔼 (k + 1) →ₗᵢ[ℝ] 𝔼 n) {s : ℝ} (hs : 0 < s)
    (x : 𝔼 n) : Injective (fderiv ℝ (stretchMap g s) x) := by
  set l' : ℝ → ℝ := fun ρ => (stretchParameter s ρ)⁻¹ with hl'
  have hinv : ∀ y, ambient g l' (stretchMap g s y) = y := fun y =>
    ambient_inverse g (fun ρ => stretchParameter_pos hs ρ) (fun _ => rfl) y
  have hd : ContDiff ℝ ∞ (ambient g l') := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    have hc : ContDiffAt ℝ ∞ (fun y => coordinates g y) y := (coordinates g).contDiff.contDiffAt
    refine contDiffAt_id.add (g.toContinuousLinearMap.contDiff.contDiffAt.comp y
      (ContDiffAt.sub ?_ hc))
    by_cases h0 : ‖coordinates g y‖ < 1 / 4
    · refine hc.congr_of_eventuallyEq ?_
      filter_upwards [hc.continuousAt.norm.eventually_lt_const h0] with z hz
      rw [radialMobius, hl']
      simp only [stretchParameter_of_le _ (le_of_lt hz), inv_one, mobius_one]
    have hne : coordinates g y ≠ 0 := by
      intro h
      rw [h, norm_zero] at h0
      exact h0 (by norm_num)
    have hn : ContDiffAt ℝ ∞ (fun y => ‖coordinates g y‖) y := hc.norm ℝ hne
    have hl : ContDiffAt ℝ ∞ (fun y => l' ‖coordinates g y‖) y := by
      refine ContDiffAt.inv ?_ (stretchParameter_pos hs _).ne'
      exact contDiffAt_const.add (contDiffAt_const.mul
        (Real.smoothTransition.contDiff.contDiffAt.comp y
          ((contDiffAt_const.mul hn).sub contDiffAt_const)))
    exact contDiffAt_mobius hl hc (inv_pos.2 (stretchParameter_pos hs _)) hne
  intro u v huv
  rw [← fderiv_leftInverse (contDiff_stretchMap g hs) hd hinv x u, huv,
    fderiv_leftInverse (contDiff_stretchMap g hs) hd hinv x v]

def reach (s : ℝ) (y : 𝔼 (k + 1)) : 𝔼 (k + 1) := mobius s (retraction y)

theorem retraction_mem_sphere {y : 𝔼 (k + 1)} (hy : y ≠ 0) :
    retraction y ∈ sphere (0 : 𝔼 (k + 1)) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_retraction hy)

theorem reach_mem {s : ℝ} (hs : 0 < s) {y : 𝔼 (k + 1)} (hy : y ≠ 0) :
    reach s y ∈ sphere (0 : 𝔼 (k + 1)) 1 := by
  rw [mem_sphere_zero_iff_norm, reach, norm_mobius hs, norm_retraction hy]

def reachSphere (s : ℝ) (hs : 0 < s) (q : Sphere (k + 1)) : Sphere (k + 1) :=
  ⟨reach s q, reach_mem hs (Sphere.ne_zero q)⟩

theorem reach_of_mem (s : ℝ) {q : 𝔼 (k + 1)} (hq : q ∈ sphere (0 : 𝔼 (k + 1)) 1) :
    reach s q = mobius s q := by
  rw [reach, retraction_of_mem hq]

theorem contDiffAt_reach {s : ℝ} (hs : 0 < s) {y : 𝔼 (k + 1)} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (reach (k := k) s) y :=
  contDiffAt_mobius (s := fun _ => s) contDiffAt_const (contDiffAt_retraction hy) hs
    (Sphere.ne_zero ⟨_, retraction_mem_sphere hy⟩)

def tangentMap (s : ℝ) (q : 𝔼 (k + 1)) : 𝔼 (k + 1) →L[ℝ] 𝔼 (k + 1) :=
  fderiv ℝ (reach s) q + (innerSL ℝ q).smulRight (reach s q)

theorem inner_reach_fderiv {s : ℝ} (hs : 0 < s) {q : 𝔼 (k + 1)}
    (hq : q ∈ sphere (0 : 𝔼 (k + 1)) 1) (w : 𝔼 (k + 1)) :
    inner ℝ (reach s q) (fderiv ℝ (reach s) q w) = (0 : ℝ) := by
  have hq0 : q ≠ 0 := Sphere.ne_zero ⟨q, hq⟩
  have hd := ((contDiffAt_reach hs hq0).differentiableAt (by simp)).hasFDerivAt
  have h1 := hd.norm_sq
  have h2 : (fun y : 𝔼 (k + 1) => ‖reach s y‖ ^ 2) =ᶠ[𝓝 q] fun _ => 1 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hq0] with y hy
    rw [mem_sphere_zero_iff_norm.1 (reach_mem hs hy), one_pow]
  have h3 := DFunLike.congr_fun
    (h1.unique ((hasFDerivAt_const (1 : ℝ) q).congr_of_eventuallyEq h2)) w
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    _root_.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at h3
  linarith

theorem injective_tangentMap {s : ℝ} (hs : 0 < s) {q : 𝔼 (k + 1)}
    (hq : q ∈ sphere (0 : 𝔼 (k + 1)) 1) : Injective (tangentMap s q) := by
  have hq0 : q ≠ 0 := Sphere.ne_zero ⟨q, hq⟩
  have hq1 : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hr := reach_mem hs hq0
  have hr0 : reach s q ≠ 0 := Sphere.ne_zero ⟨_, hr⟩
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  change fderiv ℝ (reach s) q w + inner ℝ q w • reach s q = 0 at hw
  have h1 : inner ℝ q w = (0 : ℝ) := by
    have h := congrArg (inner ℝ (reach s q)) hw
    rwa [inner_add_right, inner_reach_fderiv hs hq, inner_smul_right,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 hr, one_pow, mul_one, zero_add,
      inner_zero_right] at h
  rw [h1, zero_smul, add_zero] at hw
  have he : (fun y => reach s⁻¹ (reach s y)) =ᶠ[𝓝 q] retraction := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hq0] with y hy
    rw [reach_of_mem _ (reach_mem hs hy), reach, mobius_inv_mobius hs]
  have hd := (contDiffAt_reach hs hq0).differentiableAt (by simp)
  have hd' := (contDiffAt_reach (inv_pos.2 hs) hr0).differentiableAt (by simp)
  have h2 := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) w
  have h3 : fderiv ℝ (fun y => reach s⁻¹ (reach s y)) q =
      fderiv ℝ (reach s⁻¹) (reach s q) ∘L fderiv ℝ (reach s) q := fderiv_comp q hd' hd
  rw [h3, ContinuousLinearMap.comp_apply, hw, map_zero, fderiv_retraction hq, h1, zero_smul,
    sub_zero] at h2
  exact h2.symm

variable (g₀ : 𝔼 (k + 1) →ₗᵢ[ℝ] 𝔼 n)

def stretchValue (s : ℝ) (hs : 0 < s) (g : Sphere (k + 1) → 𝔼 n) (q : Sphere (k + 1)) : 𝔼 n :=
  stretchMap g₀ s (g (reachSphere s hs q))

def stretchNormal (s : ℝ) (hs : 0 < s) (g g' : Sphere (k + 1) → 𝔼 n) (q : Sphere (k + 1)) :
    𝔼 n :=
  fderiv ℝ (stretchMap g₀ s) (g (reachSphere s hs q)) (g' (reachSphere s hs q))

theorem radial_stretchValue (s : ℝ) (hs : 0 < s) (g : Sphere (k + 1) → 𝔼 n)
    {y : 𝔼 (k + 1)} (hy : y ≠ 0) :
    radial (stretchValue g₀ s hs g) y = stretchMap g₀ s (radial g (reach s y)) := by
  have h : reach s (retraction y) = reach s y := by
    rw [reach, reach, retraction_of_mem (retraction_mem_sphere hy)]
  rw [← radial_retraction _ hy, radial_apply _ ⟨_, retraction_mem_sphere hy⟩, ← h]
  exact congrArg (stretchMap g₀ s) (radial_apply g (reachSphere s hs
    ⟨_, retraction_mem_sphere hy⟩)).symm

theorem radial_stretchNormal (s : ℝ) (hs : 0 < s) (g g' : Sphere (k + 1) → 𝔼 n)
    {y : 𝔼 (k + 1)} (hy : y ≠ 0) :
    radial (stretchNormal g₀ s hs g g') y =
      fderiv ℝ (stretchMap g₀ s) (radial g (reach s y)) (radial g' (reach s y)) := by
  have h : reach s (retraction y) = reach s y := by
    rw [reach, reach, retraction_of_mem (retraction_mem_sphere hy)]
  set q : Sphere (k + 1) := reachSphere s hs ⟨_, retraction_mem_sphere hy⟩ with hq
  have h1 : radial g (reach s y) = g q := by
    rw [← h]
    exact radial_apply g q
  have h2 : radial g' (reach s y) = g' q := by
    rw [← h]
    exact radial_apply g' q
  rw [← radial_retraction _ hy, radial_apply _ ⟨_, retraction_mem_sphere hy⟩, h1, h2]
  rfl

theorem contDiffOn_stretchValue {s : ℝ} (hs : 0 < s) (b : BoundaryData (k + 1) n) :
    ContDiffOn ℝ ∞ (radial (stretchValue g₀ s hs b.g)) {0}ᶜ ∧
      ContDiffOn ℝ ∞ (radial (stretchNormal g₀ s hs b.g b.g')) {0}ᶜ := by
  have key : ∀ y : 𝔼 (k + 1), y ≠ 0 →
      ContDiffAt ℝ ∞ (fun y => radial b.g (reach s y)) y ∧
        ContDiffAt ℝ ∞ (fun y => radial b.g' (reach s y)) y := by
    intro y hy
    have h0 : reach s y ≠ 0 := Sphere.ne_zero ⟨_, reach_mem hs hy⟩
    exact ⟨(b.contDiffOn_g.contDiffAt (isOpen_compl_singleton.mem_nhds h0)).comp y
        (contDiffAt_reach hs hy),
      (b.contDiffOn_g'.contDiffAt (isOpen_compl_singleton.mem_nhds h0)).comp y
        (contDiffAt_reach hs hy)⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · refine (((contDiff_stretchMap g₀ hs).contDiffAt.comp y (key y hy).1).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact radial_stretchValue g₀ s hs b.g hz
  · refine (ContDiffAt.congr_of_eventuallyEq ?_ (f := fun y =>
      fderiv ℝ (stretchMap g₀ s) (radial b.g (reach s y)) (radial b.g' (reach s y)))
      ?_).contDiffWithinAt
    · exact ((((contDiff_stretchMap g₀ hs).fderiv_right (m := ∞)
        (mod_cast le_rfl)).contDiffAt.comp y (key y hy).1)).clm_apply (key y hy).2
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact radial_stretchNormal g₀ s hs b.g b.g' hz

theorem framing_stretch {s : ℝ} (hs : 0 < s) (b : BoundaryData (k + 1) n) {q : 𝔼 (k + 1)}
    (hq : q ∈ sphere (0 : 𝔼 (k + 1)) 1) :
    fderiv ℝ (radial (stretchValue g₀ s hs b.g)) q +
        (innerSL ℝ q).smulRight (radial (stretchNormal g₀ s hs b.g b.g') q) =
      fderiv ℝ (stretchMap g₀ s) (radial b.g (reach s q)) ∘L
        (framing b (reach s q) ∘L tangentMap s q) := by
  have hq0 : q ≠ 0 := Sphere.ne_zero ⟨q, hq⟩
  have hr := reach_mem hs hq0
  have hr0 : reach s q ≠ 0 := Sphere.ne_zero ⟨_, hr⟩
  have he : radial (stretchValue g₀ s hs b.g) =ᶠ[𝓝 q]
      stretchMap g₀ s ∘ radial b.g ∘ reach s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hq0] with z hz
    exact radial_stretchValue g₀ s hs b.g hz
  have hd1 := (contDiffAt_reach hs hq0).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (radial b.g) (reach s q) := differentiableAt_radial_g b hr0
  have hd3 : DifferentiableAt ℝ (stretchMap g₀ s) (radial b.g (reach s q)) :=
    (contDiff_stretchMap g₀ hs).differentiable (by simp) _
  ext1 w
  rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he.fderiv_eq,
    fderiv_comp q (g := stretchMap g₀ s) (by exact hd3) (hd2.comp q hd1), fderiv_comp q hd2 hd1,
    radial_stretchNormal g₀ s hs b.g b.g' hq0]
  change fderiv ℝ (stretchMap g₀ s) (radial b.g (reach s q))
      (fderiv ℝ (radial b.g) (reach s q) (fderiv ℝ (reach s) q w)) +
      inner ℝ q w • fderiv ℝ (stretchMap g₀ s) (radial b.g (reach s q)) (radial b.g' (reach s q)) =
    fderiv ℝ (stretchMap g₀ s) (radial b.g (reach s q))
      (framing b (reach s q) (fderiv ℝ (reach s) q w + inner ℝ q w • reach s q))
  rw [← map_smul, ← map_add, map_add (framing b (reach s q)), map_smul,
    framing_apply_self b hr,
    framing_apply_orthogonal b (inner_reach_fderiv hs hq w)]

def stretchData (s : ℝ) (hs : 0 < s) (b : BoundaryData (k + 1) n) : BoundaryData (k + 1) n :=
  boundaryOfFraming (stretchValue g₀ s hs b.g) (stretchNormal g₀ s hs b.g b.g')
    (contDiffOn_stretchValue g₀ hs b).1 (contDiffOn_stretchValue g₀ hs b).2 fun q => by
      rw [framing_stretch g₀ hs b q.2]
      exact (injective_fderiv_stretchMap g₀ hs _).comp
        ((injective_framing b (reach_mem hs (Sphere.ne_zero q))).comp
          (injective_tangentMap hs q.2))

theorem contDiffAt_reach_joint {a : ℝ × 𝔼 (k + 1)} (h1 : 0 < a.1) (h2 : a.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun a : ℝ × 𝔼 (k + 1) => reach a.1 a.2) a :=
  contDiffAt_mobius (s := Prod.fst) (q := fun a : ℝ × 𝔼 (k + 1) => retraction a.2)
    contDiffAt_fst ((contDiffAt_retraction h2).comp a contDiffAt_snd) h1
    (Sphere.ne_zero ⟨_, retraction_mem_sphere h2⟩)

theorem contDiffAt_stretchMap_joint {a : ℝ × 𝔼 n} (h : 0 < a.1) :
    ContDiffAt ℝ ∞ (fun a : ℝ × 𝔼 n => stretchMap g₀ a.1 a.2) a :=
  contDiffAt_ambient g₀ (s := Prod.fst) (x := Prod.snd) contDiffAt_fst contDiffAt_snd h

attribute [local irreducible] reach in
theorem smoothFamily_reach {Z : Type*} [TopologicalSpace Z] {s : Z → ℝ} (hs : Continuous s)
    (hs0 : ∀ z, 0 < s z) :
    SmoothFamily (fun z => reach (k := k) (s z)) (sphere (0 : 𝔼 (k + 1)) 1) := by
  let S : Set (ℝ × 𝔼 (k + 1)) := {a | 0 < a.1 ∧ a.2 ≠ 0}
  have hR : ∀ a ∈ S, ContDiffAt ℝ ∞ (fun a : ℝ × 𝔼 (k + 1) => reach a.1 a.2) a := fun a ha =>
    contDiffAt_reach_joint ha.1 ha.2
  have hpair : SmoothFamily (fun z (y : 𝔼 (k + 1)) => (s z, y)) (sphere (0 : 𝔼 (k + 1)) 1) :=
    (SmoothFamily.param hs).prodMk (SmoothFamily.of_contDiff contDiff_id)
  exact (SmoothFamily.of_contDiffAt hR).comp hpair fun z y hy => ⟨hs0 z, sphere_ne_zero hy⟩

attribute [local irreducible] stretchMap in
theorem smoothFamily_stretchMap {Z : Type*} [TopologicalSpace Z] {s : Z → ℝ} (hs : Continuous s)
    (hs0 : ∀ z, 0 < s z) : SmoothFamily (fun z => stretchMap g₀ (s z)) univ := by
  let T : Set (ℝ × 𝔼 n) := {a | 0 < a.1}
  have hΘ : ∀ a ∈ T, ContDiffAt ℝ ∞ (fun a : ℝ × 𝔼 n => stretchMap g₀ a.1 a.2) a := fun a ha =>
    contDiffAt_stretchMap_joint g₀ ha
  have hp : SmoothFamily (fun z (x : 𝔼 n) => (s z, x)) univ :=
    (SmoothFamily.param hs).prodMk (SmoothFamily.of_contDiff contDiff_id)
  exact (SmoothFamily.of_contDiffAt hΘ).comp hp fun z _ _ => hs0 z

attribute [local irreducible] reach stretchMap in
theorem smoothFamily_stretch {Z : Type*} [TopologicalSpace Z] {s : Z → ℝ} (hs : Continuous s)
    (hs0 : ∀ z, 0 < s z) {b : Z → BoundaryData (k + 1) n} (hb : Continuous b)
    (hm : ∀ z, MapsTo (reach (k := k) (s z)) (sphere (0 : 𝔼 (k + 1)) 1) {0}ᶜ)
    (hv : ∀ z, ∀ y : 𝔼 (k + 1), y ≠ 0 → radial (stretchValue g₀ (s z) (hs0 z) (b z).g) y =
      stretchMap g₀ (s z) (radial (b z).g (reach (s z) y)))
    (hn : ∀ z, ∀ y : 𝔼 (k + 1), y ≠ 0 →
      radial (stretchNormal g₀ (s z) (hs0 z) (b z).g (b z).g') y =
        _root_.fderiv ℝ (stretchMap g₀ (s z)) (radial (b z).g (reach (s z) y))
          (radial (b z).g' (reach (s z) y))) :
    SmoothFamily (fun z => radial (stretchValue g₀ (s z) (hs0 z) (b z).g))
        (sphere (0 : 𝔼 (k + 1)) 1) ∧
      SmoothFamily (fun z => radial (stretchNormal g₀ (s z) (hs0 z) (b z).g (b z).g'))
        (sphere (0 : 𝔼 (k + 1)) 1) := by
  obtain ⟨hg, hg'⟩ := smoothFamily_boundary hb
  have hreach := smoothFamily_reach (k := k) hs hs0
  have h1 : SmoothFamily (fun z y => radial (b z).g (reach (s z) y))
      (sphere (0 : 𝔼 (k + 1)) 1) := hg.comp hreach hm
  have h2 : SmoothFamily (fun z y => radial (b z).g' (reach (s z) y))
      (sphere (0 : 𝔼 (k + 1)) 1) := hg'.comp hreach hm
  have hΘf := smoothFamily_stretchMap g₀ hs hs0
  have h3 : SmoothFamily (fun z y => stretchMap g₀ (s z) (radial (b z).g (reach (s z) y)))
      (sphere (0 : 𝔼 (k + 1)) 1) := hΘf.comp h1 fun _ => mapsTo_univ _ _
  have h4 : SmoothFamily (fun z y => _root_.fderiv ℝ (stretchMap g₀ (s z))
      (radial (b z).g (reach (s z) y)) (radial (b z).g' (reach (s z) y)))
      (sphere (0 : 𝔼 (k + 1)) 1) :=
    (hΘf.fderiv.comp h1 fun _ => mapsTo_univ _ _).clm_apply h2
  refine ⟨h3.congr fun z y hy => ?_, h4.congr fun z y hy => ?_⟩
  · filter_upwards [isOpen_compl_singleton.mem_nhds (sphere_ne_zero hy)] with x hx
    exact hv z x hx
  · filter_upwards [isOpen_compl_singleton.mem_nhds (sphere_ne_zero hy)] with x hx
    exact hn z x hx

theorem stretchMap_apply (s : ℝ) {a : 𝔼 (k + 1)} (ha : ‖a‖ = 1) :
    stretchMap g₀ s (g₀ a) = g₀ (mobius s⁻¹ a) := by
  rw [stretchMap, ambient_apply, radialMobius, ha, stretchParameter_of_ge s (by norm_num)]

theorem stretch_standard {s : ℝ} (hs : 0 < s) {b : BoundaryData (k + 1) n}
    {q : Sphere (k + 1)} (h : b.g (reachSphere s hs q) = g₀ (reach s q) ∧
      b.g' (reachSphere s hs q) = g₀ (reach s q)) :
    stretchValue g₀ s hs b.g q = g₀ q ∧ stretchNormal g₀ s hs b.g b.g' q = g₀ q := by
  have hr := reach_mem hs (Sphere.ne_zero q)
  have hr1 : ‖reach s (q : 𝔼 (k + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 hr
  have h1 : mobius s⁻¹ (reach s (q : 𝔼 (k + 1))) = q := by
    rw [reach_of_mem s q.2, mobius_inv_mobius hs]
  have h2 : stretchMap g₀ s (g₀ (reach s q)) = g₀ q := by
    rw [stretchMap_apply g₀ s hr1, h1]
  refine ⟨?_, ?_⟩
  · rw [stretchValue, h.1, h2]
  · rw [stretchNormal, h.1, h.2, stretchMap, fderiv_ambient_self g₀ hs hr1
      ((contDiff_stretchMap g₀ hs).differentiable (by simp) _)]
    exact h2

theorem stretch_one (b : BoundaryData (k + 1) n) : stretchData g₀ 1 one_pos b = b := by
  have h1 : ∀ x, stretchMap g₀ 1 x = x := by
    intro x
    have hl : stretchParameter 1 = fun _ => (1 : ℝ) := by
      funext ρ
      rw [stretchParameter, inv_one, sub_self, zero_mul, add_zero]
    rw [stretchMap, ambient, hl, radialMobius, mobius_one, sub_self, map_zero, add_zero]
  have h2 : stretchMap g₀ 1 = id := funext h1
  have h3 : ∀ q : Sphere (k + 1), reachSphere 1 one_pos q = q := fun q => by
    refine Subtype.ext ?_
    change reach 1 (q : 𝔼 (k + 1)) = q
    rw [reach_of_mem 1 q.2, mobius_one]
  refine BoundaryData.eq_of_eq (funext fun q => ?_) (funext fun q => ?_)
  · change stretchMap g₀ 1 (b.g (reachSphere 1 one_pos q)) = b.g q
    rw [h1, h3]
  · change fderiv ℝ (stretchMap g₀ 1) (b.g (reachSphere 1 one_pos q))
      (b.g' (reachSphere 1 one_pos q)) = b.g' q
    rw [h2, fderiv_id, ContinuousLinearMap.id_apply, h3]

theorem compresses_includeData : Compresses (includeData (k := k) hK) := by
  refine compresses_of_collar fun m u v hv => ?_
  let g₀ := inclusion (k := k + 1) (n := n) hK
  have hvc : Continuous fun z => (v z).1 := continuous_subtype_val.comp v.continuous
  obtain ⟨a, ha0, ha16, hinj⟩ := exists_pinch_radius hK hvc (fun z => (v z).2.1)
    fun z => (v z).2.2
  have hsub : sphere (0 : 𝔼 (k + 1)) 1 ⊆ {0}ᶜ := fun x hx => sphere_ne_zero hx
  let P : I × (Fin m → I) → BoundaryData (k + 1) n := fun p =>
    boundaryOfFraming (pinchValue hK a p.1 (v p.2).1.g) (pinchValue hK a p.1 (v p.2).1.g')
      (contDiffOn_pinchValue hK a _ (v p.2).1.contDiffOn_g)
      (contDiffOn_pinchValue hK a _ (v p.2).1.contDiffOn_g')
      fun q => hinj p.2 p.1 p.1.2 q q.2
  have hcont : ∀ {Z : Type} [TopologicalSpace Z] (b : Z → BoundaryData (k + 1) n),
      SmoothFamily (fun z => radial (b z).g) (sphere (0 : 𝔼 (k + 1)) 1) →
      SmoothFamily (fun z => radial (b z).g') (sphere (0 : 𝔼 (k + 1)) 1) → Continuous b := by
    intro Z _ b h1 h2
    refine BoundaryData.continuous_of_jets (fun j => ?_) fun j => ?_
    · exact (h1.continuousOn j).comp_continuous
        (f := fun p : Z × Sphere (k + 1) => (p.1, (p.2 : 𝔼 (k + 1))))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun p => ⟨mem_univ _, p.2.2⟩
    · exact (h2.continuousOn j).comp_continuous
        (f := fun p : Z × Sphere (k + 1) => (p.1, (p.2 : 𝔼 (k + 1))))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun p => ⟨mem_univ _, p.2.2⟩
  have hPc : Continuous P := by
    have hb := smoothFamily_boundary (H := fun p : I × (Fin m → I) => (v p.2).1)
      (hvc.comp continuous_snd)
    have ht : Continuous fun p : I × (Fin m → I) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact hcont P (smoothFamily_pinchValue hK a ht hb.1) (smoothFamily_pinchValue hK a ht hb.2)
  have hPfix : ∀ (t : I) (z : Fin m → I),
      (∀ q : Sphere (k + 1), height k (q : 𝔼 (k + 1)) ≤ 0 →
        (v z).1.g q = g₀ q ∧ (v z).1.g' q = g₀ q) → P (t, z) = (v z).1 := by
    intro t z h
    have key : ∀ (f : Sphere (k + 1) → 𝔼 n),
        (∀ q : Sphere (k + 1), height k (q : 𝔼 (k + 1)) ≤ 0 → f q = g₀ q) →
        pinchValue hK a t f = f := by
      intro f hf
      funext q
      by_cases hq : height k (q : 𝔼 (k + 1)) ≤ 0
      · rw [pinchValue, show frame₀ hK q = f q from (hf q hq).symm, sub_self, smul_zero,
          add_zero]
      have h0 : pinchCutoff a (q : 𝔼 (k + 1)) = 0 :=
        pinchCutoff_of_ge ha0 (by linarith [not_le.1 hq])
      rw [pinchValue, h0, mul_zero, zero_smul, add_zero]
    exact BoundaryData.eq_of_eq (key _ fun q hq => (h q hq).1) (key _ fun q hq => (h q hq).2)
  have hP0 : ∀ z, P (0, z) = (v z).1 := by
    intro z
    have key : ∀ f : Sphere (k + 1) → 𝔼 n, pinchValue hK a ((0 : I) : ℝ) f = f := fun f => by
      funext q
      rw [pinchValue, Set.Icc.coe_zero, zero_mul, zero_smul, add_zero]
    exact BoundaryData.eq_of_eq (key _) (key _)
  have hPcap : ∀ z, ∀ q : Sphere (k + 1), height k (q : 𝔼 (k + 1)) ≤ -1 + a →
      (P (1, z)).g q = g₀ q ∧ (P (1, z)).g' q = g₀ q := by
    intro z q hq
    have h1 : pinchCutoff a (q : 𝔼 (k + 1)) = 1 := pinchCutoff_of_le ha0 hq
    have key : ∀ f : Sphere (k + 1) → 𝔼 n, pinchValue hK a ((1 : I) : ℝ) f q = g₀ q := by
      intro f
      rw [pinchValue, h1, Set.Icc.coe_one, one_mul, one_smul, add_sub_cancel]
      rfl
    exact ⟨key _, key _⟩
  have hPbase : ∀ t z, (P (t, z)).g (southPoint k) = g₀ (southPole k) ∧
      framing (P (t, z)) (southPole k) = g₀.toContinuousLinearMap := by
    intro t z
    have hx : southPole k ∈ sphere (0 : 𝔼 (k + 1)) 1 := (southPoint k).2
    have hgs : radial (v z).1.g (southPole k) = g₀ (southPole k) := by
      have h := radial_apply (v z).1.g (southPoint k)
      change radial (v z).1.g (southPole k) = _ at h
      rw [h]
      exact (v z).2.1
    refine ⟨?_, ?_⟩
    · change (v z).1.g (southPoint k) + _ • (frame₀ hK (southPoint k) - (v z).1.g (southPoint k)) =
        g₀ (southPole k)
      rw [(v z).2.1, show frame₀ hK (southPoint k) = g₀ (southPole k) from rfl, sub_self,
        smul_zero, add_zero]
    · change fderiv ℝ (radial (pinchValue hK a t (v z).1.g)) (southPole k) +
        (innerSL ℝ (southPole k)).smulRight
          (radial (pinchValue hK a t (v z).1.g') (southPole k)) = g₀.toContinuousLinearMap
      ext1 w
      have h1 : pinchCutoff a (southPole k) = 1 :=
        pinchCutoff_of_le ha0 (by rw [height_southPole]; linarith)
      rw [framing_pinch hK (v z).1 a t hx w, h1, hgs,
        show frame₀ hK (southPole k) = g₀ (southPole k) from rfl, sub_self, smul_zero, add_zero,
        (v z).2.2]
      change (1 - (t : ℝ) * 1) • frame₀ hK w + ((t : ℝ) * 1) • frame₀ hK w = frame₀ hK w
      module
  set s₀ : ℝ := Real.sqrt (a / 2) with hs₀
  have hs₀0 : 0 < s₀ := Real.sqrt_pos.2 (by positivity)
  have hs₀sq : s₀ ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
  have hs₀1 : s₀ ≤ 1 := by
    rw [hs₀, Real.sqrt_le_left zero_le_one]
    linarith
  let σf : I × (Fin m → I) → ℝ := fun p => 1 - (p.1 : ℝ) * (collarWeight p.2 : ℝ) * (1 - s₀)
  have hσc : Continuous σf := continuous_const.sub
    (((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_collarWeight.comp continuous_snd))).mul
      continuous_const)
  have hσ : ∀ p, s₀ ≤ σf p ∧ σf p ≤ 1 := by
    intro p
    have h1 : 0 ≤ (p.1 : ℝ) * (collarWeight p.2 : ℝ) := mul_nonneg p.1.2.1 (collarWeight p.2).2.1
    have h2 : (p.1 : ℝ) * (collarWeight p.2 : ℝ) ≤ 1 :=
      (mul_le_of_le_one_left (collarWeight p.2).2.1 p.1.2.2).trans (collarWeight p.2).2.2
    have h3 : 0 ≤ 1 - s₀ := by linarith
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    have h5 := mul_nonneg h1 h3
    exact ⟨by simp only [σf]; linarith, by simp only [σf]; linarith⟩
  have hσ0 : ∀ p, 0 < σf p := fun p => lt_of_lt_of_le hs₀0 (hσ p).1
  let W : I × (Fin m → I) → BoundaryData (k + 1) n := fun p =>
    stretchData g₀ (σf p) (hσ0 p) (P (1, p.2))
  have hWc : Continuous W := by
    have h := smoothFamily_stretch g₀ hσc hσ0 (b := fun p : I × (Fin m → I) => P (1, p.2))
      (hPc.comp (continuous_const.prodMk continuous_snd))
      (fun p y hy => Sphere.ne_zero ⟨_, reach_mem (hσ0 p) (sphere_ne_zero hy)⟩)
      (fun p y hy => radial_stretchValue g₀ _ (hσ0 p) _ hy)
      (fun p y hy => radial_stretchNormal g₀ _ (hσ0 p) _ _ hy)
    exact hcont W h.1 h.2
  have hWbase : ∀ p, (W p).g (southPoint k) = g₀ (southPole k) ∧
      framing (W p) (southPole k) = g₀.toContinuousLinearMap := by
    intro p
    have hx : southPole k ∈ sphere (0 : 𝔼 (k + 1)) 1 := (southPoint k).2
    have hstd : ∀ q : Sphere (k + 1), height k (q : 𝔼 (k + 1)) ≤ -1 + a →
        (W p).g q = g₀ q ∧ (W p).g' q = g₀ q := by
      intro q hq
      refine stretch_standard g₀ (hσ0 p) (hPcap p.2 (reachSphere _ (hσ0 p) q) ?_)
      change height k (reach (σf p) (q : 𝔼 (k + 1))) ≤ -1 + a
      rw [reach_of_mem _ q.2]
      exact (height_mobius_le (hσ0 p) (hσ p).2 (mem_sphere_zero_iff_norm.1 q.2)).trans hq
    have hcap : height k (southPole k) ≤ -1 + a := by
      rw [height_southPole]
      linarith
    refine ⟨(hstd (southPoint k) hcap).1, ?_⟩
    have hx0 : southPole k ≠ 0 := Sphere.ne_zero ⟨_, hx⟩
    have ho : IsOpen {y : 𝔼 (k + 1) | height k (retraction y) < -1 + a ∧ y ≠ 0} := by
      refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      have hc : ContinuousAt (fun y : 𝔼 (k + 1) => height k (retraction y)) y :=
        contDiff_height.continuous.continuousAt.comp (contDiffAt_retraction hy.2).continuousAt
      filter_upwards [hc.eventually_lt_const hy.1, isOpen_compl_singleton.mem_nhds hy.2] with
        z h1 h2
      exact ⟨h1, h2⟩
    have hmem : southPole k ∈ {y : 𝔼 (k + 1) | height k (retraction y) < -1 + a ∧ y ≠ 0} := by
      refine ⟨?_, hx0⟩
      rw [retraction_of_mem hx, height_southPole]
      linarith
    have he : radial (W p).g =ᶠ[𝓝 (southPole k)] g₀.toContinuousLinearMap ∘ retraction := by
      filter_upwards [ho.mem_nhds hmem] with y hy
      have hm := retraction_mem_sphere hy.2
      rw [← radial_retraction _ hy.2, radial_apply (W p).g ⟨_, hm⟩]
      exact (hstd ⟨_, hm⟩ hy.1.le).1
    have hg' : radial (W p).g' (southPole k) = g₀ (southPole k) := by
      have h := radial_apply (W p).g' (southPoint k)
      change radial (W p).g' (southPole k) = _ at h
      rw [h]
      exact (hstd (southPoint k) hcap).2
    ext1 w
    rw [framing_apply, he.fderiv_eq, hg',
      fderiv_comp _ g₀.toContinuousLinearMap.differentiableAt
        ((contDiffAt_retraction hx0).differentiableAt (by simp)),
      g₀.toContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, fderiv_retraction hx]
    change g₀ (w - inner ℝ (southPole k) w • southPole k) +
      inner ℝ (southPole k) w • g₀ (southPole k) = g₀ w
    rw [map_sub, map_smul, sub_add_cancel]
  have hcoll : ∀ z : Fin m → I, ¬‖centered z‖ ≤ 1 / 2 →
      ∀ q : Sphere (k + 1), height k (q : 𝔼 (k + 1)) ≤ 0 →
        (v z).1.g q = g₀ q ∧ (v z).1.g' q = g₀ q := by
    intro z hz q hq
    have hz' : 1 / 2 ≤ ‖centered z‖ := (not_le.1 hz).le
    have hb : stretch (1 / 2, z) ∈ Cube.boundary (Fin m) :=
      stretch_mem_boundary le_rfl (by linarith)
    rw [hv z hz' hb]
    exact (u ⟨_, hb⟩).2 q hq
  have hWlow : ∀ z, ∀ q : Sphere (k + 1), height k (q : 𝔼 (k + 1)) ≤ 0 →
      (W (1, z)).g q = g₀ q ∧ (W (1, z)).g' q = g₀ q := by
    intro z q hq
    refine stretch_standard g₀ (hσ0 _) ?_
    have hlow : height k (reach (σf (1, z)) (q : 𝔼 (k + 1))) ≤ 0 := by
      rw [reach_of_mem _ q.2]
      exact (height_mobius_le (hσ0 _) (hσ _).2 (mem_sphere_zero_iff_norm.1 q.2)).trans hq
    by_cases hz : ‖centered z‖ ≤ 1 / 2
    · have hσ1 : σf (1, z) = s₀ := by
        simp only [σf, collarWeight_of_le hz, Set.Icc.coe_one, one_mul]
        ring
      refine hPcap z (reachSphere _ (hσ0 (1, z)) q) ?_
      change height k (reach (σf (1, z)) (q : 𝔼 (k + 1))) ≤ -1 + a
      rw [reach_of_mem _ q.2, hσ1]
      exact height_mobius_le_of_lower hs₀0 ha0.le (le_trans ha16 (by norm_num)) hs₀sq.le
        (mem_sphere_zero_iff_norm.1 q.2) hq
    change (P (1, z)).g _ = _ ∧ (P (1, z)).g' _ = _
    rw [hPfix 1 z (hcoll z hz)]
    exact hcoll z hz (reachSphere _ (hσ0 (1, z)) q) hlow
  have hW1 : ∀ (p : I × (Fin m → I)), (p.1 : ℝ) * (collarWeight p.2 : ℝ) = 0 →
      W p = P (1, p.2) := by
    intro p h
    have hs : σf p = 1 := by simp only [σf, h, zero_mul, sub_zero]
    have key : ∀ (s : ℝ) (hs' : 0 < s), s = 1 → stretchData g₀ s hs' (P (1, p.2)) =
        P (1, p.2) := by
      intro s hs' he
      subst he
      exact stretch_one g₀ _
    exact key _ _ hs
  let w : C(Fin m → I, LowerData hK) :=
    ⟨fun z => ⟨W (1, z), hWlow z⟩, (hWc.comp (Continuous.prodMk_right 1)).subtype_mk _⟩
  let Wb : C(I × (Fin m → I), BasedData g₀) :=
    ⟨fun p => ⟨W p, hWbase p⟩, hWc.subtype_mk _⟩
  let Pb : C(I × (Fin m → I), BasedData g₀) :=
    ⟨fun p => ⟨P p, hPbase p.1 p.2⟩, hPc.subtype_mk _⟩
  have hbd : ∀ z ∈ Cube.boundary (Fin m), ∀ q : Sphere (k + 1),
      height k (q : 𝔼 (k + 1)) ≤ 0 → (v z).1.g q = g₀ q ∧ (v z).1.g' q = g₀ q := by
    intro z hz
    refine hcoll z ?_
    rw [norm_centered_of_mem hz]
    norm_num
  have hsb : ∀ z ∈ Cube.boundary (Fin m), ∀ t : I, W (t, z) = (v z).1 := by
    intro z hz t
    rw [hW1 (t, z) (by rw [collarWeight_of_mem hz, Set.Icc.coe_zero, mul_zero]),
      hPfix 1 z (hbd z hz)]
  refine ⟨w, fun z => ?_, ?_⟩
  · have h1 : 1 / 2 ≤ ‖centered (z : Fin m → I)‖ := by
      rw [norm_centered_of_mem z.2]
      norm_num
    have hs : stretch (1 / 2, (z : Fin m → I)) ∈ Cube.boundary (Fin m) :=
      stretch_mem_boundary le_rfl (by linarith)
    have hsz : (⟨_, hs⟩ : Cube.boundary (Fin m)) = z :=
      Subtype.ext (stretch_of_mem z.2 (by norm_num))
    refine Subtype.ext ?_
    change W (1, (z : Fin m → I)) = (u z).1
    rw [hsb _ z.2, hv _ h1 hs, hsz]
    rfl
  let V₀ : C(Fin m → I, BasedData g₀) :=
    ⟨fun z => Pb (1, z), Pb.continuous.comp (Continuous.prodMk_right 1)⟩
  have h1 : HomotopicRel ((includeData hK).comp w) V₀ (Cube.boundary (Fin m)) := by
    refine ⟨⟨⟨fun p => Wb (unitInterval.symm p.1, p.2), Wb.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
      fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩
    · refine Subtype.ext ?_
      change W (unitInterval.symm 0, z) = W (1, z)
      rw [unitInterval.symm_zero]
    · refine Subtype.ext ?_
      change W (unitInterval.symm 1, z) = P (1, z)
      rw [unitInterval.symm_one]
      exact hW1 (0, z) (by rw [Set.Icc.coe_zero, zero_mul])
    · refine Subtype.ext ?_
      change W (unitInterval.symm t, z) = W (1, z)
      rw [hsb z hz, hsb z hz]
  have h2 : HomotopicRel V₀ v (Cube.boundary (Fin m)) := by
    refine ⟨⟨⟨fun p => Pb (unitInterval.symm p.1, p.2), Pb.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
      fun z => ?_, fun z => ?_⟩, fun t z hz => ?_⟩
    · refine Subtype.ext ?_
      change P (unitInterval.symm 0, z) = P (1, z)
      rw [unitInterval.symm_zero]
    · refine Subtype.ext ?_
      change P (unitInterval.symm 1, z) = (v z).1
      rw [unitInterval.symm_one]
      exact hP0 z
    · refine Subtype.ext ?_
      change P (unitInterval.symm t, z) = P (1, z)
      rw [hPfix _ z (hbd z hz), hPfix 1 z (hbd z hz)]
  exact h1.trans h2

theorem compresses_derivativeMap_flat (hkn : k + 1 < n)
    (hΨ : Compresses (framingMap (k := k) hK)) :
    Compresses (derivativeMap (flatDisk (inclusion (k := k + 1) hK))) := by
  set g₀ := inclusion (k := k + 1) (n := n) hK with hg₀
  set G₀ := flatDisk g₀ with hG₀
  have hG₀d : ∀ x : Disk (k + 1), G₀.deriv x = g₀.toContinuousLinearMap := fun x =>
    flatDisk_deriv g₀ x
  have huE : ∀ h : RelativeImm G₀, h.1 (southDisk k) = g₀ (southPole k) ∧
      h.1.deriv (southDisk k) = g₀.toContinuousLinearMap := by
    intro h
    obtain ⟨h1, h2⟩ := h.2 (southDisk k) (southPoint k).2
    exact ⟨h1, h2.trans (hG₀d _)⟩
  let iE : C(RelativeImm G₀, BasedImm g₀) :=
    ⟨fun h => ⟨h.1, huE h⟩, continuous_subtype_val.subtype_mk _⟩
  let iF : C(RelativeFrame G₀, BasedDiskFrame g₀) :=
    ⟨fun θ => ⟨θ.1, θ.2.1, (θ.2.2 (southDisk k) (southPoint k).2).trans (hG₀d _)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hiE : IsEmbedding iE :=
    IsEmbedding.of_comp iE.continuous continuous_subtype_val IsEmbedding.subtypeVal
  have hiF : IsEmbedding iF :=
    IsEmbedding.of_comp iF.continuous continuous_subtype_val IsEmbedding.subtypeVal
  have hdata : ∀ h : RelativeImm G₀, ∀ q : Sphere (k + 1),
      (basedBoundary g₀ (iE h)).1.g q = g₀ q ∧ (basedBoundary g₀ (iE h)).1.g' q = g₀ q := by
    intro h q
    obtain ⟨h1, h2⟩ := h.2 ⟨q, sphere_subset_closedBall q.2⟩ q.2
    refine ⟨h1, ?_⟩
    change h.1.deriv ⟨q, sphere_subset_closedBall q.2⟩ q = g₀ q
    rw [h2, hG₀d]
    rfl
  have hb₀ := hdata ⟨G₀, fun _ _ => ⟨rfl, rfl⟩⟩
  let b₀L : LowerData hK :=
    ⟨(basedBoundary g₀ (iE ⟨G₀, fun _ _ => ⟨rfl, rfl⟩⟩)).1, fun q _ => hb₀ q⟩
  have hfr : ∀ q : Sphere (k + 1), framing b₀L.1 q = g₀.toContinuousLinearMap := by
    intro q
    ext1 w
    have h := lift_framing (h := G₀) (b := b₀L.1) rfl q.2
    rw [h]
    exact DFunLike.congr_fun (hG₀d ⟨q, sphere_subset_closedBall q.2⟩) w
  have hbd : ∀ (b : BoundaryData (k + 1) n), b = b₀L.1 → ∀ q : Sphere (k + 1),
      b.g q = g₀ q ∧ b.g' q = g₀ q := fun b h q => h ▸ hb₀ q
  have hfib : ∀ h : RelativeImm G₀, basedBoundary g₀ (iE h) = includeData hK b₀L := fun h =>
    Subtype.ext (BoundaryData.eq_of_eq
      (funext fun q => (hdata h q).1.trans (hb₀ q).1.symm)
      (funext fun q => (hdata h q).2.trans (hb₀ q).2.symm))
  have hsurj : ∀ e : BasedImm g₀, basedBoundary g₀ e = includeData hK b₀L →
      ∃ h, iE h = e := by
    intro e he
    have h1 : boundaryMap (k + 1) n e.1 = b₀L.1 := congrArg Subtype.val he
    refine ⟨⟨e.1, fun x hx => ⟨?_, ?_⟩⟩, rfl⟩
    · have h2 := congrArg (fun b : BoundaryData (k + 1) n => b.g ⟨x, hx⟩) h1
      exact h2.trans (hb₀ ⟨x, hx⟩).1
    · have h2 := lift_framing h1 hx
      rw [hfr ⟨x, hx⟩] at h2
      exact h2.symm.trans (hG₀d x).symm
  have hfib' : ∀ θ : RelativeFrame G₀,
      restrictFrame g₀ (iF θ) = basedFraming g₀ (includeData hK b₀L) := by
    intro θ
    refine Subtype.ext (ContinuousMap.ext fun q => ?_)
    change θ.1 ⟨q, sphere_subset_closedBall q.2⟩ = framing b₀L.1 q
    rw [θ.2.2 ⟨q, sphere_subset_closedBall q.2⟩ q.2, hG₀d, hfr]
  have hsurj' : ∀ e : BasedDiskFrame g₀,
      restrictFrame g₀ e = basedFraming g₀ (includeData hK b₀L) → ∃ θ, iF θ = e := by
    intro e he
    refine ⟨⟨e.1, e.2.1, fun x hx => ?_⟩, rfl⟩
    have h1 := congrArg (fun a : BasedFrame g₀ => a.1 ⟨x, hx⟩) he
    change e.1 x = framing b₀L.1 x at h1
    rw [h1, hfr ⟨x, hx⟩]
    exact (hG₀d x).symm
  have hχj : Compresses ((basedFraming g₀).comp (includeData hK)) := by
    have he : (basedFraming g₀).comp (includeData hK) =
        (includeFrame hK).comp (framingMap hK) := ContinuousMap.ext fun _ => rfl
    rw [he]
    exact (compresses_includeFrame hK).comp hΨ
  exact compresses_of_fibrations (p := basedBoundary g₀) (r := restrictFrame g₀)
    (d := basedDerivative g₀) (χ := basedFraming g₀) (j := includeData hK)
    (Φ := derivativeMap G₀) (i := iE) (i' := iF) (b₁ := b₀L)
    (isSerreFibration_basedBoundary g₀ hkn) (isSerreFibration_restrictFrame g₀)
    (restrict_derivative g₀) (compresses_includeData hK) hχj (extends_basedImm g₀)
    (extends_basedDiskFrame g₀) hiE hiF hfib hsurj hfib' hsurj' fun _ => rfl

end Novikov.WallSurgery.Smale
