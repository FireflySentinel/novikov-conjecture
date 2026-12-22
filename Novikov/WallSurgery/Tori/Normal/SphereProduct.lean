module

public import Novikov.WallSurgery.Tori.Normal.TorusManifold
public import Mathlib.Geometry.Euclidean.Inversion.Calculus

@[expose] public section

noncomputable section

open Set Function Metric Topology EuclideanGeometry Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ}

def stereoUp (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k+1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => 2 * v i / (1 + ‖v‖ ^ 2))
    ((1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)))

theorem stereoUp_castSucc (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    stereoUp v i.castSucc = 2 * v i / (1 + ‖v‖ ^ 2) := by
  unfold stereoUp
  rw [PiLp.toLp_apply, Fin.snoc_castSucc]

theorem stereoUp_last (v : EuclideanSpace ℝ (Fin k)) :
    stereoUp v (Fin.last k) = (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) := by
  unfold stereoUp
  rw [PiLp.toLp_apply, Fin.snoc_last]

theorem norm_sq_succ (x : EuclideanSpace ℝ (Fin (k+1))) :
    ‖x‖ ^ 2 = (∑ i : Fin k, x i.castSucc ^ 2) + x (Fin.last k) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]

theorem norm_stereoUp (v : EuclideanSpace ℝ (Fin k)) : ‖stereoUp v‖ = 1 := by
  have h : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
  have s : ‖stereoUp v‖ ^ 2 = 1 := by
    rw [norm_sq_succ, stereoUp_last]
    simp only [stereoUp_castSucc, div_pow, mul_pow]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
    field_simp
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp s

theorem contDiff_stereoUp : ContDiff ℝ ∞ (stereoUp (k := k)) := by
  have d : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin k) => 1 + ‖v‖ ^ 2 :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have ne : ∀ v : EuclideanSpace ℝ (Fin k), 1 + ‖v‖ ^ 2 ≠ 0 := fun v =>
    (by positivity : (0 : ℝ) < 1 + ‖v‖ ^ 2).ne'
  refine contDiff_piLp' 2 fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    simp only [stereoUp_last]
    exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div d ne
  | cast i =>
    simp only [stereoUp_castSucc]
    exact (contDiff_const.mul (contDiff_piLp_apply 2)).div d ne

def stereoMirror (k : ℕ) : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
  if h : 0 < k then
    (ℝ ∙ (EuclideanSpace.single (⟨0, h⟩ : Fin k) (1 : ℝ)))ᗮ.reflection
  else LinearIsometryEquiv.refl ℝ _

theorem stereoMirror_mirror (v : EuclideanSpace ℝ (Fin k)) : stereoMirror k (stereoMirror k v) = v := by
  unfold stereoMirror
  split_ifs
  · exact Submodule.reflection_reflection _ v
  · rfl

theorem det_stereoMirror (h : 0 < k) :
    LinearMap.det (stereoMirror k).toLinearEquiv.toLinearMap = -1 := by
  unfold stereoMirror
  rw [dite_eq_left h]
  refine (Submodule.det_reflection _).trans ?_
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton, pow_one]
  intro c
  have := congrArg (fun x : EuclideanSpace ℝ (Fin k) => x ⟨0, h⟩) c
  simp at this

def southFlip (k : ℕ) (x : EuclideanSpace ℝ (Fin (k+1))) : EuclideanSpace ℝ (Fin (k+1)) :=
  WithLp.toLp 2 (Function.update x.ofLp (Fin.last k) (-x (Fin.last k)))

theorem southFlip_castSucc (x : EuclideanSpace ℝ (Fin (k+1))) (i : Fin k) :
    southFlip k x i.castSucc = x i.castSucc :=
  Function.update_of_ne (Fin.castSucc_ne_last i) _ _

theorem southFlip_last (x : EuclideanSpace ℝ (Fin (k+1))) :
    southFlip k x (Fin.last k) = -x (Fin.last k) :=
  Function.update_self _ _ _

theorem norm_southFlip (x : EuclideanSpace ℝ (Fin (k+1))) : ‖southFlip k x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_succ, norm_sq_succ, southFlip_last, neg_sq]
  simp only [southFlip_castSucc]

def stereoSphere (b : Bool) (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k+1)) :=
  if b then southFlip k (stereoUp (stereoMirror k v)) else stereoUp v

theorem norm_stereoSphere (b : Bool) (v : EuclideanSpace ℝ (Fin k)) : ‖stereoSphere b v‖ = 1 := by
  unfold stereoSphere
  split_ifs
  · rw [norm_southFlip, norm_stereoUp]
  · exact norm_stereoUp v

def poleSign (b : Bool) : ℝ := if b then -1 else 1

def stereoCoord (b : Bool) (x : EuclideanSpace ℝ (Fin (k+1))) : EuclideanSpace ℝ (Fin k) :=
  let y : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 fun i => x i.castSucc / (1 + poleSign b * x (Fin.last k))
  if b then stereoMirror k y else y

theorem stereoCoord_stereoSphere (b : Bool) (v : EuclideanSpace ℝ (Fin k)) :
    stereoCoord b (stereoSphere b v) = v := by
  have key : ∀ w : EuclideanSpace ℝ (Fin k),
      (WithLp.toLp 2 fun i => stereoUp w i.castSucc / (1 + stereoUp w (Fin.last k)) :
        EuclideanSpace ℝ (Fin k)) = w := by
    intro w
    have h : (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2).ne'
    have s : 1 + (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = 2 / (1 + ‖w‖ ^ 2) := by
      field_simp
      ring
    refine PiLp.ext fun i => ?_
    change stereoUp w i.castSucc / (1 + stereoUp w (Fin.last k)) = w i
    rw [stereoUp_castSucc, stereoUp_last, s]
    field_simp
  cases b
  · change (WithLp.toLp 2 fun i => stereoUp v i.castSucc / (1 + 1 * stereoUp v (Fin.last k)) :
      EuclideanSpace ℝ (Fin k)) = v
    simp only [one_mul]
    exact key v
  · change stereoMirror k (WithLp.toLp 2 fun i => southFlip k (stereoUp (stereoMirror k v)) i.castSucc /
      (1 + -1 * southFlip k (stereoUp (stereoMirror k v)) (Fin.last k))) = v
    simp only [southFlip_castSucc, southFlip_last, neg_one_mul, neg_neg]
    rw [key, stereoMirror_mirror]

theorem stereoSphere_stereoCoord (b : Bool) {x : EuclideanSpace ℝ (Fin (k+1))} (hx : ‖x‖ = 1)
    (h : 1 + poleSign b * x (Fin.last k) ≠ 0) : stereoSphere b (stereoCoord b x) = x := by
  have key : ∀ y : EuclideanSpace ℝ (Fin (k+1)), ‖y‖ = 1 → 1 + y (Fin.last k) ≠ 0 →
      stereoUp (WithLp.toLp 2 fun i => y i.castSucc / (1 + y (Fin.last k))) = y := by
    intro y hy hne
    set w : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 fun i => y i.castSucc / (1 + y (Fin.last k)) with hw
    have sum : ∑ i : Fin k, y i.castSucc ^ 2 = 1 - y (Fin.last k) ^ 2 := by
      have s := norm_sq_succ y
      rw [hy, one_pow] at s
      linarith
    have nw : ‖w‖ ^ 2 = (1 - y (Fin.last k)) / (1 + y (Fin.last k)) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have e : ∀ i, w i ^ 2 = y i.castSucc ^ 2 / (1 + y (Fin.last k)) ^ 2 := fun i => div_pow _ _ _
      simp only [e]
      rw [← Finset.sum_div, sum]
      field_simp
      ring
    have d : 1 + ‖w‖ ^ 2 = 2 / (1 + y (Fin.last k)) := by
      rw [nw]
      field_simp
      ring
    refine PiLp.ext fun j => ?_
    induction j using Fin.lastCases with
    | last =>
      rw [stereoUp_last, d, nw]
      field_simp
      ring
    | cast i =>
      rw [stereoUp_castSucc, d]
      change 2 * (y i.castSucc / (1 + y (Fin.last k))) / (2 / (1 + y (Fin.last k))) = _
      field_simp
  cases b
  · change stereoUp (WithLp.toLp 2 fun i => x i.castSucc / (1 + 1 * x (Fin.last k))) = x
    simp only [one_mul]
    exact key x hx (by simpa [poleSign] using h)
  · change southFlip k (stereoUp (stereoMirror k (stereoMirror k
      (WithLp.toLp 2 fun i => x i.castSucc / (1 + -1 * x (Fin.last k)))))) = x
    rw [stereoMirror_mirror]
    have e : (WithLp.toLp 2 fun i => x i.castSucc / (1 + -1 * x (Fin.last k)) :
        EuclideanSpace ℝ (Fin k)) = WithLp.toLp 2 fun i =>
          southFlip k x i.castSucc / (1 + southFlip k x (Fin.last k)) := by
      simp only [southFlip_castSucc, southFlip_last, neg_one_mul]
    rw [e, key (southFlip k x) (by rw [norm_southFlip, hx])
      (by rw [southFlip_last]; simpa [poleSign] using h)]
    refine PiLp.ext fun j => ?_
    induction j using Fin.lastCases with
    | last => rw [southFlip_last, southFlip_last, neg_neg]
    | cast i => rw [southFlip_castSucc, southFlip_castSucc]

theorem contDiffAt_stereoCoord (b : Bool) {x : EuclideanSpace ℝ (Fin (k+1))}
    (h : 1 + poleSign b * x (Fin.last k) ≠ 0) : ContDiffAt ℝ ∞ (stereoCoord b) x := by
  have base : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (k+1)) =>
      (WithLp.toLp 2 fun i => x i.castSucc / (1 + poleSign b * x (Fin.last k)) :
        EuclideanSpace ℝ (Fin k))) x := by
    refine (contDiffAt_piLp 2).2 fun i => ?_
    exact (contDiff_piLp_apply 2).contDiffAt.div (contDiffAt_const.add
      (contDiffAt_const.mul (contDiff_piLp_apply 2).contDiffAt)) h
  cases b
  · exact base
  · exact (stereoMirror k).toContinuousLinearEquiv.contDiff.contDiffAt.comp x base

theorem contDiff_stereoSphere (b : Bool) : ContDiff ℝ ∞ (stereoSphere (k := k) b) := by
  cases b
  · exact contDiff_stereoUp
  · have flip : ContDiff ℝ ∞ (southFlip k) := by
      refine contDiff_piLp' 2 fun j => ?_
      induction j using Fin.lastCases with
      | last =>
        simp only [southFlip_last]
        exact (contDiff_piLp_apply 2).neg
      | cast i =>
        simp only [southFlip_castSucc]
        exact contDiff_piLp_apply 2
    exact flip.comp (contDiff_stereoUp.comp (stereoMirror k).toContinuousLinearEquiv.contDiff)

def stereoSpherePoint (b : Bool) (v : EuclideanSpace ℝ (Fin k)) : HandleSphere (k+1) :=
  ⟨stereoSphere b v, mem_sphere_zero_iff_norm.2 (norm_stereoSphere b v)⟩

def poleChart (k : ℕ) (b : Bool) :
    OpenPartialHomeomorph (HandleSphere (k+1)) (EuclideanSpace ℝ (Fin k)) where
  toFun x := stereoCoord b x.1
  invFun := stereoSpherePoint b
  source := {x | 1 + poleSign b * x.1 (Fin.last k) ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' v _ := by
    have h : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
    have s : ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = ‖v‖ →
        1 + stereoUp w (Fin.last k) ≠ 0 := by
      intro w hw
      rw [stereoUp_last, hw]
      have e : 1 + (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) = 2 / (1 + ‖v‖ ^ 2) := by
        field_simp
        ring
      rw [e]
      exact div_ne_zero two_ne_zero h.ne'
    change 1 + poleSign b * stereoSphere b v (Fin.last k) ≠ 0
    cases b
    · change 1 + 1 * stereoUp v (Fin.last k) ≠ 0
      rw [one_mul]
      exact s v rfl
    · change 1 + -1 * southFlip k (stereoUp (stereoMirror k v)) (Fin.last k) ≠ 0
      rw [southFlip_last, neg_one_mul, neg_neg]
      exact s _ ((stereoMirror k).norm_map v)
  left_inv' x hx := Subtype.ext
    (stereoSphere_stereoCoord b (mem_sphere_zero_iff_norm.1 x.2) hx)
  right_inv' v _ := stereoCoord_stereoSphere b v
  open_source := isOpen_ne_fun (continuous_const.add (continuous_const.mul
    ((PiLp.continuous_apply 2 _ (Fin.last k)).comp continuous_subtype_val))) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := fun x hx => ((contDiffAt_stereoCoord b hx).continuousAt.comp
    continuous_subtype_val.continuousAt).continuousWithinAt
  continuousOn_invFun := (Continuous.subtype_mk (contDiff_stereoSphere b).continuous _).continuousOn

def stereoSign (x : HandleSphere (k+1)) : Bool := decide (x.1 (Fin.last k) < 0)

theorem mem_poleChart_source (x : HandleSphere (k+1)) :
    x ∈ (poleChart k (stereoSign x)).source := by
  change 1 + poleSign (stereoSign x) * x.1 (Fin.last k) ≠ 0
  unfold stereoSign poleSign
  by_cases h : x.1 (Fin.last k) < 0
  · rw [decide_eq_true h, ite_eq_left rfl]
    exact (by linarith : (0 : ℝ) < 1 + -1 * x.1 (Fin.last k)).ne'
  · rw [decide_eq_false h, ite_eq_right (by decide)]
    exact (by linarith [not_lt.mp h] : (0 : ℝ) < 1 + 1 * x.1 (Fin.last k)).ne'

def sphereProductEquiv (k n : ℕ) :
    ((Fin n → ℝ) × EuclideanSpace ℝ (Fin k)) ≃L[ℝ] (Fin (k + n) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])

abbrev SphereProduct (k n : ℕ) := Torus n × HandleSphere (k+1)

def sphereProductChart (a : Fin n → ℝ) (b : Bool) :
    OpenPartialHomeomorph (SphereProduct k n) (Fin (k + n) → ℝ) :=
  ((torusBaseChart a).prod (poleChart k b)).transHomeomorph
    (sphereProductEquiv k n).toHomeomorph

instance sphereProductCharted (k n : ℕ) : ChartedSpace (Fin (k + n) → ℝ) (SphereProduct k n) where
  atlas := range fun p : SphereProduct k n =>
    sphereProductChart (torusBase p.1) (stereoSign p.2)
  chartAt p := sphereProductChart (torusBase p.1) (stereoSign p.2)
  mem_chart_source p := ⟨mem_torusBaseChart_source p.1, mem_poleChart_source p.2⟩
  chart_mem_atlas p := mem_range_self p

theorem sphere_transition {b b' : Bool} {v : EuclideanSpace ℝ (Fin k)}
    (hv : v ∈ ((poleChart k b).symm.trans (poleChart k b')).source) (h : b ≠ b') :
    v ≠ 0 ∧ ∀ᶠ w in 𝓝 v, (poleChart k b).symm.trans (poleChart k b') w =
      stereoMirror k (inversion 0 1 w) := by
  have inv : ∀ w : EuclideanSpace ℝ (Fin k), inversion 0 1 w = (‖w‖ ^ 2)⁻¹ • w := by
    intro w
    change ((1 : ℝ) / dist w 0) ^ 2 • (w - 0) + 0 = _
    rw [dist_zero_right, sub_zero, add_zero, div_pow, one_pow, one_div]
  have value : ∀ w : EuclideanSpace ℝ (Fin k), w ≠ 0 →
      stereoCoord b' (stereoSphere b w) = stereoMirror k (inversion 0 1 w) := by
    intro w hw
    have n0 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
    have d : (1 : ℝ) + ‖w‖ ^ 2 ≠ 0 := (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2).ne'
    have s : 1 - (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) = 2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
      field_simp
      ring
    have key : ∀ u : EuclideanSpace ℝ (Fin k), ‖u‖ = ‖w‖ →
        (WithLp.toLp 2 fun i => stereoUp u i.castSucc / (1 - stereoUp u (Fin.last k)) :
          EuclideanSpace ℝ (Fin k)) = inversion 0 1 u := by
      intro u hu
      rw [inv]
      refine PiLp.ext fun i => ?_
      change stereoUp u i.castSucc / (1 - stereoUp u (Fin.last k)) = (‖u‖ ^ 2)⁻¹ * u i
      rw [stereoUp_castSucc, stereoUp_last, hu, s]
      field_simp
    cases b <;> cases b'
    · exact absurd rfl h
    · change stereoMirror k (WithLp.toLp 2 fun i => stereoUp w i.castSucc /
        (1 + -1 * stereoUp w (Fin.last k))) = _
      simp only [neg_one_mul, ← sub_eq_add_neg]
      rw [key w rfl]
    · change (WithLp.toLp 2 fun i => southFlip k (stereoUp (stereoMirror k w)) i.castSucc /
        (1 + 1 * southFlip k (stereoUp (stereoMirror k w)) (Fin.last k)) :
          EuclideanSpace ℝ (Fin k)) = _
      simp only [southFlip_castSucc, southFlip_last, one_mul, ← sub_eq_add_neg]
      rw [key (stereoMirror k w) ((stereoMirror k).norm_map w), inv, inv, (stereoMirror k).norm_map, map_smul]
    · exact absurd rfl h
  have v0 : v ≠ 0 := by
    rintro rfl
    have m := hv.2
    change 1 + poleSign b' * stereoSphere b 0 (Fin.last k) ≠ 0 at m
    have m0 : stereoMirror k (0 : EuclideanSpace ℝ (Fin k)) = 0 := map_zero _
    cases b <;> cases b'
    · exact h rfl
    · change 1 + -1 * stereoUp (0 : EuclideanSpace ℝ (Fin k)) (Fin.last k) ≠ 0 at m
      rw [stereoUp_last] at m
      simp at m
    · change 1 + 1 * southFlip k (stereoUp (stereoMirror k 0)) (Fin.last k) ≠ 0 at m
      rw [southFlip_last, m0, stereoUp_last] at m
      simp at m
    · exact h rfl
  refine ⟨v0, ?_⟩
  filter_upwards [isOpen_ne.mem_nhds v0] with w hw
  exact value w hw

theorem contDiffOn_sphere_transition (b b' : Bool) :
    ContDiffOn ℝ ∞ ((poleChart k b).symm.trans (poleChart k b'))
      ((poleChart k b).symm.trans (poleChart k b')).source := by
  intro v hv
  have h : ContDiffAt ℝ ∞ (stereoCoord b' ∘ stereoSphere b) v :=
    (contDiffAt_stereoCoord b' hv.2).comp v (contDiff_stereoSphere b).contDiffAt
  exact h.contDiffWithinAt

theorem det_sphere_transition {b b' : Bool} {v : EuclideanSpace ℝ (Fin k)}
    (hv : v ∈ ((poleChart k b).symm.trans (poleChart k b')).source) :
    0 < (fderiv ℝ ((poleChart k b).symm.trans (poleChart k b')) v).det := by
  by_cases h : b = b'
  · subst h
    have e : (poleChart k b).symm.trans (poleChart k b) =ᶠ[𝓝 v]
        (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) :=
      Filter.Eventually.of_forall fun w => stereoCoord_stereoSphere b w
    rw [e.fderiv_eq, fderiv_id]
    change 0 < LinearMap.det (LinearMap.id :
      EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))
    rw [LinearMap.det_id]
    exact one_pos
  obtain ⟨v0, e⟩ := sphere_transition hv h
  have k0 : 0 < k := by
    refine Nat.pos_of_ne_zero fun z => v0 ?_
    subst z
    exact Subsingleton.elim _ _
  have d := (stereoMirror k).toContinuousLinearEquiv.hasFDerivAt.comp v
    (hasFDerivAt_inversion (c := (0 : EuclideanSpace ℝ (Fin k))) (R := 1) v0)
  rw [Filter.EventuallyEq.fderiv_eq (f := (stereoMirror k).toContinuousLinearEquiv ∘ inversion 0 1) e,
    d.fderiv]
  change 0 < LinearMap.det ((stereoMirror k).toLinearEquiv.toLinearMap ∘ₗ
    (((1 / dist v 0) ^ 2 : ℝ) •
      ((ℝ ∙ (v - 0))ᗮ.reflection).toLinearEquiv.toLinearMap))
  rw [LinearMap.det_comp, det_stereoMirror k0, LinearMap.det_smul, finrank_euclideanSpace_fin]
  have r : LinearMap.det ((ℝ ∙ (v - 0))ᗮ.reflection).toLinearEquiv.toLinearMap = -1 := by
    refine (Submodule.det_reflection _).trans ?_
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by rwa [sub_zero]), pow_one]
  rw [r, dist_zero_right]
  have p : 0 < ((1 / ‖v‖) ^ 2) ^ k := by
    have := norm_pos_iff.mpr v0
    positivity
  linarith

theorem exists_of_mem_sphereProduct_atlas
    {e : OpenPartialHomeomorph (SphereProduct k n) (Fin (k + n) → ℝ)}
    (he : e ∈ atlas (Fin (k + n) → ℝ) (SphereProduct k n)) :
    ∃ (a : Fin n → ℝ) (b : Bool), e = sphereProductChart a b := by
  have h : e ∈ range fun p : SphereProduct k n =>
      sphereProductChart (torusBase p.1) (stereoSign p.2) := he
  obtain ⟨p, hp⟩ := h
  exact ⟨_, _, hp.symm⟩

theorem sphereProduct_transition {a a' : Fin n → ℝ} {b b' : Bool} {z : Fin (k + n) → ℝ}
    (hz : z ∈ ((sphereProductChart (k := k) a b).symm.trans (sphereProductChart a' b')).source) :
    ((sphereProductEquiv k n).symm z).1 ∈ ((torusBaseChart a).symm.trans (torusBaseChart a')).source ∧
      ((sphereProductEquiv k n).symm z).2 ∈
        ((poleChart k b).symm.trans (poleChart k b')).source :=
  ⟨⟨hz.1.1, hz.2.1⟩, ⟨hz.1.2, hz.2.2⟩⟩

theorem contDiffAt_sphereProduct_transition {a a' : Fin n → ℝ} {b b' : Bool}
    {z : Fin (k + n) → ℝ}
    (hz : z ∈ ((sphereProductChart (k := k) a b).symm.trans (sphereProductChart a' b')).source) :
    ContDiffAt ℝ ∞ ((sphereProductChart (k := k) a b).symm.trans (sphereProductChart a' b')) z ∧
      0 < (fderiv ℝ ((sphereProductChart (k := k) a b).symm.trans
        (sphereProductChart a' b')) z).det := by
  obtain ⟨h1, h2⟩ := sphereProduct_transition hz
  set E := sphereProductEquiv k n
  set A := (torusBaseChart a).symm.trans (torusBaseChart a') with hA
  set B := (poleChart k b).symm.trans (poleChart k b') with hB
  have e : ((sphereProductChart (k := k) a b).symm.trans (sphereProductChart a' b') :
      (Fin (k + n) → ℝ) → (Fin (k + n) → ℝ)) = E ∘ Prod.map A B ∘ E.symm := rfl
  have cA : ContDiffAt ℝ ∞ A (E.symm z).1 := by
    obtain ⟨u, hu⟩ := torusTransition_eventually a a' h1
    exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hu
  have cB : ContDiffAt ℝ ∞ B (E.symm z).2 :=
    (contDiffOn_sphere_transition b b').contDiffAt (B.open_source.mem_nhds h2)
  have c : ContDiffAt ℝ ∞ (E ∘ Prod.map A B ∘ E.symm) z :=
    E.contDiff.contDiffAt.comp z ((cA.prodMap cB).comp z E.symm.contDiff.contDiffAt)
  refine ⟨e ▸ c, ?_⟩
  have dA : HasFDerivAt A (ContinuousLinearMap.id ℝ (Fin n → ℝ)) (E.symm z).1 := by
    obtain ⟨u, hu⟩ := torusTransition_eventually a a' h1
    exact ((hasFDerivAt_id _).add_const u).congr_of_eventuallyEq hu
  have dB := (cB.differentiableAt (by simp)).hasFDerivAt
  have d := E.hasFDerivAt.comp z
    ((HasFDerivAt.prodMap (E.symm z) dA dB).comp z E.symm.hasFDerivAt)
  rw [e, d.fderiv]
  change 0 < LinearMap.det (E.toLinearEquiv.toLinearMap ∘ₗ
    ((LinearMap.id (R := ℝ) (M := Fin n → ℝ)).prodMap (fderiv ℝ B (E.symm z).2).toLinearMap) ∘ₗ
      E.toLinearEquiv.symm.toLinearMap)
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  exact det_sphere_transition h2

instance sphereProductManifold (k n : ℕ) :
    IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (SphereProduct k n) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (SphereProduct k n) ?_
  intro e e' he he'
  obtain ⟨a, b, rfl⟩ := exists_of_mem_sphereProduct_atlas he
  obtain ⟨a', b', rfl⟩ := exists_of_mem_sphereProduct_atlas he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, inter_univ, preimage_id_eq, id_eq]
  exact fun z hz => (contDiffAt_sphereProduct_transition hz).1.contDiffWithinAt

theorem sphereProduct_positivelyOriented (k n : ℕ) :
    PositivelyOriented (k + n) (SphereProduct k n) := by
  intro e he e' he' z hz
  obtain ⟨a, b, rfl⟩ := exists_of_mem_sphereProduct_atlas he
  obtain ⟨a', b', rfl⟩ := exists_of_mem_sphereProduct_atlas he'
  exact (contDiffAt_sphereProduct_transition hz).2

def sphereProductOriented (k n : ℕ) : ClosedOrientedManifold.{0} (k + n) where
  space := TopCat.of (SphereProduct k n)
  hausdorff := inferInstanceAs (T2Space (SphereProduct k n))
  compact := inferInstanceAs (CompactSpace (SphereProduct k n))
  secondCountable := inferInstanceAs (SecondCountableTopology (SphereProduct k n))
  charts := inferInstanceAs (ChartedSpace (Fin (k + n) → ℝ) (SphereProduct k n))
  fundamentalClass :=
    (exists_orientedIntegralFundamentalClass (k + n) (TopCat.of (SphereProduct k n))
      (sphereProduct_positivelyOriented k n)).choose
  localOrientation :=
    (exists_orientedIntegralFundamentalClass (k + n) (TopCat.of (SphereProduct k n))
      (sphereProduct_positivelyOriented k n)).choose_spec

theorem exists_torusBaseChart_torusMk (a w₀ : Fin n → ℝ)
    (h : torusMk w₀ ∈ (torusBaseChart a).source) :
    ∃ v : Fin n → ℝ, ∀ᶠ w in 𝓝 w₀, torusBaseChart a (torusMk w) = w + v := by
  set a' : Fin n → ℝ := fun i => w₀ i - 1 / 2 with ha'
  have t : w₀ ∈ (torusBaseChart a').target := by
    intro i _
    change w₀ i ∈ Ioo (a' i) (a' i + 1)
    rw [ha']
    constructor <;> linarith
  have mem : w₀ ∈ ((torusBaseChart a').symm.trans (torusBaseChart a)).source := ⟨t, h⟩
  obtain ⟨v, hv⟩ := torusTransition_eventually a' a mem
  exact ⟨v, hv⟩

theorem contMDiffAt_sphereProduct {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → SphereProduct k n} {x : N} (τ : N → Fin n → ℝ)
    (hτ : ContMDiffAt J 𝓘(ℝ, Fin n → ℝ) ∞ τ x) (ht : ∀ᶠ z in 𝓝 x, (f z).1 = torusMk (τ z))
    (hs : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (k+1))) ∞
      (fun z => ((f z).2 : EuclideanSpace ℝ (Fin (k+1)))) x) (hc : ContinuousAt f x) :
    ContMDiffAt J 𝓘(ℝ, Fin (k + n) → ℝ) ∞ f x := by
  refine contMDiffAt_iff_target.2 ⟨hc, ?_⟩
  set a := torusBase (f x).1 with ha
  set b := stereoSign (f x).2 with hb
  have e : (extChartAt 𝓘(ℝ, Fin (k + n) → ℝ) (f x) ∘ f) = fun z =>
      sphereProductEquiv k n (torusBaseChart a (f z).1,
        stereoCoord b ((f z).2 : EuclideanSpace ℝ (Fin (k+1)))) := rfl
  rw [e]
  have h0 : torusMk (τ x) = (f x).1 := (ht.self_of_nhds).symm
  have mem : torusMk (τ x) ∈ (torusBaseChart a).source := h0 ▸ mem_torusBaseChart_source (f x).1
  obtain ⟨v, hv⟩ := exists_torusBaseChart_torusMk a (τ x) mem
  have torus : ContMDiffAt J 𝓘(ℝ, Fin n → ℝ) ∞ (fun z => torusBaseChart a (f z).1) x := by
    refine (hτ.add (contMDiffAt_const (c := v))).congr_of_eventuallyEq ?_
    filter_upwards [ht, hτ.continuousAt.eventually hv] with z hz hw
    rw [hz]
    exact hw
  have sphere : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun z => stereoCoord b ((f z).2 : EuclideanSpace ℝ (Fin (k+1)))) x := by
    have m : 1 + poleSign b * ((f x).2 : EuclideanSpace ℝ (Fin (k+1))) (Fin.last k) ≠ 0 :=
      mem_poleChart_source (f x).2
    exact ContDiffAt.comp_contMDiffAt (I := J) (g := stereoCoord b)
      (f := fun z => ((f z).2 : EuclideanSpace ℝ (Fin (k+1)))) (contDiffAt_stereoCoord b m) hs
  exact (sphereProductEquiv k n).contDiff.comp_contMDiffAt (torus.prodMk_space sphere)

theorem contMDiffAt_sphereProduct_coords (z₀ : SphereProduct k n) (a : Fin n → ℝ)
    (ha : z₀.1 ∈ (torusBaseChart a).source) :
    ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun z : SphereProduct k n => torusBaseChart a z.1) z₀ ∧
      ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k+1))) ∞
        (fun z : SphereProduct k n => (z.2 : EuclideanSpace ℝ (Fin (k+1)))) z₀ := by
  set a₀ := torusBase z₀.1 with ha₀
  set b₀ := stereoSign z₀.2 with hb₀
  set C := sphereProductChart (k := k) a₀ b₀ with hC
  have mem : z₀ ∈ C.source := ⟨mem_torusBaseChart_source z₀.1, mem_poleChart_source z₀.2⟩
  have chart : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ C z₀ :=
    contMDiffAt_extChartAt (I := 𝓘(ℝ, Fin (k + n) → ℝ)) (x := z₀)
  have coords : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ)
      𝓘(ℝ, (Fin n → ℝ) × EuclideanSpace ℝ (Fin k)) ∞
      (fun z => (sphereProductEquiv k n).symm (C z)) z₀ :=
    (sphereProductEquiv k n).symm.contDiff.comp_contMDiffAt chart
  have near : ∀ᶠ z in 𝓝 z₀, z ∈ C.source := C.open_source.mem_nhds mem
  have back : ∀ z ∈ C.source,
      torusMk ((sphereProductEquiv k n).symm (C z)).1 = z.1 ∧
        stereoSphere b₀ ((sphereProductEquiv k n).symm (C z)).2 =
          (z.2 : EuclideanSpace ℝ (Fin (k+1))) := by
    intro z hz
    have e : (sphereProductEquiv k n).symm (C z) =
        (torusBaseChart a₀ z.1, poleChart k b₀ z.2) :=
      (sphereProductEquiv k n).symm_apply_apply _
    rw [e]
    exact ⟨torusMk_torusBaseChart a₀ hz.1,
      congrArg Subtype.val ((poleChart k b₀).left_inv hz.2)⟩
  have first : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun z => ((sphereProductEquiv k n).symm (C z)).1) z₀ :=
    contMDiffAt_fst.comp z₀ (modelWithCornersSelf_prod (𝕜 := ℝ) (E := Fin n → ℝ)
      (F := EuclideanSpace ℝ (Fin k)) ▸ chartedSpaceSelf_prod (H := Fin n → ℝ)
      (H' := EuclideanSpace ℝ (Fin k)) ▸ coords)
  have second : ContMDiffAt 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun z => ((sphereProductEquiv k n).symm (C z)).2) z₀ :=
    contMDiffAt_snd.comp z₀ (modelWithCornersSelf_prod (𝕜 := ℝ) (E := Fin n → ℝ)
      (F := EuclideanSpace ℝ (Fin k)) ▸ chartedSpaceSelf_prod (H := Fin n → ℝ)
      (H' := EuclideanSpace ℝ (Fin k)) ▸ coords)
  constructor
  · have w : torusMk ((sphereProductEquiv k n).symm (C z₀)).1 ∈ (torusBaseChart a).source :=
      (back z₀ mem).1.symm ▸ ha
    obtain ⟨v, hv⟩ := exists_torusBaseChart_torusMk a _ w
    refine (first.add (contMDiffAt_const (c := v))).congr_of_eventuallyEq ?_
    filter_upwards [near, first.continuousAt.eventually hv] with z hz hw
    rw [← (back z hz).1]
    exact hw
  · refine ((contDiff_stereoSphere b₀).comp_contMDiffAt second).congr_of_eventuallyEq ?_
    filter_upwards [near] with z hz
    exact (back z hz).2.symm

theorem isSmoothAtlas_sphereProductOriented (k n : ℕ) :
    PontryaginDef.IsSmoothAtlas (sphereProductOriented k n) := sphereProductManifold k n

end Novikov.WallSurgery.Tori
