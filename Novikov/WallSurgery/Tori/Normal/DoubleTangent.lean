module

public import Novikov.WallSurgery.Tori.Normal.DoubleHomotopy
public import Novikov.WallSurgery.Tori.Normal.DoubleFrame
public import Novikov.WallSurgery.Tori.Normal.Grass
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n r : ℕ}

abbrev FrameSpace (k n r : ℕ) := ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)

def twistLinear (hr : 0 < r) (p : EuclideanSpace ℝ (Fin (k+1))) :
    ((EuclideanSpace ℝ (Fin (k+1)) × (Fin n → ℝ)) × (Fin r → ℝ)) →ₗ[ℝ] FrameSpace k n r where
  toFun z := ((fun i => (z.1.1 + z.2 ⟨0, hr⟩ • p) i.castSucc, z.1.2),
    update z.2 ⟨0, hr⟩ ((z.1.1 + z.2 ⟨0, hr⟩ • p) (Fin.last k)))
  map_add' a b := by
    have e : (a + b).1.1 + (a + b).2 ⟨0, hr⟩ • p =
        (a.1.1 + a.2 ⟨0, hr⟩ • p) + (b.1.1 + b.2 ⟨0, hr⟩ • p) := by
      change (a.1.1 + b.1.1) + (a.2 ⟨0, hr⟩ + b.2 ⟨0, hr⟩) • p = _
      rw [add_smul]
      abel
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (funext fun j => ?_)
    · exact congrArg (fun u : EuclideanSpace ℝ (Fin (k+1)) => u i.castSucc) e
    · change update (a.2 + b.2) ⟨0, hr⟩ _ j = update a.2 ⟨0, hr⟩ _ j + update b.2 ⟨0, hr⟩ _ j
      by_cases h : j = ⟨0, hr⟩
      · subst h
        simp only [update_self]
        exact congrArg (fun u : EuclideanSpace ℝ (Fin (k+1)) => u (Fin.last k)) e
      · simp only [update_of_ne h]
        rfl
  map_smul' c a := by
    have e : (c • a).1.1 + (c • a).2 ⟨0, hr⟩ • p = c • (a.1.1 + a.2 ⟨0, hr⟩ • p) := by
      change c • a.1.1 + (c * a.2 ⟨0, hr⟩) • p = _
      rw [mul_smul, smul_add]
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (funext fun j => ?_)
    · exact congrArg (fun u : EuclideanSpace ℝ (Fin (k+1)) => u i.castSucc) e
    · change update (c • a.2) ⟨0, hr⟩ _ j = c * update a.2 ⟨0, hr⟩ _ j
      by_cases h : j = ⟨0, hr⟩
      · subst h
        simp only [update_self]
        exact congrArg (fun u : EuclideanSpace ℝ (Fin (k+1)) => u (Fin.last k)) e
      · simp only [update_of_ne h]
        rfl

theorem twistLinear_injective (hr : 0 < r) (p : EuclideanSpace ℝ (Fin (k+1)))
    {z z' : (EuclideanSpace ℝ (Fin (k+1)) × (Fin n → ℝ)) × (Fin r → ℝ)}
    (h : twistLinear hr p z = twistLinear hr p z') :
    z.1.1 + z.2 ⟨0, hr⟩ • p = z'.1.1 + z'.2 ⟨0, hr⟩ • p ∧ z.1.2 = z'.1.2 ∧
      ∀ j, j ≠ ⟨0, hr⟩ → z.2 j = z'.2 j := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨h3, h4⟩ := Prod.mk.inj h1
  refine ⟨PiLp.ext fun i => ?_, h4, fun j hj => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      have := congrFun h2 ⟨0, hr⟩
      simpa only [update_self] using this
    | cast i => exact congrFun h3 i
  · have := congrFun h2 j
    simpa only [update_of_ne hj] using this

def lpBlock (k : ℕ) : (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.toContinuousLinearMap

def discTwist (hr : 0 < r) (v : EuclideanSpace ℝ (Fin k)) : FrameSpace k n r →L[ℝ] FrameSpace k n r :=
  (LinearMap.toContinuousLinearMap (twistLinear hr (stereoUp v))).comp
    ((((fderiv ℝ stereoUp v).comp (lpBlock k)).prodMap
      (ContinuousLinearMap.id ℝ (Fin n → ℝ))).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ)))

theorem discTwist_apply (hr : 0 < r) (v : EuclideanSpace ℝ (Fin k)) (z : FrameSpace k n r) :
    discTwist hr v z =
      twistLinear hr (stereoUp v) ((fderiv ℝ stereoUp v (lpBlock k z.1.1), z.1.2), z.2) := rfl

theorem inner_stereoUp_fderiv (v w : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (stereoUp v) (fderiv ℝ stereoUp v w) = 0 := by
  have d : DifferentiableAt ℝ (stereoUp (k := k)) v :=
    contDiff_stereoUp.differentiable (by simp) v
  have c : (fun u : EuclideanSpace ℝ (Fin k) => ‖stereoUp u‖ ^ 2) = fun _ => (1 : ℝ) :=
    funext fun u => by rw [norm_stereoUp, one_pow]
  have h := d.hasFDerivAt.norm_sq
  rw [c] at h
  have e := h.unique (hasFDerivAt_const (1 : ℝ) v)
  have e' := DFunLike.congr_fun e w
  change (2 : ℕ) • inner ℝ (stereoUp v) (fderiv ℝ stereoUp v w) = 0 at e'
  rw [nsmul_eq_mul] at e'
  exact (mul_eq_zero.mp e').resolve_left (by norm_num)

theorem fderiv_stereoUp_injective (v : EuclideanSpace ℝ (Fin k)) :
    Injective (fderiv ℝ (stereoUp (k := k)) v) := by
  have d : DifferentiableAt ℝ (stereoUp (k := k)) v :=
    contDiff_stereoUp.differentiable (by simp) v
  have m : 1 + poleSign false * stereoUp v (Fin.last k) ≠ 0 := by
    have h : (0 : ℝ) < 1 + ‖v‖ ^ 2 := by positivity
    have e : 1 + (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2) = 2 / (1 + ‖v‖ ^ 2) := by
      field_simp
      ring
    change 1 + 1 * _ ≠ 0
    rw [one_mul, stereoUp_last, e]
    exact div_ne_zero two_ne_zero h.ne'
  have c : DifferentiableAt ℝ (stereoCoord (k := k) false) (stereoUp v) :=
    (contDiffAt_stereoCoord false m).differentiableAt (by simp)
  have id : stereoCoord false ∘ stereoUp = (id : EuclideanSpace ℝ (Fin k) → _) :=
    funext fun u => stereoCoord_stereoSphere false u
  have h := fderiv_comp v c d
  rw [id, fderiv_id] at h
  intro a b hab
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  change a = fderiv ℝ (stereoCoord false) (stereoUp v) (fderiv ℝ stereoUp v a) at ha
  change b = fderiv ℝ (stereoCoord false) (stereoUp v) (fderiv ℝ stereoUp v b) at hb
  rw [ha, hb, hab]

theorem discTwist_injective (hr : 0 < r) (v : EuclideanSpace ℝ (Fin k)) :
    Injective (discTwist (n := n) hr v) := by
  intro a b h
  obtain ⟨h1, h2, h3⟩ := twistLinear_injective hr (stereoUp v) h
  change fderiv ℝ stereoUp v (lpBlock k a.1.1) + a.2 ⟨0, hr⟩ • stereoUp v =
    fderiv ℝ stereoUp v (lpBlock k b.1.1) + b.2 ⟨0, hr⟩ • stereoUp v at h1
  have one : inner ℝ (stereoUp v) (stereoUp v) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_stereoUp, one_pow]
  have w := congrArg (inner ℝ (stereoUp v)) h1
  rw [inner_add_right, inner_add_right, inner_stereoUp_fderiv, inner_stereoUp_fderiv,
    real_inner_smul_right, real_inner_smul_right, one, mul_one, mul_one, zero_add, zero_add] at w
  rw [w] at h1
  have dv := fderiv_stereoUp_injective v (add_right_cancel h1)
  refine Prod.ext (Prod.ext ?_ h2) (funext fun j => ?_)
  · exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.injective dv
  · by_cases hj : j = ⟨0, hr⟩
    · subst hj
      exact w
    · exact h3 j hj

theorem continuous_discTwist (hr : 0 < r) (z : FrameSpace k n r) :
    Continuous fun v : EuclideanSpace ℝ (Fin k) => discTwist hr v z := by
  have s : Continuous (stereoUp (k := k)) := contDiff_stereoUp.continuous
  have d : Continuous fun v : EuclideanSpace ℝ (Fin k) =>
      fderiv ℝ stereoUp v (lpBlock k z.1.1) :=
    (contDiff_stereoUp.continuous_fderiv (by simp)).clm_apply continuous_const
  have u : Continuous fun v : EuclideanSpace ℝ (Fin k) =>
      fderiv ℝ stereoUp v (lpBlock k z.1.1) + z.2 ⟨0, hr⟩ • stereoUp v :=
    d.add ((continuous_const (y := z.2 ⟨0, hr⟩)).smul s)
  simp only [discTwist_apply]
  refine ((continuous_pi fun i : Fin k => (PiLp.continuous_apply 2 _ i.castSucc).comp u).prodMk
    continuous_const).prodMk ?_
  exact continuous_const.update _ ((PiLp.continuous_apply 2 _ (Fin.last k)).comp u)

theorem hasFDerivAt_stereoUp_zero (w : EuclideanSpace ℝ (Fin k)) :
    fderiv ℝ (stereoUp (k := k)) 0 w =
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => 2 * w i) 0) := by
  have d : DifferentiableAt ℝ (stereoUp (k := k)) 0 :=
    contDiff_stereoUp.differentiable (by simp) 0
  have line := (d.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
    (f := fun t : ℝ => t • w) (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w) (by simp)
  have comp : ∀ j, HasDerivAt (fun t : ℝ => stereoUp (t • w) j)
      (fderiv ℝ stereoUp 0 w j) 0 := fun j =>
    (PiLp.proj 2 (fun _ : Fin (k+1) => ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) line
  have sq : HasDerivAt (fun t : ℝ => ‖t • w‖ ^ 2) 0 0 := by
    have e : (fun t : ℝ => ‖t • w‖ ^ 2) = fun t => t ^ 2 * ‖w‖ ^ 2 := funext fun t => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e]
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w‖ ^ 2)
  have den : HasDerivAt (fun t : ℝ => 1 + ‖t • w‖ ^ 2) 0 0 := sq.const_add 1
  have dne : (1 : ℝ) + ‖(0 : ℝ) • w‖ ^ 2 ≠ 0 := by simp
  refine PiLp.ext fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    change _ = Fin.snoc (α := fun _ => ℝ) (fun i => 2 * w i) 0 (Fin.last k)
    rw [Fin.snoc_last]
    refine (comp (Fin.last k)).unique ?_
    have h := (sq.const_sub 1).fun_div den dne
    simp only [stereoUp_last]
    simpa using h
  | cast i =>
    change _ = Fin.snoc (α := fun _ => ℝ) (fun i => 2 * w i) 0 i.castSucc
    rw [Fin.snoc_castSucc]
    refine (comp i.castSucc).unique ?_
    have num : HasDerivAt (fun t : ℝ => 2 * (t • w) i) (2 * w i) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_mul 2
      simpa using h
    have h := num.fun_div den dne
    simp only [stereoUp_castSucc]
    simpa using h

theorem discTwist_zero (hr : 0 < r) (z : FrameSpace k n r) :
    discTwist hr (0 : EuclideanSpace ℝ (Fin k)) z = (((2 : ℝ) • z.1.1, z.1.2), z.2) := by
  rw [discTwist_apply, hasFDerivAt_stereoUp_zero]
  have l : stereoUp (0 : EuclideanSpace ℝ (Fin k)) (Fin.last k) = 1 := by
    rw [stereoUp_last]
    simp
  have c : ∀ i : Fin k, stereoUp (0 : EuclideanSpace ℝ (Fin k)) i.castSucc = 0 := fun i => by
    rw [stereoUp_castSucc]
    simp
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (funext fun j => ?_)
  · change Fin.snoc (α := fun _ => ℝ) (fun i => 2 * lpBlock k z.1.1 i) 0 i.castSucc +
      z.2 ⟨0, hr⟩ * stereoUp (0 : EuclideanSpace ℝ (Fin k)) i.castSucc = 2 * z.1.1 i
    rw [Fin.snoc_castSucc, c, mul_zero, add_zero]
    rfl
  · change update z.2 ⟨0, hr⟩ (Fin.snoc (α := fun _ => ℝ) (fun i => 2 * lpBlock k z.1.1 i) 0
      (Fin.last k) + z.2 ⟨0, hr⟩ * stereoUp (0 : EuclideanSpace ℝ (Fin k)) (Fin.last k)) j = z.2 j
    rw [Fin.snoc_last, l, mul_one, zero_add, update_eq_self]

def twistPath (hr : 0 < r) (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    FrameSpace k n r →L[ℝ] FrameSpace k n r :=
  if τ ≤ 1 / 2 then
    (1 - 2 * τ) • ContinuousLinearMap.id ℝ _ + (2 * τ) • discTwist hr 0
  else discTwist hr ((2 * τ - 1) • v)

theorem twistPath_zero (hr : 0 < r) (v : EuclideanSpace ℝ (Fin k)) :
    twistPath (n := n) hr 0 v = ContinuousLinearMap.id ℝ _ := by
  unfold twistPath
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp

theorem twistPath_one (hr : 0 < r) (v : EuclideanSpace ℝ (Fin k)) :
    twistPath (n := n) hr 1 v = discTwist hr v := by
  unfold twistPath
  rw [ite_eq_right (by norm_num : ¬(1 : ℝ) ≤ 1 / 2)]
  norm_num

theorem twistPath_injective (hr : 0 < r) {τ : ℝ} (h0 : 0 ≤ τ) (v : EuclideanSpace ℝ (Fin k)) :
    Injective (twistPath (n := n) hr τ v) := by
  unfold twistPath
  split_ifs with h
  swap
  · exact discTwist_injective hr _
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  change (1 - 2 * τ) • z + (2 * τ) • discTwist hr 0 z = 0 at hz
  rw [discTwist_zero] at hz
  obtain ⟨h1, h2⟩ := Prod.mk.inj hz
  obtain ⟨h3, h4⟩ := Prod.mk.inj h1
  have p : (0 : ℝ) < 1 + 2 * τ := by linarith
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun i => ?_)
  · have e := congrFun h3 i
    change (1 - 2 * τ) * z.1.1 i + 2 * τ * (2 * z.1.1 i) = 0 at e
    have : (1 + 2 * τ) * z.1.1 i = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left p.ne'
  · have e := congrFun h4 i
    change (1 - 2 * τ) * z.1.2 i + 2 * τ * z.1.2 i = 0 at e
    change z.1.2 i = 0
    linear_combination e
  · have e := congrFun h2 i
    change (1 - 2 * τ) * z.2 i + 2 * τ * z.2 i = 0 at e
    change z.2 i = 0
    linear_combination e

theorem continuous_twistPath (hr : 0 < r) (z : FrameSpace k n r) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin k) => twistPath hr p.1 p.2 z := by
  have e : (fun p : ℝ × EuclideanSpace ℝ (Fin k) => twistPath hr p.1 p.2 z) = fun p =>
      if p.1 ≤ 1 / 2 then (1 - 2 * p.1) • z + (2 * p.1) • discTwist hr 0 z
      else discTwist hr ((2 * p.1 - 1) • p.2) z := by
    funext p
    unfold twistPath
    split_ifs <;> rfl
  rw [e]
  refine continuous_if_le continuous_fst continuous_const ?_ ?_ fun p hp => ?_
  · exact (((continuous_const.sub (continuous_const.mul continuous_fst)).smul
      continuous_const).add ((continuous_const.mul continuous_fst).smul
        continuous_const)).continuousOn
  · exact ((continuous_discTwist hr z).comp (((continuous_const.mul continuous_fst).sub
      continuous_const).smul continuous_snd)).continuousOn
  · rw [hp]
    norm_num

end Novikov.WallSurgery.Tori
