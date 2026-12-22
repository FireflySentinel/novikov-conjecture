module

public import Novikov.WallSurgery.Tori.CobordismGlueAtlas
public import Novikov.WallSurgery.Tori.Normal.Hemisphere

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Odd (lastReflection lastReflection_apply)

variable {k : ℕ}

def embCoords : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.lastCases 0 fun i => PiLp.proj 2 (fun _ : Fin k => ℝ) i))

theorem embCoords_castSucc (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    embCoords v i.castSucc = v i := by
  change (Fin.lastCases (motive := fun _ => EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) 0
    (fun i => PiLp.proj 2 (fun _ : Fin k => ℝ) i) i.castSucc) v = v i
  rw [Fin.lastCases_castSucc]
  rfl

theorem embCoords_last (v : EuclideanSpace ℝ (Fin k)) : embCoords v (Fin.last k) = 0 := by
  change (Fin.lastCases (motive := fun _ => EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) 0
    (fun i => PiLp.proj 2 (fun _ : Fin k => ℝ) i) (Fin.last k)) v = 0
  rw [Fin.lastCases_last]
  rfl

def lastAxis (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) := EuclideanSpace.single (Fin.last k) 1

def lastCoordCLM (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin (k + 1) => ℝ) (Fin.last k)

theorem initCoords_embCoords (v : EuclideanSpace ℝ (Fin k)) : initCoords (embCoords v) = v :=
  PiLp.ext fun i => embCoords_castSucc v i

theorem initCoords_lastAxis : initCoords (lastAxis k) = 0 :=
  PiLp.ext fun i => by
    rw [initCoords_apply, PiLp.zero_apply, lastAxis, PiLp.single_apply,
      ite_eq_right (Fin.castSucc_ne_last i)]

theorem lastAxis_last : lastAxis k (Fin.last k) = 1 := by
  rw [lastAxis, PiLp.single_apply, ite_eq_left rfl]

theorem embCoords_add_lastAxis (ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    embCoords (initCoords ξ) + ξ (Fin.last k) • lastAxis k = ξ := by
  refine eq_of_initCoords_eq ?_ ?_
  · rw [map_add, map_smul, initCoords_embCoords, initCoords_lastAxis, smul_zero, add_zero]
  · rw [PiLp.add_apply, PiLp.smul_apply, embCoords_last, lastAxis_last, zero_add, smul_eq_mul,
      mul_one]

theorem inner_eq_init_add_last (a b : EuclideanSpace ℝ (Fin (k + 1))) :
    inner ℝ a b = inner ℝ (initCoords a) (initCoords b) + a (Fin.last k) * b (Fin.last k) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  refine congrArg₂ (· + ·) rfl ?_
  exact (RCLike.inner_apply' _ _).trans (by rw [conj_trivial])

def rotHeight (w : EuclideanSpace ℝ (Fin (k + 1))) : ℝ := √(1 - ‖initCoords w‖ ^ 2)

def rotE (w : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  let p : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ := (innerSL ℝ (initCoords w)).comp initCoords
  embCoords.comp (initCoords -
      ((1 + rotHeight w)⁻¹ • p + lastCoordCLM k).smulRight (initCoords w)) +
    (p + rotHeight w • lastCoordCLM k).smulRight (lastAxis k)

theorem initCoords_rotE (w ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    initCoords (rotE w ξ) = initCoords ξ -
      ((1 + rotHeight w)⁻¹ * inner ℝ (initCoords w) (initCoords ξ) + ξ (Fin.last k)) •
        initCoords w := by
  change initCoords (embCoords (initCoords ξ -
      ((1 + rotHeight w)⁻¹ * inner ℝ (initCoords w) (initCoords ξ) + ξ (Fin.last k)) •
        initCoords w) + (inner ℝ (initCoords w) (initCoords ξ) + rotHeight w * ξ (Fin.last k)) •
          lastAxis k) = _
  rw [map_add, map_smul, initCoords_embCoords, initCoords_lastAxis, smul_zero, add_zero]

theorem rotE_last (w ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    rotE w ξ (Fin.last k) =
      inner ℝ (initCoords w) (initCoords ξ) + rotHeight w * ξ (Fin.last k) := by
  change (embCoords (initCoords ξ -
      ((1 + rotHeight w)⁻¹ * inner ℝ (initCoords w) (initCoords ξ) + ξ (Fin.last k)) •
        initCoords w) + (inner ℝ (initCoords w) (initCoords ξ) + rotHeight w * ξ (Fin.last k)) •
          lastAxis k) (Fin.last k) = _
  rw [PiLp.add_apply, PiLp.smul_apply, embCoords_last, lastAxis_last, zero_add, smul_eq_mul,
    mul_one]

theorem norm_rotE {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖initCoords w‖ ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin (k + 1))) : ‖rotE w ξ‖ = ‖ξ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hc : rotHeight w ^ 2 = 1 - ‖initCoords w‖ ^ 2 := by
    rw [rotHeight, sq_sqrt]
    have := pow_le_one₀ (n := 2) (norm_nonneg (initCoords w)) hw
    linarith
  have hc0 : 0 ≤ rotHeight w := sqrt_nonneg _
  rw [norm_sq_eq_init_add_last, norm_sq_eq_init_add_last ξ, initCoords_rotE, rotE_last,
    norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    real_inner_comm (initCoords w)]
  set p := inner ℝ (initCoords w) (initCoords ξ)
  set c := rotHeight w
  have hx : ‖initCoords w‖ ^ 2 = 1 - c ^ 2 := by linarith
  have h1 : 1 + c ≠ 0 := (show 0 < 1 + c by linarith).ne'
  rw [hx]
  field_simp
  ring

theorem injective_rotE {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖initCoords w‖ ≤ 1) :
    Injective (rotE w) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => norm_eq_zero.1 ?_
  rw [← norm_rotE hw, h, norm_zero]

theorem rotE_zero : rotE (0 : EuclideanSpace ℝ (Fin (k + 1))) = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun ξ => eq_of_initCoords_eq ?_ ?_
  · rw [initCoords_rotE, map_zero, smul_zero, sub_zero]
    rfl
  · rw [rotE_last, map_zero, inner_zero_left, zero_add, rotHeight, map_zero, norm_zero,
      zero_pow two_ne_zero, sub_zero, sqrt_one, one_mul]
    rfl

theorem continuousOn_rotE : ContinuousOn (rotE (k := k)) univ := by
  have hh : Continuous (rotHeight (k := k)) :=
    continuous_sqrt.comp (continuous_const.sub (initCoords.continuous.norm.pow 2))
  have hi : Continuous fun w : EuclideanSpace ℝ (Fin (k + 1)) => (1 + rotHeight w)⁻¹ :=
    (continuous_const.add hh).inv₀ fun w => by
      have : 0 ≤ rotHeight w := sqrt_nonneg _
      exact (show 0 < 1 + rotHeight w by linarith).ne'
  refine (continuous_clm_apply.2 fun ξ => ?_).continuousOn
  change Continuous fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
    embCoords (initCoords ξ -
      ((1 + rotHeight w)⁻¹ * inner ℝ (initCoords w) (initCoords ξ) + ξ (Fin.last k)) •
        initCoords w) + (inner ℝ (initCoords w) (initCoords ξ) + rotHeight w * ξ (Fin.last k)) •
          lastAxis k
  have hp : Continuous fun w : EuclideanSpace ℝ (Fin (k + 1)) =>
      inner ℝ (initCoords w) (initCoords ξ) := initCoords.continuous.inner continuous_const
  exact (embCoords.continuous.comp (continuous_const.sub
    (((hi.mul hp).add continuous_const).smul initCoords.continuous))).add
    ((hp.add (hh.mul continuous_const)).smul continuous_const)

theorem det_pos_of_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : ℝ → E →L[ℝ] E} (hc : ContinuousOn f (Icc 0 1))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (f t)) (h1 : 0 < (f 1).det) : 0 < (f 0).det := by
  have hd : ContinuousOn (fun t => (f t).det) (Icc 0 1) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hc
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (f t).det ≠ 0 := fun t ht h => by
    have hu : IsUnit (LinearMap.det (f t : E →ₗ[ℝ] E)) := by
      have hb : Bijective (f t : E →ₗ[ℝ] E) :=
        ⟨hi t ht, LinearMap.injective_iff_surjective.1 (hi t ht)⟩
      exact (LinearEquiv.ofBijective _ hb).isUnit_det'
    exact hu.ne_zero h
  by_contra h0
  have h0' : (f 0).det < 0 :=
    lt_of_le_of_ne (not_lt.1 h0) (hne 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hd ⟨h0'.le, h1.le⟩
  exact hne t ht e

theorem det_rotE_pos {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖initCoords w‖ ≤ 1) :
    0 < (rotE w).det := by
  have h := det_pos_of_path (f := fun t : ℝ => rotE ((1 - t) • w))
    ((continuousOn_rotE.comp (((continuousOn_const.sub continuousOn_id).smul
      continuousOn_const)) (mapsTo_univ _ _)))
    (fun t ht => injective_rotE (by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans hw))
    (by
      rw [sub_self, zero_smul, rotE_zero]
      change 0 < LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] _)
      rw [LinearMap.det_id]
      exact one_pos)
  rwa [sub_zero, one_smul] at h

theorem rotE_self {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ = 1) (hl : 0 ≤ w (Fin.last k)) :
    rotE w w = lastAxis k := by
  have h1 := norm_sq_eq_init_add_last w
  rw [hw, one_pow] at h1
  have hc : rotHeight w = w (Fin.last k) := by
    rw [rotHeight, show 1 - ‖initCoords w‖ ^ 2 = w (Fin.last k) ^ 2 by linarith, sqrt_sq hl]
  refine eq_of_initCoords_eq ?_ ?_
  · rw [initCoords_rotE, initCoords_lastAxis, real_inner_self_eq_norm_sq, hc]
    have h2 : 1 + w (Fin.last k) ≠ 0 := (show 0 < 1 + w (Fin.last k) by linarith).ne'
    have e : (1 + w (Fin.last k))⁻¹ * ‖initCoords w‖ ^ 2 + w (Fin.last k) = 1 := by
      rw [show ‖initCoords w‖ ^ 2 = (1 - w (Fin.last k)) * (1 + w (Fin.last k)) by
        linear_combination -h1]
      field_simp
      ring
    rw [e, one_smul, sub_self]
  · rw [rotE_last, lastAxis_last, real_inner_self_eq_norm_sq, hc, ← sq]
    linarith

theorem lastReflection_eq_sub (ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    lastReflection k ξ = ξ - (2 * ξ (Fin.last k)) • lastAxis k := by
  refine PiLp.ext fun i => ?_
  rw [lastReflection_apply, PiLp.sub_apply, PiLp.smul_apply, lastAxis, PiLp.single_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [h]
    ring
  · ring

def radialReflect (z ξ : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin (k + 1)) :=
  ξ - (2 * inner ℝ z ξ) • z

theorem lastReflection_rotE {w : EuclideanSpace ℝ (Fin (k + 1))} (hw : ‖w‖ = 1)
    (hl : 0 ≤ w (Fin.last k)) (ξ : EuclideanSpace ℝ (Fin (k + 1))) :
    lastReflection k (rotE w ξ) = rotE w (radialReflect w ξ) := by
  have h1 := norm_sq_eq_init_add_last w
  rw [hw, one_pow] at h1
  have hc : rotHeight w = w (Fin.last k) := by
    rw [rotHeight, show 1 - ‖initCoords w‖ ^ 2 = w (Fin.last k) ^ 2 by linarith, sqrt_sq hl]
  have hlast : rotE w ξ (Fin.last k) = inner ℝ w ξ := by
    rw [rotE_last, hc, inner_eq_init_add_last w ξ]
  rw [lastReflection_eq_sub, hlast, radialReflect, map_sub, map_smul, rotE_self hw hl]

end Novikov.WallSurgery.Tori
