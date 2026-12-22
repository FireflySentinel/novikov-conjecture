module

public import Novikov.LocalReflection
public import Novikov.WallSurgery.Tori.Signature.Fold

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {k n : ℕ}

def sphereReflection (k : ℕ) : SphereModel k ≃ₜ SphereModel k := by
  let R : EuclideanSpace ℝ (Fin (k + 2)) → EuclideanSpace ℝ (Fin (k + 2)) := fun v =>
    WithLp.toLp 2 (update (WithLp.ofLp v) (Fin.last (k + 1)) (-v (Fin.last (k + 1))))
  have hR : ∀ v, ‖R v‖ = ‖v‖ := fun v => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    change ‖update (WithLp.ofLp v) (Fin.last (k + 1)) (-v (Fin.last (k + 1))) i‖ ^ 2 = ‖v i‖ ^ 2
    rcases eq_or_ne i (Fin.last (k + 1)) with rfl | hi
    · rw [update_self, norm_neg]
    · rw [update_of_ne hi]
  have hRR : ∀ v, R (R v) = v := fun v => by
    refine PiLp.ext fun i => ?_
    change update (update (WithLp.ofLp v) (Fin.last (k + 1)) (-v (Fin.last (k + 1))))
      (Fin.last (k + 1)) (-update (WithLp.ofLp v) (Fin.last (k + 1)) (-v (Fin.last (k + 1)))
        (Fin.last (k + 1))) i = v i
    rw [update_self, neg_neg, update_idem, update_eq_self]
  have hRc : Continuous R := (PiLp.continuous_toLp 2 _).comp
    ((PiLp.continuous_ofLp 2 _).update _ (PiLp.continuous_apply 2 _ _).neg)
  have hm : ∀ x : SphereModel k, R x.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 :=
    fun x => mem_sphere_zero_iff_norm.2 ((hR _).trans (mem_sphere_zero_iff_norm.1 x.2))
  exact
    { toFun := fun x => ⟨R x.1, hm x⟩
      invFun := fun x => ⟨R x.1, hm x⟩
      left_inv := fun x => Subtype.ext (hRR x.1)
      right_inv := fun x => Subtype.ext (hRR x.1)
      continuous_toFun := (hRc.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hRc.comp continuous_subtype_val).subtype_mk _ }

def sphereTorusReflection (k n : ℕ) : SphereModel k × Torus n ≃ₜ SphereModel k × Torus n :=
  (sphereReflection k).prodCongr (Homeomorph.refl (Torus n))

def inverseStereo {m : ℕ} (u : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons ((1 - ∑ i, u i ^ 2) / (1 + ∑ i, u i ^ 2)) fun i => 2 * u i / (1 + ∑ i, u i ^ 2)

theorem one_add_sum_sq_pos {m : ℕ} (u : Fin m → ℝ) : 0 < 1 + ∑ i, u i ^ 2 :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_inverseStereo {m : ℕ} (u : Fin m → ℝ) : ‖WithLp.toLp 2 (inverseStereo u)‖ = 1 := by
  have h := one_add_sum_sq_pos u
  have e : ‖WithLp.toLp 2 (inverseStereo u)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i, inverseStereo u i ^ 2 = 1
    have hs : ∑ i, (2 * u i / (1 + ∑ i, u i ^ 2)) ^ 2 =
        4 * (∑ i, u i ^ 2) / (1 + ∑ i, u i ^ 2) ^ 2 := by
      simp only [div_pow, mul_pow]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      norm_num
    rw [Fin.sum_univ_succ]
    simp only [inverseStereo, Fin.cons_zero, Fin.cons_succ]
    rw [hs, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ h.ne')]
    ring
  exact (sq_eq_one_iff.1 e).resolve_right fun c => by
    have := norm_nonneg (WithLp.toLp 2 (inverseStereo u))
    linarith

theorem continuous_inverseStereo {m : ℕ} : Continuous (inverseStereo (m := m)) := by
  have hs : Continuous fun u : Fin m → ℝ => ∑ i, u i ^ 2 :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hd : Continuous fun u : Fin m → ℝ => 1 + ∑ i, u i ^ 2 := continuous_const.add hs
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero => exact (continuous_const.sub hs).div hd fun u => (one_add_sum_sq_pos u).ne'
  | succ i =>
    exact (continuous_const.mul (continuous_apply i)).div hd fun u => (one_add_sum_sq_pos u).ne'

theorem injective_inverseStereo {m : ℕ} : Function.Injective (inverseStereo (m := m)) := by
  intro u v h
  have recover : ∀ w : Fin m → ℝ, ∀ i,
      w i = inverseStereo w i.succ / (1 + inverseStereo w 0) := fun w i => by
    have hw := (one_add_sum_sq_pos w).ne'
    have h0 : 1 + inverseStereo w 0 = 2 / (1 + ∑ i, w i ^ 2) := by
      change 1 + (1 - ∑ i, w i ^ 2) / (1 + ∑ i, w i ^ 2) = _
      rw [eq_div_iff hw, add_mul, div_mul_cancel₀ _ hw]
      ring
    rw [h0]
    change w i = 2 * w i / (1 + ∑ i, w i ^ 2) / (2 / (1 + ∑ i, w i ^ 2))
    rw [div_div_div_cancel_right₀ hw, mul_div_cancel_left₀ _ two_ne_zero]
  funext i
  rw [recover u i, recover v i, h]

def intervalShrink (t : ℝ) : ℝ := t / (2 * (1 + |t|))

theorem continuous_intervalShrink : Continuous intervalShrink :=
  continuous_id.div (continuous_const.mul (continuous_const.add continuous_abs)) fun t => by
    have := abs_nonneg t
    positivity

theorem intervalShrink_mem (t : ℝ) : intervalShrink t ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
  have h : (0 : ℝ) < 2 * (1 + |t|) := by
    have := abs_nonneg t
    positivity
  have h₁ := le_abs_self t
  have h₂ := neg_abs_le t
  unfold intervalShrink
  constructor
  · rw [le_div_iff₀ h]
    linarith
  · rw [div_lt_iff₀ h]
    linarith

theorem injective_intervalShrink : Function.Injective intervalShrink := by
  have recover : ∀ t : ℝ, t = 2 * intervalShrink t / (1 - 2 * |intervalShrink t|) := fun t => by
    have h : (0 : ℝ) < 1 + |t| := by
      have := abs_nonneg t
      positivity
    have ha : |intervalShrink t| = |t| / (2 * (1 + |t|)) := by
      rw [intervalShrink, abs_div, abs_of_pos (mul_pos two_pos h)]
    have e₁ : 2 * intervalShrink t = t / (1 + |t|) := by
      rw [intervalShrink]
      field_simp
    have e₂ : 1 - 2 * |intervalShrink t| = 1 / (1 + |t|) := by
      rw [ha]
      field_simp
      ring
    rw [e₁, e₂, div_div_div_cancel_right₀ h.ne', div_one]
  intro a b h
  rw [recover a, recover b, h]

def sphereTorusChart (k n : ℕ) (v : Fin (k + n + 1) → ℝ) : SphereModel k × Torus n :=
  (⟨WithLp.toLp 2 (inverseStereo fun i : Fin (k + 1) => v ⟨n + i, by omega⟩),
      mem_sphere_zero_iff_norm.2 (norm_inverseStereo _)⟩,
    fun i : Fin n => (intervalShrink (v ⟨i, by omega⟩) : AddCircle (1 : ℝ)))

theorem continuous_sphereTorusChart (k n : ℕ) : Continuous (sphereTorusChart k n) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_pi fun i => ?_)
  · exact (PiLp.continuous_toLp 2 _).comp
      (continuous_inverseStereo.comp (continuous_pi fun i => continuous_apply _))
  · exact (AddCircle.continuous_mk' 1).comp
      (continuous_intervalShrink.comp (continuous_apply _))

theorem injective_sphereTorusChart (k n : ℕ) : Function.Injective (sphereTorusChart k n) := by
  intro v w h
  have hs : (fun i : Fin (k + 1) => v ⟨n + i, by omega⟩) =
      fun i : Fin (k + 1) => w ⟨n + i, by omega⟩ :=
    injective_inverseStereo (WithLp.toLp_injective 2
      (congrArg (fun p : SphereModel k × Torus n => p.1.1) h))
  have ht : ∀ i : Fin n, v ⟨i, by omega⟩ = w ⟨i, by omega⟩ := fun i =>
    injective_intervalShrink ((AddCircle.coe_eq_coe_iff_of_mem_Ico (intervalShrink_mem _)
      (intervalShrink_mem _)).1 (congrFun (congrArg Prod.snd h) i))
  funext j
  by_cases hj : (j : ℕ) < n
  · exact ht ⟨j, hj⟩
  · have h' := congrFun hs ⟨j - n, by omega⟩
    have e : (⟨n + (j - n), by omega⟩ : Fin (k + n + 1)) = j :=
      Fin.ext (Nat.add_sub_cancel' (not_lt.1 hj))
    simpa only [e] using h'

theorem reflectionEquiv_apply (d : ℕ) (v : Fin (d + 1) → ℝ) :
    reflectionEquiv d v = update v (Fin.last d) (-v (Fin.last d)) := by
  induction d with
  | zero =>
    funext i
    rw [show i = Fin.last 0 from Fin.ext (by simp), update_self]
    rfl
  | succ d ih =>
    have h : reflectionEquiv (d + 1) v = Fin.cons (v 0) (reflectionEquiv d (Fin.tail v)) := rfl
    rw [h, ih]
    funext i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, update_of_ne (Fin.last_pos).ne]
    | succ i =>
      rw [Fin.cons_succ]
      rcases eq_or_ne i (Fin.last d) with rfl | hi
      · rw [update_self, Fin.succ_last, update_self, Fin.tail, Fin.succ_last]
      · have hi' : i.succ ≠ Fin.last (d + 1) := by
          rw [← Fin.succ_last]
          exact fun c => hi (Fin.succ_injective _ c)
        rw [update_of_ne hi, update_of_ne hi']
        rfl

theorem sphereTorusChart_reflection (v : Fin (k + n + 1) → ℝ) :
    sphereTorusChart k n (reflectionEquiv (k + n) v) =
      sphereTorusReflection k n (sphereTorusChart k n v) := by
  rw [reflectionEquiv_apply]
  set w := update v (Fin.last (k + n)) (-v (Fin.last (k + n))) with hw
  have hlast : ∀ i : Fin (k + 1), (⟨n + i, by omega⟩ : Fin (k + n + 1)) = Fin.last (k + n) ↔
      i = Fin.last k := fun i => by
    simp only [Fin.ext_iff, Fin.val_last]
    omega
  have hs : (fun i : Fin (k + 1) => w ⟨n + i, by omega⟩) =
      update (fun i : Fin (k + 1) => v ⟨n + i, by omega⟩) (Fin.last k)
        (-v ⟨n + k, by omega⟩) := by
    funext i
    rcases eq_or_ne i (Fin.last k) with rfl | hi
    · rw [update_self, hw, (hlast _).2 rfl, update_self]
      exact congrArg (fun j => -v j) (Fin.ext (by simp [Nat.add_comm]))
    · rw [update_of_ne hi, hw, update_of_ne (mt (hlast i).1 hi)]
  have hsq : ∑ i, (update (fun i : Fin (k + 1) => v ⟨n + i, by omega⟩) (Fin.last k)
      (-v ⟨n + k, by omega⟩)) i ^ 2 = ∑ i : Fin (k + 1), v ⟨n + i, by omega⟩ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne i (Fin.last k) with rfl | hi
    · rw [update_self, neg_sq]
      rfl
    · rw [update_of_ne hi]
  refine Prod.ext (Subtype.ext (PiLp.ext fun j => ?_)) (funext fun i => ?_)
  · change inverseStereo (fun i : Fin (k + 1) => w ⟨n + i, by omega⟩) j =
      update (inverseStereo fun i : Fin (k + 1) => v ⟨n + i, by omega⟩) (Fin.last (k + 1))
        (-inverseStereo (fun i : Fin (k + 1) => v ⟨n + i, by omega⟩) (Fin.last (k + 1))) j
    rw [hs]
    induction j using Fin.cases with
    | zero =>
      rw [update_of_ne (Fin.last_pos).ne]
      simp only [inverseStereo, Fin.cons_zero, hsq]
    | succ j =>
      rcases eq_or_ne j (Fin.last k) with rfl | hj
      · rw [Fin.succ_last, update_self, ← Fin.succ_last]
        simp only [inverseStereo, Fin.cons_succ, hsq, update_self]
        have e : v ⟨n + (Fin.last k : ℕ), by omega⟩ = v ⟨n + k, by omega⟩ := rfl
        rw [e, mul_neg, neg_div]
      · have hj' : j.succ ≠ Fin.last (k + 1) := by
          rw [← Fin.succ_last]
          exact fun c => hj (Fin.succ_injective _ c)
        rw [update_of_ne hj']
        simp only [inverseStereo, Fin.cons_succ, hsq, update_of_ne hj]
  · change ((intervalShrink (w ⟨i, by omega⟩) : ℝ) : AddCircle (1 : ℝ)) =
      (intervalShrink (v ⟨i, by omega⟩) : AddCircle (1 : ℝ))
    rw [hw, update_of_ne]
    intro c
    have := congrArg Fin.val c
    rw [Fin.val_last] at this
    change (i : ℕ) = k + n at this
    omega

end Novikov.WallSurgery.Tori
