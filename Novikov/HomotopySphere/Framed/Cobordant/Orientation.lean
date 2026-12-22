module

public import Novikov.TransverseFilling
public import Novikov.HomotopySphere.Framed.Cobordant.Tube

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval
open OAI.Topology.SingularHomology

namespace Novikov.HomotopySphere.Framed

section Determinant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n k : ℕ}

def frameDet (J : V →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) (D : (Fin (n + 1) → ℝ) →L[ℝ] V)
    (b : (Fin k → ℝ) →L[ℝ] V) : ℝ :=
  LinearMap.det (J.comp (D.coprod b)).toLinearMap

theorem frameDet_comp (J : V →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ))
    (D : (Fin (n + 1) → ℝ) →L[ℝ] V) (b : (Fin k → ℝ) →L[ℝ] V)
    (T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :
    frameDet J (D.comp T) b = frameDet J D b * T.det := by
  have h : (J.comp ((D.comp T).coprod b)).toLinearMap =
      (J.comp (D.coprod b)).toLinearMap ∘ₗ T.toLinearMap.prodMap LinearMap.id := by
    refine LinearMap.ext fun p => ?_
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
      LinearMap.id_coe, id_eq]
  unfold frameDet
  rw [h, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

theorem continuousOn_frameDet {X : Type*} [TopologicalSpace X]
    (J : V →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) {D : X → (Fin (n + 1) → ℝ) →L[ℝ] V}
    {b : X → (Fin k → ℝ) →L[ℝ] V} {s : Set X} (hD : ContinuousOn D s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x => frameDet J (D x) (b x)) s := by
  have e : ∀ x, (D x).coprod (b x) =
      (D x).comp (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin k → ℝ)) +
        (b x).comp (ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (Fin k → ℝ)) := fun x => by
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [ContinuousLinearMap.coprod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have h1 : ContinuousOn (fun x => (D x).comp
      (ContinuousLinearMap.fst ℝ (Fin (n + 1) → ℝ) (Fin k → ℝ))) s :=
    hD.clm_comp continuousOn_const
  have h2 : ContinuousOn (fun x => (b x).comp
      (ContinuousLinearMap.snd ℝ (Fin (n + 1) → ℝ) (Fin k → ℝ))) s :=
    hb.clm_comp continuousOn_const
  have h : ContinuousOn (fun x => J.comp ((D x).coprod (b x))) s := by
    simp only [e]
    exact continuousOn_const.clm_comp (h1.add h2)
  exact (ContinuousLinearMap.continuous_det (𝕜 := ℝ)
    (E := (Fin (n + 1) → ℝ) × (Fin k → ℝ))).comp_continuousOn h

theorem frameDet_ne_zero (J : V ≃L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ))
    {D : (Fin (n + 1) → ℝ) →L[ℝ] V} {b : (Fin k → ℝ) →L[ℝ] V}
    (h : ∀ y a, D y + b a = 0 → y = 0 ∧ a = 0) :
    frameDet (J : V →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) D b ≠ 0 := by
  have hinj : Injective
      ((J : V →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)).comp (D.coprod b)).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h0 : D p.1 + b p.2 = 0 := J.injective (hp.trans (map_zero J).symm)
    obtain ⟨h1, h2⟩ := h p.1 p.2 h0
    exact Prod.ext h1 h2
  exact (LinearMap.isUnit_det _ ((Module.End.isUnit_iff _).2
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩)).ne_zero

theorem injective_of_frameDet_ne_zero (J : V →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ))
    {D : (Fin (n + 1) → ℝ) →L[ℝ] V} {b : (Fin k → ℝ) →L[ℝ] V} (h : frameDet J D b ≠ 0) :
    Injective D := by
  have hu := (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 h))
  refine (injective_iff_map_eq_zero D).2 fun y hy => ?_
  have h0 : (J.comp (D.coprod b)).toLinearMap (y, 0) = (J.comp (D.coprod b)).toLinearMap 0 := by
    rw [map_zero]
    change J (D y + b 0) = 0
    rw [hy, map_zero, add_zero, map_zero]
  exact congrArg Prod.fst (hu.1 h0)

theorem pos_mul_of_continuous_of_ne_zero {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) {c : ℝ} (hc : 0 < c * f x) : 0 < c * f y := by
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hc.ne'
  rcases lt_or_gt_of_ne (mul_ne_zero hc0 (h0 y hy)) with h | h
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hy hx (continuousOn_const.mul hf)
      (show (0 : ℝ) ∈ Icc (c * f y) (c * f x) from ⟨h.le, hc.le⟩)
    exact absurd hz0 (mul_ne_zero hc0 (h0 z hz))
  · exact h

end Determinant

section Box

variable {p : ℕ}

def cubeBox (p : ℕ) (c : Fin p → ℝ) (ρ : ℝ) (u : Fin p → ℝ) : Fin p → ℝ :=
  c + (2 * ρ) • (cubeCoords p u - fun _ => 1 / 2)

theorem contDiff_cubeBox (c : Fin p → ℝ) (ρ : ℝ) : ContDiff ℝ ∞ (cubeBox p c ρ) :=
  contDiff_const.add (((contDiff_cubeCoords p).sub contDiff_const).const_smul (2 * ρ))

theorem isOpenEmbedding_cubeBox (c : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpenEmbedding (cubeBox p c ρ) := by
  have h2 : (2 * ρ) ≠ 0 := by positivity
  exact ((Homeomorph.addLeft c).isOpenEmbedding.comp
    (Homeomorph.smulOfNeZero (2 * ρ) h2).isOpenEmbedding).comp
    ((Homeomorph.subRight (fun _ : Fin p => (1 / 2 : ℝ))).isOpenEmbedding.comp
      (isOpenEmbedding_cubeCoords p))

theorem cubeBox_zero (c : Fin p → ℝ) (ρ : ℝ) : cubeBox p c ρ 0 = c := by
  have h : cubeCoords p 0 = fun _ => 1 / 2 := by
    funext i
    simp [cubeCoords, Real.sigmoid_zero]
  rw [cubeBox, h, sub_self, smul_zero, add_zero]

theorem abs_cubeBox_sub_lt (c : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u : Fin p → ℝ) (i : Fin p) :
    |cubeBox p c ρ u i - c i| < ρ := by
  have h1 := Real.sigmoid_pos (u i)
  have h2 := Real.sigmoid_lt_one (u i)
  have e : cubeBox p c ρ u i - c i = 2 * ρ * (Real.sigmoid (u i) - 1 / 2) := by
    change c i + 2 * ρ * (Real.sigmoid (u i) - 1 / 2) - c i = _
    ring
  rw [e, abs_lt]
  constructor <;> nlinarith

theorem cubeBox_mem_ball (c : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (u : Fin p → ℝ) :
    cubeBox p c ρ u ∈ ball c ρ :=
  mem_ball.2 ((dist_pi_lt_iff hρ).2 fun i => abs_cubeBox_sub_lt c hρ u i)

def cubeBoxDeriv (ρ : ℝ) (u : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
  (2 * ρ) • cubeCoordsDeriv p u

theorem hasFDerivAt_cubeBox (c : Fin p → ℝ) (ρ : ℝ) (u : Fin p → ℝ) :
    HasFDerivAt (cubeBox p c ρ) (cubeBoxDeriv ρ u) u :=
  (((hasFDerivAt_cubeCoords p u).sub_const _).const_smul (2 * ρ)).const_add c

theorem det_cubeBoxDeriv_pos {ρ : ℝ} (hρ : 0 < ρ) (u : Fin p → ℝ) :
    0 < (cubeBoxDeriv ρ u).det := by
  have e : (cubeBoxDeriv ρ u).det = (2 * ρ) ^ finrank ℝ (Fin p → ℝ) * (cubeCoordsDeriv p u).det :=
    LinearMap.det_smul (2 * ρ) (cubeCoordsDeriv p u).toLinearMap
  rw [e]
  exact mul_pos (pow_pos (by positivity) _) (det_cubeCoordsDeriv_pos p u)

theorem cubeBox_zero_segment_ne (u : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (hu : u ≠ 0)
    (t : unitInterval) : (1 - (t : ℝ)) • u + (t : ℝ) • cubeBox p 0 ρ u ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrFun h i
  have h2 : cubeBox p 0 ρ u i = 2 * ρ * (Real.sigmoid (u i) - 1 / 2) := by
    change (0 : ℝ) + 2 * ρ * (Real.sigmoid (u i) - 1 / 2) = _
    ring
  have h3 : (1 - (t : ℝ)) * u i + (t : ℝ) * cubeBox p 0 ρ u i = 0 := h1
  rw [h2] at h3
  have h0 : Real.sigmoid 0 = 1 / 2 := by
    rw [Real.sigmoid_zero]
    norm_num
  have ht0 := t.2.1
  have ht1 := t.2.2
  rcases lt_or_gt_of_ne hi with hn | hp
  · have hn' : u i < 0 := hn
    have h4 := Real.sigmoid_lt hn'
    rw [h0] at h4
    have h5 : 2 * ρ * (Real.sigmoid (u i) - 1 / 2) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    rcases ht0.eq_or_lt with e | e
    · rw [← e] at h3
      simp at h3
      exact hi h3
    · have h6 := mul_neg_of_pos_of_neg e h5
      have h7 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht1) hn'.le
      linarith
  · have hp' : 0 < u i := hp
    have h4 := Real.sigmoid_lt hp'
    rw [h0] at h4
    have h5 : 0 < 2 * ρ * (Real.sigmoid (u i) - 1 / 2) := mul_pos (by positivity) (by linarith)
    rcases ht0.eq_or_lt with e | e
    · rw [← e] at h3
      simp at h3
      exact hi h3
    · have h6 := mul_pos e h5
      have h7 := mul_nonneg (sub_nonneg.2 ht1) hp'.le
      linarith

end Box

section Interior

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {n k : ℕ}
  {Z : Type} [TopologicalSpace Z] {A : Set Z} (J : P →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ))
  (F : Z → P) (B : Z → (Fin k → ℝ) →L[ℝ] P)

structure IsParam (π : (Fin (n + 1) → ℝ) → ↥(Aᶜ)) : Prop where
  isOpenEmbedding : IsOpenEmbedding π
  contDiff : ContDiff ℝ 1 fun y => F (π y).1
  ne_zero : ∀ y, frameDet J (fderiv ℝ (fun y => F (π y).1) y) (B (π y).1) ≠ 0

variable {J F B}

theorem IsParam.transition {π π' : (Fin (n + 1) → ℝ) → ↥(Aᶜ)} (h : IsParam J F B π)
    (h' : IsParam J F B π') {y y' : Fin (n + 1) → ℝ} (hy : π' y' = π y) :
    ∃ (τ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) (T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)),
      τ y = y' ∧ HasFDerivAt τ T y ∧ (∀ᶠ z in 𝓝 y, π' (τ z) = π z) ∧
      fderiv ℝ (fun y => F (π y).1) y = (fderiv ℝ (fun y => F (π' y).1) y').comp T := by
  set e' := h'.isOpenEmbedding.toOpenPartialHomeomorph π' with he'
  set τ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z => e'.symm (π z) with hτ
  have hτy : τ y = y' := by
    simp only [hτ, ← hy]
    exact h'.isOpenEmbedding.toOpenPartialHomeomorph_left_inv π'
  have hrange : ∀ᶠ z in 𝓝 y, π z ∈ range π' :=
    h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
      (h'.isOpenEmbedding.isOpen_range.mem_nhds ⟨y', hy⟩)
  have hcomm : ∀ᶠ z in 𝓝 y, π' (τ z) = π z := hrange.mono fun z hz =>
    h'.isOpenEmbedding.toOpenPartialHomeomorph_right_inv π' hz
  have hτc : ContinuousAt τ y := by
    refine ContinuousAt.comp (g := e'.symm) (f := π) (e'.continuousAt_symm ?_)
      h.isOpenEmbedding.continuous.continuousAt
    rw [he', IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨y', hy⟩
  set D' := fderiv ℝ (fun y => F (π' y).1) y' with hD'
  have hinj : Injective D' := injective_of_frameDet_ne_zero J (h'.ne_zero y')
  obtain ⟨Λ, hΛ⟩ := D'.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  set Λc : P →L[ℝ] (Fin (n + 1) → ℝ) := Λ.toContinuousLinearMap with hΛcdef
  have hΛc : Λc.comp D' = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun y => LinearMap.congr_fun hΛ y
  have hks : HasStrictFDerivAt (fun z => Λc (F (π' z).1))
      ((ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ) :
        (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ)) :
          (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) y' := by
    have h1 := (Λc.hasStrictFDerivAt (x := F (π' y').1)).comp y'
      (h'.contDiff.contDiffAt.hasStrictFDerivAt one_ne_zero)
    rw [← hD', hΛc] at h1
    exact h1
  set hh := hks.localInverse _ _ y' with hhh
  have hdF : HasFDerivAt (fun z => F (π z).1) (fderiv ℝ (fun y => F (π y).1) y) y :=
    (h.contDiff.differentiable one_ne_zero y).hasFDerivAt
  have hτh : τ =ᶠ[𝓝 y] fun z => hh (Λc (F (π z).1)) := by
    have h2 : ∀ᶠ w in 𝓝 y', hh (Λc (F (π' w).1)) = w := hks.eventually_left_inverse
    rw [← hτy] at h2
    filter_upwards [hτc.eventually h2, hcomm] with z h3 h4
    rw [h4] at h3
    exact h3.symm
  have hky : Λc (F (π y).1) = Λc (F (π' y').1) := by rw [hy]
  have hhd : HasFDerivAt hh (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)) (Λc (F (π y).1)) := by
    rw [hky]
    exact hks.to_localInverse.hasFDerivAt
  have hτd : HasFDerivAt τ (Λc.comp (fderiv ℝ (fun y => F (π y).1) y)) y := by
    have h3 := hhd.comp y (Λc.hasFDerivAt.comp y hdF)
    rw [ContinuousLinearMap.id_comp] at h3
    exact h3.congr_of_eventuallyEq hτh
  refine ⟨τ, _, hτy, hτd, hcomm, ?_⟩
  have h4 : (fun z => F (π z).1) =ᶠ[𝓝 y] (fun w => F (π' w).1) ∘ τ :=
    hcomm.mono fun z hz => by rw [comp_apply, hz]
  have h5 : HasFDerivAt (fun w => F (π' w).1) D' (τ y) := by
    rw [hτy]
    exact (h'.contDiff.differentiable one_ne_zero y').hasFDerivAt
  exact hdF.unique ((h5.comp y hτd).congr_of_eventuallyEq h4)

omit [FiniteDimensional ℝ P] in
theorem IsParam.continuous_frameDet {π : (Fin (n + 1) → ℝ) → ↥(Aᶜ)} (h : IsParam J F B π)
    (hB : Continuous B) :
    Continuous fun y => frameDet J (fderiv ℝ (fun y => F (π y).1) y) (B (π y).1) := by
  refine continuousOn_univ.1 (continuousOn_frameDet J ?_ ?_)
  · exact (h.contDiff.continuous_fderiv one_ne_zero).continuousOn
  · exact (hB.comp (continuous_subtype_val.comp h.isOpenEmbedding.continuous)).continuousOn

omit [FiniteDimensional ℝ P] in
theorem IsParam.sign {π : (Fin (n + 1) → ℝ) → ↥(Aᶜ)} (h : IsParam J F B π) (hB : Continuous B)
    {c : ℝ} {y₀ : Fin (n + 1) → ℝ}
    (h0 : 0 < c * frameDet J (fderiv ℝ (fun y => F (π y).1) y₀) (B (π y₀).1))
    (y : Fin (n + 1) → ℝ) :
    0 < c * frameDet J (fderiv ℝ (fun y => F (π y).1) y) (B (π y).1) :=
  pos_mul_of_continuous_of_ne_zero isPreconnected_univ (h.continuous_frameDet hB).continuousOn
    (fun y _ => h.ne_zero y) (mem_univ y₀) (mem_univ y) h0

variable (J F B) in
def IsPositiveParam (π : (Fin (n + 1) → ℝ) → ↥(Aᶜ)) : Prop :=
  IsParam J F B π ∧ ∀ y, 0 < frameDet J (fderiv ℝ (fun y => F (π y).1) y) (B (π y).1)

def reflection (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

theorem det_reflection (n : ℕ) :
    (reflection n : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).det = -1 := by
  have h : LinearMap.toMatrix' (reflection n : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).toLinearMap =
      Matrix.diagonal (Function.update (1 : Fin (n + 1) → ℝ) 0 (-1)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, Matrix.diagonal_apply]
    have e : ∀ v : Fin (n + 1) → ℝ, reflection n v i = Function.update (1 : Fin (n + 1) → ℝ) 0 (-1) i * v i := by
      intro v
      change (if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ) (v i)
        = _
      split_ifs with hi
      · subst hi
        simp
      · simp [Function.update_of_ne hi]
    change reflection n (Pi.single j 1) i = _
    rw [e]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', h, Matrix.det_diagonal,
    Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

omit [FiniteDimensional ℝ P] in
theorem exists_isPositiveParam (hB : Continuous B) {π : (Fin (n + 1) → ℝ) → ↥(Aᶜ)}
    (h : IsParam J F B π) : ∃ π', IsPositiveParam J F B π' ∧ π' 0 = π 0 := by
  rcases lt_or_gt_of_ne (h.ne_zero 0) with hn | hp
  · set R := reflection n with hR
    have hd : ∀ y, fderiv ℝ (fun y => F (π (R y)).1) y =
        (fderiv ℝ (fun y => F (π y).1) (R y)).comp (R : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :=
      fun y => ((h.contDiff.differentiable one_ne_zero (R y)).hasFDerivAt.comp y
        R.hasFDerivAt).fderiv
    have hsign : ∀ y, 0 < frameDet J (fderiv ℝ (fun y => F (π (R y)).1) y) (B (π (R y)).1) := by
      intro y
      rw [hd, frameDet_comp, det_reflection]
      have := h.sign hB (c := -1) (y₀ := 0) (by linarith) (R y)
      linarith
    refine ⟨fun y => π (R y), ⟨⟨h.isOpenEmbedding.comp R.toHomeomorph.isOpenEmbedding,
      h.contDiff.comp R.contDiff, fun y => (hsign y).ne'⟩, hsign⟩, by
      change π (R 0) = π 0
      rw [map_zero]⟩
  · refine ⟨π, ⟨h, fun y => ?_⟩, rfl⟩
    have := h.sign hB (c := 1) (y₀ := 0) (by linarith) y
    linarith

theorem exists_interior_atlas [T2Space Z] (hB : Continuous B)
    (hparam : ∀ x : ↥(Aᶜ), ∃ π : (Fin (n + 1) → ℝ) → ↥(Aᶜ), IsParam J F B π ∧ π 0 = x) :
    ∃ _cs : ChartedSpace (Fin (n + 1) → ℝ) ↥(Aᶜ),
      PositivelyOriented (n + 1) ↥(Aᶜ) ∧
      ∀ (π : (Fin (n + 1) → ℝ) → ↥(Aᶜ)) (hπ : IsParam J F B π) (ε : ℤˣ),
        (∀ y, 0 < ((ε : ℤ) : ℝ) *
          frameDet J (fderiv ℝ (fun y => F (π y).1) y) (B (π y).1)) →
        ∀ (hm : MapsTo π ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({π 0}ᶜ : Set ↥(Aᶜ))),
          orientedChainClass (n + 1) (π 0) = (ε : ℤ) •
            (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({π 0}ᶜ : Set ↥(Aᶜ))
              ⟨π, hπ.isOpenEmbedding.continuous⟩ hm).homologyMap (n + 1)
                (localStandardClass (n + 1)) := by
  have hex : ∀ x : ↥(Aᶜ), ∃ π, IsPositiveParam J F B π ∧ π 0 = x := fun x => by
    obtain ⟨π, hπ, h0⟩ := hparam x
    obtain ⟨π', hπ', h0'⟩ := exists_isPositiveParam hB hπ
    exact ⟨π', hπ', h0'.trans h0⟩
  choose c hc hc0 using hex
  let chart (π : (Fin (n + 1) → ℝ) → ↥(Aᶜ)) (hπ : IsOpenEmbedding π) :
      OpenPartialHomeomorph ↥(Aᶜ) (Fin (n + 1) → ℝ) := (hπ.toOpenPartialHomeomorph π).symm
  let atlas' : Set (OpenPartialHomeomorph ↥(Aᶜ) (Fin (n + 1) → ℝ)) :=
    {e | ∃ π, ∃ hπ : IsPositiveParam J F B π, e = chart π hπ.1.isOpenEmbedding}
  have hsrc : ∀ x : ↥(Aᶜ), x ∈ (chart (c x) (hc x).1.isOpenEmbedding).source := by
    intro x
    change x ∈ ((hc x).1.isOpenEmbedding.toOpenPartialHomeomorph (c x)).target
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨0, hc0 x⟩
  let _cs : ChartedSpace (Fin (n + 1) → ℝ) ↥(Aᶜ) :=
    { atlas := atlas'
      chartAt := fun x => chart (c x) (hc x).1.isOpenEmbedding
      mem_chart_source := hsrc
      chart_mem_atlas := fun x => ⟨c x, hc x, rfl⟩ }
  have hpos : PositivelyOriented (n + 1) ↥(Aᶜ) := by
    rintro e ⟨π, hπ, rfl⟩ e' ⟨π', hπ', rfl⟩ z hz
    obtain ⟨-, hz2⟩ := hz
    change π z ∈ (hπ'.1.isOpenEmbedding.toOpenPartialHomeomorph π').target at hz2
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz2
    obtain ⟨y', hy'⟩ := hz2
    obtain ⟨τ, T, hτz, hτd, hcomm, hD⟩ := hπ.1.transition hπ'.1 hy'
    have heq : ((chart π hπ.1.isOpenEmbedding).symm.trans (chart π' hπ'.1.isOpenEmbedding)) =ᶠ[𝓝 z]
        τ := by
      filter_upwards [hcomm] with w hw
      change (hπ'.1.isOpenEmbedding.toOpenPartialHomeomorph π').symm (π w) = τ w
      rw [← hw]
      exact hπ'.1.isOpenEmbedding.toOpenPartialHomeomorph_left_inv π'
    rw [heq.fderiv_eq, hτd.fderiv]
    have h1 := hπ.2 z
    rw [hD, frameDet_comp] at h1
    have h2 : (B (π z).1) = B (π' y').1 := by rw [hy']
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 (hπ'.2 y').le
  refine ⟨_cs, hpos, fun π hπ ε hε hm => ?_⟩
  set x := π 0 with hx
  set π' := c x with hπ'
  have hy' : π' 0 = π 0 := hc0 x
  obtain ⟨τ, T, hτ0, hτd, hcomm, hD⟩ := hπ.transition (hc x).1 hy'
  have h1 := hε 0
  rw [hD, frameDet_comp, show B (π 0).1 = B (π' 0).1 by rw [hy']] at h1
  have h2 := (hc x).2 0
  set e := chart π hπ.isOpenEmbedding with he
  set e' := chart π' (hc x).1.isOpenEmbedding with he'
  have hxe : x ∈ e.source := by
    change x ∈ (hπ.isOpenEmbedding.toOpenPartialHomeomorph π).target
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨0, rfl⟩
  have hxe' : x ∈ e'.source := hsrc x
  have hex0 : e x = 0 := hπ.isOpenEmbedding.toOpenPartialHomeomorph_left_inv π
  have heq : (e.symm.trans e') =ᶠ[𝓝 0] τ := by
    filter_upwards [hcomm] with w hw
    change ((hc x).1.isOpenEmbedding.toOpenPartialHomeomorph π').symm (π w) = τ w
    rw [← hw]
    exact (hc x).1.isOpenEmbedding.toOpenPartialHomeomorph_left_inv π'
  have hdet : fderiv ℝ (e.symm.trans e') (e x) = T := by
    rw [hex0, heq.fderiv_eq, hτd.fderiv]
  have hsign : 0 < ((ε : ℤ) : ℝ) * T.det := by
    have h3 : 0 < frameDet J (fderiv ℝ (fun y => F (π' y).1) 0) (B (π' 0).1) *
        (((ε : ℤ) : ℝ) * T.det) := by
      calc (0 : ℝ) < _ := h1
        _ = _ := by ring
    exact pos_of_mul_pos_right h3 h2.le
  have hne : (fderiv ℝ (e.symm.trans e') (e x)).det ≠ 0 := by
    rw [hdet]
    exact right_ne_zero_of_mul hsign.ne'
  have hsgn : ((SignType.sign (fderiv ℝ (e.symm.trans e') (e x)).det : SignType) : ℤ) = (ε : ℤ) := by
    rw [hdet]
    rcases Int.units_eq_one_or ε with h | h <;> subst h
    · rw [Units.val_one, Int.cast_one, one_mul] at hsign
      rw [sign_pos hsign]
      rfl
    · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_pos] at hsign
      rw [sign_neg hsign]
      rfl
  have hcl : chartLocalClass (n + 1) e x hxe = (ε : ℤ) • chartLocalClass (n + 1) e' x hxe' := by
    apply (chartCoordinate (n + 1) e' x hxe').injective
    rw [map_zsmul, chartCoordinate_class, smul_eq_mul, mul_one,
      chartCoordinate_transition (n + 1) e e' x hxe hxe' hne, chartCoordinate_class, mul_one, hsgn]
  have hcl' : chartLocalClass (n + 1) e' x hxe' = (ε : ℤ) • chartLocalClass (n + 1) e x hxe := by
    rw [hcl, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  change relativeEquivChains (TopCat.of ↥(Aᶜ)) ({x}ᶜ : Set ↥(Aᶜ)) (n + 1)
    (chartLocalClass (n + 1) e' x hxe') = _
  rw [hcl', map_zsmul]
  refine congrArg _ ?_
  have : T2Space ↥(Aᶜ) := inferInstance
  exact relativeEquivChains_embedding (p := n + 1) ⟨π, hπ.isOpenEmbedding.continuous⟩
    hπ.isOpenEmbedding x hx.symm hm hxe

end Interior

section Boundary

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n k : ℕ}

def splitFrame (S : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] Q) :
    (Q × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => (Fin.cons z.2 (S.symm z.1).1, (S.symm z.1).2)
      map_add' := fun a b => by
        refine Prod.ext (funext fun i => ?_) (by simp)
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        refine Prod.ext (funext fun i => ?_) (by simp)
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      invFun := fun p => (S (Fin.tail p.1, p.2), p.1 0)
      left_inv := fun z => by simp
      right_inv := fun p => by simp }

def tailMap (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i.succ

def productDeriv (D : (Fin n → ℝ) →L[ℝ] Q) (a : ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] Q × ℝ :=
  (D.comp (tailMap n)).prod (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0)

theorem frameDet_productDeriv (S : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] Q)
    (D : (Fin n → ℝ) →L[ℝ] Q) (a : ℝ) (b : (Fin k → ℝ) →L[ℝ] Q) :
    frameDet (splitFrame S : Q × ℝ →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) (productDeriv D a)
        (b.prod 0) =
      a * LinearMap.det ((S.symm : Q →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
        (D.coprod b)).toLinearMap := by
  set Z := ((S.symm : Q →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp (D.coprod b)).toLinearMap with hZ
  let e : ((Fin (n + 1) → ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] ℝ × ((Fin n → ℝ) × (Fin k → ℝ)) :=
    { toFun := fun p => (p.1 0, (Fin.tail p.1, p.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun q => (Fin.cons q.1 q.2.1, q.2.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have h : ((splitFrame S : Q × ℝ →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)).comp
      ((productDeriv D a).coprod (b.prod 0))).toLinearMap =
      (e.symm : ℝ × ((Fin n → ℝ) × (Fin k → ℝ)) →ₗ[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) ∘ₗ
        ((a • LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap Z) ∘ₗ
          (e : (Fin (n + 1) → ℝ) × (Fin k → ℝ) →ₗ[ℝ] ℝ × ((Fin n → ℝ) × (Fin k → ℝ))) := by
    refine LinearMap.ext fun p => ?_
    have h1 : (productDeriv D a p.1 + (b.prod 0) p.2) =
        (D (Fin.tail p.1) + b p.2, a * p.1 0) := by
      refine Prod.ext rfl ?_
      change a * p.1 0 + (0 : ℝ) = a * p.1 0
      exact add_zero _
    change splitFrame S (productDeriv D a p.1 + (b.prod 0) p.2) = _
    rw [h1]
    simp [splitFrame, e, Z]
    exact ⟨⟨Or.inl rfl, rfl⟩, rfl⟩
  rw [frameDet, h]
  have h2 := LinearMap.det_conj ((a • LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap Z) e.symm
  rw [LinearEquiv.symm_symm] at h2
  rw [h2, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, finrank_self, pow_one,
    mul_one]

def halfRay (δ : ℝ) (t : NNReal) : ℝ := δ * t / (1 + t)

theorem halfRay_nonneg {δ : ℝ} (hδ : 0 < δ) (t : NNReal) : 0 ≤ halfRay δ t := by
  unfold halfRay
  positivity

theorem halfRay_lt {δ : ℝ} (hδ : 0 < δ) (t : NNReal) : halfRay δ t < δ := by
  unfold halfRay
  rw [div_lt_iff₀ (by positivity)]
  have := t.2
  nlinarith

theorem halfRay_zero (δ : ℝ) : halfRay δ 0 = 0 := by simp [halfRay]

def halfRayLine {δ : ℝ} (hδ : 0 < δ) (t : NNReal) : EuclideanHalfSpace 1 :=
  halfLine (halfRay δ t) (halfRay_nonneg hδ t)

theorem isOpenEmbedding_halfRayLine {δ : ℝ} (hδ : 0 < δ) : IsOpenEmbedding (halfRayLine hδ) := by
  set U : Set (EuclideanHalfSpace 1) := {s | s.1 0 < δ} with hU
  have hUo : IsOpen U :=
    isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_subtype_val) continuous_const
  have hcont : Continuous (halfRay δ) := by
    unfold halfRay
    exact (continuous_const.mul NNReal.continuous_coe).div
      (continuous_const.add NNReal.continuous_coe) fun t => by positivity
  have hmem : ∀ t, halfRayLine hδ t ∈ U := fun t => halfRay_lt hδ t
  let g : U → NNReal := fun s => Real.toNNReal (s.1.1 0 / (δ - s.1.1 0))
  have hsh : Continuous fun s : U => s.1.1 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)
  have hg : Continuous g := by
    refine continuous_real_toNNReal.comp (hsh.div (continuous_const.sub hsh) fun s => ?_)
    have : s.1.1 0 < δ := s.2
    exact (sub_pos.2 this).ne'
  have hcoord : ∀ s : U, 0 ≤ s.1.1 0 / (δ - s.1.1 0) := fun s => by
    have h1 : s.1.1 0 < δ := s.2
    exact div_nonneg s.1.2 (sub_pos.2 h1).le
  let h : NNReal ≃ₜ U :=
    { toFun := fun t => ⟨halfRayLine hδ t, hmem t⟩
      invFun := g
      left_inv := fun t => by
        refine NNReal.eq ?_
        change ((Real.toNNReal (halfRay δ t / (δ - halfRay δ t)) : NNReal) : ℝ) = t
        have h1 : (1 + (t : ℝ)) ≠ 0 := by positivity
        have h2 : δ - halfRay δ t = δ / (1 + t) := by
          unfold halfRay
          field_simp
          ring
        have h3 : halfRay δ t / (δ - halfRay δ t) = t := by
          rw [h2]
          unfold halfRay
          field_simp
        rw [h3, Real.toNNReal_coe]
      right_inv := fun s => by
        refine Subtype.ext (Subtype.ext ?_)
        have h1 : s.1.1 0 < δ := s.2
        have h2 : δ - s.1.1 0 ≠ 0 := (sub_pos.2 h1).ne'
        have h3 : halfRay δ (g s) = s.1.1 0 := by
          unfold halfRay
          have h4 : ((g s : NNReal) : ℝ) = s.1.1 0 / (δ - s.1.1 0) :=
            Real.coe_toNNReal _ (hcoord s)
          rw [h4]
          have h5 : 1 + s.1.1 0 / (δ - s.1.1 0) = δ / (δ - s.1.1 0) := by
            field_simp
            ring
          rw [h5]
          field_simp
        change timeCoordinate (halfRay δ (g s)) = s.1.1
        rw [h3, timeCoordinate_apply_zero]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => hcont)
      continuous_invFun := hg }
  exact hUo.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

theorem hasFDerivAt_halfRay_coordinate {δ : ℝ} {y : Fin (n + 1) → ℝ} (hy : -1 / 4 < y 0) :
    HasFDerivAt (fun z : Fin (n + 1) → ℝ => δ * (z 0 + 1 / 4) / (1 + (z 0 + 1 / 4)))
      ((δ / (1 + (y 0 + 1 / 4)) ^ 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0) y := by
  have h0 : (1 + (y 0 + 1 / 4)) ≠ 0 := by
    intro h
    linarith
  have h1 : HasDerivAt (fun s : ℝ => δ * (s + 1 / 4) / (1 + (s + 1 / 4)))
      (δ / (1 + (y 0 + 1 / 4)) ^ 2) (y 0) := by
    have hn : HasDerivAt (fun s : ℝ => δ * (s + 1 / 4)) δ (y 0) := by
      simpa using ((hasDerivAt_id (y 0)).add_const (1 / 4 : ℝ)).const_mul δ
    have hd : HasDerivAt (fun s : ℝ => 1 + (s + 1 / 4)) 1 (y 0) :=
      ((hasDerivAt_id (y 0)).add_const (1 / 4 : ℝ)).const_add 1
    have := hn.div hd h0
    refine this.congr_deriv ?_
    ring
  exact h1.comp_hasFDerivAt (f := fun z : Fin (n + 1) → ℝ => z 0) y
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt

structure BoundaryData (n k : ℕ) (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (Z M : Type) [TopologicalSpace Z] [TopologicalSpace M] where
  collar : M × EuclideanHalfSpace 1 → Z
  isOpenEmbedding_collar : IsOpenEmbedding collar
  j : M → Q
  base : ℝ
  slope : ℤˣ
  normal : M → (Fin k → ℝ) →L[ℝ] Q
  cycle : Chains ℤ M n
  cycle_mem : cycle ∈ (singularComplex ℤ M).cycles n

structure BoundaryData.Fits {M Z : Type} [TopologicalSpace M] [TopologicalSpace Z]
    (d : BoundaryData n k Q Z M) (F : Z → Q × ℝ) (B : Z → (Fin k → ℝ) →L[ℝ] Q × ℝ) (δ : ℝ)
    (S : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] Q) (γ : ℤˣ) : Prop where
  map_collar : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ →
    F (d.collar (x, s)) = (d.j x, d.base + ((d.slope : ℤ) : ℝ) * s.1 0)
  frame_zero : ∀ x, B (d.collar (x, halfLine 0 le_rfl)) = (d.normal x).prod 0
  chart : ∀ x : M, ∃ (g : C(Fin n → ℝ, M)) (e : ℤˣ), IsOpenEmbedding g ∧ g 0 = x ∧
    ContDiff ℝ 1 (d.j ∘ g) ∧ (∀ u, Injective (fderiv ℝ (d.j ∘ g) u)) ∧
    (∀ hm : MapsTo g ({0}ᶜ : Set (Fin n → ℝ)) ({g 0}ᶜ : Set M),
      pointClass n d.cycle d.cycle_mem (g 0) = ((γ * e : ℤˣ) : ℤ) •
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({g 0}ᶜ : Set M) g hm).homologyMap n
          (localStandardClass n)) ∧
    (∀ u, 0 < ((e : ℤ) : ℝ) * LinearMap.det ((S.symm : Q →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
      ((fderiv ℝ (d.j ∘ g) u).coprod (d.normal (g u)))).toLinearMap) ∧
    ∀ u (s : EuclideanHalfSpace 1), s.1 0 ≤ δ → ∀ a (v : Fin n → ℝ) (r : ℝ),
      B (d.collar (g u, s)) a = (fderiv ℝ (d.j ∘ g) u v, r) → a = 0

theorem boundary_relation {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    {M : Fin 2 → Type} [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)]
    [∀ i, CompactSpace (M i)] (d : ∀ i, BoundaryData n k Q Z (M i)) {F : Z → Q × ℝ}
    {B : Z → (Fin k → ℝ) →L[ℝ] Q × ℝ} (hB : Continuous B) {δ : ℝ} (hδ : 0 < δ)
    {S : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] Q} {γ : ℤˣ} (hfit : ∀ i, (d i).Fits F B δ S γ)
    (hsep : ∀ i i', i ≠ i' → ∀ x x' (s s' : EuclideanHalfSpace 1), s.1 0 ≤ δ → s'.1 0 ≤ δ →
      (d i).collar (x, s) ≠ (d i').collar (x', s'))
    (ι : ∀ i, C(M i, Z)) (hι : ∀ i x, ι i x = (d i).collar (x, halfLine 0 le_rfl))
    (hparam : ∀ z, z ∉ ⋃ i, range (ι i) → ∃ π : (Fin (n + 1) → ℝ) → ↥((⋃ i, range (ι i))ᶜ),
      IsParam (splitFrame S : Q × ℝ →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) F B π ∧
        (π 0).1 = z) :
    ∑ i, ((d i).slope : ℤ) •
      (inducedMap ℤ (ι i)).homologyMap n
        ((singularComplex ℤ (M i)).cycleClass (d i).cycle (d i).cycle_mem) = 0 := by
  set A : Set Z := ⋃ i, range (ι i) with hA
  have hAc : IsClosed A :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (ι i).continuous).isClosed
  have h0 : (halfLine 0 le_rfl).1 0 ≤ δ := hδ.le
  have hιinj : ∀ i, Injective (ι i) := fun i x y h => by
    rw [hι, hι] at h
    exact congrArg Prod.fst ((d i).isOpenEmbedding_collar.injective h)
  have hmemA : ∀ i x, ι i x ∈ A := fun i x => mem_iUnion.2 ⟨i, mem_range_self x⟩
  let e₀ : (Σ i, M i) → ↥A := fun p => ⟨ι p.1 p.2, hmemA _ _⟩
  have he₀ : Bijective e₀ := by
    constructor
    · rintro ⟨i, x⟩ ⟨i', x'⟩ h
      have h1 : ι i x = ι i' x' := congrArg Subtype.val h
      by_cases hi : i = i'
      · subst hi
        rw [hιinj i h1]
      · rw [hι, hι] at h1
        exact absurd h1 (hsep i i' hi x x' _ _ h0 h0)
    · rintro ⟨z, hz⟩
      obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hz
      exact ⟨⟨i, x⟩, rfl⟩
  have he₀c : Continuous e₀ :=
    continuous_sigma fun i => (ι i).continuous.subtype_mk _
  let h : (Σ i, M i) ≃ₜ ↥A :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ he₀) he₀c
  have hh : ∀ p, (h p).1 = ι p.1 p.2 := fun p => rfl
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsh : ∀ t : unitInterval, 0 ≤ δ / 2 * t := fun t => mul_nonneg hδ2.le t.2.1
  have hshle : ∀ t : unitInterval, δ / 2 * t ≤ δ := fun t => by
    have := mul_le_mul_of_nonneg_left t.2.2 hδ2.le
    linarith
  let Φ : (Σ i, M i) × unitInterval → Z := fun q =>
    (d q.1.1).collar (q.1.2, halfLine (δ / 2 * q.2) (hsh q.2))
  have hline : Continuous fun t : unitInterval => halfLine (δ / 2 * t) (hsh t) := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => continuous_const.mul continuous_subtype_val)
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun q : Σ i, M i × unitInterval =>
        (d q.1).collar (q.2.1, halfLine (δ / 2 * q.2.2) (hsh q.2.2)) :=
      continuous_sigma fun i => (d i).isOpenEmbedding_collar.continuous.comp
        (continuous_fst.prodMk (hline.comp continuous_snd))
    exact h1.comp (Homeomorph.sigmaProdDistrib (X := M) (Y := unitInterval)).continuous
  have hΦinj : Injective Φ := by
    rintro ⟨⟨i, x⟩, t⟩ ⟨⟨i', x'⟩, t'⟩ heq
    by_cases hi : i = i'
    · subst hi
      have h1 := (d i).isOpenEmbedding_collar.injective heq
      obtain ⟨h2, h3⟩ := Prod.mk.inj h1
      have h4 : δ / 2 * t = δ / 2 * t' :=
        congrArg (fun s : EuclideanHalfSpace 1 => s.1 0) h3
      have h5 : t = t' := Subtype.ext (mul_left_cancel₀ hδ2.ne' h4)
      change x = x' at h2
      rw [h2, h5]
    · exact absurd heq (hsep i i' hi x x' _ _ (hshle t) (hshle t'))
  have hΦe : IsEmbedding Φ := (hΦc.isClosedEmbedding hΦinj).isEmbedding
  let K : ManifoldCollar (TopCat.of Z) A :=
    { carrier := range Φ
      closed_carrier := (isCompact_range hΦc).isClosed
      chart := (h.symm.prodCongr (Homeomorph.refl _)).trans hΦe.toHomeomorph
      zero_apply := fun a => by
        have h1 : (h (h.symm a)).1 = a.1 := by rw [h.apply_symm_apply]
        rw [hh, hι] at h1
        refine Eq.trans ?_ h1
        change (d (h.symm a).1).collar ((h.symm a).2,
          halfLine (δ / 2 * ((0 : unitInterval) : ℝ)) (hsh 0)) = _
        have h2 : halfLine (δ / 2 * ((0 : unitInterval) : ℝ)) (hsh 0) = halfLine 0 le_rfl :=
          Subtype.ext (congrArg timeCoordinate (by simp))
        rw [h2]
      open_initial := by
        have himage : (Subtype.val ∘ ((h.symm.prodCongr (Homeomorph.refl _)).trans
              hΦe.toHomeomorph)) '' {p : ↥A × unitInterval | (p.2 : ℝ) < 1} =
            ⋃ i, (d i).collar '' {q | q.2.1 0 < δ / 2} := by
          ext z
          constructor
          · rintro ⟨⟨a, t⟩, ht, rfl⟩
            refine mem_iUnion.2 ⟨(h.symm a).1,
              ((h.symm a).2, halfLine (δ / 2 * t) (hsh t)), ?_, rfl⟩
            change δ / 2 * (t : ℝ) < δ / 2
            exact mul_lt_of_lt_one_right hδ2 ht
          · intro hz
            obtain ⟨i, ⟨x, s⟩, hs, rfl⟩ := mem_iUnion.1 hz
            have hs' : s.1 0 < δ / 2 := hs
            have hs0 : 0 ≤ s.1 0 := s.2
            set t : unitInterval := ⟨s.1 0 / (δ / 2), div_nonneg hs0 hδ2.le,
              (div_le_one hδ2).2 hs'.le⟩ with ht
            refine ⟨(h ⟨i, x⟩, t), (div_lt_one hδ2).2 hs', ?_⟩
            change Φ (h.symm (h ⟨i, x⟩), t) = (d i).collar (x, s)
            rw [h.symm_apply_apply]
            change (d i).collar (x, halfLine (δ / 2 * (t : ℝ)) (hsh t)) = _
            have h2 : halfLine (δ / 2 * (t : ℝ)) (hsh t) = s := by
              rw [← halfLine_coordinate s]
              refine Subtype.ext (congrArg timeCoordinate ?_)
              change δ / 2 * (s.1 0 / (δ / 2)) = s.1 0
              exact mul_div_cancel₀ _ hδ2.ne'
            rw [h2]
        have ho : IsOpen (⋃ i, (d i).collar '' {q | q.2.1 0 < δ / 2}) :=
          isOpen_iUnion fun i => (d i).isOpenEmbedding_collar.isOpenMap _
            (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
              (continuous_subtype_val.comp continuous_snd)) continuous_const)
        rw [← himage] at ho
        exact ho }
  choose g e hg hg0 hgd hginj hgcl hgdet hgc using fun p : Σ i, M i => (hfit p.1).chart p.2
  let ρm : ∀ p : Σ i, M i, C(Fin n → ℝ, ↥A) := fun p =>
    ⟨fun u => h ⟨p.1, g p u⟩, h.continuous.comp (continuous_sigmaMk.comp (g p).continuous)⟩
  have hρ : ∀ p, IsOpenEmbedding (ρm p) := fun p =>
    h.isOpenEmbedding.comp (IsOpenEmbedding.sigmaMk.comp (hg p))
  have hρ0 : ∀ a : ↥A, ρm (h.symm a) 0 = a := fun a => by
    change h ⟨(h.symm a).1, g (h.symm a) 0⟩ = a
    rw [hg0]
    exact h.apply_symm_apply a
  have hsrc : ∀ a : ↥A, a ∈ ((hρ (h.symm a)).toOpenPartialHomeomorph (ρm (h.symm a))).target := by
    intro a
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨0, hρ0 a⟩
  let : ChartedSpace (Fin n → ℝ) ↥A :=
    { atlas := range fun a : ↥A =>
        ((hρ (h.symm a)).toOpenPartialHomeomorph (ρm (h.symm a))).symm
      chartAt := fun a => ((hρ (h.symm a)).toOpenPartialHomeomorph (ρm (h.symm a))).symm
      mem_chart_source := hsrc
      chart_mem_atlas := fun a => mem_range_self a }
  obtain ⟨cs, hpos, hcl⟩ := exists_interior_atlas (Z := Z) (A := A)
    (J := (splitFrame S : Q × ℝ →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ))) (F := F) (B := B) hB
    (fun x => by
      obtain ⟨π, hπ, h1⟩ := hparam x.1 x.2
      exact ⟨π, hπ, Subtype.ext h1⟩)
  let := cs
  let ι' : ∀ i, C(M i, ↥A) := fun i =>
    ⟨fun x => ⟨ι i x, hmemA i x⟩, (ι i).continuous.subtype_mk _⟩
  set κ : ℤ := (γ : ℤ) * collarSign n with hκ
  have hγ2 : (γ : ℤ) * (γ : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hcs2 : collarSign n * collarSign n = 1 := by
    rcases Int.isUnit_iff.1 (isUnit_collarSign n) with h | h <;> rw [h] <;> rfl
  have hκ2 : κ * κ = 1 := by
    rw [hκ]
    linear_combination (collarSign n * collarSign n) * hγ2 + hcs2
  set c : Fin 2 → ℤ := fun i => κ * ((d i).slope : ℤ) with hc
  set m : Chains ℤ ↥A n := ∑ i, c i • Chains.push ℤ (ι' i) n (d i).cycle with hm
  have hpushmem : ∀ i, Chains.push ℤ (ι' i) n (d i).cycle ∈ (singularComplex ℤ ↥A).cycles n :=
    fun i => (inducedMap ℤ (ι' i)).maps_cycles (d i).cycle_mem
  have hmcyc : m ∈ (singularComplex ℤ ↥A).cycles n :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hpushmem i)
  have hcls : (singularComplex ℤ ↥A).cycleClass m hmcyc =
      ∑ i, c i • (inducedMap ℤ (ι' i)).homologyMap n
        ((singularComplex ℤ (M i)).cycleClass (d i).cycle (d i).cycle_mem) := by
    have h1 : (⟨m, hmcyc⟩ : (singularComplex ℤ ↥A).cycles n) =
        ∑ i, c i • ⟨Chains.push ℤ (ι' i) n (d i).cycle, hpushmem i⟩ := by
      refine Subtype.ext ?_
      rw [Submodule.coe_sum]
      rfl
    change (singularComplex ℤ ↥A).quotientMap n ⟨m, hmcyc⟩ = _
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    rfl
  have hex := ManifoldCollar.exists_collaredFundamentalCycle_of_halfSpaces
    (W := TopCat.of Z) (A := A) K hAc n hpos m hmcyc univ dense_univ (fun a _ => by
      set p := h.symm a with hp
      set i := p.1 with hi
      set f : C(NNReal × (Fin n → ℝ), Z) :=
        ⟨fun q => (d i).collar (g p q.2, halfRayLine hδ q.1),
          (d i).isOpenEmbedding_collar.continuous.comp
            (((g p).continuous.comp continuous_snd).prodMk
              ((isOpenEmbedding_halfRayLine hδ).continuous.comp continuous_fst))⟩ with hf
      have hfo : IsOpenEmbedding f :=
        (d i).isOpenEmbedding_collar.comp (((hg p).prodMap (isOpenEmbedding_halfRayLine hδ)).comp
          (Homeomorph.prodComm _ _).isOpenEmbedding)
      have hline0 : halfRayLine hδ 0 = halfLine 0 le_rfl :=
        Subtype.ext (congrArg timeCoordinate (halfRay_zero δ))
      have hfA : ∀ t u, f (t, u) ∈ A → t = 0 := by
        intro t u hmem
        obtain ⟨i', x', hx'⟩ := mem_iUnion.1 hmem
        rw [hι] at hx'
        have hx'' : (d i').collar (x', halfLine 0 le_rfl) =
          (d i).collar (g p u, halfRayLine hδ t) := hx'
        by_cases hii : i' = i
        · subst hii
          have h1 := (d _).isOpenEmbedding_collar.injective hx''
          have h2 : halfRayLine hδ t = halfRayLine hδ 0 := by
            rw [hline0]
            exact (Prod.mk.inj h1).2.symm
          exact (isOpenEmbedding_halfRayLine hδ).injective h2
        · exact absurd hx'' (hsep i' i hii _ _ _ _ h0 (halfRay_lt hδ t).le)
      have hρf : ∀ u, (ρm p u).1 = f (0, u) := fun u => by
        change ι i (g p u) = (d i).collar (g p u, halfRayLine hδ 0)
        rw [hline0, hι]
      refine ⟨f, hfo, ρm p, (hρ p).injective, hρf, hfA, hρ0 a,
        κ * ((d i).slope : ℤ) * ((γ * e p : ℤˣ) : ℤ), ?_, ?_⟩
      · have hgm : MapsTo (g p) ({0}ᶜ : Set (Fin n → ℝ)) ({g p 0}ᶜ : Set (M i)) :=
          mapsTo_compl_point (g p) (hg p).injective 0
        have hρm : MapsTo (ρm p) ({0}ᶜ : Set (Fin n → ℝ)) ({ρm p 0}ᶜ : Set ↥A) :=
          mapsTo_compl_point (ρm p) (hρ p).injective 0
        have hιm : MapsTo (ι' i) ({g p 0}ᶜ : Set (M i)) ({ρm p 0}ᶜ : Set ↥A) := by
          intro y hy heq
          exact hy (hιinj i (congrArg Subtype.val heq))
        set π := (Chains.supportedComplex ℤ ({ρm p 0}ᶜ : Set ↥A)).projection with hπdef
        have hother : ∀ j, j ≠ i → π.homologyMap n ((inducedMap ℤ (ι' j)).homologyMap n
            ((singularComplex ℤ (M j)).cycleClass (d j).cycle (d j).cycle_mem)) = 0 := by
          intro j hj
          change (Relative.complex ℤ ({ρm p 0}ᶜ : Set ↥A)).cycleClass
            (π.f n (Chains.push ℤ (ι' j) n (d j).cycle)) (π.maps_cycles (hpushmem j)) = 0
          have hz : π.f n (Chains.push ℤ (ι' j) n (d j).cycle) = 0 := by
            have hsupp : Chains.push ℤ (ι' j) n (d j).cycle ∈
                Chains.supportedIn ℤ ({ρm p 0}ᶜ : Set ↥A) n := by
              have h1 : MapsTo (ι' j) univ ({ρm p 0}ᶜ : Set ↥A) := by
                intro y _ heq
                have h2 : ι j y = ι i (g p 0) := congrArg Subtype.val heq
                rw [hι, hι] at h2
                exact hsep j i hj _ _ _ _ h0 h0 h2
              exact Chains.push_supportedIn ℤ (ι' j) h1 n (Chains.mem_supportedIn_univ _)
            exact (Submodule.Quotient.mk_eq_zero _).2 hsupp
          rw [Complex.cycleClass_eq_zero_iff, hz]
          exact Submodule.zero_mem _
        have hself : π.homologyMap n ((inducedMap ℤ (ι' i)).homologyMap n
              ((singularComplex ℤ (M i)).cycleClass (d i).cycle (d i).cycle_mem)) =
            (Relative.inducedMap ℤ ({g p 0}ᶜ : Set (M i)) ({ρm p 0}ᶜ : Set ↥A) (ι' i)
              hιm).homologyMap n (pointClass n (d i).cycle (d i).cycle_mem (g p 0)) := by
          unfold pointClass
          rfl
        have hsum : pointClass n m hmcyc (ρm p 0) =
            c i • π.homologyMap n ((inducedMap ℤ (ι' i)).homologyMap n
              ((singularComplex ℤ (M i)).cycleClass (d i).cycle (d i).cycle_mem)) := by
          unfold pointClass
          rw [hcls, map_sum]
          rw [Finset.sum_eq_single i]
          · rw [map_zsmul]
          · intro j _ hj
            rw [map_zsmul, hother j hj]
            exact zsmul_zero (c j)
          · exact fun h => absurd (Finset.mem_univ i) h
        have hgcl' : pointClass n (d i).cycle (d i).cycle_mem (g p 0) = ((γ * e p : ℤˣ) : ℤ) •
            (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({g p 0}ᶜ : Set (M i)) (g p)
              hgm).homologyMap n (localStandardClass n) := hgcl p hgm
        rw [hsum, hself, hgcl', map_zsmul, smul_smul, relativeInducedMap_comp]
        rfl
      · have hx : f (1/4, 0) ∉ A := notMem_of_halfSpace (X := TopCat.of Z) f hfA
        set s : ℤˣ := (d i).slope * e p with hs
        have hk : κ * ((d i).slope : ℤ) * ((γ * e p : ℤˣ) : ℤ) * collarSign n = (s : ℤ) := by
          rw [hκ, hs, Units.val_mul, Units.val_mul]
          linear_combination (((d i).slope : ℤ) * (e p : ℤ) *
            (collarSign n * collarSign n)) * hγ2 + ((d i).slope : ℤ) * (e p : ℤ) * hcs2
        rw [hk]
        set box : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := cubeBox (n + 1) 0 (1 / 8) with hbox
        have h18 : (0 : ℝ) < 1 / 8 := by norm_num
        have hboxlt : ∀ y, -1 / 8 < box y 0 ∧ box y 0 < 1 / 8 := fun y => by
          have h1 := abs_cubeBox_sub_lt (0 : Fin (n + 1) → ℝ) h18 y 0
          rw [Pi.zero_apply, sub_zero, abs_lt] at h1
          exact ⟨by rw [neg_div]; exact h1.1, h1.2⟩
        set μ : (Fin (n + 1) → ℝ) → NNReal × (Fin n → ℝ) := fun y =>
          (Real.toNNReal (box y 0 + 1 / 4), Fin.tail (box y)) with hμ
        have hμpos : ∀ y, ((μ y).1 : ℝ) = box y 0 + 1 / 4 := fun y =>
          Real.coe_toNNReal _ (by linarith [(hboxlt y).1])
        have hμne : ∀ y, (μ y).1 ≠ 0 := fun y h => by
          have h1 := hμpos y
          rw [h] at h1
          simp at h1
          linarith [(hboxlt y).1]
        have hboxc : Continuous box := (contDiff_cubeBox _ _).continuous
        have htail : Continuous fun y : Fin (n + 1) → ℝ => Fin.tail y :=
          continuous_pi fun j => continuous_apply j.succ
        have hμc : Continuous μ :=
          (continuous_real_toNNReal.comp (((continuous_apply 0).comp hboxc).add
            continuous_const)).prodMk (htail.comp hboxc)
        have hμinj : Injective μ := by
          intro y y' heq
          have h1 := congrArg (fun q : NNReal × (Fin n → ℝ) => (q.1 : ℝ)) heq
          rw [hμpos, hμpos] at h1
          have h2 : Fin.tail (box y) = Fin.tail (box y') := (Prod.mk.inj heq).2
          refine (isOpenEmbedding_cubeBox (0 : Fin (n + 1) → ℝ) h18).injective ?_
          change box y = box y'
          refine funext fun j => ?_
          refine Fin.cases ?_ (fun l => ?_) j
          · linarith
          · exact congrFun h2 l
        have hμo : IsOpenMap μ := by
          intro U hU
          set V : Set (Fin (n + 1) → ℝ) := box '' U with hV
          have hVo : IsOpen V := (isOpenEmbedding_cubeBox (0 : Fin (n + 1) → ℝ) h18).isOpenMap _ hU
          have h1 : μ '' U = (fun q : NNReal × (Fin n → ℝ) =>
              (Fin.cons ((q.1 : ℝ) - 1 / 4) q.2 : Fin (n + 1) → ℝ)) ⁻¹' V := by
            ext q
            constructor
            · rintro ⟨y, hy, rfl⟩
              refine ⟨y, hy, ?_⟩
              change box y = Fin.cons (((μ y).1 : ℝ) - 1 / 4) (μ y).2
              rw [hμpos, add_sub_cancel_right]
              exact (Fin.cons_self_tail (box y)).symm
            · rintro ⟨y, hy, heq⟩
              refine ⟨y, hy, ?_⟩
              have heq' : box y = Fin.cons ((q.1 : ℝ) - 1 / 4) q.2 := heq
              have h2 : box y 0 = (q.1 : ℝ) - 1 / 4 := by
                rw [heq', Fin.cons_zero]
              have h3 : Fin.tail (box y) = q.2 := by
                rw [heq', Fin.tail_cons]
              refine Prod.ext (NNReal.eq ?_) h3
              rw [hμpos, h2, sub_add_cancel]
          rw [h1]
          exact hVo.preimage (Continuous.finCons (A := fun _ => ℝ)
            ((NNReal.continuous_coe.comp continuous_fst).sub continuous_const) continuous_snd)
        have hμe : IsOpenEmbedding μ :=
          IsOpenEmbedding.of_continuous_injective_isOpenMap hμc hμinj hμo
        have hπA : ∀ y, f (μ y) ∈ Aᶜ := fun y hmem => hμne y (hfA _ _ hmem)
        set π : (Fin (n + 1) → ℝ) → ↥(Aᶜ) := fun y => ⟨f (μ y), hπA y⟩ with hπ
        have hπo : IsOpenEmbedding π :=
          IsOpenEmbedding.of_continuous_injective_isOpenMap
            ((f.continuous.comp hμc).subtype_mk _)
            (fun y y' heq => hμinj (hfo.injective (congrArg Subtype.val heq)))
            (fun U hU => by
              have h1 : π '' U = Subtype.val ⁻¹' (f '' (μ '' U)) := by
                ext z
                constructor
                · rintro ⟨y, hy, rfl⟩
                  exact ⟨μ y, ⟨y, hy, rfl⟩, rfl⟩
                · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
                  exact ⟨y, hy, Subtype.ext heq⟩
              rw [h1]
              exact (hfo.isOpenMap _ (hμo _ hU)).preimage continuous_subtype_val)
        set α : (Fin (n + 1) → ℝ) → ℝ := fun z =>
          (((d i).slope : ℤ) : ℝ) * (δ / (1 + (z 0 + 1 / 4)) ^ 2) with hα
        set D : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] Q × ℝ := fun z =>
          productDeriv (fderiv ℝ ((d i).j ∘ g p) (Fin.tail z)) (α z) with hD
        have hFπ : (fun y => F (π y).1) = (fun z : Fin (n + 1) → ℝ =>
            (((d i).j ∘ g p) (Fin.tail z), (d i).base + (((d i).slope : ℤ) : ℝ) *
              (δ * (z 0 + 1 / 4) / (1 + (z 0 + 1 / 4))))) ∘ box := by
          funext y
          change F ((d i).collar (g p (μ y).2, halfRayLine hδ (μ y).1)) = _
          rw [(hfit i).map_collar _ _ (show halfRay δ (μ y).1 ≤ δ from (halfRay_lt hδ _).le)]
          refine Prod.ext rfl ?_
          change (d i).base + _ * halfRay δ (μ y).1 = _
          unfold halfRay
          rw [hμpos]
          rfl
        have htaild : ∀ z : Fin (n + 1) → ℝ,
            HasFDerivAt (fun w : Fin (n + 1) → ℝ => Fin.tail w) (tailMap n) z :=
          fun z => (tailMap n).hasFDerivAt
        have hmapd : ∀ y, HasFDerivAt (fun y => F (π y).1)
            ((D (box y)).comp (cubeBoxDeriv (1 / 8) y)) y := by
          intro y
          rw [hFπ]
          refine HasFDerivAt.comp y ?_ (hasFDerivAt_cubeBox _ _ _)
          have h1 : HasFDerivAt (fun z : Fin (n + 1) → ℝ => ((d i).j ∘ g p) (Fin.tail z))
              ((fderiv ℝ ((d i).j ∘ g p) (Fin.tail (box y))).comp (tailMap n)) (box y) :=
            (((hgd p).differentiable one_ne_zero _).hasFDerivAt).comp (box y) (htaild _)
          have h2 := ((hasFDerivAt_halfRay_coordinate (n := n) (δ := δ) (y := box y)
            (by linarith [(hboxlt y).1])).const_mul (((d i).slope : ℤ) : ℝ)).const_add (d i).base
          refine (h1.prodMk h2).congr_fderiv ?_
          refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
          change (((d i).slope : ℤ) : ℝ) * ((δ / (1 + (box y 0 + 1 / 4)) ^ 2) * v 0) =
            α (box y) * v 0
          rw [hα, mul_assoc]
        have hcontD : ContDiff ℝ 1 fun y => F (π y).1 := by
          rw [hFπ, contDiff_iff_contDiffAt]
          intro y
          have hb : ContDiffAt ℝ 1 box y := ((contDiff_cubeBox _ _).of_le (by
            exact_mod_cast le_top)).contDiffAt
          refine ContDiffAt.comp y ?_ hb
          have h1 : ContDiffAt ℝ 1 (fun z : Fin (n + 1) → ℝ => ((d i).j ∘ g p) (Fin.tail z))
              (box y) := (hgd p).contDiffAt.comp _ (tailMap n).contDiff.contDiffAt
          have h2 : ContDiffAt ℝ 1 (fun z : Fin (n + 1) → ℝ => z 0 + 1 / 4) (box y) :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
              0).contDiff.contDiffAt).add contDiffAt_const
          refine h1.prodMk (contDiffAt_const.add (contDiffAt_const.mul
            ((contDiffAt_const.mul h2).div (contDiffAt_const.add h2) ?_)))
          have := (hboxlt y).1
          intro h
          linarith
        have hsign : ∀ y, 0 < ((s : ℤ) : ℝ) *
            frameDet (splitFrame S : Q × ℝ →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ))
              (fderiv ℝ (fun y => F (π y).1) y) (B (π y).1) := by
          intro y
          rw [(hmapd y).fderiv, frameDet_comp]
          have hαpos : 0 < δ / (1 + (box y 0 + 1 / 4)) ^ 2 := by
            have := (hboxlt y).1
            exact div_pos hδ (pow_pos (by linarith) 2)
          set u := Fin.tail (box y) with hu
          set r : ℝ := halfRay δ (μ y).1 with hr
          have hr0 : 0 ≤ r := halfRay_nonneg hδ _
          have hrδ : r ≤ δ := (halfRay_lt hδ _).le
          have hlr : ∀ l : unitInterval, (l : ℝ) * r ≤ δ := fun l =>
            (mul_le_of_le_one_left hr0 l.2.2).trans hrδ
          set Δ : ℝ → ℝ := fun l =>
            frameDet (splitFrame S : Q × ℝ →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) (D (box y))
              (B ((d i).collar (g p u, halfLine (max (min l 1) 0 * r)
                (mul_nonneg (le_max_right _ _) hr0)))) with hΔ
          have hΔc : Continuous Δ := by
            refine continuousOn_univ.1 (continuousOn_frameDet _ continuousOn_const ?_)
            refine (hB.comp ((d i).isOpenEmbedding_collar.continuous.comp
              (continuous_const.prodMk (Continuous.subtype_mk ?_ _)))).continuousOn
            exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
              ((continuous_id.min continuous_const).max continuous_const).mul continuous_const)
          have hle : ∀ l : ℝ, max (min l 1) 0 * r ≤ δ := fun l =>
            hlr ⟨max (min l 1) 0, le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
          have hΔ0 : ∀ l : ℝ, Δ l ≠ 0 := by
            intro l
            refine frameDet_ne_zero (splitFrame S) fun v a hva => ?_
            have h1 : B ((d i).collar (g p u, halfLine (max (min l 1) 0 * r)
                (mul_nonneg (le_max_right _ _) hr0))) a =
                (fderiv ℝ ((d i).j ∘ g p) u (-(tailMap n v)), -(α (box y) * v 0)) := by
              rw [map_neg]
              exact eq_neg_of_add_eq_zero_right hva
            have ha : a = 0 := hgc p u _ (hle l) a _ _ h1
            refine ⟨?_, ha⟩
            rw [ha, map_zero, add_zero] at hva
            obtain ⟨hv1, hv2⟩ := Prod.mk.inj hva
            have h2 : tailMap n v = 0 := by
              refine hginj p u ?_
              rw [map_zero]
              exact hv1
            have h3 : v 0 = 0 := by
              have h4 : α (box y) * v 0 = 0 := hv2
              refine (mul_eq_zero.1 h4).resolve_left (mul_ne_zero ?_ hαpos.ne')
              exact_mod_cast (d i).slope.ne_zero
            refine funext fun j => ?_
            refine Fin.cases h3 (fun l => ?_) j
            exact congrFun h2 l
          have hstart : 0 < ((s : ℤ) : ℝ) * Δ 0 := by
            have e' : halfLine (max (min (0 : ℝ) 1) 0 * r)
                (mul_nonneg (le_max_right _ _) hr0) = halfLine 0 le_rfl :=
              Subtype.ext (congrArg timeCoordinate (by simp))
            have h1 : Δ 0 = α (box y) * LinearMap.det
                ((S.symm : Q →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
                  ((fderiv ℝ ((d i).j ∘ g p) u).coprod ((d i).normal (g p u)))).toLinearMap := by
              change frameDet _ (D (box y)) (B ((d i).collar (g p u, halfLine _ _))) = _
              rw [e', (hfit i).frame_zero]
              exact frameDet_productDeriv S _ _ _
            have h2 := hgdet p u
            have h3 : (((d i).slope : ℤ) : ℝ) * (((d i).slope : ℤ) : ℝ) = 1 := by
              rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
                Int.cast_one]
            have h4 : ((s : ℤ) : ℝ) * Δ 0 = (δ / (1 + (box y 0 + 1 / 4)) ^ 2) *
                ((((e p) : ℤ) : ℝ) * LinearMap.det
                  ((S.symm : Q →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
                    ((fderiv ℝ ((d i).j ∘ g p) u).coprod ((d i).normal (g p u)))).toLinearMap) := by
              rw [h1, hs, Units.val_mul, Int.cast_mul]
              simp only [hα]
              linear_combination ((((e p) : ℤ) : ℝ) * (δ / (1 + (box y 0 + 1 / 4)) ^ 2) *
                LinearMap.det ((S.symm : Q →L[ℝ] (Fin n → ℝ) × (Fin k → ℝ)).comp
                  ((fderiv ℝ ((d i).j ∘ g p) u).coprod ((d i).normal (g p u)))).toLinearMap) * h3
            rw [h4]
            exact mul_pos hαpos h2
          have hend := pos_mul_of_continuous_of_ne_zero (s := univ) isPreconnected_univ
            hΔc.continuousOn (fun l _ => hΔ0 l) (mem_univ 0) (mem_univ 1) hstart
          have h1 : Δ 1 = frameDet
              (splitFrame S : Q × ℝ →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ)) (D (box y))
              (B (π y).1) := by
            have e : halfLine (max (min (1 : ℝ) 1) 0 * r)
                (mul_nonneg (le_max_right _ _) hr0) = halfRayLine hδ (μ y).1 :=
              Subtype.ext (congrArg timeCoordinate (by simp [hr]))
            change frameDet _ (D (box y)) (B ((d i).collar (g p u, halfLine _ _))) = _
            rw [e]
            rfl
          rw [h1] at hend
          rw [← mul_assoc]
          exact mul_pos hend (det_cubeBoxDeriv_pos h18 y)
        have hparamπ : IsParam (splitFrame S : Q × ℝ →L[ℝ] (Fin (n + 1) → ℝ) × (Fin k → ℝ))
            F B π :=
          ⟨hπo, hcontD, fun y => right_ne_zero_of_mul (hsign y).ne'⟩
        have hbox0 : box 0 = 0 := cubeBox_zero _ _
        have hμ0 : μ 0 = (1 / 4, 0) := by
          refine Prod.ext (NNReal.eq ?_) ?_
          · rw [hμpos, hbox0]
            simp
          · change Fin.tail (box 0) = 0
            rw [hbox0]
            rfl
        have hπ0 : π 0 = ⟨f (1/4, 0), hx⟩ := Subtype.ext (congrArg f hμ0)
        have hπm : MapsTo π ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({π 0}ᶜ : Set ↥(Aᶜ)) :=
          fun y hy heq => hy (hπo.injective heq)
        have hor := hcl π hparamπ s hsign hπm
        have hπx : MapsTo ((Chains.inclusion Aᶜ).comp ⟨π, hπo.continuous⟩)
            ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({f (1/4, 0)}ᶜ : Set Z) := by
          intro y hy heq
          refine hy (hπo.injective ?_)
          rw [hπ0]
          exact Subtype.ext heq
        have hint : ManifoldCollar.interiorClass (W := TopCat.of Z) (A := A) n (f (1/4, 0)) hx =
            (s : ℤ) • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))
              ({f (1/4, 0)}ᶜ : Set Z) ((Chains.inclusion Aᶜ).comp ⟨π, hπo.continuous⟩)
                hπx).homologyMap (n + 1) (localStandardClass (n + 1)) := by
          have key : ∀ (w : ↥(Aᶜ)) (hw : π 0 = w)
              (hm1 : MapsTo π ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({w}ᶜ : Set ↥(Aᶜ))),
              orientedChainClass (n + 1) w = (s : ℤ) •
                (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({w}ᶜ : Set ↥(Aᶜ))
                  ⟨π, hπo.continuous⟩ hm1).homologyMap (n + 1)
                    (localStandardClass (n + 1)) := by
            rintro w rfl hm1
            exact hor
          have hm1 : MapsTo π ({0}ᶜ : Set (Fin (n + 1) → ℝ))
              ({⟨f (1/4, 0), hx⟩}ᶜ : Set ↥(Aᶜ)) := by
            rw [← hπ0]
            exact hπm
          unfold ManifoldCollar.interiorClass
          rw [key _ hπ0 hm1, map_zsmul]
          exact congrArg (fun v => (s : ℤ) • v) (relativeInducedMap_comp
            (U := ({0}ᶜ : Set (Fin (n + 1) → ℝ))) (V := ({⟨f (1/4, 0), hx⟩}ᶜ : Set ↥(Aᶜ)))
            (T := ({f (1/4, 0)}ᶜ : Set Z)) ⟨π, hπo.continuous⟩ (Chains.inclusion Aᶜ) hm1
            (fun _ hy h => hy (Subtype.ext h)) (n + 1) _)
        rw [hint]
        refine congrArg _ (Eq.symm ?_)
        have hbm : MapsTo (halfCoordinates f) ({0}ᶜ : Set (Fin (n + 1) → ℝ))
            ({f (1/4, 0)}ᶜ : Set Z) := halfCoordinates_mapsTo (X := TopCat.of Z) f hfo.injective
        have htn : ∀ t : unitInterval, ∀ y : Fin (n + 1) → ℝ,
            (1 - (t : ℝ)) • y + (t : ℝ) • box y = y + (t : ℝ) • (box y - y) := fun t y => by
          module
        let T : ContinuousMap.Homotopy (halfCoordinates f)
            ((Chains.inclusion Aᶜ).comp ⟨π, hπo.continuous⟩) :=
          { toFun := fun q => halfCoordinates f
              ((1 - (q.1 : ℝ)) • q.2 + (q.1 : ℝ) • box q.2)
            continuous_toFun := (halfCoordinates f).continuous.comp
              (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
                  (hboxc.comp continuous_snd)))
            map_zero_left := fun y => by
              refine congrArg (halfCoordinates f) ?_
              simp
            map_one_left := fun y => by
              have e : (1 - ((1 : unitInterval) : ℝ)) • y + ((1 : unitInterval) : ℝ) • box y =
                  box y := by simp
              change halfCoordinates f _ = f (μ y)
              rw [e]
              rfl }
        exact relative_homologyMap_eq_of_homotopy T ({0}ᶜ : Set (Fin (n + 1) → ℝ))
          ({f (1/4, 0)}ᶜ : Set Z) hbm hπx
          (fun t y hy => hbm (cubeBox_zero_segment_ne y h18 hy t)) (n + 1) _)
  obtain ⟨Dc, hDe, -⟩ := hex
  have hzero : (inducedMap ℤ (Chains.inclusion (X := TopCat.of Z) A)).homologyMap n
      ((singularComplex ℤ ↥A).cycleClass m hmcyc) = 0 := by
    change (singularComplex ℤ Z).cycleClass (Chains.push ℤ (Chains.inclusion A) n m)
      ((inducedMap ℤ (Chains.inclusion (X := TopCat.of Z) A)).maps_cycles hmcyc) = 0
    refine (Complex.cycleClass_eq_zero_iff _ _).2 ⟨Dc.chain, ?_⟩
    change Chains.boundary ℤ n Dc.chain = Chains.push ℤ (Chains.inclusion A) n m
    rw [← hDe]
    exact Dc.edge_eq
  rw [hcls, map_sum] at hzero
  have hfinal : ∑ i, c i • (inducedMap ℤ (ι i)).homologyMap n
      ((singularComplex ℤ (M i)).cycleClass (d i).cycle (d i).cycle_mem) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hzero
    rw [map_zsmul]
    refine congrArg _ ?_
    have e : Chains.push ℤ (ι i) n (d i).cycle = Chains.push ℤ
        (Chains.inclusion (X := TopCat.of Z) A) n (Chains.push ℤ (ι' i) n (d i).cycle) := by
      rw [push_comp]
      rfl
    exact congrArg ((singularComplex ℤ Z).quotientMap n) (Subtype.ext e)
  have h1 : ∀ i, ((d i).slope : ℤ) •
      (inducedMap ℤ (ι i)).homologyMap n
        ((singularComplex ℤ (M i)).cycleClass (d i).cycle (d i).cycle_mem) =
      κ • (c i • (inducedMap ℤ (ι i)).homologyMap n
        ((singularComplex ℤ (M i)).cycleClass (d i).cycle (d i).cycle_mem)) := fun i => by
    rw [smul_smul]
    refine congrArg (fun a : ℤ => a • (inducedMap ℤ (ι i)).homologyMap n
      ((singularComplex ℤ (M i)).cycleClass (d i).cycle (d i).cycle_mem)) ?_
    simp only [hc]
    rw [← mul_assoc, hκ2, one_mul]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  exact Finset.smul_sum.symm.trans ((congrArg (fun v => κ • v) hfinal).trans (zsmul_zero κ))

end Boundary

end Novikov.HomotopySphere.Framed
